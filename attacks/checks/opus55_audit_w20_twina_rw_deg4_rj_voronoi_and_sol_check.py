#!/usr/bin/env python3
"""Opus 5.5 cross-family Dual-List Audit verifier (Wave 20).

Audited inputs (pinned):
  Block 1  Twin A clean room (b29ce42) and Lane 3 two-fibre / degree-4 / R-W report (16deeb9);
  Block 2  Lane 1 joint-zeros report (030196b) and Lane 1 Voronoi / R-J / 41959 report (6665894);
  Block 3  Sol's two deductions in the Lane 2 sparring-3 report (blob-identical copy, committed at 28c7f5e).

Run from the repository root:
  uv run --offline --with sympy python3 -B attacks/checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py --selftest
Options: --selftest (also run the mutation controls), --json PATH (write a machine-readable receipt), --no-replay
(skip the 16 Twin A script replays).

Scope and hygiene.
  * Read-only on the repository: git is used only through `git show`, `git rev-list`, `git rev-parse` and
    `git merge-base --is-ancestor`; nothing is written inside the repository unless --json names such a path.
  * No Lean, no network, no archive extraction to disk (the statement TAR is read in memory).
  * H4 firewall: the only modular forms built here have level 1 or 2 (Sol's spar3 example). The Dirichlet L-values
    (conductors up to 1560) are degree-one series with no modular-form matrix. No modular-form matrix, kernel or
    short-frame computation at any squarefree level in [120, 800]. The H4 directory is never read.
  * PARI/GP values for Lane 1 were computed separately (lfun, lfunzeros, nfdisc; Dedekind zetas only) and enter as
    fixtures; this script compares them with the pinned report and checks every derived inequality.
  * The R-W lattices below come from an independent engine (Gauss valuations of the branch polynomial on the
    stable component discs, valuation-adapted bases of explicit cubic towers, exact Smith forms). It does not use
    Lane 3's digit descriptions or Twin A's Hermite frames; formula (2) is used only as the prediction compared.
"""
import argparse
import cmath
import hashlib
import io
import itertools
import json
import math
import random
import re
import subprocess
import sys
import tarfile
import time
import warnings
from fractions import Fraction as Fr
from math import comb, gcd
from pathlib import Path

import sympy as S
import mpmath as mp

ROOT = Path(__file__).resolve().parents[2]

PINS = {
    'twinA': 'b29ce42dd2027cff1ba1e4ce26c8e29f76f511b0',
    'lane3': '16deeb9cff653532405345be933134f74f142eef',
    'lane1a': '030196b1062b6039ebf1e94b10970c57665b9ac7',
    'lane1b': '66658946a676b4913318c99ed6671af79f4bb3d5',
    'sol': '28c7f5ec27309a21ca134af69906432f769dde36',
}
TWINA_DIR = 'attacks/persistent/twin_a_astra63_cleanroom'
LANE3_REPORT = 'attacks/wave-20/astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md'
LANE3_CHECK = 'attacks/wave-20/astra63_w20_twofibre_degree4_rw_check.py'
LANE1A_REPORT = 'attacks/wave-20/astra63_w20_artin_joint_zeros_zeta_vs_l5.md'
LANE1A_CHECK = 'attacks/checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py'
LANE1B_REPORT = 'attacks/wave-20/astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md'
LANE1B_CHECK = 'attacks/checks/astra63_w20_spar2_voronoi_rj_bezout_check.py'
SOL_REPORT = 'attacks/wave-20/astra63_w20_spar3_df_m32_and_higher_weight_lifting.md'
TAR_PATH = 'attacks/wave-15r/statements_only.tar'
TAR_SHA = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'

CHECKS = []          # (stage, label, passed, detail)
RECEIPT = {}         # machine-readable values for the report
STAGE_TIMES = {}


class AuditFailure(AssertionError):
    pass


def ck(stage, label, cond, detail=''):
    CHECKS.append((stage, label, bool(cond), str(detail)[:400]))
    if not cond:
        raise AuditFailure(f'[{stage}] {label}: {detail}')


def git(*args, binary=False, check=True):
    p = subprocess.run(['git', *args], cwd=ROOT, capture_output=True)
    if check and p.returncode != 0:
        raise AuditFailure(f'git {" ".join(args)} failed: {p.stderr.decode(errors="replace")[:200]}')
    return p.stdout if binary else p.stdout.decode()


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def cdiv(a, b):
    """Ceiling of a/b for integers, b > 0."""
    return -((-a) // b)


# ----------------------------------------------------------------------------------------------------------
# Stage 1. Custody: every audited file equals its pinned blob and no later commit touches it.
# ----------------------------------------------------------------------------------------------------------
def twina_b0_rows():
    rep = git('show', f'{PINS["twinA"]}:{TWINA_DIR}/FINAL_REPORT.md')
    rows = re.findall(r'^\| `(\w+\.py)` \| `([0-9a-f]{64})` \| `([0-9a-f]{64})` \|$', rep, re.M)
    return rows


def audited_paths():
    names = [r[0] for r in twina_b0_rows()]
    return {
        'twinA': [f'{TWINA_DIR}/FINAL_REPORT.md', f'{TWINA_DIR}/MINING_INDEX.md'] + [f'{TWINA_DIR}/scripts/{n}' for n in names],
        'lane3': [LANE3_REPORT, LANE3_CHECK],
        'lane1a': [LANE1A_REPORT, LANE1A_CHECK],
        'lane1b': [LANE1B_REPORT, LANE1B_CHECK],
        'sol': [SOL_REPORT],
    }


def stage_custody():
    st = 'custody'
    head = git('rev-parse', 'HEAD').strip()
    RECEIPT['head'] = head
    files = {}
    for key, paths in audited_paths().items():
        pin = PINS[key]
        anc = subprocess.run(['git', 'merge-base', '--is-ancestor', pin, 'HEAD'], cwd=ROOT).returncode == 0
        ck(st, f'{key} pin {pin[:7]} is an ancestor of HEAD', anc, head)
        for p in paths:
            blob = git('show', f'{pin}:{p}', binary=True)
            disk = (ROOT / p).read_bytes()
            ck(st, f'{p} equals its {pin[:7]} blob', blob == disk, f'{len(blob)} vs {len(disk)} bytes')
            later = git('rev-list', f'{pin}..HEAD', '--', p).split()
            ck(st, f'{p} untouched after {pin[:7]}', not later, later[:3])
            files[p] = sha256(disk)
    ck(st, 'Twin A B0 table lists 16 scripts', len(twina_b0_rows()) == 16, len(twina_b0_rows()))
    RECEIPT['audited_sha256'] = files
    # Statement archive: the TAR is untracked, so compare its members with the tracked statement copies.
    tar = ROOT / TAR_PATH
    if tar.exists():
        raw = tar.read_bytes()
        ck(st, 'statement TAR SHA-256', sha256(raw) == TAR_SHA, sha256(raw))
        with tarfile.open(fileobj=io.BytesIO(raw)) as tf:
            mem = {Path(m.name).name: tf.extractfile(m).read() for m in tf.getmembers() if m.isfile() and m.name.endswith('.lean')}
        ck(st, 'statement TAR has 41 Lean members', len(mem) == 41, len(mem))
        for name, data in mem.items():
            tracked = git('show', f'HEAD:statements_only/statements_only/{name}', binary=True)
            ck(st, f'TAR member {name} equals tracked copy', tracked == data, name)
        ems = mem['EffectiveMordellSharp.lean'].decode().splitlines()
        RECEIPT['tar'] = dict(sha256=TAR_SHA, members=len(mem))
    else:
        ems = git('show', 'HEAD:statements_only/statements_only/EffectiveMordellSharp.lean').splitlines()
        RECEIPT['tar'] = dict(sha256=None, members=0, note='TAR absent; tracked copy used')
    # Lane 3 cites EffectiveMordellSharp.lean:53-66,100-105,115-124 for HasLargeHeight and AllDegrees.Mordell.
    find = lambda pat: [i + 1 for i, line in enumerate(ems) if pat in line]
    ck(st, 'HasLargeHeight defined inside L53-66', all(53 <= i <= 66 for i in find('def HasLargeHeight')) and find('def HasLargeHeight'), find('def HasLargeHeight'))
    ck(st, 'fieldTerm (1 + log d)^(2^55) inside L100-105', any(100 <= i <= 105 for i in find('^ 2 ^ 55')), find('^ 2 ^ 55'))
    ck(st, 'AllDegrees.Mordell coefficient delta^(2^420) inside L100-105', any(100 <= i <= 105 for i in find('def Mordell')) and any(100 <= i <= 105 for i in find('^ 2 ^ 420')), (find('def Mordell'), find('^ 2 ^ 420')))
    ck(st, 'AllDegrees bundles Mordell and Siegel inside L115-124', any(115 <= i <= 124 for i in find('def AllDegrees')), find('def AllDegrees'))


# ----------------------------------------------------------------------------------------------------------
# Stage 2. Twin A: replay the 16 scripts from the clean-room directory and compare with the B0 digests.
# ----------------------------------------------------------------------------------------------------------
def stage_twina_replay():
    st = 'twinA-replay'
    lab = ROOT / TWINA_DIR
    out = {}
    for name, src_sha, out_sha in twina_b0_rows():
        src = (lab / 'scripts' / name).read_bytes()
        ck(st, f'{name} source digest equals B0', sha256(src) == src_sha, sha256(src))
        t0 = time.time()
        p = subprocess.run([sys.executable, '-B', f'scripts/{name}'], cwd=lab, capture_output=True)
        dt = time.time() - t0
        ck(st, f'{name} exits 0', p.returncode == 0, p.stderr.decode(errors='replace')[-200:])
        ck(st, f'{name} stdout digest equals B0', sha256(p.stdout) == out_sha, sha256(p.stdout))
        out[name] = dict(stdout_sha256=sha256(p.stdout), lines=len(p.stdout.splitlines()), seconds=round(dt, 2))
    RECEIPT['twinA_replay'] = out
    return out


# ----------------------------------------------------------------------------------------------------------
# Independent R-W engine (Opus 5.5 audit): stable integrality lattices from Gauss valuations on component discs,
# valuation-adapted bases of explicit cubic towers, exact DVR Smith forms. Fields: Q(theta), theta^E = 3 s (dense in
# the totally ramified local field), optionally adjoining i for the unramified quadratic probe.
# ----------------------------------------------------------------------------------------------------------
INF = 10**9


def v3(q):
    if q == 0:
        return INF
    q = Fr(q)
    n, d, k = q.numerator, q.denominator, 0
    while n % 3 == 0:
        n //= 3; k += 1
    while d % 3 == 0:
        d //= 3; k -= 1
    return k


class TR:
    """Q(theta)/(theta^E - 3); valuation in theta-units (v(3) = E)."""
    def __init__(self, E):
        self.E = E
        self.e = E          # ramification index over Q3
        self.zero = (Fr(0),) * E
        self.one = (Fr(1),) + (Fr(0),) * (E - 1)

    def const(self, q):
        return (Fr(q),) + (Fr(0),) * (self.E - 1)

    def theta_pow(self, k):
        q, r = divmod(k, self.E)          # theta^k = 3^q theta^r
        v = [Fr(0)] * self.E
        v[r] = Fr(3) ** q
        return tuple(v)

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def neg(self, a):
        return tuple(-x for x in a)

    def scal(self, q, a):
        return tuple(q * x for x in a)

    def mul(self, a, b):
        E = self.E
        v = [Fr(0)] * E
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        k = i + j
                        if k >= E:
                            v[k - E] += 3 * x * y
                        else:
                            v[k] += x * y
        return tuple(v)

    def is_zero(self, a):
        return not any(a)

    def val(self, a):
        return min((self.E * v3(x) + i for i, x in enumerate(a) if x), default=INF)

    def inv(self, a):
        E = self.E
        # multiplication matrix columns: a * theta^j
        cols = []
        col = a
        for j in range(E):
            cols.append(list(col))
            col = self.mul(col, self.theta_pow(1))
        M = [[cols[j][i] for j in range(E)] + [Fr(int(i == 0))] for i in range(E)]
        # Gauss-Jordan
        for c in range(E):
            piv = next(r for r in range(c, E) if M[r][c] != 0)
            M[c], M[piv] = M[piv], M[c]
            p = M[c][c]
            M[c] = [x / p for x in M[c]]
            for r in range(E):
                if r != c and M[r][c] != 0:
                    f = M[r][c]
                    M[r] = [x - f * y for x, y in zip(M[r], M[c])]
        out = tuple(M[i][E] for i in range(E))
        assert self.mul(out, a) == self.one
        return out


class UQ:
    """K(i), i^2 = -1, over a TR field K (unramified quadratic: residue field grows, value group fixed)."""
    def __init__(self, K):
        self.K = K
        self.e = K.e
        self.zero = (K.zero, K.zero)
        self.one = (K.one, K.zero)

    def const(self, q):
        return (self.K.const(q), self.K.zero)

    def theta_pow(self, k):
        return (self.K.theta_pow(k), self.K.zero)

    def add(self, a, b):
        return (self.K.add(a[0], b[0]), self.K.add(a[1], b[1]))

    def sub(self, a, b):
        return (self.K.sub(a[0], b[0]), self.K.sub(a[1], b[1]))

    def neg(self, a):
        return (self.K.neg(a[0]), self.K.neg(a[1]))

    def scal(self, q, a):
        return (self.K.scal(q, a[0]), self.K.scal(q, a[1]))

    def mul(self, a, b):
        K = self.K
        return (K.sub(K.mul(a[0], b[0]), K.mul(a[1], b[1])), K.add(K.mul(a[0], b[1]), K.mul(a[1], b[0])))

    def is_zero(self, a):
        return self.K.is_zero(a[0]) and self.K.is_zero(a[1])

    def val(self, a):
        # residues of 1, i are F3-independent, so no cancellation between the two coordinates
        return min(self.K.val(a[0]), self.K.val(a[1]))

    def inv(self, a):
        K = self.K
        n = K.add(K.mul(a[0], a[0]), K.mul(a[1], a[1]))
        ni = K.inv(n)
        return (K.mul(a[0], ni), K.neg(K.mul(a[1], ni)))


class Tower:
    """Levels of monic cubics. Level 0 = base field. Element at level n: list of 3 level-(n-1) elements."""
    def __init__(self, B):
        self.B = B
        self.levels = []   # (coeffs c0,c1,c2 at previous level, generator valuation as Fraction with v(3)=1)

    def depth(self):
        return len(self.levels)

    # generic ops by level
    def zero(self, n):
        return self.B.zero if n == 0 else [self.zero(n - 1)] * 3

    def one(self, n):
        return self.B.one if n == 0 else [self.one(n - 1), self.zero(n - 1), self.zero(n - 1)]

    def lift(self, a, n_from, n_to):
        for n in range(n_from + 1, n_to + 1):
            a = [a, self.zero(n - 1), self.zero(n - 1)]
        return a

    def gen(self, n):
        return [self.zero(n - 1), self.one(n - 1), self.zero(n - 1)]

    def add(self, a, b, n):
        return self.B.add(a, b) if n == 0 else [self.add(x, y, n - 1) for x, y in zip(a, b)]

    def sub(self, a, b, n):
        return self.B.sub(a, b) if n == 0 else [self.sub(x, y, n - 1) for x, y in zip(a, b)]

    def scal(self, q, a, n):
        return self.B.scal(q, a) if n == 0 else [self.scal(q, x, n - 1) for x in a]

    def mul(self, a, b, n):
        if n == 0:
            return self.B.mul(a, b)
        c0, c1, c2 = self.levels[n - 1][0]
        prod = [self.zero(n - 1) for _ in range(5)]
        for i in range(3):
            for j in range(3):
                prod[i + j] = self.add(prod[i + j], self.mul(a[i], b[j], n - 1), n - 1)
        # reduce: g^3 = -(c2 g^2 + c1 g + c0)
        for k in (4, 3):
            t = prod[k]
            prod[k] = self.zero(n - 1)
            prod[k - 1] = self.sub(prod[k - 1], self.mul(t, c2, n - 1), n - 1)
            prod[k - 2] = self.sub(prod[k - 2], self.mul(t, c1, n - 1), n - 1)
            prod[k - 3] = self.sub(prod[k - 3], self.mul(t, c0, n - 1), n - 1)
        return prod[:3]

    def val(self, a, n):
        """Valuation (Fraction, v(3)=1) via the adapted basis; valid after check_adapted()."""
        if n == 0:
            w = self.B.val(a)
            return INF if w >= INF else Fr(w, self.B.e)
        g = self.levels[n - 1][1]
        best = INF
        for i, x in enumerate(a):
            w = self.val(x, n - 1)
            if w != INF:
                best = min(best, w + i * g)
        return best

    def monomials(self, a, n, acc=(), shift=Fr(0)):
        """Flatten to base-field coefficients with monomial valuations."""
        if n == 0:
            yield acc, shift, a
            return
        g = self.levels[n - 1][1]
        for i, x in enumerate(a):
            yield from self.monomials(x, n - 1, (i,) + acc, shift + i * g)

    def check_adapted(self):
        e = self.B.e
        vals = [Fr(0)]
        for _, g in self.levels:
            vals = [v + i * g for v in vals for i in range(3)]
        fr = [(v * e) % 1 for v in vals]
        assert len(set(fr)) == len(fr), 'monomial valuations not distinct modulo the value group'

    def add_level(self, coeffs, n):
        """Append a monic cubic over level n-1 (=current depth); determine generator valuation by NP."""
        assert n == self.depth() + 1
        c0, c1, c2 = coeffs
        v0, v1, v2 = (self.val(c, n - 1) for c in (c0, c1, c2))
        slope = v0 / 3
        # single-segment Newton polygon from (0,v0) to (3,0): all roots have valuation v0/3
        assert v0 != INF and v1 >= 2 * slope and v2 >= slope, ('Newton polygon not a single segment', v0, v1, v2)
        self.levels.append(((c0, c1, c2), slope))
        return slope


def poly_eval_taylor(T, coeffs, c, n, kmax):
    """Return [P^(k)(c)/k! for k<=kmax] in the tower, for P with base-field coefficients."""
    deg = len(coeffs) - 1
    pw = [T.one(n)]
    for _ in range(deg):
        pw.append(T.mul(pw[-1], c, n))
    out = []
    for k in range(kmax + 1):
        acc = T.zero(n)
        for m in range(k, deg + 1):
            if not T.B.is_zero(coeffs[m]):
                term = T.mul(T.lift(coeffs[m], 0, n), pw[m - k], n)
                acc = T.add(acc, T.scal(comb(m, k), term, n), n)
        out.append(acc)
    return out


def gauss_val(T, coeffs, c, r, n):
    deg = len(coeffs) - 1
    tay = poly_eval_taylor(T, coeffs, c, n, deg)
    return min(T.val(t, n) + k * r for k, t in enumerate(tay) if T.val(t, n) != INF)


def lattice(T, discs, deg, j):
    """O-lattice of P (deg<=deg) with v_D(P) >= j*(v_D(f)/2 - r_D) on every disc. Returns basis (columns)."""
    B = T.B
    e = B.e
    rows = []
    for (c, r, n, vf) in discs:
        thr = j * (vf / 2 - r)
        # rows: for each k and each monomial mu: coefficient of mu in binom(m,k) c^(m-k), m=k..deg
        pw = [T.one(n)]
        for _ in range(deg):
            pw.append(T.mul(pw[-1], c, n))
        for k in range(deg + 1):
            per_m = []
            for m in range(deg + 1):
                if m < k:
                    per_m.append(None)
                else:
                    per_m.append(list(T.monomials(T.scal(comb(m, k), pw[m - k], n), n)))
            # monomial index set from any m>=k
            idx = [(mono, sh) for mono, sh, _ in per_m[k]]
            for t, (mono, sh) in enumerate(idx):
                row = []
                for m in range(deg + 1):
                    row.append(B.zero if per_m[m] is None else per_m[m][t][2])
                tau = thr - k * r - sh            # need v(row . p) >= tau
                need = -((-tau * e) // 1)         # ceil in theta-units
                need = int(need)
                # scale row by theta^(-need): requirement becomes integrality
                if need >= 0:
                    inv_t = B.inv(B.theta_pow(need)) if need else B.one
                else:
                    inv_t = B.theta_pow(-need)
                rows.append([B.mul(inv_t, x) for x in row])
    # start from O^(deg+1): justified because the exterior disc (centre 0, radius 0, v_D(f)=0) gives integrality
    n = deg + 1
    basis = [[B.one if a == b else B.zero for b in range(n)] for a in range(n)]   # basis[row][col]
    for row in rows:
        w = []
        for k in range(n):
            acc = B.zero
            for m in range(n):
                if not B.is_zero(row[m]) and not B.is_zero(basis[m][k]):
                    acc = B.add(acc, B.mul(row[m], basis[m][k]))
            w.append(acc)
        vals = [B.val(x) for x in w]
        vmin = min(vals)
        if vmin >= 0:
            continue
        ks = vals.index(vmin)
        winv = B.inv(w[ks])
        for k in range(n):
            if k != ks and vals[k] < INF:
                ratio = B.mul(w[k], winv)
                assert B.val(ratio) >= 0
                for m in range(n):
                    basis[m][k] = B.sub(basis[m][k], B.mul(ratio, basis[m][ks]))
        tp = B.theta_pow(-vmin)
        for m in range(n):
            basis[m][ks] = B.mul(tp, basis[m][ks])
    # verify every row is integral on the final basis
    for row in rows:
        for k in range(n):
            acc = B.zero
            for m in range(n):
                acc = B.add(acc, B.mul(row[m], basis[m][k]))
            assert B.val(acc) >= 0
    return basis, len(rows)


def solve_coords(B, M, cols):
    """Solve M q = col for each col (M square over field B). Returns list of q."""
    n = len(M)
    A = [list(M[i]) + [c[i] for c in cols] for i in range(n)]
    W = n + len(cols)
    for c in range(n):
        piv = min((r for r in range(c, n) if not B.is_zero(A[r][c])), key=lambda r: B.val(A[r][c]))
        A[c], A[piv] = A[piv], A[c]
        pinv = B.inv(A[c][c])
        A[c] = [B.mul(pinv, x) for x in A[c]]
        for r in range(n):
            if r != c and not B.is_zero(A[r][c]):
                f = A[r][c]
                A[r] = [B.sub(x, B.mul(f, y)) for x, y in zip(A[r], A[c])]
    return [[A[i][n + t] for i in range(n)] for t in range(len(cols))]


def smith_vals(B, Q):
    """Elementary divisor valuations (theta-units) of a matrix over the DVR, by min-valuation Schur pivots."""
    Q = [list(r) for r in Q]
    out = []
    while Q and Q[0]:
        best = None
        for i, r in enumerate(Q):
            for jj, x in enumerate(r):
                v = B.val(x)
                if v < INF and (best is None or v < best[0]):
                    best = (v, i, jj)
        if best is None:
            break
        v, i, jj = best
        out.append(v)
        piv = Q[i][jj]
        pinv = B.inv(piv)
        newQ = []
        for a, r in enumerate(Q):
            if a == i:
                continue
            f = B.mul(r[jj], pinv)
            newQ.append([B.sub(x, B.mul(f, Q[i][b])) for b, x in enumerate(r) if b != jj])
        Q = newQ
    return out


def poly_mul(B, p, q):
    out = [B.zero] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] = B.add(out[i + j], B.mul(x, y))
    return out


def torsion(T, discs, g):
    """Torsion lengths of coker(Sym^2 L1 -> L2 cap span{x^k eta^2, k<=2g-2})."""
    B = T.B
    L1, r1 = lattice(T, discs, g - 1, 1)
    L2, r2 = lattice(T, discs, 2 * g - 2, 2)
    n1, n2 = g, 2 * g - 1
    cols1 = [[L1[m][k] for m in range(n1)] for k in range(n1)]
    prods = []
    for a in range(n1):
        for b in range(a, n1):
            prods.append(poly_mul(B, cols1[a], cols1[b]))
    M2 = [[L2[m][k] for k in range(n2)] for m in range(n2)]
    coords = solve_coords(B, M2, prods)
    Q = [[coords[t][i] for t in range(len(prods))] for i in range(n2)]
    assert all(B.val(x) >= 0 for r in Q for x in r), 'Sym^2 L1 not inside L2'
    sv = smith_vals(B, Q)
    assert len(sv) == n2, 'multiplication image not of full rank'
    return tuple(sorted(v for v in sv if v)), (r1, r2)

class TRs(TR):
    """theta^E = 3*s."""
    def __init__(self, E, s=1):
        super().__init__(E)
        self.s = s

    def theta_pow(self, k):
        q, r = divmod(k, self.E)
        v = [Fr(0)] * self.E
        v[r] = (Fr(3 * self.s)) ** q
        return tuple(v)

    def mul(self, a, b):
        E = self.E
        f = 3 * self.s
        v = [Fr(0)] * E
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        k = i + j
                        if k >= E:
                            v[k - E] += f * x * y
                        else:
                            v[k] += x * y
        return tuple(v)


def field(e0, m, sign, unram):
    """Base for a probe of tame index m over F=Q3(rho), rho^e0 = 3 (e0=1 means F=Q3).

    Returns (B, rho) with rho in B. For e0>1: theta^(e0*m) = 3 and rho = sign*theta^m.
    For e0 = 1: theta^m = sign*3 and rho := 3 is not used.
    """
    if e0 == 1:
        K = TRs(m, sign)
        rho = None
    else:
        # rho = sign*theta^m with rho^e0 = 3 requires theta^(e0 m) = sign^e0 * 3
        K = TRs(e0 * m, sign ** e0)
        rho = K.scal(sign, K.theta_pow(m))
        pw = K.one
        for _ in range(e0):
            pw = K.mul(pw, rho)
        assert pw == K.const(3)
    B = UQ(K) if unram else K
    if unram and rho is not None:
        rho = (rho, K.zero)
    return B, rho


def to_B(B, expr, rho, rsym):
    """Convert a sympy expression polynomial/Laurent in rsym with rational coeffs to an element of B."""
    expr = S.expand(expr)
    out = B.zero
    if rho is None:
        q = S.Rational(expr)
        return B.const(Fr(int(q.p), int(q.q)))
    rinv = B.inv(rho)
    for term in S.Add.make_args(expr):
        c, k = term.as_coeff_exponent(rsym)
        if c == 0:
            continue
        k = int(k)
        base = rho if k >= 0 else rinv
        pw = B.one
        for _ in range(abs(k)):
            pw = B.mul(pw, base)
        out = B.add(out, B.scal(Fr(int(S.Rational(c).p), int(S.Rational(c).q)), pw))
    return out


r_, x_, b_ = S.symbols('rho x b')


def curve_f(Vc, v0, u=1, U=1):
    """f(x) = (1+x^2) * Res_b(b^3+U b+Vc/3, (x-9b)^3+3^8 u (x-9b)+3^11 v0) as sympy poly in x (coeffs in rho)."""
    G = S.resultant(b_**3 + U * b_ + S.sympify(Vc) / 3, (x_ - 9 * b_)**3 + 3**8 * u * (x_ - 9 * b_) + 3**11 * S.sympify(v0), b_)
    f = S.expand((1 + x_**2) * G)
    P = S.Poly(f, x_)
    return [P.coeff_monomial(x_**k) for k in range(P.degree() + 1)]


def reduce_rho(e0, c):
    """Reduce rho^e0 -> 3 in a Laurent polynomial in rho."""
    c = S.expand(c)
    if e0 == 1:
        return c
    out = 0
    for term in S.Add.make_args(c):
        coef, k = term.as_coeff_exponent(r_)
        k = int(k)
        q, rr = divmod(k, e0)
        out += coef * S.Integer(3)**q * r_**rr
    return S.expand(out)


def case_AB(name, m, sign=1, unram=False):
    e0 = 6
    B, rho = field(e0, m, sign, unram)
    T = Tower(B)
    cF = -r_**-2
    if name == 'A':
        Vc, v0 = 1 + r_**4 + r_**5, 1 + r_**2
    else:
        Vc, v0 = 1 + r_**2, 1 + r_
    conv = lambda e: to_B(B, reduce_rho(e0, e), rho, r_)
    # Level 1: beta = b - cF, H(Z) = (Z+cF)^3 + (Z+cF) + Vc/3
    Z = S.symbols('Z')
    H = S.Poly(S.expand((Z + cF)**3 + (Z + cF) + Vc / 3), Z)
    hco = [conv(H.coeff_monomial(Z**k)) for k in range(3)]
    gb = T.add_level(hco, 1)
    # Level 2: z' = t - s*, I(t) = t^3 + t + v0/3, s* in level 1
    beta = T.gen(1)
    cF1 = T.lift(conv(cF), 0, 1)
    if name == 'A':
        s1 = T.add(cF1, T.mul(beta, T.lift(B.inv(rho), 0, 1), 1), 1)                 # c + beta/rho
    else:
        rho1 = T.lift(rho, 0, 1)
        s1 = T.add(T.sub(cF1, T.mul(rho1, T.mul(beta, beta, 1), 1), 1), T.lift(B.inv(rho), 0, 1), 1)  # c - rho beta^2 + 1/rho
    three = T.lift(B.const(3), 0, 1)
    one1 = T.one(1)
    s2 = T.mul(s1, s1, 1)
    s3 = T.mul(s2, s1, 1)
    i0 = T.add(T.add(s3, s1, 1), T.lift(conv(v0 / 3), 0, 1), 1)
    i1 = T.add(T.mul(three, s2, 1), one1, 1)
    i2 = T.mul(three, s1, 1)
    gz = T.add_level([i0, i1, i2], 2)
    T.check_adapted()
    # breaks from generator valuations: v(beta) = -C/(3e0), v(z') = -J/(9e0)
    C = -gb * 3 * e0
    J = -gz * 9 * e0
    # discs
    f = [conv(c) for c in curve_f(Vc, v0)]
    mid = T.scal(9, T.add(cF1, beta, 1), 1)
    inner = T.add(T.lift(mid, 1, 2), T.scal(81, T.add(T.lift(s1, 1, 2), T.gen(2), 2), 2), 2)
    discs = []
    vfs = []
    for c, r, n in [(B.zero, Fr(0), 0), (mid, Fr(2), 1), (inner, Fr(4), 2)]:
        vf = gauss_val(T, f, c, r, n)
        vfs.append(vf)
        discs.append((c, r, n, vf))
    return T, discs, 5, (C, J), vfs


def case_Q(name, m, sign=1, unram=False):
    u, v0, lam = {'Q0': (1, 1, 1), 'Q0b': (1, 4, 1), 'Q1': (-1, 1, 1), 'Q1b': (2, -1, -1)}[name]
    B, _ = field(1, m, sign, unram)
    T = Tower(B)
    q = lambda a: B.const(Fr(a))
    gb = T.add_level([q(Fr(1, 3)), q(1), q(0)], 1)         # b^3 + b + 1/3, c = 0
    beta = T.gen(1)
    s1 = T.scal(lam, beta, 1)
    three = T.lift(B.const(3), 0, 1)
    s2 = T.mul(s1, s1, 1)
    s3 = T.mul(s2, s1, 1)
    i0 = T.add(T.add(s3, T.scal(u, s1, 1), 1), T.lift(q(Fr(v0, 3)), 0, 1), 1)
    i1 = T.add(T.mul(three, s2, 1), T.lift(q(u), 0, 1), 1)
    i2 = T.mul(three, s1, 1)
    vi0 = T.val(i0, 1)
    mid = T.scal(9, beta, 1)
    if vi0 >= 0:
        # J = 0: the inner disc has the M-rational centre 9b + 81 s*
        assert T.val(i1, 1) == 0 and T.val(i2, 1) > 0
        T.check_adapted()
        J = 0
        inner = T.add(mid, T.scal(81, s1, 1), 1)
        nin = 1
    else:
        gz = T.add_level([i0, i1, i2], 2)
        T.check_adapted()
        J = -gz * 9
        inner = T.add(T.lift(mid, 1, 2), T.scal(81, T.add(T.lift(s1, 1, 2), T.gen(2), 2), 2), 2)
        nin = 2
    C = -gb * 3
    f = [B.const(Fr(int(S.Rational(c).p), int(S.Rational(c).q))) for c in curve_f(1, v0, u=u)]
    discs, vfs = [], []
    for c, r, n in [(B.zero, Fr(0), 0), (mid, Fr(2), 1), (inner, Fr(4), nin)]:
        vf = gauss_val(T, f, c, r, n)
        vfs.append(vf)
        discs.append((c, r, n, vf))
    return T, discs, 5, (C, J), vfs


def case_twinA(vcase, m, sign=1):
    """Twin A sharpness: F=Q3(pi), pi^3=3, y^2=(1+x^2)(x^3+81x+243v), v=1 or 1+pi."""
    e0 = 3
    # pi = sign*theta^m must satisfy pi^3 = 3, so theta^(3m) = sign^3 * 3 = sign * 3
    B = TRs(e0 * m, sign ** e0)
    pi = B.scal(sign, B.theta_pow(m))
    assert B.mul(B.mul(pi, pi), pi) == B.const(3)
    pinv = B.inv(pi)
    T = Tower(B)
    v = B.one if vcase == 1 else B.add(B.one, pi)
    s = B.neg(pinv)                                            # s* = -1/pi
    s2 = B.mul(s, s); s3 = B.mul(s2, s)
    i0 = B.add(B.add(s3, s), B.mul(B.inv(B.const(3)), v))
    i1 = B.add(B.mul(B.const(3), s2), B.one)
    i2 = B.mul(B.const(3), s)
    gz = T.add_level([i0, i1, i2], 1)
    T.check_adapted()
    J = -gz * 3 * e0
    # f = (1+x^2)(x^3 + 81 x + 243 v)
    cub = [B.mul(B.const(243), v), B.const(81), B.zero, B.one]
    f = [B.zero] * 6
    for i, a in enumerate([B.one, B.zero, B.one]):
        for j, bb in enumerate(cub):
            f[i + j] = B.add(f[i + j], B.mul(a, bb))
    inner = T.scal(9, T.add(T.lift(s, 0, 1), T.gen(1), 1), 1)
    discs, vfs = [], []
    for c, r, n in [(B.zero, Fr(0), 0), (inner, Fr(2), 1)]:
        vf = gauss_val(T, f, c, r, n)
        vfs.append(vf)
        discs.append((c, r, n, vf))
    return T, discs, 2, (None, J), vfs


def predicted(e, C, J, m):
    r = ceil(Fr(m * C, 3)); l = ceil(Fr(m * J, 3)); E = m * e
    return tuple(sorted(v for v in [E - r] + [E - (l + i) // 3 for i in range(3)] if v))


def build(gamma, s_expr, v0, m, sign=1):
    """gamma, v0: sympy Laurent polys in rho; s_expr: sympy poly in (rho, Z) meaning element of M."""
    e0 = 6
    B, rho = field(e0, m, sign, False)
    conv = lambda e: to_B(B, reduce_rho(e0, e), rho, r_)
    T = Tower(B)
    cF = -r_**-2
    Vc = 3 * (gamma + r_**-2) + 1          # so that H = (Z+cF)^3 + (Z+cF) + Vc/3
    Z = S.symbols('Z')
    H = S.Poly(S.expand((Z + cF)**3 + (Z + cF) + Vc / 3), Z)
    gb = T.add_level([conv(H.coeff_monomial(Z**k)) for k in range(3)], 1)
    beta = T.gen(1)
    # s in level 1: s_expr is a polynomial in Z (=beta) with Laurent-in-rho coefficients
    sp = S.Poly(S.expand(s_expr), Z)
    s1 = T.zero(1)
    bp = T.one(1)
    for k in range(sp.degree() + 1):
        ck = sp.coeff_monomial(Z**k)
        if ck != 0:
            s1 = T.add(s1, T.mul(T.lift(conv(ck), 0, 1), bp, 1), 1)
        bp = T.mul(bp, beta, 1)
    three = T.lift(B.const(3), 0, 1)
    s2 = T.mul(s1, s1, 1); s3 = T.mul(s2, s1, 1)
    i0 = T.add(T.add(s3, s1, 1), T.lift(conv(v0 / 3), 0, 1), 1)
    i1 = T.add(T.mul(three, s2, 1), T.one(1), 1)
    i2 = T.mul(three, s1, 1)
    C = -gb * 3 * e0
    mid = T.scal(9, T.add(T.lift(conv(cF), 0, 1), beta, 1), 1)
    vi0 = T.val(i0, 1)
    if vi0 >= 0:
        if not (T.val(i1, 1) == 0 and T.val(i2, 1) >= 0):
            return None
        T.check_adapted()
        J = Fr(0)
        inner = T.add(mid, T.scal(81, s1, 1), 1); nin = 1
    else:
        try:
            gz = T.add_level([i0, i1, i2], 2)
            T.check_adapted()
        except AssertionError:
            return None
        J = -gz * 9 * e0
        inner = T.add(T.lift(mid, 1, 2), T.scal(81, T.add(T.lift(s1, 1, 2), T.gen(2), 2), 2), 2); nin = 2
    f = [conv(c) for c in curve_f(Vc, v0)]
    discs = []
    for c, r, n in [(B.zero, Fr(0), 0), (mid, Fr(2), 1), (inner, Fr(4), nin)]:
        discs.append((c, r, n, gauss_val(T, f, c, r, n)))
    return T, discs, C, J


# ----------------------------------------------------------------------------------------------------------
# Stage 3. R-W arithmetic: formula (2), the three decoders, collisions, and Twin A's separated-tail decoder.
# ----------------------------------------------------------------------------------------------------------
def rw_spec(e, C, J, m):
    """Lane 3 formula (2): elementary lengths at tame index m, zeros omitted, sorted."""
    E = m * e
    r, l = cdiv(m * C, 3), cdiv(m * J, 3)
    return tuple(sorted(v for v in [E - r] + [E - (l + i) // 3 for i in range(3)] if v))


def rw_class(e, congruence=True):
    """Common-unit one-orbit class of (1): 1 <= C <= e, 3 !| C; J = 0 or 1 <= J <= 3e with 3 !| J;
    with the compositum congruence J > C => J = C mod 3 when requested."""
    out = []
    for C in range(1, e + 1):
        if C % 3 == 0:
            continue
        for J in range(0, 3 * e + 1):
            if J and J % 3 == 0:
                continue
            if congruence and J > C and (J - C) % 3:
                continue
            out.append((C, J))
    return out


def dec2_known_centre(e, C, lengths):
    l = 8 * e - cdiv(2 * C, 3) - sum(lengths)
    return 0 if l == 0 else (3 * l - 1) // 2


def dec32(e, lengths):
    if len(lengths) != 4:
        return []
    d = [32 * e - L for L in lengths]
    out = []
    for idx in range(4):
        r, rest = d[idx], d[:idx] + d[idx + 1:]
        if max(rest) - min(rest) <= 1 and all(abs(r - x) > 1 for x in rest):
            out.append(((3 * r) // 32, (3 * sum(rest)) // 32))
    return sorted(set(out))


def dec4(e, lengths, congruence=True):
    """Lane 3 B1.6 algorithm at a totally ramified tame quartic."""
    if len(lengths) != 4:
        return []
    d = [4 * e - L for L in lengths]
    sols = set()
    for r in set(d):
        rest = list(d)
        rest.remove(r)
        if max(rest) - min(rest) > 1:
            continue
        l = sum(rest)
        C, J = (3 * r) // 4, (3 * l) // 4
        if not (1 <= C <= e and C % 3):
            continue
        if not (0 <= J <= 3 * e and (J == 0 or J % 3)):
            continue
        if cdiv(4 * C, 3) != r or cdiv(4 * J, 3) != l:
            continue
        if congruence and J > C and (J - C) % 3:
            continue
        sols.add((C, J))
    return sorted(sols)


def twina_len(e, k, J, m):
    """Twin A B1: separated-tail length e' k - ceil(J'/3) with e' = m e, J' = m J."""
    return m * e * k - cdiv(m * J, 3)


def twina_dec2(e, l):
    k = cdiv(l, 2 * e)
    h = 2 * e * k - l
    return k, (0 if h == 0 else (3 * h - 1) // 2)


def stage_rw_arith():
    st = 'rw-arith'
    A, B = (1, 10), (4, 7)
    ck(st, 'A,B base spectra both (4,5,5,5)', rw_spec(6, *A, 1) == rw_spec(6, *B, 1) == (4, 5, 5, 5), (rw_spec(6, *A, 1), rw_spec(6, *B, 1)))
    ck(st, 'A,B ramified-quadratic spectra both (9,10,10,11)', rw_spec(6, *A, 2) == rw_spec(6, *B, 2) == (9, 10, 10, 11), (rw_spec(6, *A, 2), rw_spec(6, *B, 2)))
    ck(st, 'A quartic (19,19,20,22)', rw_spec(6, *A, 4) == (19, 19, 20, 22), rw_spec(6, *A, 4))
    ck(st, 'B quartic (18,20,21,21)', rw_spec(6, *B, 4) == (18, 20, 21, 21), rw_spec(6, *B, 4))
    ck(st, 'A,B lie in the congruence class', A in rw_class(6) and B in rw_class(6))
    ck(st, 'defect multiset at index 2 is {1,2,2,3}; centre 1 in A, 3 in B',
       sorted(12 - x for x in rw_spec(6, *A, 2)) == [1, 2, 2, 3] and cdiv(2 * A[0], 3) == 1 and cdiv(2 * B[0], 3) == 3)
    n2 = n32 = n4 = 0
    coll1 = coll2 = 0
    for e in range(1, 31):
        cls = rw_class(e)
        full = rw_class(e, congruence=False)
        for C, J in full:
            sp2 = rw_spec(e, C, J, 2)
            ck(st, 'quadratic decoder with known centre', dec2_known_centre(e, C, sp2) == J, (e, C, J))
            n2 += 1
            sp32 = rw_spec(e, C, J, 32)
            ck(st, 'degree-32 coarse inverse (no congruence used)', dec32(e, sp32) == [(C, J)], (e, C, J, dec32(e, sp32)))
            n32 += 1
        seen = {}
        for C, J in cls:
            sp4 = rw_spec(e, C, J, 4)
            ck(st, 'quartic spectra have four positive lengths', len(sp4) == 4, (e, C, J))
            ck(st, 'quartic decoder returns exactly the pair', dec4(e, sp4) == [(C, J)], (e, C, J, dec4(e, sp4)))
            ck(st, 'quartic spectrum injective on the class', sp4 not in seen, (e, C, J, seen.get(sp4)))
            seen[sp4] = (C, J)
            n4 += 1
        s1, s2 = {}, {}
        for C, J in cls:
            s1.setdefault(rw_spec(e, C, J, 1), []).append((C, J))
            s2.setdefault(rw_spec(e, C, J, 2), []).append((C, J))
        coll1 += sum(len(v) > 1 for v in s1.values())
        coll2 += sum(len(v) > 1 for v in s2.values())
    ck(st, 'index 1 and 2 spectra are not injective on the class (collisions exist)', coll1 > 0 and coll2 > 0, (coll1, coll2))
    # Centre defects at index 4 are 2 or 3 mod 4; the excluded smaller candidate (3k+1, 9k+5) breaks the congruence.
    ck(st, 'centre defects ceil(4C/3) are 2,3 mod 4', all(cdiv(4 * C, 3) % 4 in (2, 3) for C in range(1, 400) if C % 3))
    ck(st, 'l = 12k+7 decodes to (3k+1, 9k+5), violating J = C mod 3',
       all((3 * (4 * k + 2) // 4, 3 * (12 * k + 7) // 4) == (3 * k + 1, 9 * k + 5) and ((9 * k + 5) - (3 * k + 1)) % 3 != 0 for k in range(200)))
    # Without the congruence the quartic probe is not injective: (1,5) vs (2,+4) (cf. the post-pin follow-up).
    ck(st, 'without the congruence (1,5) and (2,' '4) collide at index 4 for every e >= 2',
       all(rw_spec(e, 1, 5, 4) == rw_spec(e, 2, 4, 4) for e in range(2, 31)))
    # Upper numbering inside the class: J > C gives J = 3D - 2C with D the inner break over F.
    ck(st, 'J = 3D - 2C reproduces A,B with D = 4, 5', 3 * 4 - 2 * 1 == 10 and 3 * 5 - 2 * 4 == 7)
    ck(st, 'every J = 3D - 2C > C satisfies J = C mod 3', all((3 * D - 2 * C - C) % 3 == 0 for C in range(1, 60) for D in range(C + 1, 80)))
    # Twin A separated tails: the quadratic decoder recovers (k, J); the base field does not.
    nt = 0
    for e in range(1, 13):
        for k in range(1, 5):
            for J in [0] + [j for j in range(1, e + 1) if j % 3]:   # Twin A setting: metric loss J/(3e) <= 1/3
                ck(st, 'Twin A quadratic decoder', twina_dec2(e, twina_len(e, k, J, 2)) == (k, J), (e, k, J))
                nt += 1
    ck(st, 'Twin A sharpness over pi^3=3: base lengths 2,2; quadratic 5,4',
       (twina_len(3, 1, 1, 1), twina_len(3, 1, 2, 1), twina_len(3, 1, 1, 2), twina_len(3, 1, 2, 2)) == (2, 2, 5, 4))
    RECEIPT['rw_arith'] = dict(quadratic_known_centre=n2, degree32=n32, quartic_class_pairs=n4, twinA_decoder=nt,
                               collisions_index1=coll1, collisions_index2=coll2)


# ----------------------------------------------------------------------------------------------------------
# Stage 4. Independent stable lattices (engine above) against formula (2) and the claimed tables.
# ----------------------------------------------------------------------------------------------------------
STRESS = None


def stress_families():
    Z = S.symbols('Z')
    return {
        (1, 4): (r_**-1, Z**2 - r_**-2, r_**5 + 1),
        (2, 8): (r_**-2, Z**2 - r_**-2, 1 - r_**2),
        (4, 7): (r_**-4, -Z**2 * r_ - r_**-2, r_ + 1),
        (1, 13): (r_**-1, -Z**2 / r_ - r_**-2, r_ + 1),
        (2, 11): (r_**-2, Z / r_ - r_**-2, r_ + 1),
        (1, 10): (r_**-1, Z / r_ - r_**-2, r_**2 + 1),
        (1, 0): (r_**-1, -r_**-2, r_**4 + 1),
        (2, 0): (r_**-2, -r_**-2, r_**4 + 1),
        (4, 0): (r_**-4, -r_**-2, r_**4 + 1),
        (5, 0): (r_**-5, -r_**-2, r_**4 + 1),
    }


def stage_rw_lattice():
    st = 'rw-lattice'
    rows = []

    def rec(label, breaks, tors, pred, secs, extra=None):
        rows.append(dict(label=label, breaks=[str(b) for b in breaks], torsion=list(tors), predicted=list(pred), seconds=round(secs, 2), **(extra or {})))
        ck(st, f'{label}: torsion equals prediction', tuple(tors) == tuple(pred), (tors, pred))

    # Q3 unit family (e = 1): C = 1, J in {0, 1}.
    for nm in ['Q0', 'Q0b', 'Q1', 'Q1b']:
        for m, sg in [(1, 1), (2, 1), (2, -1)]:
            t0 = time.time()
            T, discs, g, (C, J), vfs = case_Q(nm, m, sg)
            tors, _ = torsion(T, discs, g)
            rec(f'{nm} m={m}{"" if m == 1 else ("+" if sg > 0 else "-")}', (C, J), tors, rw_spec(1, int(C), int(J), m), time.time() - t0)
    # Twin A sharpness tail over pi^3 = 3.
    for vc in (1, 2):
        for m, sg in [(1, 1), (2, 1), (2, -1)]:
            t0 = time.time()
            T, discs, g, (_, J), vfs = case_twinA(vc, m, sg)
            tors, _ = torsion(T, discs, g)
            rec(f'TwinA v={"1" if vc == 1 else "1+pi"} m={m}{"" if m == 1 else ("+" if sg > 0 else "-")}', (J,), tors, (twina_len(3, 1, int(J), m),), time.time() - t0)
    # Lane 3 A and B: base, unramified quadratic, both ramified quadratics, tame quartic.
    claimed = {('A', 1): (4, 5, 5, 5), ('B', 1): (4, 5, 5, 5), ('A', 2): (9, 10, 10, 11), ('B', 2): (9, 10, 10, 11),
               ('A', 4): (19, 19, 20, 22), ('B', 4): (18, 20, 21, 21)}
    rep3 = git('show', f'{PINS["lane3"]}:{LANE3_REPORT}')
    trows = re.findall(r'^\| (A|B) \| [^|]+ \| [^|]+ \| \$\((\d+),(\d+)\)\$ \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \|$', rep3, re.M)
    parsed = {}
    for nm, c_, j_, t1, t2, t4 in trows:
        parsed[nm] = (int(c_), int(j_))
        for mm, cell in ((1, t1), (2, t2), (4, t4)):
            parsed[(nm, mm)] = tuple(int(v) for v in cell.split(','))
    ck(st, 'Lane 3 B1.5 table parsed from the pinned report equals the compared values',
       len(trows) == 2 and parsed.get('A') == (1, 10) and parsed.get('B') == (4, 7) and all(parsed.get(k) == v for k, v in claimed.items()), trows)
    for nm, CJ in (('A', (1, 10)), ('B', (4, 7))):
        for m, sg, unram in [(1, 1, False), (1, 1, True), (2, 1, False), (2, -1, False), (4, 1, False)]:
            t0 = time.time()
            T, discs, g, (C, J), vfs = case_AB(nm, m, sg, unram)
            ck(st, f'{nm}: generator valuations give (C,J) = {CJ}', (int(C), int(J)) == CJ, (C, J))
            tors, _ = torsion(T, discs, g)
            lab = f'{nm} m={m}{"u" if unram else ("" if m == 1 else ("+" if sg > 0 else "-"))}'
            rec(lab, (C, J), tors, rw_spec(6, *CJ, m), time.time() - t0, dict(vD_f=[str(v) for v in vfs]))
            ck(st, f'{lab}: equals the Lane 3 table entry', tuple(tors) == claimed[(nm, m)], tors)
    # Ten independently constructed (C, J) families over Q3(rho), rho^6 = 3.
    for key, (gm, s_expr, v0) in stress_families().items():
        for m, sg in [(1, 1), (2, 1), (2, -1), (4, 1)]:
            t0 = time.time()
            got = build(gm, s_expr, v0, m, sg)
            ck(st, f'family {key} builds with certified adapted basis', got is not None, key)
            T, discs, C, J = got
            ck(st, f'family {key}: breaks from generator valuations', (int(C), int(J)) == key, (C, J))
            tors, _ = torsion(T, discs, 5)
            rec(f'family {key} m={m}{"" if m == 1 else ("+" if sg > 0 else "-")}', (C, J), tors, rw_spec(6, *key, m), time.time() - t0)
    fam4 = {tuple(r['torsion']) for r in rows if r['label'].startswith('family') and 'm=4' in r['label']}
    ck(st, 'index-4 spectra of the ten families are pairwise distinct', len(fam4) == 10, len(fam4))
    RECEIPT['rw_lattice'] = rows
    return rows


# ----------------------------------------------------------------------------------------------------------
# Stage 5. Swan and Artin exponents of the genus-five Jacobians, two ways.
# ----------------------------------------------------------------------------------------------------------
def gf2_rank(rows):
    rows = [int(''.join(map(str, r)), 2) for r in rows if any(r)]
    rank = 0
    while rows:
        piv = max(rows)
        rows.remove(piv)
        if piv == 0:
            continue
        rank += 1
        top = piv.bit_length() - 1
        rows = [r ^ piv if (r >> top) & 1 else r for r in rows]
        rows = [r for r in rows if r]
    return rank


def fixed_dim_aug(perms, n=11):
    """dim of the fixed space of a permutation group on the augmentation module {x in F2^n : sum x = 0}."""
    rows = []
    for p in perms:
        for i in range(n):
            row = [0] * n
            row[i] ^= 1
            row[p[i]] ^= 1
            rows.append(row)
    rows.append([1] * n)
    return n - gf2_rank(rows)


def stage_swan():
    st = 'swan'
    # Regular action of C3 x C3 on the nine roots (i, j) -> index 3i + j; roots 9, 10 (from 1 + x^2) fixed.
    def perm(a, b):
        return [3 * ((i + a) % 3) + ((j + b) % 3) for i in range(3) for j in range(3)] + [9, 10]
    G = [perm(a, b) for a in range(3) for b in range(3)]
    H = [perm(0, b) for b in range(3)]
    codG, codH = 10 - fixed_dim_aug(G), 10 - fixed_dim_aug(H)
    ck(st, 'fixed-space codimensions 8 (whole wild group) and 6 (last C3)', (codG, codH) == (8, 6), (codG, codH))
    out = {}
    for nm, (C, J) in (('A', (1, 10)), ('B', (4, 7))):
        swan_filt = C * Fr(9, 9) * codG + (J - C) * Fr(3, 9) * codH
        # Different route: v_L(D_{L/F}) = 2(J+1) + 3*2(C+1); Artin(perm) = that; tame part 9 - 1 = 8.
        diff = 2 * (J + 1) + 3 * 2 * (C + 1)
        swan_diff = diff - 8
        D = Fr(J + 2 * C, 3)
        ck(st, f'{nm}: Swan by filtration equals Swan by different', swan_filt == swan_diff == 6 * C + 2 * J, (swan_filt, swan_diff))
        ck(st, f'{nm}: upper breaks (C, D) with D = C + (J-C)/3 integral', D.denominator == 1 and D == C + Fr(J - C, 3))
        out[nm] = dict(swan=int(swan_diff), artin=int(swan_diff) + 8, upper=(C, int(D)), inner_swan=2 * J, inner_artin=2 * J + 2)
    ck(st, 'Swan 26 vs 38; Artin 34 vs 46', (out['A']['swan'], out['B']['swan'], out['A']['artin'], out['B']['artin']) == (26, 38, 34, 46), out)
    ck(st, 'upper breaks (1,4) vs (4,5); inner Swan 20/14, Artin 22/16',
       out['A']['upper'] == (1, 4) and out['B']['upper'] == (4, 5) and (out['A']['inner_swan'], out['B']['inner_swan'], out['A']['inner_artin'], out['B']['inner_artin']) == (20, 14, 22, 16))
    # Different exponent of a cubic level with generator valuation -C/(3e) and unit derivative:
    # pi = beta^x rho^y with -C x + 3 y = 1 gives v(D) = 6y (+4C if x = -1) = 2(C+1) in upstairs units.
    for Cc in range(1, 200):
        if Cc % 3 == 0:
            continue
        x = 1 if (1 + Cc) % 3 == 0 else -1
        y = (1 + Cc * x) // 3
        ck(st, 'uniformizer exponents give different 2(C+1)', -Cc * x + 3 * y == 1 and 6 * y + (4 * Cc if x == -1 else 0) == 2 * (Cc + 1), Cc)
    # Unit derivatives in A and B (valuations with v(3) = 1, v(rho) = 1/6, v(beta) = -C/18, v(s) >= -1/3).
    for nm, C in (('A', 1), ('B', 4)):
        vb = Fr(-C, 18)
        ck(st, f'{nm}: v(3 beta^2) > 0, v(2*3c*beta) > 0, v(3c^2) > 0 so v(H\'(beta)) = 0',
           1 + 2 * vb > 0 and (1 - Fr(2, 6)) + vb > 0 and 1 - Fr(4, 6) > 0)
        ck(st, f'{nm}: v(3 t^2) >= 1 - 2/3 > 0 so v(I\'(t)) = 0', 1 + 2 * Fr(-1, 3) > 0)
    rep3 = git('show', f'{PINS["lane3"]}:{LANE3_REPORT}')
    phrases = ['**26 versus 38**', '**34 versus 46**', '$(1,4)$ versus $(4,5)$', 'Swan exponents **20 and 14**', 'Artin exponents **22 and 16**']
    ck(st, 'the compared values are the ones printed in Lane 3 B1.5/B1.7', all(ph in rep3 for ph in phrases), [ph for ph in phrases if ph not in rep3])
    RECEIPT['swan'] = out


# ----------------------------------------------------------------------------------------------------------
# Stage 6. Degree-four transport C_a <- Y -> D (Lane 3 B2): classification arithmetic, receiver, bounds.
# ----------------------------------------------------------------------------------------------------------
def logh_q(q):
    q = Fr(q)
    return math.log(max(abs(q.numerator), abs(q.denominator)))


def stage_deg4():
    st = 'deg4'
    x, u, w, a, X = S.symbols('x u w a X')
    fa = x * (x - 1) * (x - 2) * (x - 3) * (x - a)
    ck(st, 'disc_x f_a = 144 prod (a-i)^2', S.expand(S.discriminant(fa, x) - 144 * S.prod([(a - i)**2 for i in range(4)])) == 0)
    # Riemann-Hurwitz: g_Y = n + 1 and k(d-1) < n (equality and k = 1 excluded) leave three triples for n <= 4.
    trip = sorted((n, k, d) for n in range(1, 5) for k in range(2, 5) for d in range(2, 6) if k * (d - 1) < n)
    ck(st, 'n <= 4 leaves (3,2,2), (4,2,2), (4,3,2)', trip == [(3, 2, 2), (4, 2, 2), (4, 3, 2)], trip)

    def parts(n, allowed):
        if n == 0:
            return [()]
        return [(p,) + r for p in allowed if p <= n for r in parts(n - p, [q for q in allowed if q <= p])]
    defect = lambda pt: sum(p - 1 for p in pt)
    need = lambda n, gD=2: 2 * gD - 2 + 2 * n
    ck(st, '(3,2): at most 6 < 8 available defect', 6 * max(defect(p) for p in parts(3, [1, 2])) == 6 < need(3) == 8)
    ck(st, '(4,3): at most 4 totally ramified values x 2 = 8 < 10',
       (2 * 2 - 2 + 2 * 3) // 2 == 4 and 4 * max(defect(p) for p in parts(4, [1, 3])) == 8 < need(4) == 10)
    combos = set()
    for nval in range(1, 7):
        for choice in itertools.combinations_with_replacement(parts(4, [1, 2]), nval):
            if sum(defect(p) for p in choice) == 10:
                combos.add(tuple(sorted(c for c in choice if defect(c))))
    ck(st, '(4,2): defect 10 on <= 6 values is 5 doubles or 4 doubles + 2 singles',
       combos == {((2, 2),) * 5, ((2, 1, 1),) * 2 + ((2, 2),) * 4}, combos)
    # Klein-four markings of the five fixed labels.
    cols = [(1, 0), (0, 1), (1, 1)]
    assigns = [c for c in itertools.product(cols, repeat=5) if sum(v[0] for v in c) % 2 == 0 and sum(v[1] for v in c) % 2 == 0]
    full = [c for c in assigns if len(set(c)) == 3]
    ck(st, '60 ordered assignments, multiplicities (3,1,1), 10 classes', len(full) == 60 and all(sorted(c.count(v) for v in cols) == [1, 1, 3] for c in full) and len(full) // 6 == 10, len(full))
    ck(st, 'Klein-four cover branched at 5 points with index 2 has genus 2', Fr(4 * (-2) + 5 * 2 * 1, 2) + 1 == 2)

    def cross(p):
        z1, z2, z3, z4 = p
        if z4 == S.oo:
            return (z1 - z3) / (z2 - z3)
        return (z1 - z3) * (z2 - z4) / ((z1 - z4) * (z2 - z3))
    jl = lambda l: 256 * (1 - l + l**2)**3 / (l**2 * (1 - l)**2)
    labs = [S.Integer(0), S.Integer(1), S.Integer(2), S.Integer(3), S.oo]
    js = [S.Rational(S.simplify(jl(cross([q for q in labs if q != o])))) for o in labs]
    ck(st, 'omit-one j-invariants 1728, 21952/9, 21952/9, 1728, 35152/9', js == [1728, S.Rational(21952, 9), S.Rational(21952, 9), 1728, S.Rational(35152, 9)], js)
    # Fixed receiver D and the maps.
    xx = 3 * u**2 / (u**2 - 1)
    ck(st, 'x-1, x-2, x-3 in u', all(S.simplify(e) == 0 for e in [xx - 1 - (2 * u**2 + 1) / (u**2 - 1), xx - 2 - (u**2 + 2) / (u**2 - 1), xx - 3 - 3 / (u**2 - 1)]))
    vv = S.sqrt(3 * (u**2 - 1) * (2 * u**2 + 1) * (u**2 + 2))
    y1, y2 = vv * u / (u**2 - 1)**2, vv / (u**2 - 1)**2
    al, be = xx * (xx - 1) * (xx - 2), (xx - 1) * (xx - 2) * (xx - 3)
    ck(st, 'y1^2 = alpha, y2^2 = beta on D', S.simplify(y1**2 - al) == 0 and S.simplify(y2**2 - be) == 0)
    ck(st, '(x-1, y1), (x-2, y2) on E1: Y^2 = X^3 - X', S.simplify(y1**2 - ((xx - 1)**3 - (xx - 1))) == 0 and S.simplify(y2**2 - ((xx - 2)**3 - (xx - 2))) == 0)
    dx = S.diff(xx, u)
    ck(st, 'pullbacks of dX/2Y are -3 du/v and -3u du/v', S.simplify(dx / (2 * y1) + 3 / vv) == 0 and S.simplify(dx / (2 * y2) + 3 * u / vv) == 0)
    G = (u**2 - 1) * w**2 - 3 * (2 * u**2 + 1) * (u**2 + 2)
    PG = S.Poly(G, u, w)
    ck(st, 'receiver (10): total degree 4, max |coefficient| 15', PG.total_degree() == 4 and max(abs(c) for c in PG.coeffs()) == 15, PG.coeffs())
    ck(st, 'w = v/(u^2-1) satisfies (10)', S.simplify(G.subs(w, vv / (u**2 - 1))) == 0)
    h6 = 3 * (2 * u**2 + 1) * (u**2 + 2) * (u**2 - 1)
    ck(st, 'coefficients coprime; ratio has six simple odd places (genus two)', S.gcd(u**2 - 1, 3 * (2 * u**2 + 1) * (u**2 + 2)) == 1 and S.Poly(h6, u).degree() == 6 and S.discriminant(h6, u) != 0)
    # Height inequalities (8): h(a - i) <= h(a) + log(1 + i), hence S(a) <= 5H + log 24.
    rnd = random.Random(20261212)
    for _ in range(400):
        q = Fr(rnd.randint(-10**6, 10**6), rnd.randint(1, 10**6))
        for i in range(4):
            ck(st, 'h(a-i) <= h(a) + log(1+i)', logh_q(q - i) <= logh_q(q) + math.log(1 + i) + 1e-12, (q, i))
        Sa = 0.0
        for p in S.primerange(5, 2000):
            hits = (q.denominator % p == 0) or any((q.numerator - i * q.denominator) % p == 0 for i in range(4))
            if hits:
                Sa += math.log(p)
        ck(st, 'S(a) <= h(a) + sum h(a-i) <= 5h(a) + log 24', Sa <= logh_q(q) + sum(logh_q(q - i) for i in range(4)) + 1e-9 <= 5 * logh_q(q) + math.log(24) + 1e-9, q)
    # (9): local different bounds.
    Dstar = Fr(11, 4) * mp.log(2) + mp.log(3) / 2
    for ep in range(1, 40):
        for e1 in (1, 2, 4):
            loc = (1 - Fr(1, e1) + ep * {1: 0, 2: 1, 4: 2}[e1])
            ck(st, 'at 2: 1 - 1/e\' + e_p v2(e\') <= e_p (3/4 + 2)', loc <= ep * (Fr(3, 4) + 2), (ep, e1))
    ck(st, 'at 3 (tame, e\' <= 2): 1 - 1/2 = 1/2', 1 - Fr(1, 2) == Fr(1, 2))
    RECEIPT['deg4_Dstar'] = float(Dstar)
    # (11) and absorption into the printed quintic coefficient 5^M (M = 2^420, b = 2^55); logs base 2.
    Mexp, bexp = 2**420, 2**55
    c0 = math.log(15) + (5 * math.log(7) + math.log(24)) / 2 + float(Dstar)
    ck(st, '1 + log(4d) <= 3(1 + log d)', all(1 + math.log(4 * d) <= 3 * (1 + math.log(d)) for d in range(1, 10**4)))
    ck(st, 'constant c0 < 12 in the bracket bound', c0 < 12, c0)
    # Both heights <= (5 (c0 + 6 + 3^b) + 10) 4^M W <= 2^(2b+10) 4^M W; compare log2 with log2(3) < 1.6.
    ck(st, '5(3^b + 18) + 10 <= 6 * 3^b <= 2^(2b+10)', 100 <= 3**5 and math.log2(6) + bexp * math.log2(3) <= 2 * bexp + 10)
    ck(st, '(5/4)^4 > 2 and M > 4(2b + 10), so 2^(2b+10) 4^M <= 5^M', Fr(5, 4)**4 > 2 and Mexp > 4 * (2 * bexp + 10))
    ck(st, 'h(a) <= 2 H0 + log 7 from the x^4/x^5 ratio a + 6', S.expand(S.Poly(fa, x).coeff_monomial(x**4) + (a + 6)) == 0)
    # Real cost example: x = q prime, y = prod (q - i), a = q - y.
    for q in list(S.primerange(5, 400)):
        y = q * (q - 1) * (q - 2) * (q - 3)
        aa = q - y
        ck(st, 'P = (q, prod(q-i)) lies on C_a with a = q - y', y * y == q * (q - 1) * (q - 2) * (q - 3) * (q - aa))
        ck(st, 'a hits mark 0 at q, so T(P) >= log q; h(a) = 4 log q + O(1)', aa % q == 0 and abs(math.log(abs(aa)) - 4 * math.log(q)) < 2, q)
    RECEIPT['deg4'] = dict(triples=trip, assignments=len(full), j=[str(j) for j in js], Dstar=float(Dstar))


# ----------------------------------------------------------------------------------------------------------
# Stage 7. Cluster 7 (Lane 3 B3): fibre algebra and exponent arithmetic.
# ----------------------------------------------------------------------------------------------------------
def stage_cluster7():
    st = 'cluster7'
    x, y, z, s, p, w = S.symbols('x y z s p w')
    Q = x * (x - s)**2 - 4 * p
    zz = s - x - y
    expr = (x * (y - zz))**2 - x * Q.subs(p, x * y * zz)
    ck(st, 'w^2 = x Q(x) for w = x(y - z)', S.expand(expr) == 0)
    ww = S.sqrt(x * Q)
    yy, z2 = (s - x + ww / x) / 2, (s - x - ww / x) / 2
    ck(st, 'ordered inverse recovers x + y + z = s, xyz = p', S.simplify(x + yy + z2 - s) == 0 and S.simplify(x * yy * z2 - p) == 0)
    ck(st, 'disc Q = +16 p (s^3 - 27 p)', S.expand(S.discriminant(Q, x) - 16 * p * (s**3 - 27 * p)) == 0)
    Xc, Yc = -4 * p / x, -4 * p * ww / x**2
    ck(st, 'X = -4p/x, Y = -4p(y-z)/x gives Y^2 = X^3 + s^2 X^2 + 8spX + 16p^2', S.simplify(Yc**2 - (Xc**3 + s**2 * Xc**2 + 8 * s * p * Xc + 16 * p**2)) == 0)
    a1, a2, a3, a4, a6 = 0, s**2, 0, 8 * s * p, 16 * p**2
    b2, b4, b6 = a1**2 + 4 * a2, 2 * a4 + a1 * a3, a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    Dl = -b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    ck(st, 'j = s^3 (s^3 - 24p)^3 / (p^3 (s^3 - 27p))', S.simplify(c4**3 / Dl - s**3 * (s**3 - 24 * p)**3 / (p**3 * (s**3 - 27 * p))) == 0)
    ex = {0: ((1, 1), (1, 2)), 1: ((0, Fr(1, 4)), (2, Fr(1, 4))), 2: ((13, 36), (7, 9))}
    for r, ((s1, p1), (s2, p2)) in ex.items():
        Q1 = S.Poly(x * (x - s1)**2 - 4 * S.Rational(p1), x)
        Q2 = S.Poly(x * (x - s2)**2 - 4 * S.Rational(p2), x)
        ck(st, f'common-root example r = {r}', S.gcd(Q1, Q2).degree() == r)
        g3 = (6 - 2 * r) // 2 - 1
        ck(st, f'fibre-product genus 4 - r for r = {r}', 1 + 1 + g3 == 4 - r)
    ck(st, 'root triples 1,9,16 and 1,9,4', sorted(S.Poly(x * (x - 13)**2 - 144, x).all_roots()) == [1, 9, 16] and sorted(S.Poly(x * (x - 7)**2 - 36, x).all_roots()) == [1, 4, 9])
    k = 2
    vals = dict(balanced=1 + Fr(1, 4 * k), plain=1 + Fr(1, 6 * k), asym_plain=1 - Fr(1, 6 * k), anchored_U=Fr(5 * k, 5 * k + 1),
                simultaneous=1 - Fr(1, 4 * k + 2), ratio_power=Fr(k + 1, 2 * k + 1), perfect_balanced=1 + Fr(1, 4), perfect_anchor=Fr(5, 6))
    ck(st, 'k = 2 exponents 9/8, 13/12, 11/12, 10/11, 9/10, 3/5, 5/4, 5/6',
       [vals[n] for n in ['balanced', 'plain', 'asym_plain', 'anchored_U', 'simultaneous', 'ratio_power', 'perfect_balanced', 'perfect_anchor']]
       == [Fr(9, 8), Fr(13, 12), Fr(11, 12), Fr(10, 11), Fr(9, 10), Fr(3, 5), Fr(5, 4), Fr(5, 6)], vals)
    ck(st, 'k = 2 is optimal among k >= 2 for (21) and (22)', all(1 + Fr(1, 4 * kk) <= Fr(9, 8) and 1 - Fr(1, 4 * kk + 2) >= Fr(9, 10) for kk in range(2, 65)))
    ck(st, 'Carbon upgrade rejected: 9/8 < 5/4 (Elekes) and loss 9/10 > 3/4', Fr(9, 8) < Fr(5, 4) and Fr(9, 10) > Fr(3, 4))
    # (22) algebra at a = b = c = N: N^2 (T^2/N)^(1/k) <= N^2 (N/T)^4 gives T <= N^(1 - 1/(4k+2)).
    ck(st, '(22) exponent algebra', all(Fr(4 * kk + 1, kk) / Fr(4 * kk + 2, kk) == 1 - Fr(1, 4 * kk + 2) for kk in range(1, 50)))
    e = {2: Fr(2)}
    for h in range(3, 61):
        e[h] = Fr(3, 2) + e[h - 1] / 2
        ck(st, '(23) recursion gives 3 - 2^(2-h)', e[h] == 3 - Fr(1, 2**(h - 2)), h)
    ck(st, '(23) joint exponent 5/2 at h = 3', e[3] == Fr(5, 2))
    for h in range(3, 51):
        for kk in range(2, 33):
            ck(st, 'optimistic h-fold: balanced < 5/4 and loss > 3/4', 1 + Fr(h - 2, 2 * kk * (h - 1)) < Fr(5, 4) and 1 - Fr(h - 2, (2 * h - 2) * kk + 2) > Fr(3, 4), (h, kk))
    RECEIPT['cluster7'] = {n: str(v) for n, v in vals.items()}


# ----------------------------------------------------------------------------------------------------------
# Stage 8. Twin A Frey transfer, Bolza dyadic lattice and the scalar boundary obstruction.
# ----------------------------------------------------------------------------------------------------------
def beta2(f, g, h, n, R):
    """Least l2 norm of coefficient jets (A, B) with f A + g B = h mod z^n after z -> R z (real rational data)."""
    z = S.symbols('z')

    def block(t):
        P = S.Poly(S.expand(t.subs(z, R * z)), z)
        return S.Matrix(n, n, lambda i, j: P.nth(int(i - j)) if i >= j else 0)
    M = block(f).row_join(block(g))
    b = block(h)[:, 0]
    Gm = M * M.T
    val = (b.T * Gm.inv() * b)[0]
    det_ok = (Gm + b * b.T).det() == Gm.det() * (1 + val)
    xmin = M.T * Gm.inv() * b
    return val, det_ok, (M * xmin == b) and (xmin.T * xmin)[0] == val


def stage_twina_extras():
    st = 'twinA-extras'
    u, v, Xs, A, B = S.symbols('u v X A B')
    b = v * (u - v) * (u - 2 * v)
    c = u * (u - 3 * v) * (2 * u - 3 * v)
    q = u**2 - 3 * u * v + 3 * v**2
    U, V, W = 27 * b**2, c**2, 4 * q**3
    ck(st, 'Eisenstein cube identity 27 b^2 + c^2 = 4 q^3', S.expand(U + V - W) == 0)
    # 2-isogeny of y^2 = X(X^2 + A X + B) by (0,0): X(X^2 - 2A X + A^2 - 4B).
    f = Xs * (Xs**2 + A * Xs + B)
    At, Bt = -2 * A, A**2 - 4 * B
    xt = Xs + A + B / Xs
    ck(st, 'isogeny map lands on the quotient curve', S.simplify(f * (1 - B / Xs**2)**2 - xt * (xt**2 + At * xt + Bt)) == 0)
    sub = {A: V - U, B: -U * V}
    disc_q = S.factor(16 * S.discriminant(Xs * (Xs**2 + At * Xs + Bt), Xs).subs(sub))
    c4_q = S.expand(16 * (At**2 - 3 * Bt).subs(sub))
    ck(st, 'quotient Delta* = -256 U V W^4', S.expand(disc_q + 256 * U * V * W**4) == 0)
    ck(st, 'quotient c4* = 16 (U^2 - 14 U V + V^2)', S.expand(c4_q - 16 * (U**2 - 14 * U * V + V**2)) == 0)
    Cc = S.expand((4 * (V - U)**2 - 3 * W**2).subs(v, 1))
    Dd = [S.expand(t.subs(v, 1)) for t in (U, V, W)]
    res = S.resultant(Cc, Dd[0], u) * S.resultant(Cc, Dd[1], u) * S.resultant(Cc, Dd[2], u)**4
    ck(st, 'Res(c4-part, U V W^4) = 2^232 3^216 up to sign', S.factorint(abs(res)) == {2: 232, 3: 216}, S.factorint(abs(res)))
    ck(st, 'margin 36 - 11s/2 = 1/4 at s = 13/2; positive iff s < 72/11', 36 - Fr(11, 2) * Fr(13, 2) == Fr(1, 4) and 36 - Fr(11, 2) * Fr(72, 11) == 0)
    # Bolza y^2 = x^5 - x, t = x - 1, s = sqrt 2, eta = dx/2y.
    x, t, Uu = S.symbols('x t U')
    sq = S.sqrt(2)
    p = x**5 - x
    phi = (x + 1) / (x - 1)
    ck(st, 'phi*(x^5 - x) = 8 (x^5 - x)/(x-1)^6', S.simplify(p.subs(x, phi) - 8 * p / (x - 1)**6) == 0)
    # y o phi = 2 sqrt2 y/(x-1)^3, so phi* eta = phi'(x)(x-1)^3/(2 sqrt2) eta = -(t/s) eta.
    ck(st, 'phi* eta = -(t/s) eta and phi*(t eta/s) = -eta', S.simplify(S.diff(phi, x) * (x - 1)**3 / (2 * sq) + (x - 1) / sq) == 0
       and S.simplify(((phi - 1) / sq) * (-(x - 1) / sq) + 1) == 0)
    # iota: x -> i x, y -> zeta8 y: eta -> zeta8 eta, t eta/s -> zeta8 ((i-1)/s eta + i t eta/s).
    ck(st, 'iota* (t eta/s) coefficient check', S.simplify((S.I * x - 1) / sq - ((S.I - 1) / sq + S.I * (x - 1) / sq)) == 0)
    ck(st, '((i-1)/sqrt2)^2 = -i (a unit with residue 1)', S.expand(((S.I - 1) / sq)**2) == -S.I)
    Am, Bm = ((0, 1), (1, 0)), ((1, 1), (0, 1))
    mul2 = lambda P, Q: tuple(tuple(sum(P[i][k] * Q[k][j] for k in range(2)) % 2 for j in range(2)) for i in range(2))
    grp = {((1, 0), (0, 1))}
    for _ in range(6):
        grp |= {mul2(g, h) for g in grp for h in (Am, Bm)}
    inv_lines = [l for l in [(1, 0), (0, 1), (1, 1)] if all(tuple(sum(g[i][k] * l[k] for k in range(2)) % 2 for i in range(2)) == l for g in (Am, Bm))]
    ck(st, 'residual group GL2(F2) of order 6 with no invariant line', len(grp) == 6 and not inv_lines)
    ck(st, 'B - I has kernel <e1> only, which A moves (absolute irreducibility)', tuple(Am[i][0] for i in range(2)) == (0, 1) and Bm != ((1, 0), (0, 1)))
    ck(st, 'rank(1 + swap) mod 2 = 1', gf2_rank([[1, 1], [1, 1]]) == 1)
    for aa in (sq, -sq):
        uu = t + 2 / t
        fU = (Uu + 2) * (Uu + 3) * (Uu + 2 * aa)
        ck(st, 'leg map V^2 = (U+2)(U+3)(U+2a) with V = y (t+a)/t^2', S.simplify(fU.subs(Uu, uu) - p.subs(x, t + 1) * (t + aa)**2 / t**4) == 0)
        ck(st, 'pullback dU/2V = (t - a) eta', S.simplify(S.diff(uu, t) * t**2 / (t + aa) - (t - aa)) == 0)
        a2, a4, a6 = [S.expand(fU).coeff(Uu, j) for j in (2, 1, 0)]
        d = S.expand(16 * S.discriminant(fU, Uu))
        cc4 = S.expand(16 * (a2**2 - 3 * a4))
        ck(st, 'leg j = 8000', S.simplify(cc4**3 / d) == 8000)
        ck(st, 'leg Delta = 16 (3-2a)^2 (2-2a)^2', S.expand(d - 16 * (3 - 2 * aa)**2 * (2 - 2 * aa)**2) == 0)
    # v_2 in Q2(sqrt2), v(2) = 1: N(3 - 2 sqrt2) = 1, N(2 - 2 sqrt2) = -4, so v(Delta) = 4 + 2*0 + 2*1 = 6.
    ck(st, 'norms give v(Delta_leg) = 6, Neron scale 1/2', S.expand((3 - 2 * sq) * (3 + 2 * sq)) == 1 and S.expand((2 - 2 * sq) * (2 + 2 * sq)) == -4)
    ck(st, 'elliptic columns (-1,1),(1,1) on (2 eta, sqrt2 t eta): det -2, elementary valuations (0,1)', S.Matrix([[-1, 1], [1, 1]]).det() == -2)
    # Genus-two discriminant: Delta = 2^-12 disc_6(4 f) = -2^16; cost of the claimed lattice vs (eta, x eta) is 3/2.
    disc6 = 4**2 * S.discriminant(4 * (x**5 - x), x)
    ck(st, 'Bolza Delta = -2^16', S.Rational(disc6, 2**12) == -2**16, disc6)
    ck(st, 'claimed lattice has cost 3/2 < 16/10, consistent only with non-smooth stable reduction', Fr(3, 2) < Fr(16, 10))
    # Scalar boundary obstruction (boundary.py): equal boundary moduli, different energies.
    z, R = S.symbols('z R', positive=True)
    fz = 1 - R * z
    gm, gp = fz * (1 + z / R), (1 + R * z) * (1 - z / R)
    ck(st, 'gm(z) gm(1/z) = gp(z) gp(1/z)', S.simplify(gm * gm.subs(z, 1 / z) - gp * gp.subs(z, 1 / z)) == 0)
    bb = 1 / gp.subs(z, 1 / R)
    aa = S.cancel((1 - gp * bb) / fz)
    ck(st, 'Bezout f a + gp b = 1 with a polynomial in z', S.cancel(fz * aa + gp * bb) == 1 and S.denom(S.cancel(aa)).free_symbols <= {R})
    zz = S.symbols('z')
    energies = []
    for n, N in ((4, 2), (8, 3), (16, 4)):
        f_, m_, p_ = (S.sympify(qq).subs({R: N}).subs(z, zz) for qq in (fz, gm, gp))
        low, ok1, ok1b = beta2(f_, p_, S.Integer(1), n, 1)
        hi, ok2, ok2b = beta2(f_, m_, S.Integer(1), n, 1)
        ck(st, f'(n,N)=({n},{N}): determinant identity and minimal-norm solution', ok1 and ok2 and ok1b and ok2b)
        ck(st, f'(n,N)=({n},{N}): safe energy < 2 and shared energy >= sum N^(2j)/4', low < 2 and hi >= Fr(sum(N**(2 * j) for j in range(n)), 4), (low, hi))
        energies.append((n, N, float(low), float(hi)))
    RECEIPT['twinA_extras'] = dict(frey_resultant='2^232 3^216', bolza_disc='-2^16', energies=energies)


# ----------------------------------------------------------------------------------------------------------
# Stage 9. Binary icosahedral group SL(2,5): the order-20 inductions (Lane 1 B1).
# ----------------------------------------------------------------------------------------------------------
def sl25():
    G = [((a, b), (c, d)) for a in range(5) for b in range(5) for c in range(5) for d in range(5) if (a * d - b * c) % 5 == 1]
    mul = lambda X, Y: tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) % 5 for j in range(2)) for i in range(2))
    inv = lambda X: ((X[1][1], (-X[0][1]) % 5), ((-X[1][0]) % 5, X[0][0]))
    return G, mul, inv


def stage_a5():
    st = 'sl25'
    G, mul, inv = sl25()
    I2 = ((1, 0), (0, 1))
    mI = ((4, 0), (0, 4))
    ck(st, '|SL(2,5)| = 120', len(G) == 120)

    def order(g):
        k, x = 1, g
        while x != I2:
            x, k = mul(x, g), k + 1
        return k
    H = [g for g in G if g[1][0] == 0]
    ck(st, 'Borel subgroup H of order 20, index 6', len(H) == 20)
    ck(st, 'H nonabelian', any(mul(x, y) != mul(y, x) for x in H for y in H))
    comm = {mul(mul(x, y), mul(inv(x), inv(y))) for x in H for y in H}
    D = set(comm)
    while True:
        new = {mul(x, y) for x in D for y in D} | D
        if new == D:
            break
        D = new
    ck(st, 'derived group C5 (unipotents), abelianization C4', len(D) == 5 and all(g[0][0] == 1 and g[1][1] == 1 for g in D))
    dlog = {1: 0, 2: 1, 4: 2, 3: 3}

    def chi(k):
        return lambda h: 1j ** (k * dlog[h[0][0]]) if h in Hset else 0
    Hset = set(H)

    def induce(ch, sub):
        return {g: sum(ch(mul(mul(inv(x), g), x)) for x in G) / len(sub) for g in G}
    inner = lambda f1, f2: sum(f1[g] * f2[g].conjugate() for g in G) / 120
    u1, u2 = ((1, 1), (0, 1)), ((1, 2), (0, 1))
    cls_u1 = {mul(mul(x, u1), inv(x)) for x in G}
    c5a, c5b = 2 * math.cos(2 * math.pi / 5), 2 * math.cos(4 * math.pi / 5)

    def a_char(g, swap=False):
        n = order(g)
        base = {1: 2, 2: -2, 4: 0, 3: -1, 6: 1}
        if n in base:
            return complex(base[n])
        if n == 5:
            first = g in cls_u1
            return complex((c5a if first else c5b) if not swap else (c5b if first else c5a))
        return -a_char(mul(mI, g), swap)
    a = {g: a_char(g) for g in G}
    b = {g: a_char(g, True) for g in G}
    ck(st, 'a is consistent with a 2-dim representation: a(g^2) = a(g)^2 - 2', all(abs(a[mul(g, g)] - (a[g]**2 - 2)) < 1e-9 for g in G))
    ck(st, 'a, b irreducible and distinct', abs(inner(a, a) - 1) < 1e-9 and abs(inner(b, b) - 1) < 1e-9 and abs(inner(a, b)) < 1e-9)
    c = {g: a[g]**3 - 2 * a[g] for g in G}          # Sym^3 a, the 4_s
    sym2 = {g: a[g]**2 - 1 for g in G}              # 3_b
    ck(st, 'c = Sym^3 a irreducible of degree 4; a * 3_b = a + c',
       abs(inner(c, c) - 1) < 1e-9 and abs(c[I2] - 4) < 1e-9 and all(abs(a[g] * sym2[g] - (a[g] + c[g])) < 1e-9 for g in G))
    inds = {}
    for k in (1, 3):
        d = induce(chi(k), H)
        inds[k] = d
        ck(st, f'Ind_H^G of the order-4 character k={k}: degree 6, norm 1, value -6 at -I',
           abs(d[I2] - 6) < 1e-9 and abs(inner(d, d) - 1) < 1e-9 and abs(d[mI] + 6) < 1e-9)
        ck(st, f'k={k}: no a, b or c constituent (so not 2a + 4s)', all(abs(inner(d, x)) < 1e-9 for x in (a, b, c)))
    ck(st, 'both order-4 characters induce the same irreducible six', all(abs(inds[1][g] - inds[3][g]) < 1e-9 for g in G))
    dsix = inds[1]
    # C10 lines: induce faithful odd characters of <-u1>.
    g10 = mul(mI, u1)
    C10 = [I2]
    while len(C10) < 10:
        C10.append(mul(C10[-1], g10))
    pos = {h: j for j, h in enumerate(C10)}
    c10 = {}
    for k in (1, 3, 7, 9):
        lam = (lambda kk: (lambda h: cmath.exp(2j * math.pi * kk * pos[h] / 10) if h in pos else 0))(k)
        ind = induce(lam, C10)
        mult = tuple(round(inner(ind, x).real) for x in (a, b, c, dsix))
        recon = all(abs(ind[g] - (mult[0] * a[g] + mult[1] * b[g] + mult[2] * c[g] + mult[3] * dsix[g])) < 1e-9 for g in G)
        ck(st, f'C10 character k={k} induces a sum of a, b, c, d with d once', recon and mult[3] == 1, mult)
        c10[k] = mult
    ck(st, 'some C10 line gives exactly a + c + d', (1, 0, 1, 1) in c10.values(), c10)
    RECEIPT['sl25'] = dict(order4_inductions='irreducible six (norm 1, value -6 at -I)', c10={str(k): v for k, v in c10.items()})


# ----------------------------------------------------------------------------------------------------------
# Stage 10. The virtual Brauer counterfamily V = chi_-3 + chi_13 + chi_-39 - 1 (Lane 1 B1).
# ----------------------------------------------------------------------------------------------------------
def kron(D, n):
    if D == -3:
        return [0, 1, -1][n % 3]
    if D == 13:
        return int(S.jacobi_symbol(n % 13, 13)) if n % 13 else 0
    if D == -39:
        return kron(-3, n) * kron(13, n)
    raise ValueError(D)


def kron_fd(D, n):
    """Kronecker symbol (D/n), n >= 0, for a fundamental discriminant D (the primitive character of conductor |D|)."""
    if n == 0:
        return 1 if abs(D) == 1 else 0
    if gcd(D, n) != 1:
        return 0
    val = 1
    while n % 2 == 0:
        n //= 2
        val *= 1 if D % 8 in (1, 7) else -1
    return val * (int(S.jacobi_symbol(D % n, n)) if n > 1 else 1)


def eta(q, j):
    """Character mod q (prime 5 or 7) sending the primitive root g to exp(2 pi i j/(q-1))."""
    g = {5: 2, 7: 3}[q]
    lg = {pow(g, k, q): k for k in range(q - 1)}
    return lambda n: 0 if n % q == 0 else cmath.exp(2j * math.pi * j * lg[n % q] / (q - 1))


def gauss(ch, f):
    return sum(ch(x) * cmath.exp(2j * math.pi * x / f) for x in range(1, f))


def root_number(ch, f):
    par = 0 if abs(ch(f - 1) - 1) < 1e-9 else 1
    return gauss(ch, f) / ((1j ** par) * math.sqrt(f)), par


EXPECTED_TABLE = {0: (None, 2896, 3418, 1011), 1: (1167, 2466, 1478, 39), 2: (4221, 1320, 2102, 3400), 3: (52, 819, 1764, 310)}


def stage_virtual():
    st = 'virtual'
    mp.mp.dps = 30
    rho1 = mp.zetazero(1)
    ck(st, 'rho_1 = 1/2 + 14.1347...i', abs(rho1.imag - mp.mpf('14.134725141734693790457251983562470270784257115699')) < mp.mpf(10)**-25)
    ck(st, 'Kronecker (13/3) = (-3/13) = 1', S.jacobi_symbol(13 % 3, 3) == 1 and S.jacobi_symbol((-3) % 13, 13) == 1)
    X = S.symbols('X')
    for p in S.primerange(2, 400):
        cs = [kron(D, p) for D in (-3, 13, -39)]
        num = S.expand(S.prod([1 - c_ * X for c_ in cs]))
        if p in (3, 13):
            ck(st, f'local factor 1 at {p}', S.expand(num - (1 - X)) == 0, cs)
            continue
        sg = 1 if cs == [1, 1, 1] else -1
        ck(st, f'good factor (1 - sigma X)^2 at {p}, trace 2 sigma', S.expand(num - (1 - sg * X)**2 * (1 - X)) == 0 and sum(cs) - 1 == 2 * sg, (p, cs))
    vals = {}
    for j in range(4):
        e = eta(5, j)
        row = []
        for col, D in enumerate((None, -3, 13, -39)):
            if D is None:
                f = 5 if j else 1
                ch = (lambda n, e=e: e(n)) if j else (lambda n: 1)
            else:
                f = abs(D) * (5 if j else 1)
                ch = (lambda n, e=e, D=D, j=j: kron(D, n) * (e(n) if j else 1))
            L = mp.dirichlet(rho1, [ch(n) for n in range(f)]) if f > 1 else mp.zeta(rho1)
            row.append(abs(L))
            exp_ = EXPECTED_TABLE[j][col]
            if exp_ is None:
                ck(st, 'zeta(rho_1) = 0 (the dash)', abs(L) < mp.mpf(10)**-20, abs(L))
            else:
                ck(st, f'|L(rho_1)| floor in thousandths, row {j} col {col}', int(mp.floor(1000 * abs(L))) == exp_, (j, col, float(abs(L))))
        vals[j] = [float(x) for x in row]
    zp = mp.zeta(rho1, derivative=1)
    num0 = 1
    for D in (-3, 13, -39):
        num0 *= mp.dirichlet(rho1, [kron(D, n) for n in range(abs(D))])
    ck(st, 'ord L(V) at rho_1 = -1: simple zeta zero, nonzero numerator', abs(zp) > 0.5 and abs(num0) > 1)
    ck(st, 'all three primitive mod-5 twists regular and nonzero (order 0)', all(min(vals[j]) > 0.03 for j in (1, 2, 3)))
    # Twisted FE: conductor 39^2 q^2, shifts 1 + e mod 2, sign eta(39^2) tau(eta)^2 / ((-1)^e q).
    for q in (5, 7):
        for j in range(1, q - 1):
            e = eta(q, j)
            eps = 1
            for D in (-3, 13, -39):
                f = abs(D) * q
                w, _ = root_number(lambda n, D=D: kron(D, n) * e(n), f)
                eps *= w
            w_eta, par = root_number(e, q)
            got = eps / w_eta
            claim = e(39**2) * gauss(e, q)**2 / ((-1)**par * q)
            ck(st, f'twisted sign formula q={q} j={j}', abs(got - claim) < 1e-9, (got, claim))
            pars = [(1 if kron(D, -1) == -1 else 0) ^ par for D in (-3, 13, -39)]
            ck(st, f'gamma shifts both 1 + e mod 2 (q={q}, j={j})', sorted(pars) == sorted([(1 + par) % 2, par, (1 + par) % 2]))
    # Additive series identity at q = 5 (lambda_5 = -2) on Dirichlet coefficients n <= 400.
    # Write t = q^(-s): q^s = 1/t, q^(1-s) = q t, X = t, and s -> 1-s is t -> 1/(q t).
    tt, lam, qs = S.symbols('t lambda q', positive=True)
    cq = 1 - qs / (qs - 1) * (1 - lam * tt + tt**2)
    rhs_cq = (qs * lam - 1 / tt - qs * tt) / (qs - 1)
    ex = S.simplify(cq / tt - rhs_cq)
    sym = S.simplify(rhs_cq.subs(tt, 1 / (qs * tt)) - rhs_cq)
    ck(st, 'q^s c_q(s) = (q lambda - q^s - q^(1-s))/(q-1), invariant under s -> 1-s', ex == 0 and sym == 0, (ex, sym))
    qq = 5
    Nmax = 400
    an = [0] * (Nmax + 1)
    an[1] = 1
    for n in range(2, Nmax + 1):
        fac = S.factorint(n)
        val = 1
        for p, k in fac.items():
            if p in (3, 13):
                val = 0
                break
            sg = 1 if [kron(D, p) for D in (-3, 13, -39)] == [1, 1, 1] else -1
            val *= (k + 1) * sg**k
        an[n] = val
    lam5 = 2 * (1 if [kron(D, 5) for D in (-3, 13, -39)] == [1, 1, 1] else -1)
    ck(st, 'lambda_5 = -2, D_5 = (1+X)^2', lam5 == -2)
    cqc = {1: -1 / (qq - 1), qq: qq / (qq - 1) * lam5, qq * qq: -qq / (qq - 1)}
    worst = 0
    for l in range(1, qq):
        for n in range(1, Nmax + 1):
            lhs = an[n] * cmath.exp(2j * math.pi * n * l / qq)
            rhs = sum(cv * an[n // d] for d, cv in cqc.items() if n % d == 0)
            rhs += sum(gauss(lambda x, j=j: eta(qq, j)(x).conjugate(), qq) * eta(qq, j)(l) * an[n] * eta(qq, j)(n) for j in range(1, qq - 1)) / (qq - 1)
            worst = max(worst, abs(lhs - rhs))
    ck(st, 'A_l = c_q L + (q-1)^-1 sum tau(conj eta) eta(l) L(eta) coefficientwise (n <= 400)', worst < 1e-9, worst)
    c5 = 1 - mp.mpf(5) / 4 * (1 + mp.power(5, -rho1))**2
    ck(st, 'constant polar coefficient |c_5(rho_1)| > 1/100 (D_5 = (1+X)^2)', abs(c5) > mp.mpf(1) / 100, abs(c5))
    # Endpoint control V' = chi_8 V: the low zero of L(s, chi_8) and the twelve printed lower bounds there.
    t8 = mp.findroot(lambda t: mp.dirichlet(mp.mpf(1) / 2 + 1j * t, [kron_fd(8, n) for n in range(8)]), mp.mpf('4.9'))
    ck(st, 'L(1/2 + i t, chi_8) = 0 within 1e-18 of t = 4.89997399700703650104',
       abs(mp.im(t8)) < mp.mpf(10)**-25 and abs(mp.re(t8) - mp.mpf('4.89997399700703650104')) < mp.mpf(10)**-18, t8)
    s8 = mp.mpf(1) / 2 + 1j * mp.re(t8)
    rows8 = {0: (None, 490, 1145, 1524), 1: (782, 35, 1418, 843), 2: (2720, 2737, 2688, 81), 3: (1607, 1854, 711, 2294)}
    got8 = {}
    for j, row in rows8.items():
        e = eta(5, j)
        got8[j] = []
        for col, D in enumerate((8, -24, 104, -312)):
            if row[col] is None:
                continue
            f = abs(D) * (5 if j else 1)
            L = mp.dirichlet(s8, [kron_fd(D, n) * (e(n) if j else 1) for n in range(f)])
            got8[j].append(int(mp.floor(1000 * abs(L))))
            ck(st, f'chi_8 endpoint row {j} col {col}: 1000|L| >= printed lower bound {row[col]}', 1000 * abs(L) >= row[col], (j, col, float(abs(L))))
    c5e = 1 - mp.mpf(5) / 4 * (1 - mp.power(5, -s8))**2
    ck(st, 'endpoint control: D_5 = (1-X)^2 and |c_5| > 1/100', [kron_fd(D, 5) for D in (8, -24, 104, -312)] == [-1, 1, 1, -1] and abs(c5e) > mp.mpf(1) / 100, abs(c5e))
    RECEIPT['virtual'] = dict(moduli=vals, zeta_prime=complex(zp), numerator=complex(num0), c5_rho1=float(abs(c5)),
                              chi8_zero=str(mp.re(t8)), chi8_floors=got8, c5_chi8=float(abs(c5e)))


# ----------------------------------------------------------------------------------------------------------
# Stage 11. R-J: Bezout-jet norms (Lane 1 B2, Twin A B6).
# ----------------------------------------------------------------------------------------------------------
def stage_rj():
    st = 'rj'
    z = S.symbols('z')
    rnd = random.Random(7)
    for trial in range(12):
        n = rnd.choice([3, 4, 5, 6])
        R = math.isqrt(n - 1) + 1
        f = 1 + sum(rnd.randint(-3, 3) * z**k for k in range(1, 4))
        g = sum(rnd.randint(-3, 3) * z**k for k in range(0, 4)) + z**4
        h = sum(rnd.randint(-3, 3) * z**k for k in range(0, 3)) + 1
        val, det_ok, min_ok = beta2(f, g, h, n, R)
        ck(st, 'beta^2 = b*(MM*)^-1 b = det(MM*+bb*)/det(MM*) - 1, attained by the minimal-norm jet', det_ok and min_ok, trial)
    for n in (2, 4, 8, 12, 16):
        R = math.isqrt(n - 1) + 1
        f = 1 - z / 2
        val, _, _ = beta2(f, 2 * f, S.Integer(1), n, R)
        ck(st, f'shared zero closed form n={n}', val == Fr(sum(Fr(R, 2)**(2 * i) for i in range(n)), 5), val)
        val2, _, _ = beta2(f, 1 + z / 2, S.Integer(1), n, R)
        ck(st, f'no shared zero gives 1/2 (n={n})', val2 == Fr(1, 2))
    for n in (3, 5, 7, 9):
        R = math.isqrt(n - 1) + 1
        f = 1 - z / 3
        val, _, _ = beta2(f, 2 * f, S.Integer(1), n, R)
        ck(st, f'closed form sum (R/rho)^(2i)/5 for rho = 3, n={n}', val == Fr(sum(Fr(R, 3)**(2 * i) for i in range(n)), 5))
        F = 2 + z + 3 * z**2
        valF, _, _ = beta2(F, 1 + F, S.Integer(1), n, R)
        ck(st, f'(F, 1+F) has constant lift: beta^2 <= 2 (n={n})', valF <= 2, valF)
    seq = []
    for k in range(4, 15):
        n = 4**k
        R = math.isqrt(n - 1) + 1
        x = R / 3
        log_beta = 0.5 * (math.log(x**2) * (n - 1) + math.log1p(-(1 / x**2)**n) - math.log1p(-1 / x**2) - math.log(5))
        seq.append(abs(math.exp(log_beta / n) / R - 1 / 3))
        thr = (log_beta - (0.5 * n * math.log(n) - n * math.log(3))) / n
        ck(st, f'log beta_n = (1/2) n log n - n log rho + o(n) (n = 4^{k})', abs(thr) < 2.0 / math.sqrt(n) + 2.0 * math.log(n) / n, thr)
    ck(st, 'beta_n^(1/n)/R_n -> 1/rho (rho = 3, n = 4^4 .. 4^14, decreasing error)', all(seq[i + 1] < seq[i] for i in range(len(seq) - 1)) and seq[-1] < 1e-6, seq[-1])
    RECEIPT['rj'] = dict(limit_error_last=seq[-1])


# ----------------------------------------------------------------------------------------------------------
# Stage 12. 41959: field data, inertia, A5 conductors; the 3/1000 edge theorem; PARI cross-check fixtures.
# ----------------------------------------------------------------------------------------------------------
PARI_T = {  # independent PARI/GP 2.17.4: T = zeta_sextic'/zeta' at rho_j (5567, 536, 136) and B' = zeta_K' at rho_j (41959, the last column of the §6 table); 60 digits, 38 for the 41959 completion run
    '5567': [(0.152082864831577, -0.025453259674055), (0.155905641245653, 0.779398900767309), (1.631367415788585, 3.760952998564339), (2.289882820853909, 0.900739713174086), (1.704180633415686, -0.015799994553713)],
    '536': [(4.607682603546605, -0.325590278930259), (-1.230207361715857, 3.847145163992722), (0.045986726687583, -5.339189623348072), (3.617540452330058, 4.536895375843921), (13.583097572414722, 1.438043259272337)],
    '136': [(0.412512927716766, 1.281596146872165), (3.710073882898292, -2.399061756881817), (2.205163863878735, -0.990840029313432), (1.701661041265071, 0.733303886924905), (4.217727225605037, -5.458538800367179)],
    '41959': [(1.841759420417251, 3.898682849168457), (0.089180703980462, 0.353664118312227), (1.296035606061084, -1.009258872932388), (1.866825211890746, 0.344612195754320), (5.338034331711364, 8.528132421648800)],
}
PARI_BPRIME_ABS = {'5567': [2.726939, 12.117457, 0.869884, 1.992453, 9.768639], '536': [1.906730, 2.840463, 0.387393, 2.266203, 1.687544],
                   '136': [0.869408, 1.758063, 2.489296, 2.009170, 0.567139], '41959': [4.311822, 0.364735, 1.642654, 1.898366, 10.060997]}
PARI_ZEROS = {'5567': 117, '536': 91, '136': 76, '41959': 138}
PARI_DISC = {'5567': (5567**2, 5567**2), '536': (2**6 * 67**2, 2**6 * 67**2), '136': (2**6 * 17**2, 2**6 * 17**4), '41959': (41959**2, None)}


def _factor_mod(poly, q):
    """Factor over F_q; silence SymPy's internal ModularInteger-ordering deprecation notice."""
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        return S.factor_list(poly, modulus=q)[1]


def stage_41959_edge():
    st = '41959-edge'
    x = S.symbols('x')
    p = 41959
    h = x**5 - x**4 - 18 * x**3 - 15 * x**2 + 13 * x + 3
    ck(st, '41959 prime; disc h = 41959^2; irreducible; five real roots',
       S.isprime(p) and S.discriminant(h, x) == p**2 and S.Poly(h, x).is_irreducible and len(S.real_roots(h)) == 5)
    fl = _factor_mod(h, p)
    pattern = sorted((S.Poly(f_, x).degree(), m) for f_, m in fl)
    ck(st, 'h mod 41959 has a triple root and two simple roots (inertia a 3-cycle)', sorted(m for _, m in pattern) == [1, 1, 3] and all(d == 1 for d, _ in pattern), pattern)
    types = set()
    for q in S.primerange(2, 200):
        if q == p or S.discriminant(h, x) % q == 0:
            continue
        types.add(tuple(sorted(S.Poly(f_, x).degree() for f_, _ in _factor_mod(h, q))))
    ck(st, 'Frobenius cycle types include (5) and (1,1,3); square discriminant: group A5', (5,) in types and (1, 1, 3) in types, sorted(types))
    phi = (1 + math.sqrt(5)) / 2
    # A5 table on classes 1, (12)(34), (123), (12345), (13524) with sizes 1, 15, 20, 12, 12.
    tab = {'1': [1, 1, 1, 1, 1], '3a': [3, -1, 0, phi, 1 - phi], '3b': [3, -1, 0, 1 - phi, phi], '4': [4, 0, 1, -1, -1], '5': [5, 1, -1, 0, 0]}
    sizes = [1, 15, 20, 12, 12]
    ok = all(abs(sum(sz * tab[r1][i] * tab[r2][i] for i, sz in enumerate(sizes)) / 60 - (r1 == r2)) < 1e-9 for r1 in tab for r2 in tab)
    ck(st, 'A5 character table orthonormal', ok)
    cod = {r: tab[r][0] - (tab[r][0] + 2 * tab[r][2]) / 3 for r in tab}
    ck(st, 'inertia C3 = <3-cycle>: conductor exponents 3a 2, 3b 2, 4 2, 5 4', [cod[r] for r in ('3a', '3b', '4', '5')] == [2, 2, 2, 4], cod)
    ck(st, 'permutation 1 + 4 has exponent 2 = v_p(disc)', cod['1'] + cod['4'] == 2)
    rep = git('show', f'{PINS["lane1b"]}:{LANE1B_REPORT}')
    trows = re.findall(r'^\| (.+?) \| (\d+) \| \$p\^(\d)\$ \| (\d+) \|$', rep, re.M)
    want = {'3': cod['3a'], '4': cod['4'], '5': cod['5'], 'P': cod['3a'] + cod['3b'], 'J': cod['3a'] + cod['3b'] + cod['4'],
            'H': cod['3a'] + cod['4'] + cod['5'], 'B': cod['1'] + cod['4']}
    got_rows = {}
    for name, deg, ex, integer in trows:
        key = name.strip('$').strip()[0]
        got_rows[key] = (int(ex), int(integer))
        ck(st, f'conductor row {name.strip()}: integer = p^{ex} and exponent = derived {want[key]}', int(integer) == p**int(ex) and int(ex) == want[key], (name, ex, integer))
    ck(st, 'seven conductor rows parsed (3a/3b, 4, 5=T, P, J, H, B)', sorted(got_rows) == sorted(want), sorted(got_rows))
    # Edge theorem constants.
    exps = {'5567': {19: 30, 293: 30}, '536': {2: 90, 67: 30}, '136': {2: 90, 17: 40}, '41959': {41959: 40}}
    ck(st, 'tame exponents 60(1 - 1/e): e = 2 gives 30, e = 3 gives 40', 60 * (1 - Fr(1, 2)) == 30 and 60 * (1 - Fr(1, 3)) == 40 and Fr(60, 4) * (3 + 3) == 90)
    logs = {k: sum(e_ * math.log(q) for q, e_ in v.items()) for k, v in exps.items()}
    ck(st, 'log|D_E| < 300 (first three), < 440 (41959)', all(logs[k] < 300 for k in ('5567', '536', '136')) and logs['41959'] < 440, logs)
    bound = math.log(20) + 18**2 / (2 * 17**2)
    ck(st, 'Re psi bound log 20 + 18^2/(2*17^2) < 4', bound < 4, bound)
    mp.mp.dps = 20
    worst = max(mp.re(mp.digamma(mp.mpc(xx, yy))) for xx in [0.05 * i for i in range(1, 41)] for yy in [0.5 * j for j in range(-35, 36)])
    ck(st, 'sampled max Re psi(x+iy), 0 < x <= 2, |y| <= 17.5, below the bound', worst < bound, float(worst))
    ck(st, 'real psi: psi(x) <= log x < 1 at x <= 1.0015; psi(x) <= log(1+x) - 1/x < -1 for 0.5 < x < 0.6',
       mp.digamma(1.0015) < 1 and all(mp.digamma(xx) <= mp.log(1 + xx) - 1 / xx < -1 for xx in [0.5 + 0.01 * i for i in range(1, 10)]))
    const = max(300 + 2 + 30 * (4 + 1 - 2), 440 + 2 + 30 * (4 - 1 - 2))
    ck(st, 'constant 472', const == 472)
    for a_, d_, r_m in ((Fr(3, 1000), Fr(3, 1000), 5), (Fr(2, 1000), Fr(1, 1000), 3)):
        ck(st, f'(1000a,1000delta,r) = ({a_ * 1000},{d_ * 1000},{r_m}): r a^2 >= (a+delta)^2 and r/(a+delta) > 1/a + 472',
           r_m * a_**2 >= (a_ + d_)**2 and Fr(r_m) / (a_ + d_) > 1 / a_ + 472, (float(Fr(r_m) / (a_ + d_)), float(1 / a_ + 472)))
    # PARI fixtures against the pinned Lane 1 table (12-decimal centres).
    rep1 = git('show', f'{PINS["lane1a"]}:{LANE1A_REPORT}').replace('−', '-')
    rows = [l for l in rep1.splitlines() if re.match(r'^\| [1-5] \| \(', l)]
    ck(st, 'Lane 1 table has five rows', len(rows) == 5, len(rows))
    worst = 0.0
    for j, line in enumerate(rows):
        cells = re.findall(r'\((-?[0-9.]+), (-?[0-9.]+)\)', line)
        ck(st, f'row {j + 1} has four centres', len(cells) == 4)
        for col, key in enumerate(('5567', '536', '136', '41959')):
            re_, im_ = map(float, cells[col])
            pr, pi = PARI_T[key][j]
            worst = max(worst, abs(re_ - pr), abs(im_ - pi))
    ck(st, 'independent PARI values agree with all 20 printed centres to 1e-12', worst < 1e-12, worst)
    ck(st, 'min |T| > 0.154 over 15; min |B\'| > 0.3 over 20 (PARI)',
       min(abs(complex(*v)) for k in ('5567', '536', '136') for v in PARI_T[k]) > 0.154 and min(min(v) for v in PARI_BPRIME_ABS.values()) > 0.3)
    mz = re.search(r'complete counts \$(\d+),(\d+),(\d+),(\d+)\$', rep1)
    printed = dict(zip(('5567', '536', '136', '41959'), map(int, mz.groups()))) if mz else {}
    ck(st, 'printed complete zero counts through height 35 equal the independent PARI lfunzeros counts', printed == PARI_ZEROS, (printed, PARI_ZEROS))
    for key, (dq, ds) in PARI_DISC.items():
        poly = {'5567': x**5 - x**4 - 15 * x**3 + 36 * x**2 - 21 * x + 1, '536': x**5 + 2 * x**3 - 4 * x**2 + 6 * x - 4,
                '136': x**5 - x**4 + 2 * x**2 - 2 * x + 2, '41959': h}[key]
        pd = S.discriminant(poly, x)
        ck(st, f'{key}: field discriminant (PARI) divides the polynomial discriminant with square quotient', pd % dq == 0 and S.sqrt(S.Rational(pd, dq)).is_rational, (pd, dq))
    RECEIPT['edge'] = dict(logs=logs, const=const, pari_worst=worst)


# ----------------------------------------------------------------------------------------------------------
# Stage 13. Sol's deductions (spar3 L19-24 and L169-193): covering law (11) and the delocalized residual.
# ----------------------------------------------------------------------------------------------------------
def int_kernel(rows, M):
    """Basis of {x in Z^M : rows x = 0} by unimodular column reduction of [rows; I]."""
    A = [list(r) for r in rows]
    U = [[int(i == j) for j in range(M)] for i in range(M)]
    col = 0
    for r in range(len(A)):
        while True:
            nz = [j for j in range(col, M) if A[r][j] != 0]
            if not nz:
                break
            jmin = min(nz, key=lambda j: abs(A[r][j]))
            for X in (A, U):
                for row in X:
                    row[col], row[jmin] = row[jmin], row[col]
            done = True
            for j in range(col + 1, M):
                if A[r][j]:
                    qt = A[r][j] // A[r][col]
                    for X in (A, U):
                        for row in X:
                            row[j] -= qt * row[col]
                    if A[r][j]:
                        done = False
            if done:
                col += 1
                break
    return [[U[i][j] for i in range(M)] for j in range(col, M)]


def solve_q(Amat, bvec):
    """Exact solution of a square rational system (None if singular)."""
    n = len(Amat)
    Mx = [[Fr(x) for x in row] + [Fr(bv)] for row, bv in zip(Amat, bvec)]
    for c in range(n):
        piv = next((r for r in range(c, n) if Mx[r][c] != 0), None)
        if piv is None:
            return None
        Mx[c], Mx[piv] = Mx[piv], Mx[c]
        for r in range(n):
            if r != c and Mx[r][c] != 0:
                f = Mx[r][c] / Mx[c][c]
                Mx[r] = [x - f * y for x, y in zip(Mx[r], Mx[c])]
    return [Mx[i][n] / Mx[i][i] for i in range(n)]


def lp_dual(C, a, M):
    """max a.u subject to C u = 0, |u_i| <= 1, by vertex enumeration (C has full row rank k)."""
    k = len(C)
    best = None
    for free in itertools.combinations(range(M), k):
        fixed = [i for i in range(M) if i not in free]
        for signs in itertools.product((-1, 1), repeat=len(fixed)):
            rhs = [-sum(C[r][i] * sg for i, sg in zip(fixed, signs)) for r in range(k)]
            sol = solve_q([[C[r][i] for i in free] for r in range(k)], rhs) if k else []
            if sol is None or any(abs(x) > 1 for x in sol):
                continue
            u = [Fr(0)] * M
            for i, sg in zip(fixed, signs):
                u[i] = Fr(sg)
            for i, x in zip(free, sol):
                u[i] = x
            val = sum(Fr(ai) * ui for ai, ui in zip(a, u))
            if best is None or val > best:
                best = val
    return best


def lp_primal(C, a, M):
    """min ||a - sum c_r C_r||_1 by enumerating vertices where k residual coordinates vanish."""
    k = len(C)
    if k == 0:
        return sum(abs(Fr(x)) for x in a)
    best = None
    for zero in itertools.combinations(range(M), k):
        sol = solve_q([[C[r][i] for r in range(k)] for i in zero], [a[i] for i in zero])
        if sol is None:
            continue
        res = sum(abs(Fr(a[i]) - sum(sol[r] * C[r][i] for r in range(k))) for i in range(M))
        if best is None or res < best:
            best = res
    return best


def covering_instance(C, a, M, jmax=3):
    lam = int_kernel(C, M)
    ck('sol', 'kernel basis vectors lie in ker C', all(sum(r[i] * v[i] for i in range(M)) == 0 for v in lam for r in C))
    av = [sum(a[i] * v[i] for i in range(M)) for v in lam]
    r = 0
    for x in av:
        r = gcd(r, abs(x))
    if r == 0:
        return None
    coeffs0 = int_kernel([av], len(lam))
    lam0 = [[sum(c[t] * lam[t][i] for t in range(len(lam))) for i in range(M)] for c in coeffs0]
    Df = lp_dual(C, a, M)
    ck('sol', 'norm duality: primal l1 distance = dual box maximum', Df == lp_primal(C, a, M), (Df, lp_primal(C, a, M)))
    h = Fr(r) / Df
    if len(lam0) == 0:
        rho = Fr(0)
    elif len(lam0) == 1:
        rho = Fr(max(abs(x) for x in lam0[0]), 2)
    else:
        return None
    Bnd = int(math.floor((jmax + 1) * h + rho)) + 2
    if len(lam) == 2:   # Lagrange-Gauss reduction (same lattice, short basis) before box enumeration
        b1, b2 = list(lam[0]), list(lam[1])
        dot = lambda x, y: sum(p_ * q_ for p_, q_ in zip(x, y))
        while True:
            if dot(b1, b1) > dot(b2, b2):
                b1, b2 = b2, b1
            mu = round(Fr(dot(b1, b2), dot(b1, b1)))
            if mu == 0:
                break
            b2 = [y - mu * x for x, y in zip(b1, b2)]
        lam = [b1, b2]
    Bm = S.Matrix(lam).T
    pinv = (Bm.T * Bm).inv() * Bm.T
    K = [int(math.floor(Bnd * sum(abs(pinv[i, j]) for j in range(M)))) + 1 for i in range(len(lam))]
    best_t, kap = None, {}
    for cs in itertools.product(*[range(-k_, k_ + 1) for k_ in K]):
        u = [sum(cs[t] * lam[t][i] for t in range(len(lam))) for i in range(M)]
        nrm = max(abs(x) for x in u)
        if nrm > Bnd:
            continue
        au = sum(a[i] * u[i] for i in range(M))
        if au == 0:
            continue
        best_t = nrm if best_t is None else min(best_t, nrm)
        j = au // r
        if 1 <= j <= jmax:
            ck('sol', 'lower bound j h <= ||u|| on the fibre a.u = j r', nrm >= j * h, (j, nrm, h))
            kap[j] = nrm if j not in kap else min(kap[j], nrm)
    for j in range(1, jmax + 1):
        ck('sol', 'upper bound kappa_j <= j h + rho (fibre point found within the bound)', j in kap and kap[j] <= j * h + rho, (j, kap.get(j), j * h + rho))
    t = best_t
    ck('sol', 'ceil(h) <= t <= kappa_1 <= h + rho', math.ceil(h) <= t <= kap[1] <= h + rho, (h, t, kap[1], rho))
    return dict(r=r, Df=Df, h=h, rho=rho, t=t, kappa1=kap[1])


def wt16_level2_target(N=40):
    """Level-1 weight-16 form Delta*E4, its 2-degeneracy, and the level-2 newform via T_3 (levels 1 and 2 only)."""
    def mul(s, t):
        r = [0] * (N + 1)
        for i, x in enumerate(s):
            if x:
                for j in range(N + 1 - i):
                    r[i + j] += x * t[j]
        return r

    def eta_prod(a, b):
        ser = [1] + [0] * N
        for n in range(1, N + 1):
            for _ in range(a):
                f = [0] * (N + 1)
                f[0], f[n] = 1, -1
                ser = mul(ser, f)
            if 2 * n <= N:
                for _ in range(b):
                    f = [0] * (N + 1)
                    f[0], f[2 * n] = 1, -1
                    ser = mul(ser, f)
        return [0] + ser[:N]
    Delta = eta_prod(24, 0)
    E4 = [1] + [240 * sum(d**3 for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)]
    g = mul(Delta, E4)
    g2 = [0] * (N + 1)
    for i in range(N // 2 + 1):
        g2[2 * i] = g[i]
    f8 = eta_prod(8, 8)
    f16 = mul(f8, f8)
    B = S.Matrix([g[1:N + 1], g2[1:N + 1], f16[1:N + 1]])
    Mq = N // 3
    T3 = lambda row: [row[3 * n - 1] + (3**15 * row[n // 3 - 1] if n % 3 == 0 else 0) for n in range(1, Mq + 1)]
    TB = S.Matrix([T3(list(B.row(i))) for i in range(3)])
    Tm = (B[:, :Mq].T).solve_least_squares(TB.T).T
    ck('sol', 'T3 on the three-dimensional S_16(Gamma_0(2)) is exact on the basis', Tm * B[:, :Mq] == TB)
    ev = Tm.eigenvals()
    ck('sol', 'T3 eigenvalues: old -3348 (twice), new 6252', ev == {-3348: 2, 6252: 1}, ev)
    vec = (Tm.T - 6252 * S.eye(3)).nullspace()[0].T
    newf = vec * B
    newf = newf / newf[0]
    return [g[n] for n in range(1, 5)], [g2[n] for n in range(1, 5)], [newf[n] for n in range(4)]


def stage_sol():
    st = 'sol'
    # Toy a(x, y) = 2x + 5y on Z^2 (no complement).
    toy = covering_instance([], [2, 5], 2)
    ck(st, 'toy 2x+5y: r=1, D=7, rho=5/2, t=1 < kappa_1=2 <= 1/7 + 5/2',
       (toy['r'], toy['Df'], toy['rho'], toy['t'], toy['kappa1']) == (1, 7, Fr(5, 2), 1, 2) and toy['t'] < toy['kappa1'], toy)
    # Random exact instances with rank(Lambda_0) = 1.
    rnd = random.Random(2026)
    done, strict = 0, 0
    while done < 60:
        M = rnd.choice([3, 4])
        C = [[rnd.randint(-4, 4) for _ in range(M)] for _ in range(M - 2)]
        if S.Matrix(C).rank() != M - 2 if C else False:
            continue
        a = [rnd.randint(-9, 9) for _ in range(M)]
        res = covering_instance(C, a, M)
        if res is None:
            continue
        done += 1
        strict += res['t'] < res['kappa1']
    ck(st, 'random instances include strict t < kappa_1', strict > 0, strict)
    RECEIPT['sol_cover'] = dict(instances=done, strict=strict, toy={k: str(v) for k, v in toy.items()})
    # spar3 example (N, k, M) = (2, 16, 4).
    g, g2, newf = wt16_level2_target()
    ck(st, 'level-1 weight-16 form q + 216q^2 - 3348q^3 + 13888q^4', g == [1, 216, -3348, 13888], g)
    ck(st, 'level-2 newform target a = (1, -128, 6252, 16384)', newf == [1, -128, 6252, 16384], newf)
    F = S.Matrix([g, g2, newf]).rref()[0]
    ck(st, 'row-reduced basis F as printed', F == S.Matrix([[1, 0, 0, -5984], [0, 1, 0, 216], [0, 0, 1, 8]]), F)
    a = [1, -128, 6252, 16384]
    Cm = [g, g2]
    lam = int_kernel(Cm, 4)
    av = [sum(a[i] * v[i] for i in range(4)) for v in lam]
    r = gcd(abs(av[0]), abs(av[1]))
    u0, w = [3348, 0, 1, 0], [5984, -216, -8, 1]
    ck(st, 'u0 = (3348,0,1,0) and w = (5984,-216,-8,1) lie in Lambda; a.u0 = r = 9600; a.w = 0',
       r == 9600 and all(sum(c_[i] * v[i] for i in range(4)) == 0 for c_ in Cm for v in (u0, w)) and sum(a[i] * u0[i] for i in range(4)) == 9600 and sum(a[i] * w[i] for i in range(4)) == 0)
    Df = lp_dual(Cm, a, 4)
    h = Fr(r) / Df
    ck(st, 'h = r / D_f = 116.64 = 2916/25 (real minimiser b = -27/50)', h == Fr(2916, 25) and lp_primal(Cm, a, 4) == Df, h)

    def kappa(j):
        return min(max(abs(j * u0[i] + b * w[i]) for i in range(4)) for b in range(-20 * j - 5, 5))
    kaps = {j: kappa(j) for j in range(1, 8)}
    ck(st, 'kappa_1 = 2636 (b = -1), t = 712 at j = 2', kaps[1] == 2636 and min(kaps.values()) == 712 == kaps[2], kaps)
    ck(st, 'heights below 712 need j <= 6; residues 2636, 712, 1924, 1424, 1212, 2136',
       math.floor(Fr(711) / h) == 6 and [min((j * 3348) % 5984, 5984 - (j * 3348) % 5984) for j in range(1, 7)] == [2636, 712, 1924, 1424, 1212, 2136])
    rho = Fr(5984, 2)
    ck(st, 'rho = 2992 exactly; kappa_1 - h = 2519.36; (11) holds', rho == 2992 and kaps[1] - h == Fr(251936, 100) and math.ceil(h) <= 712 <= kaps[1] <= h + rho)
    # Delocalization: D_f >= ||R||^2/||H^(1/2)R||_inf >= sqrt(M/2) ||R||^2/||R||_inf.
    cnt = 0
    for trial in range(40):
        M = rnd.choice([6, 7, 8, 9])
        k = rnd.choice([1, 2])
        C = [[rnd.randint(-3, 3) for _ in range(M)] for _ in range(k)]
        if S.Matrix(C).rank() != k:
            continue
        a = [rnd.randint(-5, 5) for _ in range(M)]
        lo = -(-M // 2)
        c = [Fr(0)] * (M + 1)
        for n in range(lo, M + 1):
            c[n] = Fr(1, (math.isqrt(n - 1) + 1) * rnd.choice([1, 1, 2]))
            if n in (4, 9) and rnd.random() < 0.5:
                c[n] = Fr(1, math.isqrt(n))
            ck(st, 'weights w_n = n c_n^2 lie in [0,1] on [M/2, M]', n * c[n]**2 <= 1 and n >= Fr(M, 2))
        Hh = [c[n] for n in range(1, M + 1)]
        Wv = [[Hh[i] * row[i] for i in range(M)] for row in C]
        Gm = S.Matrix([[sum(x * y for x, y in zip(r1, r2)) for r2 in Wv] for r1 in Wv])
        ta = [Hh[i] * a[i] for i in range(M)]
        coef = Gm.LUsolve(S.Matrix([sum(x * y for x, y in zip(rw, ta)) for rw in Wv]))
        cf = [Fr(int(S.Rational(coef[t]).p), int(S.Rational(coef[t]).q)) for t in range(k)]
        R = [Fr(ta[i]) - sum(cf[t] * Wv[t][i] for t in range(k)) for i in range(M)]
        if all(x == 0 for x in R):
            continue
        uu = [Hh[i] * R[i] for i in range(M)]
        R2 = sum(x * x for x in R)
        ck(st, 'u = H^(1/2) R annihilates V and a.u = ||R||^2', all(sum(row[i] * uu[i] for i in range(M)) == 0 for row in C) and sum(a[i] * uu[i] for i in range(M)) == R2)
        Df = lp_dual(C, a, M)
        lhs1 = R2 / max(abs(x) for x in uu)
        peak = max(abs(x) for x in R)
        ck(st, 'D_f >= ||R||^2/||u||_inf', Df >= lhs1, (Df, lhs1))
        ck(st, '||R||^2/||u||_inf >= sqrt(M/2) ||R||^2/||R||_inf (squared comparison)', lhs1**2 >= Fr(M, 2) * R2**2 / peak**2, (lhs1, M, R2, peak))
        cnt += 1
    ck(st, 'delocalization instances checked', cnt >= 25, cnt)
    ck(st, 'energy M N^-o(1) and peak N^o(1) give M^(3/2); peak <= ||R||_2 gives M^1', Fr(1, 2) + 1 == Fr(3, 2) and Fr(1, 2) + Fr(1, 2) == 1)
    RECEIPT['sol_deloc'] = dict(instances=cnt)
    RECEIPT['sol_spar3'] = dict(h=str(h), kappa=kaps, rho=str(rho))


# ----------------------------------------------------------------------------------------------------------
# Mutation controls: each perturbs one audited claim or input and must be rejected by the same logic.
# ----------------------------------------------------------------------------------------------------------
def rejected(fn):
    try:
        return not fn()
    except AuditFailure:
        return True


def mutations():
    out = []

    def m(name, fn):
        out.append((name, rejected(fn)))
    m('A quartic spectrum claimed (18,20,21,21)', lambda: rw_spec(6, 1, 10, 4) == (18, 20, 21, 21))
    m('ramified quadratic claimed to separate A and B', lambda: rw_spec(6, 1, 10, 2) != rw_spec(6, 4, 7, 2))
    m('quartic decoder unique without the congruence', lambda: all(len(dec4(e, rw_spec(e, C, J, 4), congruence=False)) == 1 for e in range(2, 8) for C, J in rw_class(e, congruence=False)))
    m('degree-8 probe used as the coarse inverse', lambda: all(dec32(e, rw_spec(e, C, J, 8)) == [(C, J)] for e in range(1, 10) for C, J in rw_class(e, congruence=False)))
    m('Twin A decoder applied over the base field', lambda: twina_len(3, 1, 1, 1) != twina_len(3, 1, 2, 1))
    m('Swan with codimension 7 on the whole wild group', lambda: 7 * 1 + 2 * (10 - 1) == 26)
    m('tame part 6 (Artin = Swan + 6)', lambda: (26 + 6, 38 + 6) == (34, 46))
    m('receiver with the opposite sign', lambda: S.simplify(((S.Symbol('u')**2 - 1) * S.Symbol('w')**2 + 3 * (2 * S.Symbol('u')**2 + 1) * (S.Symbol('u')**2 + 2)).subs(S.Symbol('w'), S.sqrt(3 * (S.Symbol('u')**2 - 1) * (2 * S.Symbol('u')**2 + 1) * (S.Symbol('u')**2 + 2)) / (S.Symbol('u')**2 - 1))) == 0)
    m('different bound at 2 with 2 log 2 instead of 11/4 log 2', lambda: all((1 - Fr(1, e1) + ep * {1: 0, 2: 1, 4: 2}[e1]) <= ep * 2 for ep in range(1, 5) for e1 in (1, 2, 4)))
    m('absorption into 4^M instead of 5^M', lambda: 2 * 2**55 + 10 <= 0)
    m('cluster discriminant -16p(s^3-27p)', lambda: S.expand(S.discriminant(S.Symbol('x') * (S.Symbol('x') - S.Symbol('s'))**2 - 4 * S.Symbol('p'), S.Symbol('x')) + 16 * S.Symbol('p') * (S.Symbol('s')**3 - 27 * S.Symbol('p'))) == 0)
    m('balanced two-fibre optimum 5/4 at k = 2', lambda: 1 + Fr(1, 4 * 2) == Fr(5, 4))
    m('order-4 induction equals 2a + 4s (norm 2)', lambda: _ind_norm_from_receipt() == 2)
    m('virtual table entry chi_-39 eta_1 = 40', lambda: RECEIPT['virtual']['moduli'][1][3] * 1000 >= 40)
    m('endpoint-control entry chi_-24 eta_1 claimed 36', lambda: RECEIPT['virtual']['chi8_floors'][1][1] >= 36)
    m('41959 five-dimensional conductor p^2', lambda: 5 - (5 + 2 * (-1)) / 3 == 2)
    m('edge theorem with multiplicity 4 at (3,3)', lambda: Fr(4) / Fr(6, 1000) > 1 / Fr(3, 1000) + 472)
    m('beta^2 off by one in the determinant lemma', lambda: _beta_shift_check())
    m('Sol covering radius set to zero on the toy', lambda: 2 <= Fr(1, 7) + 0)
    m('Sol t = kappa_1 claimed on the toy', lambda: covering_instance([], [2, 5], 2)['t'] == 2)
    m('delocalization with support reaching n = 1', lambda: _deloc_low_support())
    m('spar3 h = 117 (integer rounding)', lambda: Fr(9600) / lp_dual([[1, 216, -3348, 13888], [0, 1, 0, 216]], [1, -128, 6252, 16384], 4) == 117)
    m('Bolza lattice O eta + O t eta: elliptic pullbacks (-2, sqrt2) would be primitive', lambda: min(math.log2(2), math.log2(math.sqrt(2))) == 0)
    m('Frey c4* = 16(U^2 - 12UV + V^2)', lambda: S.expand(16 * ((S.Symbol('V') - S.Symbol('U'))**2 + 12 * (-S.Symbol('U') * S.Symbol('V'))) - 16 * (S.Symbol('U')**2 - 12 * S.Symbol('U') * S.Symbol('V') + S.Symbol('V')**2)) == 0)
    m('boundary energies swapped', lambda: RECEIPT['twinA_extras']['energies'][0][3] < 2)
    if 'twinA_replay' in RECEIPT:
        rows = twina_b0_rows()
        name, _, outsha = rows[0]
        flipped = ('0' if outsha[0] != '0' else '1') + outsha[1:]
        m('Twin A B0 stdout digest with one hex digit flipped', lambda: RECEIPT['twinA_replay'][name]['stdout_sha256'] == flipped)
    m('engine: B tame-quartic lattice claimed equal to the A table entry (19,19,20,22)', _engine_b_quartic_as_a)
    m('engine: unramified quadratic claimed to separate A and B', _engine_unram_separates)
    m('custody against the pre-pin parent of Lane 3', lambda: git('show', f'{PINS["lane3"]}^:{LANE3_REPORT}', binary=True, check=False) == (ROOT / LANE3_REPORT).read_bytes())
    m('Lane 1 PARI centre perturbed by 1e-9', lambda: abs(PARI_T['5567'][0][0] + 1e-9 - 0.152082864832) < 1e-12)
    return out


def _engine_tors(nm, m, sg, unram):
    T, discs, g, _, _ = case_AB(nm, m, sg, unram)
    return tuple(torsion(T, discs, g)[0])


def _engine_b_quartic_as_a():
    return _engine_tors('B', 4, 1, False) == (19, 19, 20, 22)


def _engine_unram_separates():
    return _engine_tors('A', 1, 1, True) != _engine_tors('B', 1, 1, True)


def _ind_norm_from_receipt():
    G, mul, inv = sl25()
    H = [g for g in G if g[1][0] == 0]
    dlog = {1: 0, 2: 1, 4: 2, 3: 3}
    Hs = set(H)
    ch = lambda h: 1j ** dlog[h[0][0]] if h in Hs else 0
    ind = {g: sum(ch(mul(mul(inv(x), g), x)) for x in G) / 20 for g in G}
    return round((sum(abs(v)**2 for v in ind.values()) / 120))


def _beta_shift_check():
    z = S.symbols('z')
    val, det_ok, _ = beta2(1 - z / 2, 1 + z / 2, S.Integer(1), 4, 2)
    return val + 1 == Fr(1, 2)


def _deloc_low_support():
    """a = e_1, no complement, weight 1 at n = 1 < M/2: the claimed sqrt(M/2) certificate exceeds D_f."""
    M = 8
    R = [Fr(1)] + [Fr(0)] * (M - 1)
    uu = list(R)
    Df = lp_dual([], [1] + [0] * (M - 1), M)
    claimed_sq = Fr(M, 2) * (sum(x * x for x in R))**2 / max(abs(x) for x in R)**2
    return Df**2 >= claimed_sq and (sum(x * x for x in R) / max(abs(x) for x in uu))**2 >= claimed_sq


# ----------------------------------------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--json')
    ap.add_argument('--no-replay', action='store_true')
    args = ap.parse_args()
    t_all = time.time()
    stages = [('custody', stage_custody), ('twinA-replay', None if args.no_replay else stage_twina_replay),
              ('rw-arith', stage_rw_arith), ('rw-lattice', stage_rw_lattice), ('swan', stage_swan), ('deg4', stage_deg4),
              ('cluster7', stage_cluster7), ('twinA-extras', stage_twina_extras), ('sl25', stage_a5), ('virtual', stage_virtual),
              ('rj', stage_rj), ('41959-edge', stage_41959_edge), ('sol', stage_sol)]
    for name, fn in stages:
        if fn is None:
            print(f'[{name}] skipped (--no-replay)', flush=True)
            continue
        t0 = time.time()
        n0 = len(CHECKS)
        fn()
        STAGE_TIMES[name] = round(time.time() - t0, 2)
        print(f'[{name}] {len(CHECKS) - n0} checks passed in {STAGE_TIMES[name]:.1f}s', flush=True)
    print(f'ALL {len(CHECKS)} CHECKS PASSED in {time.time() - t_all:.1f}s', flush=True)
    muts = []
    if args.selftest:
        muts = mutations()
        for name, ok in muts:
            print(f'  mutation {"REJECTED" if ok else "ACCEPTED (FAIL)"}: {name}')
        nrej = sum(ok for _, ok in muts)
        print(f'SELFTEST: {nrej}/{len(muts)} mutations rejected', flush=True)
        if nrej != len(muts):
            sys.exit(1)
    if args.json:
        Path(args.json).write_text(json.dumps(dict(checks=len(CHECKS), stage_times=STAGE_TIMES, mutations=muts, receipt=RECEIPT,
                                                   seconds=round(time.time() - t_all, 2)), indent=1, default=str))


if __name__ == '__main__':
    main()
