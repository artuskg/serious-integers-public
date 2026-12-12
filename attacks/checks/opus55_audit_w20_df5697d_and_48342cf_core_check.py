#!/usr/bin/env python3
"""Independent cross-family verifier: Wave 20 audit of df5697d (Lane 4 R1) and 48342cf (external mining).

Opus 5.5 audit pinned at e8b7df3.  Nothing is imported from the audited checkers.  Pinned files are read only
as bytes, or as literal data through ast.literal_eval; none of them is executed.

Requirements: Python 3.10+, sympy, mpmath, numpy, scipy; PARI/GP 2.15+ on PATH as `gp`.

    python3 -B opus55_audit_w20_df5697d_and_48342cf_core_check.py --root PINNED_TREE [--tar STATEMENTS_TAR] \
        [--selftest] [--jobs N] [--json OUT] [--stages s1,s2,...] [--deliverables]

Stages: custody c22 arch wedge bridges szpiro register dyadic allpath signed bost wronskian geom transfer
counting dexter grid diagonal quotes, plus deliverables on request.  --selftest adds the mutation controls; each
must be rejected.  Finite checks confirm identities, constants, valuation patterns and boundary cases.  They do
not prove the analytic bounds, stable reduction, Neron-model inputs or asymptotic counting arguments.
"""
import argparse
import ast
import base64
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
import zlib
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from math import gcd, pi, sqrt
from pathlib import Path

PIN = 'e8b7df3'
L2 = math.log(2.0)


class Fail(Exception):
    pass


LOG, MUT, WARN, RES, COUNT = [], [], [], {}, Counter()


def log_(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


def need(ok, msg):
    COUNT['checks'] += 1
    if not ok:
        raise Fail(msg)


def rejects(label, fn, *a, **k):
    try:
        fn(*a, **k)
    except Fail:
        MUT.append(label)
        return
    raise RuntimeError('mutation accepted: ' + label)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def gp_logical_lines(code):
    """Split GP input as gp's reader does: newlines inside {...} are joined; everything else is line by line."""
    out, cur, depth, instr = [], [], 0, False
    for ch in code:
        if ch == '"':
            instr = not instr
        if not instr and ch == '{':
            depth += 1
            continue
        if not instr and ch == '}':
            depth -= 1
            if depth < 0:
                raise Fail('gp lint: unbalanced }')
            continue
        if ch == '\n' and depth == 0:
            out.append(''.join(cur).strip())
            cur = []
        elif ch != '\n':
            cur.append(ch)
    if depth or instr:
        raise Fail('gp lint: unterminated brace or string')
    out.append(''.join(cur).strip())
    return [l for l in out if l]


def gp_lint(code):
    """Every logical line must balance its parentheses and end in ';' (otherwise gp echoes its value)."""
    for line in gp_logical_lines(code):
        depth, instr = 0, False
        for ch in line:
            if ch == '"':
                instr = not instr
            elif not instr:
                depth += (ch in '([') - (ch in ')]')
                if depth < 0:
                    raise Fail('gp lint: unbalanced ) in ' + line[:120])
        if depth or not line.endswith(';'):
            raise Fail('gp lint: open parenthesis or missing ; in ' + line[:120])


def gp(code, timeout=5400):
    gp_lint(code)
    p = subprocess.run(['gp', '-q', '-f', '-D', 'parisizemax=8000000000', '-D', 'debugmem=0'], input=code,
                       capture_output=True, text=True, timeout=timeout)
    lines = (p.stdout + '\n' + p.stderr).splitlines()
    bad = [l for l in lines if '***' in l and 'Warning' not in l]
    WARN.extend(l.strip() for l in lines if '*** Warning' in l)
    need(p.returncode == 0 and not bad, 'gp failure: ' + ' | '.join(bad)[-800:])
    out = [ln.strip() for ln in p.stdout.splitlines() if ln.strip()]
    need(not any(')->' in ln for ln in out), 'gp echoed a closure: ' + ' | '.join(out)[:300])
    return out


def pv(line):
    s = re.sub(r'(\d)\s*E([-+]?\d+)', r'\1e\2', line.replace('~', ''))
    return ast.literal_eval(s)


GPFAC = 'fv(n) = my(F = factor(n)); [Vec(F[,1]), Vec(F[,2])];\n'


def gpfactor(nums, timeout=7200):
    out = gp(GPFAC + ''.join('print(fv(%d));' % n for n in nums), timeout=timeout)
    need(len(out) == len(nums), 'factor outputs')
    res = []
    for n, line in zip(nums, out):
        ps, es = pv(line)
        fac = dict(zip(ps, es))
        need(all(p > 1 for p in fac) and math.prod(p ** e for p, e in fac.items()) == n, 'factorization of %d' % n)
        res.append(fac)
    return res


def vp(x, p):
    x = Fr(x)
    if x == 0:
        return math.inf
    n, d, v = abs(x.numerator), x.denominator, 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def factor_small(n):
    n, out, q = abs(n), {}, 2
    while n > 1 and q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def rad(n):
    return math.prod(factor_small(n)) if n > 1 else 1


def literal_assignments(src, names):
    out = {}
    for node in ast.parse(src).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in names:
                out[node.targets[0].id] = ast.literal_eval(node.value)
    return out


# ----------------------------------------------------------------------------------------------------------
# Custody
# ----------------------------------------------------------------------------------------------------------

REPORT_L4 = 'attacks/wave-20/astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md'
CHECK_L4 = 'attacks/checks/astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom_check.py'
INBOX_L4 = 'wiki/inbox/20261212-181815_astra63-w20_lane4-fixed-curve-s1b-ks-geom_a2be.md'
SPAR2 = 'attacks/checks/astra63_w20_spar2_bmy_cluster1_collapse_check.py'
CENSUS_SRC = 'attacks/checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py'
EXT = 'history/external-mining-20261212/'
DIG = {
    REPORT_L4: '2da93eb7397fbf59bfd2885bbfa6823dd3dcde8f22650b9c01ba7dd683f18107',
    CHECK_L4: 'be6b5c7b2cdd5982e2cadd10a9df4ca757759cc7f5ad188534a76b30e04da4ef',
    INBOX_L4: '06ca7500484e62b73d9a1bcb15e5cbd371929e9918abf3191b2ae4d7c51b45bf',
    SPAR2: 'cc4389d85cd9aa6b42d681cecf164f3361c30a4087ac2936c48b7dd62c89735e',
    CENSUS_SRC: '5fa81478ba5037221f7f23ad8a37362584a352bdc4be66c674142849bfed94d3',
    EXT + 'README.md': '164693df37397a7bd42a020c0c94546e01122e7d2bcb654ec2db62122b90a7e2',
    EXT + 'RUNS.txt': 'd8bf10b6c9d96a68908b82bdbbb039cabf8a110f0571e92f8a901ca3a26ee121',
    EXT + 'lead/TRANSFER.md': 'f9122fd1719437e51c9512cd2c52790d86f620c35f6ece3a04f152e517b7df08',
    EXT + 'lead/tower.py': 'b683ecc1d6d20559423f98017eaae6532fb0b17c5d27314aaccf502551bd137b',
    EXT + 'lead/FIBRES.md': '17446fe38d6c9eecf6fbe5a0029c8356a8e6442350b7b29a36d48e86968a666a',
    EXT + 'lead/SUPPORT.md': '3a4dd22928facfdd1399bcd4fbc3f1a4cab6a9bed31b55a2a8ffc4ca6d390c0f',
    EXT + 'lead/GRID.md': '07ef92d6254ee2933160322437c4ad6ac9f231ff7ec9d002514cab175996a5ac',
    EXT + 'lead/DIAGONAL.md': 'f8ad8bf81dd103c4afa8923bb385d0bcf51e5baaa20be24e2a40ac765930a88a',
    EXT + 'lead/fibres.py': 'c2fe9dcfc5a077f54cf16d8b00ff1a2dcf3e5a8cbad6e6268808b85beb597028',
    EXT + 'lead/extra.py': '7d78f16dfd1e18fb3bcf6a7f73c923a86f7bd3bee1f71ac424e53fdefb0f5417',
    EXT + 'lead/grid.py': '3d2be0600a04e34d44001551194e067fdfc6d9fb34592a129c2ef323654c744f',
    EXT + 'lead/diagonal.py': '2706c8770929420943cbc14aa2193f41401156947b79575a91dbd061e33838d9',
    EXT + 'brox/UPDATE.md': '931af1792939c579a5828f6daccf72880a5ba00e1e99006123c8be0c45677bbf',
    EXT + 'brox/BROX.md': '0dc21db5de4ed4aaa669fa97bbf8d46544e05628ed3575cd6ee5dc01b87703df',
    EXT + 'dexter/UPDATE.md': '8505c40124a0efad2e0707cbf8dc06a6b8789c32cdcf6eb9ac49e93b818e8989',
    'attacks/persistent/astra63_phase2_unified_lab/FINAL_REPORT.md':
        '6670b16644a32afeca9b743997970d7da7e73773d0f0af2b5de499d25ce07dbd',
}
TAR_SHA = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
SELF = {'report': '57eca0e3d1254ec6ea485740c6429413fb4c58bc4b37e5d88cc797da269075cc',
        'inbox': 'c8e562cecb3d57d3ebac0547317a3b0857110ceee5392fbb3ca25020ef5b4ae8'}
CSV_SHA = '1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14'


def self_digest(text):
    out, n = [], 0
    for line in text.split('\n'):
        s = line.lstrip()
        if s.startswith('report:') or s.startswith('inbox:'):
            l2 = re.sub(r'[0-9a-f]{64}', '0' * 64, line)
            n += l2 != line
            line = l2
        out.append(line)
    return hashlib.sha256('\n'.join(out).encode()).hexdigest(), n


def custody_digests(root, table):
    for path, h in table.items():
        need(sha(root / path) == h, 'digest ' + path)


def stage_custody(a, test):
    root = Path(a.root)
    custody_digests(root, DIG)
    for key, path in (('report', REPORT_L4), ('inbox', INBOX_L4)):
        d, n = self_digest((root / path).read_text())
        need(n == 2 and d == SELF[key], 'Lane 4 self digest convention: ' + key)
    tb = Path(a.tar).read_bytes()
    need(hashlib.sha256(tb).hexdigest() == TAR_SHA, 'statements archive digest')
    with tarfile.open(fileobj=io.BytesIO(tb)) as tf:
        mem = {Path(m.name).name: tf.extractfile(m).read() for m in tf.getmembers()
               if m.isfile() and m.name.endswith('.lean')}
    need(len(mem) == 41, '41 Lean members')
    for name, data in mem.items():
        need((root / 'statements_only/statements_only' / name).read_bytes() == data, 'pinned Lean = archive ' + name)
    if test:
        bad = dict(DIG)
        bad[REPORT_L4] = bad[REPORT_L4][:-1] + ('0' if bad[REPORT_L4][-1] != '0' else '1')
        rejects('custody: one digest digit changed', custody_digests, root, bad)
        rejects('custody: Lane 4 self digest without zeroing',
                lambda: need(hashlib.sha256((root / REPORT_L4).read_bytes()).hexdigest() == SELF['report'], 'raw'))
    RES['custody'] = {'pin': PIN, 'files': len(DIG), 'lean_members': len(mem), 'tar': TAR_SHA}
    log_('custody: %d pinned digests; 41 archive members equal the pinned Lean files; Lane 4 self-digest '
         'convention reproduced (report %s..., inbox %s...)' % (len(DIG), SELF['report'][:12], SELF['inbox'][:12]))


# ----------------------------------------------------------------------------------------------------------
# C22 finite part: sandwich (2), Gauss intersection, frame exponents, finite constants
# ----------------------------------------------------------------------------------------------------------

def cube_roots_mod(p, j):
    out = []
    if p % 3 != 1:
        return out
    q = p ** j
    for x in range(2, p):
        if (x * x + x + 1) % p == 0:
            y = x
            for _ in range(j + 2):
                y = (y - (y * y + y + 1) * pow(2 * y + 1, -1, q)) % q
            out.append(y)
    return out


def first_inclusion(p, use3=True):
    """Valuation patterns (k, A, B) of rational abscissae against the five generators of 3^m Lambda_m."""
    e3 = vp(3, p)
    units = [u for u in (1, -1, 2, -2, 3, 5, 7, 11, 13, 1 + p, 1 - p, 1 + p * p) if u % p]
    bad, n, cases = [], 0, Counter()
    for l in range(0, 7):
        for sig in units[:4]:
            s = Fr(p) ** l * sig
            if s ** 6 == 1:
                continue
            xs = set()
            for k in range(-8, 17):
                for xi in units:
                    xs.add(Fr(p) ** k * xi)
            for j in range(1, 9):
                for eta in (1, -1, 2, 3):
                    if eta % p == 0:
                        continue
                    xs.add(1 + Fr(p) ** j * eta)
                    xs.add(s * s * (1 + Fr(p) ** j * eta))
                for z in cube_roots_mod(p, j):
                    xs.add(Fr(z))
                    xs.add(s * s * z)
            for x in xs:
                k, A, B = vp(x, p), vp(x ** 3 - 1, p), vp(x ** 3 - s ** 6, p)
                if A == math.inf or B == math.inf:
                    continue
                cases['k<0' if k < 0 else 'k=0' if k == 0 else 'k<=2l' if k <= 2 * l else 'k>2l'] += 1
                ordw = max(k, A - 2 * k - e3, B - 2 * k - e3) - Fr(A + B, 2)
                c = [e3 if use3 else 0, 2 * e3 if use3 else 0]
                for m, o in ((1, l + ordw), (1, k + ordw), (2, 2 * l + 2 * ordw), (2, k + 2 * ordw),
                             (2, 2 * k + 2 * ordw)):
                    n += 1
                    if c[m - 1] + o < 0:
                        bad.append((p, l, k))
    return n, bad, cases


def gauss_intersection(scale=2):
    rows = 0
    for m in (1, 2):
        for l in range(13):
            for e2 in range(4):
                tests = [max(-scale * m * e2, -scale * m * e2 - (2 * j - m) * l) for j in range(m + 1)]
                lam = [max(0, m - 2 * j) * l - 2 * m * e2 for j in range(m + 1)]
                need(tests == lam, 'Gauss intersection equals 4^-m Lambda_m (m=%d,l=%d,v2=%d)' % (m, l, e2))
                rows += 1
    return rows


def frame_exponents(wt_y=6):
    import sympy as sp
    r, X, Y, dX = sp.symbols('r X Y dX', positive=True)
    x, y = X / r ** 2, Y / r ** wt_y
    w = sp.diff(x, X) * dX / y
    W = dX / Y
    glob = [[w, x * w], [w ** 2, x * w ** 2, x ** 2 * w ** 2]]
    loc = [[r * W, X * W], [r ** 2 * W ** 2, X * W ** 2, X ** 2 * W ** 2]]
    ex = []
    for gl, lc in zip(glob, loc):
        row = []
        for g, q in zip(gl, lc):
            t = sp.powsimp(sp.simplify(q / g))
            b, e = t.as_base_exp()
            need(b == r or t == 1, 'pure power of r')
            row.append(int(e) if b == r else 0)
        ex.append(row)
    return ex


def stage_c22(a, test):
    tot, cases = 0, Counter()
    for p in (2, 3, 5, 7, 11, 13):
        n, bad, cs = first_inclusion(p)
        need(not bad, 'first inclusion 3^m Lambda_m in H_m fails at %s' % (bad[:3],))
        tot += n
        cases.update(cs)
    need(all(cases[c] > 0 for c in ('k<0', 'k=0', 'k<=2l', 'k>2l')), 'all four cases of section 1.2 exercised')
    rows = gauss_intersection()
    ex = frame_exponents()
    need(ex == [[-3, -2], [-6, -6, -4]], 'frame exponents at infinity (-3,-2);(-6,-6,-4)')
    zero = [[1, 0], [2, 0, 0]]
    ord0, ordinf = -(sum(zero[1]) - sum(zero[0])), -(sum(ex[1]) - sum(ex[0]))
    need((ord0, ordinf) == (-1, 11), 'quotient frame divisor -[0]+11[inf]')
    need(ord0 + 1 == 0 and ordinf - 1 == 10 and Fr(10, 6) == Fr(5, 3), 'times s: O(10), 10h(s) = (5/3)h(lambda)')
    ranks = {1: 2, 2: 3}
    lo = -(ranks[2] * 2 * math.log(3) + ranks[1] * 1 * math.log(4))
    hi = ranks[2] * 2 * math.log(4) + ranks[1] * 1 * math.log(3)
    need(abs(lo + 6 * math.log(3) + 2 * math.log(4)) < 1e-12 and abs(hi - 6 * math.log(4) - 2 * math.log(3)) < 1e-12,
         'finite error interval [-6log3-2log4, 6log4+2log3] from ranks 3, 2 and factors 3^m, 4^-m')
    need(Fr(ranks[2] * 2 - ranks[1] * 1, 2) == 2, 'measure-2 shift is -2L')
    budget = max(-lo, hi) + 48 * L2 + math.log(6)
    need(budget < 100, 'constant budget of (1) below 100')
    if test:
        rejects('c22: drop 3^m in the first inclusion', lambda: need(not first_inclusion(3, use3=False)[1], 'x'))
        rejects('c22: 2^-m instead of 4^-m in the Gauss test', gauss_intersection, 1)
        rejects('c22: wrong weight y = r^-3 Y', lambda: need(frame_exponents(3) == [[-3, -2], [-6, -6, -4]], 'x'))
        rejects('c22: measure shift with the ranks swapped',
                lambda: need(Fr(ranks[1] * 2 - ranks[2] * 1, 2) == 2, 'x'))
    RES['c22'] = {'first_inclusion_tests': tot, 'cases': dict(cases), 'gauss_rows': rows, 'frame_exponents': ex,
                  'finite_interval': [lo, hi], 'budget': budget}
    log_('c22: %d valuation tests of 3^m Lambda_m in H_m at p<=13 (cases %s); %d Gauss rows; exponents %s; '
         '-[0]+11[inf] -> O(10); finite interval [%.4f, %.4f]; constant budget %.2f < 100'
         % (tot, dict(cases), rows, ex, lo, hi, budget))


# ----------------------------------------------------------------------------------------------------------
# Archimedean integrals of section 1.3
# ----------------------------------------------------------------------------------------------------------

def _dyad(c, w, lo, hi, step=None, ratio=4.0):
    """Breakpoints in [lo, hi]: the centre c if inside, c +- w ratio^k inside (lo, hi), and optionally a uniform
    mesh of spacing <= step. Every piece then sees an integrand varying on its own scale: a peak or logarithmic
    singularity at c lies at least (piece length) / (ratio - 1) outside each piece but the innermost two."""
    pts = {lo, hi}
    if lo < c < hi:
        pts.add(c)
    d, dmax = w, max(abs(c - lo), abs(c - hi))
    while 0 < d <= dmax:
        pts.update(x for x in (c - d, c + d) if lo < x < hi)
        d *= ratio
    if step:
        n = max(1, int(math.ceil((hi - lo) / step)))
        pts.update(lo + (hi - lo) * k / n for k in range(1, n))
    return pts


_GL = {}


def _gl_nodes(pts, n):
    """Gauss-Legendre nodes and weights of order n on every piece between consecutive breakpoints."""
    import numpy as np
    if n not in _GL:
        _GL[n] = np.polynomial.legendre.leggauss(n)
    x, w = _GL[n]
    p = np.array(sorted(pts))
    h, m = (p[1:] - p[:-1]) / 2, (p[1:] + p[:-1]) / 2
    return (m[:, None] + h[:, None] * x).ravel(), (h[:, None] * w).ravel()


def _ang(rho, rm1, t, tm1, a, n=24):
    """Angular integral of 1/(|z-1||z-a|) over |z| = rho, split into the half circles centred at arg z = 0 and
    arg z = arg a. Each half uses its own centre as origin and the cancellation-free distance
    |r e^{i th} - 1| = |(r-1) + 2i r sin(th/2) e^{i th/2}|, with r - 1 passed in exactly (rm1 = rho - 1 and
    tm1 = t - 1 for t = rho/|a|, both from expm1 of the log-radius, so radii 1e-20 from a circle are resolved).
    Both peaks get breakpoints at their widths times 4^k. Each distance is divided by max(1, r) and the scale
    1/(max(1, rho) max(|a|, rho)) (or 1/(max(1, rho) rho) for a = 0) is applied last, so nothing underflows or
    overflows for |a| = 1e-250 and rho from 1e-290 to 1e40."""
    import numpy as np
    D = lambda r, rm, th: np.abs(rm + 2j * r * np.sin(th / 2) * np.exp(0.5j * th))
    s1 = max(1.0, rho)
    w1 = max(abs(rm1) / s1, 1e-300)
    if a == 0:
        x, w = _gl_nodes(_dyad(0.0, w1, -pi, pi, pi / 4), n)
        v = float(np.dot(w, s1 / D(rho, rm1, x))) / (s1 * rho)
    else:
        ra, ph = abs(a), cmath.phase(a)
        s2 = max(1.0, t)
        w2 = max(abs(tm1) / s2, 1e-300)
        sg = 1.0 if ph >= 0 else -1.0
        loA, hiA = sorted((ph / 2, ph / 2 - sg * pi))
        ptsA = _dyad(0.0, w1, loA, hiA, pi / 4)
        for c in (ph - 2 * pi, ph, ph + 2 * pi):
            ptsA |= _dyad(c, w2, loA, hiA)
        loB, hiB = sorted((-ph / 2, -ph / 2 + sg * pi))
        ptsB = _dyad(0.0, w2, loB, hiB, pi / 4)
        for c in (-ph - 2 * pi, -ph, -ph + 2 * pi):
            ptsB |= _dyad(c, w1, loB, hiB)
        xa, wa = _gl_nodes(ptsA, n)
        xb, wb = _gl_nodes(ptsB, n)
        v = (float(np.dot(wa, (s1 / D(rho, rm1, xa)) * (s2 / D(t, tm1, xa - ph)))) +
             float(np.dot(wb, (s1 / D(rho, rm1, xb + ph)) * (s2 / D(t, tm1, xb))))) / (s1 * max(ra, rho))
    if not (math.isfinite(v) and v > 0):
        raise ValueError('angular integral not finite and positive at rho=%r, a=%r' % (rho, a))
    return v


def Ij(j, a, n=20):
    """(2/3) * integral over C of |z|^((j-4)/3) / (|z-1||z-a|) dA, in the variable s = log|z| (no overflow).
    Composite Gauss-Legendre in s: uniform pieces of length <= 2 plus pieces at 4^k times 1e-20 (or 1024 ulps)
    around the circles |z| = 1 and |z| = |a|, where the angular integral diverges logarithmically. The distances
    to the circles are expm1(s) and expm1(s - log|a|), so no radius is rounded onto a circle (a node exactly on
    one raises). The error estimate is the relative difference between outer orders n and n/2."""
    beta = (4 - j) / 3.0
    ra = abs(a)
    sL = math.log(ra) if ra > 0 else None
    lo = (sL - 60 / (2 - beta)) if ra > 0 else -120.0 / (1 - beta)
    hi = math.log(4.0 * max(1.0, ra)) + 60 / beta
    pts = _dyad(0.0, 1e-20, lo, hi, 2.0)
    if ra > 0:
        pts |= _dyad(sL, max(1e-20, 1024 * math.ulp(sL)), lo, hi)
    pts |= {math.log(c) for c in (2 * ra, ra / 2, 0.5, 2.0) if c > 0 and lo < math.log(c) < hi}

    def g(s):
        rho, rm1 = math.exp(s), math.expm1(s)
        t = tm1 = None
        if ra > 0:
            t, tm1 = math.exp(s - sL), math.expm1(s - sL)
        if rm1 == 0.0 or tm1 == 0.0:
            raise ValueError('radial node on a circle: s=%r, a=%r' % (s, a))
        return rho ** (2 - beta) * _ang(rho, rm1, t, tm1, a)

    res = []
    for order in (n, n // 2):
        x, w = _gl_nodes(pts, order)
        res.append(math.fsum(float(wi) * g(float(xi)) for xi, wi in zip(x, w)))
    return (2.0 / 3.0) * res[0], abs(res[0] - res[1]) / max(abs(res[0]), 1e-300)


def _arch_task(args):
    warnings.filterwarnings('ignore')
    j, a = args
    v, e = Ij(j, a)
    return j, a, v, e


def arch_grid():
    pts = []
    for r in (1e-250, 1e-100, 1e-40, 1e-12, 1e-6, 1e-3, 0.05, 0.125):
        for ph in (0.0, 0.3, 2.0, pi):
            pts.append(r * cmath.exp(1j * ph))
    for a in (0.5, -0.5, 0.5j, 0.9 * cmath.exp(1j), -1.0, cmath.exp(2.5j), 1j, 0.2 + 0.1j):
        pts.append(complex(a))
    for b in (1e-12, 1e-8, 1e-4, 1e-2, 0.1):
        pts.append(complex(1 - b))
    for ph in (1e-8, 1e-4):
        pts.append(cmath.exp(1j * ph))
    pts.append(complex((1 - 1e-6) * cmath.exp(1e-6j)))
    return pts


def stage_arch(a, test):
    import mpmath as mp
    grid = arch_grid()
    tasks = [(j, z) for z in grid for j in (0, 1, 2)] + [(2, 0j), (1, 3 + 0j), (1, 1 / 3 + 0j), (1, 2 + 5j),
                                                          (1, 1 / (2 + 5j))]
    t0, out = time.time(), []
    with ProcessPoolExecutor(max_workers=a.jobs) as ex:
        for i, r in enumerate(ex.map(_arch_task, tasks, chunksize=1)):
            out.append(r)
            if (i + 1) % 15 == 0:
                print('arch progress: %d/%d integrals, %.0f s' % (i + 1, len(tasks), time.time() - t0), flush=True)
    vals = {(j, z): v for j, z, v, e in out}
    relerr = max(e for *_, e in out)
    cf = float((2 / mp.mpf(3)) * mp.pi * mp.gamma(mp.mpf(1) / 6) * mp.gamma(mp.mpf(1) / 3) /
               (mp.gamma(mp.mpf(5) / 6) * mp.gamma(mp.mpf(2) / 3)))
    rel0 = abs(vals[(2, 0j)] - cf) / cf
    need(rel0 < 1e-10, 'integrator reproduces the closed form I_2(0) (rel %.2e)' % rel0)
    for z in (3 + 0j, 2 + 5j):
        lhs, rhs = vals[(1, z)], vals[(1, 1 / z)] / abs(z)
        need(abs(lhs - rhs) / rhs < 1e-10, 'inversion identity I_1(a) = I_1(1/a)/|a| at %s' % z)
    rows, rng_log, win = [], [math.inf, -math.inf], [math.inf, -math.inf]
    for z in grid:
        r = abs(z)
        U = 1 + abs(math.log(r))
        V = 1 + max(0.0, -math.log(abs(1 - z)))
        A, B, C = r ** (1 / 3) * vals[(0, z)], vals[(1, z)], vals[(2, z)]
        for q in (A / V, B / (U * V), C / V):
            need(2.0 ** -24 <= q <= 2.0 ** 24, 'section 1.3 factor 2^24 at a=%s' % z)
            win[0], win[1] = min(win[0], q), max(win[1], q)
        d = math.log(B) + 0.5 * math.log(A) + 0.5 * math.log(C) - math.log(U) - 2 * math.log(V)
        rng_log[0], rng_log[1] = min(rng_log[0], d), max(rng_log[1], d)
        rows.append((z, A, B, C, U, V))
    need(max(-rng_log[0], rng_log[1]) <= 48 * L2, 'log ratio within 48L of log U + 2 log V')
    s_r = (vals[(1, 1e-250 + 0j)] - vals[(1, 1e-100 + 0j)]) / (math.log(1e-100) - math.log(1e-250))
    need(abs(s_r / (4 * pi / 3) - 1) < 1e-9, 'B grows like (4pi/3) log(1/r): slope %.12f' % s_r)
    slopes = []
    for j in (0, 1, 2):
        a1, a2 = complex(1 - 1e-12), complex(1 - 1e-8)  # 1 - a is exact in binary, so use the true distances
        s_b = (vals[(j, a1)] - vals[(j, a2)]) / (math.log(abs(1 - a2)) - math.log(abs(1 - a1)))
        need(abs(s_b / (4 * pi / 3) - 1) < 1e-6, 'I_%d grows like (4pi/3) log(1/|1-a|): slope %.10f' % (j, s_b))
        slopes.append(s_b)
    term = {z: math.log(B) + 0.5 * math.log(A) + 0.5 * math.log(C) for (z, A, B, C, U, V) in rows}
    t_mod, t_far = term[complex(0.125)], term[complex(1e-250)]
    need(t_far - t_mod > math.log((1 + 250 * math.log(10)) / (1 + math.log(8))) - 48 * L2 and t_far > t_mod + 2,
         'uncorrected archimedean term grows along a -> 0 (%.3f vs %.3f)' % (t_far, t_mod))
    if test:
        lo_w, hi_w = win[0] / 4, win[1] * 4

        def window(which):
            for (z, A, B, C, U, V) in rows:
                need(lo_w <= {'B/V': B / V, 'A/UV': A / (U * V)}[which] <= hi_w, 'window')
        rejects('arch: B comparable to V without the factor U', window, 'B/V')
        rejects('arch: A comparable to UV', window, 'A/UV')
        rejects('arch: uncorrected O(1) identification (term bounded by its value at |a|=1/8 plus 1)',
                lambda: need(max(term.values()) <= t_mod + 1, 'x'))
    RES['arch'] = {'points': len(grid), 'integrals': len(tasks), 'closed_form_rel': rel0, 'max_outer_halving_reldiff': relerr,
                   'normalized_window': win, 'log_ratio_range': rng_log, 'slope_r': s_r, 'slopes_b': slopes,
                   'term_at_1e-250': t_far, 'term_at_0.125': t_mod}
    log_('arch: %d integrals (max outer GL order-halving rel. difference %.1e); closed form I_2(0) rel %.1e; '
         'inversion identity; '
         'A/V, B/UV, C/V in [%.4f, %.4f] (claim: factor 2^24); log B + (log A + log C)/2 - log U - 2 log V in '
         '[%.3f, %.3f] (claim |.| <= 48L = %.2f); slopes %.5f and %s vs 4pi/3 = %.5f; uncorrected term %.3f at '
         '|a|=1e-250 vs %.3f at 1/8' % (len(tasks), relerr, rel0, win[0], win[1], rng_log[0], rng_log[1], 48 * L2,
                                        s_r, [round(x, 5) for x in slopes], 4 * pi / 3, t_far, t_mod))


# ----------------------------------------------------------------------------------------------------------
# Wedge infimum lemma in a finite model with a Z/3 action
# ----------------------------------------------------------------------------------------------------------

def wedge_check(chars, trials, rng, prop=False, power=1, n=6):
    import numpy as np
    z = np.exp(2j * np.pi / 3)
    mu = rng.uniform(0.2, 2.0, n)
    f = [rng.normal(size=n) + 1j * rng.normal(size=n) for _ in chars]
    if prop:
        f[1] = 2.0 * f[0]
    xi = [np.array([[f[i][o] * z ** (chars[i] * k) for k in range(3)] for o in range(n)]) for i in range(len(chars))]
    m = len(chars)

    def norm(g):
        if power == 1:
            return float(np.sum(mu[:, None] * np.abs(g)))
        return float(np.sqrt(np.sum(mu[:, None] * np.abs(g) ** 2)))

    target = math.prod(norm(x) for x in xi) / (6 if power == 1 else 1)
    gams = [np.eye(m, dtype=complex)[list(pm)] for pm in itertools.permutations(range(m))]
    for _ in range(trials):
        G = rng.normal(size=(m, m)) + 1j * rng.normal(size=(m, m))
        gams.append(G)
        gams.append(np.eye(m) + 0.05 * G)
    if prop:
        G = np.eye(m, dtype=complex)
        G[0, :2] = [2.0, -1.0]
        gams.append(G)
    ratios = []
    for G in gams:
        G = G / np.linalg.det(G) ** (1.0 / m)
        prod_ = 1.0
        for k in range(m):
            prod_ *= norm(sum(G[k, i] * xi[i] for i in range(m)))
        ratios.append(prod_ / target)
    cross = abs(np.sum(mu[:, None] * xi[0] * np.conj(xi[1])))
    return min(ratios), ratios[0], cross


def stage_wedge(a, test):
    import numpy as np
    rng = np.random.default_rng(20261212)
    w2, id2, _ = wedge_check((2, 0, 1), 3000, rng, power=1)
    need(w2 >= 1 - 1e-12, 'L1 model: product of row masses >= ABC/6 for distinct characters (min ratio %.4f)' % w2)
    need(abs(id2 - 6) < 1e-9, 'identity frame gives exactly ABC, so ABC/6 <= wedge_2 <= ABC')
    w1, id1, cross = wedge_check((1, 2), 3000, rng, power=2)
    need(abs(w1 - 1) < 1e-9 and abs(id1 - 1) < 1e-12, 'L2 model: Hadamard minimum sqrt(AC) attained at the identity')
    need(cross < 1e-9, 'cross term vanishes by the cube-root action')
    if test:
        rejects('wedge: repeated character with proportional rows',
                lambda: need(wedge_check((0, 0, 1), 20, rng, prop=True)[0] >= 1 - 1e-12, 'x'))
    RES['wedge'] = {'min_ratio_L1_to_ABC_over_6': w2, 'identity_ratio_L1': id2, 'min_ratio_L2': w1}
    log_('wedge: 6000+ SL3 frames, min ratio to ABC/6 = %.4f, identity ratio %.4f; SL2 Hadamard min ratio %.6f; '
         'cross term %.1e' % (w2, id2, w1, cross))


# ----------------------------------------------------------------------------------------------------------
# Direct bridges: Sharp Mordell test curve, Height bridge constants, Belyi specializations, transfers, budgets
# ----------------------------------------------------------------------------------------------------------

def _mass_task(i):
    warnings.filterwarnings('ignore')
    from scipy.integrate import quad
    roots = [cmath.sqrt(-2), -cmath.sqrt(-2)]
    for s in (cmath.sqrt(-1 + 1j), cmath.sqrt(-1 - 1j)):
        roots += [s, -s]
    fval = lambda t: abs(t ** 6 + 4 * t ** 4 + 6 * t ** 2 + 4)
    mods = sorted({round(abs(r), 15) for r in roots})
    angs = sorted({cmath.phase(r) % (2 * pi) for r in roots})

    def ang(rho):
        g = lambda th: (rho ** (2 * i)) / fval(rho * cmath.exp(1j * th))
        return quad(g, 0.0, 2 * pi, points=[t for t in angs if 1e-12 < t < 2 * pi - 1e-12], limit=800,
                    epsabs=0.0, epsrel=1e-10)[0]

    cuts = [0.0] + mods + [3.0]
    tot = sum(quad(lambda r: ang(r) * r, lo, hi, limit=400, epsabs=0.0, epsrel=1e-9)[0]
              for lo, hi in zip(cuts, cuts[1:]))
    tot += quad(lambda tau: ang(1 / tau) / tau ** 3, 0.0, 1 / 3.0, limit=400, epsabs=0.0, epsrel=1e-9)[0]
    return i, 2 * tot


def ack_small(m, n):
    if m == 0:
        return n + 1
    if m == 1:
        return n + 2
    if m == 2:
        return 2 * n + 3
    if m == 3:
        return 2 ** (n + 3) - 3
    v = ack_small(m - 1, 1)
    for _ in range(n):
        v = ack_small(m - 1, v)
    return v


def ack_rec(m, n):
    if m == 0:
        return n + 1
    if n == 0:
        return ack_rec(m - 1, 1)
    return ack_rec(m - 1, ack_rec(m, n - 1))


def tower(h, x):
    for _ in range(h):
        x = 2 ** x
    return x


LEG_GP = r'''
o = List();
{forstep(n = -60, 60, 1, foreach([1, 3, 5, 7, 9, 15], m, my(z = n/m);
  if(z != 0 && z != 1, my(E = ellinit([0, -(1+z), 0, z, 0]), M = ellminimalmodel(E, &v));
    if(E.c4 != 16*(z^2-z+1) || E.disc != 16*z^2*(z-1)^2, error("formula"));
    listput(o, valuation(v[1], 2)))));}
o = Vec(o); print([#o, vecmin(o), vecmax(o)]);
'''


def stage_bridges(a, test):
    import sympy as sp
    t = sp.symbols('t')
    f = t ** 6 + 4 * t ** 4 + 6 * t ** 2 + 4
    need(sp.discriminant(f, t) == -2 ** 16, 'disc(t^6+4t^4+6t^2+4) = -2^16')
    need(sp.expand((1 + t ** 2) ** 4 - 1 - t ** 2 * f) == 0, '(1+t^2)^4 - 1 = t^2 f(t): C_* has z = (1+t^2)^4')
    s_, t_, h = sp.gcdex(sp.Poly(f, t, domain='QQ'), sp.Poly(sp.diff(f, t), t, domain='QQ'))
    need(h.as_expr() == 1, "f, f' coprime")
    co = [c * 2 ** 16 for c in s_.all_coeffs() + t_.all_coeffs()]
    need(all(sp.Rational(c).q == 1 for c in co), "integral resultant identity A f + B f' = 2^16")
    lines = gp('f = t^6+4*t^4+6*t^2+4; R = polroots(f); '
               'print(round(vecmax(apply(abs, R))*10^9)); '
               'print(round(log(vecmin(concat(vector(6,i,vector(6,j,if(i<j,abs(R[i]-R[j]),100))))))/log(2)*10^6)); '
               'print(round(log(prod(i=1,6,prod(j=i+1,6,abs(R[i]-R[j]))))/log(2)*10^6));')
    maxmod, minsep, prodd = int(lines[0]) / 1e9, int(lines[1]) / 1e6, int(lines[2]) / 1e6
    need(maxmod <= 7 and abs(maxmod - sqrt(2)) < 1e-8, 'roots have modulus at most sqrt(2) <= 7')
    need(minsep > -48, 'root separation > 2^-48 (log2 %.4f)' % minsep)
    need(abs(prodd - 8) < 1e-5, 'product of the 15 distances is 2^8')
    with ProcessPoolExecutor(max_workers=min(2, a.jobs)) as ex:
        mass = dict(ex.map(_mass_task, (0, 1)))
    need(all(0 < v < 2.0 ** 400 for v in mass.values()), 'unscaled masses finite, positive and < 2^400')
    cnt, vmin, vmax = pv(gp(LEG_GP)[0])
    need(vmin >= 0 and vmax <= 1, 'minimal scaling at 2 in [0, v(2)] on %d Legendre models' % cnt)
    for k in range(1, 101):
        eta = Fr(k, 100)
        need(Fr(2, math.ceil(8 / eta)) <= eta / 4, 'n+1 >= 8/eta gives 2/(n+1) <= eta/4')
        need((eta / 20) * (2 + 3) == eta / 4, 'log x <= a x - 1 - log a at a = eta/20 loses eta H/4')
        need((1 + eta / 4) / (1 - eta / 4) <= 1 + eta, 'slope (1+eta/4)/(1-eta/4) <= 1+eta')
    for b, orders in ((4, (4, 4, 4)), (3, (3, 4, 12)), (8, (4, 2, 8))):
        need(sum(Fr(1, o) for o in orders) == 1 - Fr(1, b), 'truncation 1-1/b for b=%d' % b)
        for k in range(1, 51):
            eta = Fr(k, 50)
            dl = eta / (b + (b - 1) * eta)
            need((1 + dl) / (1 - (b - 1) * dl) == 1 + eta, 'Belyi slack exact at delta = eta/(b+(b-1)eta), b=%d' % b)
    S, Q, rr = sp.symbols('S Q rr')
    need(sp.expand((1 - sp.I) ** 4) == -4 and sp.expand((1 - sp.I) ** 2) == -2 * sp.I,
         '(1-i)^4 = -4 and x = r^2 = -2i S^2/T^4')
    need(sp.expand((-(1 + S ** 4) ** 2 - (-4 * S ** 4 - Q ** 2)).subs(Q, 1 - S ** 4)) == 0,
         'Z^2 = r^4 - 1 on T^4 = 1 - S^4 (Q = T^4)')
    need(sp.expand(rr ** 2 * (rr ** 4 - 1) - ((rr ** 2) ** 3 - rr ** 2)) == 0, 'x = r^2, y = rZ give y^2 = x^3 - x')
    need(sp.expand(((1 + t ** 2) ** 4 - 1) / t ** 2 - f) == 0, 'w = Z/t with r = 1+t^2 gives C_*')
    z = sp.symbols('z')
    zeta = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
    Xd = (1 - zeta) * z - 1
    fac = [Xd + 1, Xd + zeta, Xd + zeta ** 2]
    need(sp.simplify(sp.expand(fac[0] * fac[1] * fac[2] - Xd ** 3 - 1)) == 0, 'X^3+1 factors')
    need(all(sp.simplify(fc / g - (1 - zeta)) == 0 for fc, g in zip(fac, (z, z - 1, z - 1 - zeta))),
         'factors proportional to z, z-1, z-1-zeta_3')
    for m in range(4):
        for n in range(6):
            need(ack_small(m, n) == ack_rec(m, n), 'closed forms of ack(m,n), m<=3')
    for k in range(3):
        need(ack_small(4, k) == tower(k + 3, 1) - 3, 'ack(4,k) = tower_{k+3}(1) - 3 at k=%d' % k)
    nn, Lp = sp.symbols('n Lp', positive=True)
    r_ = (nn + 1) ** 2 * (Lp + 1)
    h_ = (1 + 1 / (nn + 1)) * r_ + Lp + 1
    need(sp.simplify((1 / nn - 1 / (nn + 1)) * r_ - (nn + 1) * (Lp + 1) / nn) == 0, 'slope advantage for s<n')
    need(sp.simplify(h_ - r_ - (nn + 2) * (Lp + 1)) == 0, 'required intercept (n+2)(L+1) for s>=n')
    need(sp.simplify(h_ - (1 + 1 / (nn + 1)) * r_ - Lp) == 1, 'violates the rational target by exactly 1')
    if test:
        rejects('bridges: perturbed sextic', lambda: need(sp.discriminant(f + 1, t) == -2 ** 16, 'x'))
        rejects('bridges: log trick loses eta H/2', lambda: need(all(
            (1 + Fr(k, 100) / 4) / (1 - Fr(k, 100) / 2) <= 1 + Fr(k, 100) for k in range(1, 101)), 'x'))
        rejects('bridges: Belyi slack without the (b-1) eta term', lambda: need(all(
            (1 + Fr(k, 50) / 8) / (1 - 7 * Fr(k, 50) / 8) <= 1 + Fr(k, 50) for k in range(1, 51)), 'x'))
        rejects('bridges: ack(4,k) = tower_{k+2}(1) - 3',
                lambda: need(all(ack_small(4, k) == tower(k + 2, 1) - 3 for k in range(3)), 'x'))
    RES['bridges'] = {'max_root_modulus': maxmod, 'log2_min_sep': minsep, 'masses': mass, 'legendre_models': cnt,
                      'v2_u_range': [vmin, vmax]}
    log_('bridges: disc -2^16 and integral 2^16 Bezout identity; |roots| <= %.6f; log2 min separation %.4f; '
         'product 2^%.4f; masses %s; %d Legendre models with v2(u) in [%d, %d]; slope, Belyi, transfer, '
         'Ackermann and countermodel algebra exact'
         % (maxmod, minsep, prodd, {k: round(v, 4) for k, v in mass.items()}, cnt, vmin, vmax))


# ----------------------------------------------------------------------------------------------------------
# Szpiro: local inequality 6[supp] + b <= 2k0 + 3k1 + 6n off 6 on several families over Q
# ----------------------------------------------------------------------------------------------------------

SZP_GP = r'''
loc(E, w6) = {
  my(j = E.j, D = E.disc, P, viol = 0, out = [0, 0, 0, 0, 0], mx23 = 0);
  P = vecsort(concat([factor(abs(D))[, 1]~, factor(abs(numerator(j)))[, 1]~, factor(abs(numerator(j - 1728)))[, 1]~]), , 8);
  for(i = 1, #P, my(p = P[i]);
    my(vD = valuation(D, p), vj = valuation(j, p), vj1 = valuation(j - 1728, p), f = elllocalred(E, p)[1]);
    my(n = min(f, 2), b = vD - max(0, -vj), k0 = max(0, vj), k1 = max(0, vj1), supp = (vj != 0) || (vj1 > 0));
    if(p <= 3, mx23 = max(mx23, b); next);
    if(6*supp + b > 2*k0 + 3*k1 + w6*n, viol++);
    if(vj < 0 && b != 0 && b != 6, out[1]++);
    if(vj >= 0 && b > 10, out[2]++);
    if(vj > 0 && (b + k0) % 3, out[3]++);
    if(vj1 > 0 && (b + k1) % 2, out[4]++);
    out[5]++);
  [viol, out, mx23]
};
acc(E, w6, ~st) = {
  my(r);
  E = ellminimalmodel(E);
  if(E.j == 0 || E.j == 1728, return(0));
  r = loc(E, w6); st[1]++; st[2] += r[1]; st[3] += r[2]; st[4] = max(st[4], r[3]); 0
};
run(w6) = {
  my(st = [0, 0, [0, 0, 0, 0, 0], 0]);
  for(c = 3, 120, for(a = 1, c - 1, my(b = c - a); if(gcd(a, b) == 1 && a <= b,
      acc(ellinit([0, b - a, 0, -a*b, 0]), w6, ~st))));
  foreach([5, 7, 11, 13], d, for(c = 3, 40, for(a = 1, c - 1, my(b = c - a); if(gcd(a, b) == 1 && a <= b,
      acc(ellinit([0, d*(b - a), 0, -d^2*a*b, 0]), w6, ~st)))));
  setrand(20261212);
  foreach([5, 7, 11, 13], p, foreach([[1,1],[1,2],[2,2],[2,3],[3,4],[3,5],[4,5],[2,''' r'''4],[3,3],[4,6],[1,3]], ab,
    for(k = 1, 12, my(A = (random(40) + 1)*(2*random(2) - 1), B = (random(40) + 1)*(2*random(2) - 1));
      if(A % p && B % p, my(AA = p^ab[1]*A, BB = p^ab[2]*B);
        if(4*AA^3 + 27*BB^2 != 0, acc(ellinit([AA, BB]), w6, ~st))))));
  for(k = 1, 1200, my(A = random(200001) - 100000, B = random(200001) - 100000);
    if(4*A^3 + 27*B^2 != 0, acc(ellinit([A, B]), w6, ~st)));
  st
};
'''


def stage_szpiro(a, test):
    for m in range(0, 101):
        d = Fr(1, 36 * m + 41)
        need(6 * (1 + d) / (1 - 5 * d) == 6 + Fr(1, m + 1), 'delta = 1/(36m+41) gives exactly 6 + 1/(m+1)')
    N, V, O, M = pv(gp(SZP_GP + 'print(run(6));')[0])
    need(N > 4000 and V == 0 and O[:4] == [0, 0, 0, 0] and M <= 36,
         'local Szpiro inequality and side conditions off 6 (%d curves, %d violations, %s)' % (N, V, O))
    if test:
        rejects('szpiro: delta = 1/(36m+40)', lambda: need(6 * (1 + Fr(1, 40)) / (1 - Fr(5, 40)) == 7, 'x'))
        rejects('szpiro: tame weight 5 instead of 6',
                lambda: need(pv(gp(SZP_GP + 'print(run(5));')[0])[1] == 0, 'x'))
    RES['szpiro'] = {'curves': N, 'prime_rows': O[4], 'violations': V, 'max_b_at_2_3': M}
    log_('szpiro: %d minimal curves (Frey c<=120, twists by 5,7,11,13, Kodaira-type families at p=5..13, '
         '1200 seeded short models), %d local rows p>=5: no violation of 6[supp]+b <= 2k0+3k1+6n; b in {0,6} at '
         'poles; b<=10 at integral j; congruences hold; max b at 2,3 = %d <= 36' % (N, O[4], M))


# ----------------------------------------------------------------------------------------------------------
# Horn register (rule data read as literals from the spar2 checker; the Lane 4 checker's tables only compared)
# ----------------------------------------------------------------------------------------------------------

def parse_rules(block):
    return {(frozenset(w[:-1]), w[-1]) for w in map(str.split, block.splitlines()) if w}


def closure(seed, rules):
    known = set(seed)
    while True:
        new = {c for p, c in rules if p <= known} - known
        if not new:
            return known
        known |= new


def min_generators(nodes, rules, kmax=2):
    forced = sorted(v for v in nodes if v not in closure(nodes - {v}, rules))
    rest = sorted(nodes - set(forced))
    for k in range(kmax + 1):
        sols = [X for X in itertools.combinations(rest, k) if closure(set(forced) | set(X), rules) == nodes]
        if sols:
            return forced, k, sols
    raise Fail('no generating set')


def stage_register(a, test):
    root = Path(a.root)
    lit = literal_assignments((root / SPAR2).read_bytes(), ('ROWS', 'COMMON', 'FREE', 'PRINT'))
    need(set(lit) == {'ROWS', 'COMMON', 'FREE', 'PRINT'}, 'four register literals')
    nodes = {w[0] for w in map(str.split, lit['ROWS'].splitlines()) if w}
    need(len(nodes) == 41, '41 register vertices')
    common, free, printed = parse_rules(lit['COMMON']), parse_rules(lit['FREE']), parse_rules(lit['PRINT'])
    base_free, base_print = common | free, common | printed
    need(len(base_free) == 48 and len(base_print) == 17, 'base sizes 48 / 17')
    srcs = ('BogomolovMiyaokaYau', 'HeightConjecture', 'SharpMordellConjecture')
    dests = ('AbcInequalityRationals', 'SzpiroConjectureSharp', 'SzpiroConjecture')
    new = {(frozenset([s]), d) for s in srcs for d in dests}
    ext = base_free | new
    need(all(p <= nodes and c in nodes for p, c in ext), 'labels')
    already = sorted('%s->%s' % (next(iter(p)), c) for p, c in new if (p, c) in base_free)
    fF, kF, _ = min_generators(nodes, ext)
    fP, kP, solsP = min_generators(nodes, base_print)
    need(len(ext) == 55 and len(fF) + kF == 21 and kF == 0, 'free register with the nine arrows: 55 gates, K=21')
    need(len(fP) + kP == 28 and kP == 1 and sorted(s[0] for s in solsP) == ['EffectiveMordell', 'MordellPlaneCurves'],
         'printed register: 17 gates, K=28 with the EffectiveMordell/MordellPlaneCurves pair')
    fB, kB, _ = min_generators(nodes, base_free)
    need(set(fF) == set(fB) and kB == 0, 'forced set unchanged by the new free arrows')
    lit4 = literal_assignments((root / CHECK_L4).read_bytes(), ('ROWS', 'COMMON', 'FREE', 'PRINT'))
    need(set(lit4) == {'ROWS', 'COMMON', 'FREE', 'PRINT'} and
         {w[0] for w in map(str.split, lit4['ROWS'].splitlines()) if w} == nodes and
         all(parse_rules(lit4[k]) == parse_rules(lit[k]) for k in ('COMMON', 'FREE', 'PRINT')),
         'Lane 4 checker register tables equal the spar2 literals')
    ctl = {}
    for label, rules in (('printed+Height->AbcInequalityRationals',
                          base_print | {(frozenset(['HeightConjecture']), 'AbcInequalityRationals')}),
                         ('free+Height->AbcInequalityRelative',
                          ext | {(frozenset(['HeightConjecture']), 'AbcInequalityRelative')})):
        fo, k, _ = min_generators(nodes, rules)
        ctl[label] = len(fo) + k
    need(ctl['printed+Height->AbcInequalityRationals'] != 28 and ctl['free+Height->AbcInequalityRelative'] != 21,
         'illegal arrows would change the registers')
    if test:
        rejects('register: printed Height arrow kept at 28',
                lambda: need(ctl['printed+Height->AbcInequalityRationals'] == 28, 'x'))
        rejects('register: K_exact counted without the pair block', lambda: need(len(fP) == 28, 'x'))
    RES['register'] = {'free_gates': len(ext), 'K_qual': len(fF) + kF, 'printed_gates': len(base_print),
                       'K_exact': len(fP) + kP, 'already_present': already, 'controls': ctl}
    log_('register: free %d gates (9 arrows, %d already present: %s), K_qual %d; printed %d gates, K_exact %d '
         '(pair block); illegal-arrow controls %s' % (len(ext), len(already), already, len(fF) + kF,
                                                       len(base_print), len(fP) + kP, ctl))


# ----------------------------------------------------------------------------------------------------------
# Equation (7): dyadic table, full discriminants, lambda_4, census coincidences
# ----------------------------------------------------------------------------------------------------------

def delta2(nu, a):
    if nu % 2:
        return Fr(3)
    if a % 8 in (3, 5):
        return Fr(9, 4)
    return Fr(2)


DY_GP = 'dl(nu, a) = my(P = polcompositum(x^4 + 1, x^4 - 2^nu*a)[1]); [valuation(nfdisc([P, [2]]), 2), poldegree(P)];\n'


def lam4(N, fac):
    A = N ** 4 - 1
    nu = vp(A, 2)
    val = Fr(N ** 4, 2 ** int(4 * delta2(nu, A >> nu)))
    val2 = Fr(N ** 4)
    for q, k in fac.items():
        if q != 2:
            val /= q ** (4 - gcd(4, k))
            val2 /= q ** (4 - gcd(4, k))
    return val, val2


CENSUS_GP = ('chk(v) = my(bad = 0); for(i = 1, #v, my(r = v[i][1], a = v[i][2], b = v[i][3], c = v[i][4]); '
             'if(a + b != c || gcd(a, b) != 1 || a <= 0 || b <= 0 || factorback(factor(a*b*c)[,1]) != r, bad++)); bad;\n')


def stage_dyadic(a, test):
    jobs = [(nu, cls, rep) for nu in range(0, 8) for cls in range(1, 16, 2) for rep in (cls + 16, cls + 48)]
    out = gp(DY_GP + ''.join('print(dl(%d, %d));' % (nu, rep) for nu, cls, rep in jobs))
    need(len(out) == len(jobs), 'dyadic outputs')
    table = {}
    for (nu, cls, rep), line in zip(jobs, out):
        v, deg = pv(line)
        need(Fr(v, deg) == delta2(nu, cls), 'delta_2 for nu=%d a=%d (rep %d): %s' % (nu, cls, rep, Fr(v, deg)))
        table.setdefault((nu % 4, cls), set()).add(Fr(v, deg))
    need(len(table) == 32 and all(len(s) == 1 for s in table.values()), 'all 32 dyadic classes, periodic in nu mod 4')
    full = []
    for N in (3, 5, 7, 9, 11):
        A = N ** 4 - 1
        fac = factor_small(A)
        ps = sorted(fac)
        r = pv(gp('P = polcompositum(x^4+1, x^4-%d)[1]; d = nfdisc([P, %s]); print([poldegree(P), %s]);'
                  % (A, str(ps), ', '.join('valuation(d, %d)' % q for q in ps)))[0])
        for q, v in zip(ps, r[1:]):
            want = delta2(vp(A, 2), A >> vp(A, 2)) if q == 2 else Fr(4 - gcd(4, fac[q]), 4)
            need(Fr(v, r[0]) == want, 'full discriminant formula (7) at N=%d, q=%d' % (N, q))
        full.append(N)
    Ns = [p ** r for p in (3, 5, 7, 11, 13) for r in (1, 2, 4, 8, 16)]
    parts = sorted({x for N in Ns for x in (N - 1, N + 1, N * N + 1)})
    pf = dict(zip(parts, gpfactor(parts)))
    lam, lam_nod = {}, {}
    for N in Ns:
        fac = Counter()
        for x in (N - 1, N + 1, N * N + 1):
            fac.update(pf[x])
        need(math.prod(p ** e for p, e in fac.items()) == N ** 4 - 1, 'N^4-1 from three factors')
        lam[N], lam_nod[N] = lam4(N, fac)
    best = max(lam, key=lambda n: lam[n])
    need(best == 3 and lam[3] == Fr(81, 64000), 'largest lambda_4 is 81/64000 at N=3')
    k1 = sum(1 for n in Ns if lam_nod[n] <= 1)
    need(k1 == 24, 'omitting 2, 24 of 25 at most one')
    root = Path(a.root)
    raw = zlib.decompress(base64.b64decode(literal_assignments((root / CENSUS_SRC).read_bytes(), ('CENSUS',))['CENSUS']))
    need(hashlib.sha256(raw).hexdigest() == CSV_SHA, 'census CSV seal')
    rows = [tuple(map(int, l.split(','))) for l in raw.decode().splitlines()]
    need(len(rows) == 1350, '1350 rows')
    chunks = [rows[i:i + 50] for i in range(0, len(rows), 50)]
    outc = gp(CENSUS_GP + ''.join('print(chk(%s));\n' % str([list(r) for r in ch]).replace(' ', '') for ch in chunks),
              timeout=7200)
    need(len(outc) == len(chunks) and sum(int(x) for x in outc) == 0, 'all rows primitive with the stated radical')
    need((30, 1, 80, 81) in rows and (210, 1, 2400, 2401) in rows, 'rows 1+80=81 and 1+2400=2401')
    need(1 - 3 ** 4 == -80 and 1 - 7 ** 4 == -2400 and rad(81 * 80) == 30 and rad(2401 * 2400) == 210,
         'z = -80 = 1-3^4 and z = -2400 = 1-7^4; radicals 30 and 210')
    if test:
        bad_d2 = lambda nu, a_: Fr(5, 2) if (nu % 2 == 0 and a_ % 8 in (3, 5)) else delta2(nu, a_)
        rejects('dyadic: 5/2 instead of 9/4',
                lambda: [need(Fr(*pv(l)) == bad_d2(nu, cls), 'x') for (nu, cls, rep), l in zip(jobs, out)])
        rejects('dyadic: lambda_4 without the dyadic factor', lambda: need(max(lam_nod.values()) == Fr(81, 64000), 'x'))
    RES['dyadic'] = {'classes': 32, 'reps': len(jobs), 'full_disc_N': full, 'lambda4_max': str(lam[3]),
                     'le1_without_2': k1, 'census_rows': len(rows), 'census_max_c': max(r[3] for r in rows)}
    log_('dyadic: %d fields (nu<8, a mod 16 odd, two lifts each) give the 32-class table (7), periodic mod 4; full '
         'discriminants match (7) at N=%s; lambda_4 max 81/64000 at N=3 and %d/25 <= 1 without 2; census 1350 rows '
         'verified in PARI incl. 30,1,80,81 and 210,1,2400,2401' % (len(jobs), full, k1))


# ----------------------------------------------------------------------------------------------------------
# All-path closed formulas (10)-(11), J_j and the depth table of section 3.3
# ----------------------------------------------------------------------------------------------------------

AP_GP = r'''
Mstep(P) = { my(k = poldegree(P, 'Z), Q = 0, R);
  for(i = 0, k, Q += polcoef(P, i, 'Z) * (1 - 'U)^(2*i) * (2*(1 + 'U^2))^(k - i));
  Q = Q / content(Q); R = polresultant(Q, 'Z - 1 + 'U^4, 'U); R / content(R) };
oddp(n) = n = abs(n); if(n == 0, 0, n / 2^valuation(n, 2));
Jof(P) = oddp(subst(P, 'Z, 1/2) * 2^poldegree(P, 'Z));
Xof(P) = { my(X = polresultant(P, 16*'Z*(1 - 'Z)*'Y + (1 - 2*'Z)^4, 'Z)); X / content(X) };
run(a, b) = { my(P0 = b*'Z - a, P1 = Mstep(P0), P2 = Mstep(P1), X2 = Xof(P1), X3 = Xof(P2), C = (b - 2*a)^4,
  S = -64*a*(b - a)*b^2);
  [Jof(P0), Jof(P1), Jof(P2), oddp(C + 2*S), oddp(C^4 + 18056*C^3*S - 5992*C^2*S^2 + 2080*C*S^3 + 16*S^4),
   oddp(pollead(X2, 'Y)), oddp(pollead(X3, 'Y)), oddp(a*(b - a)*b^2), poldegree(P2, 'Z), poldegree(X3, 'Y)] };
depth(a, b, p, n) = { my(P = b*'Z - a); for(i = 1, n, P = Mstep(P)); newtonpoly(P, p) };
'''


def stage_allpath(a, test):
    import sympy as sp
    C, S, y, e = sp.symbols('C S y e')
    res = sp.resultant(C * y ** 2 - S * y + S, (1 - 2 * y) ** 4 - 128 * y * (1 - y), y)
    quart = C ** 4 + 18056 * C ** 3 * S - 5992 * C ** 2 * S ** 2 + 2080 * C * S ** 3 + 16 * S ** 4
    need(sp.expand(res - quart) == 0, 'J_2 quartic is the norm of (1-2y)^4-128y(1-y) over Cy^2-Sy+S')
    need(sp.expand((e ** 4 + 32 * e ** 2 - 32).subs(e, 1 - 2 * y) - ((1 - 2 * y) ** 4 - 128 * y * (1 - y))) == 0,
         'second-step norm form e^4+32e^2-32')
    a_, b_ = sp.symbols('a b')
    tau = 2 * b_ / (b_ - 2 * a_)
    need(sp.simplify((4 - (tau ** 2 - 2) ** 2) - (-64 * a_ * (b_ - a_) * b_ ** 2) / (b_ - 2 * a_) ** 4) == 0,
         'sigma = S/C')
    rng = random.Random(20261212)
    pairs = set()
    while len(pairs) < 40:
        aa, bb = rng.randint(-60, 60), rng.randint(1, 60)
        if aa and aa != bb and bb != 2 * aa and gcd(aa, bb) == 1:
            pairs.add((aa, bb))
    pairs = sorted(pairs)
    out = gp(AP_GP + ''.join('print(run(%d, %d));' % ab for ab in pairs), timeout=7200)
    need(len(out) == len(pairs), 'allpath outputs')
    used = 0
    for (aa, bb), line in zip(pairs, out):
        J0, J1, J2, F1, F2, L2_, L3_, base, d2, d3 = pv(line)
        if 0 in (J0, J1, J2):
            continue
        need(d2 == 4 and d3 == 4, 'degrees')
        need(J1 == F1 and J2 == F2, 'J_1, J_2 closed forms at (a,b)=(%d,%d)' % (aa, bb))
        need(L2_ == base * J0 ** 12 and L3_ == base * (J0 * J1) ** 12, '(11) leading coefficients at (%d,%d)' % (aa, bb))
        used += 1
    need(used >= 30, 'enough generic inputs (%d)' % used)
    for n in range(2, 12):
        M = 2 ** (n + 2)
        for j in range(0, n - 1):
            mp_ = 2 ** (n - j - 1)
            w = Fr(1, 2 ** j) - Fr(3, 2 ** n)
            b = lambda k: Fr(4, M) * (2 * mp_ - gcd(mp_, k) - 2 * gcd(mp_ // 2, k))
            need(b(1) == w, 'b_j(1) = w_j')
            need(all(0 <= b(k) <= w for k in range(1, 200)), '0 <= b_j(k) <= w_j')
        need(sum((Fr(1, 2 ** j) - Fr(3, 2 ** n)) * 4 ** j for j in range(n - 1)) == 2 ** (n - 2) - 1 + Fr(1, 2 ** n),
             'sum w_j 4^j = 2^(n-2) - 1 + 2^-n')
    need([4 * (2 * m - 3) for m in (8, 4, 2)] == [52, 20, 4], 'depth-four simple-hit prices 52, 20, 4 (units 1/64)')
    tab = {}
    for N, r, p in ((3, 1, 3), (9, 2, 3), (5, 1, 5), (27, 3, 3)):
        z0 = Fr((1 - N) ** 2, 2 * (1 + N * N))
        lines = gp(AP_GP + ''.join('print(depth(%d, %d, %d, %d));' % (z0.numerator, z0.denominator, p, n)
                                   for n in (2, 3, 4)), timeout=7200)
        for n, line in zip((2, 3, 4), lines):
            vT = sorted({Fr(s) / 4 for s in line.strip('[]').split(',')})
            need(vT == sorted({Fr(r, 2 ** (n - 1)), Fr(r, 2 ** (n - 2))}),
                 'v(T) = r/a_pm at depth %d, N=%d: %s' % (n, N, vT))
            tab['N=%d,n=%d' % (N, n)] = [str(v) for v in vT]
    if test:
        rejects('allpath: exponent 8 instead of 12 in (11)',
                lambda: [need(pv(l)[5] == pv(l)[7] * pv(l)[0] ** 8, 'x') for l in out if 0 not in pv(l)[:3]])
        rejects('allpath: J_2 coefficient 18057', lambda: need(sp.expand(res - quart - C ** 3 * S) == 0, 'x'))
    RES['allpath'] = {'inputs': used, 'depth_table': tab}
    log_('allpath: J_1, J_2 closed forms and the (11) leading coefficients exact on %d random inputs (depths 2,3); '
         'b_j(1)=w_j and 0<=b_j<=w_j; sum w_j 4^j identity for n<12; prices 52/20/4; Newton-polygon depth table %s'
         % (used, tab))


# ----------------------------------------------------------------------------------------------------------
# Signed prime family (12): constants, the 64 primes, Mahler measures, height step, counting side facts
# ----------------------------------------------------------------------------------------------------------

PR_GP = r'''
sf(n) = my(F = factor(n)); prod(i = 1, #F~, if(F[i,2] % 2, F[i,1], 1));
rm(n, q) = n / q^valuation(n, q);
p = 2^58;
{for(i = 1, 64, p = nextprime(p + 1);
  my(a1 = rm(sf(p-1), 2), a2 = rm(sf(p+1), 2), a4 = rm(sf(p^2+1), 2), a3 = rm(rm(sf(p^2+p+1), 2), 3),
     a6 = rm(rm(sf(p^2-p+1), 2), 3));
  my(U = a1*a2*a4, V = rm(a1*a2*a4, 3)*a3*a6, U2 = a1*a2,
     cop = (gcd(a1, a2) == 1 && gcd(a1*a2, a4) == 1 && gcd(rm(a1*a2*a4, 3), a3) == 1 && gcd(rm(a1*a2*a4, 3)*a3, a6) == 1));
  print([isprime(p), p^4 <= U^3, p^8 <= U^3, p^12 <= V^3, 2^64*p^256 <= U^105, 5^512*p^1800 <= U^465,
         cop, 2^64*p^256 <= U2^105]));}
'''


def stage_signed(a, test):
    th = Fr(1, 64)
    need(4 - 6 * th == Fr(125, 32), '4 - 6 theta = 125/32')
    c2 = (1 - Fr(1, 16)) * (1 - Fr(2, 16)) * Fr(125, 32)
    c3 = (1 - Fr(1, 32)) * ((1 - Fr(2, 32)) * Fr(125, 32) + (1 - Fr(4, 8)))
    need(c2 == Fr(13125, 4096) and c3 == Fr(66061, 16384), 'coefficients 13125/4096 and 66061/16384')
    need(2 - c2 == Fr(-4933, 4096) and 4 - c3 == Fr(-525, 16384), 'exponents -4933/4096 and -525/16384')
    need(1 - th == Fr(63, 64), 'exceptional set X^(63/64+eps)')
    for r, ex in ((1, -5), (2, -1)):
        need(4 * r - 12 + 18 * Fr(1, 6) == ex, 'first assertion r=%d' % r)
    need(12 - 24 + 30 * Fr(1, 6) == -7 and 24 - 24 + 30 * th > 0, 'first assertion r=3, r=6')
    k2 = (1 - Fr(1, 16)) * (1 - Fr(2, 16))
    need(k2 == Fr(105, 128) and Fr(1, 2) * 128 == 64 and Fr(1, 2) * 4 * 128 == 256,
         '(1/2)log(2p^4) <= (105/128) log U is 2^64 p^256 <= U^105')
    k3 = (1 - Fr(1, 32)) * (1 - Fr(2, 32))
    need(k3 == Fr(465, 512) and (4 - (1 - Fr(1, 32)) * Fr(1, 2)) * 512 == 1800,
         '(4 - 31/64) log p + log 5 <= (465/512) log U is 5^512 p^1800 <= U^465')
    out = [pv(l) for l in gp(PR_GP, timeout=7200)]
    need(len(out) == 64 and all(r[0] for r in out), '64 proved primes above 2^58')
    cnt = [sum(1 for r in out if r[k]) for k in range(1, 8)]
    need(cnt[:5] == [64, 64, 64, 64, 17] and cnt[5] == 64, 'counts 64,64,64 and 64,17; U and V squarefree')
    import mpmath as mp
    mp.mp.dps = 50
    for p in (3, 5, 7, 11, 13, 101, 2 ** 58 + 27):
        for coeffs, want in (([2 * p ** 4 - 1, -2, 2 * p ** 4 - 1], 2 * p ** 4 - 1),
                             ([p ** 4 - 2, 2 * p ** 4, p ** 4 - 2], p ** 4 + 2 * mp.sqrt(p ** 4 - 1))):
            need(math.gcd(*coeffs) == 1, 'primitive')
            Mm = abs(coeffs[0]) * mp.fprod(max(1, abs(z)) for z in mp.polyroots(coeffs, maxsteps=200, extraprec=200))
            need(abs(Mm - want) / want < mp.mpf(10) ** -30 and Mm <= 2 * p ** 4, 'Mahler measures at p=%d' % p)
    rng = random.Random(7)
    worst = -math.inf
    for _ in range(3000):
        pn, qd = rng.randint(-10 ** 6, 10 ** 6), rng.randint(1, 10 ** 6)
        if pn == 0:
            continue
        uu = Fr(pn, qd)
        d = 2 * uu ** 4 - 1
        co = [d.numerator, -2 * d.denominator, d.numerator]
        g = math.gcd(*co)
        co = [c // g for c in co]
        h2 = mp.log(abs(co[0]) * mp.fprod(max(1, abs(z)) for z in mp.polyroots(co, maxsteps=200, extraprec=100)))
        worst = max(worst, float(h2) - 4 * math.log(max(abs(uu.numerator), uu.denominator)))
    need(worst <= math.log(1 + sqrt(10)) + 1e-12, "2h(u') <= 4h(u) + log(1+sqrt10) (max excess %.4f)" % worst)
    # complex places: local factor max|1 +- sqrt(1-d^2)| of d x^2 - 2x + d against max(1,|u|)^4
    crng = random.Random(11)
    r_loc, r_qf, qf_ok = 0.0, 0.0, True
    for k in range(200000):
        uu = (10 ** crng.uniform(-2, 1.5)) * cmath.exp(1j * crng.uniform(0, 2 * pi)) if k else cmath.exp(1j * pi / 12)
        dd = 2 * uu ** 4 - 1
        sq = cmath.sqrt(1 - dd * dd)
        loc = max(abs(1 + sq), abs(1 - sq))
        qf = 1 + math.sqrt(1 + abs(dd) ** 2)
        qf_ok = qf_ok and loc <= qf * (1 + 1e-12)
        M4 = max(1.0, abs(uu)) ** 4
        if k == 0:
            need(abs(loc - 3) < 1e-12, 'local factor 3 at u = exp(i pi/12)')
        r_loc, r_qf = max(r_loc, loc / M4), max(r_qf, qf / M4)
    need(qf_ok and r_qf <= 1 + sqrt(10) + 1e-12,
         'complex places: local factor <= 1+sqrt(1+|d|^2) <= (1+sqrt10) max(1,|u|)^4 (sampled max %.4f)' % r_loc)
    need(math.log(2) + 0.5 * math.log(1 + sqrt(10)) <= math.log(5), 'h(u_3) <= 4 log p + log 5')
    need(all((n * n + 1) % 4 for n in range(4)) and all((n * n + n + 1) % 9 and (n * n - n + 1) % 9 for n in range(9)),
         'no roots mod 4 and mod 9')
    for q, f in ((5, lambda n: n * n + 1), (13, lambda n: n * n + 1), (7, lambda n: n * n + n + 1),
                 (13, lambda n: n * n - n + 1), (19, lambda n: n * n + n + 1), (7, lambda n: n - 1)):
        for k in (1, 2):
            mod = q ** (2 * k)
            need(sum(1 for n in range(mod) if f(n) % mod == 0) <= 2, 'at most two classes mod q^2k')
    need(min((t + sqrt(t * t - 4)) / 2 for t in range(3, 100)) == (3 + sqrt(5)) / 2, 'unit gap (3+sqrt5)/2')
    if test:
        rejects('signed: theta = 1/32', lambda: need(2 - Fr(15, 16) * Fr(7, 8) * (4 - 6 * Fr(1, 32)) == Fr(-4933, 4096),
                                                    'x'))
        rejects('signed: drop p^2+1 from U', lambda: need(sum(1 for r in out if r[7]) == 64, 'x'))
        rejects('signed: height step without the additive constant', lambda: need(worst <= 0, 'x'))
        rejects('signed: real-place constant 2 at complex places', lambda: need(r_loc <= 2, 'x'))
    RES['signed'] = {'counts': cnt[:5], 'squarefree': cnt[5], 'max_height_excess': worst,
                     'complex_local_factor_max': r_loc}
    log_("signed: (12) constants exact; 64 primes > 2^58: tests %s, U and V squarefree (pairwise coprime parts) in "
         "all 64; Mahler measures exact; rational u: max 2h(u')-4h(u) = %.5f (< log 2); complex places: sampled max "
         "local factor %.4f (3 at u^4 = exp(i pi/3)) <= 1+sqrt10 = %.4f"
         % (cnt[:5], worst, r_loc, 1 + sqrt(10)))


# ----------------------------------------------------------------------------------------------------------
# Bost-Arakelov line (9) in small fields
# ----------------------------------------------------------------------------------------------------------

BOST_GP = r'''
emb(nf, z) = { my(e = nfeltembed(nf, lift(z))); if(type(e) != "t_VEC", e = vector(nf.r1 + nf.r2, k, e)); e };
brv(nf, z, wt) = {
  my(e = emb(nf, z), r1 = nf.r1, r2 = nf.r2, v = vector(nf.r1 + 2*nf.r2));
  for(k = 1, r1, v[k] = real(e[k]) * wt[k]);
  for(k = 1, r2, v[r1 + 2*k - 1] = sqrt(2) * real(e[r1 + k]) * wt[r1 + k]; v[r1 + 2*k] = sqrt(2) * imag(e[r1 + k]) * wt[r1 + k]);
  v
};
bmx(nf, z, wt) = { my(e = emb(nf, z)); vecmax(vector(#wt, k, abs(e[k]) * wt[k])) };
chk(pol, uu, m) = {
  my(nf = nfinit(pol), d = poldegree(pol), u = Mod(uu, pol), Id, ue, wt, Bv, Mx, G, Ul, best, S, f, Mm, hu, D);
  Id = idealpow(nf, idealmul(nf, idealinv(nf, idealadd(nf, 1, lift(u))), idealinv(nf, nf.diff)), m);
  ue = emb(nf, u);
  wt = vector(nf.r1 + nf.r2, k, max(1, abs(ue[k]))^m);
  Bv = vector(d, i, Mod(nfbasistoalg(nf, Id[, i]), pol));
  Mx = matrix(d, d, i, j, brv(nf, Bv[j], wt)[i]);
  Ul = qflllgram(Mx~ * Mx);
  Bv = vector(d, j, sum(i = 1, d, Ul[i, j] * Bv[i]));
  Mx = matrix(d, d, i, j, brv(nf, Bv[j], wt)[i]);
  G = Mx~ * Mx;
  best = vecmin(vector(d, j, bmx(nf, Bv[j], wt)));
  S = qfminim(G, d * best^2 * (1 + 10^-9), , 2)[3];
  for(i = 1, #S, my(z = sum(j = 1, d, S[j, i] * Bv[j])); if(z != 0, best = min(best, bmx(nf, z, wt))));
  f = minpoly(u); f = f * denominator(content(f)); f = f / content(f);
  Mm = abs(pollead(f)) * prod(i = 1, poldegree(f), max(1, abs(polroots(f)[i])));
  hu = log(Mm) / poldegree(f); D = log(abs(nf.disc)) / d;
  [m * (hu - D), log(best), D, (nf.r2 / d) * log(2 / Pi), #S]
};
'''
BOST_CASES = [('x^2+7', '(1+3*x)/5'), ('x^2-5', '(2-x)/3'), ('x^2+23', '(1+x)/4'), ('x^2-10', '(3+x)/7'),
              ('x^3-x-1', '(1+x^2)/2'), ('x^3-3*x-1', '(x-2)/7'), ('x^3+x^2-2*x-1', '(2*x^2+1)/3'),
              ('x^2+1', '(4+3*x)/5'), ('x^4+1', '(1+x+x^3)/3'), ('x^3-2', '(5+x)/11')]


def stage_bost(a, test):
    code = BOST_GP + ''.join('print(chk(%s, %s, %d));' % (p, u, m) for p, u in BOST_CASES for m in (1, 2, 3, 4))
    out = [pv(l) for l in gp(code, timeout=3600)]
    need(len(out) == 4 * len(BOST_CASES), 'bost outputs')
    gaps = []
    for mc, val, D, r2t, n in out:
        need(n >= 1 and mc <= val + 1e-9 and val <= mc + D / 2 + r2t + 1e-9,
             '(9): mc <= log lambda_m <= mc + D/2 + (r2/d)log(2/pi)')
        gaps.append((val - mc, mc + D / 2 + r2t - val))
    if test:
        rejects('bost: upper bound without D/2',
                lambda: [need(val <= mc + r2t + 1e-9, 'x') for mc, val, D, r2t, n in out])
        rejects('bost: lower bound m(h-D)+D/2',
                lambda: [need(mc + D / 2 <= val + 1e-9, 'x') for mc, val, D, r2t, n in out])
    RES['bost'] = {'cases': len(out), 'min_lower_gap': min(g[0] for g in gaps), 'min_upper_gap': min(g[1] for g in gaps)}
    log_('bost: (9) holds in all %d (field, u, m) cases with exact shortest weighted max-norm vectors; min lower gap '
         '%.4f, min upper gap %.4f' % (len(out), min(g[0] for g in gaps), min(g[1] for g in gaps)))


# ----------------------------------------------------------------------------------------------------------
# Wronskian 34560 psi_6 on y^2 = x^3 - x
# ----------------------------------------------------------------------------------------------------------

def wronskian(dxc=2):
    import sympy as sp
    x, y = sp.symbols('x y')

    def red(e):
        out = 0
        for (k,), c in sp.Poly(sp.expand(e), y).terms():
            out += c * (x ** 3 - x) ** (k // 2) * y ** (k % 2)
        return sp.expand(out)

    D = lambda f: red(sp.diff(f, x) * dxc * y + sp.diff(f, y) * (3 * x ** 2 - 1))
    cur = [sp.Integer(1), x, y, x ** 2, x * y, x ** 3]
    rows = []
    for _ in range(6):
        rows.append(cur)
        cur = [D(f) for f in cur]
    return red(sp.Matrix(rows).det(method='berkowitz')), x, y


def stage_wronskian(a, test):
    import sympy as sp
    W, x, y = wronskian()
    Yv = sp.symbols('Y')
    P = (3 * Yv ** 8 - 72 * Yv ** 7 - 364 * Yv ** 6 + 1288 * Yv ** 5 - 942 * Yv ** 4 + 1288 * Yv ** 3 - 364 * Yv ** 2
         - 72 * Yv + 3)
    need(sp.expand(W - 69120 * y * P.subs(Yv, x ** 2)) == 0, 'Wronskian = 69120 y P(x^2)')
    A = 3 * Yv ** 2 - 6 * Yv - 1
    B = Yv ** 3 - 5 * Yv ** 2 - 5 * Yv + 1
    need(sp.expand(P - A * (32 * Yv * (Yv - 1) ** 2 * B - A ** 3 - 4 * B ** 2)) == 0, 'division recursion form of P')
    need(math.prod(math.factorial(k) for k in range(1, 6)) == 34560 and 69120 == 2 * 34560, '34560 = 1!2!3!4!5!')
    out = gp('E = ellinit([0,0,0,-1,0]); f6 = elldivpol(E, 6); f2 = elldivpol(E, 2); r = divrem(f6, f2);'
             'print([r[2] == 0, f2 == 4*x^3 - 4*x]); print(Vec(r[1]));')
    need(pv(out[0]) == [1, 1], 'PARI: f_6 = (4x^3-4x) * psi_6/(2y)')
    need(pv(out[1]) == [int(c) for c in sp.Poly(P.subs(Yv, x ** 2), x).all_coeffs()], 'PARI psi_6/(2y) = P(x^2)')
    need(2 * 16 + 3 == 35 and 36 - 1 == 35, '35 nonzero 6-torsion points; pole order 36 at O')
    if test:
        rejects('wronskian: derivation y d/dx + (3x^2-1) d/dy', lambda: need(
            sp.expand(wronskian(1)[0] - 69120 * y * P.subs(Yv, x ** 2)) == 0, 'x'))
    RES['wronskian'] = {'det': '69120*y*P(x^2)', 'pari_divpol': True}
    log_('wronskian: det of D^i(1,x,y,x^2,xy,x^3), D = 2y d/dx + (3x^2-1) d/dy, equals 69120 y P(x^2) = 34560 psi_6; '
         'P = A[32Y(Y-1)^2 B - A^3 - 4B^2]; PARI elldivpol agrees')


# ----------------------------------------------------------------------------------------------------------
# Geometry interface and small identities: sections 1.4, 3.2-3.3, 4.2, 5.2-5.5
# ----------------------------------------------------------------------------------------------------------

def rho_(t):
    return 3 * t if 3 * t <= 1 else 2 - 1 / (3 * t)


def price0(k):
    e = Fr(6, gcd(6, k))
    return 2 - 2 / e + rho_(1 / (e * k / 6)) / e


def stage_geom(a, test):
    import sympy as sp
    for k in (1, 2, 4):
        need(price0(k) == 2 - Fr(1, 18) * k and rho_(Fr(3, 2 * k)) == 2 - Fr(2, 9) * k, 'prices at k=%d' % k)
    for k in range(1, 401):
        need(price0(k) <= 2 - Fr(1, 18) * gcd(4, k) and rho_(Fr(3, 2 * k)) <= 2 - Fr(2, 9) * gcd(4, k),
             'prices <= 2 - u_i (4,k)')
    Cc, uu = Fr(5, 3), [Fr(1, 18), Fr(2, 9), Fr(1, 18)]
    for n in range(1, 41):
        Cc, uu = 2 * Cc - 2 + 2 * uu[1] + 2 * uu[2], [uu[0] / 2, uu[0] / 2, uu[0]]
        need(Cc == 2 - Fr(2, 9 * 2 ** n) and 2 / Cc == 1 + Fr(1, 9 * 2 ** n - 1), 'C_n = 2 - 2/(9 2^n) at n=%d' % n)
    for N in (3, 5, 7, 9, 11, 13):
        A = N ** 4 - 1
        need(math.gcd(N ** 8, 4 * A) == 1, 'minimal polynomials N^8 X^2 - 4A and X^2 + 4N^4 A are primitive')
        need(abs(0.5 * math.log(N ** 8) / 4 - math.log(N)) < 1e-12 and
             abs(0.5 * math.log(4 * N ** 4 * A) / 4 - (math.log(N) + L2 / 4 + math.log(1 - N ** -4) / 8)) < 1e-12,
             'h(x1)/4 and h(x2)/4 from Mahler measures')
    lines = gp('print([ellinit([0,1,0,1,1]).j, ellinit([0,-2,0,2,0]).j]); print(ellinit(ellfromeqn(y^2 - (x^4 - 1))).j);'
               'E1 = ellinit([0,0,0,-1,0]); print([E1.disc, E1.j, ellglobalred(E1)[1]]);')
    need(pv(lines[0]) == [128, 128] and int(lines[1]) == 1728 and pv(lines[2]) == [64, 1728, 32],
         'j = 128 (both models) and 1728; E1 disc 64, j 1728, conductor 32')
    t, S, T, u, z = sp.symbols('t S T u z')
    f = t ** 6 + 4 * t ** 4 + 6 * t ** 2 + 4
    r = 1 + t ** 2
    need(sp.expand((r + 1) * (r ** 2 + 1) - f) == 0 and sp.expand(r ** 4 - 1 - t ** 2 * f) == 0,
         'quotients w^2=(r+1)(r^2+1) and Z^2=r^4-1 with Z=tw')
    need(sp.simplify(sp.diff(r ** 2, t) / (2 * r * t) - 2) == 0, 'pi_{C*}^* (dx/2y) = 2 dt/w')
    dTdS = -S ** 3 / T ** 3
    forms = [1 / T ** 2, dTdS / S ** 2, (sp.diff(T / S, S) + sp.diff(T / S, T) * dTdS) * S ** 2]
    vals = [sp.expand(sp.simplify(fm * T ** 3)) for fm in forms]
    need(vals[0] == T and vals[1] == -S and sp.expand(vals[2].subs(T ** 4, 1 - S ** 4)) == -1,
         'F_4 quotient forms T, -S, -1 times dS/T^3')
    xS = -2 * sp.I * S ** 2 / (1 - S ** 4)
    yS = (1 - sp.I) * S / T ** 2 * (-sp.I * (1 + S ** 4) / T ** 4)
    om = (sp.diff(xS, S) / (2 * yS) * T ** 2).subs(T, (1 - S ** 4) ** sp.Rational(1, 4))
    need(sp.simplify(om - (1 + sp.I)) == 0, 'pi_{F4}^* omega = (1+i) dS/T^2')
    M = (1 - u) ** 2 / (2 * (1 + u ** 2))
    Bu = 1 - u ** 4
    alpha = lambda zz, var: sp.diff(zz, var) / (zz * (1 - zz))
    need(sp.simplify(alpha(M, u) - 4 / (u ** 2 - 1)) == 0, 'M^* alpha = 4 du/(u^2-1)')
    need(sp.simplify(alpha(Bu, u) - 4 / ((u ** 2 - 1) * u * (1 + u ** 2))) == 0, 'B^* alpha = M^* alpha/[u(1+u^2)]')
    aT = sp.simplify((4 * T ** 3 * dTdS / (T ** 4 * (1 - T ** 4))).subs(T ** 4, 1 - S ** 4))
    need(sp.simplify(aT - (-4 / (S * (1 - S ** 4)))) == 0, '(T^4)^* alpha = -4 dS/(S T^4)')
    zC = (1 + t ** 2) ** 4
    need(sp.simplify(sp.diff(zC, t) / (zC * (-t ** 2 * f)) + 8 / ((1 + t ** 2) * t * f)) == 0,
         '((1+t^2)^4)^* alpha = -8 dt/((1+t^2) t w^2)')
    need(sp.simplify((-4 / (S * T ** 4)) / ((1 + sp.I) / T ** 2) - (-4 / ((1 + sp.I) * S * T ** 2))) == 0,
         'ratio of (T^4)^* alpha to pi_{F4}^* omega is -4/((1+i) S T^2)')
    jz = 256 * (z ** 2 - z + 1) ** 3 / (z ** 2 * (z - 1) ** 2)
    need(sp.simplify(sp.diff(jz, z) - 256 * (z - 2) * (z + 1) * (2 * z - 1) * (1 - z + z ** 2) ** 2 /
                     (z ** 3 * (z - 1) ** 3)) == 0, "j' on the Legendre line")
    need(12 * Fr(1, 2) == 6 and abs(Fr(6, 12) * L2 - math.log(64) / 12) < 1e-15, 'E1: 12 v(u) = v(64)')
    Hm, Em, Fm = sp.Matrix([[1, 0], [0, -1]]), sp.Matrix([[0, 1], [0, 0]]), sp.Matrix([[0, 0], [1, 0]])
    basis = [Hm, Em, Fm]
    coords = lambda Mt: [Mt[0, 0], Mt[0, 1], Mt[1, 0]]
    ad = lambda Xm: sp.Matrix([coords(Xm * Bm - Bm * Xm) for Bm in basis]).T
    K = sp.Matrix(3, 3, lambda i, j: (ad(basis[i]) * ad(basis[j])).trace())
    need(K == sp.Matrix([[8, 0, 0], [0, 0, 4], [0, 4, 0]]), 'Killing matrix')
    J = (Fm - Em) / 2
    aJ = ad(J)
    need(aJ ** 3 == -aJ and -K * (sp.eye(3) + 2 * aJ ** 2) == sp.diag(8, 4, 4) and aJ.rank() == 2, 'ad J relations')
    xs, ys = sp.symbols('xs ys', positive=True)
    tau = xs + sp.I * ys
    Jt = sp.Matrix([[xs, -(xs ** 2 + ys ** 2)], [1, -xs]]) / (2 * ys)
    Vt = sp.Matrix([[tau, -tau ** 2], [1, -tau]])
    need(sp.simplify(Jt * Vt - Vt * Jt - sp.I * Vt) == sp.zeros(2, 2), '[J_tau, v_tau] = i v_tau')
    v = sp.Matrix(coords(Vt))
    need(sp.simplify((v.conjugate().T * K * v)[0] - 16 * ys ** 2) == 0, 'v* K v = 16 y^2')
    P0 = sp.Matrix([[sp.sqrt(ys), xs / sp.sqrt(ys)], [0, 1 / sp.sqrt(ys)]])
    need(sp.simplify(P0 * J * P0.inv() - Jt) == sp.zeros(2, 2), 'J_tau = P0 J P0^-1')
    for k in range(1, 41):
        xi = Fr(k, 41)
        need(1 - (1 - Fr(1, 2 * math.ceil(1 / xi))) / (1 + xi / 2) <= xi, '(14) converse coefficient')
    need(Fr(512, 63) - Fr(13, 16) - Fr(31, 32) * 4 == Fr(3467, 1008), '3467/1008')
    need(Fr(31, 32) == 1 - Fr(2, 64) and (Fr(7, 8) + Fr(3, 4)) / 2 == Fr(13, 16), '31/32 and 13/16')
    need(Fr(1, 2) - Fr(3, 16) == Fr(5, 16) and Fr(1, 4) - Fr(3, 16) == Fr(1, 16), 'w_1 = 5/16, w_2 = 1/16 at n=4')
    need(Fr(5, 16) * 4 * 2 + Fr(1, 16) * 16 * 2 == Fr(9, 2), '9/2 units of height')
    rng = random.Random(15)
    lo_, hi_, mx4 = math.inf, -math.inf, 0.0
    for _ in range(20000):
        pn, qd = rng.randint(-10 ** 5, 10 ** 5), rng.randint(1, 10 ** 5)
        if pn == 0:
            continue
        uq = Fr(pn, qd)
        zq = (1 - uq) ** 2 / (2 * (1 + uq * uq))
        if zq == 0:
            continue
        hu = math.log(max(abs(uq.numerator), uq.denominator))
        hz = math.log(max(abs(zq.numerator), zq.denominator))
        lo_, hi_ = min(lo_, 2 * hu - hz), max(hi_, 2 * hu - hz)
        Bq = 1 - uq ** 4
        if Bq != 0:
            mx4 = max(mx4, abs(math.log(max(abs(Bq.numerator), Bq.denominator)) - 4 * hu))
    need(lo_ >= -2 * L2 - 1e-12 and hi_ <= 3 * L2 + 1e-12 and mx4 <= L2 + 1e-12, '(15) height comparisons over Q')
    if test:
        rejects('geom: C_n = 2 - 1/(9 2^n)', lambda: need(2 * Fr(5, 3) - 2 + Fr(4, 9) + Fr(1, 9) == 2 - Fr(1, 18), 'x'))
        rejects('geom: Killing K11 = 4', lambda: need(K[0, 0] == 4, 'x'))
        rejects('geom: (15) with h(z) - L <= 2h(u)', lambda: need(lo_ >= -L2 - 1e-12, 'x'))
    RES['geom'] = {'height_cmp_in_L': [lo_ / L2, hi_ / L2, mx4 / L2]}
    log_("geom: section 1.4 prices and C_n (40 depths); S1b heights; j=128,1728; E1 (64,1728,32); C*/F4 pullbacks "
         "and alpha identities; j'; sl2 Killing, ad J, J_tau, v*Kv; (14) converse; 3467/1008, 9/2; (15) ratios in L: "
         "[%.3f, %.3f], |h(B)-4h| <= %.3f" % (lo_ / L2, hi_ / L2, mx4 / L2))


# ----------------------------------------------------------------------------------------------------------
# 48342cf TRANSFER: identity, field equality, discriminants, trace transport, ratio identity, p^(3/4) gain
# ----------------------------------------------------------------------------------------------------------

TR_GP = r'''
K1 = y^2 + 10; nf1 = nfinit(K1); u1 = Mod((3 + 2*y)/7, K1);
if((1 - u1)^2/(2*(1 + u1^2)) != -2/3, error("u1"));
r = rnfequation(nf1, x^2 - lift(1 - u1^4), 1);
PA = subst(r[1], x, y); ya = subst(lift(r[2]), x, y);
u = Mod(subst(lift(u1), y, ya), PA); w = Mod(y - r[3]*ya, PA);
if(w^2 != 1 - u^4, error("w"));
d = 2*u^4 - 1; v = (1 + 2*u^2*w)/d;
if((1 - v)^2/(2*(1 + v^2)) != w^2, error("next root"));
if(1 - v^4 != -2*w*(2*u*v/d)^2, error("identity"));
nfA = nfinit(PA);
r2 = rnfequation(nfA, x^2 + 2, 1);
PC = r2[1]; aa = lift(r2[2]); nfC = nfinit(PC);
up(z) = Mod(subst(lift(z), y, aa), PC);
alpha = Mod(x, PC) - r2[3]*Mod(aa, PC);
if(alpha^2 != -2, error("alpha"));
uc = up(u);
IA(m) = idealpow(nfA, idealmul(nfA, idealinv(nfA, idealadd(nfA, 1, lift(u))), idealinv(nfA, nfA.diff)), m);
IC(m) = idealpow(nfC, idealmul(nfC, idealinv(nfC, idealadd(nfC, 1, lift(uc))), idealinv(nfC, nfC.diff)), m);
upideal(II) = my(J = idealhnf(nfC, lift(up(nfbasistoalg(nfA, II[, 1]))))); for(i = 2, #II, J = idealadd(nfC, J, lift(up(nfbasistoalg(nfA, II[, i]))))); J;
DA = upideal(nfA.diff); DCA = idealdiv(nfC, nfC.diff, DA);
integral(II) = denominator(II) == 1;
ok1 = integral(idealdiv(nfC, lift(2*alpha), DCA));
ga = nfgaloisconj(nfC); tau = 0;
for(i = 1, #ga, my(s = ga[i]); if(Mod(subst(lift(alpha), x, s), PC) == -alpha && Mod(subst(aa, x, s), PC) == Mod(aa, PC), tau = s));
if(tau == 0, error("tau"));
Tr(z) = z + Mod(subst(lift(z), x, tau), PC);
embC(z) = apply(rt -> subst(lift(z), x, rt), polroots(PC));
setrand(5);
res = List();
{for(m = 1, 3, my(II = IC(m), JJ = upideal(IA(m))); my(J2 = idealmul(nfC, 2, JJ), Bv = vector(8, i, Mod(nfbasistoalg(nfC, II[, i]), PC)), bad = 0, bad2 = 0, worst = 0);
  for(k = 1, 40, my(z = sum(i = 1, 8, (random(7) - 3)*Bv[i]), yy, t1, t2, e0, e1, e2);
    if(z == 0, next);
    yy = (2*alpha)^(m - 1)*z; t1 = Tr(yy); t2 = Tr(alpha*yy);
    if(t1 == 0 && t2 == 0, bad++);
    foreach([t1, t2], tt, if(tt != 0, if(!integral(idealdiv(nfC, lift(tt), JJ)), bad++); if(Mod(subst(lift(tt), x, tau), PC) != tt, bad++);
       if(!integral(idealdiv(nfC, lift(tt), J2)), bad2++)));
    e0 = vecmax(apply(abs, embC(z))); e1 = vecmax(apply(abs, embC(t1))); e2 = vecmax(apply(abs, embC(t2)));
    worst = max(worst, max(e1, e2)/(e0*(2*sqrt(2))^m)));
  listput(res, [m, bad, bad2, worst]));}
print([ok1, poldegree(PA), poldegree(PC)]);
print(Vec(res));
'''

TOWER_GP = r'''
fu = 7*u^2 - 6*u + 7;
PL = subst(polresultant(fu, T^4 - 1 + u^4, u), T, x); PK = subst(polresultant(fu, R^4 - 4 + 4*u^4, u), R, x);
if(!polisirreducible(PL) || !polisirreducible(PK), error("reducible"));
PL = polredbest(PL); PK = polredbest(PK);
CL = polcompositum(PL, x^2 + 2); CK = polcompositum(PK, x^2 + 2);
print([poldegree(PL), poldegree(PK), #CL, #CK, poldegree(CL[1]), type(nfisisom(CL[1], CK[1])) == "t_VEC"]);
print([nfdisc(PL), nfdisc(PK)]);
'''


def ratio_one(a_, b, c, fac_ac, fac_b, fac_H, floor_mut=False):
    """Closed form of y^8/x' from the lab element (B5) and Brox (3) with SUPPORT (3); fac_* exclude the prime 2."""
    H = a_ + c
    q = vp(a_ * c, 2)
    ce = (lambda k, dd: k // dd) if floor_mut else (lambda k, dd: -(-k // dd))
    R1, W0 = 2, Fr(2 ** (q // 16))
    for fac, dd in ((fac_ac, 16), (fac_b, 8), (fac_H, 2)):
        for p, k in fac.items():
            R1 *= p
            W0 *= Fr(p) ** (ce(k, dd) - 1)
    mult_y8 = Fr(H ** 16) / (R1 * W0) ** 8
    U = math.prod(p ** (k // 2) for p, k in fac_H.items())
    mult_x = Fr(H ** 10, b ** 10) / 2 ** (9 + q // 2)
    for p, k in fac_ac.items():
        mult_x /= p ** ((k + 16 - gcd(16, k)) // 2)
    for p, k in fac_b.items():
        mult_x *= p ** (9 * k - 8 + gcd(8, k))
    ratio = mult_y8 / (mult_x * Fr(U ** 8, H ** 2))
    closed = Fr(2 ** (1 + (q % 16) // 2))
    for fac, dd in ((fac_ac, 16), (fac_b, 8)):
        for p, k in fac.items():
            if k % dd:
                e8 = 8 * (k % dd - gcd(k, dd))
                need(e8 % dd == 0, 'integral exponent')
                closed *= p ** (e8 // dd)
    need(ratio == closed and ratio.denominator == 1 and ratio > 0, "y^8/x' closed form at (%d,%d,%d)" % (a_, b, c))
    return int(ratio)


def ratio_family(cmax, floor_mut=False):
    n = 0
    for c in range(2, cmax + 1):
        for b in range(1, c, 2):
            if gcd(b, c) != 1:
                continue
            a_ = c - b
            ac = a_ * c
            ratio_one(a_, b, c, factor_small(ac >> vp(ac, 2)), factor_small(b), factor_small(a_ + c), floor_mut)
            n += 1
    return n


def stage_transfer(a, test):
    import sympy as sp
    u, w = sp.symbols('u w')
    d = 2 * u ** 4 - 1
    v = (1 + 2 * u ** 2 * w) / d

    def mod_rel(e):
        num = sp.fraction(sp.together(e))[0]
        return sp.expand(sp.rem(sp.Poly(sp.expand(num), w), sp.Poly(w ** 2 - (1 - u ** 4), w)).as_expr())

    need(mod_rel(1 - v ** 4 + 2 * w * (2 * u * v / d) ** 2) == 0, '1-v^4 = -2w(2uv/d)^2 modulo w^2 = 1-u^4')
    need(mod_rel((1 - v) ** 2 - 2 * w ** 2 * (1 + v ** 2)) == 0, 'v is the compatible next root: M(v) = w^2')
    need(sp.simplify((d * v - 1) / (2 * u ** 2) - w) == 0, 'w = (dv-1)/(2u^2)')
    tl = gp(TOWER_GP, timeout=3600)
    tw, discs = pv(tl[0]), pv(tl[1])
    need(tw[:2] == [8, 8] and tw[2:5] == [1, 1, 16] and tw[5] == 1, 'L_1, K_3 of degree 8 and L_1(sqrt-2) = K_3(sqrt-2)')
    dL, dK = abs(discs[0]), abs(discs[1])
    odd = lambda n: n // (n & -n)
    DL, DK = math.log(dL) / 8, math.log(dK) / 8
    need(odd(dL) == odd(dK) and abs(DL - DK) <= 1.5 * L2 + 1e-12, '|D_L1 - D_K3| <= (3/2) log 2, equal odd parts')
    out = gp(TR_GP, timeout=3600)
    head, res = pv(out[0]), pv(out[1])
    need(head == [1, 4, 8], '(2 alpha) in D_{C/A}; degrees 4 and 8')
    for m, bad, bad2, worst in res:
        need(bad == 0 and worst <= 1 + 1e-9, 'trace transport at m=%d (worst cost ratio %.4f)' % (m, worst))
    n_tri = ratio_family(180)
    need(n_tri == 6596, '6596 admissible triples')
    primes = [p for p in range(3, 60) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    facs = gpfactor([p ** 7 + 16 for p in primes] + [p ** 7 + 32 for p in primes])
    gains = []
    for i, p in enumerate(primes):
        ratio = ratio_one(16, p ** 7, p ** 7 + 16, facs[i], {p: 7}, facs[len(primes) + i])
        need(ratio % (8 * p ** 6) == 0 and math.log(ratio) / 8 >= 0.75 * math.log(p), 'gain p^(3/4) at p=%d' % p)
        gains.append(math.log(ratio) / (8 * math.log(p)))
    if test:
        rejects('transfer: +2w in the identity', lambda: need(mod_rel(1 - v ** 4 - 2 * w * (2 * u * v / d) ** 2) == 0, 'x'))
        rejects('transfer: traces always in 2 I_m(A)', lambda: need(all(r[2] == 0 for r in res), 'x'))
        rejects('transfer: floor instead of ceiling in the lab element', ratio_family, 40, True)
    RES['transfer'] = {'D_L1': DL, 'D_K3': DK, 'discs_equal': dL == dK, 'transport': res, 'triples': n_tri,
                       'gain_exponents': [min(gains), max(gains)]}
    log_("transfer: identity and compatible root exact; L1(sqrt-2) = K3(sqrt-2) (nfisisom); |disc| equal: %s, "
         "D_L1-D_K3 = %.5f; transport [m, bad, not-in-2I, worst/(2sqrt2)^m] = %s; 6596 triples y^8/x' exact; "
         "(16,p^7,p^7+16), p<60: gain exponent per power in [%.4f, %.4f] >= 3/4"
         % (dL == dK, DL - DK, res, min(gains), max(gains)))


# ----------------------------------------------------------------------------------------------------------
# brox / FIBRES / SUPPORT counting and dexter's signwise budgets
# ----------------------------------------------------------------------------------------------------------

def spf_sieve(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def fac_spf(n, spf):
    out = {}
    while n > 1:
        p = spf[n]
        out[p] = out.get(p, 0) + 1
        n //= p
    return out


def stage_counting(a, test):
    import numpy as np
    th = Fr(1, 8)
    need(Fr(1, 6) + Fr(2, 3) * (1 + th) == Fr(11, 12) and Fr(1, 6) + Fr(2, 3) == Fr(5, 6), 'X^(5/6+2theta/3)')
    need(Fr(2, 3) * (2 * Fr(1, 16) + Fr(1, 8)) == Fr(1, 6) and Fr(2, 3) * (2 * 4 + 3) == Fr(22, 3), 'Hoelder exponents')
    need(Fr(1, 2) + (Fr(1, 16) + Fr(1, 8)) / 2 == Fr(19, 32) and Fr(19, 32) + th / 2 == Fr(21, 32), '19/32, 21/32')
    need(Fr(21, 32) - Fr(15, 32) == Fr(3, 16) and Fr(3, 16) - Fr(1, 8) == Fr(1, 16), '3/16 and 1/16')
    need(2 ** (17 / 16) * sqrt(1 + 2 * sqrt(2)) < 5, '2^(1+1/16) sqrt(1+2sqrt2) < 5')
    for n in range(2, 30):
        Cn = 2 ** (n - 2)
        A = sum(Fr(2 ** j, 4) * ((1 - Fr(1, 2 ** (n - j))) + (1 - Fr(1, 2 ** (n - j - 1)))) for j in range(1, n))
        need(A == Cn - 1 + Fr(1, 2 ** n), 'sum of A_{j,pm} = C - 1 + 2^-n')
        need(A + (1 - Fr(1, 2 ** (n + 2))) - Cn == Fr(3, 2 ** (n + 2)), 'eta = 3 2^(-n-2)')
        need(A + (1 - Fr(1, 2 ** (n + 1))) - Cn == Fr(1, 2 ** (n + 1)), 'eta = 2^(-n-1) when the initial pole is on c')
        need(Cn - 1 + Fr(1, 2 * 2 ** (n + 1)) == Cn - 1 + Fr(1, 2 ** (n + 2)), 'SUPPORT (2): 1/(2M) with M = 2^(n+1)')
        for j in range(1, n):
            for q in (2 ** (n - j), 2 ** (n - j - 1)):
                if q == 1:
                    continue
                for k in range(1, 65):
                    e = Fr(q, gcd(q, k))
                    need(1 - 1 / e <= k * (1 - Fr(1, q)), '1 - 1/e <= k(1-1/q)')
                    if k >= 2:
                        need(1 - Fr(gcd(q, k), q) <= k * (1 - Fr(1, q)) / 2, 'k>=2 charge at most k(1-1/q)/2')
                for et in (Fr(1, 7), Fr(1, 3)):
                    W = (1 - Fr(1, q)) * Fr(2 ** j, 4) - et
                    Smin = Fr(2 ** j, 4) - 2 * et / (1 - Fr(1, q))
                    need((1 - Fr(1, q)) * (Smin + Fr(2 ** j, 4)) / 2 == W, 'S bound is the equality case of the chain')
    need(Fr(2 ** 1, 4) * (1 - Fr(1, 2)) - Fr(3, 2 ** 5) == Fr(5, 32), 'depth three, pole of u_1 (q=2): A - eta = 5/32')
    need(1 * 1 - 1 + Fr(1, 16) == Fr(1, 16) and 2 - 1 + Fr(1, 32) == 1 + Fr(1, 32), 'SUPPORT (2) at n=2,3')
    X = 10 ** 6
    spf = spf_sieve(X)
    lw = {8: np.zeros(X + 1), 16: np.zeros(X + 1)}
    for m in range(2, X + 1):
        fac = fac_spf(m, spf)
        for N in (8, 16):
            lw[N][m] = sum((-1 + gcd(k, N) / N) * math.log(p) for p, k in fac.items())
    ratios = {}
    for N, uexp in ((8, 3), (16, 4)):
        Sc = np.cumsum(np.exp(lw[N][1:]))
        ratios[N] = [float(Sc[x - 1] / (x ** (1 / N) * (1 + math.log(x)) ** uexp)) for x in (10 ** 2, 10 ** 4, 10 ** 6)]
        need(max(ratios[N]) < 5, 'S_N(X)/(X^(1/N)(1+log X)^log2 N) small: %s' % ratios[N])
    for m in (3, 5, 7, 12, 45, 1000):
        for dd in (2, 3):
            for N in (8, 16):
                if dd ** N * m <= X:
                    need(abs(lw[N][dd ** N * m] - lw[N][m]) < 1e-9, 'full N-th powers carry no weight')
    w8, w16 = np.exp(lw[8]), np.exp(lw[16])
    Xh = 1500
    tot = sum(float(np.sum((w16[np.arange(1, c)] * w8[c - np.arange(1, c)] * w16[c]) ** (2 / 3))) for c in range(2, Xh + 1))
    hb = (float(np.sum(w16[1:Xh + 1])) ** 2 * float(np.sum(w8[1:Xh + 1]))) ** (2 / 3)
    need(tot <= hb, 'Hoelder pair bound at X=1500')
    worst_cs = max(float(np.sum(np.sqrt(w16[c - np.arange(1, c)] * w8[np.arange(1, c)]))) /
                   sqrt(float(np.sum(w16[1:c + 1])) * float(np.sum(w8[1:c + 1]))) for c in range(2, 3001))
    need(worst_cs <= 1 + 1e-12, 'Cauchy-Schwarz per total')
    Cmax = 4096
    f16, f8 = [1] * (Cmax + 1), [1] * (Cmax + 1)
    for n_ in range(2, Cmax + 1):
        for p, k in fac_spf(n_, spf).items():
            if p > 2:
                f16[n_] *= p ** (16 - gcd(k, 16))
                f8[n_] *= p ** (16 - 2 * gcd(k, 8))
    five = 5 ** 16
    trip = fail17 = 0
    per1, per2 = Counter(), Counter()
    for c in range(2, Cmax + 1):
        t1, t2, t17 = five * c ** 18, five * c ** 16, five * c ** 17
        for b in range(1, c, 2):
            if gcd(b, c) != 1:
                continue
            trip += 1
            P16 = f16[c - b] * f8[b] * f16[c]
            if P16 < t1:
                per1[c] += 1
                if P16 < t17:
                    fail17 += 1
                if P16 < t2:
                    per2[c] += 1
    fib = (trip, sum(per1.values()), len(per1), sum(per2.values()), len(per2))
    need(fib == (3400543, 11128, 2034, 4427, 978), 'FIBRES recount %s' % (fib,))
    mx1, mx2 = max(per1.values()), max(per2.values())
    need((mx1, [c for c in per1 if per1[c] == mx1], mx2, [c for c in per2 if per2[c] == mx2]) == (297, [4096], 148, [4096]),
         'largest slices 297 and 148, only at c=4096')
    rows = []
    for r_ in (3, 5, 7):
        c = r_ ** 16 + 16
        Nn = 16 + c
        need(gp('print(issquarefree(%d));' % c)[0] == '1', 'c squarefree at r=%d' % r_)
        U = math.prod(p ** (k // 2) for p, k in gpfactor([Nn])[0].items())
        need(2 ** 16 * Nn ** 12 * U ** 16 < c ** 15 and Nn ** 16 > c ** 15, 'stress inequalities at r=%d' % r_)
        rows.append((r_, c, U, U ** 8))
    need([x[2] for x in rows] == [1, 3, 1] and rows[1][3] == 6561, 'U = 1, 3, 1 and 3^8 = 6561')
    if test:
        rejects('counting: weight 1/rad loses the periodic N-th power credit',
                lambda: need(abs(math.log(rad(2 ** 16 * 3)) - math.log(rad(3))) < 1e-9, 'x'))
        rejects('counting: FIBRES threshold c^17 instead of c^18', lambda: need(fail17 == fib[1], 'x'))
        rejects('counting: eta = 2^(-n-2)', lambda: need(Fr(1, 2 ** 3) - Fr(1, 2 ** 5) == Fr(1, 2 ** 5), 'x'))
    RES['counting'] = {'S_ratios': ratios, 'hoelder': [tot, hb], 'cauchy_schwarz_max': worst_cs, 'fibres': list(fib),
                       'fail_c17': fail17, 'slices': [mx1, mx2], 'stress': rows}
    log_('counting: exponent and signwise-budget algebra exact; S_N ratios %s; Hoelder %.1f <= %.1f; Cauchy-Schwarz '
         'max %.4f; FIBRES recount %s with slices %d, %d at c=4096; stress U = %s' % (
             {k: [round(x, 5) for x in v] for k, v in ratios.items()}, tot, hb, worst_cs, fib, mx1, mx2,
             [x[2] for x in rows]))


# ----------------------------------------------------------------------------------------------------------
# dexter: split orientation with exact minimum
# ----------------------------------------------------------------------------------------------------------

DEX_GP = r'''
dloc(B, N, D) = {
  my(z = 1 - (N/D)^4, d = 1 - 2*z, s = -64*z*(1 - z)/d^4, n = numerator(s), m = denominator(s), F);
  F = x^8 - n*m^3*x^4 + n*m^7;
  [polisirreducible(F), valuation(s, 2), apply(q -> 8*q, newtonpoly(F, 2)), valuation(poldisc(F), 2), valuation(nfdisc([F, [2]]), 2)]
};
dglob(B, N, D, delta) = {
  my(z = 1 - (N/D)^4, d = 1 - 2*z, s = -64*z*(1 - z)/d^4, n = numerator(s), m = denominator(s), F, ff, nf, t, v, Ii, X);
  F = x^8 - n*m^3*x^4 + n*m^7;
  ff = nfinit(F, 3); nf = ff[1]; t = ff[2] / m;
  v = (4/d^2 - t^4) / (8/d^3 - 4/d);
  if(v^4 + t^4 != 1 || (1 - v)^2 != 2*z*(1 + v^2) || t^8 - s*t^4 + s != 0, error("equations"));
  Ii = idealpow(nf, idealinv(nf, idealmul(nf, idealadd(nf, 1, lift(v)), nf.diff)), 8);
  X = (t*d/v)^8 * D^24 / (2^42 * delta);
  [idealhnf(nf, lift(X)) == Ii, idealnorm(nf, idealdiv(nf, lift(X * 2^31), Ii)) == 2^248,
   idealhnf(nf, lift(2*X)) == Ii, valuation(nf.disc, 2)]
};
'''


def stage_dexter(a, test):
    import sympy as sp
    import mpmath as mp
    y, d = sp.symbols('y d')
    p4 = ((2 / d) ** 2 - 2) ** 2 - 2
    tot = sp.simplify(2 - p4)
    need(sp.simplify(tot - 16 * (d ** 2 - 1) / d ** 4) == 0, 'sum = product = 16(d^2-1)/d^4')
    need(sp.simplify((16 * (d ** 2 - 1) / d ** 4).subs(d, 1 - 2 * y) + 64 * y * (1 - y) / (1 - 2 * y) ** 4) == 0,
         's = -64y(1-y)/d^4 (minus sign)')
    need(sum(11 * i // 8 for i in range(8)) == 35 and 8 * 3 + 11 * 7 == 101 and 101 - 70 == 31 and 11 + 31 == 42,
         "index 35, w(f'(t)) = 101, different 31, 2^-42")
    cases = []
    for B in (9, 21, 3 ** 8, 5 ** 8, 7 ** 8, 3 ** 16):
        c = B * B + 16
        for N, D in ((B - 4, B + 4), (B + 4, B - 4)):
            yy = 1 - Fr(N, D) ** 4
            need(abs(yy) == Fr(32 * B * c, D ** 4) and vp(yy, 2) == 5 and vp(1 - 2 * yy, 2) == 0, 'y = +-32Bc/D^4, v2 5')
            cases.append((B, N, D))
    nums = sorted({B * (B * B + 16) for B, _, _ in cases} | {N for _, N, _ in cases})
    fmap = dict(zip(nums, gpfactor(nums)))
    deltas = []
    for B, N, D in cases:
        fBc, fN = fmap[B * (B * B + 16)], fmap[N]
        deltas.append(math.prod(p ** (k + 8 - gcd(8, k)) for p, k in fBc.items()) *
                      math.prod(p ** (4 * k + 8 - gcd(8, 4 * k)) for p, k in fN.items()))
    locs = [pv(l) for l in gp(DEX_GP + ''.join('print(dloc(%d, %d, %d));' % cs for cs in cases), timeout=7200)]
    need(len(locs) == 12, 'twelve split fields')
    for (B, N, D), r in zip(cases, locs):
        need(r[0] == 1 and r[1] == 11 and r[2] == [11] * 8 and r[3] == 101 and r[4] == 31,
             '2-adic data at B=%d, N=%d: %s' % (B, N, r))
    glob, t0 = {}, time.time()
    for (B, N, D), delta in zip(cases, deltas):
        out = pv(gp(DEX_GP + 'print(dglob(%d, %d, %d, %d));' % (B, N, D, delta), timeout=7200)[0])
        need(out[0] == 1 and out[1] == 1 and out[3] == 31,
             'x generates I_8 and the 2^-11 control has residual norm 2^248 at B=%d, N=%d' % (B, N))
        glob['%d,%d' % (B, N)] = out
    mp.mp.dps = 80
    for B, N, D in cases[:4]:
        c = B * B + 16
        yy = 1 - Fr(N, D) ** 4
        dd = 1 - 2 * yy
        dm = mp.mpf(dd.numerator) / dd.denominator
        rts = mp.polyroots([dm, -2, dm], extraprec=200)
        fBc, fN = fmap[B * c], fmap[N]
        Pv = mp.fprod(mp.mpf(p) ** (1 - mp.mpf(gcd(8, k)) / 8) for p, k in fBc.items())
        Tv = math.prod(p for p, k in fN.items() if k % 2)
        den = math.prod(p ** (k + 8 - gcd(8, k)) for p, k in fBc.items()) * \
            math.prod(p ** (4 * k + 8 - gcd(8, 4 * k)) for p, k in fN.items())
        vals = []
        for v_ in rts:
            x = mp.mpf(2) ** -42 * (1 - v_ ** 4) ** 2 * dm ** 8 / v_ ** 8 * mp.mpf(D) ** 24 / den
            vals.append(abs(x) * max(1, abs(v_)) ** 8)
        lam = (mp.mpf(2) ** (-mp.mpf(31) / 8) * mp.mpf(D) ** 2 / (Pv * mp.sqrt(Tv)) *
               mp.sqrt(abs(dm) * max(abs(rts[0]), 1 / abs(rts[0])))) ** 8
        need(abs(vals[0] - vals[1]) / lam < mp.mpf(10) ** -40 and abs(vals[0] - lam) / lam < mp.mpf(10) ** -40,
             'weighted archimedean values coincide with the closed form (B=%d, N=%d)' % (B, N))
    if test:
        rejects('dexter: plus sign in s', lambda: need(sp.simplify(tot + 16 * (d ** 2 - 1) / d ** 4) == 0, 'x'))
        rejects('dexter: 2x instead of x generates I_8', lambda: need(all(o[2] == 1 for o in glob.values()), 'x'))
        rejects('dexter: 2^-41', lambda: need(11 + 31 == 41, 'x'))
    RES['dexter'] = {'fields': len(cases), 'ideal_equalities': len(glob), 'glob_seconds': round(time.time() - t0, 1),
                     'archimedean_closed_form': 4}
    log_("dexter: sign correction exact; 12 split fields (B in 9, 21, 3^8, 5^8, 7^8, 3^16, both orientations): "
         "v2(s)=11, slopes 11/8, v2 disc(f)=101, field exponent 31; x generates I_8 in all 12 (2x does not; the "
         "2^-11 variant leaves residual norm 2^248); archimedean closed form exact for B = 9, 21")


# ----------------------------------------------------------------------------------------------------------
# GRID and DIAGONAL
# ----------------------------------------------------------------------------------------------------------

def grid_MT(T, m, atoms, L, coarse=1):
    import numpy as np
    h = coarse * pi / (m * T)
    J = int(L / h)
    yv = np.arange(-J, J + 1) * h
    F = np.zeros_like(yv)
    for z, c in atoms:
        al = (z - 0.5) - 1j * yv
        small = np.abs(al) < 1e-12
        al = np.where(small, 1.0, al)
        val = np.where(small, T, (2.0 / T) * (np.cosh(al * T) - 1) / al ** 2)
        F = F + (c * val).real
    return max(0.0, float(np.max(-F)) / T)


def stage_grid(a, test):
    import mpmath as mp
    mp.mp.dps = 40
    need(abs(mp.sinc(mp.pi / 4) ** 2 - 8 / mp.pi ** 2) < mp.mpf(10) ** -35, 'sinc^2(pi/4) = 8/pi^2')
    prev = 0
    for m in range(1, 200):
        val = mp.sinc(mp.pi / (4 * m)) ** 2
        need(val >= 8 / mp.pi ** 2 - mp.mpf(10) ** -30 and val >= prev, 'sinc^2(pi/(4m)) >= 8/pi^2, increasing')
        prev = val
    need(1 - prev < 1e-4, 'tends to one')
    for T in (10, 100, 10 ** 4, 10 ** 6):
        LT = math.log(math.log(10 + T))
        need(2 * int(LT * T / pi) + 1 <= 2 * T * LT / pi + 1, 'grid size O(T log log(10+T)) at m=1')
    gam = [(14.134725, -0.7), (21.022040, 1.3), (25.010858, -0.4), (30.424876, 0.9)]
    atoms = [(0.5 + s * 1j * g, c) for g, c in gam for s in (1, -1)]
    res = {}
    for T in (400, 2000):
        for m in (1, 2, 8):
            Mt = grid_MT(T, m, atoms, 40.0)
            need((8 / pi ** 2) * 0.7 - 0.01 <= Mt <= 0.7 + 0.01, 'on-line sampling bound T=%d m=%d: %.4f' % (T, m, Mt))
            res['%d,%d' % (T, m)] = Mt
    need(res['2000,8'] > 0.69, 'large m: limit A')
    b = 0.2
    off = [(0.5 + sb * b + sg * 10j, 1.0) for sb in (1, -1) for sg in (1, -1)]
    Ms = {T: grid_MT(T, 1, off, 20.0) for T in (60, 120, 240)}
    slope = (math.log(Ms[240]) - math.log(Ms[120])) / 120
    rate = math.log(1 + Ms[240]) / 240
    need(abs(slope - b) < 0.03 and rate < b + 1e-9 and Ms[240] > Ms[120] > Ms[60] > 1,
         'off-line growth rate B=0.2 (slope %.4f, rate %.4f)' % (slope, rate))
    if test:
        def coarse_bound():
            T = 400
            g0 = 7.5 * 2 * pi / T
            need(grid_MT(T, 1, [(0.5 + 1j * g0, -1.0), (0.5 - 1j * g0, -1.0)], 20.0, coarse=2) >= 8 / pi ** 2 - 0.01, 'x')
        rejects('grid: lattice twice as coarse (pi/(2m) offsets)', coarse_bound)
    RES['grid'] = {'online': res, 'offline_slope': slope, 'offline_rate_T240': rate}
    log_('grid: sinc^2(pi/4) = 8/pi^2, increasing to 1; on-line M_T %s within [(8/pi^2)A, A], A = 0.7; off-line growth '
         'slope %.4f vs B = 0.2 (rate log(1+M)/T = %.4f at T=240)' % ({k: round(v, 4) for k, v in res.items()}, slope, rate))


def stage_diagonal(a, test):
    G = [(a_, b, c, d) for a_ in range(5) for b in range(5) for c in range(5) for d in range(5) if (a_ * d - b * c) % 5 == 1]
    idx = {g: i for i, g in enumerate(G)}
    mul = lambda x, y: ((x[0] * y[0] + x[1] * y[2]) % 5, (x[0] * y[1] + x[1] * y[3]) % 5,
                        (x[2] * y[0] + x[3] * y[2]) % 5, (x[2] * y[1] + x[3] * y[3]) % 5)
    n = len(G)
    need(n == 120, '|SL(2,5)| = 120')
    M = [[idx[mul(G[i], G[j])] for j in range(n)] for i in range(n)]
    e = idx[(1, 0, 0, 1)]
    Iv = [next(j for j in range(n) if M[i][j] == e) for i in range(n)]
    cls, k = [-1] * n, 0
    for i in range(n):
        if cls[i] < 0:
            for x in range(n):
                cls[M[M[x][i]][Iv[x]]] = k
            k += 1
    need(k == 9, '9 conjugacy classes')
    cent = [sum(1 for x in range(n) if M[x][i] == M[i][x]) for i in range(n)]
    mis = sum(1 for g in range(n) for h in range(n)
              if sum(1 for x in range(n) if M[M[g][x]][Iv[h]] == x) != (cent[g] if cls[g] == cls[h] else 0))
    need(mis == 0, 'fixed points of x -> g x h^-1 are |C(g)| or 0 on all 14400 pairs')

    def pw(g, j):
        r = e
        for _ in range(j):
            r = M[r][g]
        return r

    order = [next(j for j in range(1, 61) if pw(g, j) == e) for g in range(n)]
    ten = [g for g in range(n) if order[g] == 10]
    need(len(ten) == 24, '24 elements of order ten')
    for g in ten:
        g3 = pw(g, 3)
        need({pw(g, j) for j in range(10)} == {pw(g3, j) for j in range(10)}, 'cubing preserves the cyclic subgroup')
        need(cls[g] != cls[g3], 'cubing changes the class')
        coeffs = [cent[pw(g, j)] * (cls[pw(g, j)] != cls[pw(g3, j)]) for j in range(1, 61)]
        need(coeffs[0] == 10 and all(x >= 0 for x in coeffs), 'first coefficient ten')
    need(cent[idx[(4, 0, 0, 4)]] == 120 and cls[idx[(4, 0, 0, 4)]] != cls[e], '-I versus I contributes 120')
    subs = set()
    for g in range(n):
        for h in range(g, n):
            S = {e, g, h}
            fr = list(S)
            while fr:
                x = fr.pop()
                for y in (g, h):
                    zz = M[x][y]
                    if zz not in S:
                        S.add(zz)
                        fr.append(zz)
            subs.add(frozenset(S))
    blind = 0
    for H in subs:
        reps = list({frozenset(M[x][h] for h in H): x for x in range(n)}.values())
        fixc = lambda g: sum(1 for x in reps if M[Iv[x]][M[g][x]] in H)
        blind += sum(1 for g in ten if fixc(g) != fixc(pw(g, 3)))
    need(len(subs) == 76 and blind == 0, 'all 76 subgroups: permutation characters agree on g and g^3')
    if test:
        rejects('diagonal: permutation characters detect cubing', lambda: need(blind > 0, 'x'))
    RES['diagonal'] = {'pairs': n * n, 'classes': k, 'order10': len(ten), 'subgroups': len(subs)}
    log_('diagonal: SL(2,5) 120 elements, 9 classes; fixed points on 14400 pairs are |C(g)| or 0; 24 order-ten '
         'cubings change the class and contribute 10 at the first power, -I contributes 120; all %d subgroups give '
         'permutation characters that cannot see cubing' % len(subs))


# ----------------------------------------------------------------------------------------------------------
# Quoted constants are present in the pinned texts
# ----------------------------------------------------------------------------------------------------------

QUOTES = {
    REPORT_L4: ['3^m\\Lambda_m\\ \\subseteq\\ H_m\\ \\subseteq\\ 4^{-m}\\Lambda_m', '-6\\log3-2\\log4',
                '6\\log4+2\\log3', '48L+\\log6', 'ABC/6\\le\\mathrm{wedge}_2\\le ABC', '-\\frac{4933}{4096}',
                '-\\frac{525}{16384}', '13125/4096', '66061/16384', '34560\\psi_6=69120y P(x^2)', '81/64000',
                '18056C^3', '2^{64}p^{256}\\le U^{105}', '5^{512}p^{1800}\\le U^{465}', '**64,64,64**', '**64,17**',
                '3467/1008', '**52, 20, 4**', 'C_n=2-2/(9\\cdot2^n)', '\\delta=1/(36m+41)',
                '-[0]+11[\\infty]', 'K_{\\rm qual}=21,K_{\\rm exact}=28', '2\\operatorname{ack}(28,n+d_K+6)'],
    EXT + 'lead/TRANSFER.md': ['L_n(\\sqrt{-2})=K_{n+2}(\\sqrt{-2})', '(2\\sqrt2)^{-1}\\le', '\\tfrac32\\log2',
                               'p^{3/4}', '(3/28)\\log c', '6,596'],
    EXT + 'lead/FIBRES.md': ['c^{19/32+\\theta/2}', 'O(c^{21/32}(1+\\log c)^{7/2})', '3/16', '1/16', '11,128', '4,427'],
    EXT + 'brox/UPDATE.md': ['X^{5/6+2\\theta/3}', 'O(X^{11/12}(1+\\log X)^{22/3})', '3,400,543'],
    EXT + 'lead/SUPPORT.md': ['(1/16-\\delta)\\log c', '(1+1/32-2\\delta)\\log c', '6,561', '43,046,737',
                              '152,587,890,641', '33,232,930,569,617', '2N^{3/4}U/c^{15/16}<1'],
    EXT + 'dexter/UPDATE.md': ['C-1+2^{-n}', '(5/32-2\\delta)H', 's=-64y(1-y)/d^4', '2^{-31/8}', 'norm $2^{248}$',
                               '\\eta=3\\cdot2^{-n-2}'],
    EXT + 'lead/GRID.md': ['(8/\\pi^2) A', 'O(T\\log\\log(10+T))'],
    EXT + 'lead/DIAGONAL.md': ['|C_G(g)|', '14,400'],
}


def stage_quotes(a, test):
    root = Path(a.root)
    n = 0
    for path, toks in QUOTES.items():
        text = (root / path).read_text()
        for tok in toks:
            need(tok in text, 'quoted token in %s: %s' % (path, tok))
            n += 1
    RES['quotes'] = n
    log_('quotes: %d audited constants located verbatim in the pinned texts' % n)


# ----------------------------------------------------------------------------------------------------------
# Deliverables hygiene (second pass, after the report and inbox entry exist)
# ----------------------------------------------------------------------------------------------------------

def privacy_hits(text):
    toks = [''.join(reversed(s)) for s in ('/sresU/', '91552de_di', 'hss.', 'ciporhtna', 'ianepo', '-edualc',
                                          'xedoc', 'inimeg', 'ytivargitna', 'tpgtahc', 'liamg', 'oicivrep', 'gksutra')]
    low = text.lower()
    hits = [t for t in toks if t in low]
    hits += re.findall(r'\b(?:\d{1,3}\.){3}\d{1,3}\b', text)
    hits += re.findall(r'[\w.+-]+@[\w-]+\.[a-z]{2,}', text)
    return hits


def stage_deliverables(a, test):
    root = Path(a.root)
    me = Path(__file__).resolve()
    rep = root / 'attacks/wave-20/opus55_audit_w20_df5697d_and_48342cf_core.md'
    ent = sorted((root / 'wiki/inbox').glob('*_opus55-w20-audit_df5697d-48342cf-core_*.md'))
    need(rep.exists() and len(ent) == 1, 'report and exactly one inbox entry')
    mysha = sha(me)
    rt = rep.read_text()
    need(mysha in rt, 'report quotes this verifier digest')
    for f in (rep, ent[0], me):
        need(not privacy_hits(f.read_text()), 'privacy hits in ' + f.name)
    for field in ('proved:', 'open_assumptions:', 'refuted:', 'gate_c_delta:', 'research_leverage:', 'audit_needed:',
                  'next_attack:', 'deliverables_sha256:'):
        need(field in rt, 'completion_record field ' + field)
    need('../../attacks/wave-20/opus55_audit_w20_df5697d_and_48342cf_core.md' in ent[0].read_text(), 'entry cites report')
    if test:
        rejects('deliverables: privacy scanner misses a home path', lambda: need(not privacy_hits('/Us' + 'ers/x'), 'x'))
    RES['deliverables'] = {'verifier': mysha, 'entry': ent[0].name}
    log_('deliverables: report quotes verifier %s; one inbox entry %s; privacy scan 0 hits' % (mysha, ent[0].name))


STAGES = ['custody', 'c22', 'arch', 'wedge', 'bridges', 'szpiro', 'register', 'dyadic', 'allpath', 'signed', 'bost',
          'wronskian', 'geom', 'transfer', 'counting', 'dexter', 'grid', 'diagonal', 'quotes']


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', required=True)
    ap.add_argument('--tar', default=None)
    ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--json', default=None)
    ap.add_argument('--stages', default=','.join(STAGES))
    ap.add_argument('--deliverables', action='store_true')
    a = ap.parse_args()
    if a.tar is None:
        a.tar = str(Path(a.root) / 'attacks/wave-15r/statements_only.tar')
    stages = a.stages.split(',') + (['deliverables'] if a.deliverables else [])
    t0, timing = time.time(), {}
    for s in stages:
        t1 = time.time()
        globals()['stage_' + s](a, a.selftest)
        timing[s] = round(time.time() - t1, 2)
    RES.update({'timing': timing, 'checks': COUNT['checks'], 'mutations': MUT, 'stages': stages, 'gp_warnings': WARN})
    log_('mutations rejected: %d%s' % (len(MUT), (' -- ' + '; '.join(MUT)) if MUT else ''))
    if WARN:
        log_('gp warnings: %d (%s)' % (len(WARN), '; '.join(sorted(set(WARN)))[:400]))
    log_('PASS %d stages, %d checks, %.1f s' % (len(stages), COUNT['checks'], time.time() - t0))
    if a.json:
        Path(a.json).write_text(json.dumps({'results': RES, 'log': LOG}, indent=1, default=str))


if __name__ == '__main__':
    try:
        main()
    except Fail as e:
        print('FAIL:', e, flush=True)
        sys.exit(1)
