#!/usr/bin/env python3
"""Independent verifier for the cross-family audit of W19-6P1.

Audit target   attacks/wave-19/private-response-archive/prompt_w19_6p1_response.md
               ("Universal analytic tensor-power stabilization", Web 6 Pro)
Blind control  attacks/wave-19/astra_w19_universal_analytic_tensor_stabilization.md
Audit report   attacks/wave-19/fable_audit_w19_6p1_universal_analytic_tensor.md

Run from the repository root:

    uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w19_6p1_check.py --selftest

Options: --stage NAME (repeatable) runs selected stages, --list names them,
--details prints the boundary certificates, --json prints the computed tables
as JSON on standard output (the log then goes to standard error).

Everything is recomputed here from first principles, in exact arithmetic, with
code that shares nothing with the benchmark verifier:

* groups are Cayley tables of concrete models chosen to differ from the
  benchmark's (A5 = SL2(F4), S5 = PGL2(F5), 2.A5 = icosian units,
  PSL2(7) = GL3(F2), A6 = PSL2(F9), Q8 and SL2(3) = Lipschitz and Hurwitz
  units, C3:C4 as a semidirect product of residues, S3 = GL2(F2));
* every subgroup is enumerated, every linear character of every subgroup is
  built as a faithful character of a cyclic quotient, and every induced
  character is computed in Z[zeta_e], e the exponent of the group;
* the irreducible characters come from integral lattice reduction of the
  monomial characters (a virtual character of norm one and positive degree is
  irreducible) and are then verified orthonormal in Z[zeta_e];
* cone membership is decided by an exact rational simplex whose answer is
  always re-checked: a nonnegative rational decomposition, or an integer
  Farkas functional that is nonnegative on every generator and negative on
  the target;
* a threshold is "least D such that every d >= D is a member".  The infinite
  tail is closed by a third method: the complete facet list of the cyclic
  slice cone gives its exact inradius delta_r at the slice limit u_r, and

      q E_2k <= z^2 n^2k delta_r^2,   E_2k = q <chi^k, chi^k> - z n^2k,

  forces membership for all d >= k in that residue class, because the
  projected normalised power lies within sqrt(E_2d / (q n^2d)) of (z/q) u_r
  and E_2d / n^2d does not increase with d.

Claims read from the two pinned documents are parsed from their bytes (after a
SHA-256 check) and compared entry by entry with the recomputed values.  The
stage "records" checks the lines that the report quotes from four files
outside the pins (the prompt, two Wave 17 records, the anchor register); it
tolerates later edits of those files as long as the quoted text survives.
The stage "mutations" corrupts inputs and certificates and requires each
check to reject the corruption.

No Lean, lake or proof-assistant command is run.  Nothing is written to disk.
"""
import argparse
import hashlib
import io
import itertools
import json
import math
import re
import sys
import tarfile
import time
from fractions import Fraction
from math import comb, gcd
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]
PINS = {
    "response": ("attacks/wave-19/private-response-archive/prompt_w19_6p1_response.md", 36978,
                 "401af9223643bd1a275b5a468c47c007973b65f318e035c8a83db46f550f2d78"),
    "benchmark": ("attacks/wave-19/astra_w19_universal_analytic_tensor_stabilization.md", 43262,
                  "bb2c2654378283168b464e45d3499aa1086064260d34b403bdc3a95f079cd5ae"),
    "benchmark_check": ("attacks/checks/astra_w19_universal_analytic_tensor_stabilization_check.py", 33191,
                        "c1b322b0280a5171c142c41fe463367d0da407706479dce8036bfb2041a18980"),
    "archive": ("attacks/wave-15r/statements_only.tar", 346624,
                "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"),
}


# =========================================================================
#                    EXACT ENGINE: cyclotomic integers, groups, characters, LP
# =========================================================================
def lcm(a, b):
    return a * b // gcd(a, b)


# ---------------------------------------------------------------- cyclotomic
def poly_divexact(num, den):
    num = list(num)
    out = [0] * (len(num) - len(den) + 1)
    for i in range(len(out) - 1, -1, -1):
        q, r = divmod(num[i + len(den) - 1], den[-1])
        assert r == 0
        out[i] = q
        for j, c in enumerate(den):
            num[i + j] -= q * c
    assert not any(num)
    return out


_PHI = {}


def cyclotomic_poly(n):
    """Integer coefficients of Phi_n, constant term first."""
    if n not in _PHI:
        p = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                p = poly_divexact(p, cyclotomic_poly(d))
        _PHI[n] = p
    return _PHI[n]


def ramanujan(e, k):
    """c_e(k) = trace of zeta_e^k from Q(zeta_e) to Q."""
    g = gcd(e, k % e) if k % e else e
    m = e // g
    # mu(m) * phi(e) / phi(m)
    mu, x, p = 1, m, 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            mu = -mu
        p += 1
    if x > 1:
        mu = -mu
    return mu * totient(e) // totient(m)


def totient(n):
    r, x, p = n, n, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            r -= r // p
        p += 1
    if x > 1:
        r -= r // x
    return r


class Cyc:
    """Z[zeta_e] in the power basis 1, zeta, ..., zeta^(phi(e)-1)."""

    def __init__(self, e):
        self.e = e
        self.phi = cyclotomic_poly(e)
        self.deg = len(self.phi) - 1
        assert self.deg == totient(e)
        red, cur = [], [1] + [0] * (self.deg - 1)
        for _ in range(2 * e):
            red.append(tuple(cur))
            top = cur[-1]
            cur = [0] + cur[:-1]
            if top:
                for i in range(self.deg):
                    cur[i] -= top * self.phi[i]
        assert red[e] == red[0]
        self.red = red[:e]
        self.zero = tuple([0] * self.deg)
        self.one = self.red[0]
        # trace form matrix: R[i][j] = Tr(zeta^(i-j))
        self.R = [[ramanujan(e, i - j) for j in range(self.deg)] for i in range(self.deg)]

    def from_exps(self, counts):
        """counts: dict exponent -> integer multiplicity."""
        out = [0] * self.deg
        for k, c in counts.items():
            if c:
                r = self.red[k % self.e]
                for i in range(self.deg):
                    if r[i]:
                        out[i] += c * r[i]
        return tuple(out)

    def root(self, k):
        return self.red[k % self.e]

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def scale(self, a, c):
        return tuple(c * x for x in a)

    def mul(self, a, b):
        out = [0] * self.deg
        red = self.red
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        c = x * y
                        r = red[(i + j) % self.e]
                        for t in range(self.deg):
                            if r[t]:
                                out[t] += c * r[t]
        return tuple(out)

    def conj(self, a):
        out = [0] * self.deg
        for i, x in enumerate(a):
            if x:
                r = self.red[(-i) % self.e]
                for t in range(self.deg):
                    if r[t]:
                        out[t] += x * r[t]
        return tuple(out)

    def is_rational(self, a):
        return not any(a[1:])

    def rational(self, a):
        assert not any(a[1:]), a
        return a[0]

    def approx(self, a):
        return sum(x * complex(math.cos(2 * math.pi * i / self.e), math.sin(2 * math.pi * i / self.e))
                   for i, x in enumerate(a))


# -------------------------------------------------------------------- groups
class Grp:
    def __init__(self, name, elems, mulfn):
        self.name = name
        elems = list(elems)
        idx = {x: i for i, x in enumerate(elems)}
        assert len(idx) == len(elems)
        n = self.n = len(elems)
        self.elems = elems
        self.mul = [[idx[mulfn(a, b)] for b in elems] for a in elems]
        ids = [i for i in range(n) if self.mul[i][i] == i]
        assert len(ids) == 1
        self.id = ids[0]
        self.inv = [None] * n
        for i in range(n):
            row = self.mul[i]
            assert sorted(row) == list(range(n))          # Latin row
            self.inv[i] = row.index(self.id)
        for j in range(n):
            assert sorted(self.mul[i][j] for i in range(n)) == list(range(n))  # Latin column
        # element orders and the exponent
        self.order = [0] * n
        for g in range(n):
            k, x = 1, g
            while x != self.id:
                x = self.mul[x][g]
                k += 1
            self.order[g] = k
        e = 1
        for k in self.order:
            e = lcm(e, k)
        self.exp = e
        # conjugacy classes
        self.cls = [None] * n
        self.reps, self.sizes = [], []
        for g in range(n):
            if self.cls[g] is None:
                c = len(self.reps)
                members = {self.mul[self.mul[x][g]][self.inv[x]] for x in range(n)}
                for m in members:
                    self.cls[m] = c
                self.reps.append(g)
                self.sizes.append(len(members))
        self.k = len(self.reps)

    def check_associative(self, gens):
        """(ab)c = a(bc) for all a, b and c in a generating set: with the Latin
        property this is the standard generator test (Light's test)."""
        mul, n = self.mul, self.n
        for c in gens:
            rc = [mul[x][c] for x in range(n)]
            for a in range(n):
                ra = mul[a]
                for b in range(n):
                    assert rc[ra[b]] == ra[rc[b]]

    def power(self, g, k):
        x = self.id
        for _ in range(k % self.order[g]):
            x = self.mul[x][g]
        return x

    def closure(self, gens):
        seen = {self.id}
        todo = [self.id]
        mul = self.mul
        while todo:
            x = todo.pop()
            row = mul[x]
            for g in gens:
                y = row[g]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return seen

    @staticmethod
    def mask(elems):
        m = 0
        for x in elems:
            m |= 1 << x
        return m


def generate(gens, mulfn, cap=5000):
    elems = list(gens)
    seen = set(elems)
    i = 0
    while i < len(elems):
        a = elems[i]
        for g in gens:
            for c in (mulfn(a, g), mulfn(g, a)):
                if c not in seen:
                    seen.add(c)
                    elems.append(c)
                    assert len(elems) <= cap
        i += 1
    return elems


# ---- concrete models (deliberately different from the benchmark's models) ----
F4MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]


def sl2_4_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    m = F4MUL
    return (m[a][e] ^ m[b][g], m[a][f] ^ m[b][h], m[c][e] ^ m[d][g], m[c][f] ^ m[d][h])


def model_A5():
    m = F4MUL
    el = [(a, b, c, d) for a in range(4) for b in range(4) for c in range(4) for d in range(4)
          if m[a][d] ^ m[b][c] == 1]
    return Grp("A5", el, sl2_4_mul)


def pgl2_5_norm(M):
    for x in M:
        if x % 5:
            inv = pow(x, 3, 5)
            return tuple((inv * y) % 5 for y in M)
    raise AssertionError


def pgl2_5_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return pgl2_5_norm(((a * e + b * g) % 5, (a * f + b * h) % 5, (c * e + d * g) % 5, (c * f + d * h) % 5))


def model_S5():
    el = sorted({pgl2_5_norm((a, b, c, d)) for a in range(5) for b in range(5) for c in range(5)
                 for d in range(5) if (a * d - b * c) % 5})
    return Grp("S5", el, pgl2_5_mul)


def ico_smul(x, y):          # (a + b sqrt5)(c + d sqrt5), denominators handled by the caller
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def ico_mul(p, q):
    """Hamilton product of quaternions with coordinates (a + b sqrt5)/4."""
    def comb(terms):
        A = B = 0
        for s, x, y in terms:
            u = ico_smul(x, y)
            A += s * u[0]
            B += s * u[1]
        assert A % 4 == 0 and B % 4 == 0
        return (A // 4, B // 4)
    p0, p1, p2, p3 = p
    q0, q1, q2, q3 = q
    return (comb([(1, p0, q0), (-1, p1, q1), (-1, p2, q2), (-1, p3, q3)]),
            comb([(1, p0, q1), (1, p1, q0), (1, p2, q3), (-1, p3, q2)]),
            comb([(1, p0, q2), (-1, p1, q3), (1, p2, q0), (1, p3, q1)]),
            comb([(1, p0, q3), (1, p1, q2), (-1, p2, q1), (1, p3, q0)]))


def model_2A5():
    s = ((2, 0), (2, 0), (2, 0), (2, 0))            # (1 + i + j + k)/2
    t = ((1, 1), (2, 0), (-1, 1), (0, 0))           # (phi + i + phi^-1 j)/2
    el = generate([s, t], ico_mul, cap=121)
    return Grp("2.A5", el, ico_mul)


def gl3_2_mul(A, B):
    out = []
    for r in A:
        x = 0
        for i in range(3):
            if r >> i & 1:
                x ^= B[i]
        out.append(x)
    return tuple(out)


def model_PSL27():
    el = []
    for A in itertools.product(range(1, 8), repeat=3):
        r0, r1, r2 = A
        span = {0, r0, r1, r0 ^ r1, r2, r0 ^ r2, r1 ^ r2, r0 ^ r1 ^ r2}
        if len(span) == 8:
            el.append(A)
    return Grp("PSL2(7)", el, gl3_2_mul)


def f9_mul(x, y):
    return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)


def f9_add(x, y):
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)


def psl2_9_norm(M):
    N = tuple(((-x[0]) % 3, (-x[1]) % 3) for x in M)
    return min(M, N)


def psl2_9_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return psl2_9_norm((f9_add(f9_mul(a, e), f9_mul(b, g)), f9_add(f9_mul(a, f), f9_mul(b, h)),
                        f9_add(f9_mul(c, e), f9_mul(d, g)), f9_add(f9_mul(c, f), f9_mul(d, h))))


def model_A6():
    F = [(a, b) for a in range(3) for b in range(3)]
    el = set()
    for a in F:
        for b in F:
            for c in F:
                for d in F:
                    det = f9_add(f9_mul(a, d), tuple((-x) % 3 for x in f9_mul(b, c)))
                    if det == (1, 0):
                        el.add(psl2_9_norm((a, b, c, d)))
    return Grp("A6", sorted(el), psl2_9_mul)


def ham_mul(p, q):
    p0, p1, p2, p3 = p
    q0, q1, q2, q3 = q
    return (p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3, p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2,
            p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1, p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0)


def model_Q8():
    el = []
    for i in range(4):
        for s in (1, -1):
            v = [0, 0, 0, 0]
            v[i] = s
            el.append(tuple(v))
    return Grp("Q8", el, ham_mul)


def hurwitz_mul(p, q):                 # doubled coordinates
    r = ham_mul(p, q)
    assert all(x % 2 == 0 for x in r)
    return tuple(x // 2 for x in r)


def model_SL23():
    el = []
    for i in range(4):
        for s in (2, -2):
            v = [0, 0, 0, 0]
            v[i] = s
            el.append(tuple(v))
    el += list(itertools.product((1, -1), repeat=4))
    return Grp("SL2(3)", el, hurwitz_mul)


def model_Dic3():
    el = [(a, b) for a in range(3) for b in range(4)]
    return Grp("Dic3", el, lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 3, (x[1] + y[1]) % 4))


def gl2_2_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % 2, (a * f + b * h) % 2, (c * e + d * g) % 2, (c * f + d * h) % 2)


def model_S3():
    el = [M for M in itertools.product(range(2), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 2]
    return Grp("S3", el, gl2_2_mul)


def model_C2xA5():
    m = F4MUL
    base = [(a, b, c, d) for a in range(4) for b in range(4) for c in range(4) for d in range(4)
            if m[a][d] ^ m[b][c] == 1]
    el = [(s, g) for s in range(2) for g in base]
    return Grp("C2xA5", el, lambda x, y: (x[0] ^ y[0], sl2_4_mul(x[1], y[1])))


MODELS = {"A5": model_A5, "S5": model_S5, "2.A5": model_2A5, "PSL2(7)": model_PSL27, "A6": model_A6,
          "Q8": model_Q8, "SL2(3)": model_SL23, "Dic3": model_Dic3, "S3": model_S3, "C2xA5": model_C2xA5}
ORDERS = {"A5": 60, "S5": 120, "2.A5": 120, "PSL2(7)": 168, "A6": 360, "Q8": 8, "SL2(3)": 24, "Dic3": 12,
          "S3": 6, "C2xA5": 120}


# ---------------------------------------------------------------- subgroups
class Sub:
    __slots__ = ("mask", "elems", "gens", "order", "cyclic", "abelian", "nconj", "derived", "idx")


def all_subgroups(G):
    """Every subgroup of G: class representatives and the mask of every conjugate."""
    mul, inv, n = G.mul, G.inv, G.n
    known = {}
    reps = []

    def add(elems, gens):
        mask = Grp.mask(elems)
        if mask in known:
            return
        s = Sub()
        s.idx = len(reps)
        s.mask, s.elems, s.gens, s.order = mask, sorted(elems), list(gens), len(elems)
        conj = set()
        for x in range(n):
            xi = inv[x]
            m = 0
            rowx = mul[x]
            for h in s.elems:
                m |= 1 << mul[rowx[h]][xi]
            conj.add(m)
        for m in conj:
            assert m not in known
            known[m] = s.idx
        s.nconj = len(conj)
        s.cyclic = any(G.order[h] == s.order for h in s.elems)
        s.abelian = all(mul[a][b] == mul[b][a] for a in s.gens for b in s.gens)
        reps.append(s)

    add({G.id}, [])
    i = 0
    while i < len(reps):
        H = reps[i]
        i += 1
        covered = H.mask
        for g in range(n):
            if covered >> g & 1:
                continue
            # the double coset H g H gives the same <H, g>
            for a in H.elems:
                ag = mul[a][g]
                for b in H.elems:
                    covered |= 1 << mul[ag][b]
            K = G.closure(H.gens + [g])
            add(K, H.gens + [g])
    return reps, known


def derived_mask(G, H):
    mul, inv = G.mul, G.inv
    comms = set()
    for a in H.elems:
        for b in H.elems:
            comms.add(mul[mul[a][b]][mul[inv[a]][inv[b]]])
    return Grp.mask(G.closure(sorted(comms)))


def linear_characters(G, H, known):
    """All homomorphisms H -> mu_e as dicts element -> exponent mod e.

    A linear character is a faithful character of a cyclic quotient H/J."""
    e, mul = G.exp, G.mul
    dmask = derived_mask(G, H)
    dorder = bin(dmask).count("1")
    out = []
    total = 0
    for J in known:
        if J & ~H.mask or dmask & ~J:
            continue
        jorder = bin(J).count("1")
        c = H.order // jorder
        gen = None
        for h in H.elems:
            x, k = h, 1
            while not J >> x & 1:
                x = mul[x][h]
                k += 1
            if k == c:
                gen = h
                break
        if gen is None:
            continue
        jel = [x for x in H.elems if J >> x & 1]
        level = {}
        x = G.id
        for i in range(c):
            for j in jel:
                level[mul[x][j]] = i
            x = mul[x][gen]
        assert len(level) == H.order
        for a in range(c):
            if gcd(a, c) != 1 and c != 1:
                continue
            if c == 1 and a != 0:
                continue
            th = {x: (a * i * (e // c)) % e for x, i in level.items()}
            out.append((J, c, th))
            total += 1
    assert total == H.order // dorder, (total, H.order, dorder)
    # homomorphism check on every pair (cheap for the groups used here)
    for J, c, th in out:
        if c == 1:
            continue
        for x in H.elems:
            rx = mul[x]
            tx = th[x]
            for y in H.elems:
                assert th[rx[y]] == (tx + th[y]) % e
    return out


def transversal(G, H):
    seen, reps = 0, []
    mul = G.mul
    for t in range(G.n):
        if not seen >> t & 1:
            reps.append(t)
            for h in H.elems:
                seen |= 1 << mul[t][h]
    assert len(reps) * H.order == G.n
    return reps


# ---------------------------------------------------------------- characters
class Ring:
    """Character ring of G with every induced linear character."""

    def __init__(self, G, verbose=False):
        self.G = G
        self.C = C = Cyc(G.exp)
        mul, inv = G.mul, G.inv
        self.subs, self.known = all_subgroups(G)
        # monomial characters: (subgroup index, kernel mask, quotient order, values)
        self.mono = []
        for H in self.subs:
            T = transversal(G, H)
            for J, c, th in linear_characters(G, H, self.known):
                vals = []
                for g in G.reps:
                    cnt = {}
                    for t in T:
                        y = mul[mul[inv[t]][g]][t]
                        if H.mask >> y & 1:
                            k = th[y]
                            cnt[k] = cnt.get(k, 0) + 1
                    vals.append(C.from_exps(cnt))
                assert C.rational(vals[G.cls[G.id]]) == G.n // H.order
                self.mono.append({"H": H.idx, "J": J, "c": c, "vals": vals, "trivial": c == 1, "theta": th})
        self._prep()
        self._irreducibles()
        self._coordinates()
        self._structure()

    # fast integer-valued inner product for virtual characters (trace form)
    def _prep(self):
        self.norm_den = self.G.n * self.C.deg

    def _dual(self, vals):
        C, G = self.C, self.G
        out = []
        for c, v in enumerate(vals):
            w = [0] * C.deg
            for i in range(C.deg):
                Ri = C.R[i]
                s = 0
                for j in range(C.deg):
                    if v[j]:
                        s += Ri[j] * v[j]
                w[i] = s * G.sizes[c]
            out.append(w)
        return out

    def _ip_dual(self, a, bdual):
        """<a, b> for virtual characters, b given by its trace-dual."""
        s = 0
        for va, wb in zip(a, bdual):
            for x, y in zip(va, wb):
                if x:
                    s += x * y
        q, r = divmod(s, self.norm_den)
        assert r == 0, "inner product of virtual characters must be an integer"
        return q

    def ip_exact(self, a, b):
        """Rigorous <a, b>: exact product in Z[zeta_e], rationality asserted."""
        C, G = self.C, self.G
        tot = C.zero
        for c in range(G.k):
            tot = C.add(tot, C.scale(C.mul(a[c], C.conj(b[c])), G.sizes[c]))
        val = C.rational(tot)
        return Fraction(val, G.n)

    def _irreducibles(self):
        C, G = self.C, self.G
        k = G.k
        id_c = G.cls[G.id]

        def degree(v):
            return C.rational(v[id_c])

        def sub(a, b, m):
            return [C.sub(x, C.scale(y, m)) for x, y in zip(a, b)]

        def iszero(v):
            return all(not any(x) for x in v)

        irr, irr_dual = [], []
        pool = []            # entries [vals, dual, norm]

        def norm_of(v):
            return self._ip_dual(v, self._dual(v))

        def push(v):
            for d_, p in zip(irr_dual, irr):
                m = self._ip_dual(v, d_)
                if m:
                    v = sub(v, p, m)
            if iszero(v):
                return
            pool.append([v, self._dual(v), norm_of(v)])
            reduce_pool()

        def promote():
            found = True
            while found:
                found = False
                for it in pool:
                    if it[2] == 1:
                        v = it[0]
                        if degree(v) < 0:
                            v = [C.scale(x, -1) for x in v]
                        pool.remove(it)
                        irr.append(v)
                        dv = self._dual(v)
                        irr_dual.append(dv)
                        newpool = []
                        for w, _, _ in pool:
                            m = self._ip_dual(w, dv)
                            if m:
                                w = sub(w, v, m)
                            if not iszero(w):
                                newpool.append([w, self._dual(w), norm_of(w)])
                        pool[:] = newpool
                        found = True
                        break

        def reduce_pool():
            promote()
            changed = True
            while changed:
                changed = False
                pool.sort(key=lambda it: it[2])
                for i in range(len(pool)):
                    for j in range(len(pool)):
                        if i == j or pool[i][2] > pool[j][2]:
                            continue
                        a, b = pool[i], pool[j]
                        m = self._ip_dual(b[0], a[1])
                        mu = (2 * m + a[2]) // (2 * a[2])      # nearest integer
                        if mu and b[2] - 2 * mu * m + mu * mu * a[2] < b[2]:
                            w = sub(b[0], a[0], mu)
                            if iszero(w):
                                pool.pop(j)
                            else:
                                pool[j] = [w, self._dual(w), norm_of(w)]
                            changed = True
                            break
                    if changed:
                        break
                if changed:
                    promote()

        order = sorted(range(len(self.mono)), key=lambda i: (degree(self.mono[i]["vals"]), i))
        for i in order:
            if len(irr) == k:
                break
            push([tuple(x) for x in self.mono[i]["vals"]])
        assert len(irr) == k, (G.name, len(irr), k, [it[2] for it in pool])
        # rigorous verification: orthonormal virtual characters of positive degree
        for i in range(k):
            assert degree(irr[i]) > 0
            for j in range(k):
                assert self.ip_exact(irr[i], irr[j]) == (1 if i == j else 0)
        assert sum(degree(v) ** 2 for v in irr) == G.n
        self.irr = irr
        self.irr_dual = irr_dual
        self.deg = [degree(v) for v in irr]

    def coords(self, vals):
        """Coordinates of a virtual character in the irreducible basis, with an
        exact reconstruction check in Z[zeta_e]."""
        C = self.C
        co = [self._ip_dual(vals, d) for d in self.irr_dual]
        for c in range(self.G.k):
            tot = C.zero
            for m, chi in zip(co, self.irr):
                if m:
                    tot = C.add(tot, C.scale(chi[c], m))
            assert tot == tuple(vals[c]), "reconstruction failed"
        return co

    def _coordinates(self):
        for m in self.mono:
            m["co"] = self.coords(m["vals"])
            assert all(x >= 0 for x in m["co"])

    def _structure(self):
        C, k = self.C, self.G.k
        self.N = [[None] * k for _ in range(k)]
        for i in range(k):
            for j in range(i, k):
                prod = [C.mul(a, b) for a, b in zip(self.irr[i], self.irr[j])]
                co = self.coords(prod)
                assert all(x >= 0 for x in co)
                self.N[i][j] = self.N[j][i] = co

    def times(self, vec, i):
        """Coordinates of (sum vec_j chi_j) * chi_i."""
        k = self.G.k
        out = [0] * k
        for j, m in enumerate(vec):
            if m:
                row = self.N[i][j]
                for t in range(k):
                    if row[t]:
                        out[t] += m * row[t]
        return out

    def powers(self, i, dmax):
        """Coordinates of chi_i^d for d = 0..dmax."""
        k = self.G.k
        triv = self.trivial_index()
        v = [0] * k
        v[triv] = 1
        out = [v]
        for _ in range(dmax):
            v = self.times(v, i)
            out.append(v)
        return out

    def trivial_index(self):
        C = self.C
        for i, v in enumerate(self.irr):
            if all(x == C.one for x in v):
                return i
        raise AssertionError


# ---------------------------------------------------------------- exact LP
def primitive(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    if g > 1:
        return tuple(x // g for x in v)
    return tuple(v)


def frac_to_int(vec):
    den = 1
    for x in vec:
        den = lcm(den, Fraction(x).denominator)
    return [int(Fraction(x) * den) for x in vec], den


def solve_cone(cols, b):
    """Exact phase-one simplex (Bland). cols: list of integer vectors, b integer
    vector with b >= 0. Returns ("in", {j: Fraction}) with sum x_j cols[j] = b,
    or ("out", w) with w integer, w.col >= 0 for all columns and w.b < 0."""
    m = len(b)
    n = len(cols)
    assert all(x >= 0 for x in b)
    # basis: indices >= n are artificials
    basis = [n + i for i in range(m)]
    Binv = [[Fraction(int(i == j)) for j in range(m)] for i in range(m)]
    xB = [Fraction(x) for x in b]
    while True:
        cB = [1 if j >= n else 0 for j in basis]
        y = [sum(cB[i] * Binv[i][t] for i in range(m)) for t in range(m)]
        yi, yden = frac_to_int(y)
        enter = None
        for j in range(n):
            col = cols[j]
            s = 0
            for t in range(m):
                if col[t]:
                    s += yi[t] * col[t]
            if s > 0:                      # reduced cost  -y.A_j < 0
                enter = j
                break
        if enter is None:
            break
        col = cols[enter]
        d = [sum(Binv[i][t] * col[t] for t in range(m) if col[t]) for i in range(m)]
        best, row = None, None
        for i in range(m):
            if d[i] > 0:
                r = xB[i] / d[i]
                if best is None or r < best or (r == best and basis[i] < basis[row]):
                    best, row = r, i
        assert row is not None
        piv = d[row]
        Binv[row] = [x / piv for x in Binv[row]]
        xB[row] = xB[row] / piv
        for i in range(m):
            if i != row and d[i]:
                f = d[i]
                Binv[i] = [x - f * z for x, z in zip(Binv[i], Binv[row])]
                xB[i] -= f * xB[row]
        basis[row] = enter
    obj = sum(xB[i] for i in range(m) if basis[i] >= n)
    if obj == 0:
        sol = {}
        for i in range(m):
            if basis[i] < n and xB[i]:
                sol[basis[i]] = xB[i]
        return "in", sol
    w = primitive([-x for x in yi])
    return "out", w


def check_in(cols, b, sol):
    tot = [Fraction(0)] * len(b)
    for j, x in sol.items():
        assert x >= 0
        for t, c in enumerate(cols[j]):
            if c:
                tot[t] += x * c
    return all(tot[t] == b[t] for t in range(len(b)))


def check_out(cols, b, w):
    return all(sum(x * y for x, y in zip(w, c)) >= 0 for c in cols) and sum(x * y for x, y in zip(w, b)) < 0


class Cone:
    """A finitely generated cone with cached, directly checked certificates."""

    def __init__(self, cols):
        cols = sorted({primitive(c) for c in cols if any(c)})
        self.cols = cols
        self.duals = []            # verified: nonnegative on every column
        self.nlp = 0

    def dual_ok(self, w):
        return all(sum(x * y for x, y in zip(w, c)) >= 0 for c in self.cols)

    def member(self, b):
        """Returns (True, sol) or (False, w); every answer is verified."""
        b = list(b)
        if not any(b):
            return True, {}
        for w in self.duals:
            if sum(x * y for x, y in zip(w, b)) < 0:
                return False, w
        self.nlp += 1
        kind, cert = solve_cone(self.cols, b)
        if kind == "in":
            assert check_in(self.cols, b, cert)
            return True, cert
        assert check_out(self.cols, b, cert)
        self.duals.append(cert)
        return False, cert


# ------------------------------------------ labelled tables, slices, thresholds
INF = float("inf")
SYSTEMS = ["M_all", "M_ab", "M_cyc", "C_all", "C_ab", "C_cyc", "U_all"]


# ------------------------------------------------------------------ labels
def label_irreducibles(R):
    """Returns the list of labels in table order (trivial first) and the
    permutation of irreducible indices realizing it."""
    G, C = R.G, R.C
    name = G.name
    k = G.k
    triv = R.trivial_index()
    deg = R.deg
    val = lambda i, c: C.approx(R.irr[i][c])
    cls_order = [G.order[g] for g in G.reps]

    def first_class(order, size=None):
        for c in range(k):
            if cls_order[c] == order and (size is None or G.sizes[c] == size):
                return c
        raise AssertionError

    def by_deg(d):
        return [i for i in range(k) if deg[i] == d and i != triv]

    def product_index(i, j):
        co = R.N[i][j]
        assert sum(co) == 1
        return co.index(1)

    lab = {triv: "1"}
    if name == "A5":
        c5 = first_class(5)
        a, b = sorted(by_deg(3), key=lambda i: -val(i, c5).real)
        lab.update({a: "3a", b: "3b", by_deg(4)[0]: "4", by_deg(5)[0]: "5"})
        order = ["1", "3a", "3b", "4", "5"]
    elif name == "S5":
        ct = first_class(2, 10)
        s = by_deg(1)[0]
        lab[s] = "s"
        for d in (4, 5):
            p, m = sorted(by_deg(d), key=lambda i: -val(i, ct).real)
            lab[p], lab[m] = "%d+" % d, "%d-" % d
        lab[by_deg(6)[0]] = "6"
        assert round(val(next(i for i in lab if lab[i] == "4+"), ct).real) == 2
        assert round(val(next(i for i in lab if lab[i] == "5+"), ct).real) == 1
        order = ["1", "s", "4+", "4-", "5+", "5-", "6"]
    elif name == "2.A5":
        cz = first_class(2)
        assert G.sizes[cz] == 1
        spin = lambda i: round(val(i, cz).real) == -deg[i]
        c5 = first_class(5)
        a, b = sorted(by_deg(2), key=lambda i: -val(i, c5).real)
        lab[a], lab[b] = "2a", "2b"
        sq = [j for j in range(k) if R.N[a][a][j] and j != triv]
        assert len(sq) == 1 and deg[sq[0]] == 3
        # benchmark indexing: Sym^2(2a) = 3b
        lab[sq[0]] = "3b"
        lab[[i for i in by_deg(3) if i != sq[0]][0]] = "3a"
        for i in by_deg(4):
            lab[i] = "4s" if spin(i) else "4o"
        lab[by_deg(5)[0]] = "5"
        lab[by_deg(6)[0]] = "6s"
        order = ["1", "2a", "2b", "3a", "3b", "4o", "4s", "5", "6s"]
    elif name == "PSL2(7)":
        c7 = first_class(7)
        a, b = sorted(by_deg(3), key=lambda i: -val(i, c7).imag)
        lab.update({a: "3a", b: "3b", by_deg(6)[0]: "6", by_deg(7)[0]: "7", by_deg(8)[0]: "8"})
        order = ["1", "3a", "3b", "6", "7", "8"]
    elif name == "A6":
        c3 = first_class(3)
        c5 = first_class(5)
        a, b = sorted(by_deg(5), key=lambda i: -val(i, c3).real)
        p, q = sorted(by_deg(8), key=lambda i: -val(i, c5).real)
        lab.update({a: "5a", b: "5b", p: "8a", q: "8b", by_deg(9)[0]: "9", by_deg(10)[0]: "10"})
        order = ["1", "5a", "5b", "8a", "8b", "9", "10"]
    elif name == "Q8":
        for n_, i in zip("abc", by_deg(1)):
            lab[i] = "l_" + n_
        lab[by_deg(2)[0]] = "2"
        order = ["1", "l_a", "l_b", "l_c", "2"]
    elif name == "SL2(3)":
        c3 = first_class(3)
        a, b = sorted(by_deg(1), key=lambda i: -val(i, c3).imag)
        lab[a], lab[b] = "l_a", "l_b"
        real2 = [i for i in by_deg(2) if all(abs(val(i, c).imag) < 1e-9 for c in range(k))]
        assert len(real2) == 1
        o = real2[0]
        lab[o] = "2o"
        lab[product_index(a, o)] = "2a"
        lab[product_index(b, o)] = "2b"
        lab[by_deg(3)[0]] = "3"
        order = ["1", "l_a", "l_b", "2o", "2a", "2b", "3"]
    elif name == "Dic3":
        c4 = first_class(4)
        lin = by_deg(1)
        s = [i for i in lin if all(abs(val(i, c).imag) < 1e-9 for c in range(k))][0]
        lab[s] = "s"
        a, b = sorted([i for i in lin if i != s], key=lambda i: -val(i, c4).imag)
        lab[a], lab[b] = "l_a", "l_b"
        cz = [c for c in range(k) if cls_order[c] == 2 and G.sizes[c] == 1][0]
        for i in by_deg(2):
            lab[i] = "2o" if round(val(i, cz).real) == 2 else "2f"
        order = ["1", "s", "l_a", "l_b", "2o", "2f"]
    elif name == "S3":
        lab[by_deg(1)[0]] = "s"
        lab[by_deg(2)[0]] = "2"
        order = ["1", "s", "2"]
    elif name == "C2xA5":
        cz = [c for c in range(k) if cls_order[c] == 2 and G.sizes[c] == 1][0]
        odd = lambda i: round(val(i, cz).real) == -deg[i]
        eps = [i for i in by_deg(1)][0]
        lab[eps] = "e"
        c5 = [c for c in range(k) if cls_order[c] == 5][0]
        ev3 = sorted([i for i in by_deg(3) if not odd(i)], key=lambda i: -val(i, c5).real)
        lab[ev3[0]], lab[ev3[1]] = "3a", "3b"
        lab[[i for i in by_deg(4) if not odd(i)][0]] = "4"
        lab[[i for i in by_deg(5) if not odd(i)][0]] = "5"
        for nm in ("3a", "3b", "4", "5"):
            i = next(x for x in lab if lab[x] == nm)
            lab[product_index(eps, i)] = "e" + nm
        order = ["1", "e", "3a", "3b", "4", "5", "e3a", "e3b", "e4", "e5"]
    else:
        lab, order = _generic_labels(R)
    assert sorted(lab.values()) == sorted(order) and len(lab) == k
    inv = {v: i for i, v in lab.items()}
    perm = [inv[v] for v in order]
    return order, perm


class Table:
    """Character ring data re-indexed in label order (trivial first)."""

    def __init__(self, name):
        self.name = name
        self.G = G = MODELS[name]()
        self.R = R = Ring(G)
        self.labels, self.perm = label_irreducibles(R)
        k = self.k = G.k
        p = self.perm
        self.pos = {i: t for t, i in enumerate(p)}
        self.deg = [R.deg[i] for i in p]
        self.irr = [R.irr[i] for i in p]
        self.N = [[[R.N[p[a]][p[b]][p[c]] for c in range(k)] for b in range(k)] for a in range(k)]
        self.mono = []
        for m in R.mono:
            H = R.subs[m["H"]]
            self.mono.append({"co": tuple(m["co"][i] for i in p), "trivial": m["trivial"], "H": m["H"],
                              "order": H.order, "cyclic": H.cyclic, "abelian": H.abelian, "J": m["J"], "c": m["c"]})
        cols = {s: [] for s in SYSTEMS}
        for m in self.mono:
            co = m["co"]
            fams = ["all"] + (["ab"] if m["abelian"] else []) + (["cyc"] if m["cyclic"] else [])
            for f in fams:
                cols["M_" + f].append(co[1:])
                if not m["trivial"]:
                    assert co[0] == 0
                    cols["C_" + f].append(co[1:])
            cols["U_all"].append(co)
        self.cones = {s: Cone(c) for s, c in cols.items()}
        self._pw = {}

    def idx(self, label):
        return self.labels.index(label)

    def times(self, vec, i):
        k = self.k
        out = [0] * k
        for j, m in enumerate(vec):
            if m:
                row = self.N[i][j]
                for t in range(k):
                    if row[t]:
                        out[t] += m * row[t]
        return out

    def power(self, i, d):
        seq = self._pw.setdefault(i, [[1] + [0] * (self.k - 1)])
        while len(seq) <= d:
            seq.append(self.times(seq[-1], i))
        return seq[d]

    # ---- scalar subgroup, central character and slices of an irreducible ----
    def scalar_data(self, i):
        G, C = self.G, self.R.C
        n = self.deg[i]
        chi = self.irr[i]
        zcls, expo = [], {}
        for c in range(G.k):
            v = chi[c]
            if C.mul(v, C.conj(v)) == C.scale(C.one, n * n):
                a = [a for a in range(C.e) if C.scale(C.root(a), n) == v]
                assert len(a) == 1
                zcls.append(c)
                expo[c] = a[0]
        z = sum(G.sizes[c] for c in zcls)
        t = 1
        for c in zcls:
            t = lcm(t, C.e // gcd(C.e, expo[c]) if expo[c] else 1)
        slices = []
        for r in range(t):
            I = []
            for j in range(self.k):
                ok = all(self.irr[j][c] == C.scale(C.root(r * expo[c]), self.deg[j]) for c in zcls)
                if ok:
                    I.append(j)
            slices.append(I)
        return {"n": n, "z": z, "t": t, "zcls": zcls, "slices": slices}

    def gamma_sq_num(self, i):
        """max over g outside Z of |chi(g)|^2 (numerically, for reporting only)."""
        G, C = self.G, self.R.C
        sd = self.scalar_data(i)
        best = 0.0
        for c in range(G.k):
            if c not in sd["zcls"]:
                best = max(best, abs(C.approx(self.irr[i][c])) ** 2)
        return best


# -------------------------------------------------------- small exact linear algebra
def mat_inverse(M):
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def nullvec(rows, k):
    """Primitive integer vector orthogonal to the given k-1 rows (None if the
    rows are dependent)."""
    A = [[Fraction(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(k):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == len(A):
            break
    if r < k - 1:
        return None
    free = [c for c in range(k) if c not in piv]
    assert len(free) == 1
    f = free[0]
    w = [Fraction(0)] * k
    w[f] = Fraction(1)
    for i, c in enumerate(piv):
        w[c] = -A[i][f]
    wi, _ = frac_to_int(w)
    return primitive(wi)


def rank_of(vectors, k):
    A = [[Fraction(x) for x in v] for v in vectors]
    r = 0
    for c in range(k):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
        if r == len(A):
            break
    return r


def all_facets(gens, k):
    """Complete facet list of a full-dimensional cone in dimension k, by
    exhausting all (k-1)-subsets of generators.  Returns primitive inner
    normals, or None if the cone is not full-dimensional."""
    gens = sorted(set(primitive(g) for g in gens if any(g)))
    if rank_of(gens, k) < k:
        return None
    if k == 1:
        return [(1,)]
    facets = set()
    for S in itertools.combinations(gens, k - 1):
        w = nullvec(S, k)
        if w is None:
            continue
        vals = [sum(x * y for x, y in zip(w, g)) for g in gens]
        if all(v >= 0 for v in vals):
            facets.add(w)
        elif all(v <= 0 for v in vals):
            facets.add(tuple(-x for x in w))
    return sorted(facets)


def slice_generators(T, I, system):
    pos = [j - 1 for j in I]
    gens = []
    for c in T.cones[system].cols:
        if all(c[p] == 0 for p in range(len(c)) if p not in pos):
            gens.append(tuple(c[p] for p in pos))
    return gens


def tail_cutoffs(T, i, system="C_cyc", kmax=600):
    """For irreducible i (nonlinear): for each residue r modulo t a cutoff K_r such
    that P(chi^d) lies in the cone `system` for every d >= K_r, d = r mod t.

    Certificate: the complete facet list w of the slice cone, the exact inradius
    delta^2 = min (w.u_r)^2/|w|^2 > 0 and the inequality q E_2k <= z^2 n^2k delta^2,
    where E_2k = q <chi^k, chi^k> - z n^2k is nonincreasing relative to n^2k."""
    sd = T.scalar_data(i)
    n, z, t = sd["n"], sd["z"], sd["t"]
    q = T.G.n
    out = []
    for r in range(t):
        I = [j for j in sd["slices"][r] if j != 0]
        if not I:
            out.append({"r": r, "K": 1, "dim": 0})
            continue
        gens = slice_generators(T, I, system)
        u = [T.deg[j] for j in I]
        F = all_facets(gens, len(I))
        rec = {"r": r, "K": None, "dim": len(I), "ngens": len(set(gens)), "I": I}
        if F is None:
            rec["why"] = "not full-dimensional"
            out.append(rec)
            continue
        margins = [sum(x * y for x, y in zip(w, u)) for w in F]
        if min(margins) <= 0:
            rec["why"] = "u_r on the boundary"
            rec["facets"] = F
            out.append(rec)
            continue
        delta2 = min(Fraction(m * m, sum(x * x for x in w)) for m, w in zip(margins, F))
        K = None
        for kk in range(1, kmax + 1):
            v = T.power(i, kk)
            E = q * sum(x * x for x in v) - z * n ** (2 * kk)
            assert E >= 0
            if q * E <= delta2 * z * z * n ** (2 * kk):
                K = kk
                break
        rec.update({"K": K, "delta2": delta2, "facets": F})
        out.append(rec)
    return sd, out


def thresholds(T, verbose=False):
    """Exact thresholds for every nontrivial irreducible and every system."""
    res = {}
    for i in range(1, T.k):
        lab = T.labels[i]
        n = T.deg[i]
        fails = {s: [] for s in SYSTEMS}
        info = {}
        if n == 1:
            per = 1
            while T.power(i, per)[0] != 1:
                per += 1
            for d in range(1, per + 1):
                v = T.power(i, d)
                for s in SYSTEMS:
                    ok, _ = T.cones[s].member(v if s == "U_all" else v[1:])
                    if not ok:
                        fails[s].append(d)
            thr = {s: (1 if not fails[s] else INF) for s in SYSTEMS}
            info = {"period": per}
        else:
            sd, tails = tail_cutoffs(T, i)
            assert all(x["K"] is not None for x in tails), (T.name, lab, tails)
            t = sd["t"]
            Kmax = max(x["K"] for x in tails)
            for d in range(1, Kmax):
                if d >= tails[d % t]["K"]:
                    continue
                v = T.power(i, d)
                for s in SYSTEMS:
                    ok, _ = T.cones[s].member(v if s == "U_all" else v[1:])
                    if not ok:
                        fails[s].append(d)
            thr = {s: (max(fails[s]) + 1 if fails[s] else 1) for s in SYSTEMS}
            info = {"z": sd["z"], "t": t, "K": [x["K"] for x in tails], "dims": [x["dim"] for x in tails]}
        res[lab] = {"thr": thr, "fails": fails, "info": info}
        if verbose:
            print("  ", lab, [thr[s] for s in SYSTEMS], info)
    return res


# ------------------------------------------ symmetric powers and tensor words
def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def unit(k, i):
    return tuple(int(j == i) for j in range(k))


def class_power_map(T):
    """pm[c][j] = class of g_c^j for j = 0..order-1."""
    G = T.G
    pm = []
    for g in G.reps:
        row, x = [], G.id
        for _ in range(G.order[g]):
            row.append(G.cls[x])
            x = G.mul[x][g]
        pm.append(row)
    return pm


class Sym:
    """Sym^d chi_i as coordinate vectors, by the order-n linear recurrence
    h_d = sum_{j=1..n} (-1)^(j-1) e_j h_(d-j), with e_j from Newton's identities."""

    def __init__(self, T, i):
        self.T = T
        self.i = i
        C = T.R.C
        G = T.G
        n = T.deg[i]
        pm = class_power_map(T)
        chi = T.irr[i]
        self.e = []
        for c in range(G.k):
            o = len(pm[c])
            p = [None] + [chi[pm[c][m % o]] for m in range(1, n + 1)]
            e = [C.one]
            for j in range(1, n + 1):
                tot = C.zero
                for m in range(1, j + 1):
                    term = C.mul(e[j - m], p[m])
                    tot = C.add(tot, term) if m % 2 == 1 else C.sub(tot, term)
                assert all(x % j == 0 for x in tot)
                e.append(tuple(x // j for x in tot))
            self.e.append(e)
        self.n = n
        self.h = [[C.one for _ in range(G.k)]]
        self.co = {}

    def values(self, d):
        C = self.T.R.C
        G = self.T.G
        while len(self.h) <= d:
            dd = len(self.h)
            row = []
            for c in range(G.k):
                tot = C.zero
                for j in range(1, min(self.n, dd) + 1):
                    term = C.mul(self.e[c][j], self.h[dd - j][c])
                    tot = C.add(tot, term) if j % 2 == 1 else C.sub(tot, term)
                row.append(tot)
            self.h.append(row)
        return self.h[d]

    def coords(self, d):
        if d not in self.co:
            T = self.T
            raw = T.R.coords(self.values(d))
            v = [raw[p] for p in T.perm]
            assert all(x >= 0 for x in v)
            assert dot(v, T.deg) == comb(d + self.n - 1, self.n - 1)
            self.co[d] = v
        return self.co[d]


def newton_nonneg(seq_fn, start, step, deg, shift_max=40):
    """Proof that s(start + step*j) >= 0 for all j >= 0, where s is a polynomial
    of degree <= deg in j: all forward differences of a window are >= 0.  The
    window may start later (j0 > 0) with the skipped values checked directly.
    Returns j0 or None."""
    for j0 in range(shift_max + 1):
        if any(seq_fn(start + step * j) < 0 for j in range(j0)):
            return None
        win = [seq_fn(start + step * (j0 + j)) for j in range(deg + 1)]
        ok = True
        cur = win
        for _ in range(deg + 1):
            if cur[0] < 0:
                ok = False
                break
            cur = [cur[t + 1] - cur[t] for t in range(len(cur) - 1)]
        if ok:
            return j0
    return None


def words_outside(T, cone_raw, letters, min_len=2, cap=200000):
    """All multisets of the given irreducible indices (nondecreasing words) whose
    raw product is NOT in the raw cyclic cone; descendants of a word inside the
    cone are inside (the cone is stable under multiplication by any character).
    Returns {word: raw coordinates} for the words of length >= min_len."""
    out = {}
    k = T.k
    count = [0]

    def rec(word, vec):
        count[0] += 1
        assert count[0] <= cap
        if word:
            inside, _ = cone_raw.member(vec)
            if inside:
                return
            if len(word) >= min_len:
                out[tuple(word)] = tuple(vec)
        last = word[-1] if word else letters[0]
        for i in letters:
            if i < last:
                continue
            rec(word + [i], T.times(vec, i))

    rec([], [1] + [0] * (k - 1))
    return out


# ------------------------------------------- further models (theorem sweep only)
def gl2_3_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)


def model_GL23():
    el = [M for M in itertools.product(range(3), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 3]
    return Grp("GL2(3)", el, gl2_3_mul)


def _f8_table():
    def mul(a, b):                       # F_8 = F_2[x]/(x^3 + x + 1)
        r = 0
        for i in range(3):
            if b >> i & 1:
                r ^= a << i
        for i in (4, 3):
            if r >> i & 1:
                r ^= 0b1011 << (i - 3)
        return r
    return [[mul(a, b) for b in range(8)] for a in range(8)]


F8MUL = _f8_table()


def sl2_8_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    m = F8MUL
    return (m[a][e] ^ m[b][g], m[a][f] ^ m[b][h], m[c][e] ^ m[d][g], m[c][f] ^ m[d][h])


def model_SL28():
    m = F8MUL
    el = [(a, b, c, d) for a in range(8) for b in range(8) for c in range(8) for d in range(8)
          if m[a][d] ^ m[b][c] == 1]
    return Grp("SL2(8)", el, sl2_8_mul)


def psl2_11_norm(M):
    return min(M, tuple((-x) % 11 for x in M))


def psl2_11_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return psl2_11_norm(((a * e + b * g) % 11, (a * f + b * h) % 11, (c * e + d * g) % 11, (c * f + d * h) % 11))


def model_PSL211():
    el = sorted({psl2_11_norm((a, b, c, d)) for a in range(11) for b in range(11) for c in range(11)
                 for d in range(11) if (a * d - b * c) % 11 == 1})
    return Grp("PSL2(11)", el, psl2_11_mul)


def model_A5xS3():
    m = F4MUL
    base = [(a, b, c, d) for a in range(4) for b in range(4) for c in range(4) for d in range(4)
            if m[a][d] ^ m[b][c] == 1]
    s3 = [M for M in itertools.product(range(2), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 2]
    el = [(g, s) for g in base for s in s3]
    return Grp("A5xS3", el, lambda x, y: (sl2_4_mul(x[0], y[0]), gl2_2_mul(x[1], y[1])))


def _abelian(name, *mods):
    el = list(itertools.product(*[range(m) for m in mods]))
    return Grp(name, el, lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods)))


def _dihedral(name, n):
    el = [(r, s) for r in range(n) for s in range(2)]
    return Grp(name, el, lambda x, y: ((x[0] + (y[0] if x[1] == 0 else -y[0])) % n, (x[1] + y[1]) % 2))


MODELS.update({"GL2(3)": model_GL23, "SL2(8)": model_SL28, "PSL2(11)": model_PSL211, "A5xS3": model_A5xS3,
               "C2xC2": lambda: _abelian("C2xC2", 2, 2), "C4xC2": lambda: _abelian("C4xC2", 4, 2),
               "D4": lambda: _dihedral("D4", 4), "D6": lambda: _dihedral("D6", 6)})
ORDERS.update({"GL2(3)": 48, "SL2(8)": 504, "PSL2(11)": 660, "A5xS3": 360, "C2xC2": 4, "C4xC2": 8, "D4": 8, "D6": 12})


def _generic_labels(R):
    """Labels for groups without a fixed table order: trivial first, then by
    degree; equal degrees get letters."""
    triv = R.trivial_index()
    rest = sorted((i for i in range(R.G.k) if i != triv), key=lambda i: (R.deg[i], i))
    count, seen = {}, {}
    for i in rest:
        count[R.deg[i]] = count.get(R.deg[i], 0) + 1
    lab = {triv: "1"}
    for i in rest:
        d = R.deg[i]
        seen[d] = seen.get(d, 0) + 1
        suffix = "abcdefghijklmnopqrstuvwxyz"[seen[d] - 1] if (count[d] > 1 or d == 1) else ""
        lab[i] = ("l_" + suffix) if d == 1 else "%d%s" % (d, suffix)
    return lab, ["1"] + [lab[i] for i in rest]


def fingerprint(G):
    """(order, classes, |centre|, |derived subgroup|, involutions)."""
    centre = sum(1 for g in range(G.n) if G.sizes[G.cls[g]] == 1)
    mul, inv = G.mul, G.inv
    comms = {mul[mul[a][b]][mul[inv[a]][inv[b]]] for a in range(G.n) for b in range(G.n)}
    derived = len(G.closure(sorted(comms)))
    return (G.n, G.k, centre, derived, sum(1 for g in range(G.n) if G.order[g] == 2))


def small_generating_set(G):
    gens, cur = [], {G.id}
    for g in sorted(range(G.n), key=lambda x: (-G.order[x], x)):
        if g not in cur:
            gens.append(g)
            cur = G.closure(gens)
            if len(cur) == G.n:
                break
    assert len(cur) == G.n
    return gens


def order_histogram(G, elems):
    h = {}
    for x in elems:
        h[G.order[x]] = h.get(G.order[x], 0) + 1
    return tuple(sorted(h.items()))


# --------------------------------------------- tails without a cyclic slice cone
def scalar_elements(T, sd):
    return [g for g in range(T.G.n) if T.G.cls[g] in sd["zcls"]]


def zg_kind(T, i):
    """'cyc' if <Z(chi), g> is cyclic for every g, 'ab' if it is always abelian,
    otherwise 'all'."""
    G = T.G
    Z = scalar_elements(T, T.scalar_data(i))
    kind = "cyc"
    for g in G.reps:
        H = sorted(G.closure(Z + [g]))
        if any(G.order[h] == len(H) for h in H):
            continue
        if all(G.mul[a][b] == G.mul[b][a] for a in H for b in H):
            kind = "ab" if kind == "cyc" else kind
        else:
            kind = "all"
    return kind


def analytic_cutoff(T, i, factor=None, kmax=4000):
    """Least even k with factor * E_k <= z n^k (default factor 1 + [G : Z(chi)]).

    Dual estimate.  Let w be nonnegative on Ind_A theta for all A = <Z, g> and all
    nontrivial linear theta of A with theta|Z = omega^d, and f = sum w_pi pi on
    that slice.  On a nontrivial slice the Fourier coefficients of f on A are
    all nonnegative, so |f(g)| <= f(1).  On the trivial slice f lives on G/Z,
    Re f <= f(1) everywhere, the deficits f(1) - Re f sum to [G:Z] f(1), and
    |f(g)| <= (1 + [G:Z]) f(1).  Hence
        |G| w.P(chi^d) >= f(1) (z n^d - (1 + [G:Z]) sum_{g not in Z} |chi(g)|^d) >= 0
    as soon as the bracket is nonnegative, and sum |chi(g)|^d / n^d does not
    increase with d.  Membership follows for every d >= k."""
    sd = T.scalar_data(i)
    n, z, q = sd["n"], sd["z"], T.G.n
    if factor is None:
        factor = 1 + q // z
    for kk in range(2, kmax + 1, 2):
        v = T.power(i, kk // 2)
        E = q * sum(x * x for x in v) - z * n ** kk
        assert E >= 0
        if factor * E <= z * n ** kk:
            return kk
    return None


COVERED = {"cyc": set(SYSTEMS), "ab": {"M_all", "M_ab", "C_all", "C_ab", "U_all"}, "all": {"M_all", "C_all", "U_all"}}


def thresholds_general(T, i, systems=SYSTEMS):
    """Thresholds of one nonlinear irreducible from the analytic tail.  Returns
    (kind, cutoff, {system: (threshold or None, failing exponents below the cutoff)});
    None means that the tail certificate does not reach that system."""
    kind = zg_kind(T, i)
    k0 = analytic_cutoff(T, i)
    assert k0 is not None
    out = {}
    for s in systems:
        fails = [d for d in range(1, k0)
                 if not T.cones[s].member(T.power(i, d) if s == "U_all" else T.power(i, d)[1:])[0]]
        out[s] = ((max(fails) + 1 if fails else 1) if s in COVERED[kind] else None, fails)
    return kind, k0, out


# ------------------------------------------------------- integer pole orders
def pole_search(T, mcap=8):
    """Least m admitting an integer vector w with sum deg_i w_i = m, w.u >= 0 for
    every raw induced linear character u, and a negative coordinate.  The
    cyclic inequalities force sum w_i^2 <= m^2, so the search in that ball
    is exhaustive.  Returns (m, all witnesses at m) or (None, [])."""
    cols = T.cones["U_all"].cols
    deg, k = T.deg, T.k
    if all(unit(k, i) in cols for i in range(k)):
        return None, []                       # every coordinate is forced nonnegative
    for m in range(0, mcap + 1):
        sols = []

        def rec(pos, cur, s, ss):
            if pos == k:
                if s == m and any(x < 0 for x in cur) and all(dot(cur, c) >= 0 for c in cols):
                    sols.append(tuple(cur))
                return
            lim = math.isqrt(m * m - ss)
            rest = sum(d * d for d in deg[pos + 1:])
            for x in range(-lim, lim + 1):
                rem = m - s - deg[pos] * x
                if rem * rem > rest * (m * m - ss - x * x):     # Cauchy-Schwarz on the rest
                    continue
                cur.append(x)
                rec(pos + 1, cur, s + deg[pos] * x, ss + x * x)
                cur.pop()

        rec(0, [], 0, 0)
        if sols:
            return m, sorted(sols)
    raise AssertionError("pole search cap reached")


def pole_witness_ok(T, w, m):
    cols = T.cones["U_all"].cols
    return (len(w) == T.k and dot(w, T.deg) == m and any(x < 0 for x in w)
            and all(dot(w, c) >= 0 for c in cols))


# ------------------------------------------------ augmented cones (finite form)
def necessary_rays(base_cols, cands):
    """cands: {key: integer vector}.  Returns (list of key-groups whose common
    ray is NOT in the cone of the base and all the other candidate rays, all rays)."""
    rays = {}
    for key, v in cands.items():
        rays.setdefault(primitive(v), []).append(key)
    need = []
    for ray, who in rays.items():
        K2 = Cone(list(base_cols) + [r for r in rays if r != ray])
        if not K2.member(ray)[0]:
            need.append(sorted(who))
    return sorted(need), rays


def sym_exceptional(T, cone, raw=False, shift_cap=80):
    """All (i, d), chi_i nonlinear and d >= 2, with Sym^d chi_i outside `cone`
    (projected coordinates unless raw).  On each residue class of d modulo the
    exponent e the coordinates are polynomials of degree <= n - 1 in the index,
    so a window whose iterated forward differences all lie in the cone puts
    every later term in the cone (Newton's formula); earlier terms are tested
    one by one.  Returns ({(i, d): vector}, largest window start)."""
    e = T.G.exp
    out, worst = {}, 0
    cut = (lambda v: tuple(v)) if raw else (lambda v: tuple(v[1:]))
    for i in range(1, T.k):
        n = T.deg[i]
        if n == 1:
            continue
        S = Sym(T, i)
        for rho in range(e):
            start = rho if rho >= 2 else rho + e
            j0 = None
            for cand in range(shift_cap):
                cur = [cut(S.coords(start + e * (cand + j))) for j in range(n)]
                ok = True
                for _ in range(n):
                    if any(x < 0 for x in cur[0]) or not cone.member(cur[0])[0]:
                        ok = False
                        break
                    cur = [tuple(a - b for a, b in zip(cur[t + 1], cur[t])) for t in range(len(cur) - 1)]
                if ok:
                    j0 = cand
                    break
            assert j0 is not None, (T.name, T.labels[i], rho)
            worst = max(worst, start + e * j0)
            for d in range(start, start + e * j0, e):
                v = cut(S.coords(d))
                if not cone.member(v)[0]:
                    out[(i, d)] = v
    return out, worst


def nonlinear_words(T):
    """Raw coordinates of every product of nonlinear irreducibles (as a
    multiset) that is NOT in the raw cyclic cone U_cyc.  U_cyc is stable under
    multiplication by any character, so every other product lies in U_cyc."""
    Ucyc = Cone([m["co"] for m in T.mono if m["cyclic"]])
    nonlin = [i for i in range(1, T.k) if T.deg[i] >= 2]
    if not nonlin:
        return {}
    return words_outside(T, Ucyc, nonlin, min_len=1)


# =========================================================================
#                               AUDIT STAGES
# =========================================================================
BIG5 = ["A5", "S5", "2.A5", "PSL2(7)", "A6"]
NINE = BIG5 + ["Q8", "SL2(3)", "Dic3", "S3"]
W19_SYSTEMS = ["M_all", "M_ab", "M_cyc", "C_all", "C_ab", "C_cyc"]
EXTRA = ["C2xA5", "GL2(3)", "SL2(8)", "PSL2(11)"]

# label permutations that are symmetries of every cone used here (Galois
# conjugation or an outer automorphism): a claim must not depend on which
# member of such a pair a source calls "a".
SWAPS = {"A5": [[("3a", "3b")]], "2.A5": [[("2a", "2b"), ("3a", "3b")]], "PSL2(7)": [[("3a", "3b")]],
         "A6": [[("5a", "5b")], [("8a", "8b")]], "SL2(3)": [[("l_a", "l_b"), ("2a", "2b")]]}


class Fail(Exception):
    pass


class Audit:
    def __init__(self, details=False, stream=None):
        self.details = details
        self.stream = stream or sys.stdout
        self.nchecks = 0
        self._T, self._res, self._pin, self._words, self._sym = {}, {}, {}, {}, {}
        self.out = {}

    def say(self, *a):
        print(*a, file=self.stream)
        self.stream.flush()

    def check(self, cond, what):
        self.nchecks += 1
        if not cond:
            raise Fail(what)

    def T(self, name):
        if name not in self._T:
            self._T[name] = Table(name)
        return self._T[name]

    def res(self, name):
        if name not in self._res:
            self._res[name] = thresholds(self.T(name))
        return self._res[name]

    def pin(self, key):
        if key not in self._pin:
            self._pin[key] = (ROOT / PINS[key][0]).read_bytes()
        return self._pin[key]

    def text(self, key):
        return self.pin(key).decode("utf-8")

    def words(self, name):
        if name not in self._words:
            self._words[name] = nonlinear_words(self.T(name))
        return self._words[name]

    def sym(self, name):
        if name not in self._sym:
            self._sym[name] = sym_exceptional(self.T(name), self.T(name).cones["M_all"])
        return self._sym[name]


def jnum(x):
    return "inf" if x == INF else x


def pin_ok(data, size, digest):
    return len(data) == size and hashlib.sha256(data).hexdigest() == digest


def variants(name, labels):
    """All relabellings of `labels` by the symmetries in SWAPS (as index maps)."""
    perms = [list(range(len(labels)))]
    for gen in SWAPS.get(name, []):
        new = []
        for p in perms:
            q = list(p)
            for a, b in gen:
                ia, ib = labels.index(a), labels.index(b)
                q[ia], q[ib] = p[ib], p[ia]
            new.append(q)
        perms += new
    return perms


def in_order(vec, src_order, dst_order):
    """Re-index a vector given in src_order into dst_order (label lists)."""
    return tuple(vec[src_order.index(l)] for l in dst_order)


# ------------------------------------------------------------ parsing claims
W19_GROUP = {"A_5": "A5", "S_5": "S5", "\\mathrm{SL}_2(5)": "2.A5", "\\mathrm{PSL}_2(7)": "PSL2(7)", "A_6": "A6"}
BM_GROUP = {"A_5": "A5", "S_5": "S5", "2.A_5": "2.A5", "\\mathrm{PSL}_2(7)": "PSL2(7)", "A_6": "A6", "Q_8": "Q8",
            "\\mathrm{SL}_2(3)": "SL2(3)", "\\mathrm{Dic}_3": "Dic3", "S_3": "S3"}


def _cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


def _tex(cell):
    return cell.replace("\\(", "").replace("\\)", "").strip()


def _table_after(lines, head):
    i = next(n for n, l in enumerate(lines) if l.startswith(head))
    rows = []
    for l in lines[i + 2:]:
        if not l.startswith("|"):
            break
        rows.append(_cells(l))
    return rows


def parse_w19_thresholds(text):
    """Rows of the six-cone table of the response, in its order:
    {group: [(label, [six thresholds])]}."""
    rows = _table_after(text.split("\n"), "| Group | Irreducible |")
    out, group = {}, None
    for c in rows:
        if c[0]:
            group = W19_GROUP[_tex(c[0])]
        lab = _tex(c[1]).replace("_", "")
        lab = {"sign": "s"}.get(lab, lab)
        if group == "2.A5":
            lab = {"40": "4o", "6": "6s"}.get(lab, lab)
        vals = [INF if "infty" in v else int(_tex(v)) for v in c[2:8]]
        out.setdefault(group, []).append((lab, vals))
    return out


def _vec(cell):
    return [INF if v.strip() == "∞" else int(v) for v in cell.split(",")]


def parse_benchmark_thresholds(text):
    """{group: {"labels": [...], system: [...]}} for the seven systems of the benchmark."""
    lines = text.split("\n")
    out = {}
    for c in _table_after(lines, "| Group | Nontrivial irreps in order |"):
        g = BM_GROUP[_tex(c[0])]
        out[g] = {"labels": _tex(c[1]).split(",")}
        for s, cell in zip(("M_all", "M_ab", "M_cyc", "C_all"), c[2:6]):
            out[g][s] = _vec(cell)
    for c in _table_after(lines, "| Group | \\(B_{\\rm ab}\\) |"):
        g = BM_GROUP[_tex(c[0])]
        for s, cell in zip(("C_ab", "C_cyc", "U_all"), c[1:4]):
            out[g][s] = _vec(cell)
    return out


def table_mismatches(claimed, computed):
    """Entry-by-entry comparison of two equally shaped nested lists."""
    bad = []
    for key in claimed:
        if claimed[key] != computed.get(key):
            bad.append(key)
    return bad


# ------------------------------------------------------------------ custody
ARCHIVE_LINES = {
    "ArtinHolomorphy.lean": {27: "def inertiaInvariants", 34: "def IsEulerFactor", 40: "LinearMap.det (1 - z • A)",
                             42: "def ArtinConjecture : Prop", 44: "[IsGalois K L]", 46: "W = ⊥ ∨ W = ⊤",
                             47: "ρ g ≠ 1", 51: "HasProd"},
    "DedekindConjecture.lean": {10: "def Quotient : Prop", 13: "g s * dedekindZeta k s = dedekindZeta K s",
                                15: "def Compositum : Prop",
                                20: "dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s"},
    "ExtendedRiemannHypothesis.lean": {8: "def Statement : Prop", 12: "Z s = 0 → s.re = 1 / 2"},
    "HeightConjecture.lean": {17: "structure TopFormModel", 35: "def Regular : Prop", 153: "def RegularOn",
                              162: "RegularOn L O", 189: "def multipliers", 199: "archSqNorm", 279: "def bounds",
                              297: "stableHeight"},
    "BogomolovMiyaokaYau.lean": {162: "def integral", 167: "γ.det = 1", 201: "def DegreeIdentities",
                                 209: "detDegree"},
}
# Literal fragments of the response that carry the claims tested below.  Their
# presence ties every hard-coded claim to the pinned bytes.
RESPONSE_ANCHORS = [
    "\\boxed{(4,4,1,1).}", "\\chi_4=\\operatorname{Ind}_{A_4}^{A_5}1-1", "**19,143 nonnegative rational decompositions**",
    "16,\\ 15,\\ 58,\\ 13,\\ 14", "(-1,1,4,4,-7,1)", "takes value \\(-3\\) on its reduced square",
    "| \\(A_5\\) | **2** | \\((1,1,1,-1,0)\\) |", "| \\(S_5\\) | **2** | \\((0,1,-1,0,0,0,1)\\) |",
    "| \\(\\mathrm{SL}_2(5)\\) | **1** | \\((0,-1,0,0,0,0,1,0,0)\\) |",
    "| \\(\\mathrm{PSL}_2(7)\\) | **2** | \\((1,0,0,-1,0,1)\\) |", "| \\(A_6\\) | **4** | \\((0,1,0,-1,1,0,0)\\) |",
    "| \\(A_5\\) | \\(4\\) |", "| \\(S_5\\) | \\(4_+\\), \\(5_-\\) |", "| \\(\\mathrm{SL}_2(5)\\) | \\(4_0\\) |",
    "| \\(\\mathrm{PSL}_2(7)\\) | \\(6\\) |", "| \\(A_6\\) | \\(5_a,5_b,9\\) |",
    "| \\(A_5\\) | \\((1,-1,0,1)\\) |", "| \\(S_5\\) | \\((1,-1,0,0,0,1)\\) |",
    "| \\(\\mathrm{SL}_2(5)\\) | \\((-1,-1,0,0,0,2,0,0)\\) |", "| \\(\\mathrm{PSL}_2(7)\\) | \\((0,-1,1,1,0)\\) |",
    "| \\(A_6\\) | \\((0,1,1,-1,0,0)\\) |",
    "| \\(Q_8\\) | faithful degree \\(2\\) | **1** |", "| \\(\\mathrm{SL}_2(3)\\) | each faithful degree-\\(2\\) twist | **2** |",
    "| \\(C_3\\rtimes C_4\\) | faithful binary-dihedral degree \\(2\\) | **1** |", "| \\(S_3\\) | standard degree \\(2\\) | **1** |",
    "G=C_2\\times A_5,\\qquad V=\\varepsilon\\otimes V_3", "b_d=2^{d-1}\\mathrm{sgn}",
    "\\delta_r\\ge(q/z)^{-(k_r-1)/2}", "\\frac{n^2q^2(k+1)\\log(q/z)}{16}", "E:\\ y^2=x^3+2",
    "G_0=G_1=G_2=C_2,\\qquad G_3=1", "2^{d+1},&d\\text{ odd}", "Verification of **149** centered generators and **34** exceptional centered powers",
    "C_{\\rm all}+T=\\mathcal O", "M_{\\rm all}+T=\\mathcal O", "It does not remove the original irreducible \\(d=1\\) quantifier",
    "no full ABC, Axiom D, Artin, Dedekind, or ERH assertion is proved here",
    "The supplied archive does not define an anchor under the name “Axiom D”",
]
BENCHMARK_ANCHORS = [
    "\\((133,44,0,0,0,176,0,165)\\)", "\\((-1,-1,1,-1,0,-1,1,2)\\) pairs to \\(-23\\)", "all 30 distinct nonzero full projected columns",
    "\\((0,0,165,309,209,0,341,0)\\)", "132(5)+\\tfrac{353}{2}(3b+4o+5)+\\tfrac{65}{2}(3a+4o+5)",
    "\\(32(2\\,6s)+208(2b+4s+6s)+441(2a+4s+6s)+(2a+2b+4s+2\\,6s)\\)", "is 36 for either doublet",
    "| \\(A_6\\) | 4 | \\((2,0,1,1,1,-2,0)\\) |", "| \\(\\mathrm{SL}_2(3)\\) | 1 | \\((0,0,0,-1,1,1,0)\\) |",
    "| \\(S_5\\) | 2 | \\((1,0,-1,0,0,0,1)\\) |", "\\((N^2-1)\\gamma^d\\le1\\)",
    "| Symmetric powers alone | 0 | 0 | 6 | 2 | 0 | 0 | 0 | 0 | 0 |",
    "| Arbitrary nonlinear tensor words of length at least two | 2 | 0 | 8 | 4 | 3 | 0 | 0 | 0 | 0 |",
    "| Both families | 2 | 0 | 7 | 4 | 3 | 0 | 0 | 0 | 0 |",
    "| Both families allowing nontrivial linear factors in words | 2 | 2 | 7 | 4 | 3 | 0 | 3 | 0 | 0 |",
    "3/2&d\\ {\\rm odd},\\\\3/4&d\\ {\\rm even}", "In table order the subgroup counts are \\(59,156,76,179,501,6,15,8,6\\)",
    "ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM",
]


def archive_members(data):
    out = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tf:
        for m in tf.getmembers():
            if m.isfile():
                out[m.name] = tf.extractfile(m).read()
    return out


def stage_custody(A):
    for key, (rel, size, digest) in PINS.items():
        A.check(pin_ok(A.pin(key), size, digest), "pinned input changed: " + rel)
    members = archive_members(A.pin("archive"))
    A.check(len(members) == 41, "archive must hold 41 regular members")
    A.check(not any("axiom" in n.lower() for n in members), "unexpected Axiom member in the archive")
    by_base = {n.split("/")[-1]: b for n, b in members.items()}
    cited = 0
    for base, want in ARCHIVE_LINES.items():
        src = by_base[base].decode("utf-8").split("\n")
        for no, frag in want.items():
            A.check(frag in src[no - 1], "%s line %d does not carry %r" % (base, no, frag))
            cited += 1
    ded = by_base["DedekindConjecture.lean"].decode("utf-8").split("\n")
    A.check(not any(t in l for l in ded[9:13] for t in ("IsGalois", "Normal")),
            "the archived Quotient statement must carry no normality hypothesis")
    # the extracted copies that the report links to are the archived bytes
    linked = 0
    for base in ARCHIVE_LINES:
        copy = ROOT / "statements_only" / "statements_only" / base
        if copy.is_file():
            A.check(copy.read_bytes() == by_base[base], "extracted copy differs from the archive member: " + base)
            linked += 1
    resp, bench = A.text("response"), A.text("benchmark")
    for frag in RESPONSE_ANCHORS:
        A.check(frag in resp, "response fragment missing: " + frag)
    for frag in BENCHMARK_ANCHORS:
        A.check(frag in bench, "benchmark fragment missing: " + frag)
    w19 = parse_w19_thresholds(resp)
    bm = parse_benchmark_thresholds(bench)
    A.check(sorted(w19) == sorted(BIG5) and sum(len(v) for v in w19.values()) == 29, "response table shape")
    A.check(list(bm) == NINE and all(len(bm[g]) == 8 for g in bm), "benchmark table shape")
    A.w19, A.bm = w19, bm
    A.out["custody"] = {k: {"path": PINS[k][0], "bytes": PINS[k][1], "sha256": PINS[k][2]} for k in PINS}
    A.out["custody"]["archive_members"] = len(members)
    A.out["custody"]["cited_archive_lines"] = cited
    A.out["custody"]["extracted_copies_identical"] = linked
    A.out["response_table"] = {g: {l: [jnum(x) for x in v] for l, v in rows} for g, rows in w19.items()}
    A.out["response_row_order"] = {g: [l for l, _ in rows] for g, rows in w19.items()}
    A.out["benchmark_table"] = {g: dict({"labels": bm[g]["labels"]}, **{s: [jnum(x) for x in bm[g][s]] for s in SYSTEMS})
                                for g in bm}
    return "4 pinned inputs, 41 archive members, %d cited source lines, %d extracted copies identical, %d + %d claim fragments, 29 + 63 table rows parsed" % (
        cited, linked, len(RESPONSE_ANCHORS), len(BENCHMARK_ANCHORS))


# ------------------------------------------------- records outside the four pins
# Statements that the audit report quotes as "read": the prompt's stipulations,
# the two Wave 17 records behind the geometric thresholds and the product
# identity, and the six canonical anchors.  Each entry is (bytes, SHA-256 at
# audit time, {line: fragment}).  While the working copy has those bytes the
# fragments are checked on their lines.  After a later edit of the file they
# are only required to be present somewhere in it, and the drift is reported.
RECORDS = {
    "attacks/wave-19/web_ui_prompts/prompt_w19_6p1_universal_analytic_tensor_stabilization.md": (
        12031, "d96d43c138c8f2234090c3154d27f37ce2995773686f07ab5998640e6ea39ad0",
        {13: "d_0(E) = 6 \\iff \\text{wild inertia } \\cong Q_8", 15: "J_{m,d} = J_m^d", 19: "d \\ge 4, 4, 2, 1",
         24: "\\operatorname{Ind}_H^G \\theta - \\langle \\theta, \\mathbf 1_H\\rangle \\mathbf 1_G",
         46: "sanity check: `4, 4, 2, 1`", 64: "$C_3 \\rtimes C_4$ / $S_3$ (over $\\mathbb Q_3$!)",
         65: "`d_0 = 4` for wild $p=3$"}),
    "attacks/wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md": (
        74622, "1af4abe6e297682b76ed210817d712590f08284708a218ef252c676446eeaf96",
        {5: "least stabilization dimension is six precisely for quaternion wild inertia",
         11: "If the wild inertia on potentially good dyadic \\(E\\) is \\(Q_8\\), then \\(d_0(E)=6\\)"}),
    "attacks/wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md": (
        45557, "923de0fecc3f4a06f301050bf77ad22661ebca79085122005c9e00aa0b1bfb69",
        {109: "The two public triadic curves have strictly positive defect at three and zero from four",
         213: "J_{m,d}^{\\mathbb C}=(J_m^{\\mathbb C})^d", 215: "\\le J_{m,d}^{\\mathbb R}\\le (J_m^{\\mathbb R})^d",
         219: "exact rational tensorization at both \\(m=3\\) and \\(m=4\\)",
         259: "Four is sharp at 3 and one suffices for \\(p\\ge5\\)"}),
    "STRENGTH_LEDGER.md": (
        21281, "36420b3d24bcfd028ea50267e024f90ef37bdf5857520259879ae7983a60eb3b",
        {16: "**`ANCHOR-ABC`** | `AbcInequalityRationals.lean`", 17: "**`ANCHOR-AXD`** | Wave 1 `front2_fable.md`",
         18: "**`ANCHOR-ERH`** | `ExtendedRiemannHypothesis.lean`", 19: "**`ANCHOR-ARTIN`** | `ArtinHolomorphy.lean`",
         20: "**`ANCHOR-DED`** | `DedekindConjecture.lean`",
         21: "**`ANCHOR-GEOM`** | `HeightConjecture.lean`, `LangSilvermanConjecture.lean`, "
             "`ZilberPinkConjecture.lean`, `ZilberPinkHeights.lean`"}),
}


def record_lines_ok(text, want):
    src = text.split("\n")
    return all(no <= len(src) and frag in src[no - 1] for no, frag in want.items())


def stage_records(A):
    exact, drifted, quoted = 0, [], 0
    for rel, (size, digest, want) in RECORDS.items():
        path = ROOT / rel
        A.check(path.is_file(), "record missing: " + rel)
        data = path.read_bytes()
        text = data.decode("utf-8")
        if pin_ok(data, size, digest):
            A.check(record_lines_ok(text, want), "a quoted line moved in an unchanged file: " + rel)
            if rel == "STRENGTH_LEDGER.md":
                # the canonical GEOM anchor names four archive files; the BMY file is not one of them
                A.check("BogomolovMiyaokaYau" not in text.split("\n")[20], "canonical GEOM anchor sources")
            exact += 1
        else:
            for frag in want.values():
                A.check(frag in text, "%s no longer carries %r" % (rel, frag))
            drifted.append(rel)
        quoted += len(want)
    A.out["records"] = {"files": len(RECORDS), "unchanged": exact, "drifted": drifted, "quoted_lines": quoted}
    return "%d quoted lines in %d records outside the pins: %d files unchanged, %d edited since the audit" % (
        quoted, len(RECORDS), exact, len(drifted))


# ------------------------------------------------------------------- groups
EXPECT_GROUP = {   # (order, classes, |centre|, |derived|, involutions), subgroups, sorted degrees
    "A5": ((60, 5, 1, 60, 15), 59, [1, 3, 3, 4, 5]),
    "S5": ((120, 7, 1, 60, 25), 156, [1, 1, 4, 4, 5, 5, 6]),
    "2.A5": ((120, 9, 2, 120, 1), 76, [1, 2, 2, 3, 3, 4, 4, 5, 6]),
    "PSL2(7)": ((168, 6, 1, 168, 21), 179, [1, 3, 3, 6, 7, 8]),
    "A6": ((360, 7, 1, 360, 45), 501, [1, 5, 5, 8, 8, 9, 10]),
    "Q8": ((8, 5, 2, 2, 1), 6, [1, 1, 1, 1, 2]),
    "SL2(3)": ((24, 7, 2, 8, 1), 15, [1, 1, 1, 2, 2, 2, 3]),
    "Dic3": ((12, 6, 2, 3, 1), 8, [1, 1, 1, 1, 2, 2]),
    "S3": ((6, 3, 1, 3, 3), 6, [1, 1, 2]),
    "C2xA5": ((120, 10, 2, 60, 31), 164, [1, 1, 3, 3, 3, 3, 4, 4, 5, 5]),
}


def stage_groups(A):
    info = {}
    for name in NINE + ["C2xA5"]:
        T = A.T(name)
        G = T.G
        fp, nsub, degs = EXPECT_GROUP[name]
        A.check(fingerprint(G) == fp, name + ": fingerprint " + str(fingerprint(G)))
        G.check_associative(small_generating_set(G))
        A.check(len(T.R.known) == nsub, name + ": subgroup count %d" % len(T.R.known))
        A.check(sorted(T.deg) == degs, name + ": degrees")
        A.check(T.labels[0] == "1" and all(x == T.R.C.one for x in T.irr[0]), name + ": trivial first")
        # every tensor product decomposes with the right degree
        A.check(all(dot(T.N[i][j], T.deg) == T.deg[i] * T.deg[j] for i in range(T.k) for j in range(T.k)),
                name + ": structure constants")
        info[name] = {"order": G.n, "exponent": G.exp, "classes": G.k, "subgroups": nsub,
                      "subgroup_classes": len(T.R.subs), "linear_inductions": len(T.mono),
                      "labels": T.labels, "degrees": T.deg}
    try:
        import sympy
    except ImportError:
        sym = "SymPy absent, cross-check skipped"
    else:
        x = sympy.Symbol("x")
        es = sorted({A.T(n).G.exp for n in NINE})
        for e in es:
            want = [int(c) for c in reversed(sympy.Poly(sympy.cyclotomic_poly(e, x), x).all_coeffs())]
            A.check(want == cyclotomic_poly(e), "cyclotomic polynomial %d" % e)
            A.check(int(sympy.totient(e)) == totient(e), "totient %d" % e)
        sym = "cyclotomic polynomials for e in %s agree with SymPy" % es
    bm_counts = [len(A.T(n).R.known) for n in NINE]
    A.check(bm_counts == [59, 156, 76, 179, 501, 6, 15, 8, 6], "benchmark subgroup counts")
    A.out["groups"] = info
    return "10 models built and identified; subgroup totals %s; %s" % (bm_counts, sym)


# --------------------------------------------------------------- thresholds
LOCAL_DOUBLETS = {"Q8": (["2"], 1), "SL2(3)": (["2o", "2a", "2b"], 2), "Dic3": (["2f"], 1), "S3": (["2"], 1)}


def stage_thresholds(A):
    mine, tails, nlp, boundary = {}, {}, 0, 0
    for name in NINE:
        T = A.T(name)
        res = A.res(name)
        labs = T.labels[1:]
        mine[name] = {s: [res[l]["thr"][s] for l in labs] for s in SYSTEMS}
        tails[name] = {l: res[l]["info"].get("K") for l in labs if T.deg[T.idx(l)] > 1}
        for l in labs:
            i = T.idx(l)
            for s in SYSTEMS:
                thr = res[l]["thr"][s]
                if thr == INF:                     # linear rows: a failing exponent recurs in every period
                    A.check(T.deg[i] == 1 and res[l]["fails"][s], name + " " + l + ": infinite threshold")
                    continue
                vec = lambda d: T.power(i, d) if s == "U_all" else T.power(i, d)[1:]
                ok, cert = T.cones[s].member(vec(thr))
                A.check(ok and check_in(T.cones[s].cols, vec(thr), cert), "%s %s %s: member at threshold" % (name, l, s))
                if thr > 1:
                    ok, w = T.cones[s].member(vec(thr - 1))
                    A.check((not ok) and check_out(T.cones[s].cols, vec(thr - 1), w),
                            "%s %s %s: Farkas at threshold - 1" % (name, l, s))
                    boundary += 1
                    if A.details:
                        A.say("    %s %s %s: d=%d outside, dual %s; d=%d inside" % (name, l, s, thr - 1, list(w), thr))
        nlp += sum(T.cones[s].nlp for s in SYSTEMS)
    # benchmark: 9 groups x 7 systems
    bm = A.bm
    cells = numbers = 0
    for g in NINE:
        A.check(bm[g]["labels"] == A.T(g).labels[1:], g + ": benchmark label order")
        for s in SYSTEMS:
            A.check(bm[g][s] == mine[g][s], "benchmark cell %s %s: %s vs %s" % (g, s, bm[g][s], mine[g][s]))
            cells += 1
            numbers += len(mine[g][s])
    # response: 29 rows x 6 systems, in the response's own row order
    wnum = 0
    for g in BIG5:
        labs = A.T(g).labels[1:]
        A.check(sorted(l for l, _ in A.w19[g]) == sorted(labs), g + ": response rows")
        for l, vals in A.w19[g]:
            got = [mine[g][s][labs.index(l)] for s in W19_SYSTEMS]
            A.check(vals == got, "response row %s %s: %s vs %s" % (g, l, vals, got))
            wnum += 6
    for g, (labs, val) in LOCAL_DOUBLETS.items():
        for l in labs:
            got = [mine[g][s][A.T(g).labels[1:].index(l)] for s in W19_SYSTEMS]
            A.check(got == [val] * 6, "response local threshold %s %s" % (g, l))
            wnum += 6
    A.out["thresholds"] = {g: dict({"labels": A.T(g).labels[1:]}, **{s: [jnum(x) for x in mine[g][s]] for s in SYSTEMS})
                           for g in NINE}
    A.out["tail_cutoffs"] = tails
    A.out["threshold_counts"] = {"benchmark_cells": cells, "benchmark_numbers": numbers, "response_numbers": wnum,
                                 "boundary_farkas": boundary, "simplex_runs": nlp}
    A.mine = mine
    return "%d benchmark cells (%d numbers) and %d response numbers reproduced; %d Farkas boundaries; %d exact LPs" % (
        cells, numbers, wnum, boundary, nlp)


def stage_counts(A):
    """Package counts quoted by the response, rebuilt from scratch."""
    fail_total, cells, exc, gens = 0, 0, {}, {}
    for g in BIG5:
        T, res = A.T(g), A.res(g)
        for i in range(1, T.k):
            l = T.labels[i]
            for s in W19_SYSTEMS:
                f = res[l]["fails"][s]
                if T.deg[i] == 1:
                    per = res[l]["info"]["period"]
                    fail_total += sum(1 for d in range(1, 115) if ((d - 1) % per) + 1 in f)
                else:
                    A.check(max(res[l]["info"]["K"]) <= 114, "tail beyond 114")
                    fail_total += sum(1 for d in f if d <= 114)
                cells += 114
        exc[g] = sum(1 for i in range(1, T.k) for d in res[T.labels[i]]["fails"]["M_all"] if d >= 2)
        gens[g] = len({m["co"][1:] for m in T.mono if any(m["co"][1:])})
    A.check(cells == 29 * 6 * 114 == 19836, "cell count")
    A.check(cells - fail_total == 19143, "successful cells through degree 114: %d" % (cells - fail_total))
    A.check(sum(gens.values()) == 149 and gens["2.A5"] == 30, "centered generators %s" % gens)
    A.check(sum(exc.values()) == 34, "exceptional centered powers %s" % exc)
    tail_claim = dict(zip(BIG5, (16, 15, 58, 13, 14)))
    mine_tail = {g: max(max(K) for K in A.out["tail_cutoffs"][g].values()) for g in BIG5}
    maxthr = {g: max(x for s in W19_SYSTEMS for x in A.mine[g][s] if x != INF) for g in BIG5}
    A.check(all(tail_claim[g] >= maxthr[g] for g in BIG5), "quoted tail starts below a threshold")
    A.out["counts"] = {"cells": cells, "failures": fail_total, "successes": cells - fail_total,
                       "centered_generators": gens, "exceptional_centered_powers": exc,
                       "response_tail_starts": tail_claim, "audit_tail_starts": mine_tail, "largest_finite_threshold": maxthr}
    return "19,143 = 19,836 - %d reproduced; 149 = %s; 34 = %s; own tail starts %s" % (
        fail_total, "+".join(str(gens[g]) for g in BIG5), "+".join(str(exc[g]) for g in BIG5), list(mine_tail.values()))


# ------------------------------------------------- binary icosahedral doublets
def stage_spin(A):
    T, res = A.T("2.A5"), A.res("2.A5")
    L, k = T.labels, T.k
    a, b = T.idx("2a"), T.idx("2b")
    v11, v12, v13 = T.power(a, 11), T.power(a, 12), T.power(a, 13)
    A.check(tuple(v11[1:]) == (133, 44, 0, 0, 0, 176, 0, 165) and v11[0] == 0, "P((2a)^11)")
    w = (-1, -1, 1, -1, 0, -1, 1, 2)
    A.check(dot(w, v11[1:]) == -23 and T.cones["M_all"].dual_ok(w), "benchmark dual at d = 11")
    wb = in_order(w, L[1:], [L[1:][p] for p in variants("2.A5", L[1:])[1]])
    A.check(dot(wb, T.power(b, 11)[1:]) == -23 and T.cones["M_all"].dual_ok(wb), "conjugate dual at d = 11")
    A.check(tuple(v12) == (133, 0, 0, 165, 309, 209, 0, 341, 0), "(2a)^12")

    def vec(d):
        v = [0] * (k - 1)
        for l, m in d.items():
            v[L.index(l) - 1] = m
        return tuple(v)

    rows12 = [(132, {"5": 1}), (Fraction(353, 2), {"3b": 1, "4o": 1, "5": 1}), (Fraction(65, 2), {"3a": 1, "4o": 1, "5": 1}),
              (Fraction(265, 2), {"3a": 1, "3b": 1})]
    nontriv = {m["co"][1:] for m in T.mono if not m["trivial"]}
    A.check(all(vec(d) in nontriv for _, d in rows12), "d = 12 rows are nontrivial inductions")
    A.check([sum(c * vec(d)[t] for c, d in rows12) for t in range(k - 1)] == v12[1:], "d = 12 decomposition")
    rows13 = [(32, {"6s": 2}), (208, {"2b": 1, "4s": 1, "6s": 1}), (441, {"2a": 1, "4s": 1, "6s": 1}),
              (1, {"2a": 1, "2b": 1, "4s": 1, "6s": 2})]
    cyc = {m["co"][1:] for m in T.mono if m["cyclic"] and not m["trivial"]}
    A.check(all(vec(d) in cyc for _, d in rows13), "d = 13 rows are nontrivial cyclic inductions")
    A.check([sum(c * vec(d)[t] for c, d in rows13) for t in range(k - 1)] == v13[1:], "d = 13 decomposition")
    for lab in ("2a", "2b"):
        f = res[lab]["fails"]
        A.check(all(f[s] == list(range(1, 12)) for s in ("M_all", "M_ab", "M_cyc", "C_all", "U_all")), lab + ": full cones")
        A.check(all(f[s] == list(range(1, 13)) + [14, 16] for s in ("C_ab", "C_cyc")), lab + ": cyclic Hecke cone")
    # the pattern persists well past every cutoff (plain LP, no tail argument)
    for s in SYSTEMS:
        bad = [d for d in range(1, 61) if not T.cones[s].member(T.power(a, d) if s == "U_all" else T.power(a, d)[1:])[0]]
        A.check(bad == res["2a"]["fails"][s], "LP pattern to d = 60 in " + s)
    A.check(analytic_cutoff(T, a, factor=1 + T.G.n) == 36, "benchmark analytic cutoff 36")
    A.check(zg_kind(T, a) == "cyc" and fingerprint(T.G)[4] == 1, "cyclic sufficiency in SL2(5)")
    # SL2(F9) = 2.A6 has a unique involution (direct matrix count)
    F9 = [(x, y) for x in range(3) for y in range(3)]
    one, zero = (1, 0), (0, 0)
    neg = lambda x: ((-x[0]) % 3, (-x[1]) % 3)
    cnt = n9 = 0
    for p in F9:
        for q in F9:
            for r in F9:
                for s in F9:
                    if f9_add(f9_mul(p, s), neg(f9_mul(q, r))) != one:
                        continue
                    n9 += 1
                    sq = (f9_add(f9_mul(p, p), f9_mul(q, r)), f9_add(f9_mul(p, q), f9_mul(q, s)),
                          f9_add(f9_mul(r, p), f9_mul(s, r)), f9_add(f9_mul(r, q), f9_mul(s, s)))
                    if sq == (one, zero, zero, one) and (p, q, r, s) != (one, zero, zero, one):
                        cnt += 1
    A.check(n9 == 720 and cnt == 1, "SL2(F9): order %d, involutions %d" % (n9, cnt))
    A.out["spin"] = {"P_2a_11": list(v11[1:]), "dual": list(w), "pairing": -23, "fails_full": res["2a"]["fails"]["C_all"],
                     "fails_cyclic_hecke": res["2a"]["fails"]["C_cyc"], "tail_cutoffs": res["2a"]["info"]["K"],
                     "benchmark_cutoff": 36}
    return "d=11 dual pairs to -23; d=12 and d=13 certificates exact; failures 1..11 (full) and 1..12,14,16 (cyclic Hecke)"


def stage_a6(A):
    T, res = A.T("A6"), A.res("A6")
    i = T.idx("10")
    A.check(T.power(i, 2) == [1, 2, 2, 2, 2, 3, 2], "chi_10^2")
    f = (-1, 1, 4, 4, -7, 1)
    L = T.labels[1:]
    for p in variants("A6", L):
        g = in_order(f, L, [L[t] for t in p])
        A.check(T.cones["C_all"].dual_ok(g) and dot(g, T.power(i, 2)[1:]) == -3, "functional (-1,1,4,4,-7,1)")
    A.check(unit(6, 5) in T.cones["C_all"].cols, "chi_10 is quasi-monomial")
    A.check(any(m["co"] == unit(7, 6) for m in T.mono), "chi_10 is monomial")
    A.check(res["10"]["fails"]["C_all"] == [2] and res["10"]["thr"]["C_all"] == 3, "chi_10 fails only at d = 2")
    A.out["a6_chi10"] = {"square": T.power(i, 2), "functional": list(f), "value": -3}
    return "chi_10^2 = 1+2(5a+5b+8a+8b)+3*9+2*10; functional value -3; C_all fails exactly at d = 2"


# -------------------------------------------------------------------- poles
POLE_MAX = {"A5": 2, "S5": 2, "2.A5": 1, "PSL2(7)": 2, "A6": 4, "Q8": None, "SL2(3)": 1, "Dic3": None, "S3": None}
POLE_W19 = {"A5": (1, 1, 1, -1, 0), "S5": (0, 1, -1, 0, 0, 0, 1), "2.A5": (0, -1, 0, 0, 0, 0, 1, 0, 0),
            "PSL2(7)": (1, 0, 0, -1, 0, 1), "A6": (0, 1, 0, -1, 1, 0, 0)}      # response order, trivial first
POLE_BM = {"A5": (1, 1, 1, -1, 0), "S5": (1, 0, -1, 0, 0, 0, 1), "2.A5": (0, -1, 0, 0, 0, 0, 1, 0, 0),
           "PSL2(7)": (1, 0, 0, -1, 0, 1), "A6": (2, 0, 1, 1, 1, -2, 0), "SL2(3)": (0, 0, 0, -1, 1, 1, 0)}
POLE_NWIT = {"A5": 1, "S5": 2, "2.A5": 4, "PSL2(7)": 1, "A6": 10, "SL2(3)": 3}


def stage_poles(A):
    out = {}
    for g in NINE:
        T = A.T(g)
        m, sols = pole_search(T)
        mmax = None if m is None else m - 1
        A.check(mmax == POLE_MAX[g], "%s: m_max %s" % (g, mmax))
        out[g] = {"m_max": "inf" if mmax is None else mmax, "witnesses": [list(s) for s in sols]}
        if m is None:
            A.check(sorted(T.deg) == EXPECT_GROUP[g][2] and all(unit(T.k, i) in T.cones["U_all"].cols for i in range(T.k)),
                    g + ": every irreducible is monomial")
            continue
        A.check(len(sols) == POLE_NWIT[g], "%s: %d witnesses" % (g, len(sols)))
        claims = []
        if g in POLE_W19:
            order = ["1"] + [l for l, _ in A.w19[g]]
            claims.append(in_order(POLE_W19[g], order, T.labels))
        if g in POLE_BM:
            claims.append(POLE_BM[g])
        for w in claims:
            for p in variants(g, T.labels):
                wp = in_order(w, T.labels, [T.labels[t] for t in p])
                A.check(pole_witness_ok(T, wp, m) and wp in sols, "%s: witness %s" % (g, wp))
    A.out["poles"] = out
    return "m_max = " + ", ".join("%s %s" % (g, out[g]["m_max"]) for g in NINE) + "; all quoted witnesses valid"


# ---------------------------------------------------------------- real axis
REAL_EXTRA = {"A5": {"4": 12}, "S5": {"4+": 24, "5-": 20}, "2.A5": {"4o": 24}, "PSL2(7)": {"6": 24},
              "A6": {"5a": 60, "5b": 60, "9": 36}, "Q8": {}, "SL2(3)": {}, "Dic3": {}, "S3": {}}
REAL_TYPES = {("A5", "4"): ((1, 1), (2, 3), (3, 8)),                         # A4
              ("S5", "4+"): ((1, 1), (2, 9), (3, 8), (4, 6)),                 # S4
              ("S5", "5-"): ((1, 1), (2, 5), (4, 10), (5, 4)),                # C5:C4
              ("2.A5", "4o"): ((1, 1), (2, 1), (3, 8), (4, 6), (6, 8)),       # SL2(3)
              ("PSL2(7)", "6"): ((1, 1), (2, 9), (3, 8), (4, 6)),             # S4
              ("A6", "5a"): ((1, 1), (2, 15), (3, 20), (5, 24)),              # A5
              ("A6", "5b"): ((1, 1), (2, 15), (3, 20), (5, 24)),              # A5
              ("A6", "9"): ((1, 1), (2, 9), (3, 8), (4, 18))}                 # 3^2:4
NONMONO = {"A5": ["3a", "3b", "4"], "S5": ["4+", "4-", "5+", "5-"], "2.A5": ["2a", "2b", "3a", "3b", "4o", "4s"],
           "PSL2(7)": ["3a", "3b", "6"], "A6": ["5a", "5b", "8a", "8b", "9"], "Q8": [], "SL2(3)": ["2o", "2a", "2b"],
           "Dic3": [], "S3": []}
REAL_PAIR = {"A5": ["4"], "S5": ["4+", "5-"], "2.A5": ["4o"], "PSL2(7)": ["6"], "A6": ["5a", "5b", "9"], "Q8": [],
             "SL2(3)": ["2a", "2b"], "Dic3": [], "S3": []}


def axes_of(T):
    """(monomial, quasi-monomial, centred-only) index sets among the nontrivial irreducibles."""
    k = T.k
    mono = {i for i in range(1, k) if any(m["co"] == unit(k, i) for m in T.mono)}
    quasi = {i for i in range(1, k) if unit(k - 1, i - 1) in T.cones["C_all"].cols}
    cent = {i for i in range(1, k) if unit(k - 1, i - 1) in T.cones["M_all"].cols} - quasi
    return mono, quasi, cent


def conjugate_index(T):
    C = T.R.C
    out = []
    for i in range(T.k):
        cv = [C.conj(x) for x in T.irr[i]]
        out.append(next(j for j in range(T.k) if T.irr[j] == cv))
    return out


def stage_realaxis(A):
    out = {}
    for g in NINE:
        T = A.T(g)
        k, L = T.k, T.labels
        mono, quasi, cent = axes_of(T)
        A.check(mono == quasi, g + ": monomial and quasi-monomial irreducibles coincide")
        A.check(sorted(L[i] for i in range(1, k) if i not in mono) == sorted(NONMONO[g]), g + ": non-monomial list")
        A.check(sorted(L[i] for i in cent) == sorted(REAL_EXTRA[g]), g + ": centred-only axes %s" % [L[i] for i in cent])
        for i in cent:
            hits = [m for m in T.mono if m["trivial"] and primitive(m["co"][1:]) == unit(k - 1, i - 1)]
            A.check({m["co"][i] for m in hits} == {1} and {m["co"][0] for m in hits} == {1}, g + ": multiplicity one")
            A.check({m["order"] for m in hits} == {REAL_EXTRA[g][L[i]]}, g + " " + L[i] + ": stabiliser order")
            for m in hits:
                H = T.R.subs[m["H"]]
                A.check(order_histogram(T.G, H.elems) == REAL_TYPES[(g, L[i])], g + " " + L[i] + ": stabiliser type")
        # benchmark mechanism over Q: a raw column supported on {1, chi, conj chi}
        cj = conjugate_index(T)
        pair = []
        for i in range(1, k):
            supp = {0, i, cj[i]}
            if any(all(m["co"][j] == 0 for j in range(k) if j not in supp) and (m["co"][i] or m["co"][cj[i]])
                   for m in T.mono):
                pair.append(i)
        A.check(sorted(L[i] for i in pair if i not in mono) == sorted(REAL_PAIR[g]), g + ": real-interval list")
        # converse: for every other non-monomial chi a valid order vector is negative on its conjugate orbit
        rest = [i for i in range(1, k) if i not in mono and i not in pair]
        big = {}
        for i in rest:
            for M in range(1, 200):
                w = [M] * k
                w[0] = 0
                w[i] = w[cj[i]] = -1
                if T.cones["U_all"].dual_ok(w):
                    big[L[i]] = M
                    break
            A.check(L[i] in big, g + " " + L[i] + ": no separating order vector found")
        out[g] = {"monomial": [L[i] for i in sorted(mono)], "centred_axes": {L[i]: REAL_EXTRA[g][L[i]] for i in sorted(cent)},
                  "real_interval": sorted(L[i] for i in pair if i not in mono), "uncertified": big}
    T = A.T("SL2(3)")
    col = [0] * T.k
    col[T.idx("2a")] = col[T.idx("2b")] = 1
    A.check(any(m["co"] == tuple(col) and m["order"] == 6 and m["cyclic"] for m in T.mono), "SL2(3): 2a+2b from order 6")
    A.out["real_axis"] = out
    return "centred-only axes " + "; ".join("%s {%s}" % (g, ",".join(out[g]["centred_axes"])) for g in BIG5) + \
        "; benchmark adds SL2(3) {2a,2b}"


# -------------------------------------------------------------- pure powers
PURE_NEED = {"A5": [("3a", 2), ("3b", 2)], "S5": [], "2.A5": [(x, d) for x in ("2a", "2b") for d in (2, 3, 5)],
             "PSL2(7)": [(x, d) for x in ("3a", "3b") for d in (2, 3)], "A6": [("8a", 2), ("8b", 2)],
             "Q8": [], "SL2(3)": [], "Dic3": [], "S3": []}
PURE_MISSING = {"A5": ["3a", "3b"], "S5": ["4-", "5+"], "2.A5": ["2a", "2b", "4s"], "PSL2(7)": ["3a", "3b"],
                "A6": ["8a", "8b"], "Q8": [], "SL2(3)": ["2o", "2a", "2b"], "Dic3": [], "S3": []}
PURE_W19 = {"A5": (1, -1, 0, 1), "S5": (1, -1, 0, 0, 0, 1), "2.A5": (-1, -1, 0, 0, 0, 2, 0, 0),
            "PSL2(7)": (0, -1, 1, 1, 0), "A6": (0, 1, 1, -1, 0, 0)}           # response row order


def missing_axes(T, cols):
    K = Cone(cols)
    return [i for i in range(1, T.k) if not K.member(unit(T.k - 1, i - 1))[0]]


def exceptional_powers(T, fails_of, system):
    """{(label, d): P(chi^d)} for d >= 2 outside the given system."""
    out = {}
    for i in range(1, T.k):
        for d in fails_of(i, system):
            if d >= 2:
                out[(T.labels[i], d)] = tuple(T.power(i, d)[1:])
    return out


def lemma_checks(A, T, dmax):
    """The three structural steps of the response's obstruction theorem, tested on
    every reduced power P(chi^d), 2 <= d <= dmax, that is supported on one irreducible."""
    mono, quasi, cent = axes_of(T)
    k, C = T.k, T.R.C
    single = 0
    for i in range(1, k):
        for d in range(2, dmax + 1):
            v = T.power(i, d)
            supp = [j for j in range(1, k) if v[j]]
            if len(supp) != 1:
                continue
            j = supp[0]
            single += 1
            A.check(i not in cent, T.name + ": a deleted permutation character has a single-axis power")
            if i in quasi:
                A.check(j in quasi, T.name + ": part A fails for %s^%d" % (T.labels[i], d))
            if j not in quasi:
                A.check(T.deg[j] > T.deg[i], T.name + ": part B fails for %s^%d" % (T.labels[i], d))
    for i in cent:
        A.check(all(C.is_rational(x) for x in T.irr[i]), T.name + ": deleted permutation character is integral")
        sq = T.power(i, 2)
        A.check(sq[0] == 1 and sq[i] >= 1 and sum(1 for j in range(1, k) if sq[j]) >= 2, T.name + ": part C")
    return single


def stage_pure(A):
    out = {}
    for g in NINE:
        T, res = A.T(g), A.res(g)
        L = T.labels
        fails_of = lambda i, s: res[L[i]]["fails"][s]
        rec = {}
        for base in ("M_all", "C_all"):
            cone = T.cones[base]
            exc = exceptional_powers(T, fails_of, base)
            before = missing_axes(T, cone.cols)
            after = missing_axes(T, list(cone.cols) + list(exc.values()))
            need, rays = necessary_rays(cone.cols, exc)
            A.check(bool(before) == bool(after), "%s %s: pure powers changed properness" % (g, base))
            if before:
                dmin = min(T.deg[i] for i in before)
                A.check(all(i in after for i in before if T.deg[i] == dmin), "%s %s: a least-degree axis appeared" % (g, base))
            rec[base] = {"exceptional": sorted(exc), "missing_before": [L[i] for i in before],
                         "missing_after": [L[i] for i in after], "necessary": need}
        A.check(sorted(x for grp in rec["M_all"]["necessary"] for x in grp) == sorted(PURE_NEED[g])
                and all(len(grp) == 1 for grp in rec["M_all"]["necessary"]), g + ": necessary additional powers")
        A.check(rec["M_all"]["missing_after"] == PURE_MISSING[g], g + ": missing axes after pure powers")
        if g in PURE_W19:
            order = [l for l, _ in A.w19[g]]
            w = in_order(PURE_W19[g], order, L[1:])
            exc = exceptional_powers(T, fails_of, "M_all")
            for p in variants(g, L[1:]):
                wp = in_order(w, L[1:], [L[1:][t] for t in p])
                A.check(T.cones["M_all"].dual_ok(wp) and all(dot(wp, v) >= 0 for v in exc.values()) and min(wp) < 0,
                        g + ": response witness %s" % (wp,))
            A.check(min(dot(w, T.power(i, d)[1:]) for i in range(1, T.k) for d in range(2, 40)) >= 0, g + ": witness to d = 39")
            rec["response_witness"] = {"vector": list(w), "negative_at": [l for l, x in zip(L[1:], w) if x < 0]}
        rec["single_axis_powers"] = lemma_checks(A, T, 14)
        out[g] = rec
    A.out["pure_powers"] = out
    return "benchmark table of necessary powers and missing axes reproduced; 5 response witnesses valid on M_all and on all %d exceptional powers" % (
        sum(len(out[g]["M_all"]["exceptional"]) for g in BIG5))


# ---------------------------------------------- symmetric powers, words, twists
AUG_COUNTS = {"sym": [0, 0, 6, 2, 0, 0, 0, 0, 0], "words": [2, 0, 8, 4, 3, 0, 0, 0, 0],
              "both": [2, 0, 7, 4, 3, 0, 0, 0, 0], "both_linear": [2, 2, 7, 4, 3, 0, 3, 0, 0]}
AUG_MISSING = {"A5": ["3a", "3b"], "S5": ["4-", "5+"], "2.A5": ["2a", "2b"], "PSL2(7)": ["3a", "3b"], "A6": ["8a", "8b"],
               "Q8": [], "SL2(3)": ["2o", "2a", "2b"], "Dic3": [], "S3": []}
RAW_NEED_EXTRA = {"2.A5": [("2a", 4), ("2b", 4)]}


def stage_augmented(A):
    out = {}
    counts = {key: [] for key in AUG_COUNTS}
    for g in NINE:
        T, res = A.T(g), A.res(g)
        L, k = T.labels, T.k
        M = T.cones["M_all"]
        lin = [i for i in range(1, k) if T.deg[i] == 1]
        W1 = A.words(g)                                     # raw vectors, nonlinear words outside U_cyc
        symx, wstart = A.sym(g)
        symc = {("Sym", L[i], d): v for (i, d), v in symx.items()}
        word = {tuple(L[i] for i in w): tuple(v[1:]) for w, v in W1.items()
                if len(w) >= 2 and not M.member(v[1:])[0]}
        twist = dict(word)
        for w, v in W1.items():
            for nu in ([0] + lin if lin else []):
                if nu == 0 and len(w) >= 2:
                    continue
                pv = tuple(T.times(list(v), nu))[1:]
                if not M.member(pv)[0]:
                    twist[((L[nu],) if nu else ("1",)) + tuple(L[i] for i in w)] = pv
        fam = {"sym": symc, "words": word, "both": {**symc, **word}, "both_linear": {**symc, **twist}}
        rec = {"words_outside_Ucyc": len(W1), "longest_word": max([len(w) for w in W1] or [0]), "sym_window_start": wstart}
        for key, cands in fam.items():
            need, rays = necessary_rays(M.cols, cands)
            miss = missing_axes(T, list(M.cols) + list(rays))
            counts[key].append(len(need))
            rec[key] = {"candidates": len(cands), "necessary": [[list(map(str, x)) for x in grp] for grp in need],
                        "missing": [L[i] for i in miss]}
        A.check(rec["both"]["missing"] == AUG_MISSING[g], g + ": axes missing after both families %s" % rec["both"]["missing"])
        A.check(rec["both_linear"]["missing"] == ([] if lin else AUG_MISSING[g]), g + ": axes missing with linear factors")
        # benchmark duals: -1 on the axis, +1 (binary doublets: +2) elsewhere, on the whole nonlinear family
        for lab in AUG_MISSING[g]:
            w = [2 if (g == "2.A5" and lab in ("2a", "2b")) else 1] * (k - 1)
            w[L.index(lab) - 1] = -1
            A.check(M.dual_ok(w) and all(dot(w, v) >= 0 for v in fam["both"].values()), g + " " + lab + ": benchmark dual")
        if g == "2.A5":
            w = [1] * (k - 1)
            w[L.index("4s") - 1] = -1
            A.check(M.dual_ok(w) and all(dot(w, v) >= 0 for v in word.values()), "4s dual on all tensor words")
            A.check(any(dot(w, v) < 0 for v in symc.values()), "4s dual must fail on a symmetric cube")
            S = Sym(T, T.idx("2a"))
            A.check([L[j] for j in range(k) if S.coords(2)[j]] == ["3b"] and [L[j] for j in range(k) if S.coords(3)[j]] == ["4s"],
                    "Sym^2 and Sym^3 of the spin doublet")
        # raw (unprojected) pure powers on the embedded base and on U_all
        e0 = unit(k, 0)
        emb = Cone([e0] + [(0,) + tuple(c) for c in M.cols])
        raw = {}
        for nm, base, sysname in (("embedded_M", emb, "M_all"), ("U_all", T.cones["U_all"], "U_all")):
            cands = {(L[i], d): tuple(T.power(i, d)) for i in range(1, k) for d in res[L[i]]["fails"][sysname] if d >= 2}
            need, rays = necessary_rays(base.cols, cands)
            raw[nm] = sorted(x for grp in need for x in grp)
            A.check(raw[nm] == sorted(PURE_NEED[g] + RAW_NEED_EXTRA.get(g, [])), "%s: raw pure powers on %s: %s" % (g, nm, raw[nm]))
        rec["raw_necessary"] = {nm: [list(x) for x in v] for nm, v in raw.items()}
        out[g] = rec
    for key in AUG_COUNTS:
        A.check(counts[key] == AUG_COUNTS[key], "benchmark count row %s: %s" % (key, counts[key]))
    # the historical raw A5 cone with all raw symmetric powers and nonlinear words
    T = A.T("A5")
    U = T.cones["U_all"]
    rsym, _ = sym_exceptional(T, U, raw=True)
    rwords = [tuple(v) for w, v in A.words("A5").items() if len(w) >= 2]
    K = Cone(list(U.cols) + list(rsym.values()) + rwords)
    sep = [T.labels[i] for i in range(1, T.k) if not K.member(unit(T.k, i))[0]]
    A.check(sep == ["3a", "3b", "4"], "historical raw A5 cone: separated axes %s" % sep)
    A.out["augmented"] = out
    A.out["augmented_counts"] = counts
    return "benchmark 4 x 9 count table reproduced; axes after symmetric powers and nonlinear words: " + \
        "; ".join("%s {%s}" % (g, ",".join(out[g]["both"]["missing"])) for g in BIG5)


# -------------------------------------------------------------- local groups
def determinant_label(T, i):
    """Label of the linear character det(rho_i) for a degree-two irreducible."""
    G, C = T.G, T.R.C
    vals = []
    for c, g in enumerate(G.reps):
        x = C.sub(C.mul(T.irr[i][c], T.irr[i][c]), T.irr[i][G.cls[G.mul[g][g]]])
        assert all(y % 2 == 0 for y in x)
        vals.append(tuple(y // 2 for y in x))
    return T.labels[next(j for j in range(T.k) if T.irr[j] == vals)]


def swan(filtration, G0, inv_dim, dim):
    """Sum over i >= 1 of |G_i|/|G_0| (dim - dim of G_i-invariants)."""
    return sum(Fraction(gi, G0) * (dim - inv_dim(gi)) for gi in filtration)


def stage_local(A):
    Q = A.T("Q8")
    c = Q.idx("2")
    for kk in range(1, 16):
        A.check(Q.power(c, 2 * kk) == [4 ** (kk - 1)] * 4 + [0] and Q.power(c, 2 * kk + 1) == [0, 0, 0, 0, 4 ** kk],
                "Q8 closed formulas")
    A.check(Q.times(Q.power(c, 2), c) == [0, 0, 0, 0, 4], "Q8: (1 + sum of linear characters) chi = 4 chi")
    c4 = sorted({m["co"] for m in Q.mono if m["cyclic"] and not m["trivial"] and m["order"] == 4})
    A.check(c4 == [(0, 0, 0, 0, 1), (0, 0, 1, 1, 0), (0, 1, 0, 1, 0), (0, 1, 1, 0, 0)], "Q8: inductions from C4")
    S = A.T("SL2(3)")
    o, a, b, la, lb, tau = [S.idx(x) for x in ("2o", "2a", "2b", "l_a", "l_b", "3")]
    for kk in range(1, 16):
        Cc = 4 ** (kk - 1)
        ev = [0] * S.k
        ev[0], ev[la], ev[lb], ev[tau] = (Cc + 2) // 3, (Cc - 1) // 3, (Cc - 1) // 3, Cc
        od = [0] * S.k
        od[o], od[a], od[b] = (4 ** kk + 2) // 3, (4 ** kk - 1) // 3, (4 ** kk - 1) // 3
        A.check(S.power(o, 2 * kk) == ev and S.power(o, 2 * kk + 1) == od, "SL2(3) closed formulas")
        P, Qq = Fraction(4 ** kk + 2, 3), Fraction(4 ** kk - 1, 3)
        A.check(Qq - P / 2 >= 0, "SL2(3): coefficient of chi_1 + chi_2")
    cyc = {m["co"] for m in S.mono if m["cyclic"] and not m["trivial"]}

    def col(**kw):
        v = [0] * S.k
        for name, x in kw.items():
            v[S.idx({"o": "2o", "a": "2a", "b": "2b", "la": "l_a", "lb": "l_b", "t": "3"}[name])] = x
        return tuple(v)

    A.check(all(x in cyc for x in (col(o=1, a=1), col(o=1, b=1), col(a=1, b=1), col(la=1, t=1), col(lb=1, t=1), col(t=2))),
            "SL2(3): the six cyclic inductions quoted by the response")
    dets = {(g, l): determinant_label(A.T(g), A.T(g).idx(l))
            for g, l in (("Q8", "2"), ("SL2(3)", "2o"), ("SL2(3)", "2a"), ("SL2(3)", "2b"), ("Dic3", "2f"), ("Dic3", "2o"), ("S3", "2"))}
    A.check(dets[("Q8", "2")] == dets[("SL2(3)", "2o")] == dets[("Dic3", "2f")] == "1", "determinant-one doublets")
    A.check(dets[("S3", "2")] == "s" and dets[("SL2(3)", "2a")] != "1" and dets[("SL2(3)", "2b")] != "1", "S3 doublet has determinant sign")
    # Swan sums.  (i) response: inertia C2 acting by eps + eps, G0=G1=G2=C2, G3=1
    tw = []
    for d in range(1, 13):
        sw = swan([2, 2], 2, lambda gi: 2 ** d if d % 2 == 0 else 0, 2 ** d)
        A.check(sw == (0 if d % 2 == 0 else 2 ** (d + 1)), "twist Swan conductor at d = %d" % d)
        tw.append(str(sw / 2 ** d))
    # (ii) benchmark: faithful doublet of Q8 with G0=G1=Q8, G2=G3=C2, G4=1
    q8 = []
    for d in range(1, 13):
        invq = Q.power(c, d)[0]
        sw = swan([8, 2, 2], 8, lambda gi: invq if gi == 8 else (2 ** d if d % 2 == 0 else 0), 2 ** d)
        A.check(sw / 2 ** d == (Fraction(3, 4) if d % 2 == 0 else Fraction(3, 2)), "Q8 Swan conductor at d = %d" % d)
        q8.append(str(sw / 2 ** d))
    # elliptic curve of the response: y^2 + y = x^3 has b2 = b4 = b8 = 0, b6 = 1, so Delta = -27 b6^2
    b2, b4, b6, b8 = 0, 0, 1, 0
    A.check(-b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6 == -27, "discriminant of y^2 + y = x^3")
    # 4(y + 1/2)^2 = 4x^3 + 1; with (X, Y) = (4x, 8y + 4): Y^2 = X^3 + 16; twist by 2: X^3 + 16*2^3 = X^3 + 2*2^6
    A.check(16 * 2 ** 3 == 2 * 2 ** 6, "y^2 = x^3 + 2 is the quadratic twist by 2")
    # Q_2(sqrt 2): discriminant 8, so sum over i >= 0 of (|G_i| - 1) = 3 and the conductor exponent is 3 = 1 + Swan
    A.check(sum(g_ - 1 for g_ in (2, 2, 2)) == 3 and swan([2, 2], 2, lambda gi: 0, 1) == 2, "Q_2(sqrt 2): Swan(eps) = 2")
    A.out["local"] = {"determinants": {"%s %s" % kv: v for kv, v in dets.items()}, "twist_swan_normalised": tw,
                      "q8_swan_normalised": q8,
                      "doublet_thresholds": {g: {l: [jnum(A.mine[g][s][A.T(g).labels[1:].index(l)]) for s in SYSTEMS]
                                                 for l in labs} for g, (labs, _) in LOCAL_DOUBLETS.items()}}
    return "Q8 and SL2(3) closed formulas to d = 31; determinants: S3 doublet sign, Q8/2o/2f trivial; Swan 2,0,2,0,... and 3/2,3/4,..."


# ---------------------------------------------------------- explicit bounds
def stage_bounds(A):
    rows = []
    for g in NINE:
        T, res = A.T(g), A.res(g)
        k, q = T.k, T.G.n
        F = all_facets(T.cones["C_cyc"].cols, k - 1)
        A.check(F is not None and min(dot(w, T.deg[1:]) for w in F) > 0, g + ": reg - 1 interior to C_cyc")
        for i in range(1, k):
            n = T.deg[i]
            if n == 1:
                continue
            lab = T.labels[i]
            sd, tails = tail_cutoffs(T, i)
            z, t = sd["z"], sd["t"]
            C = T.R.C
            # exact norm estimate of the response for d <= 24
            for d in range(1, 25):
                v = T.power(i, d)
                I = [j for j in sd["slices"][d % t] if j != 0]
                A.check(all(v[j] == 0 for j in range(1, k) if j not in I), g + " " + lab + ": slice support")
                lhs = sum((Fraction(v[j], n ** d) - Fraction(z * T.deg[j], q)) ** 2 for j in I)
                E = q * sum(x * x for x in v) - z * n ** (2 * d)
                A.check(lhs <= Fraction(E, q * n ** (2 * d)), g + " " + lab + ": norm estimate")
            faithful = sum(T.G.sizes[c] for c in range(k) if T.irr[i][c] == C.scale(C.one, n)) == 1
            if not faithful:
                continue
            N = q // z
            g2 = T.gamma_sq_num(i) / (n * n)
            A.check(g2 <= 1 - 2 * (1 - math.cos(2 * math.pi / q)) / (n * n) + 1e-12, g + " " + lab + ": gamma bound")
            dims = [x["dim"] for x in tails if x["dim"]]
            d2 = min(x["delta2"] for x in tails if x["dim"])
            A.check(all(x["delta2"] >= Fraction(1, N ** (x["dim"] - 1)) for x in tails if x["dim"]), g + " " + lab + ": inradius bound")
            kk = max(dims)
            thr = res[lab]["thr"]
            if g2 > 1e-12 and N > 1:
                lg = -0.5 * math.log(g2)
                x1 = math.log(N * math.sqrt(1 - 1 / N) / math.sqrt(d2)) / lg
                x2 = math.log(N * math.sqrt(1 - 1 / N) * N ** ((kk - 1) / 2)) / lg
                x3 = n * n * q * q * (kk + 1) * math.log(N) / 16
                x4 = math.log(N * N - 1) / lg
                for x in (x1, x2, x3, x4):                  # no rounding ties
                    A.check(abs(x - round(x)) > 1e-7, g + " " + lab + ": bound too close to an integer")
                D1, D2, D3, DB = max(1, 1 + math.floor(x1)), max(1, 1 + math.floor(x2)), 1 + math.floor(x3), max(1, math.ceil(x4))
            else:
                D1 = D2 = D3 = DB = 1
            A.check(thr["C_cyc"] <= D1 <= D2 <= D3, g + " " + lab + ": response bounds %s" % ((thr["C_cyc"], D1, D2, D3),))
            A.check(thr["C_ab"] <= DB, g + " " + lab + ": benchmark bound")
            rows.append({"group": g, "irrep": lab, "n": n, "q_over_z": N, "gamma": round(math.sqrt(g2), 6), "delta_sq": str(d2),
                         "thr_C_all": thr["C_all"], "thr_C_cyc": thr["C_cyc"], "D_delta": D1, "D_hadamard": D2,
                         "D_coarse": D3, "D_benchmark": DB, "tail_cutoffs": [x["K"] for x in tails]})
    A.out["bounds"] = rows
    # how the two sources' bounds compare (an observation of the audit, claimed by neither source)
    tag = lambda x: x["group"] + " " + x["irrep"]
    summary = {"rows": len(rows),
               "exact_inradius_at_most_benchmark": sum(1 for x in rows if x["D_delta"] <= x["D_benchmark"]),
               "hadamard_above_benchmark": sum(1 for x in rows if x["D_hadamard"] > x["D_benchmark"]),
               "hadamard_equal_benchmark": [tag(x) for x in rows if x["D_hadamard"] == x["D_benchmark"]],
               "hadamard_below_benchmark": [tag(x) for x in rows if x["D_hadamard"] < x["D_benchmark"]],
               "largest_gap_to_threshold": max(x["D_delta"] - x["thr_C_cyc"] for x in rows)}
    A.check(summary["exact_inradius_at_most_benchmark"] == len(rows), "exact-inradius bound above the benchmark bound in some row")
    A.out["bounds_summary"] = summary
    r = next(x for x in rows if x["group"] == "2.A5" and x["irrep"] == "2a")
    return "%d faithful nonlinear rows: threshold <= D(delta) <= D(Hadamard) <= D(coarse) and <= benchmark bound; 2a: %d <= %d <= %d <= %d, benchmark %d" % (
        len(rows), r["thr_C_cyc"], r["D_delta"], r["D_hadamard"], r["D_coarse"], r["D_benchmark"])


# ----------------------------------------------------------------- C2 x A5
def stage_c2a5(A):
    T = A.T("C2xA5")
    G, C, L, k = T.G, T.R.C, T.labels, T.k
    e = T.idx("e")
    cl = [c for c in range(G.k) if G.order[G.reps[c]] == 2 and G.sizes[c] > 1 and C.rational(T.irr[e][c]) == 1]
    A.check(len(cl) == 1 and G.sizes[cl[0]] == 15, "class of (1, t)")
    g0 = cl[0]
    out = {}
    for lab in ("e3a", "e3b"):
        i = T.idx(lab)
        sd = T.scalar_data(i)
        A.check(sd["z"] == 2 and sd["t"] == 2 and C.rational(T.irr[i][g0]) == -1, lab + ": scalar centre and value at (1,t)")
        A.check(sum(G.sizes[c] for c in range(k) if T.irr[i][c] == C.scale(C.one, 3)) == 1, lab + ": faithful")
        odd = sd["slices"][1]
        w = [1] * (k - 1)                       # 1 on the even coordinates
        for j in odd:
            w[j - 1] = C.rational(T.irr[j][g0])     # evaluation at (1, t) on the odd slice
        A.check(T.cones["M_cyc"].dual_ok(w), lab + ": functional valid on M_cyc")
        A.check(not T.cones["M_ab"].dual_ok(w), lab + ": functional must fail on M_ab")
        for d in range(1, 60, 2):
            v = T.power(i, d)
            A.check(all(v[j] == 0 for j in range(k) if j not in odd) and dot(w, v[1:]) == -1, lab + ": odd power pairing")
        kind, k0, thr = thresholds_general(T, i)
        A.check(kind == "ab" and k0 == 12, lab + ": tail kind %s cutoff %s" % (kind, k0))
        A.check([thr[s][0] for s in ("M_all", "M_ab", "C_all", "C_ab", "U_all")] == [4, 4, 4, 5, 4], lab + ": thresholds")
        A.check(thr["M_cyc"][1] == [1, 2, 3, 5, 7, 9, 11] and thr["C_cyc"][1] == list(range(1, 12)), lab + ": cyclic failures")
        out[lab] = {"functional": w, "cutoff": k0, "thresholds": {s: thr[s][0] for s in SYSTEMS},
                    "fails_below_cutoff": {s: thr[s][1] for s in SYSTEMS}}
    A.out["c2a5"] = out
    return "eps x V3: every odd power pairs to -1 against a functional valid on M_cyc; thresholds 4,4,4,5,4 in M_all,M_ab,C_all,C_ab,U_all"


# ------------------------------------------ benchmark criterion (original group)
class Rep:
    """A genuine character given by its multiplicities in label order."""

    def __init__(self, T, vec):
        self.T, self.vec = T, list(vec)
        C, G = T.R.C, T.G
        self.n = n = dot(vec, T.deg)
        self.vals = []
        for c in range(G.k):
            tot = C.zero
            for m, chi in zip(vec, T.irr):
                if m:
                    tot = C.add(tot, C.scale(chi[c], m))
            self.vals.append(tot)
        self.zcls, self.expo = [], {}
        for c in range(G.k):
            v = self.vals[c]
            if C.mul(v, C.conj(v)) == C.scale(C.one, n * n):
                a = [a for a in range(C.e) if C.scale(C.root(a), n) == v]
                assert len(a) == 1
                self.zcls.append(c)
                self.expo[c] = a[0]
        self.t = 1
        for c in self.zcls:
            self.t = lcm(self.t, C.e // gcd(C.e, self.expo[c]) if self.expo[c] else 1)
        self.Z = [g for g in range(G.n) if G.cls[g] in self.zcls]
        self._pw = [[1] + [0] * (T.k - 1)]

    def power(self, d):
        T = self.T
        while len(self._pw) <= d:
            cur, nxt = self._pw[-1], [0] * T.k
            for i, m in enumerate(self.vec):
                if m:
                    w = T.times(cur, i)
                    for j in range(T.k):
                        nxt[j] += m * w[j]
            self._pw.append(nxt)
        return self._pw[d]


def in_family(G, elems, fam):
    elems = list(elems)
    if fam == "cyc":
        return any(G.order[h] == len(elems) for h in elems)
    return all(G.mul[a][b] == G.mul[b][a] for a in elems for b in elems)


def benchmark_criterion(T, V, fam):
    """Section 3 of the benchmark: is P(V^d) eventually in the original-group
    cone M_fam (fam = cyc or ab)?  Returns (prediction, case)."""
    G, C = T.G, T.R.C
    n, Z = V.n, V.Z
    if len(Z) == G.n:
        kerw = [g for g in Z if V.vals[G.cls[g]] == C.scale(C.one, n)]
        return (V.t == 1 or in_family(G, range(G.n), fam) or (V.t == 2 and in_family(G, kerw, fam))), "scalar"
    if not in_family(G, Z, fam):
        return False, "Z outside the family"
    X = [c for c, g in enumerate(G.reps) if not in_family(G, G.closure(list(Z) + [g]), fam)]
    if not X:
        return True, "D = G"
    xv = [V.vals[c] for c in X]
    if V.t == 1:
        return all(v == xv[0] for v in xv), "t = 1"
    if all(not any(v) for v in xv):
        return True, "vanishes on X"
    if V.t > 2:
        return False, "t > 2"
    sq = [C.mul(v, v) for v in xv]
    if not all(s == sq[0] for s in sq) or not C.is_rational(sq[0]) or C.rational(sq[0]) <= 0:
        return False, "t = 2, square not a positive constant"
    signs = [1 if C.approx(v).real > 0 else -1 for v in xv]
    mus = []
    for i in range(1, T.k):
        chi = T.irr[i]
        if T.deg[i] != 1 or any(C.mul(chi[c], chi[c]) != C.one for c in range(G.k)):
            continue
        if any(chi[c] != C.root(V.expo[c]) for c in V.zcls):
            continue
        if in_family(G, [g for g in range(G.n) if chi[G.cls[g]] == C.one], fam):
            mus.append(tuple(C.rational(chi[c]) * s for c, s in zip(X, signs)))
    if not mus:
        return False, "t = 2, no admissible quadratic character"
    return solve_cone(mus, [1] * len(X))[0] == "in", "t = 2, quadratic cone"


def stage_criterion(A):
    total, cases, reps = 0, {}, 0
    for g in NINE + ["C2xA5", "GL2(3)"]:
        T = A.T(g)
        k = T.k
        tests = []
        for i in range(1, k):
            tests.append(list(unit(k, i)))
            tests.append([1 if j in (0, i) else 0 for j in range(k)])
        tests += [[1 if j in (i, i2) else 0 for j in range(k)] for i in range(1, k) for i2 in range(i + 1, k)]
        for vec in tests:
            V = Rep(T, vec)
            reps += 1
            # the universal theorem itself, on this (possibly reducible) representation
            A.check(all(T.cones["C_all"].member(V.power(d)[1:])[0] for d in range(46, 61)),
                    "%s %s: a high power left the full Hecke cone" % (g, vec))
            for fam in ("cyc", "ab"):
                pred, why = benchmark_criterion(T, V, fam)
                seen = all(T.cones["M_" + fam].member(V.power(d)[1:])[0] for d in range(46, 61))
                A.check(pred == seen, "%s %s %s: criterion %s, window %s (%s)" % (g, [T.labels[j] for j in range(k) if vec[j]], fam, pred, seen, why))
                total += 1
                cases[why] = cases.get(why, 0) + 1
    # the two reducible examples of the response in S5
    T = A.T("S5")
    V = Rep(T, [1, 1] + [0] * (T.k - 2))
    for d in range(1, 30):
        A.check(V.power(d) == [2 ** (d - 1), 2 ** (d - 1)] + [0] * (T.k - 2), "(1 + sgn)^d")
    s = T.idx("s")
    A.check(T.power(s, 2)[0] == 1 and T.power(s, 3) == T.power(s, 1), "sign has period two")
    # a nonlinear representation with nonabelian kernel: the S3 doublet inflated to GL2(3)
    T = A.T("GL2(3)")
    i = T.idx("2a")
    sd = T.scalar_data(i)
    Z = scalar_elements(T, sd)
    A.check(len(Z) == 8 and not in_family(T.G, Z, "ab") and zg_kind(T, i) == "all", "GL2(3): kernel Q8 of the inflated doublet")
    V = Rep(T, list(unit(T.k, i)))
    A.check(benchmark_criterion(T, V, "ab") == (False, "Z outside the family"), "GL2(3): abelian criterion")
    bad_ab = [d for d in range(1, 61) if not T.cones["M_ab"].member(T.power(i, d)[1:])[0]]
    A.check(bad_ab == list(range(1, 61)) and thresholds_general(T, i, ("M_all", "C_all"))[2]["C_all"][0] == 1,
            "GL2(3): the inflated doublet never enters M_ab but is in C_all from d = 1")
    # the benchmark's own nonlinear example: the S3 doublet inflated to A5 x S3 (kernel A5)
    T = A.T("A5xS3")
    A.check(fingerprint(T.G) == (360, 15, 1, 180, 63), "A5 x S3: fingerprint %s" % (fingerprint(T.G),))
    T.G.check_associative(small_generating_set(T.G))
    A.check(sorted(T.deg) == [1, 1, 2, 3, 3, 3, 3, 4, 4, 5, 5, 6, 6, 8, 10], "A5 x S3: degrees")
    i = T.idx("2")
    sd = T.scalar_data(i)
    Z = scalar_elements(T, sd)
    A.check(len(Z) == 60 and sd["t"] == 1 and not in_family(T.G, Z, "ab") and zg_kind(T, i) == "all",
            "A5 x S3: the scalar subgroup of the inflated doublet is its kernel A5")
    inflated = [j - 1 for j in sd["slices"][0] if j]
    A.check(sorted(T.deg[j + 1] for j in inflated) == [1, 2], "A5 x S3: the trivial scalar slice is {sign, doublet}")
    V = Rep(T, list(unit(T.k, i)))
    A.check(all(benchmark_criterion(T, V, fam) == (False, "Z outside the family") for fam in ("ab", "cyc")), "A5 x S3: criterion")
    in_slice = lambda c: any(c) and all(c[j] == 0 for j in range(T.k - 1) if j not in inflated)
    A.check(not any(in_slice(c) for c in T.cones["M_ab"].cols), "A5 x S3: the abelian cone must meet the trivial scalar slice in zero")
    A.check(any(in_slice(c) for c in T.cones["C_all"].cols), "A5 x S3: the full Hecke cone meets that slice")
    bad_ab = [d for d in range(1, 41) if not T.cones["M_ab"].member(T.power(i, d)[1:])[0]]
    A.check(bad_ab == list(range(1, 41)) and thresholds_general(T, i, ("M_all", "C_all"))[2]["C_all"][0] == 1,
            "A5 x S3: the inflated doublet never enters M_ab but is in C_all from d = 1")
    a5s3_subgroups = len(T.R.known)
    # representations with multiplicities on four small groups: they reach the rows of the
    # criterion that the eleven groups above never meet (t > 2 and the quadratic t = 2 rows)
    small_fp = {"C2xC2": (4, 4, 4, 1, 3), "C4xC2": (8, 8, 8, 1, 3), "D4": (8, 5, 2, 2, 5), "D6": (12, 6, 2, 3, 7)}
    small_total, small_reps, small_cases = 0, 0, {}
    for g, fp in small_fp.items():
        T = A.T(g)
        A.check(fingerprint(T.G) == fp, g + ": fingerprint %s" % (fingerprint(T.G),))
        T.G.check_associative(small_generating_set(T.G))
        k = T.k
        vecs = set()
        for i in range(1, k):
            for a in (1, 2):
                vecs.add(tuple(a if j == i else 0 for j in range(k)))
                vecs.add(tuple(1 if j == 0 else (a if j == i else 0) for j in range(k)))
            for i2 in range(1, k):
                if i2 != i:
                    for a, b in ((1, 1), (2, 1), (3, 1), (3, 2)):
                        vecs.add(tuple(a if j == i else (b if j == i2 else 0) for j in range(k)))
        for vec in sorted(vecs):
            V = Rep(T, list(vec))
            small_reps += 1
            A.check(all(T.cones["C_all"].member(V.power(d)[1:])[0] for d in range(46, 61)),
                    "%s %s: a high power left the full Hecke cone" % (g, vec))
            for fam in ("cyc", "ab"):
                pred, why = benchmark_criterion(T, V, fam)
                seen = all(T.cones["M_" + fam].member(V.power(d)[1:])[0] for d in range(46, 61))
                A.check(pred == seen, "%s %s %s: criterion %s, window %s (%s)" % (g, vec, fam, pred, seen, why))
                small_total += 1
                small_cases[why] = small_cases.get(why, 0) + 1
    rows = {"scalar", "Z outside the family", "D = G", "t = 1", "vanishes on X", "t > 2", "t = 2, square not a positive constant",
            "t = 2, no admissible quadratic character", "t = 2, quadratic cone"}
    A.check(set(cases) | set(small_cases) == rows, "criterion rows exercised: %s" % sorted(set(cases) | set(small_cases)))
    A.out["criterion"] = {"cases": total, "by_case": cases, "representations": reps,
                          "nonabelian_kernel_examples": {"GL2(3)": 8, "A5xS3": 60}, "A5xS3_subgroups": a5s3_subgroups,
                          "small_group_cases": small_total, "small_group_by_case": small_cases,
                          "small_group_representations": small_reps, "rows_exercised": len(set(cases) | set(small_cases))}
    return "%d + %d representations, all in C_all for 46 <= d <= 60; %d + %d family tests agree with the benchmark criterion, all %d of its rows exercised; A5 x S3 and GL2(3) doublets never enter M_ab" % (
        reps, small_reps, total, small_total, len(rows))


# ------------------------------------------------------ Dedekind consequences
def stage_dedekind(A):
    pairs = 0
    for g in ["A5", "S5", "2.A5", "PSL2(7)", "Q8", "SL2(3)", "Dic3", "S3"]:
        T = A.T(g)
        R, G = T.R, T.G
        perm = {m["H"]: m["co"] for m in T.mono if m["trivial"]}
        for H in R.subs:
            # rank: number of (H, H) double cosets equals <pi, pi>
            seen, dc = 0, 0
            for x in range(G.n):
                if not seen >> x & 1:
                    dc += 1
                    for a in H.elems:
                        ax = G.mul[a][x]
                        for b in H.elems:
                            seen |= 1 << G.mul[ax][b]
            A.check(dc == sum(c * c for c in perm[H.idx]), g + ": double cosets")
            for Jmask, Jidx in R.known.items():
                Jel = [x for x in range(G.n) if Jmask >> x & 1]
                join = Grp.mask(G.closure(H.elems + Jel))
                W = [p + r - s - u for p, r, s, u in zip(perm[R.known[H.mask & Jmask]], perm[R.known[join]], perm[H.idx], perm[Jidx])]
                A.check(W[0] == 0 and min(W) >= 0, g + ": compositum character")
                pairs += 1
    A.out["dedekind"] = {"subgroup_pairs": pairs}
    return "compositum character genuine and orthogonal to 1 on %d subgroup pairs; rank identity checked" % pairs


# --------------------------------------------- obstruction theorem, wider sweep
def stage_sweep(A):
    out = {}
    extra_fp = {"GL2(3)": (48, 8, 2, 24, 13), "SL2(8)": (504, 9, 1, 504, 63), "PSL2(11)": (660, 8, 1, 660, 55)}
    for g in NINE + EXTRA:
        T = A.T(g)
        L, k = T.labels, T.k
        if g in extra_fp:
            A.check(fingerprint(T.G) == extra_fp[g], g + ": fingerprint")
            T.G.check_associative(small_generating_set(T.G))
        if g in NINE:
            res = A.res(g)
            fails_of = lambda i, s: res[L[i]]["fails"][s]
            dmax = 14
        else:
            cache, dmax = {}, 2
            for i in range(1, k):
                if T.deg[i] > 1:
                    kind, k0, thr = thresholds_general(T, i, ("M_all", "C_all"))
                    cache[i] = {s: thr[s][1] for s in thr}
                    A.check(all(thr[s][0] is not None for s in thr), g + ": tail reaches the full cones")
                    dmax = max(dmax, k0)
                else:
                    cache[i] = {"M_all": [], "C_all": []}        # powers of a linear character are linear or trivial
            fails_of = lambda i, s: cache[i][s]
        mono, quasi, cent = axes_of(T)
        rec = {"order": T.G.n, "quasi_monomial": len(quasi), "deleted_permutation_axes": [L[i] for i in sorted(cent)]}
        for base in ("M_all", "C_all"):
            cone = T.cones[base]
            exc = exceptional_powers(T, fails_of, base)
            before = missing_axes(T, cone.cols)
            after = missing_axes(T, list(cone.cols) + list(exc.values()))
            A.check(bool(before) == bool(after), "%s %s: theorem violated" % (g, base))
            if before:
                dmin = min(T.deg[i] for i in before)
                A.check(all(i in after for i in before if T.deg[i] == dmin), "%s %s: least-degree axis" % (g, base))
            rec[base] = {"missing_before": [L[i] for i in before], "missing_after": [L[i] for i in after],
                         "exceptional_powers": len(exc)}
        A.check(set(i for i in range(1, k) if L[i] in rec["C_all"]["missing_before"]) == set(range(1, k)) - quasi, g + ": C_all axes")
        A.check(set(i for i in range(1, k) if L[i] in rec["M_all"]["missing_before"]) == set(range(1, k)) - quasi - cent, g + ": M_all axes")
        rec["single_axis_powers"] = lemma_checks(A, T, min(dmax, 14))
        out[g] = rec
    A.out["sweep"] = out
    proper = [g for g in out if out[g]["M_all"]["missing_before"]]
    return "13 groups (orders up to 660): in all %d with a proper centred cone the pure powers leave it proper; parts A, B, C hold on every single-axis power" % len(proper)


# ------------------------------------------------------------------- Gate C
def stage_gatec(A):
    resp = A.text("response")
    rows = _table_after(resp.split("\n"), "| Proved claim | ABC | Axiom D | ERH | Artin | Dedekind | Geometric interface |")
    A.check(len(rows) == 7 and all(len(r) == 7 for r in rows), "response ledger shape")
    A.check(all(r[1] in ("No arrow proved", "No new height bound") for r in rows), "ABC column claims an arrow")
    A.check(all(r[2] == "No supplied definition" for r in rows), "Axiom D column claims an arrow")
    A.check(all(r[3] in ("No zero-location arrow", "No arrow proved", "No implication") for r in rows), "ERH column claims an arrow")
    for frag in ("It does not remove the original irreducible", "It does not prove the original \\(d=1\\) compositum quotient entire",
                 "Entire continuation supplies no such zero-location conclusion", "their sharpness witnesses are not realized Artin poles"):
        A.check(frag in resp, "disclaimer missing: " + frag)
    A.out["gate_c"] = {"ledger_rows": [r[0] for r in rows], "abc": sorted({r[1] for r in rows}),
                       "axiom_d": sorted({r[2] for r in rows}), "erh": sorted({r[3] for r in rows})}
    return "response ledger: 7 rows x 6 anchors; ABC, Axiom D and ERH columns claim no arrow; d = 1 disclaimers present"


# ---------------------------------------------------------- mutation controls
def w19_mismatches(A, w19):
    bad = []
    for g in BIG5:
        labs = A.T(g).labels[1:]
        for l, vals in w19[g]:
            if vals != [A.mine[g][s][labs.index(l)] for s in W19_SYSTEMS]:
                bad.append((g, l))
    return bad


def benchmark_mismatches(A, bm):
    return [(g, s) for g in NINE for s in SYSTEMS if bm[g][s] != A.mine[g][s]]


def stage_mutations(A):
    """Each control corrupts one input or certificate; the corresponding check must reject it."""
    rejected = []

    def control(name, fn):
        try:
            ok = bool(fn())
        except (AssertionError, Fail):
            ok = True
        A.check(ok, "corruption accepted: " + name)
        rejected.append(name)

    A.check(not w19_mismatches(A, A.w19) and not benchmark_mismatches(A, A.bm), "clean tables must match")
    resp, bench = A.text("response"), A.text("benchmark")

    def byte_flip():
        data = bytearray(A.pin("response"))
        data[1000] ^= 1
        return not pin_ok(bytes(data), PINS["response"][1], PINS["response"][2])
    control("one flipped bit in the response fails the SHA-256 pin", byte_flip)

    def w19_digit():
        old = "| \\(A_5\\) | \\(3_a\\) | 4 | 4 | 4 | 4 | 6 | 6 |"
        assert old in resp
        return w19_mismatches(A, parse_w19_thresholds(resp.replace(old, old[:-4] + " 5 |"))) == [("A5", "3a")]
    control("one changed digit in the response table is located", w19_digit)

    def bm_cell():
        old = "| \\(A_5\\) | \\(3a,3b,4,5\\) | 4,4,1,1 |"
        assert old in bench
        return benchmark_mismatches(A, parse_benchmark_thresholds(bench.replace(old, old.replace("4,4,1,1", "4,4,2,1")))) == [("A5", "M_all")]
    control("the Hecke value 4,4,2,1 written into the projected A5 cell is located", bm_cell)

    T5 = A.T("A5")
    e4 = unit(4, T5.idx("4") - 1)
    control("the two cone conventions are told apart (A5, chi_4 at d = 1)",
            lambda: T5.cones["M_all"].member(e4)[0] and not T5.cones["C_all"].member(e4)[0])

    B = A.T("2.A5")
    a = B.idx("2a")
    v11 = B.power(a, 11)[1:]
    w = (-1, -1, 1, -1, 0, -1, 1, 2)
    cols = B.cones["M_all"].cols
    assert check_out(cols, v11, w)
    control("a reversed Farkas functional is rejected", lambda: not check_out(cols, v11, tuple(-x for x in w)))
    control("a Farkas functional with one entry changed is rejected",
            lambda: not check_out(cols, v11, (-1, -1, 1, -1, 0, -1, 1, 1)))
    control("threshold 11 instead of 12 for the spin doublet is rejected",
            lambda: not B.cones["C_all"].member(v11)[0])

    def scaled_primal():
        i = T5.idx("3a")
        b = T5.power(i, 4)[1:]
        cone = T5.cones["C_all"]
        ok, sol = cone.member(b)
        assert ok and check_in(cone.cols, b, sol)
        j = next(iter(sol))
        bad = dict(sol)
        bad[j] = bad[j] * 2
        return not check_in(cone.cols, b, bad)
    control("a rescaled decomposition coefficient is rejected", scaled_primal)

    def character_value():
        R = T5.R
        chi = [tuple(x) for x in T5.irr[T5.idx("3a")]]
        assert R.ip_exact(chi, chi) == 1
        bad = list(chi)
        c = 1 if R.G.cls[R.G.id] != 1 else 2
        bad[c] = tuple(x + (1 if t == 0 else 0) for t, x in enumerate(bad[c]))
        try:
            return R.ip_exact(bad, bad) != 1
        except AssertionError:
            return True
    control("one altered character value breaks orthonormality", character_value)

    def cayley():
        el = [M for M in itertools.product(range(2), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 2]
        x0, y0, y1 = el[1], el[2], el[3]

        def bad_mul(p, q):
            if p == x0 and q == y0:
                return gl2_2_mul(x0, y1)
            if p == x0 and q == y1:
                return gl2_2_mul(x0, y0)
            return gl2_2_mul(p, q)
        Grp("corrupt", el, bad_mul)
        return False
    control("two swapped products in a Cayley table are rejected", cayley)

    T6, S5 = A.T("A6"), A.T("S5")
    control("an order vector with a negative trivial coordinate is rejected",
            lambda: not pole_witness_ok(T6, (-5, 0, 0, 0, 0, 0, 1), 5))
    control("the response's S5 pole witness read in the benchmark's order is rejected",
            lambda: not pole_witness_ok(S5, POLE_W19["S5"], 3))
    control("the response's S5 pure-power witness read in the benchmark's order is rejected",
            lambda: not S5.cones["M_all"].dual_ok(PURE_W19["S5"]))

    def tail_minimal():
        sd, tails = tail_cutoffs(B, a)
        q, z, n = B.G.n, sd["z"], sd["n"]
        for x in tails:
            kk = x["K"] - 1
            E = q * sum(y * y for y in B.power(a, kk)) - z * n ** (2 * kk)
            if q * E <= x["delta2"] * z * z * n ** (2 * kk):
                return False
        return True
    control("the tail inequality fails one step before each cutoff", tail_minimal)

    control("a shortened ramification filtration changes the Swan sum",
            lambda: swan([2], 2, lambda gi: 0, 8) != swan([2, 2], 2, lambda gi: 0, 8))

    def off_by_one_line():
        src = {n.split("/")[-1]: b for n, b in archive_members(A.pin("archive")).items()}["ArtinHolomorphy.lean"]
        return "def ArtinConjecture" not in src.decode("utf-8").split("\n")[42]
    control("a line citation shifted by one misses the declaration", off_by_one_line)

    def record_shift():
        # the stage "records" has already found every fragment in this file
        rel = "attacks/wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md"
        text = (ROOT / rel).read_text(encoding="utf-8")
        src = text.split("\n")
        here = {min(i + 1 for i, l in enumerate(src) if frag in l): frag for frag in RECORDS[rel][2].values()}
        return record_lines_ok(text, here) and not record_lines_ok(text, {no + 1: frag for no, frag in here.items()})
    control("quoted record lines shifted by one are rejected", record_shift)

    A.out["mutations"] = rejected
    return "%d corruption controls rejected" % len(rejected)


# --------------------------------------------------------------------- main
STAGES = [("custody", stage_custody), ("records", stage_records), ("groups", stage_groups),
          ("thresholds", stage_thresholds), ("counts", stage_counts),
          ("spin", stage_spin), ("a6", stage_a6), ("poles", stage_poles), ("realaxis", stage_realaxis),
          ("pure", stage_pure), ("augmented", stage_augmented), ("local", stage_local), ("bounds", stage_bounds),
          ("c2a5", stage_c2a5), ("criterion", stage_criterion), ("dedekind", stage_dedekind), ("sweep", stage_sweep),
          ("gatec", stage_gatec), ("mutations", stage_mutations)]
NEEDS = {"thresholds": ["custody"], "counts": ["custody", "thresholds"], "poles": ["custody"], "pure": ["custody"],
         "local": ["custody", "thresholds"], "mutations": ["custody", "records", "thresholds"]}


def main(argv=None):
    ap = argparse.ArgumentParser(description="Independent exact verifier for the audit of W19-6P1.")
    ap.add_argument("--selftest", action="store_true", help="run every stage, including the corruption controls (default)")
    ap.add_argument("--stage", action="append", default=[], help="run only this stage (repeatable); prerequisites are added")
    ap.add_argument("--list", action="store_true", help="list the stages")
    ap.add_argument("--details", action="store_true", help="print the boundary certificates")
    ap.add_argument("--json", action="store_true", help="print the computed tables as JSON on standard output")
    args = ap.parse_args(argv)
    names = [n for n, _ in STAGES]
    if args.list:
        print("\n".join(names))
        return 0
    want = set(names)
    if args.stage and not args.selftest:
        unknown = [s for s in args.stage if s not in names]
        if unknown:
            ap.error("unknown stage: " + ", ".join(unknown))
        want = set(args.stage)
        for s in list(want):
            want.update(NEEDS.get(s, []))
    A = Audit(details=args.details, stream=sys.stderr if args.json else sys.stdout)
    t00 = time.time()
    done = 0
    for name, fn in STAGES:
        if name not in want:
            continue
        t0 = time.time()
        before = A.nchecks
        try:
            summary = fn(A)
        except (Fail, AssertionError) as exc:
            A.say("[FAIL] %-10s %s" % (name, exc if str(exc) else repr(exc)))
            A.say("FAIL after %d checks" % A.nchecks)
            return 1
        A.say("[PASS] %-10s %s (%d checks, %.1f s)" % (name, summary, A.nchecks - before, time.time() - t0))
        done += 1
    A.out["summary"] = {"stages": done, "checks": A.nchecks, "mutation_controls": len(A.out.get("mutations", []))}
    A.say("%s PASS: %d stages, %d checks, %d corruption controls rejected (%.1f s)" % (
        "SELFTEST" if want == set(names) else "PARTIAL", done, A.nchecks, len(A.out.get("mutations", [])), time.time() - t00))
    if args.json:
        json.dump(A.out, sys.stdout, indent=1, sort_keys=True, default=str)
        sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
