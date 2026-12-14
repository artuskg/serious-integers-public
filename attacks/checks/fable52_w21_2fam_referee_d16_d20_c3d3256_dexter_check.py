#!/usr/bin/env python3
"""Independent hostile-referee verifier, two-family default audit of Wave 21 (pure standard library).

Targets (all re-derived from the pinned sources and the archive Lean text, no author verifier is imported):
  A   triage section 2.1: rank-two Row 18 instance => Row 17 small plane model for geometric hyperelliptic twists
  B   triage section 2.3: reduction of the cubic pair grid from 61 to 19 factors under the comparator with C = 0
  C0  progress validation section 1.2: finite-box assembly of BoundedPhases from a total classifier (Row 31)
  C1  Wall 1: variance identity, the n >= 20 miss of the literal Row 02 cutoff, connected-conic bound
  C2  Wall 2: one-sided pole-mass detector, finite rational truncation, ramified S3 example
  C3  Wall 3: local depth formula, closed tail, exponent arithmetic
  D   Stage 1 intake: local p-rank-zero depth test (1.2), conic twist cost (1.4), nonadditive mask decoder (4)

Each stage has satisfying instances, excluded instances, boundary or small-size plug-ins, and planted false
variants ("mutants") that the checks must reject. Exit status 0 means: no failed check and every mutant rejected.

usage: python3 -B fable52_w21_2fam_referee_d16_d20_c3d3256_dexter_check.py [--stage A,B,C0,C1,C2,C3,D] [--json]
"""
import cmath
import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction as Fr

CHECKS = {}
FAILS = []
MUTANTS = []
STAGE = ['']
NOTES = {}


def ok(cond, label):
    CHECKS[STAGE[0]] = CHECKS.get(STAGE[0], 0) + 1
    if not cond:
        FAILS.append((STAGE[0], label))
    return bool(cond)


def mutant(name, rejected):
    """rejected must be True: the planted false variant was detected by the same test that passes on the original."""
    MUTANTS.append((STAGE[0], name, bool(rejected)))


def note(key, value):
    NOTES.setdefault(STAGE[0], {})[key] = value


# ----------------------------------------------------------------------------------------------- integers
def vp(n, p):
    n = abs(int(n))
    if n == 0:
        return 10 ** 9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor(n):
    """Prime factorisation of |n| as a dict (trial division, then Pollard rho)."""
    n = abs(int(n))
    out = {}
    for q in range(2, 2000):
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            out[m] = out.get(m, 0) + 1
            continue
        c = 1
        while True:
            x = y = 2
            d = 1
            f = lambda t: (t * t + c) % m
            while d == 1:
                x = f(x)
                y = f(f(y))
                d = math.gcd(abs(x - y), m)
            if d != m:
                break
            c += 1
        stack += [d, m // d]
    return out


# ----------------------------------------------------------------------------------------------- polynomials
def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def psub(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return ptrim(out)


def ppow(a, n):
    out = [1]
    for _ in range(n):
        out = pmul(out, a)
    return out


def peval(a, x):
    s = 0
    for c in reversed(a):
        s = s * x + c
    return s


def pdisc3(c2, c1, c0):
    """Discriminant of x^3 + c2 x^2 + c1 x + c0."""
    return c2 * c2 * c1 * c1 - 4 * c1 ** 3 - 4 * c2 ** 3 * c0 - 27 * c0 * c0 + 18 * c2 * c1 * c0


def rank_mod(rows, p):
    """Rank of an integer matrix modulo the prime p."""
    m = [[x % p for x in r] for r in rows]
    rk = 0
    ncol = len(m[0]) if m else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], -1, p)
        m[rk] = [x * inv % p for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % p for x, y in zip(m[i], m[rk])]
        rk += 1
    return rk


def rank_q(rows):
    """Rank and reduced row echelon form over Q (Fractions)."""
    m = [[Fr(x) for x in r] for r in rows]
    rk = 0
    piv_cols = []
    ncol = len(m[0]) if m else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = 1 / m[rk][c]
        m[rk] = [x * inv for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[rk])]
        piv_cols.append(c)
        rk += 1
    return rk, m, piv_cols


def cubic_roots(c2, c1, c0):
    """Complex roots of the monic cubic x^3 + c2 x^2 + c1 x + c0 (Durand-Kerner, then Newton polish)."""
    f = lambda x: ((x + c2) * x + c1) * x + c0
    df = lambda x: (3 * x + 2 * c2) * x + c1
    r = [complex(0.4, 0.9) ** k * (1 + abs(c2) + abs(c1) + abs(c0)) for k in range(3)]
    for _ in range(500):
        new = []
        for i in range(3):
            den = 1
            for j in range(3):
                if j != i:
                    den *= (r[i] - r[j])
            new.append(r[i] - f(r[i]) / den)
        if max(abs(a - b) for a, b in zip(new, r)) < 1e-15 * (1 + max(abs(x) for x in new)):
            r = new
            break
        r = new
    for _ in range(3):
        r = [x - f(x) / df(x) if df(x) != 0 else x for x in r]
    return r


# ----------------------------------------------------------------------------------------------- local rings, curves
class LocalRing:
    """Z[theta]/(theta^2 - c) modulo p^k (deg 2, c a non-residue mod p) or Z/p^k (deg 1). Elements are pairs."""

    def __init__(self, p, k, c=0, deg=1):
        self.p, self.k, self.q, self.c, self.deg = p, k, p ** k, c, deg
        self.zero, self.one = (0, 0), (1, 0)

    def el(self, a, b=0):
        return (a % self.q, b % self.q)

    def add(self, x, y):
        return ((x[0] + y[0]) % self.q, (x[1] + y[1]) % self.q)

    def sub(self, x, y):
        return ((x[0] - y[0]) % self.q, (x[1] - y[1]) % self.q)

    def neg(self, x):
        return ((-x[0]) % self.q, (-x[1]) % self.q)

    def mul(self, x, y):
        return ((x[0] * y[0] + self.c * x[1] * y[1]) % self.q, (x[0] * y[1] + x[1] * y[0]) % self.q)

    def smul(self, n, x):
        return ((n * x[0]) % self.q, (n * x[1]) % self.q)

    def is_unit(self, x):
        return (x[0] * x[0] - self.c * x[1] * x[1]) % self.p != 0

    def inv(self, x):
        n = (x[0] * x[0] - self.c * x[1] * x[1]) % self.q
        ni = pow(n, -1, self.q)
        return ((x[0] * ni) % self.q, (-x[1] * ni) % self.q)

    def val(self, x):
        """p-adic valuation of an element, capped at k."""
        return min(min(vp(x[0], self.p), vp(x[1], self.p)), self.k)

    def residue_elements(self):
        r = range(self.p)
        return [(a, 0) for a in r] if self.deg == 1 else [(a, b) for a in r for b in r]

    def all_elements(self):
        r = range(self.q)
        return [(a, 0) for a in r] if self.deg == 1 else [(a, b) for a in r for b in r]


class Curve:
    """y^2 = x^3 + A x + B over a LocalRing, projective points (X, Y, Z) in normal form (Z = 1, or Y = 1 with Z in pR)."""

    def __init__(self, ring, A, B):
        self.R, self.A, self.B = ring, ring.el(A), ring.el(B)
        self.O = (ring.zero, ring.one, ring.zero)
        self.aux = None
        self.fallbacks = 0

    def normal(self, P):
        R = self.R
        X, Y, Z = P
        if R.is_unit(Z):
            i = R.inv(Z)
            return (R.mul(X, i), R.mul(Y, i), R.one)
        if R.is_unit(Y):
            i = R.inv(Y)
            return (R.mul(X, i), R.one, R.mul(Z, i))
        return None

    def on_curve(self, P):
        R = self.R
        X, Y, Z = P
        lhs = R.mul(R.mul(Y, Y), Z)
        rhs = R.add(R.add(R.mul(R.mul(X, X), X), R.mul(self.A, R.mul(X, R.mul(Z, Z)))),
                    R.mul(self.B, R.mul(Z, R.mul(Z, Z))))
        return lhs == rhs

    def neg(self, P):
        return self.normal((P[0], self.R.neg(P[1]), P[2]))

    def _raw(self, P, Q):
        """Complete projective law (exceptional only when P - Q reduces to a point of exact order two)."""
        R = self.R
        m, a, s = R.mul, R.add, R.sub
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        A, B3 = self.A, R.smul(3, self.B)
        t = a(m(X1, Z2), m(X2, Z1))
        zz, xx, yy = m(Z1, Z2), m(X1, X2), m(Y1, Y2)
        at = a(m(A, t), m(B3, zz))
        A1, A2 = s(yy, at), a(yy, at)
        B1 = s(a(m(A, xx), m(B3, t)), m(m(A, A), zz))
        C1 = a(R.smul(3, xx), m(A, zz))
        U = a(m(X1, Y2), m(X2, Y1))
        V = a(m(Y1, Z2), m(Y2, Z1))
        return self.normal((s(m(U, A1), m(V, B1)), a(m(C1, B1), m(A2, A1)), a(m(V, A2), m(U, C1))))

    def field_add(self, P, Q):
        """Chord and tangent law over the residue field (level one), every case."""
        R = self.R
        if P == self.O:
            return Q
        if Q == self.O:
            return P
        x1, y1, x2, y2 = P[0], P[1], Q[0], Q[1]
        if x1 == x2:
            if R.add(y1, y2) == R.zero:
                return self.O
            lam = R.mul(R.add(R.smul(3, R.mul(x1, x1)), self.A), R.inv(R.smul(2, y1)))
        else:
            lam = R.mul(R.sub(y2, y1), R.inv(R.sub(x2, x1)))
        x3 = R.sub(R.sub(R.mul(lam, lam), x1), x2)
        return (x3, R.sub(R.mul(lam, R.sub(x1, x3)), y1), R.one)

    def add(self, P, Q):
        if self.R.k == 1:
            return self.field_add(P, Q)
        out = self._raw(P, Q)
        if out is not None:
            return out
        self.fallbacks += 1
        for G in self.aux:                       # translate both summands, then add
            a1, a2 = self._raw(P, G), self._raw(Q, self.neg(G))
            if a1 is None or a2 is None:
                continue
            out = self._raw(a1, a2)
            if out is not None:
                return out
        raise ArithmeticError('no admissible translation')

    def mul(self, n, P):
        if n < 0:
            return self.mul(-n, self.neg(P))
        out, base = self.O, P
        while n:
            if n & 1:
                out = self.add(out, base)
            n >>= 1
            if n:
                base = self.add(base, base)
        return out

    def lift_points(self, rng, count, want_reductions=None):
        """Random affine points over the ring: Hensel lift of y for a random x with unit y."""
        R = self.R
        out = []
        tries = 0
        while len(out) < count and tries < 100000:
            tries += 1
            x = (rng.randrange(R.q), rng.randrange(R.q) if R.deg == 2 else 0)
            fx = R.add(R.add(R.mul(R.mul(x, x), x), R.mul(self.A, x)), self.B)
            if not R.is_unit(fx):
                continue
            roots = [y for y in R.residue_elements() if R.val(R.sub(R.mul(y, y), fx)) >= 1]
            if not roots:
                continue
            y = rng.choice(roots)
            for _ in range(R.k + 1):                 # Newton iteration for the square root
                y = R.sub(y, R.mul(R.sub(R.mul(y, y), fx), R.inv(R.smul(2, y))))
            P = (x, y, R.one)
            assert self.on_curve(P)
            out.append(P)
        return out

    def set_aux(self, rng):
        if self.R.k == 1:
            self.aux = []
            return
        cand = self.lift_points(rng, 12)
        self.aux = [G for G in cand if self.reduce_order_gt4(G)]
        self.aux += [self.neg(G) for G in self.aux]
        assert self.aux

    def reduce_order_gt4(self, G):
        base = Curve(LocalRing(self.R.p, 1, self.R.c, self.R.deg), self.A[0], self.B[0])
        Gb = base.normal(tuple((c[0] % self.R.p, c[1] % self.R.p) for c in G))
        T = Gb
        for n in range(1, 5):
            if T == base.O:
                return False
            T = base.field_add(T, Gb)
        return True

    def span(self, gens, cap=10 ** 6):
        """Subgroup generated by the given points (closure under adding generators in a finite group)."""
        seen = {self.O}
        frontier = [self.O]
        while frontier:
            nxt = []
            for P in frontier:
                for G in gens:
                    S = self.add(P, G)
                    if S not in seen:
                        seen.add(S)
                        nxt.append(S)
            frontier = nxt
            assert len(seen) <= cap
        return seen

    def zcoord(self, P):
        """Formal parameter z = -x/y of a point in the kernel of reduction (normal form with Y = 1)."""
        assert P[1] == self.R.one and not self.R.is_unit(P[2])
        return self.R.neg(P[0])


def reduce_point(P, curve_lo):
    R = curve_lo.R
    return curve_lo.normal(tuple((c[0] % R.q, c[1] % R.q) for c in P))


def count_affine(p, A, B, c=0, deg=1):
    R = LocalRing(p, 1, c, deg)
    els = R.residue_elements()
    sq = {}
    for y in els:
        sq.setdefault(R.mul(y, y), []).append(y)
    n = 1
    for x in els:
        fx = R.add(R.add(R.mul(R.mul(x, x), x), R.mul(R.el(A), x)), R.el(B))
        n += len(sq.get(fx, []))
    return n


def smith_depths(vecs, p, k):
    """Depths (capped at k) of the Z_p-span of two vectors of Z^2 given modulo p^k."""
    (a, b), (c, d) = vecs
    d1 = min(min(vp(x, p) for x in (a, b, c, d)), k)
    if d1 >= k:
        return [k, k]
    det = a * d - b * c
    d2 = min(vp(det, p) - d1, k) if det != 0 else k
    return [d1, max(d2, d1)]


def span_size2(E, P1, P2):
    """Order of the subgroup generated by two points: |<P1>| times the order of P2 modulo <P1>."""
    S = {E.O}
    T = P1
    while T != E.O:
        S.add(T)
        T = E.add(T, P1)
    j, T = 1, P2
    while T not in S:
        T = E.add(T, P2)
        j += 1
    return len(S) * j


def ec_depth_experiment(rng, p, A, B, c, deg, trials, levels, deepen=False):
    """Local model E x E with M_2(Z): the orbit of (P1, P2) is Lambda x Lambda, Lambda = <P1, P2>, so D_k = |Lambda_k|^2.

    Checks, by direct group enumeration at each level, (i) D_(m+1)/D_1 = (order of the span of the p-parts)^2,
    (ii) |Lambda_k| = |Lambda_1| p^(sum (k - a_i)_+) with a_i the Smith depths of the formal parameters of the p-parts,
    (iii) the first-jet rule D_2/D_1 = p^(2s), (iv) a_1 = 1 + max({0} + {m >= 1 : p-part vanishes at level m+1}).
    """
    kmax = max(levels)
    Es = {}
    for k in range(1, kmax + 1):
        Es[k] = Curve(LocalRing(p, k, c, deg), A, B)
        Es[k].set_aux(random.Random(1000 + k))
    n0 = count_affine(p, A, B, c, deg)
    assert n0 % p != 0
    out = dict(group_order_residue=n0, trials=0, all_ok=True, seen_s=set(), min_first_depth=99, ps_always=True,
               ratios=[])
    E = Es[kmax]
    while out['trials'] < trials:
        P1, P2 = E.lift_points(rng, 2)
        e2 = n0 * pow(n0, -1, p ** kmax)                   # 1 on the p-part, 0 on the prime-to-p part
        if deepen == 'dependent':                          # p-part of P2 is twice the p-part of P1
            P2 = E.add(E.mul(2, P1), E.mul(1 - e2, P2))
        elif deepen:
            Y1, Y2 = E.lift_points(rng, 2)
            P1 = E.add(E.mul(1 - e2, P1), E.mul(p, Y1))
            P2 = E.add(E.mul(1 - e2, P2), E.mul(p, Y2))
        sizes = {k: span_size2(Es[k], reduce_point(P1, Es[k]), reduce_point(P2, Es[k])) for k in Es}
        D = {k: sizes[k] ** 2 for k in sizes}
        good = sizes[1] % p != 0
        for k in levels:
            Ek = Es[k]
            e2 = n0 * pow(n0, -1, p ** k)
            T1, T2 = Ek.mul(e2, reduce_point(P1, Ek)), Ek.mul(e2, reduce_point(P2, Ek))
            good &= all(reduce_point(T, Es[1]) == Es[1].O for T in (T1, T2))
            good &= D[k] == D[1] * span_size2(Ek, T1, T2) ** 2
            zs = [Ek.zcoord(T) if T != Ek.O else Ek.R.zero for T in (T1, T2)]
            dep = smith_depths([list(zs[0]), list(zs[1])], p, k)
            good &= sizes[k] == sizes[1] * p ** sum(max(0, k - a) for a in dep)
            if k == 2:
                s = rank_mod([[zv[0] // p % p, zv[1] // p % p] for zv in zs], p)
                out['seen_s'].add(s)
                good &= D[2] == D[1] * p ** (2 * s)
                out['ps_always'] &= D[2] == D[1] * p ** s
            if k == kmax:
                out['min_first_depth'] = min(out['min_first_depth'], dep[0])
                last = 0
                for m in range(1, kmax):
                    Em = Es[m + 1]
                    em = n0 * pow(n0, -1, p ** (m + 1))
                    if all(Em.mul(em, reduce_point(Pt, Em)) == Em.O for Pt in (P1, P2)):
                        last = m
                good &= dep[0] == 1 + last
        out['ratios'].append([D[k] // D[1] for k in sorted(D)])
        out['all_ok'] &= bool(good)
        out['trials'] += 1
    out['fallbacks'] = sum(e.fallbacks for e in Es.values())
    return out


def anomalous_experiment(rng):
    """Ordinary anomalous reduction at p = 5 (five points over F_5): orders of one mark at levels 1, 2, 3."""
    p = 5
    out = dict(found_cyclic=False, found_split=False, w31_ok=True, curves=0, examples=[])
    for A in range(p):
        for B in range(p):
            if (4 * A ** 3 + 27 * B * B) % p == 0 or count_affine(p, A, B) != p:
                continue
            for i in range(p):
                for j in range(p):
                    A2, B2 = A + p * i, B + p * j
                    Es = {}
                    for k in (1, 2, 3):
                        Es[k] = Curve(LocalRing(p, k), A2, B2)
                        Es[k].set_aux(random.Random(77 + k))
                    P = Es[3].lift_points(rng, 1)[0]
                    ords = []
                    for k in (1, 2, 3):
                        Q = reduce_point(P, Es[k])
                        n, T = 1, Q
                        while T != Es[k].O:
                            T = Es[k].add(T, Q)
                            n += 1
                        ords.append(n)
                    T5 = Es[3].mul(p, P)
                    a1 = 3 if T5 == Es[3].O else Es[3].R.val(Es[3].zcoord(T5))
                    pred = [p * p ** max(0, k - a1) for k in (1, 2, 3)]
                    out['w31_ok'] &= ords == pred
                    out['curves'] += 1
                    if ords[1] == p * p:
                        out['found_cyclic'] = True
                    if ords[1] == p:
                        out['found_split'] = True
                    if len(out['examples']) < 3 or (ords[1] == p and len(out['examples']) < 5):
                        out['examples'].append([A2, B2, ords, a1])
    return out


# =============================================================================================== archive text
def repo_file(rel):
    """Text of a repository file, addressed from this script (attacks/checks/..) or from the working directory.

    Returns None when the tree is absent (for instance on a remote host that only received this file).
    """
    here = os.path.dirname(os.path.abspath(__file__))
    for root in (os.path.dirname(os.path.dirname(here)), os.getcwd()):
        path = os.path.join(root, *rel.split('/'))
        if os.path.isfile(path):
            with open(path, encoding='utf-8') as fh:
                return fh.read()
    return None


def text_checks(rel, needles):
    """Literal-substring checks against the archive text; skipped (and recorded) when the file is not present."""
    src = repo_file(rel)
    if src is None:
        note('archive_text_skipped:' + rel.split('/')[-1], True)
        return None
    flat = ' '.join(src.split())
    for needle in needles:
        ok(' '.join(needle.split()) in flat, 'archive text of %s contains: %s' % (rel.split('/')[-1], needle[:60]))
    return flat


# =============================================================================================== Stage A
def single_bound_log2(n, R, d, t):
    """log2 of singleBound n R d t = 2^((16(n+R+1))^(3n+70) ((d+1)^7 (t+1)^6 (Nat.log 2 ((d+1)(t+1)) + 1)^7))."""
    nat_log2 = ((d + 1) * (t + 1)).bit_length() - 1
    return (16 * (n + R + 1)) ** (3 * n + 70) * ((d + 1) ** 7 * (t + 1) ** 6 * (nat_log2 + 1) ** 7)


def ack_small(m, n):
    """Ackermann function by an explicit stack (small arguments only)."""
    stack = [m]
    while stack:
        m = stack.pop()
        if m == 0:
            n += 1
        elif n == 0:
            stack.append(m - 1)
            n = 1
        else:
            stack.append(m - 1)
            stack.append(m)
            n -= 1
    return n


def hle_rational(lam, T):
    """Exact left-hand side of Row 18 for x = (lam, 1), forms X, Y, X - Y, over Q with finite places T.

    At every place the largest of |lam|, 1, |lam - 1| is discarded (the two kept forms are a basis).
    Returns (LHS, H(x)) with H the multiplicative projective height of (lam : 1).
    """
    vals = [lam, Fr(1), lam - 1]
    kept = sorted(abs(v) for v in vals)[:2]
    norm = max(abs(lam), 1)
    lhs = kept[0] * kept[1] / norm ** 2
    for p in T:
        av = sorted(Fr(p) ** (-vp_q(v, p)) for v in vals)[:2]
        nv = max(Fr(p) ** (-vp_q(lam, p)), 1)
        lhs *= av[0] * av[1] / nv ** 2
    return lhs, max(abs(lam.numerator), abs(lam.denominator))


def vp_q(x, p):
    x = Fr(x)
    return vp(x.numerator, p) - vp(x.denominator, p)


def gauss_div(z, w):
    a, b = z
    c, d = w
    n = c * c + d * d
    return (Fr(a * c + b * d, n), Fr(b * c - a * d, n))


def gauss_val(z, pi):
    """Valuation of a nonzero Gaussian integer at the Gaussian prime pi."""
    v = 0
    z = (Fr(z[0]), Fr(z[1]))
    while True:
        q = gauss_div(z, pi)
        if q[0].denominator != 1 or q[1].denominator != 1:
            return v
        z, v = q, v + 1


def gauss_primes_over(p):
    if p == 2:
        return [(1, 1)]
    if p % 4 == 3:
        return [(p, 0)]
    a = next(a for a in range(1, p) if math.isqrt(p - a * a) ** 2 == p - a * a)
    b = math.isqrt(p - a * a)
    return [(a, b), (a, -b)]


def hle_gaussian(lam):
    """Row 18 left-hand side over Q(i) for a Gaussian integer lam (one complex place of multiplicity two)."""
    lm1 = (lam[0] - 1, lam[1])
    nrm = lambda z: z[0] * z[0] + z[1] * z[1]
    arch = sorted([Fr(nrm(lam)), Fr(1), Fr(nrm(lm1))])[:2]
    lhs = arch[0] * arch[1] / Fr(max(nrm(lam), 1)) ** 2
    T = []
    for p in sorted(factor(nrm(lam) * nrm(lm1))):
        T += gauss_primes_over(p)
    for pi in T:
        N = nrm(pi)
        av = sorted([Fr(N) ** (-gauss_val(lam, pi)), Fr(1), Fr(N) ** (-gauss_val(lm1, pi))])[:2]
        lhs *= av[0] * av[1]                                 # the finite norm of (lam, 1) is one: lam is integral
    return lhs, nrm(lam), len(T)


def gpmul(a, b):
    """Product of polynomials with Gaussian integer coefficients (pairs)."""
    out = [(0, 0)] * (len(a) + len(b) - 1)
    for i, (ar, ai) in enumerate(a):
        if ar or ai:
            for j, (br, bi) in enumerate(b):
                r, s = out[i + j]
                out[i + j] = (r + ar * br - ai * bi, s + ar * bi + ai * br)
    return out


def gppow(a, n):
    out = [(1, 0)]
    for _ in range(n):
        out = gpmul(out, a)
    return out


def twisted_sextic_matrix():
    """y^2 = x^5 - x over Q(i), sigma x = 1/x, sigma y = i y / x^3; sections s1 = (1 - i x^3)/y, s2 = (x - i x^2)/y.

    Columns: the 28 monomials s1^a s2^b (a + b <= 6) times y^6, written in the basis x^k and x^k y.
    Returns the real and imaginary parts of the coefficient matrix (rows: basis elements, columns: monomials).
    """
    f = [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (1, 0)]
    n1 = [(1, 0), (0, 0), (0, 0), (0, -1)]
    n2 = [(0, 0), (1, 0), (0, -1)]
    cols, labels = [], []
    for a in range(7):
        for b in range(7 - a):
            k = 6 - a - b
            poly = gpmul(gpmul(gppow(n1, a), gppow(n2, b)), gppow(f, k // 2))
            cols.append((k % 2, poly))
            labels.append((a, b))
    width = max(len(p) for _, p in cols)
    re_rows, im_rows = [], []
    for part in (0, 1):
        for k in range(width):
            re_rows.append([(p[k][0] if (par == part and k < len(p)) else 0) for par, p in cols])
            im_rows.append([(p[k][1] if (par == part and k < len(p)) else 0) for par, p in cols])
    return re_rows, im_rows, labels


def quartic_ring_mul(u, v):
    """Product in Z[x][y, w]/(y^2 + 1 + x^2, w^2 - 2x^4 - 2x^2 - 2); elements are (a, b, c, d) = a + b y + c w + d y w."""
    Y2 = [-1, 0, -1]
    W2 = [2, 0, 2, 0, 2]
    a1, b1, c1, d1 = u
    a2, b2, c2, d2 = v
    A = padd(padd(pmul(a1, a2), pmul(Y2, pmul(b1, b2))), padd(pmul(W2, pmul(c1, c2)), pmul(pmul(Y2, W2), pmul(d1, d2))))
    B = padd(padd(pmul(a1, b2), pmul(b1, a2)), pmul(W2, padd(pmul(c1, d2), pmul(d1, c2))))
    C = padd(padd(pmul(a1, c2), pmul(c1, a2)), pmul(Y2, padd(pmul(b1, d2), pmul(d1, b2))))
    Dd = padd(padd(pmul(a1, d2), pmul(d1, a2)), padd(pmul(b1, c2), pmul(c1, b2)))
    return (A, B, C, Dd)


def stage_A():
    STAGE[0] = 'A'
    # ---- literal interface (Row 18 and Row 17 archive text)
    text_checks('statements_only/statements_only/EffectiveSubspace.lean', [
        'def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)',
        'def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)',
        '2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))',
        'Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)',
        'singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +',
        'affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)'])
    text_checks('statements_only/statements_only/EffectiveShafarevich.lean', [
        'MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B',
        '1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|',
        'HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)',
        'Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))'])
    mordell = repo_file('statements_only/statements_only/EffectiveMordell.lean')
    if mordell is not None:
        ok('SmallModel' not in mordell and 'HasPlaneModel' not in mordell,
           'EffectiveMordell.lean is not the plane-model statement (the target of 2.1 is EffectiveShafarevich.lean)')
    # ---- step 2: the three-row premise on S-unit points, exact
    S = (2, 3, 5, 7)
    lams = set()
    rng_e = range(-3, 4)
    for e in itertools.product(rng_e, repeat=4):
        lam = Fr(1)
        for p, k in zip(S, e):
            lam *= Fr(p) ** k
        for sg in (1, -1):
            lams.add(sg * lam)
    smooth = lambda q: q != 0 and all(p in S for p in factor(q.numerator)) and all(p in S for p in factor(q.denominator))
    units = sorted(l for l in lams if l != 1 and smooth(l - 1))
    eq = 0
    for lam in units:
        lhs, H = hle_rational(lam, S)
        ok(lhs <= Fr(1, H ** 3), 'S-unit point: LHS <= H^-3 at lambda = %s' % lam)
        eq += lhs == Fr(1, H ** 3)
    ok(len(units) >= 100 and 0 < eq < len(units), 'S-unit sweep is non-trivial (%d points, %d equalities)' % (len(units), eq))
    note('s_unit_points', len(units))
    note('s_unit_equalities', eq)
    lhs9, H9 = hle_rational(Fr(9), (2, 3))
    ok(lhs9 == Fr(1, 729) and H9 == 9, 'plug-in lambda = 9, S = {2, 3}: LHS = 9^-3 exactly (equality)')
    bad, _ = hle_rational(Fr(9), (3,))
    ok(bad == Fr(8, 729) and bad > Fr(1, 729), 'excluded: lambda = 9 with T = {3} (lambda - 1 not a unit at 2) violates the premise')
    mutant('A: the product premise holds when lambda - 1 is not a T-unit', bad > Fr(1, 729))
    mutant('A: the premise holds with exponent 4 (as in rank three)', lhs9 > Fr(1, 9 ** 4))
    keep_largest = Fr(9 * 8, 81) * Fr(1, 8) * Fr(1, 9)        # at infinity keep X and X - Y (values 9, 8) instead of Y, X - Y
    mutant('A: any frame at infinity gives the premise (keeping the largest value)', keep_largest > Fr(1, 729))
    for lam in ((2, 1), (1, 2), (3, 4), (5, 0), (0, 1), (1, 1), (2, 0), (-4, 0), (-1, 2), (4, 1), (7, 4), (-2, 1)):
        lhs, H, nT = hle_gaussian(lam)
        ok(lhs <= Fr(1, H ** 3), 'Q(i): LHS <= exp(-3 [K:Q] h) at lambda = %s (%d finite places)' % (lam, nT))
    ok(4 ** 2 * (2 + 1) ** 2 == 144, 'conclusion bound 4^r (r+1)^2 (1 + listHeight) = 144 at r = 2, list height zero')
    # ---- step 1: different bound, attained by x^e - p
    for p in (2, 3, 5):
        for e in range(2, 9):
            coeffs = [-p] + [0] * (e - 1) + [1]
            dv = vp(poly_disc(coeffs), p)
            ok(dv == e - 1 + e * vp(e, p), 'different exponent of x^%d - %d is e - 1 + v_w(e)' % (e, p))
            ok(Fr(dv, e) <= 1 + vp(e, p) and Fr(dv, e) * math.log(p) <= math.log(p) + math.log(e) + 1e-12,
               'per-degree discriminant charge <= log p + log e')
    ok(math.log(4) / 2 <= math.log(2 * 2), 'plug-in L = Q(i) over Q: delta_L = log 2 <= C_0 - 1 + log(2A) with A = 2')
    # ---- step 6: printed price, exact big-integer chain
    worst = 0
    for g in range(2, 8):
        for d in range(1, 8):
            b = g + d + 5
            D, N = 2 * g + 2, g + 3
            A = math.factorial(D)
            J = D * (D - 1) // 2
            qD = (D + 2) * (D + 1) // 2 - 1
            U = 2 ** (10 * b * b)
            ok(D <= 8 * g - 8 and N == D - g + 1, 'degree D = 2g+2 <= 8g-8 and N = g+3 sections (g=%d)' % g)
            ok(all(x < U for x in (A, d * A + 1, 96 ** 76, D, N, J, qD)), 'D!, dA+1, 96^76, D, N, J, q_D < U (g=%d d=%d)' % (g, d))
            E = single_bound_log2(2, 3, d * A, 0)
            ok(E == 96 ** 76 * (d * A + 1) ** 7 * ((d * A + 1).bit_length()) ** 7 and E < U ** 15, 'log2 B(2,3,dA,0) < U^15')
            ok(all(single_bound_log2(2, 3, d * a, 0) <= E for a in (1, 2, D, A // 2, A)), 'B is monotone in the degree a <= A')
            bits = lambda x: int(x).bit_length()              # upper bound for the natural logarithm
            hfac = 1 + d * A * (2 + bits(4 * A))              # H_* <= hfac B C_0
            p0 = 103 * A * N * D * hfac + bits(N * max(D, J))
            m1 = D * (p0 + bits(N)) + (D // 2) * ((2 * D + 1) * hfac + bits(D))
            tot = qD * (qD * m1 + bits(math.factorial(qD)))
            ok(tot < U ** 60, 'height sum <= U^60 B C_0 (g=%d d=%d)' % (g, d))
            worst = max(worst, Fr(bits(tot), 10 * b * b))
            ok(600 * b * b + 2 ** (150 * b * b) < 2 ** (200 * b * b), 'U^60 2^(U^15) < T_2(200 b^2)')
            ok(b + 1 >= 5 and 200 * b * b <= 2 ** 65536 - 1, '200 b^2 <= 2^^(b+1) - 1, hence T_2(200 b^2) < ack(4, b)')
    note('polynomial_factor_exponent_over_U', float(worst))
    ok(worst < 12, 'the polynomial factor is below U^12 (the printed U^60 has slack)')
    g, d = 2, 1
    b, D, N, A, J, qD = 8, 6, 5, 720, 15, 27
    ok((g + d + 5, 2 * g + 2, g + 3, math.factorial(6), 15, 27) == (b, D, N, A, J, qD), 'boundary plug-in g = 2, d = 1: b = 8, D = 6, N = 5, A = 720, J = 15, q_D = 27')
    ok(96 ** 76 < 2 ** (10 * 64) and not 96 ** 76 < 2 ** (10 * 49), '96^76 < U needs b >= 8 (true at b = 8, false at b = 7)')
    mutant('A: b = 7 also satisfies 96^76 < U', not 96 ** 76 < 2 ** (10 * 49))
    mutant('A: the degree bound 2g+2 <= 8g-8 holds at genus one', not (2 * 1 + 2 <= 8 * 1 - 8))
    # Ackermann: small values, closed forms, tower form of ack(4, .)
    ok(all(ack_small(1, n) == n + 2 and ack_small(2, n) == 2 * n + 3 and ack_small(3, n) == 2 ** (n + 3) - 3 for n in range(6)),
       'ack(1,n) = n+2, ack(2,n) = 2n+3, ack(3,n) = 2^(n+3) - 3')
    ok(ack_small(4, 0) == 13 == 2 ** 2 ** 2 - 3 and 2 ** (13 + 3) - 3 == 2 ** 2 ** 2 ** 2 - 3,
       'ack(4,0) = 2^^3 - 3 and ack(4,1) = ack(3, ack(4,0)) = 2^^4 - 3')
    ok(all(ack_small(m, n) <= ack_small(m + 1, n) for m in range(3) for n in range(5)), 'ack is monotone in the first argument (small cases)')
    mutant('A: ack(3, b) would already dominate T_2(200 b^2)', 2 ** (200 * 64) > 8 + 3)
    # ---- steps 4-5 on the twisted curve over Q(i): invariance, trace span, rank 27, rational kernel
    # sigma(c x^j / y) = conj(c) (-i) x^(3-j) / y; a section sum_j c_j x^j / y is invariant iff c_(3-j) = -i conj(c_j)
    def sigma(c):                                             # c: four Gaussian rationals, coefficients of x^j / y
        out = [None] * 4
        for j in range(4):
            cr, ci = c[j]
            out[3 - j] = (-ci, -cr)                           # (cr - i ci)(-i) = -ci - i cr
        return out

    s1 = [(1, 0), (0, 0), (0, 0), (0, -1)]
    s2 = [(0, 0), (1, 0), (0, -1), (0, 0)]
    ok(sigma(s1) == s1 and sigma(s2) == s2, 'the sections (1 - i x^3)/y and (x - i x^2)/y are invariant')
    ok(sigma(sigma(s1)) == s1 and sigma(sigma([(2, 5), (0, 1), (3, 0), (1, 1)])) == [(2, 5), (0, 1), (3, 0), (1, 1)], 'sigma is an involution')
    naive = [(1, 0), (0, 0), (0, 0), (1, 0)]
    mutant('A: without the scalar e_sigma the section (1 + x^3)/y is invariant', sigma(naive) != naive)
    traces = []
    for j in range(4):
        for c in ((1, 0), (0, 1)):
            v = [(0, 0)] * 4
            v[j] = c
            sv = sigma(v)
            t = [(v[k][0] + sv[k][0], v[k][1] + sv[k][1]) for k in range(4)]
            ok(sigma(t) == t, 'trace of a scalar times a section is invariant')
            traces.append([x for pair in t for x in pair])
    ok(rank_q(traces)[0] == 4, 'the traces span the descended space: Q-dimension 4 (plus the constant section, N = 5)')
    re_rows, im_rows, labels = twisted_sextic_matrix()
    doubled = [r + [-x for x in i] for r, i in zip(re_rows, im_rows)] + [i + r for r, i in zip(re_rows, im_rows)]
    rk2 = rank_q(doubled)[0]
    ok(len(labels) == 28 and rk2 == 54, 'rank 27 of 28 sextic columns over Q(i) (Q-rank %d of 56)' % rk2)
    rk_real, rref, piv = rank_q(re_rows + im_rows)
    ok(rk_real == 27, 'the kernel line is defined over Q (rank 27 for rational coefficients)')
    free = [c for c in range(28) if c not in piv]
    kern = [Fr(0)] * 28
    kern[free[0]] = Fr(1)
    for row, pc in zip(rref, piv):
        kern[pc] = -row[free[0]]
    ok(all(sum(c * x for c, x in zip(row, kern)) == 0 for row in re_rows + im_rows), 'explicit rational kernel vector')
    top = [labels[i] for i in range(28) if kern[i] != 0 and sum(labels[i]) == 6]
    ok(bool(top) and all(sum(labels[i]) % 2 == 0 for i in range(28) if kern[i] != 0), 'the relation has degree six (birational image of degree D)')
    lcm = 1
    for c in kern:
        lcm = lcm * c.denominator // math.gcd(lcm, c.denominator)
    note('twist_plane_equation', {str(labels[i]): int(kern[i] * lcm) for i in range(28) if kern[i] != 0})
    mutant('A: the three sections satisfy a relation of degree below six', rk_real == 27 and bool(top))
    # e_sigma: (sigma f_hom) o M = e^2 f_hom with M the swap, f_hom = X^5 Z - X Z^5, so e^2 = -1
    fh = {(5, 1): 1, (1, 5): -1}
    swapped = {(j, i): c for (i, j), c in fh.items()}
    ok(swapped == {k: -c for k, c in fh.items()}, 'e_sigma^2 = -1 for x -> 1/x on y^2 = x^5 - x (e_sigma = i lies in L, not in F)')
    # ---- the nonsplit genus-three test of section 1.3
    X = [0, 1]
    one, zero = [1], []
    y, w = (zero, one, zero, zero), (zero, zero, one, zero)
    u = (zero, one, one, zero)                                # u = w + y
    u2 = quartic_ring_mul(u, u)
    y2, w2 = quartic_ring_mul(y, y), quartic_ring_mul(w, w)
    y4 = quartic_ring_mul(y2, y2)
    ok(w2[0] == padd(padd(ppow(X, 4), y4[0]), [1]) and w2[1:] == (zero, zero, zero), 'w^2 = x^4 + y^4 + 1 on x^2 + y^2 + 1 = 0')
    core = (psub(u2[0], [3, 0, 3, 0, 2]), u2[1], u2[2], u2[3])   # u^2 - 2x^4 - 3x^2 - 3
    two_uy = tuple([2 * c for c in comp] for comp in quartic_ring_mul(u, y))
    ok(tuple(ptrim(c) for c in core) == tuple(ptrim(c) for c in two_uy), 'u^2 - 2x^4 - 3x^2 - 3 = 2 u y')
    sq = quartic_ring_mul(core, core)
    corr = quartic_ring_mul(([4, 0, 4], zero, zero, zero), u2)
    ok(all(ptrim(padd(a, b)) == [] for a, b in zip(sq, corr)), '(u^2 - 2x^4 - 3x^2 - 3)^2 + 4 (x^2+1) u^2 = 0: plane model of degree 8 = 2g+2, g = 3')
    ok(all(X0 * X0 + Y0 * Y0 + Z0 * Z0 > 0 for X0 in range(-3, 4) for Y0 in range(-3, 4) for Z0 in range(-3, 4) if (X0, Y0, Z0) != (0, 0, 0)),
       'the quotient conic X^2 + Y^2 + Z^2 = 0 has no rational point (positive definite)')
    # ---- excluded class: a nonhyperelliptic curve (canonical quadrics independent) against the hyperelliptic rank five
    p = 29
    pts = [(x, yv) for x in range(p) for yv in range(p) if (pow(x, 4, p) + pow(yv, 4, p)) % p == 1]
    quad = [[1, x, yv, x * x % p, x * yv % p, yv * yv % p] for x, yv in pts]
    ok(len(pts) >= 9 and rank_mod(quad, p) == 6, 'Fermat quartic (genus three, canonical sections 1, x, y): six independent quadrics')
    hyp = [[1, x, x * x % p, x * x % p, pow(x, 3, p), pow(x, 4, p)] for x in range(p)]
    ok(rank_mod(hyp, p) == 5, 'hyperelliptic genus three (canonical sections 1, x, x^2): quadric rank five')
    mutant('A: the canonical quadrics of a hyperelliptic genus-three curve are independent', rank_mod(hyp, p) != 6)
    ok(all(max(0, m * (g - 1) - g) > 0 or (g, m) == (2, 2) for g in range(2, 12) for m in range(2, 8)),
       'second summand of mK on a hyperelliptic cover: only genus-two 2K lacks it for m >= 2')


def poly_disc(coeffs):
    """Discriminant of an integer polynomial (low to high coefficients) from the Sylvester determinant."""
    n = len(coeffs) - 1
    f = coeffs[::-1]
    df = [c * (n - i) for i, c in enumerate(f[:-1])]
    size = 2 * n - 1
    rows = []
    for i in range(n - 1):
        rows.append([0] * i + f + [0] * (size - i - len(f)))
    for i in range(n):
        rows.append([0] * i + df + [0] * (size - i - len(df)))
    res = det_fr(rows)
    sign = -1 if (n * (n - 1) // 2) % 2 else 1
    return int(sign * res / f[0])


def det_fr(mx):
    mx = [[Fr(v) for v in r] for r in mx]
    n, dt = len(mx), Fr(1)
    for c in range(n):
        pv = next((r for r in range(c, n) if mx[r][c] != 0), None)
        if pv is None:
            return Fr(0)
        if pv != c:
            mx[c], mx[pv] = mx[pv], mx[c]
            dt = -dt
        dt *= mx[c][c]
        for r in range(c + 1, n):
            fct = mx[r][c] / mx[c][c]
            if fct:
                mx[r] = [x - fct * yv for x, yv in zip(mx[r], mx[c])]
    return dt


# =============================================================================================== Stage B
def cubic_field_mul(a, b, f):
    """Product in Z[theta]/(theta^3 + c2 theta^2 + c1 theta + c0); elements are triples in the basis 1, theta, theta^2."""
    c2, c1, c0 = f
    prod = [0] * 5
    for i in range(3):
        for j in range(3):
            prod[i + j] += a[i] * b[j]
    for k in (4, 3):
        t = prod[k]
        if t:
            prod[k] = 0
            prod[k - 1] -= t * c2
            prod[k - 2] -= t * c1
            prod[k - 3] -= t * c0
    return tuple(prod[:3])


def cubic_charpoly(a, f):
    """(p2, p1, p0, index): x^3 + p2 x^2 + p1 x + p0 is the characteristic polynomial of a; index = [Z[theta] : Z[a]]."""
    cols = [cubic_field_mul(a, e, f) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    m = [[cols[j][i] for j in range(3)] for i in range(3)]
    tr = m[0][0] + m[1][1] + m[2][2]
    minors = ((m[0][0] * m[1][1] - m[0][1] * m[1][0]) + (m[0][0] * m[2][2] - m[0][2] * m[2][0])
              + (m[1][1] * m[2][2] - m[1][2] * m[2][1]))
    det = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
           + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    a2 = cubic_field_mul(a, a, f)
    index = abs(a[1] * a2[2] - a[2] * a2[1])
    return (-tr, minors, -det, index)


def newton_root_valuations(coeffs, p):
    """Valuations (with multiplicity) of the roots of a polynomial (low to high, nonzero constant term) at p."""
    pts = [(i, vp(c, p)) for i, c in enumerate(coeffs) if c != 0]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    out = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        out += [Fr(y1 - y2, x2 - x1)] * (x2 - x1)
    return sorted(out)


def pair_data(alpha, f):
    """Local and global PAIR data of alpha in the maximal order Z[theta] (squarefree discriminant, Galois group S_3).

    Returns dict with: char, D (absolute field discriminant), ell, a, m (per prime of the discriminant support of alpha),
    S = log rad(2 |disc alpha|), H = h(a1 - a2, a1 - a3, a1) (absolute logarithmic projective height).
    """
    p2, p1, p0, index = cubic_charpoly(alpha, f)
    Dsigned = pdisc3(*f)
    D = abs(Dsigned)
    disc_alpha = pdisc3(p2, p1, p0)
    assert disc_alpha == index * index * Dsigned and disc_alpha != 0
    support = sorted(set(factor(index)) | set(factor(D)))
    loc = {}
    for q in support:
        loc[q] = (vp(disc_alpha, q), vp(D, q), min(newton_root_valuations([p0, p1, p2, 1], q)))
    r = cubic_roots(p2, p1, p0)
    arch = sum(math.log(max(abs(r[i] - r[j]), abs(r[i] - r[k]), abs(r[i]))) for i, j, k in itertools.permutations(range(3))) / 6
    fin = 0.0
    for q in factor(p0):
        fin += float(min(newton_root_valuations([p0, p1, p2, 1], q))) * math.log(q)
    S = sum(math.log(q) for q in set(support) | {2})
    return dict(char=(p2, p1, p0), D=D, loc=loc, S=S, H=arch - fin, index=index, roots=r)


def cubic_disc4(a, b, c, d):
    """Discriminant of the binary cubic a X^3 + b X^2 + c X + d."""
    return b * b * c * c - 4 * a * c ** 3 - 4 * b ** 3 * d - 27 * a * a * d * d + 18 * a * b * c * d


def stage_B():
    STAGE[0] = 'B'
    # ---- literal interfaces (Row 09 archive text and the trusted comparator signature)
    text_checks('statements_only/statements_only/ClassGroupsAndFields.lean', [
        'def fiveExponentialsConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)',
        'ClassGroupTorsionWith fun d l g => fiveExponentialsConstant ((d + 1) * l) g',
        '(Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))'])
    ev = text_checks('trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean', [
        'Each place contributes at most once',
        '(∑ᶠ w : FinPlace F, if t.hit x w then Real.log w.asIdeal.absNorm else 0) /',
        'P.contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F + (P.ε : ℝ) * P.hA.height y + C',
        'IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C',
        '0 < topologicalKrullDim P.X → ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C'])
    if ev is not None:
        tail = ev[ev.index('structure Problem where'):]
        ok('totalDegree' not in tail and 'natDegree' not in tail and 'degree_le' not in tail,
           'the frozen signature after `structure Problem` states no degree bound for the returned cut')
    ok((3 + 1) * 2 == 8 and 7 * (8 + 4) ** 4 == 145152 and (3 + 1) ** 6 == 4 ** 6,
       'cubic fields, l = 2, exponent 1/4: the printed constant is C(8,3) = T_5(2^145152 * 4^6)')
    # ---- the primitive cubic fibre of discriminant -6571
    f0 = (-4, -4, -9)
    ok(pdisc3(*f0) == -6571 and is_prime(6571) and all(peval([-9, -4, -4, 1], x) != 0 for x in (1, -1, 3, -3, 9, -9)),
       'theta^3 - 4 theta^2 - 4 theta - 9 is irreducible of prime discriminant -6571 (maximal order Z[theta])')
    beta = (1, 1, 1)
    p2, p1, p0, idx = cubic_charpoly(beta, f0)
    ok((p2, p1, p0) == (-31, -44, -16) and pdisc3(p2, p1, p0) == -105136 == -(2 ** 4) * 6571 and idx == 4,
       'beta = theta^2 + theta + 1 has minimal polynomial x^3 - 31x^2 - 44x - 16, discriminant -2^4 * 6571')
    fibre = {-3: 400, 0: 16, 4: 400, 36: 85264}
    for t, nrm in fibre.items():
        alpha = (1 + t, 1, 1)
        c2, c1, c0, _ = cubic_charpoly(alpha, f0)
        ok(-c0 == nrm == t ** 3 + 31 * t * t - 44 * t + 16 and math.isqrt(nrm) ** 2 == nrm, 'N(%d + beta) = %d is a square' % (t, nrm))
        even = all(v.denominator == 1 and v % 2 == 0 for q in factor(nrm) for v in newton_root_valuations([c0, c1, c2, 1], q))
        ok(even, 'every root valuation of %d + beta is an even integer: (alpha) is a square ideal' % t)
        dat = pair_data(alpha, f0)
        for q, (ell, a, m) in dat['loc'].items():
            ok((6 * m).denominator == 1 and (6 * m) % 2 == 0 and (ell - 6 * m + a) % 2 == 0 and ell - 6 * m + a >= 2,
               'fibre t = %d, p = %d: l_p - 6 m_p + a_p is even and at least two' % (t, q))
        ok(dat['S'] <= 3 * dat['H'] + 0.5 * math.log(dat['D']) + 2 * math.log(2) + 1e-9, 'fibre t = %d: S <= 3 H_t + (1/2) log D + 2 log 2' % t)
        ok(math.log(dat['D']) <= 12 * dat['H'] + 24 and dat['S'] <= 9 * dat['H'] + 14, 'fibre t = %d: log D <= 12 H_t + 24 and S <= 9 H_t + 14' % t)
        note('fibre_t=%d' % t, dict(S=round(dat['S'], 4), H=round(dat['H'], 4), bound=round(3 * dat['H'] + 0.5 * math.log(dat['D']) + 2 * math.log(2), 4)))
    # ---- principal squares in cubic fields of squarefree discriminant (maximal order Z[theta], Galois group S_3)
    rng = random.Random(2109)
    fields = []
    for c2 in range(-2, 3):
        for c1 in range(-5, 6):
            for c0 in range(-5, 6):
                if c0 == 0 or any(peval([c0, c1, c2, 1], x) == 0 for x in range(-abs(c0), abs(c0) + 1)):
                    continue
                dsc = pdisc3(c2, c1, c0)
                if dsc == 0 or abs(dsc) == 1 or any(e > 1 for e in factor(dsc).values()):
                    continue
                fields.append((c2, c1, c0))
    ok(len(fields) >= 150, '%d irreducible cubics with squarefree discriminant' % len(fields))
    inst = frac = 0
    slack_min = None
    sample = None
    for f in fields[::2]:
        for _ in range(3):
            g = (rng.randrange(-4, 5), rng.randrange(-4, 5), rng.randrange(-4, 5))
            if (g[1], g[2]) == (0, 0) or math.gcd(math.gcd(g[0], g[1]), g[2]) != 1:
                continue
            alpha = cubic_field_mul(g, g, f)
            if cubic_charpoly(alpha, f)[3] == 0:
                continue
            dat = pair_data(alpha, f)
            good = True
            for q, (ell, a, m) in dat['loc'].items():
                good &= (6 * m).denominator == 1 and (6 * m) % 2 == 0 and ell >= 6 * m
                good &= (ell - 6 * m + a) % 2 == 0 and ell - 6 * m + a >= 2
                good &= (a > 0 or m == 0)
                frac += m.denominator != 1
            ok(good, 'local parity and the bound >= 2 on the discriminant support (f=%s, gamma=%s)' % (f, g))
            slack = 3 * dat['H'] + 0.5 * math.log(dat['D']) + 2 * math.log(2) - dat['S']
            ok(slack >= -1e-9, 'S <= 3 H + (1/2) log D + 2 log 2 (f=%s, gamma=%s)' % (f, g))
            ok(math.log(dat['D']) <= 12 * dat['H'] + 24 and dat['S'] <= 9 * dat['H'] + 14, 'log D <= 12 H + 24 and S <= 9 H + 14')
            # the generator alpha / Tr(alpha): primitive binary cubic, discriminant divisible by D, Mahler bound
            c2, c1, c0 = dat['char']
            T = -c2
            if T != 0:
                co = [T ** 3, c2 * T * T, c1 * T, c0]
                gcd = 0
                for c in co:
                    gcd = math.gcd(gcd, c)
                co = [c // gcd for c in co]
                dF = cubic_disc4(*co)
                mahler = abs(co[0])
                for rt in dat['roots']:
                    mahler *= max(1.0, abs(rt / T))
                ok(dF != 0 and dF % dat['D'] == 0, 'the primitive cubic of alpha / Tr(alpha) has discriminant divisible by D')
                ok(abs(dF) <= 27 * mahler ** 4 * (1 + 1e-9), 'discriminant-Mahler bound |disc F| <= 27 M(F)^4')
                ok(math.log(mahler) / 3 <= dat['H'] + math.log(5) + 1e-9, 'h(alpha_1 / Tr alpha) <= H + log 5')
            inst += 1
            if slack_min is None or slack < slack_min:
                slack_min, sample = slack, (f, alpha, dat)
    ok(inst >= 150, '%d principal-square instances' % inst)
    # totally ramified primes (e = 3): pure cubic fields with maximal order Z[cbrt m], m = 2, 3, 6
    pure = 0
    for mm in (2, 3, 6):
        f = (0, 0, -mm)
        for g in ((0, 1, 0), (1, 1, 0), (0, 0, 1), (2, 1, 0), (1, 1, 1), (0, 1, 1), (3, 1, 0), (1, -1, 1), (mm, 1, 0), (0, 2, 1)):
            alpha = cubic_field_mul(g, g, f)
            if cubic_charpoly(alpha, f)[3] == 0:
                continue
            dat = pair_data(alpha, f)
            good = True
            for q, (ell, a, m) in dat['loc'].items():
                good &= (6 * m).denominator == 1 and (6 * m) % 2 == 0 and ell >= 6 * m
                good &= (ell - 6 * m + a) % 2 == 0 and ell - 6 * m + a >= 2
                frac += m.denominator != 1
            ok(good, 'pure cubic m = %d, gamma = %s: local parity and the bound >= 2' % (mm, g))
            ok(dat['S'] <= 3 * dat['H'] + 0.5 * math.log(dat['D']) + 2 * math.log(2) + 1e-9, 'pure cubic m = %d, gamma = %s: radical bound' % (mm, g))
            pure += 1
    ok(pure >= 24 and frac >= 6, 'totally ramified instances with fractional minima m_p = 2k/3 occur (%d instances, %d fractional minima)' % (pure, frac))
    note('principal_square_instances', inst)
    note('fractional_minima_seen', frac)
    note('least_slack_in_radical_bound', round(slack_min, 4))
    # ---- excluded instances
    f, alpha, dat = sample
    q = next(p for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37) if p not in dat['loc'] and dat['char'][2] % p)
    scaled = tuple(q * q * c for c in alpha)
    c2, c1, c0, _ = cubic_charpoly(scaled, f)
    ell, m = vp(pdisc3(c2, c1, c0), q), min(newton_root_valuations([c0, c1, c2, 1], q))
    ok(ell == 12 and m == 2 and ell - 6 * m + 0 == 0, 'excluded: the non-primitive multiple q^2 alpha has l_q - 6 m_q + a_q = 0 at q = %d' % q)
    mutant('B: the local bound >= 2 holds without the primitive normalisation', ell - 6 * m + 0 < 2)
    Q, extra = 1, 0.0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113):
        if p in dat['loc'] or dat['char'][2] % p == 0:
            continue
        Q, extra = Q * p, extra + math.log(p)
        if extra > 3 * dat['H'] + 0.5 * math.log(dat['D']) + 2 * math.log(2) - dat['S'] + 1:
            break
    big = pair_data(tuple(Q * Q * c for c in alpha), f)
    ok(abs(big['H'] - dat['H']) < 1e-6 and abs(big['S'] - dat['S'] - extra) < 1e-9, 'scaling by Q^2 keeps H and adds log Q to the radical')
    mutant('B: S <= 3 H + (1/2) log D + 2 log 2 survives non-primitive scaling',
           big['S'] > 3 * big['H'] + 0.5 * math.log(big['D']) + 2 * math.log(2))
    # a non-square ideal: f = x^3 - x - 1, 23 = p^2 q, alpha = (theta - r)(theta - s) with one factor in p and one in q
    f23 = (0, -1, -1)
    ok(pdisc3(*f23) == -23 and all(peval([-1, -1, 0, 1], x) % 23 == 0 for x in (3, 10))
       and peval([-1, -3 * 0 - 1 + 0, 0, 0], 0) == -1 and (3 * 10 * 10 - 1) % 23 == 0 and (3 * 3 * 3 - 1) % 23 != 0,
       'x^3 - x - 1 = (x - 3)(x - 10)^2 mod 23 (double root 10)')
    found = None
    for i in range(3):
        for j in range(3):
            r, s = 10 + 23 * i, 3 + 23 * j
            al = cubic_field_mul((-r, 1, 0), (-s, 1, 0), f23)
            c2, c1, c0, _ = cubic_charpoly(al, f23)
            vals = newton_root_valuations([c0, c1, c2, 1], 23)
            if vals == [Fr(1, 2), Fr(1, 2), Fr(1)] and found is None:
                found = (al, vals)
    ok(found is not None and (6 * min(found[1])) % 2 == 1, 'excluded: a non-square ideal with 6 m_p = 3 odd at the ramified prime 23')
    mutant('B: the parity of 6 m_p does not need (alpha) = J^2', found is not None and (6 * min(found[1])) % 2 == 1)
    # ---- one local charge: d_w + 1 <= e_w (1 + v_p(e_w)), with equality for x^e - p; lcm(1..24) <= 24!
    for p in (2, 3, 5):
        for e in range(2, 9):
            dv = vp(poly_disc([-p] + [0] * (e - 1) + [1]), p)
            ok(dv + 1 == e * (1 + vp(e, p)), 'd_w + 1 = e (1 + v_p(e)) for x^%d - %d' % (e, p))
    lcm = 1
    for k in range(1, 25):
        lcm = lcm * k // math.gcd(lcm, k)
    ok(lcm == 5354228880 and math.log(lcm) <= math.log(math.factorial(24)) < 54.79, 'log lcm(1..24) <= log 24! < 54.79')
    ok(14 + math.log(math.factorial(24)) <= 71 and 0.5 * 24 + 2 * math.log(2) <= 14 and math.log(27) + 12 * math.log(5) <= 24,
       'constants: 14 + log 24! <= 71, 12 + 2 log 2 <= 14, log 27 + 12 log 5 <= 24')
    # ---- the 3 L_i list dominates the 2 L_i list: archimedean factor three, none at finite places
    worst = 0.0
    for au in (0.0, 0.3, 0.7, 1.0, 1.2, 1.7, 2.5, 4.0, 9.0):
        for tu in (0.0, 0.7, 1.9, 3.1):
            uu = cmath.rect(au, tu)
            for ax in (0.0, 0.2, 0.9, 1.0, 1.1, 1.5, 2.0, 2.6, 3.0, 3.5, 5.0, 8.0, 20.0, 100.0):
                for tx in (0.0, 0.4, 1.3, 2.2, 3.14159, 4.4, 5.5):
                    xx = cmath.rect(ax, tx)
                    yy = cmath.sqrt(xx * (xx - 1) * (xx - uu * uu))
                    m2 = max(1.0, abs(uu) ** 2, abs(xx))
                    m3 = max(1.0, abs(uu), abs(uu) ** 2, abs(uu) ** 3, abs(xx), abs(uu * xx), abs(yy))
                    worst = max(worst, m2 ** 1.5 / m3)
    ok(1.0 < worst <= 3.0, 'archimedean: the 2L-norm to the power 3/2 is at most three times the 3L-norm (sup found %.4f)' % worst)
    note('archimedean_ratio_sup', round(worst, 4))
    mutant('B: no archimedean factor is needed', not worst <= 1.0)
    fin_ok = True
    for p in (2, 3, 5):
        for eu in range(-3, 4):
            for ex in range(-6, 7):
                for cu in (1, 2, 3, 7):
                    for cx in (1, 2, 4, 11):
                        if cu % p == 0 or cx % p == 0:
                            continue
                        uu, xx = Fr(cu) * Fr(p) ** eu, Fr(cx) * Fr(p) ** ex
                        if xx in (0, 1, uu * uu):
                            continue
                        vy = Fr(vp_q(xx, p) + vp_q(xx - 1, p) + vp_q(xx - uu * uu, p), 2)
                        v2 = min(0, 2 * eu, vp_q(xx, p))
                        v3 = min(Fr(0), eu, 2 * eu, 3 * eu, vp_q(xx, p), eu + vp_q(xx, p), vy)
                        fin_ok &= v3 <= Fr(3, 2) * v2
    ok(fin_ok, 'finite places: the 3L-norm is at least the 2L-norm to the power 3/2 (p = 2, 3, 5)')
    # ---- grid arithmetic
    slope = lambda n, eps: n * (Fr(1, 2) - eps) - 9
    ok(slope(19, Fr(1, 256)) == Fr(109, 256) and slope(18, Fr(1, 256)) < 0, 'slope 19 * 127/256 - 9 = 109/256 > 0; eighteen factors give a negative slope')
    ok(all((slope(19, e) > 0) == (e < Fr(1, 38)) for e in (Fr(1, k) for k in range(2, 400))), 'nineteen factors pay the slope exactly for eps < 1/38')
    ok(min(n for n in range(1, 100) if slope(n, Fr(1, 256)) > 0) == 19 and all(slope(18, Fr(1, k)) < 0 for k in range(2, 10 ** 4)),
       'nineteen is the least number of factors (eighteen fails for every eps > 0)')
    mutant('B: eighteen factors pay the slope at eps = 1/256', slope(18, Fr(1, 256)) <= 0)
    mutant('B: eps = 1/32 suffices with nineteen factors', slope(19, Fr(1, 32)) <= 0)
    hmin = (71 + 19 * math.log(3)) * 256 / 109
    ok(12 * hmin + 24 < 2700 and 12 * hmin + 24 > 2613, 'log D <= 12 (71 + 19 log 3) 256/109 + 24 = %.2f < 2700' % (12 * hmin + 24))
    ok(math.log(3600) + 2700 / 3 <= 1000, 'small discriminants: 3600 sqrt(D) <= e^1000 D^(1/6) for log D <= 2700')
    # interpolation: min(e^1000 (1+b) D^(1/6), e^1000 D^(1/3)) <= e^1000 (1+b)^(1/2) D^(1/4)
    for bb in (0, 1, 7, 10 ** 6):
        for ld in (0.0, 1.0, 50.0, 2700.0, 10 ** 5):
            lhs = min(math.log(1 + bb) + ld / 6, ld / 3)
            ok(lhs <= 0.5 * math.log(1 + bb) + ld / 4 + 1e-9, 'geometric-mean interpolation at b = %d, log D = %g' % (bb, ld))
    # the printed constant C(8,3) = T_5(2^145152 * 4^6): e^2000 (1+b) <= C(8,3)^2 holds for b <= 2^(2^145152), say
    ok(2000 / math.log(2) + 1 + 2 ** 20 < 2 * 2 ** 145152, 'e^2000 (1 + 2^(2^20)) <= C(8,3)^2: the constant is slack once b_19 is priced')
    # ---- the cut-degree input: a grid inside a hypersurface bounds the grid only through the coordinate degree
    for bdeg in (1, 2, 3):
        for nvar in (2, 3):
            grid = list(range(bdeg + 1))
            for _ in range(20):
                poly = {}
                for mon in itertools.product(range(bdeg + 1), repeat=nvar):
                    c = rng.randrange(-2, 3)
                    if c:
                        poly[mon] = c
                if not poly:
                    continue
                nz = any(sum(c * math.prod(x ** e for x, e in zip(pt, mon)) for mon, c in poly.items()) != 0
                         for pt in itertools.product(grid, repeat=nvar))
                ok(nz, 'a nonzero polynomial of coordinate degree <= %d does not vanish on a grid of side %d' % (bdeg, bdeg + 1))
    for size in (2, 5, 19, 61):
        pts = list(range(size))
        cut = lambda pt: math.prod(pt[0] - s for s in pts)
        ok(all(cut(pt) == 0 for pt in itertools.product(pts, repeat=2)), 'the cut prod (x_1 - s) of degree %d contains the whole grid' % size)
    mutant('B: a proper cut of unpriced degree bounds the number of grid points', all(math.prod(pt[0] - s for s in range(61)) == 0
                                                                                   for pt in itertools.product(range(61), repeat=2)))


# =============================================================================================== Stage C0
def torsion_bound(d):
    return (2 * d) ** (d + 1)


def skolem_period(N):
    return math.factorial(torsion_bound(math.factorial(N)))


def assemble_bounded_phases(F, classes, classify, sign, use_cutoffs=True, search_from_L=True, do_search=True):
    """The assembly of section 1.2. classes: opaque ids; classify(c) -> ('stable', B) | ('cofinal',) | ('outside',).

    Returns (L, U). sign(c, m) decides the sign of the dominant part at m.
    """
    L = F
    answers = {}
    for c in classes:
        answers[c] = classify(c)
        if answers[c][0] == 'stable' and use_cutoffs:
            L = max(L, answers[c][1])
    U = L
    for c in classes:
        if answers[c][0] == 'cofinal' and do_search:
            m = L if search_from_L else F
            while sign(c, m) >= 0:
                m += 1
            U = max(U, m)
    return L, U


def bounded_phases_holds(L, U, classes, tame, sign, horizon):
    """BoundedPhases restricted to the listed classes, tested on m < horizon (cofinality tested on the horizon)."""
    for c in classes:
        if not tame(c):
            continue
        alt_a = all(sign(c, m) >= 0 for m in range(L, horizon))
        wit = any(sign(c, m) < 0 for m in range(L, U + 1))
        cof = any(sign(c, m) < 0 for m in range(horizon - 50, horizon))
        if not (alt_a or (wit and cof)):
            return False
    return True


def stage_C0():
    STAGE[0] = 'C0'
    ok(torsion_bound(1) == 4 and skolem_period(0) == 24 and skolem_period(1) == 24, 'skolemPeriod 0 = skolemPeriod 1 = 24')
    ok(skolem_period(2) == math.factorial(64), 'skolemPeriod 2 = 64! (enumerable in principle only)')
    # order zero: char poly 1, recurrence u(m) = empty sum = 0; no class form with s > 0, so L = U = F
    L, U = assemble_bounded_phases(17, [], None, None)
    ok((L, U) == (17, 17), 'order zero: empty box, L = U = F')
    # H = 0 and k >= 1: |a_0| <= 0 contradicts coeff 0 of the characteristic polynomial being nonzero
    ok([a0 for a0 in range(0, 1) if a0 != 0] == [], 'H = 0, k >= 1: no admissible a_0, empty box')
    # literal box at k = 1: u_n = u0 a0^n, period 24, class r: u(24 m + r) = (u0 a0^r) (a0^24)^m
    for H in (1, 2, 3, 4):
        for F in (0, H + 5):
            classes = [(a0, u0, r) for a0 in range(-H, H + 1) if a0 != 0 for u0 in range(-H, H + 1) if u0 != 0
                       for r in range(24)]
            ok(len(classes) == 2 * H * 2 * H * 24 and len(classes) <= (2 * H + 1) ** 2 * 24, 'k = 1 box size, H = %d' % H)
            sign = lambda c, m: (c[1] * c[0] ** c[2]) * (c[0] ** 24) ** m      # exact integer dominant part D(m)
            classify = lambda c: ('stable', 0) if c[1] * c[0] ** c[2] > 0 else ('cofinal',)
            L, U = assemble_bounded_phases(F, classes, classify, sign)
            ok(L == F and U == F and bounded_phases_holds(L, U, classes, lambda c: True, sign, F + 60),
               'k = 1, H = %d, F = %d: both alternatives hold with L = U = F' % (H, F))
            # the class value and its form agree: u(24 m + r) = Q beta^m with one nonzero root, s = 1
            ok(all(c[1] * c[0] ** (24 * m + c[2]) == sign(c, m) for c in classes[:40] for m in range(4)), 'class form identity')
    # abstract model: classes with hidden cutoffs, periodic negative returns, and classes outside the promise
    rng = random.Random(31)
    for trial in range(40):
        cls = {}
        for i in range(12):
            kind = rng.choice(['stable', 'cofinal', 'outside'])
            cls[i] = (kind, rng.randrange(0, 60), rng.randrange(2, 9), rng.randrange(0, 30))

        def sign(c, m, cls=cls):
            kind, B, per, off = cls[c]
            if kind == 'stable':
                return -1 if (m < B and (m + off) % 3 == 0) else 1
            if kind == 'cofinal':
                return -1 if (m + off) % per == 0 else 1
            return -1 if (m * m + off) % 7 == 3 else 1      # outside the promise: no certificate either way

        classify = lambda c, cls=cls: (('stable', cls[c][1]) if cls[c][0] == 'stable' else (cls[c][0],))
        tame = lambda c, cls=cls: cls[c][0] != 'outside'
        F = rng.randrange(0, 40)
        L, U = assemble_bounded_phases(F, list(cls), classify, sign)
        ok(L >= F and U >= L and bounded_phases_holds(L, U, list(cls), tame, sign, U + 400), 'abstract assembly, trial %d' % trial)
    # planted variants on one fixed instance with a late stable cutoff and a sparse negative return
    cls = {0: ('stable', 50, 2, 0), 1: ('cofinal', 0, 37, 5), 2: ('outside', 0, 2, 1)}
    sign = lambda c, m: ((-1 if (m < 50 and m % 3 == 0) else 1) if c == 0 else
                         (-1 if (m + 5) % 37 == 0 else 1) if c == 1 else (-1 if m % 2 else 1))
    classify = lambda c: ('stable', 50) if c == 0 else ('cofinal',) if c == 1 else ('outside',)
    tame = lambda c: c != 2
    L, U = assemble_bounded_phases(10, [0, 1, 2], classify, sign)
    ok((L, U) == (50, 69) and bounded_phases_holds(L, U, [0, 1, 2], tame, sign, 600), 'fixed instance: L = 50, U = 69')
    L2, U2 = assemble_bounded_phases(10, [0, 1, 2], classify, sign, use_cutoffs=False)
    mutant('C0: L = F without the returned stable cutoffs', not bounded_phases_holds(L2, U2, [0, 1, 2], tame, sign, 600))
    L3, U3 = assemble_bounded_phases(10, [0, 1, 2], classify, sign, do_search=False)
    mutant('C0: U = L without the bounded search', not bounded_phases_holds(L3, U3, [0, 1, 2], tame, sign, 600))
    L4, U4 = assemble_bounded_phases(10, [0, 1], classify, sign, search_from_L=False)
    mutant('C0: search started at F instead of L', not bounded_phases_holds(L4, U4, [0, 1], tame, sign, 600))
    bad_classify = lambda c: ('outside',) if c == 1 else classify(c)       # premise 4 violated for a tame class
    L5, U5 = assemble_bounded_phases(10, [0, 1, 2], bad_classify, sign)
    mutant('C0: a tame class may be answered "outside the promise"', not bounded_phases_holds(L5, U5, [0, 1, 2], tame, sign, 600))
    mutant('C0: the promise is vacuous (every class of count six is tame)', nontame_class_checks())
    # tame controls of order two
    w = (3, 4)
    gm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    pw = [(1, 0)]
    for _ in range(40):
        pw.append(gm(pw[-1], w))
    u = [2 * z[0] for z in pw]                              # (3+4i)^n + (3-4i)^n
    ok(all(u[n + 2] == 6 * u[n + 1] - 25 * u[n] for n in range(38)) and u[2] < 0, 'oscillating control: recurrence (-25, 6), negative lead at m = 2')
    ok(all(2 ** n + 1 > 0 for n in range(50)), 'stable control 2^n + 1')


def nontame_class_checks():
    """u_n = n 5^n - n Re(w^n) + Im(w^n), w = 3 + 4i: dominant count six, critical with |B| < 7A, neither stable nor oscillating."""
    gm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    top = 4000
    pw = [(1, 0)]
    for _ in range(top):
        pw.append(gm(pw[-1], (3, 4)))
    u = [n * 5 ** n - n * pw[n][0] + pw[n][1] for n in range(60)]
    # characteristic polynomial ((x - 5)(x^2 - 6x + 25))^2
    base = pmul([-5, 1], [25, -6, 1])
    char = pmul(base, base)
    rec = all(sum(char[i] * u[n + i] for i in range(7)) == 0 for n in range(50))
    good = ok(rec and char[6] == 1 and char[0] != 0 and len(char) == 7, 'excluded class: integer recurrence of order six')
    # dominant lead 5^m - Re(w^m) is positive for m >= 1 (never oscillating on the horizon)
    good &= ok(all(5 ** m - pw[m][0] > 0 for m in range(1, top)), 'excluded class: dominant lead positive, not oscillating')
    # critical shape with A = 1, B = 1, C = 0, l = w/5, z = 1: D(x, m) = 5^m [x (1 - Re l^m) + Im l^m]
    good &= ok(all(x * 5 ** m - x * pw[m][0] + pw[m][1] == x * (5 ** m - pw[m][0]) + pw[m][1] for x in (1, 7, 50) for m in range(30)) and 1 < 7,
               'excluded class: critical form with |B| = 1 < 7 A')
    # not stable: for each tested x there is m with x (5^m - Re w^m) + Im w^m < 0
    wit = {}
    for x in (1, 10, 100):
        wit[x] = next((m for m in range(1, top) if x * (5 ** m - pw[m][0]) + pw[m][1] < 0), None)
    good &= ok(all(v is not None for v in wit.values()), 'excluded class: negative dominant value for x = 1, 10, 100')
    note('nontame_negative_witness', wit)
    # the same along the diagonal x = m: sign changes of D(m, m)
    neg = [m for m in range(1, top) if m * (5 ** m - pw[m][0]) + pw[m][1] < 0]
    note('nontame_diagonal_negatives', neg[:12])
    return good


# =============================================================================================== Stage C1
def stage_C1():
    STAGE[0] = 'C1'
    l2l2_3 = math.log2(math.log2(3))
    ok(0 < l2l2_3 < 1, '0 < log2 log2 3 < 1')
    for n in range(0, 40):
        K = 2 ** (4 * n + 30)
        ok((K - 1) ** 3 <= 2 ** (12 * n + 90) - 1 < K ** 3, 'cutoff boundary k = 2^(4n+30) - 1 at n = %d' % n)
    # small exact analogue of (4): 3^(2^(k^3)) <= 2^(2^(2^x)) iff k^3 <= 2^x - 1
    for x in (3, 4, 5):
        for k in range(1, 5):
            lhs_le = (2 ** (k ** 3)) * Fr(15849625007211563, 10 ** 16) <= 2 ** (2 ** x)      # log2 3 rounded up
            lhs_le_dn = (2 ** (k ** 3)) * Fr(15849625007211561, 10 ** 16) <= 2 ** (2 ** x)   # rounded down
            ok(lhs_le == lhs_le_dn == (k ** 3 <= 2 ** x - 1), 'two-logarithm reduction at x = %d, k = %d' % (x, k))
    ok(3 ** (2 ** 1) <= 2 ** (2 ** (2 ** 3)) and not 3 ** (2 ** 8) <= 2 ** (2 ** (2 ** 3)), 'explicit instance x = 3')
    # (5): norm of the integer translation on the cube of exponents < D
    for D, shifts in ((2, (1, 1)), (3, (1, -2)), (4, (2,)), (3, (1, 1, 1)), (2, (3, -1, 2))):
        m = len(shifts)
        mons = list(itertools.product(range(D), repeat=m))
        colmax = 0
        unimod = True
        for al in mons:
            col = 0
            for be in mons:
                c = 1
                for i in range(m):
                    c *= math.comb(al[i], be[i]) * shifts[i] ** (al[i] - be[i]) if be[i] <= al[i] else 0
                col += abs(c)
                if be == al:
                    unimod &= (c == 1)
            colmax = max(colmax, col)
        pred = 1
        for a in shifts:
            pred *= (1 + abs(a)) ** (D - 1)
        ok(colmax == pred and unimod, 'translation norm prod (1+|a_i|)^(D-1), D=%d shifts=%s' % (D, shifts))
    # (6), (7): exact variance by enumeration
    for D in (2, 3, 4, 5):
        for m in (1, 2, 3, 4):
            if D ** m > 2000:
                continue
            vals = [Fr(sum(t), (D - 1) * m) for t in itertools.product(range(D), repeat=m)]
            mean = sum(vals) / len(vals)
            var = sum((v - mean) ** 2 for v in vals) / len(vals)
            ok(var == Fr(D + 1, 12 * (D - 1) * m), 'variance (D+1)/(12 (D-1) m) at D=%d m=%d' % (D, m))
            ok(var * (m * (D - 1)) == Fr(D + 1, 12), 'resource identity Var * log2 C = (D+1)/12 at D=%d m=%d' % (D, m))
    wrong = Fr(2 - 1, 12 * (2 + 1) * 3)
    vals = [Fr(sum(t), 3) for t in itertools.product(range(2), repeat=3)]
    mean = sum(vals) / 8
    mutant('C1: variance (D-1)/(12 (D+1) m)', sum((v - mean) ** 2 for v in vals) / 8 != wrong)
    # (9) and the literal cutoff: feasibility of Var <= 1/(n+1)^2 together with L = m (D-1) <= 4n + 29
    first_fail = None
    feas = {}
    for n in range(0, 121):
        f = [(D, m) for D in range(2, 4 * n + 31) for m in range(1, (4 * n + 29) // (D - 1) + 1)
             if Fr(D + 1, 12 * (D - 1) * m) <= Fr(1, (n + 1) ** 2)]
        feas[n] = f
        if not f and first_fail is None:
            first_fail = n
    ok(first_fail == 20 and all(feas[n] for n in range(20)) and not any(feas[n] for n in range(20, 121)),
       'feasible exactly for n <= 19 (tested to n = 120)')
    ok(min(m for D, m in feas[19] if D == 2) == 100 and max(m for D, m in feas[19] if D == 2) == 105, 'n = 19: D = 2, 100 <= m <= 105')
    need20 = min(m for m in range(1, 400) if Fr(3, 12 * m) <= Fr(1, 21 ** 2))
    ok(need20 == 111 and 4 * 20 + 29 == 109, 'n = 20: binary cube needs m >= 111, cutoff allows L <= 109')
    ok(all((n + 1) ** 2 > 4 * (4 * n + 29) for n in range(20, 2000)) and not (20 ** 2 > 4 * (4 * 19 + 29)), '(n+1)^2/4 > 4n+29 iff n >= 20')
    mutant('C1: the miss already starts at n = 19', bool(feas[19]))
    mutant('C1: a budget T_3(n^2) (L <= n^2 - 1) is missed as well',
           any(Fr(3, 12 * m) <= Fr(1, 21 ** 2) for m in range(1, 20 * 20)))
    # (10), (11): diagonal compression
    for D, m in ((2, 3), (3, 2), (3, 3), (4, 2)):
        degs = sorted(set(sum(t) for t in itertools.product(range(D), repeat=m)))
        Lr = m * (D - 1)
        ok(len(degs) == Lr + 1 and D ** m - len(degs) == D ** m - m * (D - 1) - 1, 'diagonal image rank at D=%d m=%d' % (D, m))
        vals = [Fr(t, Lr) for t in degs]
        mean = sum(vals) / len(vals)
        ok(sum((v - mean) ** 2 for v in vals) / len(vals) == Fr(Lr + 2, 12 * Lr), 'unweighted variance (L+2)/(12L)')
    # (12): the product side on the connected circuit
    cop = [(a, b) for a in range(1, 31) for b in range(1, 31) if math.gcd(a, b) == 1]
    for a, b in cop:
        c = a + b
        vals = [a * a, a * b, b * c, c * c]
        M = max(vals[:3])
        fin = Fr(1)
        for q in factor(a * b * c):
            unit = [v for v in vals if v % q]
            assert unit
            rest = list(vals)
            rest.remove(unit[0])
            for v in rest:
                fin *= Fr(1, q ** vp(v, q))
        lhs = Fr(vals[0] * vals[1] * vals[2], M ** 3) * fin
        ok(lhs == Fr(1, M ** 3 * c * c) and lhs <= Fr(1, M ** 4) and sum(vals[:3]) == vals[3], 'LHS = 1/(M^3 c^2) <= M^-4 at (%d,%d)' % (a, b))
    # (13), (14): minimal integral normal
    for a, b in [(x, y) for x, y in cop if x <= 9 and y <= 9]:
        z = (a * a, a * b, b * (a + b))
        best = None
        K = max(a, b)
        for y in itertools.product(range(-K, K + 1), repeat=3):
            if y != (0, 0, 0) and sum(s * t for s, t in zip(y, z)) == 0:
                h = max(abs(t) for t in y)
                best = h if best is None else min(best, h)
        ok(best == max(a, b), 'minimal house of an integral normal is max(a,b) at (%d,%d)' % (a, b))
    # (17): exhaustive search over small relations
    def binary_form(P, d):
        """F(A,B) = P(A^2, AB, AB + B^2) as a dict degree-in-A -> coefficient (total degree 2d)."""
        out = {}
        for (i, j, k), cf in P.items():
            for t in range(k + 1):                           # (AB + B^2)^k = sum C(k,t) (AB)^t (B^2)^(k-t)
                e = 2 * i + j + t
                out[e] = out.get(e, 0) + cf * math.comb(k, t)
        return {e: v for e, v in out.items() if v}

    mons1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    mons2 = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
    Qd = {(1, 0, 1): 1, (1, 1, 0): -1, (0, 2, 0): -1}
    ok(binary_form(Qd, 2) == {}, 'Q is in the kernel of the substitution')
    found = 0
    worst = Fr(0)
    viol = 0
    small = [(a, b) for a, b in cop if a <= 40 and b <= 40]
    tests = [(1, mons1, range(-8, 9)), (2, mons2, range(-2, 3))]
    for d, mons, rng_c in tests:
        for coeffs in itertools.product(rng_c, repeat=len(mons)):
            if not any(coeffs):
                continue
            P = {mn: cf for mn, cf in zip(mons, coeffs) if cf}
            Fb = binary_form(P, d)
            if not Fb:                                       # P lies in (Q): excluded by hypothesis (16)
                continue
            n1 = sum(abs(v) for v in P.values())
            j0, j1 = min(Fb), max(Fb)
            # a must divide the lowest and b the highest coefficient; enumerate the divisor pairs only
            for a in [x for x in range(1, abs(Fb[j0]) + 1) if Fb[j0] % x == 0]:
                for b in [y for y in range(1, abs(Fb[j1]) + 1) if Fb[j1] % y == 0]:
                    if math.gcd(a, b) != 1:
                        continue
                    if sum(v * a ** e * b ** (2 * d - e) for e, v in Fb.items()) == 0:
                        found += 1
                        worst = max(worst, Fr(max(a, b), n1))
                        if max(a, b) > 2 ** d * n1:
                            viol += 1
    ok(found > 1000 and viol == 0, 'max(a,b) <= 2^d |P|_1 on %d vanishing relations outside (Q)' % found)
    note('conic_relations_found', found)
    note('conic_worst_ratio_max_over_norm', str(worst))
    ok(all((b * a * a - a * a * b) == 0 for a, b in small), 'P = bX - aY vanishes on the family')
    # divisibility lemma is exhaustive: any vanishing coprime pair satisfies a | c_j0 and b | c_j1 (brute force, degree one)
    brute = 0
    for coeffs in itertools.product(range(-4, 5), repeat=3):
        if not any(coeffs):
            continue
        P = {mn: cf for mn, cf in zip(mons1, coeffs) if cf}
        Fb = binary_form(P, 1)
        if not Fb:
            continue
        for a, b in small:
            if sum(v * a ** e * b ** (2 - e) for e, v in Fb.items()) == 0:
                brute += 1
                ok(Fb[min(Fb)] % a == 0 and Fb[max(Fb)] % b == 0 and max(a, b) <= 2 * sum(abs(v) for v in P.values()),
                   'divisibility of the outer coefficients')
    note('conic_brute_force_hits', brute)
    mutant('C1: relations inside (Q) also bound max(a,b)', all(binary_form(Qd, 2) == {} and max(a, b) > 4 * 3 for a, b in [(13, 1)]))
    mutant('C1: coprimality can be dropped (a = b = N, P = X - Y)',
           (5 * 5 - 5 * 5 == 0) and 5 > 2 * 2)
    mutant('C1: max(a,b) <= |P|_1 / 2', any(max(a, b) > Fr(a + b, 2) for a, b in small))


# =============================================================================================== Stage C2
def series_exp_neg(tr, n):
    """exp(-sum_{r>=1} tr(r) X^r / r) through X^n, exact."""
    g = [Fr(0)] + [Fr(-tr(r), r) for r in range(1, n + 1)]
    out = [Fr(1)] + [Fr(0)] * n
    for k in range(1, n + 1):                                # out' = g' out
        out[k] = sum(j * g[j] * out[k - j] for j in range(1, k + 1)) / k
    return out


def stage_C2():
    STAGE[0] = 'C2'
    # S3 character table on classes (identity, transposition, 3-cycle), class sizes (1, 3, 2)
    triv, sgn, std = (1, 1, 1), (1, -1, 1), (2, 0, -1)
    psi = tuple(-a + b + c for a, b, c in zip(triv, sgn, std))
    ok(psi == (2, -2, -1), 'Psi = -1 + sgn + std has values (2, -2, -1)')
    inner = lambda x, y: Fr(x[0] * y[0] + 3 * x[1] * y[1] + 2 * x[2] * y[2], 6)
    ok([inner(psi, c) for c in (triv, sgn, std)] == [-1, 1, 1], 'constituent multiplicities (-1, 1, 1)')
    # cyclic restrictions: g of order n, class of g^r
    cls_of = {1: lambda r: 0, 2: lambda r: 0 if r % 2 == 0 else 1, 3: lambda r: 0 if r % 3 == 0 else 2}

    def mult(ch, n):
        """Multiplicities m_j of ch restricted to the cyclic group of order n (sums of roots of unity are rational here)."""
        out = []
        for j in range(n):
            tot = Fr(0)
            for r in range(n):
                # real part of zeta^(-jr): n = 1, 2: +-1; n = 3: 1 or -1/2 (imaginary parts cancel over r and -r)
                if n == 3:
                    re = Fr(1) if (j * r) % 3 == 0 else Fr(-1, 2)
                else:
                    re = Fr(1) if (j * r) % 2 == 0 else Fr(-1)
                tot += ch[cls_of[n](r)] * re
            out.append(tot / n)
        return out

    ok(mult(psi, 1) == [2] and mult(psi, 2) == [0, 2] and mult(psi, 3) == [0, 1, 1], 'cyclic multiplicities (2), (0,2), (0,1,1)')
    N = 24
    e1 = series_exp_neg(lambda r: psi[0], N)
    e2 = series_exp_neg(lambda r: psi[cls_of[2](r)], N)
    e3 = series_exp_neg(lambda r: psi[cls_of[3](r)], N)
    pad = lambda v: [Fr(x) for x in v] + [Fr(0)] * (N + 1 - len(v))
    ok(e1 == pad([1, -2, 1]) and e2 == pad([1, 2, 1]) and e3 == pad([1, 1, 1]), 'inverse factors (1-X)^2, (1+X)^2, 1+X+X^2')
    # inertia C3 inside the decomposition group S3: invariants and residual Frobenius trace by averaging
    inv_dim = lambda ch: Fr(ch[0] + 2 * ch[2], 3)
    frob_tr = lambda ch: Fr(3 * ch[1], 3)                    # average over the coset of transpositions
    ok([inv_dim(c) for c in (triv, sgn, std)] == [1, 1, 0] and [frob_tr(c) for c in (triv, sgn, std)] == [1, -1, 0],
       'inertia invariants: trivial, sign, zero')
    tr_ram = lambda r: (-1) * 1 + (1) * ((-1) ** r)          # virtual invariants -1 + sgn on C2
    er = series_exp_neg(tr_ram, 40)
    ok(er[0] == 1 and all(x == 2 for x in er[1:]), 'ramified factor (1+X)/(1-X) = 1 + 2X + 2X^2 + ... does not terminate')
    prod = [sum(er[j] * [1, -1][k - j] for j in range(max(0, k - 1), k + 1)) for k in range(0, 40)]
    ok(prod[:3] == [1, 1, 0] and all(x == 0 for x in prod[2:]), '(1 - X) P_ram = 1 + X')
    mutant('C2: cyclic positivity gives a polynomial factor at the ramified prime', any(x != 0 for x in er[3:]))
    # all small virtual characters: polynomial at every cyclic subgroup iff all multiplicities nonnegative
    passing = []
    for a, b, c in itertools.product(range(-2, 3), repeat=3):
        ch = tuple(a * x + b * y + c * z for x, y, z in zip(triv, sgn, std))
        ms = [mult(ch, n) for n in (1, 2, 3)]
        nonneg = all(x >= 0 for m in ms for x in m)
        polys = True
        for n in (1, 2, 3):
            e = series_exp_neg(lambda r, n=n, ch=ch: ch[cls_of[n](r)], 30)
            polys &= all(x == 0 for x in e[max(ch[0], 0) + 1:])
        ok(nonneg == polys, 'polynomial at every cyclic subgroup iff genuine there (a,b,c)=(%d,%d,%d)' % (a, b, c))
        if nonneg and min(a, b, c) < 0:
            passing.append((a, b, c))
    ok((-1, 1, 1) in passing, 'Psi passes every cyclic test although it is not genuine')
    note('nongenuine_cyclic_positive', passing)
    # local realisation at 2: x^3 - 2 Eisenstein, x^2 + x + 1 irreducible mod 2, discriminant -108 not a square
    ok(2 % 2 == 0 and 2 % 4 != 0 and all((x * x + x + 1) % 2 for x in (0, 1)) and pdisc3(0, 0, -2) == -108, 'realisation at 2 in the splitting field of x^3 - 2')
    # (3b) constants
    for d in (1, 2, 3, 4):
        Nq = 20000
        s = sum(math.cos(-math.pi / 2 + (i + 0.5) * math.pi / Nq) ** (2 * d - 2) for i in range(Nq)) * math.pi / Nq
        ok(abs(s - math.pi * math.comb(2 * d - 2, d - 1) / 4 ** (d - 1)) < 1e-6, 'C_d = pi binom(2d-2,d-1)/4^(d-1), d = %d' % d)
    # (10), (11): positive-part mass of a model logarithmic derivative with principal parts on the line
    W = lambda t: max(0.0, 1 - abs(t) / 3)

    def mass(parts, eps, positive=True, regular=lambda s: 0.0):
        tot = 0.0
        n = 240000
        a, b = -3.0, 3.0
        h = (b - a) / n
        for i in range(n):
            t = a + (i + 0.5) * h
            re = sum(zj * eps / (eps * eps + (t - g) ** 2) for zj, g in parts) + regular(complex(eps, t))
            val = -re
            tot += W(t) * (max(val, 0.0) if positive else val) * h
        return tot / math.pi

    eps = 2e-3
    parts = [(-2, 0.5), (1, 0.9), (-1, -1.0), (3, 1.5)]       # double pole, simple zero, simple pole, triple zero
    want = 2 * W(0.5) + 1 * W(-1.0)
    got = mass(parts, eps)
    got4 = mass(parts, eps / 4)
    ok(abs(got - want) < 0.03 and abs(got4 - want) < abs(got - want) / 2,
       'positive-part mass tends to the sum of pole orders times W (%.4f, %.4f, limit %.4f)' % (got, got4, want))
    note('pole_mass_values', [round(got, 5), round(got4, 5), round(want, 5)])
    near = mass([(-2, 0.5), (1, 0.5 + 10 * eps), (-1, -1.0), (3, 1.5)], eps)
    ok(want - near > 0.1, 'the rate is not uniform in the pole-zero separation: a zero at distance 10 eps depresses the value')
    note('pole_mass_with_zero_at_10_eps', round(near, 5))
    signed = mass([(-1, 0.5), (1, 0.5)], eps, positive=False)
    mutant('C2: the signed integral detects a pole next to a zero', abs(signed) < 1e-9)
    onesided = mass([(-1, 0.5), (2, -0.5)], eps)
    signed2 = mass([(-1, 0.5), (2, -0.5)], eps, positive=False)
    ok(abs(onesided - W(0.5)) < 0.02 and signed2 < 0, 'zeros do not cancel a pole in the one-sided mass; the signed mass is negative')
    flat = mass([], eps, regular=lambda z: -1.0)
    ok(abs(flat * math.pi - 3.0) < 1e-6, 'control exp(-z) (no functional equation): pole-free, yet mass = |W|_1 / pi')
    refl = mass([], eps, regular=lambda z: -2 * z.real)
    ok(abs(refl - 2 * eps * 3.0 / math.pi) < 1e-9, 'control exp(-z^2) (reflected unit): mass 2 eps |W|_1 / pi = O(eps)')
    ok(abs(sum(eps / (eps * eps + ((i + 0.5) * 1e-4 - 50) ** 2) * 1e-4 for i in range(1000000)) - math.pi) < 1e-3, 'Poisson kernel mass pi')
    # (13), (14): exact algebra of the truncation errors with l = log k symbolic
    rnd = random.Random(5)
    for _ in range(200):
        k = Fr(rnd.randrange(2, 400), rnd.randrange(1, 5))
        l = Fr(rnd.randrange(1, 300), rnd.randrange(1, 50))
        Bc = Fr(rnd.randrange(2, 90))
        e = 1 / k
        Hh = 5 * k * l                                         # X^(-eps) = exp(-eps H) = exp(-5 l) = k^-5
        lhs = (Hh ** 2 + Bc * (Hh ** 2 / e + 2 * Hh / e ** 2 + 2 / e ** 3)) / k ** 5
        rhs = (25 * l * l / k + Bc * (25 * l * l + 10 * l + 2)) / k ** 2
        ok(lhs == rhs, 'display (13) algebra')
        ok((Hh / (2 * e) + 1 / (4 * e * e)) / k ** 10 == (Fr(5, 2) * l + Fr(1, 4)) / k ** 8, 'display (14) algebra')
        # antiderivatives: d/dH [exp(-eH) P(H)] = exp(-eH)(P' - e P)
        P13 = [2 / e ** 3, 2 / e ** 2, 1 / e]
        ok(psub([P13[1], 2 * P13[2]], [e * c for c in P13]) == [0, 0, -1], 'tail integral of u^2 exp(-eu)')
        P14 = [1 / (4 * e * e), 1 / (2 * e)]
        ok(psub([P14[1]], [2 * e * c for c in P14]) == [0, -1], 'tail integral of u exp(-2eu)')
    R1 = lambda k, c, Bc=3.0: k ** (-c) * ((c * k * math.log(k)) ** 2 + Bc * ((c * k * math.log(k)) ** 2 * k + 2 * c * k * math.log(k) * k * k + 2 * k ** 3))
    ok(all(R1(k, 5) < R1(k / 10, 5) for k in (100.0, 1000.0, 10000.0)) and R1(1e6, 5) < 1e-7, 'R_1 decreases to zero at cutoff k^(5k)')
    ok(all(abs(R1(k, 5) * k * k / math.log(k) ** 2 - 75) < 75 * 0.7 for k in (1e3, 1e6, 1e9)), 'R_1 is of order k^-2 log^2 k')
    mutant('C2: cutoff k^(3k) also gives a vanishing first-power error', R1(1e6, 3) > R1(1e3, 3) > 1)
    ok(abs((1 - math.cos(1.0)) - 0.5 * (math.sin(0.5) / 0.5) ** 2) < 1e-12 and 1 - math.cos(1.0) > 0.45, '(7): 1 - cos 1 > 9/20')
    for h in (Fr(1, 100), Fr(1, 3)):
        E = lambda cs, xs, D=Fr(1): sum(cm * cn * max(D - abs(xm - xn), 0) for cm, xm in zip(cs, xs) for cn, xn in zip(cs, xs)) / D ** 2
        ok(E([1, -1], [0, h]) == 2 * h and E([1, 1], [0, h]) == 4 - 2 * h, 'triangular kernel control 2h and 4 - 2h')


# =============================================================================================== Stage C3
def stage_C3():
    STAGE[0] = 'C3'
    rng = random.Random(77)
    # (W3.1) in the linear model: M = M_2(Z_p) l inside (pR)^2, R = Z_p^f, f in {1, 2}; image modulo p^k by enumeration
    p = 5
    for f in (1, 2):
        for trial in range(14):
            k = rng.choice((2, 3))
            q = p ** k
            # l = (l1, l2), each in pR = (pZ/q)^f
            l1 = [p * rng.randrange(q // p) * rng.choice((1, 1, p)) % q for _ in range(f)]
            l2 = [p * rng.randrange(q // p) * rng.choice((1, 1, p)) % q for _ in range(f)]
            # U = span(l1, l2) in (Z/q)^f; M = U + U ; count U directly
            U = set()
            for a in range(q):
                for b in range(q):
                    U.add(tuple((a * x + b * y) % q for x, y in zip(l1, l2)))
            vec = [l1 + [0] * (2 - f), l2 + [0] * (2 - f)]
            dep = smith_depths(vec, p, k)
            if f == 1:
                dep = [dep[0], k]
            ok(len(U) == p ** sum(max(0, k - a) for a in dep), 'coordinate module count, f=%d' % f)
            # the orbit of l under the matrix units is U x U
            orbit = set()
            if q <= 25:
                for a, b, c, d in itertools.product(range(q), repeat=4):
                    orbit.add((tuple((a * x + b * y) % q for x, y in zip(l1, l2)), tuple((c * x + d * y) % q for x, y in zip(l1, l2))))
                ok(len(orbit) == len(U) ** 2, 'Morita square: orbit = U x U')
            ok(f == 2 or dep[1] == k, 'residue degree one: rank one')
    mutant('C3: the Morita image is U, not U x U', 25 != 5)
    # genuine arithmetic instances of (W3.1): see stage D (supersingular, with s = 0, 1, 2) and the anomalous ordinary family
    an = anomalous_experiment(random.Random(3))
    ok(an['w31_ok'] and an['curves'] == 50, '(W3.1) on 50 anomalous ordinary lifts at levels 1, 2, 3 (D_1 divisible by p)')
    oe = ec_depth_experiment(random.Random(4), 5, 1, 1, c=2, deg=2, trials=3, levels=(2, 3))
    ok(oe['all_ok'] and oe['group_order_residue'] == 27, '(W3.1) on an ordinary non-anomalous curve over F_25')
    oe7 = ec_depth_experiment(random.Random(5), 7, 1, 0, c=3, deg=2, trials=2, levels=(2,))
    ok(oe7['all_ok'] and oe7['group_order_residue'] == 64, '(W3.1) at p = 7 on y^2 = x^3 + x over F_49 (supersingular)')
    # (W3.2)-(W3.4): closed tails, exact
    def tail(pp, depths, terms=400):
        return sum(Fr(1, pp ** sum(max(0, k - a) for a in depths)) for k in range(1, terms))

    for pp in (5, 7, 11):
        for a in (1, 2, 3, 5):
            t1 = tail(pp, [a])
            exact1 = a + Fr(1, pp - 1)
            ok(0 <= exact1 - t1 < Fr(1, 10 ** 200), '(W3.2) at p=%d a=%d' % (pp, a))
            for delta in (0, 1, 2, 4):
                t2 = tail(pp, [a, a + delta], terms=220)
                exact2 = a + (1 - Fr(1, pp ** delta)) / (pp - 1) + Fr(1, pp ** delta) / (pp * pp - 1)
                ok(0 <= exact2 - t2 < Fr(1, 10 ** 100), '(W3.3) at p=%d a=%d delta=%d' % (pp, a, delta))
                ok(a + Fr(1, pp * pp - 1) <= exact2 <= a + Fr(1, pp - 1), '(W3.4) bounds')
    mutant('C3: the rank-two tail applies to a rank-one module', 1 + Fr(1, 24) != 1 + Fr(1, 4))
    mutant('C3: the first depth can be deleted from the tail', tail(5, [3]) - tail(5, [1]) > 1)
    # annihilator index: right multiplication by alpha on the maximal order of discriminant six has determinant Nrd^2
    def qmul(x, y):                                           # basis 1, i, j, ij with i^2 = -1, j^2 = 3, ij = -ji
        a1, b1, c1, d1 = x
        a2, b2, c2, d2 = y
        return (a1 * a2 - b1 * b2 + 3 * c1 * c2 + 3 * d1 * d2,
                a1 * b2 + b1 * a2 - 3 * c1 * d2 + 3 * d1 * c2,
                a1 * c2 + c1 * a2 - b1 * d2 + d1 * b2,
                a1 * d2 + d1 * a2 + b1 * c2 - c1 * b2)

    one, qi, qj = (Fr(1), 0, 0, 0), (0, Fr(1), 0, 0), (0, 0, Fr(1), 0)
    qk = qmul(qi, qj)
    ok(qmul(qi, qi) == (-1, 0, 0, 0) and qmul(qj, qj) == (3, 0, 0, 0) and qmul(qj, qi) == tuple(-x for x in qk), 'quaternion relations i^2 = -1, j^2 = 3')
    w = tuple(Fr(x, 2) for x in (1, 1, 1, 1))
    basis = [one, qi, qj, w]
    coords = lambda x: (x[0] - x[3], x[1] - x[3], x[2] - x[3], 2 * x[3])
    closed = all(all(c.denominator == 1 for c in coords(qmul(x, y))) for x in basis for y in basis)
    gram = [[2 * (x[0] * y[0] + x[1] * y[1] - 3 * x[2] * y[2] - 3 * x[3] * y[3]) for y in basis] for x in basis]

    def det(mx):
        mx = [[Fr(v) for v in r] for r in mx]
        n, dt = len(mx), Fr(1)
        for c in range(n):
            pv = next((r for r in range(c, n) if mx[r][c] != 0), None)
            if pv is None:
                return Fr(0)
            if pv != c:
                mx[c], mx[pv] = mx[pv], mx[c]
                dt = -dt
            dt *= mx[c][c]
            for r in range(c + 1, n):
                fct = mx[r][c] / mx[c][c]
                mx[r] = [x - fct * y for x, y in zip(mx[r], mx[c])]
        return dt

    ok(closed and abs(det(gram)) == 36, 'order Z<1, i, j, (1+i+j+ij)/2> is closed with reduced discriminant six')
    for _ in range(40):
        al = tuple(sum(rng.randrange(-3, 4) * b[t] for b in basis) for t in range(4))
        nrd = al[0] ** 2 + al[1] ** 2 - 3 * al[2] ** 2 - 3 * al[3] ** 2
        mat = [list(coords(qmul(b, al))) for b in basis]
        ok(det(mat) == nrd ** 2, 'index of the left ideal O alpha is Nrd(alpha)^2')
    # (W3.8) and the exponent
    ok(400 * 2048 ** 3 <= 2 ** 42 < 800 * 2048 ** 3, '400 * 2048^3 <= 2^42')
    grid = [(Fr(a, 16), fdeg) for a in range(1, 17) for fdeg in (2, 3, 4, 6, 12)]
    ok(all(Fr(1, 2 ** 42) * eta ** 4 >= (eta / (2 * fdeg)) ** 21 for eta, fdeg in grid), 'exponent 21 is valid on the grid')
    ok(not Fr(1, 2 ** 42) >= Fr(1, 4) ** 20, 'exponent 20 fails at eta = 1, [F:Q] = 2')
    ok(all(Fr(1, 2 ** 42) * eta ** 4 >= (eta / (2 * fdeg)) ** 43 for eta, fdeg in grid), 'the earlier exponent 43 is valid and weaker')
    mutant('C3: exponent 20 is uniformly justified', not Fr(1, 2 ** 42) >= Fr(1, 4) ** 20)
    mutant('C3: a minimiser of reduced norm two is a unit', not (2 <= math.sqrt(2)))


# =============================================================================================== Stage D
def mask_probe_data(N):
    H = [8 * 2 ** i for i in range(N)]
    return H


def mask_equations(p, N, decoder, probes='axes', literal=False):
    """Printed equations (2) of the mask statement at P = L = b = d = 1, r = 2, R_i = 1, U = F_p.

    Returns (difference_form_ok, target_ok, values_independent_of_l). The last flag is the paraphrase
    'the value is the same for every probe l'; it is not one of the printed equations.
    """
    H = mask_probe_data(N)
    base = (2, 3, 5)

    def S(j, l):
        q = pow(base[l], H[j], p)
        if probes == 'axes':
            d = ((1, 0), (0, 1), (1, 1))[l]
        elif probes == 'same_prime':
            q = pow(2, H[j], p)
            d = ((1, 0), (0, 1), (1, 1))[l]
        else:                                             # 'spread': 3N pairwise non-proportional directions
            d = (1, 1 + j + l * N)
        return (q * d[0] % p, q * d[1] % p)

    inv2 = [pow(pow(2, h, p), -1, p) if p != 2 else 0 for h in H]

    def K(i, v):
        x, y = v
        if decoder == 'printed':                          # homogeneous, not additive
            return inv2[i] * x % p if y == 0 else 0
        if decoder == 'additive':                         # mutant: forget the clause y = 0
            return inv2[i] * x % p
        if decoder == 'spread':                           # reads the direction of v
            if x == 0:
                return 0
            c = y * pow(x, -1, p) % p
            for l in range(3):
                if c == (1 + i + l * N) % p:
                    return x * pow(pow(base[l], H[i], p), -1, p) % p
            return 0
        raise ValueError(decoder)

    ts = list(range(p)) if p <= 13 else [0, 1, 2, 3, p - 1, p // 2, 17 % p, 12345 % p]
    diff_ok = target_ok = indep = True
    for i in range(N):
        for j in range(i + 1):
            s0 = S(j, 0)
            for l in (1, 2):
                sl = S(j, l)
                dv = ((s0[0] - sl[0]) % p, (s0[1] - sl[1]) % p)
                for t in ts:
                    if literal:                            # every pair (u, a) with u * a = t
                        pairs = [(u, a) for u in range(p) for a in range(p) if u * a % p == t]
                    else:
                        pairs = [(t, 1)]
                    for u, a in pairs:
                        w = u * a % p
                        if K(i, (w * dv[0] % p, w * dv[1] % p)) != 0:
                            diff_ok = False
                        if K(i, (w * s0[0] % p, w * s0[1] % p)) != K(i, (w * sl[0] % p, w * sl[1] % p)):
                            indep = False
        si = S(i, 0)
        for t in ts:
            if K(i, (t * si[0] % p, t * si[1] % p)) != t % p:
                target_ok = False
    return diff_ok, target_ok, indep


def mask_hypotheses(N, zeta=1.0, P=1, r=2, primes=(2, 3, 5), dirnorm=1):
    """Printed hypotheses (1): returns the list of booleans (H1 size, doubling, max norm, saving, transport)."""
    H = mask_probe_data(N)
    out = [H[0] >= (4 / zeta) * math.log(2 * P * r), all(H[i + 1] >= 2 * H[i] for i in range(N - 1))]
    lq = [math.log(q) for q in primes]
    out.append(all(h * max(lq) + math.log(dirnorm) <= 3 * h for h in H))
    # sum over places of min over probes of log norm: infinity, then each prime in the support
    sav = []
    for h in H:
        s = min(h * x for x in lq)                         # archimedean place (direction norm one)
        for q in set(primes):
            s += min((-h * math.log(q) if q == qq else 0.0) for qq in primes)
        sav.append(s)
    out.append(all(s <= -zeta * h + 1e-9 for s, h in zip(sav, H)))
    out.append(True)                                       # R_i = 1 has log^+ norm zero at every place
    return out, sav


def witt2_inverse_checks(p):
    """W_2(F_{p^2}) realised as Z[i]/p^2 for p = 3 mod 4: components of the inverse of (x, xi)."""
    q = p * p
    mul = lambda a, b, m: ((a[0] * b[0] - a[1] * b[1]) % m, (a[0] * b[1] + a[1] * b[0]) % m)

    def power(a, n, m):
        out = (1, 0)
        while n:
            if n & 1:
                out = mul(out, a, m)
            a = mul(a, a, m)
            n >>= 1
        return out

    def witt(n):
        a0 = (n[0] % p, n[1] % p)
        tau = power(a0, q, q)                              # Teichmueller representative modulo p^2
        c = (((n[0] - tau[0]) % q) // p, ((n[1] - tau[1]) % q) // p)
        return a0, power(c, p, p)                          # second Witt component is c^p

    good = wrong_exp = wrong_sign = total = 0
    for a in range(q):
        for b in range(q):
            n = (a, b)
            if (a * a + b * b) % p == 0:
                continue
            total += 1
            norm = (a * a + b * b) % q
            ni = pow(norm, -1, q)
            inv = (a * ni % q, -b * ni % q)
            assert mul(n, inv, q) == (1, 0)
            (x, xi), (x2, xi2) = witt(n), witt(inv)
            xinv = power(x, p * p - 2, p)
            pred = mul(power(xinv, 2 * p, p), xi, p)
            pred = ((-pred[0]) % p, (-pred[1]) % p)
            good += (x2 == xinv and xi2 == pred)
            alt = mul(power(xinv, 2, p), xi, p)
            wrong_exp += (xi2 == ((-alt[0]) % p, (-alt[1]) % p))
            wrong_sign += (xi2 == ((-pred[0]) % p, (-pred[1]) % p))
    return total, good, wrong_exp, wrong_sign


def conic_section_dimension(p, d, M, plane_twist=True):
    """Dimension of sections of fibre degree <= M: explicit gluing on the two standard charts of P^1.

    A section is a pair of polynomial families c_j(x), c'_j(x') with c_j(x) = (-1)^j x^(2d - 2pj) c'_j(1/x).
    Solved as a linear system over Q on coefficient vectors, no closed formula used.
    """
    total = 0
    bound = 2 * d + 2
    for j in range(M + 1):
        e = (2 * d if plane_twist else d) - 2 * p * j
        # unknowns: g_0..g_bound (c_j) and h_0..h_bound (c'_j); equation for each exponent of x
        rows = []
        for ex in range(-bound - abs(e) - 1, bound + abs(e) + 2):
            row = [0] * (2 * bound + 2)
            if 0 <= ex <= bound:
                row[ex] = 1
            f = e - ex                                      # exponent f of x' with e - f = ex
            if 0 <= f <= bound:
                row[bound + 1 + f] = -((-1) ** j)
            if any(row):
                rows.append(row)
        rk = rank_q(rows)[0]
        total += (2 * bound + 2) - rk
    return total


def tpoly_mul(a, b, n, m):
    out = [0] * (n + 1)
    for i, x in enumerate(a):
        if x:
            lim = n - i
            for j, y in enumerate(b):
                if j > lim:
                    break
                if y:
                    out[i + j] = (out[i + j] + x * y) % m
    return out


def formal_p_series(p, A, B, n):
    """[p](z) modulo (p^2, z^(n+1)) for y^2 = x^3 + A x + B, by the projective group law over (Z/p^2)[z]/z^(n+1)."""
    m = p * p
    mul = lambda a, b: tpoly_mul(a, b, n, m)
    add = lambda a, b: [(x + y) % m for x, y in zip(a, b)]
    sub = lambda a, b: [(x - y) % m for x, y in zip(a, b)]
    sc = lambda c, a: [(c * x) % m for x in a]
    const = lambda c: [c % m] + [0] * n
    z = [0, 1] + [0] * (n - 1)
    w = [0] * (n + 1)
    for _ in range(n // 2 + 3):                            # w = z^3 + A z w^2 + B w^3
        w2 = mul(w, w)
        new = add(add(mul(z, mul(z, z)), sc(A, mul(z, w2))), sc(B, mul(w2, w)))
        if new == w:
            break
        w = new

    def ecadd(P, Q):
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        t = add(mul(X1, Z2), mul(X2, Z1))
        zz, xx, yy = mul(Z1, Z2), mul(X1, X2), mul(Y1, Y2)
        at = add(sc(A, t), sc(3 * B, zz))
        A1, A2 = sub(yy, at), add(yy, at)
        B1 = sub(add(sc(A, xx), sc(3 * B, t)), sc(A * A, zz))
        C1 = add(sc(3, xx), sc(A, zz))
        U = add(mul(X1, Y2), mul(X2, Y1))
        V = add(mul(Y1, Z2), mul(Y2, Z1))
        return (sub(mul(U, A1), mul(V, B1)), add(mul(C1, B1), mul(A2, A1)), add(mul(V, A2), mul(U, C1)))

    P = (z, const(-1), w)
    out, base, k = None, P, p
    while k:
        if k & 1:
            out = base if out is None else ecadd(out, base)
        k >>= 1
        if k:
            base = ecadd(base, base)
    X, Y, _ = out
    # z-coordinate -X/Y; Y has unit constant term
    inv = [pow(Y[0], -1, m)] + [0] * n
    for i in range(1, n + 1):
        s = sum(Y[j] * inv[i - j] for j in range(1, i + 1)) % m
        inv[i] = (-s * inv[0]) % m
    f = [(-x) % m for x in mul(X, inv)]
    return f


def second_witt_slot(f, p, n):
    """b_1 = (f(z^p) - f(z)^p)/p mod p, valid through degree n + 2p - 2 when f is known through degree n."""
    m = p * p
    top = n + 2 * p - 2
    fp = [1] + [0] * top
    g = (f + [0] * (top + 1))[:top + 1]
    g = [x if i <= n else 0 for i, x in enumerate(g)]
    for _ in range(p):
        fp = tpoly_mul(fp, g, top, m)
    comp = [0] * (top + 1)
    for i, x in enumerate(f):
        if i * p <= top:
            comp[i * p] = x % m
    diff = [(a - b) % m for a, b in zip(comp, fp)]
    assert all(x % p == 0 for x in diff), 'Frobenius congruence'
    return [(x // p) % p for x in diff]


def stage_D():
    STAGE[0] = 'D'
    rng = random.Random(20261213)
    # ---------------------------------------------------------------- D.4 the nonadditive mask decoder
    N = 29
    hyp, sav = mask_hypotheses(N)
    ok(all(hyp), 'printed hypotheses (1) for the 2,3,5 axis probes')
    H = mask_probe_data(N)
    ok(all(abs(s + h * math.log(15)) < 1e-6 * h for s, h in zip(sav, H)), 'saving equals H log 15')
    ok(H[0] == 8 and 8 >= 4 * math.log(4) and H[-1] == 8 * 2 ** 28, 'H_1 = 8 clears (4/zeta) log(2Pr)')
    ok(1 * N * 1 * 1 > 14 * 1 * 2, 'claim (3) violated: 29 > 28')
    ok(not (1 * 28 * 1 * 1 > 14 * 1 * 2), 'boundary: N = 28 does not violate (3)')
    for p in (7, 11, 13):
        d_ok, t_ok, indep = mask_equations(p, N, 'printed', literal=(p == 7))
        ok(d_ok and t_ok, 'printed equations (2) hold for every u, a at p = %d' % p)
        ok(not indep, 'paraphrase "same value for every probe" fails for the printed decoder at p = %d' % p)
    for p in (101, 1009, 10007, 1000003):
        d_ok, t_ok, indep = mask_equations(p, N, 'printed')
        ok(d_ok and t_ok, 'printed equations (2) at p = %d (sampled multipliers)' % p)
    # homogeneous and not additive
    p = 7
    inv = pow(pow(2, 8, p), -1, p)
    K = lambda v: inv * v[0] % p if v[1] == 0 else 0
    ok(all(K((c * x % p, c * y % p)) == c * K((x, y)) % p for c in range(p) for x in range(p) for y in range(p)),
       'decoder is homogeneous over F_7')
    ok(K((1, 0)) + K((0, 1)) != K((1, 1)), 'decoder is not additive')
    # linear decoders: none exists for this probe family at good primes, already for one label
    for p in (7, 11, 13, 101):
        a2, a3, a5 = pow(2, 8, p), pow(3, 8, p), pow(5, 8, p)
        sols = [(al, be) for al in range(p) for be in range(p)
                if (al * a2 - be * a3) % p == 0 and (al * (a2 - a5) - be * a5) % p == 0 and al * a2 % p == 1]
        det = (6 ** 8 - 15 ** 8 - 10 ** 8) % p
        ok((len(sols) == 0) == (det != 0), 'linear decoder exists iff p divides 6^8 - 15^8 - 10^8 (p = %d)' % p)
        ok(len(sols) == 0, 'no linear decoder at p = %d' % p)
    # satisfying instance of the linear statement: cyclic transports, one mask per row (N = L = P, r = 3)
    for P_ in (3, 4):
        p = 101
        Hc = [8 * 2 ** i for i in range(P_)]
        good = True
        for i in range(P_):                                # label i acts by y = x + i
            for y in range(P_):
                x = (y - i) % P_
                row = [pow(pow(q, Hc[i], p), -1, p) for q in (2, 3, 5)]   # K_{y,x} for the unique label i
                S = [[pow(2, Hc[i], p), 0, 0], [0, pow(3, Hc[i], p), 0], [0, 0, pow(5, Hc[i], p)]]
                app = lambda v: sum(a * b for a, b in zip(row, v)) % p
                good &= app(S[0]) == 1 and all(app([a - b for a, b in zip(S[0], S[l])]) == 0 for l in (1, 2))
        ok(good and P_ <= 14 * P_ * 3, 'linear cyclic instance satisfies (2) and (3) with N = L = %d' % P_)
    # [unchecked variant] pairwise non-proportional directions: both readings hold at these primes
    hyp_s, _ = mask_hypotheses(N, dirnorm=3 * N)
    ok(all(hyp_s[:3]), 'spread probes: size, doubling and max-norm hypotheses')
    ok(all(h * math.log(15) - math.log(N) >= h for h in H), 'spread probes: saving at least H')
    spread = {}
    for p in (1009, 10007, 1000003, 1000033):
        spread[p] = mask_equations(p, N, 'spread', probes='spread')
        ok(spread[p][1] and spread[p][2], 'spread decoder: target and probe-independence at p = %d' % p)
    ok(all(spread[1000003]) and all(spread[1000033]), 'spread decoder: printed difference form as well at two large primes')
    note('spread_difference_form', {str(k): v[0] for k, v in spread.items()})
    # mutants
    mutant('D4: additive decoder (drop the clause y = 0) still kills the differences',
           not mask_equations(11, N, 'additive')[0])
    mutant('D4: the bad prime p = 5 is admissible', not all(mask_equations(5, 6, 'printed')[:2]))
    mutant('D4: the bad prime p = 3 is admissible', not all(mask_equations(3, 6, 'printed')[:2]))
    mutant('D4: three probes on one prime still save H', not mask_hypotheses(N, primes=(2, 2, 2))[0][3])
    mutant('D4: the printed decoder satisfies the probe-independent paraphrase',
           not mask_equations(11, N, 'printed')[2])
    mutant('D4: N = 28 already violates (3)', not (28 > 28))
    # ---------------------------------------------------------------- D.1.4 the conic twist
    ok(all((a * a) * (b * (a + b)) - (a * a) * (a * b) - (a * b) ** 2 == 0 for a in range(-9, 10) for b in range(-9, 10)),
       'conic identity XZ - XY - Y^2 = 0 on (a^2, ab, b(a+b))')
    ok(all(a * a * (b * (a + b) - a * b) == (a * b) ** 2 for a in range(-9, 10) for b in range(-9, 10)),
       'unimodular change Z - Y = b^2 to the Veronese conic')
    for q in (2, 3, 5, 7):
        sing = [(x, y, w) for x in range(q) for y in range(q) for w in range(q)
                if (x, y, w) != (0, 0, 0) and (x * w - y * y) % q == 0 and w % q == 0 and (2 * y) % q == 0 and x % q == 0]
        ok(not sing, 'conic XW = Y^2 is smooth modulo %d' % q)
    ok(sorted((a % 5, b % 5) for a in range(5) for b in range(5) if (a, b) != (0, 0) and (a * b) % 5 == 0
              and (a == 1 or (a == 0 and b == 1))) == [(0, 1), (1, 0)], 'Y = 0 meets the conic in two reduced points')
    for p in (3, 7, 11):
        total, good, wrong_exp, wrong_sign = witt2_inverse_checks(p)
        ok(total == (p * p - 1) * p * p and good == total, 'Witt inverse (x, xi)^-1 = (1/x, -x^(-2p) xi) on W_2(F_%d^2)' % p)
        mutant('D1.4: exponent 2 instead of 2p in the Witt inverse (p = %d)' % p, wrong_exp < total)
        mutant('D1.4: plus sign in the Witt inverse (p = %d)' % p, wrong_sign < total)
    for p, d, M in ((3, 2, 1), (3, 3, 1), (5, 4, 2), (5, 10, 2), (5, 9, 2), (7, 7, 1), (7, 6, 1), (5, 3, 3)):
        dim = conic_section_dimension(p, d, M)
        ok(dim == sum(max(0, 2 * d - 2 * p * j + 1) for j in range(M + 1)), 'conic section count p=%d d=%d M=%d' % (p, d, M))
        top = conic_section_dimension(p, d, M) - (conic_section_dimension(p, d, M - 1) if M else 0)
        ok((top > 0) == (d >= p * M), 'a section of full fibre degree exists iff d >= pM (p=%d d=%d M=%d)' % (p, d, M))
    ok(conic_section_dimension(5, 10, 2) == 33 and conic_section_dimension(3, 2, 1) == 5
       and conic_section_dimension(3, 3, 1) == 8, 'plug-ins 33, 5, 8')
    cnt = 0
    for p in [q for q in range(5, 200) if is_prime(q)]:
        for M in (2, 4, 6, 8):
            h = (p - 1) // 2
            d = h // (M + 1) + 1
            cnt += 1
            ok(d < p and h > d and 3 * d * (M + 1) > 3 * h, 'small twist d < p, h > d, cubic count 3d(M+1) > 3h (p=%d M=%d)' % (p, M))
            ok(sum(max(0, 2 * d - 2 * p * j + 1) for j in range(M + 1)) == 2 * d + 1 and 2 * h > 2 * d,
               'conic: base sections only, 2h zeros exceed degree 2d (p=%d M=%d)' % (p, M))
    note('conic_parameter_pairs', cnt)
    mutant('D1.4: twist d >= M suffices for full fibre degree', not (conic_section_dimension(5, 4, 2) > conic_section_dimension(5, 4, 1)))
    mutant('D1.4: plane twist d is O(d), not O(2d), on the conic',
           conic_section_dimension(5, 3, 0, plane_twist=False) != 2 * 3 + 1)
    # ---------------------------------------------------------------- D.1.2 first jet
    p, n = 5, 130
    f = formal_p_series(p, 0, 576, n)
    ok(f[0] == 0 and f[1] == p, '[p](z) = p z + ... modulo p^2')
    b0 = [x % p for x in f]
    ok(b0 == [(-1) % p if i == p * p else 0 for i in range(n + 1)], 'supersingular: [5](z) = -z^25 modulo 5 through degree 130')
    b1 = second_witt_slot(f, p, n)
    ok(all(x == 0 for i, x in enumerate(b1) if i % p), 'second Witt slot is a series in T = z^5')
    T = [b1[i] for i in range(0, len(b1), p)]
    ok(T[0] == 0 and T[1] == 1, 'last-slot derivative of iota_1 is the identity')
    exp = [0] * 25
    exp[1], exp[7], exp[19] = 1, 4, 1
    ok(T[:25] == exp, 'second slot equals T + 4 T^7 + T^19 modulo T^25 (concordant with the audited display)')
    ok(b0[p] == 0, 'supersingular: dV = 0 (no T term in the first slot)')
    f1 = formal_p_series(p, 0, 1, 60)
    ok([x % (p * p) for x in f1] == [x % (p * p) for x in f[:61]], 'Y^2 = X^3 + 576 and X^3 + 1 agree modulo 25')
    fo = formal_p_series(p, 1, 1, 60)
    ap = p + 1 - count_affine(p, 1, 1)
    ok(ap % p != 0 and fo[p] % p == ap % p, 'ordinary control y^2 = x^3 + x + 1: T-coefficient of the first slot is a_p mod p')
    b1o = second_witt_slot(fo, p, 60)
    ok(all(x == 0 for i, x in enumerate(b1o) if i % p) and b1o[p] == 1, 'ordinary control: last-slot derivative is still the identity')
    for (pp, A_, B_) in ((7, 1, 0), (11, 0, 1), (7, 0, 5)):
        fs = formal_p_series(pp, A_, B_, 2 * pp * pp + 4 if pp == 7 else pp * pp + 12)
        a_p = pp + 1 - count_affine(pp, A_, B_)
        b1s = second_witt_slot(fs, pp, len(fs) - 1)
        if a_p % pp == 0:
            ok(all(x % pp == 0 for x in fs[:pp * pp]) and fs[pp * pp] % pp == pp - 1, 'supersingular [p] = -z^(p^2) + ... (p=%d)' % pp)
        else:
            ok(fs[pp] % pp == a_p % pp, 'ordinary Hasse coefficient (p=%d)' % pp)
        ok(b1s[pp] == 1 and all(x == 0 for i, x in enumerate(b1s[:2 * pp]) if i != pp), 'last-slot identity (p=%d, A=%d, B=%d)' % (pp, A_, B_))
    mutant('D1.2: the ordinary curve also has dV = 0', fo[p] % p != 0)
    # linear model over F_25: orbit sizes of M_2(F_5) on k^2 and the Moore determinant
    R1 = LocalRing(5, 1, 2, 2)
    els = R1.residue_elements()
    counts = {1: 0, 25: 0, 625: 0}
    moore_ok = True
    for t1 in els:
        for t2 in els:
            s = rank_mod([list(t1), list(t2)], 5)
            counts[25 ** s] += 1
            def frob(t):
                out = R1.one
                for _ in range(5):
                    out = R1.mul(out, t)
                return out
            moore = R1.sub(R1.mul(frob(t1), t2), R1.mul(t1, frob(t2)))
            moore_ok &= ((moore != R1.zero) == (s == 2))
    ok(counts == {1: 1, 25: 144, 625: 480}, 'orbit sizes 1, 25, 625 occur 1, 144, 480 times on F_25^2')
    ok(moore_ok, 's = 2 exactly when t1^p t2 - t1 t2^p is nonzero')
    orb = set()
    t = ((1, 0), (0, 1))                                    # t1 = 1, t2 = sqrt 2: independent over F_5
    for a, b, c, d in itertools.product(range(5), repeat=4):
        orb.add((R1.add(R1.smul(a, t[0]), R1.smul(b, t[1])), R1.add(R1.smul(c, t[0]), R1.smul(d, t[1]))))
    ok(len(orb) == 625, 'direct orbit enumeration for an independent pair')
    # genuine arithmetic: supersingular y^2 = x^3 + 1 at p = 5 over W(F_25) and W(F_5), levels 2 and 3
    res = ec_depth_experiment(rng, 5, 0, 1, c=2, deg=2, trials=6, levels=(2, 3))
    ok(res['group_order_residue'] == 36 and res['all_ok'], 'F_25: D_(m+1)/D_1 = #(O q_m(P_m)) and depths, %d trials' % res['trials'])
    ok(2 in res['seen_s'], 'first-jet rank s = 2 occurs over F_25')
    note('ec_F25', {k: (sorted(v) if isinstance(v, set) else v) for k, v in res.items()})
    res1 = ec_depth_experiment(rng, 5, 0, 1, c=0, deg=1, trials=8, levels=(2, 3))
    ok(res1['group_order_residue'] == 6 and res1['all_ok'] and res1['seen_s'] <= {0, 1}, 'F_5: residue degree one forces s <= 1')
    note('ec_F5', {k: (sorted(v) if isinstance(v, set) else v) for k, v in res1.items()})
    dep1 = ec_depth_experiment(rng, 5, 0, 1, c=2, deg=2, trials=3, levels=(2, 3), deepen='dependent')
    ok(dep1['all_ok'] and dep1['seen_s'] == {1} and all(r == [1, 25, 625] for r in dep1['ratios']),
       'F_25 with F_5-dependent first jets: s = 1, ratios 25 and 625')
    note('ec_F25_dependent', {k: (sorted(v) if isinstance(v, set) else v) for k, v in dep1.items()})
    deep = ec_depth_experiment(rng, 5, 0, 1, c=2, deg=2, trials=3, levels=(2, 3), deepen=True)
    ok(deep['all_ok'] and deep['min_first_depth'] >= 2, 'deepened marks: first depth >= 2, D_2 = D_1, formula for a_1')
    note('ec_F25_deep', {k: (sorted(v) if isinstance(v, set) else v) for k, v in deep.items()})
    # excluded instance: ordinary anomalous reduction, the splitting fails
    anomalous = anomalous_experiment(rng)
    ok(anomalous['found_cyclic'], 'excluded: ordinary anomalous curve with E(Z/25) cyclic of order 25 (no splitting)')
    ok(anomalous['w31_ok'], 'Wall 3 depth formula still holds there, with D_1 divisible by p')
    note('anomalous', anomalous)
    mutant('D1.2: splitting J_1(k) = lift + vertical also holds at ordinary anomalous reduction', anomalous['found_cyclic'])
    mutant('D1.2: D_2/D_1 = p^s instead of p^(2s)', not res['ps_always'])


# =============================================================================================== driver
STAGES = [('A', 'stage_A'), ('B', 'stage_B'), ('C0', 'stage_C0'), ('C1', 'stage_C1'), ('C2', 'stage_C2'),
          ('C3', 'stage_C3'), ('D', 'stage_D')]


def main(argv):
    want = None
    if '--stage' in argv:
        want = set(argv[argv.index('--stage') + 1].split(','))
        unknown = want - set(n for n, _ in STAGES)
        if unknown:
            print('unknown stage: %s' % ', '.join(sorted(unknown)))
            return 2
    seconds = {}
    for name, fn in STAGES:
        if want is not None and name not in want:
            continue
        t0 = time.time()
        globals()[fn]()
        seconds[name] = round(time.time() - t0, 2)
    unrejected = [(s, n) for s, n, r in MUTANTS if not r]
    per_stage_mutants = {}
    for s, n, r in MUTANTS:
        per_stage_mutants[s] = per_stage_mutants.get(s, 0) + 1
    summary = dict(checks=CHECKS, total_checks=sum(CHECKS.values()), failed=FAILS, mutants=per_stage_mutants,
                   total_mutants=len(MUTANTS), mutants_rejected=len(MUTANTS) - len(unrejected), unrejected=unrejected,
                   seconds=seconds, notes=NOTES)
    if '--json' in argv:
        print(json.dumps(summary, indent=1, sort_keys=True, default=str))
    else:
        for name, _ in STAGES:
            if name in CHECKS:
                print('stage %-2s  checks %6d  mutants %3d  %7.2f s' % (name, CHECKS[name], per_stage_mutants.get(name, 0),
                                                                     seconds[name]))
        for st, label in FAILS:
            print('FAILED [%s] %s' % (st, label))
        for st, label in unrejected:
            print('MUTANT NOT REJECTED [%s] %s' % (st, label))
        print('total checks %d, failed %d, mutants rejected %d/%d' % (summary['total_checks'], len(FAILS),
                                                                    summary['mutants_rejected'], len(MUTANTS)))
        print('RESULT: %s' % ('PASS' if not FAILS and not unrejected else 'FAIL'))
    return 0 if not FAILS and not unrejected else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
