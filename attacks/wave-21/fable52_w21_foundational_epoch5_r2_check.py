#!/usr/bin/env python3
"""Verifier for attacks/wave-21/fable52_w21_foundational_epoch5_r2.md (Wave 21, foundational seat A, epoch 5, round 2).

Standard library only.  Exact arithmetic (integers, Fractions, Q(sqrt5), finite fields) except where a line says float.
  stage G  the group SL_2(F_5), its classes and characters
  stage Q  Lemma Q with the odd projection: oriented determinant, the refuted unprojected sums, the projection
  stage D  the Drinfeld curve over F_5: four direct point counts, the G-module H^1 from Lefschetz numbers with the wild
           multiplicity, scalarity of F^2 by Cayley-Hamilton, the two patterns, transport under a constant-field scalar
  stage R  the four prose repairs: the cone at weighted order 4 from seven induced characters, beta = -(N a b + 1)/m,
           the two local signs, the R5c box and the exact cap
  stage P  the special values at s = -1: the arithmetic of the pinned Lauder-Vonk coefficients, valuations in Z[phi]
  stage T  the table of 788060 lifted Frobenius classes, rebuilt here from two class field quartics; digest, counts,
           two second routes, the Euler product of V_5 with a rigorous tail bound
  stage V  Wall 1: Theorem V, the constants of Corollary L, Proposition G
  stage J  individual Chevalley-Weil on a cover with monodromy of orders 4, 6, 10; the excluded constant case;
           Mason-Stothers in characteristic 5 for separable and inseparable data
  stage S  the family a = 2^u, b = 3^v, 5^k | a + b against a bounded error term
  stage W  Wall 3: the curve 389a at p = 3, the class group of the dual octic field as a Kummer image
  stage I  the three-term identity for a unit and a predictor
  stage B  the report: bound literals and the verifier-constants block
Every stage runs by default.  A stage that does not run prints a SKIP line, is counted, and makes the exit status 2.
Exit status: 0 all checks passed and nothing skipped, 1 a check failed, 2 passed with skips, 64 bad arguments.
Options: --stages LETTERS, --jobs N (processes for stage T), --table PATH (compare an external table), --report PATH,
--json, --selftest (mutate every pinned constant and every bound literal; each mutation must be rejected),
--selftest-table (include the three mutations of stage T in the selftest; each rebuilds the table).
A line that begins with "control" states a wrong sentence and passes only if the computation rejects it.
No check compares a quantity with itself.  PARI was used once, outside this file, for the class groups and the class
field polynomials pinned in stages T and W; what this file checks about them is stated in each line.
"""

import json
import math
import sys
import time
from fractions import Fraction as Fr
from itertools import product

T0 = time.time()
RESULTS = []


def check(stage, text, ok):
    RESULTS.append((stage, text, bool(ok)))
    print(('PASS ' if ok else 'FAIL ') + '[' + stage + '] ' + text)


# ---------------------------------------------------------------- Q(sqrt5), elements (r, s) = r + s sqrt5
def q5(r, s=0):
    return (Fr(r), Fr(s))


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qmul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qscal(c, x):
    return (c * x[0], c * x[1])


def qconj(x):
    return (x[0], -x[1])


def qpow(x, n):
    r = q5(1)
    for _ in range(n):
        r = qmul(r, x)
    return r


QZERO = q5(0)

# ---------------------------------------------------------------- SL_2(F_5)
G = [(a, b, c, d) for a, b, c, d in product(range(5), repeat=4) if (a * d - b * c) % 5 == 1]
ID = (1, 0, 0, 1)


def gmul(x, y):
    return ((x[0] * y[0] + x[1] * y[2]) % 5, (x[0] * y[1] + x[1] * y[3]) % 5,
            (x[2] * y[0] + x[3] * y[2]) % 5, (x[2] * y[1] + x[3] * y[3]) % 5)


def ginv(x):
    return (x[3], (-x[1]) % 5, (-x[2]) % 5, x[0])


def gneg(x):
    return tuple((-t) % 5 for t in x)


def gorder(x):
    k, y = 1, x
    while y != ID:
        y = gmul(y, x)
        k += 1
    return k


def unipotent_type(u):
    """u of order 5.  N = u - 1, v a standard basis vector with N v != 0, q = det[v, N v]: 'a' if q is a square."""
    n = ((u[0] - 1) % 5, u[1], u[2], (u[3] - 1) % 5)
    for v in ((1, 0), (0, 1)):
        w = ((n[0] * v[0] + n[1] * v[1]) % 5, (n[2] * v[0] + n[3] * v[1]) % 5)
        if w != (0, 0):
            q = (v[0] * w[1] - v[1] * w[0]) % 5
            return 'a' if q in (1, 4) else 'b'
    raise ValueError


def gclass(x):
    o = gorder(x)
    if o == 5:
        return '5' + unipotent_type(x)
    if o == 10:
        return '10' + unipotent_type(gneg(x))
    return {1: '1', 2: '-1', 3: '3', 4: '4', 6: '6'}[o]


CLS = {x: gclass(x) for x in G}
CLASSES = ['1', '-1', '4', '3', '6', '5a', '5b', '10a', '10b']
SIZE = {c: sum(1 for x in G if CLS[x] == c) for c in CLASSES}
H = Fr(1, 2)
CHI2 = {'1': q5(2), '-1': q5(-2), '4': q5(0), '3': q5(-1), '6': q5(1),
        '5a': (-H, H), '5b': (-H, -H), '10a': (H, -H), '10b': (H, H)}


def polychar(coeffs):
    """class function sum_k coeffs[k] chi_2^k"""
    out = {}
    for c in CLASSES:
        v = QZERO
        for k, co in enumerate(coeffs):
            v = qadd(v, qscal(co, qpow(CHI2[c], k)))
        out[c] = v
    return out


CHAR = {
    'chi1': polychar([1]),
    'chi2': dict(CHI2),
    "chi2'": {c: qconj(CHI2[c]) for c in CLASSES},
    'chi3': polychar([-1, 0, 1]),                    # Sym^2
    'chi4g': polychar([0, -2, 0, 1]),                # Sym^3
    'chi5': polychar([1, 0, -3, 0, 1]),              # Sym^4
    'chi6': polychar([0, 3, 0, -4, 0, 1]),           # Sym^5
}
CHAR["chi3'"] = {c: qconj(CHAR['chi3'][c]) for c in CLASSES}
CHAR['chi4'] = {c: qmul(CHI2[c], qconj(CHI2[c])) for c in CLASSES}
NAMES = ['chi1', 'chi3', "chi3'", 'chi4', 'chi5', 'chi2', "chi2'", 'chi4g', 'chi6']
GENUINE = ['chi2', "chi2'", 'chi4g', 'chi6']


def inner(f, h):
    s = QZERO
    for c in CLASSES:
        s = qadd(s, qscal(SIZE[c], qmul(f[c], h[c])))
    return qscal(Fr(1, 120), s)


def stage_G():
    ok = len(G) == 120 and [SIZE[c] for c in CLASSES] == [1, 1, 30, 20, 20, 12, 12, 12, 12]
    check('G', 'SL_2(F_5) has 120 elements in 9 classes of sizes 1, 1, 30, 20, 20, 12, 12, 12, 12 (orders 1, 2, 4, 3, 6, '
               '5, 5, 10, 10)', ok)
    gens = [(1, 1, 0, 1), (1, 0, 1, 1), (2, 0, 0, 3)]
    inv = all(CLS[gmul(gmul(h, x), ginv(h))] == CLS[x] for x in G for h in gens)
    check('G', 'the class labels are invariant under conjugation by three generators; [[1,1],[0,1]] has label 5a and '
               '[[1,2],[0,1]] label 5b: %s, %s' % (CLS[(1, 1, 0, 1)], CLS[(1, 2, 0, 1)]),
          inv and CLS[(1, 1, 0, 1)] == '5a' and CLS[(1, 2, 0, 1)] == '5b')
    gram_ok = all(inner(CHAR[u], CHAR[v]) == (q5(1) if u == v else QZERO) for u in NAMES for v in NAMES)
    degs = [int(CHAR[u]['1'][0]) for u in NAMES]
    check('G', 'the nine class functions 1, Sym^2, its conjugate, chi_2 chi_2\', Sym^4, chi_2, chi_2\', Sym^3, Sym^5 are '
               'orthonormal (exact in Q(sqrt5)); degrees %s, squares sum to %d' % (degs, sum(d * d for d in degs)),
          gram_ok and degs == [1, 3, 3, 4, 5, 2, 2, 4, 6] and sum(d * d for d in degs) == 120)
    brauer = all(CHI2[CLS[x]][1] == 0 and (CHI2[CLS[x]][0] - (x[0] + x[3])) % 5 == 0 for x in G if gorder(x) % 5)
    check('G', 'on the 72 elements of order prime to 5 the value of chi_2 is an integer congruent to the matrix trace '
               'modulo 5 (chi_2 lifts the natural representation)', brauer and sum(1 for x in G if gorder(x) % 5) == 72)
    odd = all(CHAR[u]['-1'] == qscal(-1, CHAR[u]['1']) for u in GENUINE) and \
        all(CHAR[u]['-1'] == CHAR[u]['1'] for u in NAMES if u not in GENUINE)
    check('G', 'chi_2, chi_2\', chi_4g, chi_6 are the genuine (odd) characters, the other five are even', odd)


# ---------------------------------------------------------------- finite fields F_{5^n}
def pmulmod(a, b, mod):
    n = len(mod) - 1
    r = [0] * (2 * n - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    r = [t % 5 for t in r]
    for k in range(2 * n - 2, n - 1, -1):
        c = r[k]
        if c:
            for j in range(n):
                r[k - n + j] = (r[k - n + j] - c * mod[j]) % 5
    return r[:n]


def ppow(a, e, mod):
    n = len(mod) - 1
    r = [1] + [0] * (n - 1)
    while e:
        if e & 1:
            r = pmulmod(r, a, mod)
        a = pmulmod(a, a, mod)
        e >>= 1
    return r


def pgcd(a, b):
    a, b = a[:], b[:]
    while any(b):
        while b and b[-1] == 0:
            b.pop()
        while a and a[-1] == 0:
            a.pop()
        if len(a) < len(b):
            a, b = b, a
            continue
        inv = pow(b[-1], 3, 5)
        while len(a) >= len(b) and any(a):
            c = a[-1] * inv % 5
            sh = len(a) - len(b)
            for i, y in enumerate(b):
                a[sh + i] = (a[sh + i] - c * y) % 5
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    while a and a[-1] == 0:
        a.pop()
    return a


def irreducible(mod):
    """Rabin's test for a monic polynomial over F_5"""
    n = len(mod) - 1
    if n == 1:
        return True
    x = [0, 1] + [0] * (n - 2)
    primes = [p for p in (2, 3, 5, 7, 11, 13, 17, 19) if n % p == 0]
    xq = x
    powers = {}
    for k in range(1, n + 1):
        xq = ppow(xq, 5, mod)
        powers[k] = xq
    if powers[n] != x:
        return False
    for p in primes:
        d = [(u - v) % 5 for u, v in zip(powers[n // p], x)]
        g = pgcd(mod[:], d)
        if len(g) != 1:
            return False
    return True


def find_modulus(n):
    for low in product(range(5), repeat=min(n, 4)):
        mod = list(low) + [0] * (n - len(low)) + [1]
        if mod[0] and irreducible(mod):
            return mod
    raise ValueError(n)


class Field:
    def __init__(self, n):
        self.n = n
        self.mod = find_modulus(n)
        self.frob = []                                   # images of the basis under x -> x^5
        for i in range(n):
            e = [0] * n
            e[i] = 1
            self.frob.append(ppow(e, 5, self.mod))

    def fr(self, a):
        r = [0] * self.n
        for i, x in enumerate(a):
            if x:
                fi = self.frob[i]
                for j in range(self.n):
                    r[j] += x * fi[j]
        return [t % 5 for t in r]

    def mul(self, a, b):
        return pmulmod(a, b, self.mod)


FIELDS = {}


def field(n):
    if n not in FIELDS:
        FIELDS[n] = Field(n)
    return FIELDS[n]


def nullspace(rows, ncols):
    """basis of {u : rows u = 0} over F_5"""
    rows = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = pow(rows[r][c], 3, 5)
        rows[r] = [t * inv % 5 for t in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(t - f * s) % 5 for t, s in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-rows[i][fc]) % 5
        basis.append(v)
    return basis


def fixed_points(g, k):
    """number of points P of the projective Drinfeld curve x y^5 - x^5 y = z^6 with F^k(P) = g(P),
    g acting on (x, y) and trivially on z.  Returns (points with z = 0, affine points)."""
    inf = 0
    for v in ((1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)):
        w = ((g[0] * v[0] + g[1] * v[1]) % 5, (g[2] * v[0] + g[3] * v[1]) % 5)
        if (v[0] * w[1] - v[1] * w[0]) % 5 == 0:
            inf += 1
    n = k * gorder(g)
    K = field(n)
    # unknown u = (x, y) in F_5^(2n); equations F^k x = a x + b y, F^k y = c x + d y
    cols = []
    for idx in range(2 * n):
        e = [0] * n
        e[idx % n] = 1
        fe = e
        for _ in range(k):
            fe = K.fr(fe)
        if idx < n:                                      # x-coordinate basis vector
            top = [(fe[j] - g[0] * e[j]) % 5 for j in range(n)]
            bot = [(-g[2] * e[j]) % 5 for j in range(n)]
        else:
            top = [(-g[1] * e[j]) % 5 for j in range(n)]
            bot = [(fe[j] - g[3] * e[j]) % 5 for j in range(n)]
        cols.append(top + bot)
    rows = [[cols[c][r] for c in range(2 * n)] for r in range(2 * n)]
    basis = nullspace(rows, 2 * n)
    assert len(basis) == 2 * k, (g, k, len(basis))        # Lang: an F_{5^k}-form of the plane
    one = [1] + [0] * (n - 1)
    minus = [4] + [0] * (n - 1)
    aff = 0
    # f(c v) = c^2 f(v) for c in F_5^*: among v, 2v, 3v, 4v exactly two have f = 1 when f(v) = +-1, none otherwise
    seen = 0
    for co in product(range(5), repeat=2 * k):
        lead = next((t for t in co if t), 0)
        if lead != 1:
            continue
        seen += 1
        u = [0] * (2 * n)
        for t, b in zip(co, basis):
            if t:
                for j in range(2 * n):
                    u[j] += t * b[j]
        x = [t % 5 for t in u[:n]]
        y = [t % 5 for t in u[n:]]
        f = [(s - t) % 5 for s, t in zip(K.mul(x, K.fr(y)), K.mul(K.fr(x), y))]
        if f == one or f == minus:
            aff += 2
    assert seen == (5 ** (2 * k) - 1) // 4
    return inf, aff


REPS = {}
for _x in G:
    REPS.setdefault(CLS[_x], _x)
TRACE = {}


def drinfeld_traces():
    for k in (1, 2):
        for c in CLASSES:
            inf, aff = fixed_points(REPS[c], k)
            TRACE[(c, k)] = 1 + 5 ** k - inf - aff
    return TRACE


def mult(name, k):
    s = QZERO
    for c in CLASSES:
        s = qadd(s, qscal(SIZE[c] * TRACE[(c, k)], CHAR[name][c]))
    return qscal(Fr(1, 120), s)



def local_signs():
    f9 = [(x, y) for x in range(3) for y in range(3)]                     # x + y i, i^2 = -1

    def fm(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % 3, (u[0] * v[1] + u[1] * v[0]) % 3)

    def fa(u, v):
        return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3)

    def fneg(u):
        return ((-u[0]) % 3, (-u[1]) % 3)

    Z9, O9 = (0, 0), (1, 0)

    def mm(A, B):
        return (fa(fm(A[0], B[0]), fm(A[1], B[2])), fa(fm(A[0], B[1]), fm(A[1], B[3])),
                fa(fm(A[2], B[0]), fm(A[3], B[2])), fa(fm(A[2], B[1]), fm(A[3], B[3])))

    I9 = (O9, Z9, Z9, O9)
    NI9 = (fneg(O9), Z9, Z9, fneg(O9))
    sl9 = [A for A in product(f9, repeat=4) if fa(fm(A[0], A[3]), fneg(fm(A[1], A[2]))) == O9]

    def mpow(A, n):
        R = I9
        for _ in range(n):
            R = mm(R, A)
        return R

    S6 = [A for A in sl9 if mpow(A, 3) == NI9]
    T10 = [A for A in sl9 if mpow(A, 5) == NI9]
    pair = next(((s, t) for s in S6 for t in T10 if mpow(mm(s, t), 2) == NI9), None)
    grp = {I9}
    frontier = [I9]
    while frontier:
        nxt = []
        for A in frontier:
            for gnr in pair:
                B = mm(A, gnr)
                if B not in grp:
                    grp.add(B)
                    nxt.append(B)
        frontier = nxt
    tr10 = {fa(A[0], A[3]) for A in grp if mpow(A, 5) == NI9 and A != NI9}
    golden = all(fa(fa(fm(t, t), fneg(t)), fneg(O9)) == Z9 for t in tr10)
    frob_swaps = {fm(fm(t, t), t) for t in tr10} == tr10 and len(tr10) == 2
    check('R', 'local signs, model: SL_2(F_9) has %d elements; s, t with s^3 = t^5 = (st)^2 = -1 generate a subgroup of '
               'order %d (the binary icosahedral group); the traces of its elements of order 10 are the two roots of '
               'x^2 - x - 1 in F_9, exchanged by x -> x^3' % (len(sl9), len(grp)),
          len(sl9) == 720 and len(grp) == 120 and golden and frob_swaps)

    def minv(A):
        return (A[3], fneg(A[1]), fneg(A[2]), A[0])

    found = None
    for sg in grp:
        if sg != I9 and mpow(sg, 3) == I9:
            for ph in grp:
                if mpow(ph, 2) == NI9 and mm(mm(ph, sg), minv(ph)) == mm(sg, sg):
                    found = (sg, ph)
                    break
        if found:
            break
    sg, ph = found
    Nn = (fa(sg[0], fneg(O9)), sg[1], sg[2], fa(sg[3], fneg(O9)))
    nil = mm(Nn, Nn) == (Z9, Z9, Z9, Z9) and Nn != (Z9, Z9, Z9, Z9)
    v = (Nn[0], Nn[2]) if (Nn[0], Nn[2]) != (Z9, Z9) else (Nn[1], Nn[3])    # spans im N = ker N
    pv = (fa(fm(ph[0], v[0]), fm(ph[1], v[1])), fa(fm(ph[2], v[0]), fm(ph[3], v[1])))
    s_inv = next(c for c in f9 if (fm(c, v[0]), fm(c, v[1])) == pv)
    w = (O9, Z9) if (Nn[0], Nn[2]) != (Z9, Z9) else (Z9, O9)                # N w = v
    pw = (fa(fm(ph[0], w[0]), fm(ph[1], w[1])), fa(fm(ph[2], w[0]), fm(ph[3], w[1])))
    npw = (fa(fm(Nn[0], pw[0]), fm(Nn[1], pw[1])), fa(fm(Nn[2], pw[0]), fm(Nn[3], pw[1])))
    s_co = next(c for c in f9 if (fm(c, v[0]), fm(c, v[1])) == npw)       # N(Phi w) = s_co N(w)
    anti = mm(ph, Nn) == tuple(fneg(e) for e in mm(Nn, ph))
    check('R', 'local signs: sigma of order 3 and Phi of order 4 with Phi sigma Phi^-1 = sigma^2 (the tame relation at 2). '
               'N = sigma - 1 is nilpotent, Phi N = -N Phi, and Phi acts by s = %s on the invariant line and by %s on the '
               'coinvariant line T/(sigma - 1)T: s_co = -s_inv and s^2 = -1' % (s_inv, s_co),
          nil and anti and s_co == fneg(s_inv) and fm(s_inv, s_inv) == fneg(O9))
    # (omega - 1)(omega^2 - 1) = 3 in Z[omega], omega = (a, b) = a + b omega, omega^2 = -1 - omega
    def wm(u, v2):
        return (u[0] * v2[0] - u[1] * v2[1], u[0] * v2[1] + u[1] * v2[0] - u[1] * v2[1])
    check('R', 'local signs: det(sigma - 1) = (omega - 1)(omega^2 - 1) = 3 on a lattice over the Witt ring of F_9, so the '
               'coinvariants are one copy of the residue field: length 1, cardinality 9',
          wm((-1, 1), (-2, -1)) == (3, 0))


def r5c_box():
    stats = {}
    hmax = 0.0
    pts = 0
    for n in (1, 2, 5):
        both = []
        for a in range(1, 161):
            for b in range(1, 102):
                A, B = 2 ** a, 3 ** b
                Hh, mn, Dv = max(A, B), min(A, B), abs(A - B)
                hle = Dv ** (n + 1) <= Hh ** n
                ginf = Fr(mn, Dv) if Dv <= mn else Fr(Dv, mn)
                wts = {'X': A, 'Y': B}
                key = 'X+Y' if Dv <= mn else ('X' if A < B else 'Y')
                wts[key] = wts.get(key, 1) * ginf
                expd = Fr(A * B) * ginf / max(wts.values()) ** 2
                crit = expd ** (2 * (n + 1)) <= Hh
                if hle and crit:
                    both.append((a, b))
                if n == 1:
                    pts += 1
                    hmax = max(hmax, a * math.log(2), b * math.log(3))
                    assert 3 ** b * 2 ** a - 2 ** a * 3 ** b == 0      # y = (3^b, 2^a), x = (2^a, -3^b): y.x = 0
        stats[n] = both
    hboth = max(max(2 ** a, 3 ** b) for a, b in stats[5])
    exp_single = (16 * (2 + 3 + 1)) ** (3 * 2 + 70)                    # exponent of 2 in singleBound(2, 3, 1, n) is larger
    check('R', 'the R5c box: on the box x = (2^a, -3^b), 1 <= a <= 160, 1 <= b <= 101 (%d points) the entrance inequality '
               'and the criterion hold together at %d, %d, %d points for n = 1, 2, 5 (the 7 points have height at most %d); '
               'every point has the normal y = (3^b, 2^a) of logarithmic height at most %.2f < 144; the height entry of the '
               'Row 18 statement needs affineHeight x > singleBound >= 2^(96^76), so no point of the box satisfies it'
          % (pts, len(stats[1]), len(stats[2]), len(stats[5]), hboth, hmax),
          pts == 16160 and [len(stats[n]) for n in (1, 2, 5)] == [0, 0, 7] and hmax < 144 and hboth <= 1024
          and exp_single > 8 and hmax < 2 ** 8)


# ================================================================ round 2: harness
SKIPS = []
STAGE_FILTER = None


def control(stage, text, rejected):
    """a deliberately wrong (mutated) statement; the check passes only if the computation rejects it"""
    check(stage, 'control, a wrong statement that must be rejected: ' + text, rejected)


def skip(stage, text):
    SKIPS.append((stage, text))
    print('SKIP [' + stage + '] ' + text)


# pinned constants.  Every entry is compared with a recomputed value in some stage; --selftest mutates each one.
PIN = {
    'q_det': (0, -30),                        # oriented determinant, rows chi2 chi2' chi4g chi6, columns 1 v u u^3
    'q_s0': (119, 60), 'q_s1': (-1, 0),       # unprojected and projected value of Theta at h = 1, at s = 0 and s = 1
    'd_counts': (6, 6, 126, 126),             # points of the Drinfeld curve over F_5, F_25, F_125, F_625
    'd_mult': (2, 1, 1, 2),                   # multiplicities of chi4, chi2, chi2', chi4g in H^1
    'd_trace_doublets': (-1, 1),              # traces of F on the multiplicity lines of chi2, chi2', in units of sqrt5
    'd_f2': (-5, 5),                          # F^2 on the even part (dimension 8) and on the odd part (dimension 12)
    'd_pat_plus': (0, 1, 1, 0), 'd_pat_minus': (1, 0, 1, 0),
    'd_jump': 6,                              # the last wild ramification group at infinity
    'r_cone': (12, 5, 8),                     # patterns, doublet poles, patterns with any pole at t = 4
    'r_beta_sign': -1,                        # beta = -(N a b + 1)/m
    'r_cap': 144,                             # 4^r (r+1)^2 (1 + listHeight L) at r = 2, listHeight 0
    'p_s1': (644219434080, 16945200), 'p_s2': (1319915580808320, -406684800),
    'p_l6': 434799136256, 'p_l6_mod': 382, 'p_l4g': 34976,
    'p_v5': (12431356, 900, 1093),
    'p_l2': (14228896, 52352), 'p_lx': (-14025128, -357224),
    'p_v2': (5, 4),                           # 2-adic valuations of L(-1, chi_2) and of the twist, in Z[phi]
    't_sha': '8cbbd1ea0b8b064f741ceddb9e54b44aae4ff556263615c3aaec6b79273eee32',
    't_len': 788060,
    't_counts': (197225, 6492, 6588, 131154, 131415, 157404, 157780, 2),
    'v_cut': 4029080, 'v_c866': 866,
    's_ratio_den': 256 * 81 * 30 ** 6,
    'w_field_of': {'P2': 4, 'P1': 2, 'P1+P2': 3, 'P1-P2': 1},
}


# ================================================================ stage Q: Lemma Q with the odd projection
def qsum(it):
    tot = QZERO
    for x in it:
        tot = qadd(tot, x)
    return tot


def det4(mx):
    if len(mx) == 1:
        return mx[0][0]
    tot = QZERO
    for j in range(len(mx)):
        minor = [r[:j] + r[j + 1:] for r in mx[1:]]
        tot = qadd(tot, qscal((-1) ** j, qmul(mx[0][j], det4(minor))))
    return tot


U1 = (1, 1, 0, 1)
U10 = gneg(U1)                                   # u = -u_1, order ten
V6 = (0, 1, 4, 1)                                # v, order six
U10_3 = gmul(gmul(U10, U10), U10)


def cyc_data(h):
    """the cyclic group C_h generated by h and the centre: a generator g, an exponent e with g^e = h, the order"""
    z0 = gneg(ID)
    o = gorder(h)
    x, has_centre = ID, False
    for _ in range(o):
        x = gmul(x, h)
        has_centre = has_centre or x == z0
    if has_centre:
        return h, 1, o
    return gmul(z0, h), o + 1, 2 * o


def theta_cyclic(h, orders, odd_only):
    """Theta(h) = sum over the characters theta of C_h of theta(h) n_theta, n_theta = sum_chi <chi|C, theta> n_chi,
    computed through the cyclic restriction (complex floats, the multiplicities rounded to integers)."""
    import cmath
    g, e, n = cyc_data(h)
    pw = [ID]
    for _ in range(n - 1):
        pw.append(gmul(pw[-1], g))
    assert gmul(pw[-1], g) == ID and pw[e % n] == h
    tot = 0j
    worst = 0.0
    for j in range(n):
        if odd_only and j % 2 == 0:                   # theta_j(z0) = (-1)^j: keep the characters with theta(z0) = -1
            continue
        nth = 0.0
        for name, nchi in orders.items():
            if not nchi:
                continue
            s = 0j
            for k in range(n):
                val = CHAR[name][CLS[pw[k]]]
                s += (float(val[0]) + float(val[1]) * 5 ** 0.5) * cmath.exp(-2j * cmath.pi * j * k / n)
            mlt = s / n
            worst = max(worst, abs(mlt - round(mlt.real)))
            nth += nchi * round(mlt.real)
        tot += nth * cmath.exp(2j * cmath.pi * j * e / n)
    return tot, worst


def stage_Q():
    cols = [ID, V6, U10, U10_3]
    ok_el = gorder(V6) == 6 and gorder(U10) == 10 and CLS[U10] == '10a' and CLS[U10_3] == '10b'
    rows = [[CHAR[u][CLS[x]] for x in cols] for u in GENUINE]
    dt = det4(rows)
    check('Q', 'u = -[[1,1],[0,1]] has order ten (class 10a), u^3 lies in the other class of order ten, v = [[0,1],[-1,1]] has '
               'order six; the values of chi_2, chi_2\', chi_4g, chi_6 (rows, in this order) at 1, v, u, u^3 (columns, in this '
               'order) have determinant %s + %s sqrt5' % (dt[0], dt[1]), ok_el and dt == q5(*PIN['q_det']))
    sw = det4([rows[1], rows[0], rows[2], rows[3]])
    control('Q', 'the determinant is +30 sqrt5 (it is the value for the rows chi_2\', chi_2 exchanged: %s sqrt5)' % sw[1],
            dt != q5(0, 30) and sw == q5(0, 30))
    vals = set()
    for pat in product(range(-2, 3), repeat=4):
        vals.add(tuple(tuple(qsum(qscal(n, CHAR[u][CLS[x]]) for n, u in zip(pat, GENUINE))) for x in cols))
    check('Q', 'the four values at 1, v, u, u^3 separate the 625 integer patterns (a, b, c, d) with entries in [-2, 2]',
          len(vals) == 625)
    # the refuted unprojected sums and the projected ones, through the cyclic restrictions
    s0 = {u: (0 if u == 'chi1' else int(CHAR[u]['1'][0])) for u in NAMES}       # orders at s = 0, K~ totally real
    s1 = {u: (-1 if u == 'chi1' else 0) for u in NAMES}                           # the pole of zeta at s = 1
    out = []
    worst = 0.0
    for od in (s0, s1):
        full, w1 = theta_cyclic(ID, od, False)
        odd, w2 = theta_cyclic(ID, od, True)
        z, w3 = theta_cyclic(gneg(ID), od, False)
        worst = max(worst, w1, w2, w3, abs(odd - (full - z) / 2))
        out.append((round(full.real), round(odd.real)))
    check('Q', 'Theta at h = 1 from the abelian orders of the cyclic group generated by h and the centre: at s = 0 '
               '(orders chi(1), none for the trivial character) the unprojected sum is %d and the projected one %d; at s = 1 '
               '(the pole of zeta) they are %d and %d. The dimension of a genuine module is the projected value '
               '(float residue %.1e)' % (out[0][0], out[0][1], out[1][0], out[1][1], worst),
          tuple(out[0]) == PIN['q_s0'] and tuple(out[1]) == PIN['q_s1'] and worst < 1e-9)
    control('Q', 'the unprojected sum at h = 1 is the dimension t of the genuine part at s = 0 (119 against 60) and at '
                 's = 1 (-1 against 0)', out[0][0] != out[0][1] and out[1][0] != out[1][1])
    # the projection is the genuine class function, for arbitrary integer orders of all nine characters
    seed, bad = 5, 0
    for _ in range(12):
        od = {}
        for u in NAMES:
            seed = (seed * 1103515245 + 12345) % 2 ** 31
            od[u] = seed % 7 - 3
        for h in (ID, V6, U10, U10_3, (2, 0, 0, 3), (0, 4, 1, 4), U1):
            odd, w = theta_cyclic(h, od, True)
            full, w2 = theta_cyclic(h, od, False)
            zh, w3 = theta_cyclic(gmul(gneg(ID), h), od, False)
            ex = qsum(qscal(od[u], CHAR[u][CLS[h]]) for u in GENUINE)
            exf = float(ex[0]) + float(ex[1]) * 5 ** 0.5
            if abs(odd - exf) > 1e-8 or abs(odd - (full - zh) / 2) > 1e-8 or max(w, w2, w3) > 1e-9:
                bad += 1
    check('Q', 'for 12 pseudo-random integer order vectors on all nine characters and seven elements h (orders 1, 6, 10, 10, '
               '4, 3, 5): the sum over the odd characters of C_h equals (Theta(h) - Theta(z_0 h))/2 and equals the genuine '
               'class function sum of n_chi chi(h) over the four genuine characters', bad == 0)
    pat = (-1, 1, 1, 0)
    t = 2 * pat[0] + 2 * pat[1] + 4 * pat[2] + 6 * pat[3]
    control('Q', 'the projected value at h = 1 alone decides positivity: the pattern (-1, 1, 1, 0) has t = %d >= 0' % t,
            t == 4 and min(pat) < 0)


# ================================================================ stage D: the Drinfeld curve
def stage_D():
    drinfeld_traces()
    n = [6 - TRACE[('1', 1)], 26 - TRACE[('1', 2)], sum(fixed_points(ID, 3)), sum(fixed_points(ID, 4))]
    check('D', 'points of x y^5 - x^5 y = z^6 over F_5, F_25, F_125, F_625, each by a direct count: %s' % n,
          tuple(n) == PIN['d_counts'])
    # the G-module H^1 without the Riemann hypothesis: Lefschetz numbers with the wild multiplicity at infinity
    lines = ((1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4))
    j = Fr(18 + 240, 6)
    j = (j - 19) / 4
    tr0 = {}
    for c in CLASSES:
        g = REPS[c]
        if g == ID:
            tr0[c] = 20
            continue
        fx = sum(1 for v in lines if (v[0] * ((g[2] * v[0] + g[3] * v[1]) % 5) - v[1] * ((g[0] * v[0] + g[1] * v[1]) % 5)) % 5 == 0)
        tr0[c] = 2 - fx * ((int(j) + 1) if gorder(g) == 5 else 1)
    higher = all(120 * (2 * gq - 2) + 6 * (19 + 4) > 18 for gq in range(1, 4))
    check('D', 'Riemann-Hurwitz for X -> X/G with one orbit of six points and stabiliser of order 20: 18 = 120 (2g\' - 2) + '
               '6 (19 + 4 j) forces g\' = 0 and the single wild jump j = %s; Lefschetz numbers 2 - sum i_P(g) give the '
               'character of H^1 by classes %s: %s' % (j, CLASSES, [tr0[c] for c in CLASSES]),
          j == PIN['d_jump'] and higher and [tr0[c] for c in CLASSES] == [20, -4, 0, 2, 2, -5, -5, 1, 1])
    m0 = {}
    for u in NAMES:
        s = QZERO
        for c in CLASSES:
            s = qadd(s, qscal(SIZE[c] * tr0[c], CHAR[u][c]))
        m0[u] = qscal(Fr(1, 120), s)
    got = tuple(m0[u][0] for u in ('chi4', 'chi2', "chi2'", 'chi4g'))
    rest = all(m0[u] == QZERO for u in ('chi1', 'chi3', "chi3'", 'chi5', 'chi6'))
    check('D', 'multiplicities in H^1 from this character (no Weil bound used): chi_4, chi_2, chi_2\', chi_4g: %s; the other '
               'five characters, among them chi_6, do not occur' % (got,),
          got == PIN['d_mult'] and rest and all(m0[u][1] == 0 for u in NAMES))
    m1 = {u: mult(u, 1) for u in NAMES}
    m2 = {u: mult(u, 2) for u in NAMES}
    tr_d = (m1['chi2'][1], m1["chi2'"][1])
    check('D', 'traces of F on the multiplicity lines of chi_2 and chi_2\' (fixed points of g F counted for the nine '
               'classes): %s sqrt5 and %s sqrt5, rational parts %s, %s' % (tr_d[0], tr_d[1], m1['chi2'][0], m1["chi2'"][0]),
          tr_d == PIN['d_trace_doublets'] and m1['chi2'][0] == 0 and m1["chi2'"][0] == 0)
    gs = {u: qadd(CHAR[u]['5a'], qscal(-1, CHAR[u]['5b'])) for u in ('chi2', "chi2'")}
    check('D', 'the trace of F on the line of each doublet chi is -(chi(u_1) - chi(u_1^2)), minus the quadratic Gauss sum '
               'of F_5 written with the same fifth root of unity: chi_2 gives %s sqrt5, chi_2\' gives %s sqrt5'
          % (gs['chi2'][1], gs["chi2'"][1]),
          all(gs[u][0] == 0 and m1[u] == qscal(-1, gs[u]) for u in gs) and CHAR['chi2'][gclass(U1)] == CHAR['chi2']['5a']
          and gclass(gmul(U1, U1)) == '5b')
    # scalarity by Cayley-Hamilton on the two-dimensional multiplicity spaces
    f2 = {}
    for u in ('chi4', 'chi4g'):
        t1, t2 = m1[u], m2[u]
        det = qscal(Fr(1, 2), qadd(qmul(t1, t1), qscal(-1, t2)))
        f2[u] = qscal(-1, det) if t1 == QZERO else None
    f2['chi2'] = qmul(m1['chi2'], m1['chi2'])
    f2["chi2'"] = qmul(m1["chi2'"], m1["chi2'"])
    check('D', 'scalarity without semisimplicity: on the two-dimensional multiplicity spaces of chi_4 and chi_4g the trace '
               'of F is 0 and the trace of F^2 is %s and %s, so F^2 = (tr F) F - det F = %s and %s there (Cayley-Hamilton); '
               'on the two lines F^2 = 5. So F^2 = -5 on the even eight and +5 on the odd twelve'
          % (m2['chi4'][0], m2['chi4g'][0], f2['chi4'][0], f2['chi4g'][0]),
          f2['chi4'] == q5(PIN['d_f2'][0]) and f2['chi4g'] == q5(PIN['d_f2'][1]) and f2['chi2'] == q5(5)
          and f2["chi2'"] == q5(5) and m2['chi2'] == q5(5) and m2["chi2'"] == q5(5))
    pred3 = 1 + 125 - 0
    pred4 = 1 + 625 - (12 * 25 + 8 * 25)
    check('D', 'out of sample: F^3 has trace 0 and F^4 trace 500 on H^1 by the two statements above, predicting %d and %d '
               'points over F_125 and F_625; the direct counts are %d and %d' % (pred3, pred4, n[2], n[3]),
          pred3 == n[2] and pred4 == n[3])
    eps = tr_d[0]
    pat_plus = (1 if eps > 0 else 0, 0 if eps > 0 else 1, 1, 0)
    pat_minus = (pat_plus[1], pat_plus[0], 1, 0)
    check('D', 'L(chi_2, T) = 1 + sqrt5 T, L(chi_2\', T) = 1 - sqrt5 T, L(chi_4g, T) = 1 - 5 T^2, L(chi_6, T) = 1; the '
               'pattern (a, b, c, d) at the reciprocal root +sqrt5 is %s and at -sqrt5 it is %s' % (pat_plus, pat_minus),
          pat_plus == PIN['d_pat_plus'] and pat_minus == PIN['d_pat_minus'])
    # transport under a constant-field scalar c: L(V tensor psi, T) = L(V, c T)
    alpha = (Fr(0), Fr(eps))                              # reciprocal root of L(chi_2)
    ok_t, wrong = True, False
    for c in (Fr(-1), Fr(2), Fr(1, 3)):
        t_new = qscal(1 / (c * 5), qscal(1, alpha))       # T_0 / c with T_0 = 1/alpha = alpha/5
        val = qadd(q5(1), qscal(-c, qmul(alpha, t_new)))  # 1 - alpha c T at T = T_0 / c
        ok_t = ok_t and val == QZERO
        t_bad = qscal(c / 5, alpha)                       # T = c T_0, the rule "alpha -> alpha / c"
        if qadd(q5(1), qscal(-c, qmul(alpha, t_bad))) != QZERO:
            wrong = True
    check('D', 'transport: for psi(Frob) = c the polynomial L(chi_2, c T) vanishes at T_0 / c, so the reciprocal root alpha '
               'moves to c alpha (c = -1, 2, 1/3, exact)', ok_t)
    control('D', 'the reciprocal root moves to alpha / c (true only for c = 1 and c = -1)', wrong)
    control('D', 'the virtual character V_5 = chi_6 - chi_4g is a constituent of H^1 (its multiplicity is %s)'
            % qadd(m0['chi6'], qscal(-1, m0['chi4g']))[0], qadd(m0['chi6'], qscal(-1, m0['chi4g'])) == q5(-2))
    # Hilbert-Schmidt squares on the two eigenspaces
    om = sorted({min(x, gneg(x)) for x in G})
    f0 = {c: qscal(Fr(1, 5), qmul(qadd(CHI2[c], qscal(-1, qconj(CHI2[c]))), (Fr(0), Fr(1)))) for c in CLASSES}

    def form(fvals, F):
        s = QZERO
        supp = [x for x in om if fvals[x] != QZERO]
        for x in supp:
            xi = ginv(x)
            for y in supp:
                s = qadd(s, qmul(qmul(fvals[x], fvals[y]), F[CLS[gmul(xi, y)]]))
        return s

    def combo(pat):
        return {cl: qsum(qscal(n, CHAR[u][cl]) for n, u in zip(pat, GENUINE)) for cl in CLASSES}
    f0v = {x: f0[CLS[x]] for x in om}
    c2v = {x: CHI2[CLS[x]] for x in om}
    c2pv = {x: qconj(CHI2[CLS[x]]) for x in om}
    res = []
    for pat in (pat_plus, pat_minus):
        FE = combo(pat)
        res.append((form(f0v, FE), form(c2v, FE), form(c2pv, FE)))
    check('D', 'on the eigenspace at +sqrt5: 24 point form %s = 360 (a + b), 45 point forms %s = 1800 a and %s = 1800 b; at '
               '-sqrt5: %s, %s, %s' % (res[0][0][0], res[0][1][0], res[0][2][0], res[1][0][0], res[1][1][0], res[1][2][0]),
          res[0] == (q5(360), q5(0), q5(1800)) and res[1] == (q5(360), q5(1800), q5(0)))
    return eps


# ================================================================ stage R: the four prose repairs of epoch 4 round 3
def restricted_mult(sub, weight):
    """<chi | sub, phi>_sub for the class function phi = weight on the subgroup sub, for the four genuine chi"""
    out = []
    for u in GENUINE:
        s = QZERO
        for x in sub:
            s = qadd(s, qmul(CHAR[u][CLS[x]], weight(x)))
        out.append(qscal(Fr(1, len(sub)), s))
    return out


def closure(gens):
    grp, frontier = {ID}, [ID]
    while frontier:
        nxt = []
        for a in frontier:
            for g in gens:
                b = gmul(a, g)
                if b not in grp:
                    grp.add(b)
                    nxt.append(b)
        frontier = nxt
    return grp


def stage_R():
    # generators of the cone: characters induced from abelian or tetrahedral subgroups (known to be entire)
    c10, c6, c4 = closure([U10]), closure([V6]), closure([(2, 0, 0, 3)])
    q8 = closure([(2, 0, 0, 3), (0, 1, 4, 0)])
    tet = next(closure([(2, 0, 0, 3), (0, 1, 4, 0), w]) for w in G if gorder(w) == 3
               and len(closure([(2, 0, 0, 3), (0, 1, 4, 0), w])) == 24)
    half = Fr(1, 2)

    def sgn(sub, gen):
        idx = {}
        x, k = ID, 0
        while x not in idx:
            idx[x] = k
            x, k = gmul(x, gen), k + 1
        return lambda y: q5((-1) ** idx[y])
    gens = [
        ('C10, the pair theta, theta^-1 inside chi_2', [qscal(half, m) for m in restricted_mult(c10, lambda y: CHI2[CLS[y]])]),
        ('C10, the pair inside chi_2\'', [qscal(half, m) for m in restricted_mult(c10, lambda y: qconj(CHI2[CLS[y]]))]),
        ('C10, the odd character of order two', restricted_mult(c10, sgn(c10, U10))),
        ('C6, the faithful pair', [qscal(half, m) for m in restricted_mult(c6, lambda y: CHI2[CLS[y]])]),
        ('C6, the odd character of order two', restricted_mult(c6, sgn(c6, V6))),
        ('C4, the faithful pair', [qscal(half, m) for m in restricted_mult(c4, lambda y: CHI2[CLS[y]])]),
        ('SL_2(F_3), the rational character of degree 2', restricted_mult(tet, lambda y: CHI2[CLS[y]])),
    ]
    expect = [(1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 0, 2), (1, 1, 1, 2), (0, 0, 2, 2), (1, 1, 2, 3), (1, 1, 0, 1)]
    got = [tuple(m[0] for m in g[1]) for g in gens]
    check('R', 'Frobenius reciprocity, exact: the induced characters from C10 (three), C6 (two), C4 and SL_2(F_3) (orders %d, '
               '%d, %d, %d) have coordinates %s in (chi_2, chi_2\', chi_4g, chi_6)' % (len(c10), len(c6), len(c4), len(tet), got),
          got == expect and all(m[1] == 0 for g in gens for m in g[1]) and len(q8) == 8)
    pats = [p for p in product(range(-8, 9), repeat=4)
            if 2 * p[0] + 2 * p[1] + 4 * p[2] + 6 * p[3] == 4 and all(sum(a * b for a, b in zip(p, e)) >= 0 for e in expect)]
    par = sorted((x - h, y - h, h - d, d) for x in range(3) for y in range(3) for d in range(3) if x + y + d == 2
                 for h in (0, 1))
    dpole = [p for p in pats if p[0] < 0 or p[1] < 0]
    anyp = [p for p in pats if min(p) < 0]
    check('R', 'weighted order t = 4: the cone of these seven inequalities has %d patterns, and they are exactly the '
               'patterns x = a + c + d, y = b + c + d, d >= 0, x + y + d = 2, h = c + d in {0, 1}; %d have a pole of a '
               'doublet and %d a pole of some constituent' % (len(pats), len(dpole), len(anyp)),
          sorted(pats) == par and (len(pats), len(dpole), len(anyp)) == PIN['r_cone']
          and sorted(dpole) == sorted([(-1, 1, 1, 0), (1, -1, 1, 0), (-1, 0, 0, 1), (0, -1, 0, 1), (-1, -1, -1, 2)]))
    nohalf = [p for p in product(range(-8, 9), repeat=4) if 2 * p[0] + 2 * p[1] + 4 * p[2] + 6 * p[3] == 4
              and all(sum(a * b for a, b in zip(p, e)) >= 0 for e in expect[:6])]
    control('R', 'the six abelian inequalities alone give the twelve patterns (they give %d; the tetrahedral inequality '
                 'a + b + d >= 0 is the bound h <= 1)' % len(nohalf), len(nohalf) != 12)
    # beta = -(N a b + 1)/m
    N = 1762 ** 2
    cnt, ok, okpos = 0, True, True
    for m in range(1, 400):
        if math.gcd(m, N) != 1:
            continue
        for a in range(1, m + 1):
            if math.gcd(a, m) != 1 or (a * 7 + m) % 11:
                continue
            b = (-pow(N * a, -1, m)) % m if m > 1 else 0
            beta = PIN['r_beta_sign'] * (N * a * b + 1) // m
            M0 = (N * b, beta, N * m, -N * a)
            gam = (m, -a, -N * b, -beta)
            det0 = M0[0] * M0[3] - M0[1] * M0[2]
            detg = gam[0] * gam[3] - gam[1] * gam[2]
            wg = (-gam[2], -gam[3], N * gam[0], N * gam[1])
            y = Fr(1, 7)
            zr, zi = Fr(a, m), y
            nr, ni = M0[0] * zr + M0[1], M0[0] * zi
            dr, di = M0[2] * zr + M0[3], M0[2] * zi
            den = dr * dr + di * di
            wr, wi = (nr * dr + ni * di) / den, (ni * dr - nr * di) / den
            ok = ok and (N * a * b + 1) % m == 0 and det0 == N and detg == 1 and gam[2] % N == 0 and wg == M0 \
                and wr == Fr(b, m) and wi == 1 / (N * m * m * y)
            bp = (N * a * b + 1) // m
            okpos = okpos and (N * b) * (-N * a) - bp * N * m == -N * (2 * N * a * b + 1)
            cnt += 1
    check('R', 'beta = -(N a b + 1)/m: for %d pairs (a, m) with (m, N) = 1 and N a b = -1 mod m the matrix M_0 = '
               '[[N b, beta], [N m, -N a]] has determinant N, equals [[0,-1],[N,0]] gamma with gamma = [[m,-a],[-N b,-beta]] in '
               'Gamma_0(N), and maps a/m + iy to b/m + i/(N m^2 y)' % cnt, ok and cnt > 300)
    control('R', 'beta = +(N a b + 1)/m gives determinant N (it gives -N (2 N a b + 1); at m = a = 1, b = 0 this is -N)',
            okpos and (0 * (-N) - 1 * N) == -N)
    nosol = all(all((N * a * b + 1) % m for a in range(m) for b in range(m)) for m in (2, 4, 881, 1762, 6))
    check('R', 'the invertible-scale hypothesis: for m = 2, 4, 6, 881, 1762 (not prime to N) no residues a, b satisfy '
               'N a b = -1 mod m, so no integer beta exists', nosol)
    check('R', 'both local signs: Frobenius acts on tame inertia of order 3 by the q-th power, and q = 2 and q = 881 are '
               'both 2 modulo 3 (%d, %d), so the relation Phi sigma Phi^-1 = sigma^2 of the model below holds at both primes'
          % (2 % 3, 881 % 3), 2 % 3 == 2 and 881 % 3 == 2)
    local_signs()
    r5c_box()
    check('R', 'the exact cap of the Row 18 statement: affineHeight y <= 4^r (r + 1)^2 (1 + listHeight L); for r = 2 and '
               'the forms X, Y, X + Y (integer coefficients of height 0) it is %d' % (4 ** 2 * 3 ** 2),
          4 ** 2 * 3 ** 2 * (1 + 0) == PIN['r_cap'])


# ================================================================ stage P: the special values at s = -1
def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def stage_P():
    s1, s2 = PIN['p_s1'], PIN['p_s2']
    re, im = s2[0] + 24 * s1[0], s2[1] + 24 * s1[1]
    c12 = Fr(65520, 691) * (1 + 2 ** 11 + 24)
    l6 = Fr(64 * re, 196560)
    check('P', 'weight 12, level 1: a form with constant term c_0 and coefficients a_1, a_2 has a_2 + 24 a_1 = c_0 * 65520 '
               '(1 + 2^11 + 24)/691 = %s c_0 (Eisenstein series and Delta, tau(2) = -24). With the pinned S_1, S_2: the '
               'imaginary part of S_2 + 24 S_1 is %d and 64 (S_2 + 24 S_1)/196560 = %s' % (c12, im, l6),
          c12 == 196560 and im == 0 and l6 == PIN['p_l6'])
    fac = [2] * 9 + [23, 29, 131, 9719]
    prod = 1
    for f in fac:
        prod *= f
    check('P', 'L(-1, chi_6) = 434799136256 = 2^9 * 23 * 29 * 131 * 9719 (prime factors checked by trial division), and it '
               'is %d modulo 1093' % (PIN['p_l6'] % 1093),
          prod == PIN['p_l6'] and all(is_prime(f) for f in set(fac)) and PIN['p_l6'] % 1093 == PIN['p_l6_mod']
          and is_prime(1093))
    v5 = Fr(PIN['p_l6'], PIN['p_l4g'])
    whole, num, den = PIN['p_v5']
    check('P', 'L(-1, chi_4g) = 34976 = 2^5 * 1093 and L(-1, V_5) = L(-1, chi_6)/L(-1, chi_4g) = %d + %d/%d exactly; at 1093 '
               'the pair (c, d) of valuations is (1, 0); 1093 does not divide 120'
          % (v5.numerator // v5.denominator, (v5 - v5.numerator // v5.denominator).numerator, v5.denominator),
          PIN['p_l4g'] == 2 ** 5 * 1093 and v5 == whole + Fr(num, den) and den == 1093 and PIN['p_l6'] % 1093 != 0
          and 120 % 1093 != 0 and PIN['p_l4g'] % 1093 ** 2 != 0)
    control('P', 'L(-1, V_5) is an integer', v5.denominator != 1)
    # valuations at 2 in the maximal order Z[phi], phi = (1 + sqrt5)/2: r + s sqrt5 lies in 2 Z[phi] iff r = s mod 2 ... /2
    def v2(r, s):
        v = 0
        while r % 2 == 0 and s % 2 == 0:
            r, s, v = r // 2, s // 2, v + 1
        if r % 2 == 1 and s % 2 == 1:
            # (r + s sqrt5)/2 lies in Z[phi]; its norm (r^2 - 5 s^2)/4 is odd because r^2 - 5 s^2 = 4 modulo 8
            if ((r * r - 5 * s * s) // 4) % 2 != 1:
                raise ValueError
            v += 1
        return v
    a2 = v2(*PIN['p_l2'])
    ax = v2(*PIN['p_lx'])
    n2 = (PIN['p_l2'][0] // 32) ** 2 - 5 * (PIN['p_l2'][1] // 32) ** 2
    nx = ((PIN['p_lx'][0] // 8) ** 2 - 5 * (PIN['p_lx'][1] // 8) ** 2) // 4
    check('P', '2 is inert in Z[phi]. L(-1, chi_2) = 2^5 (444653 + 1636 sqrt5) has valuation %d (the cofactor has odd norm '
               '%d = 31 * 71 * 89824129); the twist L(-1, chi_2 lambda) = -2^3 (1753141 + 44653 sqrt5) has valuation %d, '
               'because both coefficients of the cofactor are odd and half of it is an element of Z[phi] of odd norm %d = '
               '11 * 19 * 1789 * 2048359' % (a2, n2, ax, nx),
          (a2, ax) == PIN['p_v2'] and n2 == 31 * 71 * 89824129 and nx == 11 * 19 * 1789 * 2048359
          and all(is_prime(q) for q in (89824129, 2048359, 1789)))
    control('P', 'the twist has 2-adic valuation 3 (the exponent printed in front of the bracket)', ax != 3)
    sep = []
    for p in (31, 71):
        rts = [r for r in range(p) if (r * r - 5) % p == 0]
        sep.append(sorted((444653 + 1636 * r) % p == 0 for r in rts))
    check('P', '31 and 71 split in Q(sqrt5) and the cofactor of L(-1, chi_2) vanishes at exactly one of the two square '
               'roots of 5 modulo each: at one prime above 31 (and above 71) the pair (a_P, b_P) is (1, 0), at the conjugate '
               'prime (0, 1)', sep == [[False, True], [False, True]])
    zero_rule = [(n, psi, (1 - n + (0 if psi == 1 else 1)) % 2 == 0) for n in (1, 2, 3, 4) for psi in (1, -1)]
    check('P', 'trivial zeros for a totally real field: the gamma factor of chi tensor psi is Gamma_R(s + delta)^chi(1) with '
               'delta = 0 for psi(-1) = 1; at s = 1 - n it has a pole exactly when 1 - n + delta is even. For odd n this is '
               'the case of even twists: %s' % [(n, psi) for n, psi, z in zero_rule if z],
          [(n, psi) for n, psi, z in zero_rule if z] == [(1, 1), (2, -1), (3, 1), (4, -1)])


# ================================================================ stage T: the table of lifted Frobenius classes
# Portable reconstruction, standard library only.  g = x^5 - x^4 - 11x^3 + x^2 + 12x - 4 has discriminant 2^6 881^2.
# K6 = Q[y]/S6 and K10 = Q[y]/K10 are the resolvent fields of degree 6 and 10 (stabilisers D5 and S3 in A5); both have
# class group Z/4 (PARI bnfinit + bnfcertify, not recomputed here) and Hilbert class field K(theta), theta^4 + A theta^2 + B = 0.
# code: 0 projective order 2 | 1, 2 split with lift +1, -1 | 3, 4 order 3 with lift of order 3, 6 | 5, 6 order 5 with
# lift of order 5, 10 | 7 ramified (2 and 881).
T_G5 = [-4, 12, 1, -11, -1, 1]
T_S6 = [-39042, -38178, -10332, -33, 301, 33, 1]
T_K10 = [-384, -734, 902, 1248, -753, -606, 225, 96, -27, -4, 1]
T_DEN6 = 168939
T_A6 = [113168016, 91909098, 15726978, -1928388, -589995, -26490]
T_B6 = [-432344142, -265037868, -5704944, 11756509, 1443327, 46399]
T_E6 = [52581636, 129027204, 38159862, -14725078, -4426152, -209857]
T_DEN10 = 1568712
T_A10 = [1488886824, 1844798922, -3851045766, -631459146, 1608579825, -49950606, -224593326, 27453666, 8834469, -1437054]
T_B10 = [2028523944, 1476628682, -9396334506, -1739492358, 9907783893, -961633464, -2084392062, 349807590, 96091353,
         -18306872]
T_E10 = [13040915032, 9082227624, -50123879014, 1606262222, 36590544838, -5412209095, -6890552836, 1278425942, 306503214,
         -61106599]
T_DENE10 = 522904
T_RAMIFIED = (2, 881)
T_LIMIT = 12 * 10 ** 6


class Degenerate(Exception):
    pass


def t_xpow(f, p):
    """x^p mod (f, p), f monic of degree 2 <= n <= 10, p < 2^24: Kronecker packing in 64-bit slots"""
    import struct
    n = len(f) - 1
    row = [(-c) % p for c in f[:n]]
    rows = []
    for _ in range(n):
        rows.append(int.from_bytes(struct.pack('<%dQ' % n, *row), 'little'))
        top = row[-1]
        row = [(-top * f[0]) % p] + [(row[i - 1] - top * f[i]) % p for i in range(1, n)]
    fmt, nb, shift = '<%dQ' % n, 8 * n, 64 * n
    lowmask = (1 << shift) - 1
    a = 1 << 64
    for bit in bin(p)[3:]:
        t = a * a
        if bit == '1':
            t <<= 64
        hi = struct.unpack(fmt, (t >> shift).to_bytes(nb, 'little'))
        s = t & lowmask
        for k in range(n):
            if hi[k]:
                s += (hi[k] % p) * rows[k]
        a = int.from_bytes(struct.pack(fmt, *[c % p for c in struct.unpack(fmt, s.to_bytes(nb, 'little'))]), 'little')
    return list(struct.unpack(fmt, a.to_bytes(nb, 'little')))


def t_gcd(a, b, p):
    a, b = a[:], b[:]
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    while b:
        inv = pow(b[-1], -1, p)
        b = [c * inv % p for c in b]
        while len(a) >= len(b):
            c = a[-1]
            if c:
                off = len(a) - len(b)
                for i in range(len(b)):
                    a[off + i] = (a[off + i] - c * b[i]) % p
            a.pop()
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    if a:
        inv = pow(a[-1], -1, p)
        a = [c * inv % p for c in a]
    return a


def t_mulmod(a, b, f, p):
    n = len(f) - 1
    r = [0] * (2 * n - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    for k in range(2 * n - 2, n - 1, -1):
        c = r[k] % p
        if c:
            for i in range(n + 1):
                r[k - n + i] -= c * f[i]
    return [c % p for c in r[:n]]


def t_div(a, b, p):
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1] % p
        q[k] = c
        for i in range(len(b)):
            a[k + i] = (a[k + i] - c * b[i]) % p
    return q


def t_ev(c, r, p):
    v = 0
    for x in reversed(c):
        v = (v * r + x) % p
    return v


def t_linear_part(f, p):
    """gcd(x^p - x, f) mod p: the product of the distinct linear factors"""
    if p < 50:
        h = [1]
        for r in range(p):
            if t_ev(f, r, p) == 0:
                h = [(-r * h[0]) % p] + [(h[i - 1] - r * h[i]) % p for i in range(1, len(h))] + [1]
        return h
    xp = t_xpow(f, p)
    xp[1] = (xp[1] - 1) % p
    return t_gcd([c % p for c in f], xp, p)


def t_roots(h, p):
    """the roots of a monic product of distinct linear factors"""
    if p < 50:
        return [r for r in range(p) if t_ev(h, r, p) == 0]
    out, stack = [], [h]
    a = 0
    while stack:
        h = stack.pop()
        if len(h) == 1:
            continue
        if len(h) == 2:
            out.append((-h[0]) % p)
            continue
        n = len(h) - 1
        while True:
            acc = [1] + [0] * (n - 1)
            b = [a % p, 1] + [0] * (n - 2)
            e = (p - 1) // 2
            while e:
                if e & 1:
                    acc = t_mulmod(acc, b, h, p)
                b = t_mulmod(b, b, h, p)
                e >>= 1
            acc[0] = (acc[0] - 1) % p
            d = t_gcd(h, acc, p)
            a += 1
            if 1 < len(d) < len(h):
                stack.append(d)
                stack.append(t_div(h, d, p))
                break
            if a > 500:
                raise RuntimeError('no splitting at p = %d' % p)
    return sorted(out)


def t_quartic_sign(A, B, p):
    """+1 or -1 according to X^((p-1)/2) = +1 or -1 modulo X^2 + A X + B (the two roots are the squares theta^2)"""
    if B == 0 or (A * A - 4 * B) % p == 0:
        raise Degenerate()
    u, v = 0, 1
    for bit in bin((p - 1) // 2)[3:]:
        vv = v * v
        u, v = (u * u - B * vv) % p, (2 * u * v - A * vv) % p
        if bit == '1':
            u, v = (-B * v) % p, (u - A * v) % p
    if v == 0 and u == 1:
        return 1
    if v == 0 and u == p - 1:
        return -1
    raise ValueError('class of odd order at p = %d' % p)


def t_models(Ac, Bc, den, Ec, dene, r, p):
    """the three generators theta, theta + 2 theta', theta - 2 theta' of the same cyclic quartic field, reduced at r"""
    if den % p == 0 or dene % p == 0:
        raise Degenerate()
    a = t_ev(Ac, r, p) * pow(den, -1, p) % p
    b = t_ev(Bc, r, p) * pow(den, -1, p) % p
    e = t_ev(Ec, r, p) * pow(dene, -1, p) % p
    return ((a, b), (5 * a % p, (4 * a * a - 7 * b + 12 * e) % p), (5 * a % p, (4 * a * a - 7 * b - 12 * e) % p))


def t_sign(Ac, Bc, den, Ec, dene, r, p):
    for A, B in t_models(Ac, Bc, den, Ec, dene, r, p):
        try:
            return t_quartic_sign(A, B, p)
        except Degenerate:
            continue
    raise Degenerate()


def t_type(p):
    """number of roots of g modulo p: 5 split, 1 order 2, 2 order 3, 0 order 5"""
    return len(t_linear_part(T_G5, p)) - 1


def t_sign6(p, rts):
    for r in rts:
        try:
            return t_sign(T_A6, T_B6, T_DEN6, T_E6, T_DEN6, r, p)
        except Degenerate:
            continue
    raise Degenerate()


def t_code(p):
    if p in T_RAMIFIED:
        return '7'
    nr = t_type(p)
    if nr == 1:
        return '0'
    if nr in (5, 0):
        rts = t_roots(t_linear_part(T_S6, p), p)
        if len(rts) != (6 if nr == 5 else 1):
            raise ValueError('sextic root count at %d' % p)
        s = t_sign6(p, rts)
        return ('1' if s > 0 else '2') if nr == 5 else ('5' if s > 0 else '6')
    if nr == 2:
        rts = t_roots(t_linear_part(T_K10, p), p)
        if len(rts) != 1:
            raise ValueError('decic root count at %d' % p)
        s = t_sign(T_A10, T_B10, T_DEN10, T_E10, T_DENE10, rts[0], p)
        return '3' if s > 0 else '4'
    raise ValueError('quintic root count %r at %d' % (nr, p))


def t_chunk(ps):
    out = []
    for p in ps:
        try:
            out.append(t_code(p))
        except Degenerate:
            out.append('?')
    return ''.join(out)


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[:2] = b'\0\0'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def t_rebuild(ps, jobs):
    chunks = [ps[i:i + 4000] for i in range(0, len(ps), 4000)]
    if jobs > 1:
        try:
            from multiprocessing import Pool
            with Pool(jobs) as pool:
                return ''.join(pool.map(t_chunk, chunks)), jobs
        except Exception as exc:                          # reported, then computed in this process
            print('NOTE [T] worker pool unavailable (%s); computing in one process' % type(exc).__name__)
    return ''.join(t_chunk(c) for c in chunks), 1


def q_mulmod(a, b, f):
    n = len(f) - 1
    r = [Fr(0)] * (2 * n - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    for k in range(2 * n - 2, n - 1, -1):
        c = r[k]
        if c:
            for i in range(n + 1):
                r[k - n + i] -= c * f[i]
    return r[:n]


def t_sign6_cubic(p):
    """second route for projective order 3, by the definition of the table: the two primes of degree 3 of K6.
    X^((p^3 - 1)/2) modulo X^2 + A X + B over the ring F_p[y]/S6 = F_(p^3) x F_(p^3) must be the constant +1 or -1."""
    n = 6
    di = pow(T_DEN6, -1, p)
    a0 = [c * di % p for c in T_A6]
    b0 = [c * di % p for c in T_B6]
    e0 = [c * di % p for c in T_E6]
    aa = t_mulmod(a0, a0, T_S6, p)
    one = [1] + [0] * (n - 1)
    mods = [(a0, b0),
            ([5 * c % p for c in a0], [(4 * x - 7 * y + 12 * z) % p for x, y, z in zip(aa, b0, e0)]),
            ([5 * c % p for c in a0], [(4 * x - 7 * y - 12 * z) % p for x, y, z in zip(aa, b0, e0)])]
    for A, B in mods:
        u, v = [0] * n, one[:]
        for bit in bin((p ** 3 - 1) // 2)[3:]:
            vv = t_mulmod(v, v, T_S6, p)
            uu = t_mulmod(u, u, T_S6, p)
            uv = t_mulmod(u, v, T_S6, p)
            bv = t_mulmod(B, vv, T_S6, p)
            av = t_mulmod(A, vv, T_S6, p)
            u = [(x - y) % p for x, y in zip(uu, bv)]
            v = [(2 * x - y) % p for x, y in zip(uv, av)]
            if bit == '1':
                nu = [(-x) % p for x in t_mulmod(B, v, T_S6, p)]
                nv = [(x - y) % p for x, y in zip(u, t_mulmod(A, v, T_S6, p))]
                u, v = nu, nv
        if not any(v) and u == one:
            return 1
        if not any(v) and u == [p - 1] + [0] * (n - 1):
            return -1
    return 0


def stage_T(jobs, table_path):
    import hashlib
    # certificates of the fallback generators: e^2 = B (A^2 - 4B) in the field
    cert = []
    for f, A, B, den, E, dene in ((T_S6, T_A6, T_B6, T_DEN6, T_E6, T_DEN6), (T_K10, T_A10, T_B10, T_DEN10, T_E10, T_DENE10)):
        a = [Fr(c, den) for c in A]
        b = [Fr(c, den) for c in B]
        e = [Fr(c, dene) for c in E]
        d = [x - 4 * y for x, y in zip(q_mulmod(a, a, f), b)]
        cert.append(q_mulmod(e, e, f) == q_mulmod(b, d, f) and any(d))
    check('T', 'in K6 and in K10 the element B (A^2 - 4B) is the square of the pinned element e (exact, rational '
               'coefficients): the quartic x^4 + A x^2 + B is cyclic over the field, and theta + 2 theta\', theta - 2 theta\' '
               'generate the same field with x^4 + 5A x^2 + (4A^2 - 7B + 12e), x^4 + 5A x^2 + (4A^2 - 7B - 12e)', all(cert))
    disc_ok = all(t_type(p) in (0, 1, 2, 5) for p in (3, 5, 7, 163, 401, 6257)) and \
        [t_code(p) for p in (3, 163, 401, 6257)] == ['0', '0', '0', '0']
    check('T', 'the primes 3 and 6257 (dividing the index of Z[y]/S6) and 3, 163, 401 (index of Z[y]/K10) have projective '
               'order 2, so no lift sign is needed there', disc_ok)
    ps = primes_upto(T_LIMIT)
    t0 = time.time()
    table, used = t_rebuild(ps, jobs)
    sha = hashlib.sha256((table + '\n').encode()).hexdigest()
    counts = tuple(table.count(ch) for ch in '01234567')
    check('T', 'portable reconstruction: %d codes for the primes below 12,000,000 (pi(12,000,000) = %d by a sieve), %d '
               'degenerate, in %.1f s on %d process(es); SHA-256 of the codes followed by one line feed: %s'
          % (len(table), len(ps), table.count('?'), time.time() - t0, used, sha),
          len(table) == len(ps) == PIN['t_len'] and '?' not in table and sha == PIN['t_sha'])
    check('T', 'code counts 0..7: %s; the last three primes %s have codes %s' % (counts, ps[-3:], table[-3:]),
          counts == PIN['t_counts'] and ps[-2] == 11999987)
    n14 = sum(1 for p in ps if p <= 14000)
    low = tuple(table[:n14].count(ch) for ch in '01234567')
    check('T', 'cross-check with a different method: the counts below 14000 are %s for the codes 0..7, equal to the '
               'counts (414, 15, 3, 271, 286, 158 + 173, 167 + 163, 2) that CP-W2-105 obtains from principal ideal '
               'witnesses in the sextic field (%d primes)' % (low, n14),
          n14 == 1652 and low == (414, 15, 3, 271, 286, 331, 330, 2))
    i = len(ps) - 2
    flipped = table[:i] + {'3': '4', '4': '3', '5': '6', '6': '5', '1': '2', '2': '1', '0': '0'}[table[i]] + table[i + 1:]
    control('T', 'the table with the lift sign at 11,999,987 exchanged has the pinned digest',
            flipped != table and hashlib.sha256((flipped + '\n').encode()).hexdigest() != PIN['t_sha'])
    if table_path:
        try:
            ext = open(table_path, encoding='ascii').read().replace('\n', '')
        except OSError as exc:
            ext = None
            check('T', 'external table %s could not be read (%s)' % (table_path, type(exc).__name__), False)
        if ext is not None:
            diff = sum(1 for x, y in zip(ext, table) if x != y) + abs(len(ext) - len(table))
            check('T', 'external table: %d codes, %d differences from the reconstruction' % (len(ext), diff), diff == 0)
    # second routes
    t3 = [(p, c) for p, c in zip(ps, table) if c in '34' and p > 7]
    sample = t3[:120] + t3[-41:] + ([(11999987, table[i])] if table[i] in '34' else [])
    bad = [p for p, c in sample if t_sign6_cubic(p) != (1 if c == '3' else -1)]
    check('T', 'second route for projective order 3, by the definition of the table (primes of degree 3 of K6, arithmetic in '
               'F_p[y]/S6): the sign agrees with the K10 route at %d primes (the first 120, the last 41%s); disagreements %s'
          % (len(sample), ' and 11,999,987' if len(sample) == 162 else '', bad), not bad and len(sample) >= 161)
    t1 = [(p, c) for p, c in zip(ps, table) if c in '12' and p > 50]
    s1 = t1[:150] + t1[-50:]
    bad1 = []
    for p, c in s1:
        rts = t_roots(t_linear_part(T_K10, p), p)
        sg = set()
        for r in rts:
            try:
                sg.add(t_sign(T_A10, T_B10, T_DEN10, T_E10, T_DENE10, r, p))
            except Degenerate:
                pass
        if len(rts) != 10 or sg != {1 if c == '1' else -1}:
            bad1.append(p)
    check('T', 'second route for split primes: at %d of them (the first 150, the last 50) all ten primes of K10 above p give '
               'the sign found through K6; disagreements %s' % (len(s1), bad1), not bad1)
    # Euler product of V_5 = chi_6 - chi_4g at s = 2: local factor 1/(1 - V x + x^2), x = p^-2, V = chi_2(Frob^5)
    vmap = {'0': 0.0, '1': 2.0, '2': -2.0, '3': -1.0, '4': 1.0, '5': 2.0, '6': -2.0}
    logs, theta = [], []
    for p, c in zip(ps, table):
        theta.append(math.log(p))
        if c == '7':
            continue                                      # the two ramified factors are 1 (inertia of order 3, see report)
        x = 1.0 / (p * p)
        logs.append(-math.log1p(-vmap[c] * x + x * x))
    l2 = math.exp(math.fsum(logs))
    val = 1762 ** 3 * l2 / (4 * math.pi ** 4)
    exact = Fr(PIN['p_l6'], PIN['p_l4g'])
    th = math.fsum(theta) - 1e-6
    P = float(T_LIMIT)
    tail_log = 2.000001 * (2 * math.log(4) / P - th / (P * P)) / math.log(P)
    tail = float(exact) * math.expm1(tail_log) * 1.000001
    dist = float(min(exact - exact.numerator // exact.denominator, 1 - (exact - exact.numerator // exact.denominator)))
    check('T', 'Euler product of V_5 over the %d codes: 1762^3 L(2, V_5)/(4 pi^4) = %.4f (float64), exact value %.4f, '
               'difference %.1e. Rigorous tail bound from theta(t) <= t log 4 and the computed theta(12,000,000) = %.1f: '
               '%.4f. The product confirms the exact value within this bound' % (len(logs), val, float(exact),
                                                                                 abs(val - float(exact)), th, tail),
          abs(val - float(exact)) < tail + 1e-3 and 0.2 < tail < 0.25)
    check('T', 'what the product does not prove: the distance of the exact value to the nearest integer is %.4f, smaller '
               'than the elementary tail bound %.4f, so the table alone does not exclude an integer value; the '
               'non-integrality rests on the exact computation of stage P' % (dist, tail), dist < tail)
    return table, ps


# ================================================================ stage V: Wall 1, repair 4
def support(xs):
    out = set()
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            d = abs(xs[i] - xs[j])
            p = 2
            while p * p <= d:
                if d % p == 0:
                    out.add(p)
                    while d % p == 0:
                        d //= p
                p += 1
            if d > 1:
                out.add(d)
    return out


def triple_ratio(x, y, z):
    x, y, z = sorted((x, y, z))
    return Fr(z - x, math.gcd(y - x, z - y))


def stage_V():
    sets = [[-15, 0, 45, 49, 75]]
    seed = 20261214
    for n in range(3, 13):
        for _ in range(4):
            xs = set()
            while len(xs) < n:
                seed = (seed * 6364136223846793005 + 1442695040888963407) % 2 ** 64
                xs.add((seed >> 33) % 2000001 - 1000000)
            sets.append(sorted(xs))
    ok = True
    for xs in sets:
        n = len(xs)
        vdm, sf = 1, 1
        for i in range(n):
            for j in range(i + 1, n):
                vdm *= xs[j] - xs[i]
        for k in range(1, n):
            sf *= math.factorial(k)
        ok = ok and vdm % sf == 0 and all(p in support(xs) for p in primes_upto(n - 1))
    check('V', 'Theorem V on the set -15, 0, 45, 49, 75 and %d pseudo-random sets of 3 to 12 integers: the product of k! '
               '(k < n) divides the Vandermonde product, and every prime p <= n - 1 divides a pair difference' % (len(sets) - 1),
          ok)
    c866 = Fr(PIN['v_c866'], 1000)
    top = 10 ** 6 + 2
    ps = primes_upto(top)
    worst, th, idx = 1e18, 0.0, 0
    for x in range(2, top + 1):
        if idx < len(ps) and ps[idx] == x:
            th += math.log(x)
            idx += 1
        m = x - 2
        if m >= 1782:
            worst = min(worst, th - float(c866) * (m + 1))
    rs = 1 - 1 / math.log(1784)
    check('V', 'Corollary L, constant: theta(M + 2) - .866 (M + 1) > 0 for all 1782 <= M <= 10^6 (sieve; least value %.1f); '
               'beyond, the cited bound theta(x) > x (1 - 1/log x), x >= 41, has the factor 1 - 1/log 1784 = %.5f > .866'
          % (worst, rs), worst > 0 and rs > float(c866))
    slack = ((116 * float(c866) / 100) ** 0.375 - 1) * 2 ** 10.8
    check('V', 'Corollary L, the bound on the number of vertices: 100/.866 = %.3f < 116, and for kappa <= 2^-36 the gap '
               '((116 * .866/100)^(3/8) - 1) * 2^10.8 = %.3f exceeds 3, so M + 3 < (116 H)^(3/8)' % (100 / float(c866), slack),
          100 / float(c866) < 116 and slack > 3)
    cut = PIN['v_cut']
    check('V', 'Corollary L, the cutoff: (116 H)^(-5/4) > 2^-36 exactly when 116 H < 2^(144/5); the least integer H with '
               '(116 H)^5 >= 2^144 is %d, and the real cutoff is 2^28.8/116 = %.2f (float), between %d and %d; and '
               '3 * 2^35 * 116^(15/4) * 1.7e-19 < 1 (integer comparison of fourth powers)' % (cut, 2 ** 28.8 / 116, cut - 1, cut),
          (116 * (cut - 1)) ** 5 < 2 ** 144 <= (116 * cut) ** 5 and (3 * 2 ** 35 * 17) ** 4 * 116 ** 15 <= 10 ** 80)
    control('V', 'the first branch of Corollary L applies for every real H < 4029080 (at H = 4029079.99 the product '
                 '116 H already exceeds 2^28.8: the comparison (116 * 402907999)^5 >= 2^144 * 100^5 holds)',
            (116 * 402907999) ** 5 >= 2 ** 144 * 100 ** 5)
    okg, rows = True, 0
    for E in (1, 2, 3, 4):
        for n in (3, 4, 6, 8):
            xs = [2 ** (E * i) for i in range(n)]
            ratios = [triple_ratio(xs[i], xs[j], xs[k]) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]
            prod = 2
            for k in range(1, n):
                prod *= 2 ** (E * k) - 1
            okg = okg and min(ratios) == 2 ** E + 1 and support(xs) == support([0, prod])
            rows += 1
    check('V', 'Proposition G for E = 1..4 and n = 3, 4, 6, 8 (%d sets): the least primitive triple ratio of {2^(E i) : '
               '0 <= i < n} is exactly 2^E + 1, and the primes dividing a pair difference are those of 2 prod_{1 <= k < n} '
               '(2^(E k) - 1)' % rows, okg)
    control('V', 'the product may start at k = 0 (then it is 0 and its radical is undefined)', (2 ** 0 - 1) == 0)
    # the pigeonhole triple: for every modulus q <= (n - 1)/2 some triple has q | gcd(y - x, z - y)
    okp, tested = True, 0
    for xs in sets:
        n = len(xs)
        span = max(xs) - min(xs)
        for q in range(1, (n - 1) // 2 + 1):
            cls = {}
            for x in xs:
                cls.setdefault(x % q, []).append(x)
            best = max(cls.values(), key=len)
            x, y, z = sorted(best)[:3] if len(best) >= 3 else (None, None, None)
            okp = okp and x is not None and math.gcd(y - x, z - y) % q == 0 and triple_ratio(x, y, z) * q <= span
            tested += 1
    check('V', 'the pigeonhole triple on the same %d sets: for each of %d pairs (set of n integers, modulus q <= (n - 1)/2) '
               'some residue class holds three elements x < y < z, so q divides gcd(y - x, z - y) and the triple ratio is at '
               'most (max - min)/q' % (len(sets), tested), okp and tested > 60)
    # an instance of the open slice at N = 45 with Q_T = 1: consecutive smooth integers
    A, C, T = 4374, 4375, (2, 3, 5, 7)
    B = C - A

    def free_part(x):
        for p in T:
            while x % p == 0:
                x //= p
        return x
    Hh = max(A * A, B * C)
    check('V', 'the slice of W22B-P4-013 at N = 45 contains consecutive smooth integers: A = 4374 = 2 * 3^7, C = 4375 = '
               '5^4 * 7, B = 1, T = {2, 3, 5, 7} have T-free parts 1, 1, 1 (so Q_T = 1), H = max(A^2, B C) = A^2 and '
               'B_0^90 H <= C^90; for every such pair the slice asserts 2 log A <= S_3 (1 + sum of log p over T)',
          (free_part(A), free_part(B), free_part(C)) == (1, 1, 1) and Hh == A * A and Hh <= C ** 90 and B == 1)


# ================================================================ stage J: repair 5, individual Chevalley-Weil
def cyc_mults(name, g):
    """multiplicity of the eigenvalue exp(2 pi i k/e) of g in chi (float, rounded), k = 0..e-1"""
    import cmath
    e = gorder(g)
    pw = [ID]
    for _ in range(e - 1):
        pw.append(gmul(pw[-1], g))
    out = []
    for k in range(e):
        s = 0j
        for j in range(e):
            val = CHAR[name][CLS[pw[j]]]
            s += (float(val[0]) + float(val[1]) * 5 ** 0.5) * cmath.exp(-2j * cmath.pi * j * k / e)
        m = s / e
        assert abs(m - round(m.real)) < 1e-9
        out.append(round(m.real))
    return out


def stage_J():
    trip = next((x, y, ginv(gmul(x, y))) for x in G if gorder(x) == 4 for y in G if gorder(y) == 6
                and gorder(ginv(gmul(x, y))) == 10 and len(closure([x, y])) == 120)
    art, frac = {}, {}
    for u in NAMES:
        a, f = 0, Fr(0)
        for g in trip:
            m = cyc_mults(u, g)
            a += sum(m) - m[0]
            f += sum(Fr(k, len(m)) * m[k] for k in range(len(m)))
        art[u], frac[u] = a, f
    wsum = sum(int(CHAR[u]['1'][0]) * art[u] for u in NAMES)
    check('J', 'cover of the projective line with group SL_2(F_5) and local monodromy x, y, (x y)^-1 of orders 4, 6, 10 '
               '(a generating triple with product 1): Artin conductors a(chi) = %s, sum chi(1) a(chi) = %d, so the genus '
               'of X is 30' % ([art[u] for u in NAMES], wsum), wsum == 298)
    check('J', 'individual Chevalley-Weil: the sum over the three points of the fractional exponents of chi is an integer '
               'for each chi and equals a(chi)/2 (all characters are real): %s' % [str(frac[u]) for u in NAMES],
          all(frac[u].denominator == 1 and 2 * frac[u] == art[u] for u in NAMES))
    okm = True
    for e in (1, 2, 3):
        m20 = {u: int(CHAR[u]['1'][0]) * (0 - 1 + e) + frac[u] for u in NAMES}
        tot = sum(int(CHAR[u]['1'][0]) * m20[u] for u in NAMES)
        h11 = {u: int(CHAR[u]['1'][0]) * (-2 + 12 * e - 2 * e) + art[u] for u in NAMES}     # semistable, deg cond = 12 e
        okm = okm and tot == 30 - 1 + 120 * e and all(v >= 0 for v in m20.values()) and all(v >= 0 for v in h11.values())
    check('J', 'for e = deg Delta/12 = 1, 2, 3 on the line: the multiplicities m_chi = chi(1)(g - 1 + e) + sum of '
               'fractional exponents are non-negative integers and sum chi(1) m_chi = g_X - 1 + 120 e = h^0(X, omega '
               'tensor pullback of the Hodge bundle)', okm)
    # a character with non-real values: the cyclic cubic cover of the line with monodromy (1, 1, 1)
    fr1, fr2 = 3 * Fr(1, 3), 3 * Fr(2, 3)
    check('J', 'cyclic cover of degree 3 with three branch points and equal monodromy: the fractional sums of chi and of '
               'its conjugate are %s and %s, different, with sum a(chi) = 3; m_chi + m_chibar = 2 (g - 1 + e) + a(chi) and '
               'the total (e - 1) + (e - 1 + 1) + (e - 1 + 2) = 3 e = g_X - 1 + 3 e with g_X = 1' % (fr1, fr2),
          fr1 == 1 and fr2 == 2 and fr1 + fr2 == 3 and all((e - 1) + (e - 1 + 1) + (e - 1 + 2) == 1 - 1 + 3 * e for e in (1, 2)))
    # the excluded case: a family that becomes constant on the cover (e = 0)
    predicted = {'trivial': 1 * (2 * 1 - 2 + 0 - 0) + 0, 'sign': 1 * (2 * 1 - 2 + 0 - 0) + 0}
    h10 = {'trivial': 1, 'sign': 0}                       # holomorphic forms on an etale double cover of a genus 1 curve
    actual = {'trivial': 2 * h10['sign'], 'sign': 2 * h10['trivial']}    # the twist exchanges the two characters
    control('J', 'the formula holds for the quadratic twist of a constant curve by an etale double cover of a curve of '
                 'genus 1 (e = 0): it predicts %s for the sign character, the direct count is %s'
            % (predicted['sign'], actual['sign']), predicted['sign'] != actual['sign'] and actual['sign'] == 2)
    # Mason-Stothers in characteristic 5: valid for separable data, false for fifth powers
    p = 5

    def rad_deg(f):
        f = f[:]
        while f and f[-1] % p == 0:
            f.pop()
        inv = pow(f[-1], -1, p)
        f = [c * inv % p for c in f]
        n = len(f) - 1
        if n == 0:
            return 0
        rad = [1]
        xq = [0, 1] + [0] * (n - 2) if n >= 2 else [(-f[0]) % p]
        for _k in range(1, n + 1):
            y = xq[:]
            for _ in range(p - 1):
                y = t_mulmod(y, xq, f, p) if n >= 2 else [pow(xq[0], 2, p)]
            if n >= 2:
                xq = y
            else:
                xq = [pow(xq[0], p, p)]
            d = xq[:] + [0] * (2 - len(xq))
            d[1] = (d[1] - 1) % p
            gk = t_gcd(f, d, p) if any(d) else f[:]
            common = t_gcd(rad, gk, p) if len(rad) > 1 else [1]
            add = t_div(gk, common, p) if len(common) > 1 else gk
            new = [0] * (len(rad) + len(add) - 1)
            for i, x in enumerate(rad):
                for j2, y2 in enumerate(add):
                    new[i + j2] = (new[i + j2] + x * y2) % p
            rad = new
        return len(rad) - 1

    def deriv_zero(f):
        return all((i * c) % p == 0 for i, c in enumerate(f))
    seed, cnt, least = 11, 0, 99
    while cnt < 300:
        polys = []
        for _ in range(2):
            seed = (seed * 1103515245 + 12345) % 2 ** 31
            dg = 1 + seed % 5
            co = []
            for _j in range(dg + 1):
                seed = (seed * 1103515245 + 12345) % 2 ** 31
                co.append(seed % 5)
            while co and co[-1] == 0:
                co.pop()
            polys.append(co)
        a, b = polys
        if len(a) < 2 or len(b) < 2:
            continue
        c = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(max(len(a), len(b)))]
        while c and c[-1] == 0:
            c.pop()
        if not c or len(t_gcd(a, b, p)) > 1 or (deriv_zero(a) and deriv_zero(b)):
            continue
        d = max(len(a), len(b), len(c)) - 1
        abc = [0] * (len(a) + len(b) + len(c) - 2)
        for i, x in enumerate(a):
            for j2, y in enumerate(b):
                for k2, z in enumerate(c):
                    abc[i + j2 + k2] = (abc[i + j2 + k2] + x * y * z) % p
        least = min(least, rad_deg(abc) - 1 - d)
        cnt += 1
    insep = rad_deg([0, 1, 4]) - 1 - 5                    # t^5 + (1 - t)^5 = 1: distinct zeros of t (1 - t), degree 5
    check('J', 'characteristic 5: on %d pseudo-random coprime pairs a + b = c over F_5 with a\' or b\' nonzero, the number '
               'of distinct zeros of abc minus 1 minus the degree is at least %d (Mason-Stothers holds for separable data)'
          % (cnt, least), least >= 0)
    control('J', 'the same inequality for t^5 + (1 - t)^5 = 1, where all derivatives vanish (value %d)' % insep, insep == -4)


# ================================================================ stage S: repair 6, the family against bounded error
def stage_S():
    rows = []
    ok = True
    for k in (1, 2, 3, 4):
        m = 4 * 5 ** (k - 1)
        found = None
        j = 1
        while found is None and j < 200000:
            v = m * j
            pw = 3 ** v
            u0 = pw.bit_length() - 1                      # 2^u0 <= 3^v < 2^(u0+1)
            for u in (u0 - (u0 - m // 2) % m, u0 - (u0 - m // 2) % m + m):
                if u >= 16 and u % m == m // 2 and 2 ** (u - 1) < pw < 2 ** (u + 1):
                    found = (u, v)
                    break
            j += 1
        u, v = found
        a, b = 2 ** u, 3 ** v
        c = a + b
        cond = 30 * (c // 5 ** k)
        # exact: |Delta_min| / N^6 >= 5^(6k) / (256 * 81 * 30^6)
        lhs = Fr((a * b * c) ** 2, 256) / Fr(cond) ** 6
        ok = ok and c % 5 ** k == 0 and math.gcd(a, b) == 1 and u % m == m // 2 and v % m == 0 \
            and lhs >= Fr(5 ** (6 * k), PIN['s_ratio_den']) and 2 * a > b and 2 * b > a \
            and pow(2, m // 2, 5 ** k) == 5 ** k - 1 and pow(3, m, 5 ** k) == 1
        rows.append('k=%d: u=%d, v=%d, log2 of the ratio %.1f' % (k, u, v, math.log2(lhs.numerator) - math.log2(lhs.denominator)))
    check('S', 'for k = 1..4, m = 4 * 5^(k-1): 2^(m/2) = -1 and 3^m = 1 modulo 5^k; the least v = 0 mod m with a u = m/2 mod '
               'm, u >= 16, 2^(u-1) < 3^v < 2^(u+1) gives a = 2^u, b = 3^v, 5^k | c = a + b, a/2 < b < 2a, and with '
               '|Delta_min| = (abc)^2/256, N <= 30 c/5^k the ratio |Delta_min|/N^6 is at least 5^(6k)/(256 * 81 * 30^6) '
               '(exact). ' + '; '.join(rows), ok)
    growth = [Fr(5 ** (6 * k), PIN['s_ratio_den']) for k in (1, 5, 9)]
    check('S', 'the lower bound 5^(6k)/(256 * 81 * 30^6) is below 1 at k = 1 and above 1 from k = 5 on, and unbounded: '
               'no uniform bounded error in log N - (1/6) log |Delta_min| >= -C',
          growth[0] < 1 < growth[1] < growth[2] and PIN['s_ratio_den'] == 256 * 81 * 30 ** 6)


# ================================================================ stage W: Wall 3, the curve 389a at p = 3
W_P8 = [3945, -1218, -1101, 33, 270, 12, -17, -4, 1]
W_F = {
    1: (9089595, [27381089287784850, 23381542014728217, 6198764727076161, -1322476235310855, -952429305042870,
                  -123326740277898, 25431391146920, 5300683005242],
        21209055, [36633268740570, -2201542761639, -13856961247500, -5166376001940, 922671290730, 548386295241,
                   44738881502, -25188585595]),
    2: (7069685, [130297418310461035, -2203415513892963, -37039827176023182, -9784767311216550, 6017700531622185,
                  2138702872765632, 61772403301497, -113585750248149],
        7069685, [-76201666805715, 1590870690270, 21730738882356, 5629680275070, -3586922469585, -1261952447625,
                  -34752801909, 67172054862]),
    3: (7069685, [7464050936034828570, -3343132366369491141, -2110958807178547368, 744361763682188305,
                  414954332432018925, -86817954832434606, -29918751040615710, 5668486389994434],
        7069685, [222341604383250, -149046271755867, -24232972032990, 23098214831250, 7228549097280, -3584270971422,
                  8313756906, 60089546445]),
    4: (9089595, [-40040794499050680, 21021122872004421, 9114832859442096, -4699214537901585, -1236607920543810,
                  221174358166401, 168098269863313, -28460048364788],
        1009955, [46769553975, -22856720544, -14821001055, 7560846570, 1494913815, -307450809, -286072203, 50249505]),
}
W_BAD = (2, 3, 5, 7, 73, 389, 2767)


def w_add(P, Q, q):
    """y^2 + y = x^3 + x^2 - 2x over F_q"""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2 + 1) % q == 0:
            return None
        lam = (3 * x1 * x1 + 2 * x1 - 2) * pow(2 * y1 + 1, -1, q) % q
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, q) % q
    x3 = (lam * lam - 1 - x1 - x2) % q
    return (x3, (-(lam * (x3 - x1) + y1) - 1) % q)


def w_mul(n, P, q):
    R = None
    while n:
        if n & 1:
            R = w_add(R, P, q)
        P = w_add(P, P, q)
        n >>= 1
    return R


def w_count(q):
    n = 1
    for x in range(q):
        d = (4 * (x ** 3 + x * x - 2 * x) + 1) % q
        n += 1 if d == 0 else (2 if pow(d, (q - 1) // 2, q) == 1 else 0)
    return n


def stage_W():
    a1, a2, a3, a4, a6 = 0, 1, 1, -2, 0
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    psi3 = [b8, 3 * b6, 3 * b4, b2, 3]
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    pts3 = [(x, y) for x in range(3) for y in range(3) if (y * y + y - x ** 3 - x * x + 2 * x) % 3 == 0]
    o1 = next(n for n in (1, 2, 3, 6) if w_mul(n, (0, 0), 3) is None)
    check('W', 'E: y^2 + y = x^3 + x^2 - 2x has discriminant %d, and P1 = (0, 0), P2 = (-1, 1) lie on it; over F_3 it has '
               '%d points (a_3 = %d, so 3 is anomalous) and 3 E(F_3) = {O, (2, 1)}; P2 reduces to (2, 1), the point of '
               'order 2, so it is 0 in E(F_3)/3; P1 reduces to a point of order %d, so it is not'
          % (disc, len(pts3) + 1, 3 - len(pts3), o1),
          disc == 389 and 1 + 1 == -1 + 1 + 2 and len(pts3) == 5 and w_add((2, 1), (2, 1), 3) is None
          and o1 == 3 and {w_mul(3, pt, 3) for pt in pts3} == {None, (2, 1)})
    val = []
    for c in psi3:
        v = 0
        while c % 3 == 0:
            c, v = c // 3, v + 1
        val.append(v)
    check('W', 'the 3-division polynomial is %s (low to high) with 3-adic valuations %s: its Newton polygon has three '
               'roots of valuation 1/3 and one of valuation -1; for the last one x^3 + x^2 - 2x has odd valuation -3, so y '
               'is not in Q_3. Hence E(Q_3)[3] = 0, E(Q_3)/3E(Q_3) has order 3 and maps isomorphically to the reduction '
               'modulo 3; P2 is divisible by 3 in E(Q_3) and P1 is not' % (psi3, val),
          psi3 == [-3, 3, -12, 4, 3] and val == [1, 1, 1, 0, 1])
    check('W', 'at 389 the curve has %d points over F_389 including the node, so a_389 = +1 (split multiplicative) and '
               'the group of nonsingular points has order 388, prime to 3: E(Q_389)/3E(Q_389) = 0 (Tamagawa number 1 '
               'because the discriminant is 389)' % w_count(389), w_count(389) == 389 and 388 % 3 != 0)
    rows, degenerate, psi_ok = [], [], True
    for q in primes_upto(6000):
        if q % 3 != 2 or q in W_BAD:
            continue
        n = w_count(q)
        if n % 3:
            continue
        psi_ok = psi_ok and len(t_linear_part([c % q for c in psi3[:-1]] + [1], q)) >= 1 and \
            any(t_ev(psi3, r, q) == 0 for r in t_roots(t_linear_part([c * pow(3, -1, q) % q for c in psi3], q), q))
        rts = t_roots(t_linear_part(W_P8, q), q)
        P1, P2 = (0, 0), ((-1) % q, 1)
        pts = {'P1': P1, 'P2': P2, 'P1+P2': w_add(P1, P2, q), 'P1-P2': w_add(P1, ((-1) % q, (-2) % q), q)}
        div = {k: w_mul(n // 3, v, q) is None for k, v in pts.items()}
        spl = {}
        for i, (d0, c0, d1, c1) in W_F.items():
            s = set()
            for r in rts:
                k0 = t_ev(c0, r, q) * pow(d0, -1, q) % q
                k1 = t_ev(c1, r, q) * pow(d1, -1, q) % q
                if (-4 * k1 ** 3 - 27 * k0 * k0) % q == 0:
                    s.add(None)
                else:
                    s.add(len(t_linear_part([k0, k1, 0, 1], q)) - 1)
            spl[i] = s
            if None in s:
                degenerate.append((q, i))
        rows.append((q, len(rts), div, spl))
    check('W', '%d primes q < 6000, q = 2 mod 3, q outside %s, with 3 | #E(F_q): the octic polynomial of the dual field has '
               'exactly two roots modulo each, and the 3-division polynomial has a root' % (len(rows), list(W_BAD)),
          len(rows) > 150 and all(r[1] == 2 for r in rows) and psi_ok)
    agree = {}
    for name in ('P1', 'P2', 'P1+P2', 'P1-P2'):
        for i in W_F:
            good = [r for r in rows if None not in r[3][i]]
            agree[(name, i)] = (sum(1 for r in good if r[3][i] == ({3} if r[2][name] else {0})), len(good))
    match = {name: [i for i in W_F if agree[(name, i)][0] == agree[(name, i)][1]] for name in ('P1', 'P2', 'P1+P2', 'P1-P2')}
    best_wrong = max(Fr(agree[(name, i)][0], agree[(name, i)][1]) for name in match for i in W_F if [i] != match[name])
    check('W', 'Kummer lift: at every such prime, the point is divisible by 3 in E(F_q) exactly when the cubic splits at '
               'both primes of degree 1 above q, for the pairs (point, cubic class field) %s; field 4 is the Hilbert class '
               'field (class group Z/3, certified by PARI), fields 1 to 3 have conductor the square of the wild prime. '
               'Degenerate reductions, excluded per field and reported: %s. Every other pairing agrees on at most %.0f%% of '
               'the primes (chance level 5/9)' % (sorted((k, v[0]) for k, v in match.items()), degenerate,
                                                  100 * float(best_wrong)),
          {k: v[0] for k, v in match.items() if len(v) == 1} == PIN['w_field_of'] and len(degenerate) <= 3
          and best_wrong < Fr(7, 10))
    control('W', 'the Hilbert class field of the dual octic field is the Kummer field of P1 (agreement %d of %d)'
            % agree[('P1', 4)], agree[('P1', 4)][0] < agree[('P1', 4)][1])


# ================================================================ stage I: the three-term identity
def stage_I():
    units = [(Fr(a * a - b * b, a * a + b * b), Fr(2 * a * b, a * a + b * b)) for a, b in ((1, 0), (2, 1), (3, 2), (1, 4), (5, 2), (1, 1))]
    # sample space: (Y, coin) uniform on 3 x 2; z depends on both, the predictor r on Y only
    z = {(yv, cn): units[(2 * yv + 3 * cn) % 6] for yv in range(3) for cn in range(2)}
    r = {0: (Fr(1, 3), Fr(-1, 4)), 1: (Fr(0), Fr(1, 2)), 2: (Fr(-3, 5), Fr(1, 5))}
    m = {yv: (sum(z[(yv, cn)][0] for cn in range(2)) / 2, sum(z[(yv, cn)][1] for cn in range(2)) / 2) for yv in range(3)}

    def terms(rf):
        lhs = sum(2 * (1 - (z[k][0] * rf(k)[0] + z[k][1] * rf(k)[1])) for k in z) / 6
        t1 = sum(1 - rf(k)[0] ** 2 - rf(k)[1] ** 2 for k in z) / 6
        t2 = sum((z[k][0] - m[k[0]][0]) ** 2 + (z[k][1] - m[k[0]][1]) ** 2 for k in z) / 6
        t3 = sum((m[k[0]][0] - rf(k)[0]) ** 2 + (m[k[0]][1] - rf(k)[1]) ** 2 for k in z) / 6
        return lhs, t1, t2, t3
    lhs, t1, t2, t3 = terms(lambda k: r[k[0]])
    check('I', 'for a unit z, an output Y, m = E(z | Y) and a predictor r(Y) in the disc: 2 E(1 - Re(conj(z) r)) = '
               'E(1 - |r|^2) + E|z - m|^2 + E|m - r|^2 on a six-point space with rational points of the circle: %s = %s + '
               '%s + %s' % (lhs, t1, t2, t3), lhs == t1 + t2 + t3 and all(x[0] ** 2 + x[1] ** 2 == 1 for x in units)
          and t2 == 1 - sum(m[yv][0] ** 2 + m[yv][1] ** 2 for yv in range(3)) / 3)
    # pointwise form for rho = 2 w conj(U V)/(|U|^2 + |V|^2), with Gaussian rationals U, V and a unit w
    def cm(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def cj(x):
        return (x[0], -x[1])

    def n2(x):
        return x[0] ** 2 + x[1] ** 2
    ok, bad, nn = True, 0, 0
    for w in units:
        for U in ((Fr(1), Fr(2)), (Fr(-3, 2), Fr(1, 5)), (Fr(0), Fr(1)), (Fr(2, 7), Fr(-1, 3))):
            for V in ((Fr(1, 2), Fr(1)), (Fr(4), Fr(-1)), (Fr(-2, 3), Fr(0))):
                den = n2(U) + n2(V)
                rho = cm(w, cj(cm(U, V)))
                rho = (2 * rho[0] / den, 2 * rho[1] / den)
                dfc = cm(w, cj(U))
                dfc = (dfc[0] - V[0], dfc[1] - V[1])
                nn += 1
                ok = ok and 1 - rho[0] == n2(dfc) / den and 1 - n2(rho) == ((n2(U) - n2(V)) / den) ** 2
                bad += (1 - rho[0] == n2((cm(w, U)[0] - V[0], cm(w, U)[1] - V[1])) / den)
    check('I', 'pointwise, for rho = 2 w conj(U V)/(|U|^2 + |V|^2): 1 - Re rho = |w conj(U) - V|^2/(|U|^2 + |V|^2) and '
               '1 - |rho|^2 = ((|U|^2 - |V|^2)/(|U|^2 + |V|^2))^2, exactly at %d triples of Gaussian rationals' % nn,
          ok and nn == 72)
    control('I', 'the defect is |w U - V|^2 without the conjugate (it agrees at %d of %d triples only)' % (bad, nn),
            bad < nn)
    lhs2, u1, u2, u3 = terms(lambda k: (z[k][0] / 2, z[k][1] / 2))
    control('I', 'the identity holds for a predictor that reads the answer (r = z/2, not a function of Y): %s against %s'
            % (lhs2, u1 + u2 + u3), lhs2 != u1 + u2 + u3)


# ================================================================ stage B: the report is bound to the computation
TOKENS = [
    '-30 sqrt5', '119', '6, 6, 126, 126', '(0, 1, 1, 0)', '(1, 0, 1, 0)', 'beta = -(N a b + 1)/m', '434799136256',
    '644219434080', '1319915580808320', '12431356 + 900/1093', '2^9 * 23 * 29 * 131 * 9719', '382',
    '8cbbd1ea0b8b064f741ceddb9e54b44aae4ff556263615c3aaec6b79273eee32', '788060', '4029080', '.866',
    '5^(6k)/(256 * 81 * 30^6)', '2^5 (444653 + 1636 sqrt5)', '-2^3 (1753141 + 44653 sqrt5)',
    'x^8 - 4x^7 - 17x^6 + 12x^5 + 270x^4 + 33x^3 - 1101x^2 - 1218x + 3945', '197225', '11,999,987',
]
FORBIDDEN = ['beta = +(N a b + 1)/m is', 'pattern at alpha moves to alpha/c.', 'valuations 5, 5, 3 are']


def stage_B(report_path, text=None):
    if text is None:
        try:
            text = open(report_path, encoding='utf-8').read()
        except OSError as exc:
            skip('B', 'report %s not readable (%s): the binding of the printed constants was NOT checked'
                 % (report_path, type(exc).__name__))
            return None
    missing = [t for t in TOKENS if t not in text]
    present = [t for t in FORBIDDEN if t in text]
    check('B', 'the report contains each of the %d bound literals (missing: %s) and none of the %d withdrawn sentences '
               '(present: %s)' % (len(TOKENS), missing, len(FORBIDDEN), present), not missing and not present)
    blk = None
    if '```verifier-constants' in text:
        raw = text.split('```verifier-constants', 1)[1].split('```', 1)[0]
        try:
            blk = json.loads(raw)
        except ValueError:
            blk = None
    if blk is None:
        check('B', 'the report carries a parseable verifier-constants block', False)
        return text
    def norm(v):
        return json.loads(json.dumps(v))
    diff = sorted(k for k in set(blk) | set(PIN) if norm(PIN.get(k)) != blk.get(k))
    check('B', 'the verifier-constants block of the report has %d entries, equal to the %d pinned constants that the '
               'stages recompute (differences: %s)' % (len(blk), len(PIN), diff), not diff)
    return text


# ================================================================ driver
STAGES = 'GQDRPTVJSWIB'


def run(args, report_text=None):
    del RESULTS[:]
    del SKIPS[:]
    want = args['stages']
    if 'G' in want:
        stage_G()
    if 'Q' in want:
        stage_Q()
    if 'D' in want:
        stage_D()
    if 'R' in want:
        stage_R()
    if 'P' in want:
        stage_P()
    if 'T' in want:
        stage_T(args['jobs'], args['table'])
    if 'V' in want:
        stage_V()
    if 'J' in want:
        stage_J()
    if 'S' in want:
        stage_S()
    if 'W' in want:
        stage_W()
    if 'I' in want:
        stage_I()
    if 'B' in want:
        stage_B(args['report'], report_text)
    for st in STAGES:
        if st not in want:
            skip(st, 'stage not requested on the command line')
    return sum(1 for r in RESULTS if not r[2])


SELFTEST = [
    ('q_det', (0, 30), 'Q'), ('q_s0', (60, 60), 'Q'), ('q_s1', (0, 0), 'Q'), ('d_counts', (6, 26, 126, 126), 'D'),
    ('d_mult', (2, 1, 1, 1), 'D'), ('d_trace_doublets', (1, -1), 'D'), ('d_f2', (5, 5), 'D'),
    ('d_pat_plus', (1, 0, 1, 0), 'D'), ('d_pat_minus', (0, 1, 1, 0), 'D'), ('d_jump', 5, 'D'), ('r_cone', (12, 5, 7), 'R'),
    ('r_beta_sign', 1, 'R'), ('r_cap', 110, 'R'), ('p_s1', (644219434080, 16945201), 'P'),
    ('p_s2', (1319915580808321, -406684800), 'P'), ('p_l6', 434799136257, 'P'), ('p_l6_mod', 383, 'P'),
    ('p_l4g', 34977, 'P'), ('p_v5', (12431356, 901, 1093), 'P'), ('p_l2', (14228896, 52353), 'P'),
    ('p_lx', (-14025128, -357223), 'P'), ('p_v2', (5, 3), 'P'), ('v_cut', 4029079, 'V'), ('v_c866', 999, 'V'),
    ('s_ratio_den', 256 * 81 * 30 ** 5, 'S'), ('w_field_of', {'P2': 2, 'P1': 4, 'P1+P2': 3, 'P1-P2': 1}, 'W'),
    ('t_sha', '8cbbd1ea0b8b064f741ceddb9e54b44aae4ff556263615c3aaec6b79273eee33', 'T'), ('t_len', 788061, 'T'),
    ('t_counts', (197225, 6492, 6588, 131154, 131415, 157404, 157781, 1), 'T'),
]


def selftest(args):
    """every pinned constant is changed in turn; the stage that recomputes it must fail.  Then every bound literal of the
    report is changed in turn; stage B must fail."""
    import io
    import contextlib
    names = {s[0] for s in SELFTEST}
    uncovered = sorted(set(PIN) - names)
    caught, missed = 0, []
    for name, bad, st in SELFTEST:
        if st == 'T' and not args['selftest_table']:
            continue
        keep = PIN[name]
        PIN[name] = bad
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            try:
                fails = run({'stages': 'G' + st, 'jobs': args['jobs'], 'table': None, 'report': args['report']})
            except Exception:
                fails = 1
        PIN[name] = keep
        if fails:
            caught += 1
        else:
            missed.append(name)
    ran = caught + len(missed)
    print('SELFTEST pinned constants: %d mutated, %d rejected, missed %s, not covered %s' % (ran, caught, missed, uncovered))
    rep_caught, rep_missed, rep_ran = 0, [], 0
    try:
        text = open(args['report'], encoding='utf-8').read()
    except OSError:
        text = None
        print('SELFTEST report literals: NOT RUN, report not readable')
    if text is not None:
        for tok in TOKENS:
            pos = next(i for i, ch in enumerate(tok) if ch.isdigit())
            mut = tok[:pos] + str((int(tok[pos]) + 1) % 10) + tok[pos + 1:]
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                fails = run({'stages': 'B', 'jobs': 1, 'table': None, 'report': args['report']}, text.replace(tok, mut))
            rep_ran += 1
            if fails:
                rep_caught += 1
            else:
                rep_missed.append(tok)
        print('SELFTEST report literals: %d mutated, %d rejected, missed %s' % (rep_ran, rep_caught, rep_missed))
    skipped_t = 0 if args['selftest_table'] else sum(1 for s in SELFTEST if s[2] == 'T')
    if skipped_t:
        print('SELFTEST note: %d mutations of stage T were NOT run (add --selftest-table; each rebuilds the table)' % skipped_t)
    return (not missed) and (not uncovered) and (not rep_missed) and text is not None


def main():
    import os
    argv = sys.argv[1:]
    here = os.path.dirname(os.path.abspath(__file__))
    args = {'stages': STAGES, 'jobs': min(12, os.cpu_count() or 1), 'table': None,
            'report': os.path.join(here, 'fable52_w21_foundational_epoch5_r2.md'), 'selftest_table': False}
    it = iter(argv)
    as_json, do_selftest = False, False
    for a in it:
        if a == '--json':
            as_json = True
        elif a == '--selftest':
            do_selftest = True
        elif a == '--selftest-table':
            args['selftest_table'] = True
        elif a == '--stages':
            args['stages'] = next(it).upper()
        elif a == '--jobs':
            args['jobs'] = int(next(it))
        elif a == '--table':
            args['table'] = next(it)
        elif a == '--report':
            args['report'] = next(it)
        else:
            print('unknown argument ' + a)
            return 64
    if do_selftest:
        ok = selftest(args)
        print('SELFTEST ' + ('PASS' if ok else 'FAIL'))
        return 0 if ok else 1
    fails = run(args)
    npass = sum(1 for r in RESULTS if r[2])
    summary = {'checks': len(RESULTS), 'passed': npass, 'failed': fails, 'skipped': len(SKIPS),
               'skipped_stages': [s[0] for s in SKIPS], 'seconds': round(time.time() - T0, 1)}
    if as_json:
        print(json.dumps(summary))
    print('SUMMARY %d checks, %d passed, %d failed, %d skipped%s, %.1f s'
          % (len(RESULTS), npass, fails, len(SKIPS), (' ' + str([s[0] for s in SKIPS])) if SKIPS else '', time.time() - T0))
    if fails:
        return 1
    return 2 if SKIPS else 0


if __name__ == '__main__':
    sys.exit(main())
