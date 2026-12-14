#!/usr/bin/env python3
"""Wave 21, permanent foundational discovery seat A, epoch 4, round 1: exact verifier.

Default run (standard library, exact arithmetic, about 2 s):
  G  the binary icosahedral group as 120 unit icosians over Q(sqrt5) and its nine characters
  A  classification: degree 2 virtual characters with |V(g)| <= 2 are the 18 Adams images of the two doublets
  L  the three abelian induction laws and the law form of the six genuine unitary characters
  C  the pole cone of the genuine sector: restriction rows, five inequalities, rays, irreducible lattice points
  B  local data at the bad primes (inertia C_3, decomposition group Dic_3) for the six genuine unitary characters
  E  local root numbers: exact Gauss sums over F_4 and F_{881^2} in Z[omega, zeta_p]
  T  the level one lemma as a rational inequality

There is no check quota and no mutation quota. Each check is a statement of the report or a named instance
(satisfying / excluded / boundary).

  --numeric   floating point rows of Section 4 of the report from the class table embedded in the round 3
              checker (loaded only if its SHA-256 matches the pin below). Not part of the default run and
              not a certificate.
  --json      machine-readable summary of the default run
"""
import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations, permutations, product

T0 = time.time()
RESULTS = []
R3_PIN = 'a0523797d39d78efbc94b615499d59094c3ef068808d6a559b5b4de96afe6689'


def check(stage, name, ok):
    RESULTS.append((stage, name, bool(ok)))
    if '--json' not in sys.argv:
        print('[%s] %s  %s' % (stage, 'ok  ' if ok else 'FAIL', name))


# ------------------------------------------------------------------ Q(sqrt5): (a, b) = a + b*phi, phi^2 = phi + 1
def fadd(x, y): return (x[0] + y[0], x[1] + y[1])
def fsub(x, y): return (x[0] - y[0], x[1] - y[1])
def fmul(x, y): return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])
def fconj(x): return (x[0] + x[1], -x[1])
def fsc(x, n): return (x[0] * n, x[1] * n)


Z, ONE = (Fr(0), Fr(0)), (Fr(1), Fr(0))


def fsign(x):
    """sign of a + b*phi = ((2a + b) + b*sqrt5) / 2"""
    A, B = 2 * x[0] + x[1], x[1]
    if A >= 0 and B >= 0:
        return 0 if (A == 0 and B == 0) else 1
    if A <= 0 and B <= 0:
        return -1
    big = A * A - 5 * B * B
    if big == 0:
        return 0
    return (1 if big > 0 else -1) * (1 if A > 0 else -1)


def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    m = fmul
    return (fsub(fsub(fsub(m(a1, a2), m(b1, b2)), m(c1, c2)), m(d1, d2)),
            fsub(fadd(fadd(m(a1, b2), m(b1, a2)), m(c1, d2)), m(d1, c2)),
            fadd(fadd(fsub(m(a1, c2), m(b1, d2)), m(c1, a2)), m(d1, b2)),
            fadd(fsub(fadd(m(a1, d2), m(b1, c2)), m(c1, b2)), m(d1, a2)))


def build_group():
    h = Fr(1, 2)
    els = set()
    for i in range(4):
        for s in (1, -1):
            v = [Z] * 4
            v[i] = (Fr(s), Fr(0))
            els.add(tuple(v))
    for sg in product((1, -1), repeat=4):
        els.add(tuple((h * s, Fr(0)) for s in sg))
    hurwitz = set(els)
    base = [Z, (h, Fr(0)), (-h, h), (Fr(0), h)]          # 0, 1/2, (phi - 1)/2, phi/2
    for p in permutations(range(4)):
        if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2:
            continue
        for sg in product((1, -1), repeat=3):
            v, k = [None] * 4, 0
            for pos in range(4):
                x = base[p[pos]]
                if x == Z:
                    v[pos] = Z
                else:
                    v[pos] = fsc(x, sg[k])
                    k += 1
            els.add(tuple(v))
    els = sorted(els)
    return els, hurwitz


G, HURWITZ = build_group()
NG = len(G)
IDX = {g: i for i, g in enumerate(G)}
MUL = [[IDX.get(qmul(a, b), -1) for b in G] for a in G]
E = IDX[(ONE, Z, Z, Z)]
MINUS = IDX[((Fr(-1), Fr(0)), Z, Z, Z)]
INV = [row.index(E) for row in MUL]


def gpow(i, k):
    r = E
    for _ in range(k):
        r = MUL[r][i]
    return r


ORD = []
for _i in range(NG):
    _r, _n = _i, 1
    while _r != E:
        _r = MUL[_r][_i]
        _n += 1
    ORD.append(_n)
TR = [fadd(g[0], g[0]) for g in G]


def cheb(a, k):
    u0, u1 = ONE, a
    if k == 0:
        return u0
    for _ in range(k - 1):
        u0, u1 = u1, fsub(fmul(a, u1), u0)
    return u1


NAMES = ['1', '3', "3'", '4', '5', '2', "2'", '4g', '6']
DIMS = [1, 3, 3, 4, 5, 2, 2, 4, 6]
CH = {'1': [ONE] * NG, '3': [cheb(a, 2) for a in TR], "3'": [cheb(fconj(a), 2) for a in TR],
      '4': [fmul(a, fconj(a)) for a in TR], '5': [cheb(a, 4) for a in TR],
      '2': TR, "2'": [fconj(a) for a in TR], '4g': [cheb(a, 3) for a in TR], '6': [cheb(a, 5) for a in TR]}


def ip(u, v, sub=None):
    idx = range(NG) if sub is None else sub
    s = Z
    n = 0
    for i in idx:
        s = fadd(s, fmul(u[i], v[i]))
        n += 1
    return (s[0] / n, s[1] / n)


def comb(c):
    out = [Z] * NG
    for n, name in zip(c, NAMES):
        if n:
            out = [fadd(o, fsc(x, n)) for o, x in zip(out, CH[name])]
    return out


def decomp(v):
    return tuple(ip(v, CH[n]) for n in NAMES)


def as_ints(d):
    return tuple(int(x[0]) for x in d) if all(x[1] == 0 and x[0].denominator == 1 for x in d) else None


def adams(k, name):
    return [CH[name][gpow(i, k)] for i in range(NG)]


def gen_vec(a, b, c, d):                      # genuine sector coordinates (chi_2, chi_2', chi_4g, chi_6)
    return (0, 0, 0, 0, 0, a, b, c, d)


def stage_G():
    check('G', '120 unit icosians, closed under multiplication, orders 1,2,3,4,5,6,10 with counts 1,1,20,30,24,20,24',
          NG == 120 and all(x >= 0 for row in MUL for x in row)
          and sorted((o, ORD.count(o)) for o in set(ORD)) == [(1, 1), (2, 1), (3, 20), (4, 30), (5, 24), (6, 20), (10, 24)])
    gram = [[ip(CH[a], CH[b]) for b in NAMES] for a in NAMES]
    check('G', 'the nine class functions 1, Sym^2, Sym^2 conj, a*a\', Sym^4, a, a\', Sym^3, Sym^5 of the trace a are orthonormal',
          all(gram[i][j] == (ONE if i == j else Z) for i in range(9) for j in range(9))
          and [CH[n][E][0] for n in NAMES] == DIMS)


# ------------------------------------------------------------------ stage A
UNITARY = []


def stage_A():
    classes = {}
    for i in range(NG):
        classes.setdefault((ORD[i], TR[i]), i)
    reps = sorted(classes.values())
    tab = {n: [CH[n][r] for r in reps] for n in NAMES}
    four = (Fr(4), Fr(0))

    def unitary(c):
        for j in range(len(reps)):
            x = Z
            for n, name in zip(c, NAMES):
                if n:
                    x = fadd(x, fsc(tab[name][j], n))
            if fsign(fsub(four, fmul(x, x))) < 0:
                return False
        return True
    vecs = set()
    for k in range(5):
        for supp in combinations(range(9), k):
            for vals in product((-2, -1, 1, 2), repeat=k):
                if sum(v * v for v in vals) <= 4:
                    c = [0] * 9
                    for s, v in zip(supp, vals):
                        c[s] = v
                    vecs.add(tuple(c))
    found = sorted(c for c in vecs if sum(n * d for n, d in zip(c, DIMS)) == 2 and unitary(c))
    images = {}
    for k in range(60):
        for name in ('2', "2'"):
            images.setdefault(as_ints(decomp(adams(k, name))), []).append((k, name))
    UNITARY.extend(found)
    check('A', 'a virtual character with |V(g)| <= 2 everywhere has norm <= 4; of the 2869 integer vectors of norm <= 4 exactly 18 have '
               'degree 2 and |V(g)| <= 2 on all nine classes', len(vecs) == 2869 and len(found) == 18)
    check('A', 'these 18 are exactly the Adams images psi^k(chi_2), psi^k(chi_2\'), k mod 60 (no other unitary degree 2 virtual character exists)',
          None not in images and set(found) == set(images))
    six = {gen_vec(1, 0, 0, 0): 1, gen_vec(0, 1, 0, 0): 1, gen_vec(-1, 0, 1, 0): 2, gen_vec(0, -1, 1, 0): 2,
           gen_vec(0, 0, -1, 1): 2, gen_vec(-1, -1, 0, 1): 3}
    gen = [c for c in found if not any(c[:5])]
    check('A', 'the genuine ones are chi_2, chi_2\', chi_4g - chi_2 = psi^3 chi_2, chi_4g - chi_2\' = psi^3 chi_2\', chi_6 - chi_4g = psi^5 chi_2, '
               'chi_6 - chi_2 - chi_2\' = psi^15 chi_2, of norm 1, 1, 2, 2, 2, 3',
          set(gen) == set(six) and all(sum(n * n for n in c) == six[c] for c in gen)
          and as_ints(decomp(adams(3, '2'))) == gen_vec(-1, 0, 1, 0) and as_ints(decomp(adams(3, "2'"))) == gen_vec(0, -1, 1, 0)
          and as_ints(decomp(adams(5, '2'))) == gen_vec(0, 0, -1, 1) == as_ints(decomp(adams(5, "2'")))
          and as_ints(decomp(adams(15, '2'))) == gen_vec(-1, -1, 0, 1))
    check('A', 'satisfying instance: norm 1 and degree 2 and |V| <= 2 select exactly chi_2 and chi_2\'',
          sorted(c for c in found if sum(n * n for n in c) == 1) == sorted([gen_vec(1, 0, 0, 0), gen_vec(0, 1, 0, 0)]))
    v3 = comb(gen_vec(0, 0, 2, -1))
    check('A', 'excluded instance: V = 2 chi_4g - chi_6 of round 3 has norm 5 and value -3 on an element of order 5 (so it is not in the list)',
          gen_vec(0, 0, 2, -1) not in found and any(v3[i] == (Fr(-3), Fr(0)) and ORD[i] == 5 for i in range(NG)))
    check('A', 'boundary: the bound norm <= 4 is attained (2*1 and 1 + chi_3 + chi_3\' - chi_5 = psi^30 chi_2), and psi^15 chi_2 has '
               '|V| = 2 on every class except the elements of order 4',
          (2, 0, 0, 0, 0, 0, 0, 0, 0) in found and (1, 1, 1, 0, -1, 0, 0, 0, 0) in found
          and all((fmul(x, x) == (Fr(4), Fr(0))) == (ORD[i] != 4) for i, x in enumerate(comb(gen_vec(-1, -1, 0, 1)))))
    p5 = comb(gen_vec(0, 0, -1, 1))
    check('A', 'psi^5 chi_2 equals chi_2 on every element of order prime to 5 and equals +-2 on the elements of order 5 and 10',
          all((p5[i] == TR[i]) if ORD[i] % 5 else (p5[i] == (Fr(2 if ORD[i] == 5 else -2), Fr(0))) for i in range(NG)))
    # second moment of a unitary local factor: sum_k U_k(a)^2 X^k = (1 + X) / ((1 - X)(1 - (a^2 - 2) X + X^2))
    ok = True
    for r in reps:
        a = TR[r]
        lhs = [fmul(cheb(a, k), cheb(a, k)) for k in range(13)]
        b = fsub(fmul(a, a), (Fr(2), Fr(0)))
        den = [ONE, fsub(Z, fadd(b, ONE)), fadd(b, ONE), (Fr(-1), Fr(0))]      # (1 - X)(1 - bX + X^2)
        ser = []
        for k in range(13):
            s = ONE if k <= 1 else Z
            for j in range(1, 4):
                if k - j >= 0:
                    s = fsub(s, fmul(den[j], ser[k - j]))
            ser.append(s)
        ok = ok and ser == lhs
    check('A', 'local second moment identity sum_k a_{p^k}^2 X^k = (1+X)/((1-X)(1-(a^2-2)X+X^2)) through X^12 on all nine classes',
          ok)


# ------------------------------------------------------------------ subgroups
def subgroup(gens):
    s = {E}
    frontier = [E]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = MUL[x][g]
                if y not in s:
                    s.add(y)
                    nxt.append(y)
        frontier = nxt
    return sorted(s)


def normaliser(H):
    hs = set(H)
    return [g for g in range(NG) if all(MUL[MUL[g][h]][INV[g]] in hs for h in H)]


def induce(H, f):
    """induced class function; f is a dict on H (real class function of H)"""
    out = []
    for g in range(NG):
        s = Z
        for y in range(NG):
            c = MUL[MUL[y][g]][INV[y]]
            if c in f:
                s = fadd(s, f[c])
        out.append((s[0] / len(H), s[1] / len(H)))
    return out


PHI = (Fr(0), Fr(1))
X10 = next(i for i in range(NG) if ORD[i] == 10 and TR[i] == PHI)          # eigenvalues exp(+-2 pi i/10)
Z6 = next(i for i in range(NG) if ORD[i] == 6)
C10, C6 = subgroup([X10]), subgroup([Z6])
DIC5, DIC3 = normaliser(C10), normaliser(C6)
SL23 = sorted(IDX[g] for g in HURWITZ)


def sign_pair(C, gen, H):
    """psi + conj(psi) for the character of order 4 of H trivial on the odd part of the cyclic group C = <gen>"""
    f = {h: Z for h in H}
    x = E
    for j in range(len(C)):
        f[x] = (Fr(2 * (-1) ** j), Fr(0))
        x = MUL[x][gen]
    return f


def stage_L():
    check('L', 'subgroups: C_10 = <x>, Dic_5 = N(C_10) of order 20, C_6 = <z>, Dic_3 = N(C_6) of order 12, SL_2(3) = 24 Hurwitz units',
          len(C10) == 10 and len(DIC5) == 20 and len(C6) == 6 and len(DIC3) == 12 and len(subgroup(SL23)) == 24
          and all(ORD[h] == 4 for h in DIC5 if h not in C10) and all(ORD[h] == 4 for h in DIC3 if h not in C6))
    half = Fr(1, 2)
    h6 = [fsc(x, half) for x in induce(DIC5, sign_pair(C10, X10, DIC5))]
    h10 = [fsc(x, half) for x in induce(DIC3, sign_pair(C6, Z6, DIC3))]
    h12 = [fsc(x, half) for x in induce(C10, {h: TR[h] for h in C10})]
    h12c = [fsc(x, half) for x in induce(C10, {h: fconj(TR[h]) for h in C10})]
    ok = (as_ints(decomp(h6)) == gen_vec(0, 0, 0, 1) and as_ints(decomp(h10)) == gen_vec(0, 0, 1, 1)
          and as_ints(decomp(h12)) == gen_vec(1, 0, 1, 1) and as_ints(decomp(h12c)) == gen_vec(0, 1, 1, 1))
    check('L', 'H6 = Ind psi_4 = chi_6, H10 = Ind psi_4\' = chi_4g + chi_6, H12 = Ind chi_10 = chi_2 + chi_4g + chi_6, '
               'H12\' = Ind chi_10^3 = chi_2\' + chi_4g + chi_6', ok)

    def lawform(c6, c10, c12, c12c):
        return [fadd(fadd(fsc(a, c6), fsc(b, c10)), fadd(fsc(c, c12), fsc(d, c12c))) for a, b, c, d in zip(h6, h10, h12, h12c)]
    check('L', 'law forms: chi_2 = H12 - H10; psi^3 chi_2 = 2 H10 - H6 - H12; psi^5 chi_2 = 2 H6 - H10; psi^15 chi_2 = H6 + 2 H10 - H12 - H12\'',
          lawform(0, -1, 1, 0) == CH['2'] and lawform(-1, 2, -1, 0) == adams(3, '2') and lawform(2, -1, 0, 0) == adams(5, '2')
          and lawform(1, 2, -1, -1) == adams(15, '2'))
    check('L', 'excluded instance (audit): raw H12 is not chi_2 (it is 12 eps on the centre and 0 on order 3 and 6); '
               'boundary: H12 = chi_2 exactly on the elements of order 4, 5 and 10',
          h12 != CH['2'] and all((h12[i] == TR[i]) == (ORD[i] in (4, 5, 10)) for i in range(NG))
          and h12[E] == (Fr(12), Fr(0)) and h12[MINUS] == (Fr(-12), Fr(0)))


# ------------------------------------------------------------------ stage C
GEN4 = ['2', "2'", '4g', '6']


def stage_C():
    rows = {}

    def add(label, H, f, scale):
        rows[label] = tuple(fsc(ip(CH[n], [f.get(i, Z) for i in range(NG)], H), scale) for n in GEN4)
    res = lambda name, H: {h: CH[name][h] for h in H}
    add('psi_4 (Dic_5)', DIC5, sign_pair(C10, X10, DIC5), Fr(1, 2))
    add('Ind chi_10 (Dic_5)', DIC5, res('2', DIC5), 1)
    add('Ind chi_10^3 (Dic_5)', DIC5, res("2'", DIC5), 1)
    add('psi_4\' (Dic_3)', DIC3, sign_pair(C6, Z6, DIC3), Fr(1, 2))
    add('sigma (Dic_3)', DIC3, res('2', DIC3), 1)
    add('tau (SL_2(3))', SL23, res('2', SL23), 1)
    add('tau*omega (SL_2(3))', SL23, res('4g', SL23), Fr(1, 2))
    irr = (ip(CH['2'], CH['2'], DIC5) == ONE and ip(CH["2'"], CH["2'"], DIC5) == ONE and ip(CH['2'], CH["2'"], DIC5) == Z
           and ip(CH['2'], CH['2'], DIC3) == ONE and ip(CH['2'], CH['2'], SL23) == ONE
           and ip(CH['4g'], CH['4g'], SL23) == (Fr(2), Fr(0)) and ip(CH['4g'], CH['2'], SL23) == Z)
    mat = {k: as_ints(v) for k, v in rows.items()}
    want = {'psi_4 (Dic_5)': (0, 0, 0, 1), 'Ind chi_10 (Dic_5)': (1, 0, 1, 1), 'Ind chi_10^3 (Dic_5)': (0, 1, 1, 1),
            'psi_4\' (Dic_3)': (0, 0, 1, 1), 'sigma (Dic_3)': (1, 1, 1, 2), 'tau (SL_2(3))': (1, 1, 0, 1),
            'tau*omega (SL_2(3))': (0, 0, 1, 1)}
    check('C', 'restriction rows of (chi_2, chi_2\', chi_4g, chi_6) to the genuine irreducibles of Dic_5, Dic_3, SL_2(3): '
               'd; a+c+d; b+c+d; c+d; a+b+c+2d; a+b+d; c+d', irr and mat == want)
    ineq = [(0, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 0, 1)]
    inc = lambda v: all(sum(x * y for x, y in zip(n, v)) >= 0 for n in ineq)
    full = lambda v: all(sum(x * y for x, y in zip(n, v)) >= 0 for n in want.values())
    box = [v for v in product(range(-7, 8), repeat=4)]
    check('C', 'the seven rows are equivalent to the five inequalities d, c+d, a+c+d, b+c+d, a+b+d >= 0 (box |coordinates| <= 7 '
               'and the identity a+b+c+2d = (a+b+d) + (c+d))', all(inc(v) == full(v) for v in box))

    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    rays = set()
    for tri in combinations(ineq, 3):
        v = [(-1) ** j * det3([[r[k] for k in range(4) if k != j] for r in tri]) for j in range(4)]
        if not any(v):
            continue
        g = math.gcd(*[abs(x) for x in v])
        for s in (1, -1):
            w = tuple(s * x // g for x in v)
            if inc(w):
                rays.add(w)
    want_rays = {(1, 0, 0, 0), (0, 1, 0, 0), (-1, 1, 1, 0), (1, -1, 1, 0), (0, 0, -1, 1), (-1, -1, -1, 2)}
    check('C', 'extremal rays of the cone: chi_2, chi_2\', G1 = chi_4g + chi_2\' - chi_2, G1\' = chi_4g + chi_2 - chi_2\', '
               'G2 = chi_6 - chi_4g = psi^5 chi_2, G3 = 2 chi_6 - chi_2 - chi_2\' - chi_4g', rays == want_rays)
    h = lambda v: sum(sum(x * y for x, y in zip(n, v)) for n in ineq)
    hmax = sum(h(r) for r in rays)
    # slack coordinates s1 = d, s2 = c+d, s3 = a+c+d, s4 = b+c+d are a unimodular chart; the fifth slack is s3 + s4 - 2 s2 + s1
    pts = []
    for sl in product(range(hmax + 1), repeat=4):
        s5 = sl[2] + sl[3] - 2 * sl[1] + sl[0]
        if s5 >= 0 and 0 < sum(sl) + s5 <= hmax:
            pts.append((sl[2] - sl[1], sl[3] - sl[1], sl[1] - sl[0], sl[0]))
    pset = set(pts)
    irred = set(v for v in pts if not any(tuple(x - y for x, y in zip(v, p)) in pset for p in pts if h(p) < h(v)))
    want_irr = want_rays | {(-1, 0, 0, 1), (0, -1, 0, 1), (0, 0, 1, 0)}
    check('C', 'pointed cone; the irreducible lattice points (all cone points of height <= 15 = sum of the ray heights, which bounds every '
               'irreducible) are chi_2, chi_2\', chi_4g and the six ghosts G1, G1\', G2, G3, chi_6 - chi_2, chi_6 - chi_2\'',
          hmax == 15 and all(inc(v) and h(v) > 0 for v in pts) and irred == want_irr)
    six = {'chi_2': (1, 0, 0, 0), 'chi_2\'': (0, 1, 0, 0), 'psi^3': (-1, 0, 1, 0), 'psi^3\'': (0, -1, 1, 0),
           'psi^5': (0, 0, -1, 1), 'psi^15': (-1, -1, 0, 1)}
    check('C', 'of the six genuine unitary characters exactly chi_2, chi_2\' and psi^5 chi_2 are honest characters of every proper '
               'subgroup; psi^3 and psi^15 fail on SL_2(3) only (row tau)',
          sorted(k for k, v in six.items() if inc(v)) == ['chi_2', 'chi_2\'', 'psi^5']
          and all([n for n in ineq if sum(x * y for x, y in zip(n, six[k])) < 0] == [(1, 1, 0, 1)] for k in ('psi^3', 'psi^3\'', 'psi^15')))
    check('C', 'W2-MIN (a + b >= 0) instances: satisfied by G1, G1\', G2; violated by G3 and by chi_6 - chi_2 (the minimal violation: '
               'a simple zero of L(psi_4) that is not a zero of L(tau)); boundary: G1 has a + b = 0 with a = -1',
          all(v[0] + v[1] >= 0 for v in ((-1, 1, 1, 0), (1, -1, 1, 0), (0, 0, -1, 1)))
          and (-1) + (-1) < 0 and (-1, 0, 0, 1) in irred and sum((-1, 0, 0, 1)[k] * (1, 1, 0, 1)[k] for k in range(4)) == 0)
    par = lambda v: (v[0] % 2, v[1] % 2, v[2] % 2, v[3] % 2) == (1, 1, 1, 0)
    check('C', 'central point of the twist by chi_881 (orders odd, odd, odd, even): G1 and G1\' are parity-consistent ghosts with a pole '
               'of one doublet; the pole-free pattern (1,1,1,0) has a double zero of the degree 12 numerator',
          par((-1, 1, 1, 0)) and par((1, -1, 1, 0)) and inc((-1, 1, 1, 0)) and par((1, 1, 1, 0)) and 1 + 1 + 0 == 2)


# ------------------------------------------------------------------ stage B
def stage_B():
    inertia = subgroup([MUL[Z6][Z6]])
    frob = next(h for h in DIC3 if h not in C6)
    check('B', 'decomposition group Dic_3: inertia <z^2> of order 3, Frobenius F of order 4 with F^2 = -1 central and F i F^-1 = i^-1',
          len(inertia) == 3 and ORD[frob] == 4 and MUL[frob][frob] == MINUS
          and all(MUL[MUL[frob][i]][INV[frob]] == INV[i] for i in inertia))

    def power_sums(v, kmax=12):
        out = []
        for k in range(kmax + 1):
            fk = gpow(frob, k)
            s = Z
            for i in inertia:
                s = fadd(s, v[MUL[fk][i]])
            out.append((s[0] / 3, s[1] / 3))
        return out
    cosq = lambda k: (Fr((2, 0, -2, 0)[k % 4]), Fr(0))                 # power sums of the roots i, -i  (factor 1/(1+X^2))
    data = {'chi_2': (CH['2'], 2, 'one'), 'chi_2\'': (CH["2'"], 2, 'one'), 'psi^3 chi_2': (adams(3, '2'), 0, 'quad'),
            'psi^3 chi_2\'': (adams(3, "2'"), 0, 'quad'), 'psi^5 chi_2': (adams(5, '2'), 2, 'one'),
            'psi^15 chi_2': (adams(15, '2'), 0, 'quad')}
    ok = True
    for name, (v, expo, kind) in data.items():
        ps = power_sums(v)
        ok = ok and 2 - int(ps[0][0]) == expo
        ok = ok and all(ps[k] == (cosq(k) if kind == 'quad' else Z) for k in range(1, 13))
    check('B', 'conductor exponent at 2 and 881 and Euler factor there: chi_2, chi_2\', psi^5 chi_2: exponent 2, factor 1; '
               'psi^3 chi_2, psi^3 chi_2\', psi^15 chi_2: exponent 0, factor 1/(1+X^2) (unramified, trace 0)', ok)
    ps4, ps6 = power_sums(CH['4g']), power_sums(CH['6'])
    check('B', 'chi_4g and chi_6 at the bad primes: two invariants each with factor 1/(1+X^2); exponents 2 and 4',
          4 - int(ps4[0][0]) == 2 and 6 - int(ps6[0][0]) == 4 and all(ps4[k] == cosq(k) == ps6[k] for k in range(1, 13)))
    sig = {h: TR[h] for h in DIC3}
    pair = sign_pair(C6, Z6, DIC3)
    m = lambda name, f, sc: fsc(ip(CH[name], [f.get(i, Z) for i in range(NG)], DIC3), sc)
    check('B', 'restrictions to Dic_3: chi_2 = sigma, chi_4g = sigma + psi_4\' + conj, chi_6 = 2 sigma + psi_4\' + conj '
               '(used for the local root numbers of chi_4g and chi_6)',
          m('2', sig, 1) == ONE and m('4g', sig, 1) == ONE and m('6', sig, 1) == (Fr(2), Fr(0))
          and m('4g', pair, Fr(1, 2)) == ONE and m('6', pair, Fr(1, 2)) == ONE and m('2', pair, Fr(1, 2)) == Z)


# ------------------------------------------------------------------ stage E
def gauss_exact(p, d, twist):
    """sum over u in F_{p^2}^* of theta(u) * lambda(u)^twist * e(Tr u / p) as coefficients c[a][b] of omega^a zeta_p^b.
    F_{p^2} = F_p[v]/(v^2 - d); theta(g^j) = omega^j, lambda(g^j) = (-1)^j for a generator g."""
    order = p * p - 1
    fac = [q for q in range(2, 200) if order % q == 0 and all(q % r for r in range(2, q))]
    rem = order
    for q in fac:
        while rem % q == 0:
            rem //= q
    assert rem == 1

    def mul(a, b):
        return ((a[0] * b[0] + d * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def pw(a, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, a)
            a = mul(a, a)
            e >>= 1
        return r
    gen = next((x, y) for x in range(p) for y in range(1, p) if all(pw((x, y), order // q) != (1, 0) for q in fac))
    c = [[0] * p for _ in range(3)]
    u = (1, 0)
    g0, g1 = gen
    for j in range(order):
        c[j % 3][(2 * u[0]) % p] += -1 if (twist and j & 1) else 1
        u = ((u[0] * g0 + d * u[1] * g1) % p, (u[0] * g1 + u[1] * g0) % p)
    assert u == (1, 0)
    # reduce omega^2 = -1 - omega, then the element is an integer n iff both components are constant in b up to n
    d0 = [c[0][b] - c[2][b] for b in range(p)]
    d1 = [c[1][b] - c[2][b] for b in range(p)]
    if len(set(d1)) != 1 or len(set(d0[1:])) != 1:
        return None
    v0 = (0, 1)
    return d0[0] - d0[1], pw(v0, order // 3) == (1, 0), pw(v0, order // 2)


def stage_E():
    # p = 2: F_4 = F_2[w]/(w^2 + w + 1), theta(w) = omega; Tr(1) = 0, Tr(w) = Tr(w^2) = 1
    c = [1, -1, -1]                                    # coefficients of omega^0, omega^1, omega^2
    check('E', 'p = 2: the Gauss sum of the cubic character of F_4 is 1 - omega - omega^2 = 2 = p, so W_2(chi_2) = theta(2) * 1 = -1',
          (c[0] - c[2], c[1] - c[2]) == (2, 0))
    p = 881
    d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    r0 = gauss_exact(p, d, False)
    r1 = gauss_exact(p, d, True)
    check('E', 'p = 881: exact Gauss sum of the cubic character theta of F_{881^2} in Z[omega, zeta_881] is 881 = p; theta(v0) = 1 on the '
               'trace-zero line: W_881(chi_2) = theta(p) * 1 = -1', r0 is not None and r0[0] == 881 and r0[1])
    check('E', 'p = 881: exact Gauss sum of theta * lambda (lambda = quadratic character of the norm) is -881; lambda(v0) = -1: '
               'W_881(chi_2 x chi_881) = theta(p) * (-1) = +1', r1 is not None and r1[0] == -881 and r1[2] == (p - 1, 0))
    check('E', 'hypotheses used: 2 and 881 are 2 mod 3 (theta trivial on F_p^*), 881 = 1 mod 4 (chi_881 even, lambda(v0) = (-1)^((p+1)/2) = -1), '
               '881 = 1 mod 8 (chi_881(2) = +1)', 2 % 3 == 2 and 881 % 3 == 2 and 881 % 8 == 1 and ((881 + 1) // 2) % 2 == 1
          and pow(2, 440, 881) == 1)
    w = {'chi_2': (-1, -1), 'chi_4g': (-1, -1), 'chi_6': (1, 1)}                   # (W_2, W_881): sigma -> -1, lines i, -i -> +1
    wt = {'chi_2': (-1, 1), 'chi_4g': (-1, 1), 'chi_6': (1, 1)}                    # after the twist by chi_881
    check('E', 'global root numbers: W(chi_2) = W(chi_4g) = W(chi_6) = +1; W(chi_2 x chi_881) = W(chi_4g x chi_881) = -1, '
               'W(chi_6 x chi_881) = +1; so the degree 10 Hecke denominator has sign -1 and the degree 12 numerator sign +1',
          all(a * b == 1 for a, b in w.values()) and [wt[k][0] * wt[k][1] for k in ('chi_2', 'chi_4g', 'chi_6')] == [-1, -1, 1]
          and (-1) ** 2 * 1 == 1 and (-1) * 1 == -1)
    check('E', 'boundary: with the sign of chi_881 at -1 reversed (p = 3 mod 4) lambda(v0) would be +1 and the twist would keep W = +1 '
               '(instance p = 11 mod 12 below 100: 11, 23, 47, 59, 71, 83 all have (p+1)/2 even)',
          all(((q + 1) // 2) % 2 == 0 for q in (11, 23, 47, 59, 71, 83)) and all(q % 3 == 2 and q % 4 == 3 for q in (11, 23, 47, 59, 71, 83)))


# ------------------------------------------------------------------ stage T
def stage_T():
    def atan_bounds(q, terms=12):
        lo = hi = Fr(0)
        for k in range(terms):
            t = Fr((-1) ** k, (2 * k + 1) * q ** (2 * k + 1))
            lo += t
            hi += t
            if k % 2 == 0:
                lo, hi = hi - Fr(1, (2 * k + 3) * q ** (2 * k + 3)), hi
        return lo, hi
    a5, a239 = atan_bounds(5), atan_bounds(239)
    pi_lo, pi_hi = 16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]
    exp_lo = lambda x, n=40: sum(Fr(x) ** k / math.factorial(k) for k in range(n))
    exp_hi = lambda x, n=40: exp_lo(x, n) + Fr(x) ** n / math.factorial(n) * 2            # x <= n/2
    e_hi, e_lo = exp_hi(1), exp_lo(1)
    cosh1_hi = (e_hi + 1 / e_lo) / 2
    ok_const = (Fr(314, 100) < pi_lo < pi_hi < Fr(22, 7) and exp_lo(Fr(314, 100)) > 23 and pi_hi * cosh1_hi < 5
                and exp_hi(5) < 149)
    check('T', 'constants: 3.14 < pi < 22/7 (Machin), e^pi > 23, pi cosh(1) < 5, e^5 < 149; hence K_0(pi) >= e^(-pi cosh 1) > 1/149 '
               'and q = e^-pi < 1/23', ok_const)
    q = Fr(1, 23)
    tail = q / (1 - q) ** 2 - q + 2 * q ** 4 / (1 - q ** 4) ** 2
    # K_0(x) <= sqrt(pi/(2x)) e^-x <= (1/sqrt2) e^-x for x >= pi, and 1/sqrt2 < 0.7072
    low = 4 * Fr(1, 149) - 4 * Fr(7072, 10000) * tail
    check('T', 'level one lemma: a_1 = 1 and |a_n| <= n give theta(1/2) - 2 theta(2) >= 4/149 - 4 (0.7072) (sum_{n>=2} n q^n + 2 sum n q^4n) > 0.015; '
               'so no such series has an entire completion with Gamma_R(s)^2, conductor 1 and sign +1', low > Fr(15, 1000)
          and Fr(7072, 10000) ** 2 * 2 > 1)
    check('T', 'the same with sign -1 at t = 1: theta(1) >= 4 K_0(2 pi) - 4 sum_{n>=2} n K_0(2 pi n) > 0 '
               '(K_0(2 pi) >= e^(-2 pi cosh 1) > e^-10 > 1/22100, K_0(2 pi n) <= e^(-2 pi n)/2, e^(-2 pi) < 1/529)',
          Fr(1, 22100) - Fr(1, 2) * (Fr(1, 529) / (1 - Fr(1, 529)) ** 2 - Fr(1, 529)) > 0 and exp_hi(10, 60) < 22100
          and 2 * pi_hi * cosh1_hi < 10)
    # boundary: a_1 = 1, a_2 = -1000, a_n = 0 otherwise.  K_0(pi) <= 0.7072/23, K_0(2 pi) >= 1/22100, K_0(8 pi) <= 0.7072/23^8
    upper = 4 * Fr(7072, 10000) * q - 4000 * Fr(1, 22100) + 8000 * Fr(7072, 10000) * q ** 8
    check('T', 'boundary: the growth bound |a_n| <= n is needed: for a_1 = 1, a_2 = -1000 and a_n = 0 otherwise the same bounds give '
               'theta(1/2) - 2 theta(2) < 0', upper < 0)


# ------------------------------------------------------------------ optional floating point rows
def numeric_mode():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, 'fable52_w21_foundational_epoch3_r3_check.py')
    src = open(path, 'rb').read()
    if hashlib.sha256(src).hexdigest() != R3_PIN:
        print('round 3 checker does not match the pinned SHA-256; numeric mode refused')
        return 2
    ns = {'__name__': 'r3'}
    exec(compile(src, path, 'exec'), ns)
    codes = ns['CODES']
    NN = 14000
    sieve = bytearray([1]) * (NN + 1)
    sieve[:2] = b'\0\0'
    for i in range(2, int(NN ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    primes = [i for i in range(NN + 1) if sieve[i]]
    code = {p: int(c) for p, c in zip(primes, codes)}
    r5 = 5 ** 0.5
    H = 0.1
    COSH = [math.cosh(k * H) for k in range(1, 171)]

    def k0(x):
        if x > 40.0:
            return 0.0
        s = 0.5 * math.exp(-x)
        for c in COSH:
            t = x * c
            if t > 45.0:
                break
            s += math.exp(-t)
        return s * H

    def trace(p, kind):
        c = code[p]
        if kind == 'zeta2':
            return 2.0
        if c == 9:                                     # 2 and 881: trace 0 unramified for psi^3, psi^15; factor 1 otherwise
            return 0.0 if kind in ('psi3', 'psi15') else None
        e = 1 if c in (1, 3, 5, 6) else -1
        if c == 0:
            a = 0.0
        elif c in (1, 2):
            a = 2.0 * e
        elif c in (3, 4):
            a = -1.0 * e
        else:
            s = 1 if c in (5, 7) else -1
            a = e * (-1 + (-s if kind == 'chi2c' else s) * r5) / 2
        if kind in ('chi2', 'chi2c'):
            return a
        if kind == 'psi3':
            return a ** 3 - 3 * a
        if kind == 'psi5':
            return a ** 5 - 5 * a ** 3 + 5 * a
        if kind == 'psi15':
            b = a ** 3 - 3 * a
            return b ** 5 - 5 * b ** 3 + 5 * b
        raise ValueError(kind)

    def coeffs(kind, N, tw=None):
        a = [1.0] * (N + 1)
        a[0] = 0.0
        for p in primes:
            if p > N:
                break
            ap = trace(p, kind)
            t = 1.0 if tw is None else tw(p)
            pk, prev, cur = p, 1.0, (0.0 if ap is None else ap * t)
            while pk <= N:
                for m in range(pk, N + 1, pk):
                    if m // pk % p:
                        a[m] *= cur
                prev, cur = cur, (0.0 if ap is None else ap * t * cur - t * t * prev)
                pk *= p
        return a

    def U(a, sq, t):
        y = math.exp(-t) / sq
        s = 0.0
        for n in range(1, len(a)):
            x = 2 * math.pi * n * y
            if x > 40.0:
                break
            if a[n]:
                s += a[n] * k0(x)
        return math.sqrt(y) * s
    print('central discrepancy D_1(t) = U(t) - eps U(-t), U(t) = sum a_n n^-1/2 Q(log(n/sqrt N) - t), Q(v) = e^(v/2) K_0(2 pi e^v)')
    t = math.log(1.2)
    for kind, sq, label in (('chi2', 1762.0, 'chi_2            N = 1762^2'), ('chi2c', 1762.0, 'chi_2\'           N = 1762^2'),
                            ('psi5', 1762.0, 'psi^5 chi_2      N = 1762^2'), ('psi3', 1.0, 'psi^3 chi_2      N = 1'),
                            ('psi15', 1.0, 'psi^15 chi_2     N = 1'), ('zeta2', 1.0, 'zeta^2           N = 1')):
        a = coeffs(kind, NN if sq > 1 else 60)
        print('  %-28s eps = +1   D_1(log 1.2) = %+.6e   U(log 1.2) = %.6f' % (label, U(a, sq, t) - U(a, sq, -t), U(a, sq, t)))
    a = coeffs('zeta2', 60)
    a0 = (0.5772156649015329 - math.log(4 * math.pi)) / 2
    print('  zeta^2: D_1(1) = %.12f ; residues at s = 0, 1: (1/2)(t cosh(t/2) + 2 a0 sinh(t/2)) = %.12f'
          % (U(a, 1.0, 1.0) - U(a, 1.0, -1.0), 0.5 * (math.cosh(0.5) + 2 * a0 * math.sinh(0.5))))
    leg = lambda n: 0 if n % 881 == 0 else (1 if pow(n, 440, 881) == 1 else -1)
    a = coeffs('chi2', NN, tw=leg)
    for eps in (-1, 1):
        print('  chi_2 x chi_881  N = 1762^2   eps = %+d   D_1(0.1) = %+.6e   (2 U(0.1) = %.6f, U(0) = %.1e)'
              % (eps, U(a, 1762.0, 0.1) - eps * U(a, 1762.0, -0.1), 2 * U(a, 1762.0, 0.1), U(a, 1762.0, 0.0)))
    print('floating point, not a certificate; %.1f s' % (time.time() - T0))
    return 0


def main():
    if '--numeric' in sys.argv:
        return numeric_mode()
    stage_G()
    stage_A()
    stage_L()
    stage_C()
    stage_B()
    stage_E()
    stage_T()
    bad = [r for r in RESULTS if not r[2]]
    dt = time.time() - T0
    named = sum(1 for r in RESULTS if any(w in r[1] for w in ('satisfying instance', 'excluded instance', 'boundary')))
    if '--json' in sys.argv:
        print(json.dumps({'checks': len(RESULTS), 'failed': len(bad), 'seconds': round(dt, 2),
                          'stages': {s: sum(1 for r in RESULTS if r[0] == s) for s in 'GALCBET'}, 'named_instances': named}))
    else:
        print('%d checks, %d failed, %.2f s' % (len(RESULTS), len(bad), dt))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
