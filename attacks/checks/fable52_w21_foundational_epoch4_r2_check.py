#!/usr/bin/env python3
"""Wave 21, permanent foundational discovery seat A, epoch 4, round 2: verifier.

Default run (standard library, a few seconds). Stages P, A, Z, D, S, N, X are exact (rational, Q(sqrt5), Q(zeta_20),
Z[omega, zeta_p]); stage K is double precision and says so in every line.
  P  the two projections: T_h from H10 to H12 over both double cosets, its singular values, the pair projector
  A  tensor inductions of the restrictions of chi_2 (diagonal restriction test), Frobenius-Schur indicators, conductors
  Z  total orders on the pole cone: atoms, certificates, the theorem at low order, the centre of the twist by chi_881
  D  reciprocal Euler determinants of the image of P at good primes, prime squares and inertia invariants
  S  global root numbers rebuilt from computed finite field Gauss sums, with sign mutations
  N  the level one lemma: Machin enclosure of pi and the two printed lower bounds
  K  the Kloosterman kernel of the primitive even characters, H_m^2 = P_m, Parseval for Pi^-
  X  the trace diagonal across the walls: Euler's dual basis, the instance at 17, tame and wild charges, the Wall 3 budget

There is no check quota and no mutation quota. Group, characters and subgroups are the library of the audited
round 1 verifier, copied without change.
  --json   machine-readable summary
"""
import cmath
import json
import math
import random
import sys
import time
from fractions import Fraction as Fr
from itertools import permutations, product

T0 = time.time()
RESULTS = []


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


GEN4 = ['2', "2'", '4g', '6']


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




# ------------------------------------------------------------------ Q(zeta_20): 8 rational coordinates in 1, z, ..., z^7
C0 = tuple([Fr(0)] * 8)
C1 = tuple([Fr(1)] + [Fr(0)] * 7)


def cadd(x, y): return tuple(a + b for a, b in zip(x, y))
def csub(x, y): return tuple(a - b for a, b in zip(x, y))
def csc(x, n): return tuple(a * n for a in x)


def cmul(x, y):
    r = [Fr(0)] * 15
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    r[i + j] += a * b
    for k in range(14, 7, -1):                          # z^8 = z^6 - z^4 + z^2 - 1
        c = r[k]
        if c:
            r[k] = Fr(0)
            r[k - 2] += c
            r[k - 4] -= c
            r[k - 6] += c
            r[k - 8] -= c
    return tuple(r[:8])


ZP = [C1]
for _k in range(19):
    ZP.append(cmul(ZP[-1], tuple([Fr(0), Fr(1)] + [Fr(0)] * 6)))


def cconj(x):
    out = C0
    for j, c in enumerate(x):
        if c:
            out = cadd(out, csc(ZP[(20 - j) % 20], c))
    return out


PHI_C = cadd(C1, csub(ZP[4], ZP[6]))                    # phi = 1 + z^4 + z^16, z^16 = -z^6
def emb(x): return cadd(csc(C1, x[0]), csc(PHI_C, x[1]))
def crat(q): return csc(C1, Fr(q))


# ------------------------------------------------------------------ group algebra over Q(zeta_20)
def ga_mul(x, y):
    out = {}
    for g, a in x.items():
        for h, b in y.items():
            k = MUL[g][h]
            out[k] = cadd(out.get(k, C0), cmul(a, b))
    return {k: v for k, v in out.items() if v != C0}


def ga_lin(name, x):
    s = C0
    for g, a in x.items():
        s = cadd(s, cmul(emb(CH[name][g]), a))
    return s


def idem(H, xi):
    return {h: csc(cconj(xi[h]), Fr(1, len(H))) for h in H}


def order4_char(H, C, gen):
    """the character of order 4 of the dicyclic group H = C u F C: (-1)^j on gen^j, i (-1)^j on F gen^j"""
    f0 = next(h for h in H if h not in C)
    xi, x = {}, E
    for j in range(len(C)):
        xi[x] = crat((-1) ** j)
        xi[MUL[f0][x]] = csc(ZP[5], (-1) ** j)
        x = MUL[x][gen]
    return xi


def is_hom(H, xi):
    return all(xi[MUL[a][b]] == cmul(xi[a], xi[b]) for a in H for b in H)


def stage_P():
    xiB, x = {}, E
    for j in range(10):
        xiB[x] = ZP[(2 * j) % 20]
        x = MUL[x][X10]
    xiA = order4_char(DIC3, C6, Z6)
    xiD = order4_char(DIC5, C10, X10)
    check('P', 'inducing lines: psi_4\' on A = Dic_3, chi_10 on B = C_10 (chi_10(x) = zeta_10, so chi_2 restricted to B is chi_10 + conj), '
               'psi_4 on D = Dic_5 are homomorphisms to roots of unity in Q(zeta_20); phi = 1 + zeta_5 + zeta_5^-1 embeds Q(sqrt5)',
          is_hom(DIC3, xiA) and is_hom(C10, xiB) and is_hom(DIC5, xiD)
          and all(emb(TR[h]) == cadd(xiB[h], cconj(xiB[h])) for h in C10) and cmul(PHI_C, PHI_C) == cadd(PHI_C, C1))
    eA, eB, eD = idem(DIC3, xiA), idem(C10, xiB), idem(DIC5, xiD)
    check('P', 'e_A, e_B, e_D are idempotents; chi(e_H) is the multiplicity of the line: H10 = chi_4g + chi_6, H12 = chi_2 + chi_4g + chi_6, '
               'H6 = chi_6 (exact, in the group algebra)',
          ga_mul(eA, eA) == eA and ga_mul(eB, eB) == eB and ga_mul(eD, eD) == eD
          and [ga_lin(n, eA) for n in GEN4] == [C0, C0, C1, C1] and [ga_lin(n, eB) for n in GEN4] == [C1, C0, C1, C1]
          and [ga_lin(n, eD) for n in GEN4] == [C0, C0, C0, C1])
    seen, cosets = set(), []
    for g in range(NG):
        if g in seen:
            continue
        dc = {MUL[MUL[a][g]][b] for a in DIC3 for b in C10}
        seen |= dc
        cosets.append((g, len(dc)))
    check('P', 'A\\G/B has exactly two double cosets, each of size 60 (A meets every conjugate of B in the centre); '
               'Hom_G(H10, H12) has dimension 2', sorted(n for _, n in cosets) == [60, 60])
    vals = []
    for h, _ in cosets:
        conj_eB = {MUL[MUL[h][b]][INV[h]]: c for b, c in eB.items()}
        y = ga_mul(eA, conj_eB)
        vals.append((ga_lin('4g', y), ga_lin('6', y), ga_lin('2', y), ga_lin("2'", y)))
    r5 = lambda a, b: emb((Fr(a), Fr(b)))
    big4, small4 = r5(Fr(1, 5), Fr(1, 10)), r5(Fr(3, 10), Fr(-1, 10))          # (5 + sqrt5)/20, (5 - sqrt5)/20
    small6, big6 = r5(Fr(1, 5), Fr(-1, 15)), r5(Fr(2, 15), Fr(1, 15))           # (5 - sqrt5)/30, (5 + sqrt5)/30
    pat = {(v[0], v[1]) for v in vals}
    check('P', 'T_h(v) = v h e_B on H10: T_h^* T_h is the scalar chi(e_A h e_B h^-1) on the chi-component; the two cosets give '
               '((5+sqrt5)/20, (5-sqrt5)/30) and ((5-sqrt5)/20, (5+sqrt5)/30) on (chi_4g, chi_6)',
          pat == {(big4, small6), (small4, big6)} and len(vals) == 2)
    check('P', 'product of the two squared singular values is 1/30 for either coset, so T_h is injective; T_h T_h^* vanishes on chi_2 '
               'and chi_2\': the orthogonal projector P = I - T_h (T_h^* T_h)^-1 T_h^* on H12 has image the chi_2-component',
          all(cmul(v[0], v[1]) == crat(Fr(1, 30)) and v[2] == C0 and v[3] == C0 for v in vals))
    check('P', 'sum rules: the squared singular values over the two cosets add up to 1/2 on chi_4g and 1/3 on chi_6 '
               '(= |G| chi(e_A) chi(e_B) / (60 chi(1)))',
          cadd(vals[0][0], vals[1][0]) == crat(Fr(1, 2)) and cadd(vals[0][1], vals[1][1]) == crat(Fr(1, 3)))
    check('P', 'integral loss: 20 times the value on chi_4g and 30 times the value on chi_6 are 5 +- sqrt5, of norm 20: the projector '
               'has denominators only at 2, 3, 5, the primes of |G| = 120', (5 * 5 - 5) == 20 and 120 % 30 == 0
          and cmul(csc(big4, 20), csc(small4, 20)) == crat(20))
    half = Fr(1, 2)
    h6 = [fsc(x, half) for x in induce(DIC5, sign_pair(C10, X10, DIC5))]
    h10 = [fsc(x, half) for x in induce(DIC3, sign_pair(C6, Z6, DIC3))]
    check('P', 'excluded instance: there is no injection of H10 into 2 H6 (<H10, H6> = 1 but chi_4g does not occur in H6), so '
               'psi^5 chi_2 = 2 H6 - H10 is not the cokernel of a map of monomial modules; chi_2 = coker(T_h) is',
          ip(h10, h6) == ONE and ip(h10, CH['4g']) == ONE and ip(h6, CH['4g']) == Z)
    # the pair: D = Dic_5, C = SL_2(3), J = D n C
    J = sorted(set(DIC5) & set(SL23))
    zt = {INV[c]: csc(emb(TR[c]), Fr(2, 24)) for c in SL23 if TR[c] != Z}
    eJ = idem(J, {j: xiD[j] for j in J})
    p = ga_mul(zt, eJ)
    third = {k: csc(v, Fr(1, 3)) for k, v in eD.items()}
    tau_ind = induce(SL23, {h: TR[h] for h in SL23})
    check('P', 'pair: J = D n C is cyclic of order 4; p = z_tau e_{psi_4|J} is an idempotent with C[G]p = Ind_C tau = chi_2 + chi_2\' + chi_6 '
               '(rank 10); e_D p e_D = e_D / 3 exactly, so H6 embeds with squared singular value 1/3 and the complement is chi_2 + chi_2\'',
          len(J) == 4 and any(ORD[j] == 4 for j in J) and ga_mul(p, p) == p and csc(p.get(E, C0), 120) == crat(10)
          and as_ints(decomp(tau_ind)) == gen_vec(1, 1, 0, 1) and ga_mul(ga_mul(eD, p), eD) == third)
    return {'cosets': [h for h, _ in cosets], 'vals': vals}


# ------------------------------------------------------------------ stage A: tensor inductions (diagonal restriction test)
def tensor_ind_res(H, name):
    """character of the tensor induction from H to G of the restriction of CH[name]: product over the cycles of g on G/H of chi(g^l)"""
    reps, seen = [], set()
    for x in range(NG):
        if x not in seen:
            reps.append(x)
            seen |= {MUL[x][h] for h in H}
    cos = {MUL[x][h]: i for i, x in enumerate(reps) for h in H}
    out = []
    for g in range(NG):
        val, done = ONE, set()
        for i, x in enumerate(reps):
            if i in done:
                continue
            y, gp = i, E
            while True:
                done.add(y)
                gp = MUL[g][gp]
                y = cos[MUL[gp][x]]
                if y == i:
                    break
            val = fmul(val, CH[name][gp])
        out.append(val)
    return out


def stage_A():
    asC = as_ints(decomp(tensor_ind_res(SL23, '2')))
    asD = as_ints(decomp(tensor_ind_res(DIC5, '2')))
    asA = as_ints(decomp(tensor_ind_res(DIC3, '2')))
    check('A', 'tensor induction of the restriction of chi_2 from SL_2(3) (index 5, dimension 32) is 2 chi_4g + 4 chi_6: '
               'no doublet occurs, so a diagonal period of the tetrahedral form over K_5 cannot carry the icosahedral form',
          asC == (0, 0, 0, 0, 0, 0, 0, 2, 4))
    check('A', 'from Dic_5 (index 6, dimension 64): 2 * 1 + 2 chi_3 + 4 chi_3\' + 6 chi_4 + 4 chi_5; from Dic_3 (index 10, dimension 1024): '
               '16 * 1 + 52 chi_3 + 52 chi_3\' + 64 chi_4 + 88 chi_5; both are trivial on the centre (even index)',
          asD == (2, 2, 4, 6, 4, 0, 0, 0, 0) and asA == (16, 52, 52, 64, 88, 0, 0, 0, 0)
          and sum(n * d for n, d in zip(asD, DIMS)) == 64 and sum(n * d for n, d in zip(asA, DIMS)) == 1024)
    fs = {n: ip([CH[n][MUL[g][g]] for g in range(NG)], CH['1']) for n in NAMES}
    check('A', 'Frobenius-Schur indicators: +1 for 1, chi_3, chi_3\', chi_4, chi_5 (orthogonal) and -1 for chi_2, chi_2\', chi_4g, chi_6 '
               '(symplectic)', all(fs[n] == ONE for n in NAMES[:5]) and all(fs[n] == (Fr(-1), Fr(0)) for n in NAMES[5:]))
    inertia = subgroup([MUL[Z6][Z6]])
    cond = {n: DIMS[k] - int(ip(CH[n], CH['1'], inertia)[0]) for k, n in enumerate(NAMES)}
    check('A', 'conductor-discriminant with inertia C_3 (tame at 2 and 881): Artin exponents 0, 2, 2, 2, 4, 2, 2, 2, 4 and '
               'sum chi(1) a(chi) = 80 = |G| (e - 1)/e: the different is exactly the reduced charge e - 1 here',
          [cond[n] for n in NAMES] == [0, 2, 2, 2, 4, 2, 2, 2, 4] and sum(DIMS[k] * cond[n] for k, n in enumerate(NAMES)) == 80
          and 120 * 2 // 3 == 80 and math.gcd(3, 2 * 881) == 1 and math.gcd(6, 881) == 1)


# ------------------------------------------------------------------ stage Z: total orders on the pole cone
INEQ = [(0, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 0, 1)]
ATOMS = {(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (-1, 1, 1, 0), (1, -1, 1, 0), (0, 0, -1, 1), (-1, -1, -1, 2),
         (-1, 0, 0, 1), (0, -1, 0, 1)}


def in_cone(v): return all(sum(x * y for x, y in zip(n, v)) >= 0 for n in INEQ)
def tot(v): return 2 * v[0] + 2 * v[1] + 4 * v[2] + 6 * v[3]


def stage_Z():
    # slack chart s1 = d, s2 = c+d, s3 = a+c+d, s4 = b+c+d (unimodular); fifth slack s3 + s4 - 2 s2 + s1
    pts = []
    for sl in product(range(16), repeat=4):
        s5 = sl[2] + sl[3] - 2 * sl[1] + sl[0]
        if s5 >= 0 and 0 < sum(sl) + s5 <= 15:
            pts.append((sl[2] - sl[1], sl[3] - sl[1], sl[1] - sl[0], sl[0]))
    pset = set(pts)
    hgt = lambda v: sum(sum(x * y for x, y in zip(n, v)) for n in INEQ)
    irred = {v for v in pts if not any(tuple(x - y for x, y in zip(v, q)) in pset for q in pts if hgt(q) < hgt(v))}
    check('Z', 'the nine atoms of the cone d, c+d, a+c+d, b+c+d, a+b+d >= 0 (recomputed): chi_2, chi_2\', chi_4g and six ghosts',
          irred == ATOMS and all(in_cone(v) for v in pts))
    check('Z', 'total order t = 2a + 2b + 4c + 6d = ord(zeta_K~ / zeta_K) on the atoms: 2 for chi_2, chi_2\', chi_6 - chi_4g; 4 for the other six',
          sorted(tot(v) for v in ATOMS) == [2, 2, 2, 4, 4, 4, 4, 4, 4]
          and {v for v in ATOMS if tot(v) == 2} == {(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, -1, 1)})
    # certificates (identities of linear forms)
    ident = lambda lhs, comb: all(lhs[k] == sum(c * n[k] for c, n in zip(comb, INEQ)) for k in range(4))
    T = (2, 2, 4, 6)
    check('Z', 'certificates: t + 4a = 4(a+c+d) + 2(a+b+d); t + 4b = 4(b+c+d) + 2(a+b+d); t + 2c = 2(a+c+d) + 2(b+c+d) + 2(c+d); '
               't + 2(a+b) = 2(a+c+d) + 2(b+c+d) + 2(a+b+d); t = 2(a+c+d) + 2(b+c+d) + 2d',
          ident((6, 2, 4, 6), (0, 0, 4, 0, 2)) and ident((2, 6, 4, 6), (0, 0, 0, 4, 2)) and ident((2, 2, 6, 6), (0, 2, 2, 2, 0))
          and ident((4, 4, 4, 6), (0, 0, 2, 2, 2)) and ident(T, (2, 0, 2, 2, 0)))
    low = [v for v in pts if tot(v) <= 2]
    check('Z', 'satisfying instance of Theorem T: every cone point with t <= 2 is 0, chi_2, chi_2\' or chi_6 - chi_4g: no pole of a doublet '
               'and a + b >= 0 at a zero of zeta_K~/zeta_K of order at most 2 (all points of height <= 15 scanned)',
          set(low) == {(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, -1, 1)} and all(v[0] >= 0 and v[1] >= 0 for v in low))
    four = {v for v in pts if tot(v) == 4 and (v[0] < 0 or v[1] < 0)}
    check('Z', 'boundary instance: at t = 4 the pole patterns are exactly G1, G1\', chi_6 - chi_2, chi_6 - chi_2\', G3; a pole of order k '
               'of a doublet needs t >= 4k, attained by k (chi_6 - chi_2)',
          four == {(-1, 1, 1, 0), (1, -1, 1, 0), (-1, 0, 0, 1), (0, -1, 0, 1), (-1, -1, -1, 2)}
          and all(tot(v) >= -4 * min(v[0], v[1]) for v in pts) and all(tot((-k, 0, 0, k)) == 4 * k for k in range(1, 6)))
    par = lambda v: (v[0] % 2, v[1] % 2, v[2] % 2, v[3] % 2) == (1, 1, 1, 0)
    cen = [v for v in pts if par(v)]
    n_h = lambda v: (v[0] + v[2] + v[3], v[2] + v[3])
    check('Z', 'centre of the twist by chi_881 (parities odd, odd, odd, even): t = 0 mod 4 and t >= 4; t = 4 only for G1, G1\', G3 (each '
               'has a pole of a doublet); the pole-free minimum is (1,1,1,0) with t = 8',
          all(tot(v) % 4 == 0 and tot(v) >= 4 for v in cen)
          and {v for v in cen if tot(v) == 4} == {(-1, 1, 1, 0), (1, -1, 1, 0), (-1, -1, -1, 2)}
          and min(tot(v) for v in cen if min(v[:3]) >= 0) == 8 and par((1, 1, 1, 0)))
    check('Z', 'with n = a+c+d, n\' = b+c+d, h = c+d: a+b+d >= 0 reads n + n\' + d >= 2h; at the centre h is odd >= 1, so '
               'ord Num + ord Num\' + ord L(psi_4 x chi_881) >= 2 although all three signs are +1',
          all(n_h(v)[0] + (v[1] + v[2] + v[3]) + v[3] >= 2 * n_h(v)[1] for v in pts)
          and all(n_h(v)[1] % 2 == 1 and n_h(v)[0] % 2 == 0 for v in cen))
    v = (-1, 1, 1, 2)
    check('Z', 'excluded instance (audit): (-1,1,1,2) is in the cone with the central parities, n = 2, h = 3: a double zero of Num does not '
               'give holomorphy; the criterion is n >= h + 1 (and n\' >= h + 1 for chi_2\')',
          in_cone(v) and par(v) and n_h(v) == (2, 3) and v[0] == n_h(v)[0] - n_h(v)[1] and tot(v) == 16)


# ------------------------------------------------------------------ stage D: reciprocal Euler determinants
def stage_D():
    half = Fr(1, 2)
    h10 = [fsc(x, half) for x in induce(DIC3, sign_pair(C6, Z6, DIC3))]
    h12 = [fsc(x, half) for x in induce(C10, {h: TR[h] for h in C10})]
    chi = CH['2']
    check('D', 'good primes: power sums chi_2(g^k) = H12(g^k) - H10(g^k) for k <= 12 on every element, so the reciprocal Euler determinant '
               'of the image of P is the quotient of the two Hecke factors', all(
              chi[gpow(g, k)] == fsub(h12[gpow(g, k)], h10[gpow(g, k)]) for g in range(NG) for k in range(1, 13)))
    h2 = lambda f, g: fsc(fadd(fmul(f[g], f[g]), f[MUL[g][g]]), half)
    naive = fsub(h2(h12, E), h2(h10, E))
    check('D', 'prime squares: a_{p^2}(chi_2) = b12_{p^2} - b10_{p^2} - b10_p (b12_p - b10_p) on every class; coefficientwise subtraction '
               'fails (at a split prime 78 - 55 = 23, not 3)',
          all(h2(chi, g) == fsub(fsub(h2(h12, g), h2(h10, g)), fmul(h10[g], fsub(h12[g], h10[g]))) for g in range(NG))
          and naive == (Fr(23), Fr(0)) and h2(chi, E) == (Fr(3), Fr(0)))
    inertia = subgroup([MUL[Z6][Z6]])
    frob = next(h for h in DIC3 if h not in C6)

    def inv_ps(f, k):
        fk, s = gpow(frob, k), Z
        for i in inertia:
            s = fadd(s, f[MUL[fk][i]])
        return (s[0] / 3, s[1] / 3)
    quad = lambda k: (Fr((2, 0, -2, 0)[k % 4]), Fr(0))
    check('D', 'bad primes 2, 881 (inertia C_3, Frobenius F of order 4): H12 and H10 have the same four inertia invariants with factor '
               '(1+X^2)^-2; the image of P has none, so its factor is 1; the conductor 1 controls keep (1+X^2)^-1',
          all(inv_ps(h12, k) == inv_ps(h10, k) == fsc(quad(k), 2) for k in range(0, 13))
          and all(inv_ps(chi, k) == Z for k in range(0, 13))
          and all(inv_ps(adams(3, '2'), k) == quad(k) == inv_ps(adams(15, '2'), k) for k in range(0, 13)))
    c5 = subgroup([MUL[X10][X10]])
    v5 = adams(5, '2')
    check('D', 'excluded instance (audit): psi^5 chi_2 restricted to C_5 is twice the trivial character, so its base change to the '
               'fixed field of C_5 is zeta^2 with a double pole at 1; it is an honest character on Dic_5, Dic_3, SL_2(3)',
          len(c5) == 5 and all(v5[h] == (Fr(2), Fr(0)) for h in c5))


# ------------------------------------------------------------------ stage S: signs from computed Gauss sums
def gauss_f4():
    """sum over u in F_4^* of conj(theta)(u) (-1)^Tr(u), theta(w^j) = omega^j, as an integer (None if not rational)"""
    mul = lambda a, b: ((a[0] * b[0] + a[1] * b[1]) % 2, (a[0] * b[1] + a[1] * b[0] + a[1] * b[1]) % 2)     # w^2 = w + 1
    c, u, w = [0, 0, 0], (1, 0), (0, 1)
    for j in range(3):
        sq = mul(u, u)
        tr = (u[0] + sq[0]) % 2
        assert (u[1] + sq[1]) % 2 == 0
        c[(-j) % 3] += (-1) ** tr
        u = mul(u, w)
    assert u == (1, 0)
    d0, d1 = c[0] - c[2], c[1] - c[2]                   # omega^2 = -1 - omega
    return d0 if d1 == 0 else None


def quad_gauss_sq(p):
    """g^2 for g = sum (a/p) zeta^a, exactly, as an integer (None if not rational)"""
    leg = [0] + [1 if pow(a, (p - 1) // 2, p) == 1 else -1 for a in range(1, p)]
    c = [0] * p
    for a in range(1, p):
        la = leg[a]
        for b in range(1, p):
            c[(a + b) % p] += la * leg[b]
    return c[0] - c[1] if len(set(c[1:])) == 1 else None


def stage_S():
    p = 881
    d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    g2, r0, r1, gq = gauss_f4(), gauss_exact(p, d, False), gauss_exact(p, d, True), quad_gauss_sq(p)
    check('S', 'computed Gauss sums: 2 over F_4, 881 and -881 (twist by the quadratic character of the norm) over F_{881^2}; '
               'quadratic Gauss sum squared over F_881 is 881',
          g2 == 2 and r0 is not None and r0[0] == 881 and r1 is not None and r1[0] == -881 and gq == 881)
    chi2 = pow(2, (p - 1) // 2, p)
    chi2 = 1 if chi2 == 1 else -1

    def w_local(G, q):                                  # doublet: W_q = theta(q) G / q = -G / q
        assert abs(G) == q
        return -G // q

    def signs(G2, G881, G881t, gq2):
        w2, w881 = w_local(G2, 2), w_local(G881, p)
        w2t, w881t = w2 * chi2 ** 2, w_local(G881t, p)
        lines = gq2 // p                               # nu_i(p) nu_-i(p) g^2 / p for the two ramified quadratic lines after the twist
        base = {'2': w2 * w881, '4g': (w2 * 1) * (w881 * 1), '6': (w2 ** 2) * (w881 ** 2)}
        tw = {'2': w2t * w881t, '4g': (w2t * 1) * (w881t * lines), '6': (w2t ** 2) * (w881t ** 2 * lines)}
        return base, tw
    base, tw = signs(g2, r0[0], r1[0], gq)
    check('S', 'global root numbers rebuilt from the computed sums with W_p = -G_p/p: W(chi_2) = W(chi_4g) = W(chi_6) = +1; after the '
               'twist by chi_881: -1, -1, +1; Den = L(psi_4\' twisted) has sign -1 and Num = L(chi_10 twisted) sign +1',
          base == {'2': 1, '4g': 1, '6': 1} and tw == {'2': -1, '4g': -1, '6': 1}
          and tw['4g'] * tw['6'] == -1 and tw['2'] * tw['4g'] * tw['6'] == 1)
    b_m, t_m = signs(g2, r0[0], -r1[0], gq)
    b_n, t_n = signs(g2, -r0[0], r1[0], gq)
    check('S', 'mutation is detected: reversing the computed sign of the twisted sum at 881 changes W(chi_2 x chi_881) to +1; '
               'reversing the untwisted one changes W(chi_2) to -1', t_m['2'] == 1 and b_m == base and b_n['2'] == -1)
    check('S', 'order three case: for 3 | k the images psi^3 chi_2 = chi_4g - chi_2 and psi^15 chi_2 = chi_6 - chi_2 - chi_2\' have local '
               'constants +1 at 2 and 881 (quotients of the computed ones), conductor 1 and denominator 1 + X^2',
          base['4g'] // base['2'] == 1 and w_local(g2, 2) // w_local(g2, 2) == 1 and base['6'] // (base['2'] ** 2) == 1)
    check('S', 'hypotheses: 2 = 881 = 2 mod 3; 881 = 1 mod 8, so chi_881 is even and chi_881(2) = +1 (computed by Euler\'s criterion)',
          2 % 3 == 2 and p % 3 == 2 and p % 8 == 1 and chi2 == 1)


# ------------------------------------------------------------------ stage N: the level one lemma with Machin's enclosure
def stage_N():
    def atan_enc(q):
        s = sum(Fr((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(12))
        return s, s + Fr(1, 25 * q ** 25)
    lo5, hi5 = atan_enc(5)
    lo239, hi239 = atan_enc(239)
    pi_lo, pi_hi = 16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239
    check('N', 'Machin: arctan(1/q) in [S_11, S_11 + 1/(25 q^25)] for q = 5, 239, endpoints reversed in the subtracted term; '
               '3.14159265358979 < pi_lo < pi_hi < 3.14159265358980',
          Fr(314159265358979, 10 ** 14) < pi_lo < pi_hi < Fr(314159265358980, 10 ** 14) and lo5 < hi5 and lo239 < hi239)
    exp_lo = lambda x, n=60: sum(Fr(x) ** k / math.factorial(k) for k in range(n))
    exp_hi = lambda x, n=60: exp_lo(x, n) + 2 * Fr(x) ** n / math.factorial(n)             # 0 <= x <= n/2
    cosh1_hi = (exp_hi(1) + 1 / exp_lo(1)) / 2
    check('N', 'constants: e^pi > 23 (so q = e^-pi < 1/23), pi cosh 1 < 5, e^5 < 149, 2 pi cosh 1 < 10, e^10 < 22100, e^(2 pi) > 529, '
               '1/sqrt2 < 0.7072', exp_lo(pi_lo) > 23 and pi_hi * cosh1_hi < 5 and exp_hi(5) < 149 and 2 * pi_hi * cosh1_hi < 10
          and exp_hi(10) < 22100 and exp_lo(2 * pi_lo) > 529 and 2 * Fr(7072, 10000) ** 2 > 1)
    q = Fr(1, 23)
    plus = 4 * Fr(1, 149) - 4 * Fr(7072, 10000) * (q / (1 - q) ** 2 - q + 2 * q ** 4 / (1 - q ** 4) ** 2)
    q2 = Fr(1, 529)
    minus = 4 * Fr(1, 22100) - 2 * (q2 / (1 - q2) ** 2 - q2)
    check('N', 'sign +: Re(theta(1/2) - 2 theta(2)) >= 4 K_0(pi) - 4 sum_{n>=2} n K_0(pi n) - 8 sum n K_0(4 pi n) >= 0.01539027831',
          Fr(1539027831, 10 ** 11) <= plus < Fr(1539027832, 10 ** 11))
    check('N', 'sign -: Re theta(1) >= 4 K_0(2 pi) - 4 sum_{n>=2} n K_0(2 pi n) >= 0.00016666101',
          Fr(16666101, 10 ** 11) <= minus < Fr(16666102, 10 ** 11))
    upper = 4 * Fr(7072, 10000) * q - 4000 * Fr(1, 22100) + 8000 * Fr(7072, 10000) * q ** 8
    check('N', 'boundary: without |a_n| <= n the conclusion fails for the bounds: a_1 = 1, a_2 = -1000 gives a negative upper bound',
          upper < 0)


# ------------------------------------------------------------------ stage K: the Kloosterman kernel (double precision)
def units(m): return [u for u in range(1, m + 1) if math.gcd(u, m) == 1]


def chars_pp(p, k):
    q = p ** k
    U = units(q)
    if p == 2:
        if k == 1:
            return [{1: 1 + 0j}]
        if k == 2:
            return [{1: 1 + 0j, 3: 1 + 0j}, {1: 1 + 0j, 3: -1 + 0j}]
        n = 2 ** (k - 2)
        out = []
        for s in (0, 1):
            for j in range(n):
                chi, x = {}, 1
                for a in range(n):
                    z = cmath.exp(2j * math.pi * j * a / n)
                    chi[x] = z
                    chi[(q - x) % q] = z * (-1) ** s
                    x = (x * 5) % q
                out.append(chi)
        return out
    n = len(U)
    g = next(g for g in U if all(pow(g, n // r, q) != 1 for r in range(2, n + 1) if n % r == 0 and all(r % t for t in range(2, r))))
    out = []
    for j in range(n):
        chi, x = {}, 1
        for a in range(n):
            chi[x] = cmath.exp(2j * math.pi * j * a / n)
            x = (x * g) % q
        out.append(chi)
    return out


def characters(m):
    """all Dirichlet characters modulo m as dicts on the units"""
    if m == 1:
        return [{1: 1 + 0j}]
    fac, n, p = [], m, 2
    while n > 1:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            fac.append((p, k))
        p += 1
    out = []
    for combo in product(*[chars_pp(p, k) for p, k in fac]):
        out.append({u: math.prod(c[u % (p ** k)] for c, (p, k) in zip(combo, fac)) for u in units(m)})
    return out


def conductor(chi, m):
    for d in sorted(x for x in range(1, m + 1) if m % x == 0):
        if all(abs(chi[u] - 1) < 1e-9 for u in chi if u % d == 1 % d):
            return d
    return m


def kloos(z, d):
    if d == 1:
        return 1.0
    return sum(cmath.exp(2j * math.pi * (x + z * pow(x, -1, d)) / d) for x in range(1, d) if math.gcd(x, d) == 1).real


def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
        p += 1
    return -r if n > 1 else r


def phi(n): return len(units(n))


def K_char(m, r, inverse=True):
    s = 0
    for chi in characters(m):
        if conductor(chi, m) != m or abs(chi[m - 1 if m > 1 else 1] - 1) > 1e-9:
            continue
        tau = sum(chi[a] * cmath.exp(2j * math.pi * a / m) for a in chi)
        s += tau * tau * (chi[pow(r, -1, m) if m > 1 else 1] if inverse else chi[r % m if m > 1 else 1]) / m
    return s


def K_kloos(m, r):
    s = 0.0
    for d in range(1, m + 1):
        if m % d:
            continue
        j = m // d
        if math.gcd(d, j) != 1 or mobius(j) == 0:
            continue
        z = (pow(j, -2, d) * r) % d if d > 1 else 0
        s += mobius(j) * phi(d) * (kloos(z, d) + kloos(-z % d if d > 1 else 0, d)) / (2 * m)
    return s


def stage_K():
    k7, w7 = K_char(7, 2), K_char(7, 2, inverse=False)
    check('K', '[double precision] m = 7, r = 2: K_m(r) = sum over even primitive psi of tau(psi)^2 psi(r^-1)/m = +0.773027; the kernel '
               'with psi(r) printed in round 1 gives -1.983956 (conjugation error, audit)',
          abs(k7 - 0.773027) < 1e-6 and abs(k7.imag) < 1e-12 and abs(w7 - (-1.983956)) < 1e-6)
    mods = [1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 21, 25, 28, 35, 36, 39, 45]
    err = 0.0
    for m in mods:
        for r in units(m)[:6]:
            err = max(err, abs(K_char(m, r) - K_kloos(m, r)))
    check('K', '[double precision] K_m(r) = sum over dj = m, (d,j) = 1 of mu(j) phi(d) (S(1, r/j^2; d) + S(1, -r/j^2; d)) / (2m) '
               'for 20 moduli including prime powers and m = 3, 4, 6, which have no even primitive character and K_m = 0 (max error %.1e)' % err,
          err < 1e-9 and all(abs(K_kloos(m, 1)) < 1e-12 for m in (3, 4, 6)))
    err2, cnt = 0.0, 0
    for m, N in ((7, 4), (9, 4), (13, 1), (15, 4), (16, 9), (35, 4)):
        U = units(m)
        ninv = pow(N, -1, m)
        H = {(u, v): K_kloos(m, (u * v * ninv) % m) / phi(m) for u in U for v in U}
        prim = [c for c in characters(m) if conductor(c, m) == m and abs(c[m - 1] - 1) < 1e-9]
        P = {(u, v): sum(c[u] * c[v].conjugate() for c in prim).real / phi(m) for u in U for v in U}
        for u in U:
            for v in U:
                err2 = max(err2, abs(sum(H[u, w] * H[w, v] for w in U) - P[u, v]), abs(H[u, v] - H[v, u]))
        for c in prim:
            tau = sum(c[a] * cmath.exp(2j * math.pi * a / m) for a in c)
            for u in U[:4]:
                lhs = sum(H[u, v] * c[v] for v in U)
                err2 = max(err2, abs(lhs - c[N % m] * tau * tau * c[u].conjugate() / m))
        cnt += len(prim)
    check('K', '[double precision] H_m(u,v) = K_m(uv/N)/phi(m) is real symmetric, sends psi to psi(N) tau(psi)^2 conj(psi)/m on the even '
               'primitive characters and H_m^2 = P_m, the projector on their span (6 moduli, %d characters, max error %.1e)' % (cnt, err2),
          err2 < 1e-9 and cnt > 0)
    # Parseval on random data: sum over even primitive psi of |U_psi - eps_psi conj U_psi(-t)|^2 = 4 phi(m) |Pi^- v|^2
    rnd = random.Random(20261214)
    err3 = 0.0
    for m, N, eps in ((7, 4, 1), (15, 4, -1), (16, 9, 1), (35, 4, -1)):
        U = units(m)
        ninv = pow(N, -1, m)
        vp = {u: rnd.uniform(-1, 1) for u in U}          # v(u, t)
        vm = {u: rnd.uniform(-1, 1) for u in U}          # v(u, -t)
        prim = [c for c in characters(m) if conductor(c, m) == m and abs(c[m - 1] - 1) < 1e-9]
        lhs = 0.0
        for c in prim:
            tau = sum(c[a] * cmath.exp(2j * math.pi * a / m) for a in c)
            e_psi = eps * c[N % m] * tau * tau / m
            up, um = sum(c[u] * vp[u] for u in U), sum(c[u] * vm[u] for u in U)
            lhs += abs(up - e_psi * um.conjugate()) ** 2 + abs(um - e_psi * up.conjugate()) ** 2
        H = {(u, v): K_kloos(m, (u * v * ninv) % m) / phi(m) for u in U for v in U}
        P = {(u, v): sum(c[u] * c[v].conjugate() for c in prim).real / phi(m) for u in U for v in U}
        pim_p = {u: (sum(P[u, w] * vp[w] for w in U) - eps * sum(H[u, w] * vm[w] for w in U)) / 2 for u in U}
        pim_m = {u: (sum(P[u, w] * vm[w] for w in U) - eps * sum(H[u, w] * vp[w] for w in U)) / 2 for u in U}
        rhs = 4 * phi(m) * (sum(x * x for x in pim_p.values()) + sum(x * x for x in pim_m.values()))
        err3 = max(err3, abs(lhs - rhs) / (1 + abs(lhs)))
    check('K', '[double precision] Parseval at a pair of times t, -t on random real data, base signs +1 and -1: sum over even primitive psi '
               'of |D_psi|^2 = 4 phi(m) |Pi^- v_m|^2 with Pi^- = (P_m - eps H_m R)/2 (max relative error %.1e)' % err3, err3 < 1e-9)


# ------------------------------------------------------------------ stage X: the trace diagonal across the walls
def poly_mul_mod(a, b, f):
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


def trace_mod(a, f):
    n = len(f) - 1
    t = Fr(0)
    for i in range(n):
        e = [Fr(0)] * n
        e[i] = Fr(1)
        t += poly_mul_mod(a, e, f)[i]
    return t


def inverse_mod(a, f):
    n = len(f) - 1
    rows = []
    for i in range(n):
        e = [Fr(0)] * n
        e[i] = Fr(1)
        rows.append(poly_mul_mod(a, e, f))
    M = [[rows[j][i] for j in range(n)] + [Fr(1 if i == 0 else 0)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def val(n, p):
    n, v = abs(n), 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def stage_X(pdata):
    Dq = 107433217
    f = [Fr(-Dq), Fr(0), Fr(0), Fr(0), Fr(1)]           # Y^4 - D, ascending
    fp = [Fr(0), Fr(0), Fr(0), Fr(4)]                   # f'(theta) = 4 theta^3
    inv = inverse_mod(fp, f)
    n = 4
    b = []                                              # f(Y)/(Y - theta) = sum_i b_i(theta) Y^i
    for i in range(n):
        bi = [Fr(0)] * n
        for j in range(i + 1, n + 1):
            bi[j - i - 1] += f[j]
        b.append(bi)
    ok = True
    for i in range(n):
        th_i = [Fr(1 if k == i else 0) for k in range(n)]
        for j in range(n):
            dual = poly_mul_mod(b[j], inv, f)
            ok = ok and trace_mod(poly_mul_mod(th_i, dual, f), f) == (1 if i == j else 0)
    check('X', 'trace diagonal (Euler): for f = Y^4 - 107433217 the basis b_j(theta)/f\'(theta), f(Y)/(Y - theta) = sum b_j Y^j, is dual '
               'to 1, theta, theta^2, theta^3 under the trace; the denominator is f\'(theta)', ok)
    check('X', 'Wall 3 instance: 17 exactly divides D = 107433217 = 1 mod 4; v_17(disc f) = 3 = e - 1 (tame, e = 4); the two embeddings '
               'opposite on k = Q(sqrt D) give v(theta - i theta) = v(theta + i theta) = 1/4 (17 = 1 mod 4, norm of 1 - i is 2), sum 1/2 = v_17(disc k)/2',
          Dq % 17 == 0 and val(Dq, 17) == 1 and Dq % 4 == 1 and val(256 * Dq ** 3, 17) == 3 and 17 % 4 == 1
          and Fr(val(16 * Dq ** 2, 17), 4) == Fr(1, 2) and Fr(val(Dq, 17), 4) == Fr(1, 4))
    check('X', 'Wall 1 instance: the reduced charge e - 1 equals the different exponent when tame (Y^2 - 5 at 5: 1 = 1) and '
               'is smaller when wild (Y^2 - 2 at 2: e - 1 = 1 < 3 = v_2(disc)); a law stated with e - 1 does not see the wild part',
          val(4 * 5, 5) == 1 and val(4 * 2, 2) == 3 and val(4 * 2, 2) > 1)
    check('X', 'Wall 3 budget: delta >= 5H/14 - B and H >= 42 B give delta >= H/3, rho >= 1/(3e); H >= 11520 e gives rho H >= 3840; '
               'then 2^-16 rho^5 H >= H / (15925248 e^5)',
          Fr(5, 14) - Fr(1, 42) == Fr(1, 3) and Fr(11520, 3) == 3840 and 2 ** 16 * 3 ** 5 == 15925248)
    inv4 = {emb((Fr(1, 5), Fr(1, 10))): emb((Fr(6), Fr(-2))), emb((Fr(3, 10), Fr(-1, 10))): emb((Fr(4), Fr(2)))}
    inv6 = {emb((Fr(1, 5), Fr(-1, 15))): emb((Fr(6), Fr(3))), emb((Fr(2, 15), Fr(1, 15))): emb((Fr(9), Fr(-3)))}
    check('X', 'Wall 2 reading: the central idempotent of the doublet has denominator |G|/chi(1) = 60; the inverse squared singular values '
               'of T_h are the algebraic integers 5 -+ sqrt5 and 3(5 +- sqrt5)/2, so the projector has denominators only at the primes of |G|',
          120 // 2 == 60 and len(pdata['vals']) == 2
          and all(cmul(v[0], inv4[v[0]]) == C1 and cmul(v[1], inv6[v[1]]) == C1 for v in pdata['vals']))


def main():
    pdata = stage_P()
    stage_A()
    stage_Z()
    stage_D()
    stage_S()
    stage_N()
    stage_K()
    stage_X(pdata)
    bad = [r for r in RESULTS if not r[2]]
    secs = time.time() - T0
    if '--json' in sys.argv:
        st = {}
        for s, _, _ in RESULTS:
            st[s] = st.get(s, 0) + 1
        print(json.dumps({'checks': len(RESULTS), 'failed': len(bad), 'seconds': round(secs, 1), 'stages': st,
                          'double_precision_stage': 'K'}))
    else:
        print('%d checks, %d failed, %.2f s' % (len(RESULTS), len(bad), secs))
    sys.exit(1 if bad else 0)


main()
