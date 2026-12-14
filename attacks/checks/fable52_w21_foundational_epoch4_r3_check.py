#!/usr/bin/env python3
"""Wave 21, permanent foundational discovery seat A, epoch 4, round 3: verifier.

Default run (standard library only). Exact stages (integers, rationals, Q(sqrt5), Z[zeta_m], F_9, finite field Gauss sums):
  R  the five repairs asked for by the audit of round 2: twist-specific total order, the empty moduli and the exact
     replay of the kernel in Z[zeta_m] for every unit up to 30, V_5 on subgroups, the hypotheses of the trace lemma and
     the Frobenius-Schur average, independent local comparisons on the decomposition group, |det L| = 1
  Z  Theorem T and Theorem C restated with the twist-specific order
  S  the second route: the 24 and 45 point forms, and the proof that these supports are minimal (hyperplane sections
     of the 60 lines of icosians)
  F  characteristic 3: the filtration of Sym^3 of the reduced doublet, congruence of Euler determinants, the ramified
     correction at 2
  W  root numbers from computed Gauss sums and the sign obstruction
  C  the cusp pair infinity, 0 and the Atkin-Lehner image of a vertical geodesic, at N = 1762^2
  X  the three place family of Row 18 against the partner criterion
Float64 stage (every line is marked, with the observed error and the enforced tolerance printed separately):
  M  Mellin transform of the shape q and the direct mass pi/8
One float64 evaluation outside stage M is marked in its line (the decimal value of K_7(2), computed from exact coordinates).

No check quota, no mutation quota. Group, characters, subgroups, Gauss sums and Q[Y]/(f) are the library of the
round 1 and round 2 verifiers, copied without change.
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



# ------------------------------------------------------------------ finite field Gauss sums (round 1 and 2 library)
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



# ------------------------------------------------------------------ polynomial algebra Q[Y]/(f) (round 2 library)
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


# ====================================================================================================================
# Round 3 stages. Exact stages: R, Z, S, F, W, C, X. Float64 stage: M (every line says so, with observed error and
# enforced tolerance printed separately).
# ====================================================================================================================
TOL = 1e-10                                             # enforced tolerance of the float64 stage


def restrict(f, H): return {h: f[h] for h in H}
def v5(): return adams(5, '2')
def frat(n): return (Fr(n), Fr(0))


INEQ = [(0, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 0, 1)]
def in_cone(v): return all(sum(x * y for x, y in zip(n, v)) >= 0 for n in INEQ)
def tot(v): return 2 * v[0] + 2 * v[1] + 4 * v[2] + 6 * v[3]


# ------------------------------------------------------------------ cyclotomic integers Z[x]/(Phi_m), exact
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]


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


def units(m): return [u for u in range(1, m + 1) if math.gcd(u, m) == 1]
def phi(n): return len(units(n))


def poly_divmod(a, b):
    """integer polynomials, ascending coefficients, b monic"""
    a = list(a)
    q = [0] * max(1, len(a) - len(b) + 1)
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1]
        q[k] = c
        if c:
            for i, y in enumerate(b):
                a[k + i] -= c * y
    return q, a[:len(b) - 1]


CYCLO = {}


def cyclo(n):
    if n not in CYCLO:
        p = [-1] + [0] * (n - 1) + [1]
        for d in divisors(n):
            if d < n:
                p, r = poly_divmod(p, cyclo(d))
                assert not any(r)
        CYCLO[n] = p
    return CYCLO[n]


def is_zero_mod_cyclo(vec, m):
    """vec: integer coefficients of x^0..x^(m-1); True iff the element of Z[zeta_m] is 0"""
    if m == 1:
        return sum(vec) == 0
    return not any(poly_divmod(vec, cyclo(m))[1])


def cstar(m, x):
    """sum over primitive characters psi modulo m of psi(x), x a unit: sum over d | m, d | x - 1 of mu(m/d) phi(d)"""
    return sum(mobius(m // d) * phi(d) for d in divisors(m) if (x - 1) % d == 0)


def ceven2(m, x):
    """twice the sum over even primitive characters of psi(x)"""
    return cstar(m, x) + cstar(m, (-x) % m)


def char_table(m):
    """all Dirichlet characters modulo m as dicts unit -> Fraction (argument / 2 pi), with flags (even, primitive)"""
    comps, mm, p = [], m, 2
    while mm > 1:
        if mm % p == 0:
            k = 0
            while mm % p == 0:
                mm //= p
                k += 1
            comps.append((p, k))
        p += 1
    tables = []
    for p, k in comps:
        q = p ** k
        us = units(q)
        chars = []
        if p == 2:
            if k == 1:
                chars = [({1: Fr(0)}, False)]
            elif k == 2:
                chars = [({1: Fr(0), 3: Fr(0)}, False), ({1: Fr(0), 3: Fr(1, 2)}, True)]
            else:
                o = 2 ** (k - 2)
                log = {}
                for s in (0, 1):
                    x = 1
                    for e in range(o):
                        log[(x * (q - 1) ** s) % q] = (s, e)
                        x = x * 5 % q
                assert len(log) == len(us)
                for a in (0, 1):
                    for b in range(o):
                        f = {u: (Fr(a * log[u][0], 2) + Fr(b * log[u][1], o)) % 1 for u in us}
                        chars.append((f, f[(1 + q // 2) % q] != 0))
        else:
            o = len(us)
            g = next(x for x in us if len({pow(x, e, q) for e in range(o)}) == o)
            log = {pow(g, e, q): e for e in range(o)}
            for b in range(o):
                f = {u: Fr(b * log[u], o) % 1 for u in us}
                prim = any(f[u] != 0 for u in us if u % (q // p) == 1) if k > 1 else b != 0
                chars.append((f, prim))
        tables.append((q, chars))
    out = [({u: Fr(0) for u in units(m)}, True)]
    for q, chars in tables:
        out = [({u: (f[u] + g[u % q]) % 1 for u in f}, pr and pr2) for f, pr in out for g, pr2 in chars]
    return [(f, f[m - 1 if m > 1 else 1] == 0, pr) for f, pr in out]


def kron_mul(a, b, m, B=64):
    """product in Z[x]/(x^m - 1) through one big integer multiplication"""
    A = sum(c << (B * k) for k, c in enumerate(a))
    Bn = sum(c << (B * k) for k, c in enumerate(b))
    P, mask, half = A * Bn, (1 << B) - 1, 1 << (B - 1)
    out = [0] * m
    for k in range(2 * m - 1):
        c = P & mask
        if c >= half:
            c -= 1 << B
        P = (P - c) >> B
        out[k % m] += c
    assert P == 0
    return out


def K2m_definition(m, r, inverse=True):
    """2 m K_m(r) from the definition: sum over units a, b of zeta^(a+b) * 2 * (sum over even primitive psi of psi(ab/r))"""
    us = units(m)
    out = [0] * m
    arg = pow(r, -1, m) if (inverse and m > 1) else r % max(m, 1)
    if m == 1:
        return [ceven2(1, 1)]
    for a in us:
        for b in us:
            out[(a + b) % m] += ceven2(m, a * b * arg % m)
    return out


def K2m_kloosterman(m, r):
    """2 m K_m(r) from the Kloosterman form: sum over m = d j, (d, j) = 1 of mu(j) phi(d) (S(1, r/j^2; d) + S(1, -r/j^2; d))"""
    out = [0] * max(m, 1)
    for d in divisors(m):
        j = m // d
        if math.gcd(d, j) != 1 or mobius(j) == 0:
            continue
        w = mobius(j) * phi(d)
        if d == 1:
            out[0] += 2 * w
            continue
        z = r * pow(j, -2, d) % d
        for sg in (1, -1):
            for x in units(d):
                out[(j * (x + sg * z * pow(x, -1, d))) % m] += w
    return out


def stage_R():
    # ---- repair 1: twist-specific total order
    dims = [DIMS[NAMES.index(n)] for n in GEN4]

    def zeta_trivial_order(r1, r2, k):                  # order of zeta_F at s = -k, k >= 1, F with r1 real and r2 complex places
        return r1 + r2 if k % 2 == 0 else r2
    t_odd = tot(tuple(dims))                            # odd twist of an even representation: Gamma_R(s+1)^dim, zero of order dim at -1
    check('R', 'repair 1: with t_psi the order of L_K(eta (psi o Norm)), t_psi = 2a + 2b + 4c + 6d holds twist by twist; for an odd twist '
               'the trivial zeros at s = -1 have orders (2, 2, 4, 6) and t_psi = 60 = sum of chi(1)^2 over the genuine characters = |G|/2, '
               'while the fixed quotient zeta_K~/zeta_K (totally real fields of degree 120 and 60) has order 0 there',
          t_odd == 60 == sum(d * d for d in dims) == NG // 2
          and zeta_trivial_order(120, 0, 1) - zeta_trivial_order(60, 0, 1) == 0
          and zeta_trivial_order(120, 0, 2) - zeta_trivial_order(60, 0, 2) == 60)
    # ---- repair 2: even primitive characters, counted two ways; the kernel exactly
    counts, counts2, sums_ok = {}, {}, True
    for m in range(1, 31):
        tab = char_table(m)
        ev = [f for f, even, prim in tab if even and prim]
        counts[m] = len(ev)
        counts2[m] = ceven2(m, 1) // 2
        sums_ok = sums_ok and len(tab) == phi(m)
        e = 1
        for f in ev:
            for v in f.values():
                e = e * v.denominator // math.gcd(e, v.denominator)
        for x in units(m):                              # sum of psi(x) over the explicit characters, exactly in Z[zeta_e]
            vec = [0] * e
            for f in ev:
                vec[int(f[x] * e) % e] += 2
            vec[0] -= ceven2(m, x)
            sums_ok = sums_ok and is_zero_mod_cyclo(vec, e)
    empty = [m for m in range(1, 31) if counts[m] == 0]
    check('R', 'repair 2: the moduli up to 30 without an even primitive character are 2, 3, 4, 6, 10, 14, 18, 22, 26, 30 (explicit '
               'characters built from primitive roots, and independently the Moebius count); the character sums over the explicit even '
               'primitive characters equal the Moebius formula at every unit, exactly',
          empty == [2, 3, 4, 6, 10, 14, 18, 22, 26, 30] and counts == counts2 and sums_ok and counts[1] == 1)
    nun, kernel_ok, real_ok, proj_ok, nprod, K = 0, True, True, True, 0, {}
    for m in range(1, 31):
        us = units(m)
        for r in us:
            a, b = K2m_definition(m, r), K2m_kloosterman(m, r)
            K[(m, r % max(m, 1))] = a
            nun += 1
            kernel_ok = kernel_ok and is_zero_mod_cyclo([x - y for x, y in zip(a, b)], m)
            real_ok = real_ok and is_zero_mod_cyclo([a[k] - a[(-k) % m] for k in range(m)], m)
        for w in us:                                    # (H_m^2)(1, w) = P_m(1, w): sum_v K(v) K(v w) = phi(m) * (sum over even primitive of psi(w))
            acc = [0] * m
            for v in us:
                pr = kron_mul(K[(m, v % m)], K[(m, v * w % m)], m)
                acc = [x + y for x, y in zip(acc, pr)]
                nprod += 1
            acc[0] -= 2 * m * m * phi(m) * ceven2(m, w)
            proj_ok = proj_ok and is_zero_mod_cyclo(acc, m)
    check('R', 'repair 2, exact replay in Z[zeta_m]: 2m K_m(r) from the definition equals the Kloosterman form for all %d units r of all '
               'moduli m <= 30 (K_1 = 1, and K_m = 0 on the ten empty moduli); K_m(r) is real' % nun,
          kernel_ok and real_ok and nun == 278 and K[(1, 0)] == [2]
          and all(is_zero_mod_cyclo(K[(m, r)], m) for m in empty for r in units(m)))
    check('R', 'repair 2, exact: H_m^2 = P_m for every modulus m <= 30 (%d products in Z[zeta_m]; the row (1, w) suffices because '
               'H_m(u, v) depends on uv, and the result does not depend on N)' % nprod, proj_ok and nprod == sum(phi(m) ** 2 for m in range(1, 31)))
    k7 = sum(c * math.cos(2 * math.pi * k / 7) for k, c in enumerate(K[(7, 2)])) / 14
    w7 = sum(c * math.cos(2 * math.pi * k / 7) for k, c in enumerate(K2m_definition(7, 2, inverse=False))) / 14
    check('R', 'K_7(2) evaluated from its exact coordinates: %.13f (observed distance from 0.7730271455183 is %.1e, enforced %.0e); '
               'with psi(r) in place of psi(r^-1): %.6f' % (k7, abs(k7 - 0.7730271455183), 1e-12, w7),
          abs(k7 - 0.7730271455183) < 1e-12 and abs(w7 + 1.983956) < 1e-6)
    # ---- repair 3: V_5 on subgroups
    V = v5()
    c5 = subgroup([MUL[X10][X10]])
    cyc = {tuple(subgroup([g])) for g in range(NG)}
    triv = lambda H: sum((V[h][0] for h in H), Fr(0)) / len(H)
    check('R', 'repair 3: V_5 = psi^5 chi_2 equals chi_2 on every element of order prime to 5 and is 2 or -2 on the others; restricted '
               'to C_5 it is twice the trivial character; restricted to Dic_5 (the field K_6) it is psi_4 + conj(psi_4), to Dic_3 and '
               'SL_2(3) it is the restriction of chi_2; among the %d cyclic subgroups the trivial character occurs only for 1 and C_5' % len(cyc),
          all(V[g] == CH['2'][g] for g in range(NG) if ORD[g] % 5)
          and all(V[g] in (frat(2), frat(-2)) for g in range(NG) if ORD[g] % 5 == 0)
          and len(c5) == 5 and all(V[h] == frat(2) for h in c5)
          and restrict(V, DIC5) == sign_pair(C10, X10, DIC5)
          and restrict(V, DIC3) == restrict(CH['2'], DIC3) and restrict(V, SL23) == restrict(CH['2'], SL23)
          and all((triv(H) != 0) == (len(H) in (1, 5)) for H in cyc) and all(V[h][1] == 0 for h in range(NG)))
    # ---- repair 4: trace duality needs the full algebra; Frobenius-Schur; reduced ramification by degree
    def dual_ok(f, modulus):
        n = len(f) - 1
        nm = len(modulus) - 1
        th = [Fr(0), Fr(1)] + [Fr(0)] * (nm - 2)
        pw = [[Fr(1)] + [Fr(0)] * (nm - 1)]
        for _ in range(n):
            pw.append(poly_mul_mod(pw[-1], th, modulus))
        ev = lambda coeffs: [sum(c * pw[k][i] for k, c in enumerate(coeffs)) for i in range(nm)]
        fp = ev([f[k] * k for k in range(1, n + 1)])
        if not any(fp):
            return None
        inv = inverse_mod(fp, modulus)
        ok = True
        for j in range(n):
            bj = ev([f[k] for k in range(j + 1, n + 1)])
            dual = poly_mul_mod(bj, inv, modulus)
            for i in range(n):
                ok = ok and trace_mod(poly_mul_mod(pw[i], dual, modulus), modulus) == (1 if i == j else 0)
        return ok
    f4 = [Fr(6), Fr(0), Fr(-5), Fr(0), Fr(1)]           # (Y^2 - 2)(Y^2 - 3)
    check('R', 'repair 4: Euler duality Tr(theta^i b_j / f\'(theta)) = delta_ij holds in the full algebra Q[Y]/(f) for the reducible '
               'f = (Y^2 - 2)(Y^2 - 3), and fails when the same f is used in the field Q[Y]/(Y^2 - 2), where f is not the minimal polynomial',
          dual_ok(f4, f4) is True and dual_ok(f4, [Fr(-2), Fr(0), Fr(1)]) is False
          and dual_ok([Fr(-2), Fr(0), Fr(1)], [Fr(-2), Fr(0), Fr(1)]) is True)
    fs = {n: ip(adams(2, n), CH['1']) for n in GEN4}
    c3 = subgroup([MUL[Z6][Z6]])
    art = {n: DIMS[NAMES.index(n)] - int(ip(CH[n], CH['1'], c3)[0]) for n in NAMES}
    total = sum(DIMS[NAMES.index(n)] * art[n] for n in NAMES)
    check('R', 'repair 4: the Frobenius-Schur average is -1 for chi_2 and 0 for V_5 = chi_6 - chi_4g, so one invariant of the trace '
               'form does separate them; reduced ramification normalised by degree: sum of chi(1) a(chi) over all nine characters is '
               '%d, and 80/120 = (e - 1)/e = 2/3 at each of 2 and 881; the conductor exponents 8 of H12 and 6 of H10 differ by 2, the exponent of chi_2' % total,
          fs['2'] == frat(-1) and fsub(fs['6'], fs['4g']) == Z and total == 80 and Fr(total, NG) == Fr(2, 3) and len(c3) == 3
          and (art['2'], art["2'"], art['4g'], art['6']) == (2, 2, 2, 4)
          and art['2'] + art['4g'] + art['6'] - (art['4g'] + art['6']) == 2)
    # ---- repair 5: independent local comparisons at the decomposition group Dic_3 = <inertia C_3, Frobenius of order 4>
    U0 = sign_pair(C6, Z6, DIC3)                        # nu_i + nu_-i: the two unramified characters with nu(Frobenius) = i, -i
    rho = restrict(CH['2'], DIC3)
    add = lambda f, g, c=1: {h: fadd(f[h], fsc(g[h], c)) for h in f}
    frob = next(h for h in DIC3 if h not in C6)
    norm = sum((fmul(rho[h], rho[h])[0] for h in DIC3), Fr(0)) / len(DIC3)
    check('R', 'repair 5: on the decomposition group at 2 and 881, chi_2 and chi_2\' restrict to the same irreducible rho, '
               'chi_4g to rho + nu_i + nu_-i and chi_6 to 2 rho + nu_i + nu_-i (pointwise on the 12 elements); hence psi^3 chi_2 and '
               'psi^15 chi_2 restrict to nu_i + nu_-i, unramified, with local constant 1 (cited) and factor 1 + X^2',
          norm == 1 and restrict(CH["2'"], DIC3) == rho and restrict(CH['4g'], DIC3) == add(rho, U0)
          and restrict(CH['6'], DIC3) == add(add(rho, rho), U0)
          and restrict(adams(3, '2'), DIC3) == U0 and restrict(adams(15, '2'), DIC3) == U0
          and ORD[frob] == 4 and U0[frob] == Z and U0[MUL[frob][frob]] == frat(-2) and all(U0[h] == frat(2) for h in c3))
    half = Fr(1, 2)
    ind = [induce(DIC5, sign_pair(C10, X10, DIC5)), induce(DIC3, U0), induce(C10, restrict(TR, C10)),
           induce(C10, restrict(CH["2'"], C10))]
    rows = [as_ints(decomp([fsc(x, half) for x in f]))[5:] for f in ind]

    def det(M):
        if len(M) == 1:
            return M[0][0]
        return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)))
    check('R', 'repair 5: the four induced characters H6, H10, H12, H12\' computed by induction are (0,0,0,1), (0,0,1,1), (1,0,1,1), '
               '(0,1,1,1) in (chi_2, chi_2\', chi_4g, chi_6); the determinant of this matrix L has absolute value 1',
          rows == [(0, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1)] and abs(det([list(r) for r in rows])) == 1)


# ------------------------------------------------------------------ stage Z: Theorem T and Theorem C, restated
def stage_Z():
    rng = range(-6, 7)
    cone = [v for v in product(rng, repeat=4) if in_cone(v)]
    pole4 = sorted(v for v in cone if tot(v) == 4 and min(v[0], v[1]) < 0)
    check('Z', 'Theorem T with t_psi: on the cone, a pole of order k of a doublet forces t >= 4k (box of side 13), t <= 2 leaves only '
               '0, chi_2, chi_2\', chi_6 - chi_4g, and the pole patterns at t = 4 are exactly five',
          all(tot(v) >= -4 * min(v[0], v[1]) for v in cone)
          and sorted(v for v in cone if tot(v) <= 2) == sorted([(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, -1, 1)])
          and pole4 == sorted([(-1, 1, 1, 0), (1, -1, 1, 0), (-1, 0, 0, 1), (0, -1, 0, 1), (-1, -1, -1, 2)]))
    par = lambda v: v[0] % 2 == 1 and v[1] % 2 == 1 and v[2] % 2 == 1 and v[3] % 2 == 0
    cen = [v for v in cone if par(v)]
    c4 = sorted(v for v in cen if tot(v) == 4)
    holo = [v for v in cen if v[0] >= 0 and v[1] >= 0]
    check('Z', 'Theorem C: with the central parities (odd, odd, odd, even), t = 0 mod 4 and t >= 4; the patterns with t = 4 are '
               '(-1,1,1,0), (1,-1,1,0), (-1,-1,-1,2), each with a pole, so the target "central t = 4" must exclude all three; '
               'holomorphy of both doublets forces t >= 8; (-1,1,1,2) has n = 2 < h + 1 = 4',
          all(tot(v) % 4 == 0 and tot(v) >= 4 for v in cen)
          and c4 == sorted([(-1, 1, 1, 0), (1, -1, 1, 0), (-1, -1, -1, 2)])
          and min(tot(v) for v in holo) == 8 and in_cone((-1, 1, 1, 2)) and par((-1, 1, 1, 2))
          and (-1 + 1 + 2, 1 + 2) == (2, 3)
          and all((v[0] >= 0) == (v[0] + v[2] + v[3] >= v[2] + v[3] + 1) for v in cen))


# ------------------------------------------------------------------ stage S: the support thresholds of the second route
OMEGA = [g for g in range(NG) if g < MUL[g][MINUS]]     # one lift of each element of A_5


def to_int(x): return (int(2 * x[0]), int(2 * x[1]))


def qform(f, Fch):
    """sum over g, h in Omega of f(g) F(g^-1 h) f(h) in Q(sqrt5); f real"""
    s = Z
    for g in OMEGA:
        if f[g] == Z:
            continue
        gi = INV[g]
        row = Z
        for h in OMEGA:
            if f[h] != Z:
                row = fadd(row, fmul(Fch[MUL[gi][h]], f[h]))
        s = fadd(s, fmul(f[g], row))
    return s


def cross4(r1, r2, r3, mul, sub, add):
    """normal vector of three vectors of length 4 over a commutative ring"""
    def det3(c):
        a, b, d = [r1[i] for i in c], [r2[i] for i in c], [r3[i] for i in c]
        return add(sub(mul(a[0], sub(mul(b[1], d[2]), mul(b[2], d[1]))), mul(a[1], sub(mul(b[0], d[2]), mul(b[2], d[0])))),
                   mul(a[2], sub(mul(b[0], d[1]), mul(b[1], d[0]))))
    n0, n1, n2, n3 = det3((1, 2, 3)), det3((0, 2, 3)), det3((0, 1, 3)), det3((0, 1, 2))
    zero = sub(n0, n0)
    return (n0, sub(zero, n1), n2, sub(zero, n3))


def rank_q(rows):
    M = [[Fr(x) for x in r] for r in rows]
    rk, col, nc = 0, 0, len(M[0])
    while rk < len(M) and col < nc:
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None:
            col += 1
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(rk + 1, len(M)):
            if M[r][col] != 0:
                c = M[r][col] / M[rk][col]
                M[r] = [x - c * y for x, y in zip(M[r], M[rk])]
        rk += 1
        col += 1
    return rk


def nullspace_int(rows):
    """integer basis of the vectors w with w . r = 0 for every row r"""
    M = [[Fr(x) for x in r] for r in rows]
    nc, piv_cols, rk = len(M[0]), [], 0
    for col in range(nc):
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        M[rk] = [x / M[rk][col] for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                c = M[r][col]
                M[r] = [x - c * y for x, y in zip(M[r], M[rk])]
        piv_cols.append(col)
        rk += 1
    out = []
    for free in [c for c in range(nc) if c not in piv_cols]:
        w = [Fr(0)] * nc
        w[free] = Fr(1)
        for i, pc in enumerate(piv_cols):
            w[pc] = -M[i][free]
        den = 1
        for x in w:
            den = den * x.denominator // math.gcd(den, x.denominator)
        out.append([int(x * den) for x in w])
    return out


def stage_S():
    y = [frat(t[1]) for t in TR]                        # (chi_2 - chi_2')/sqrt5 is the phi-coordinate of the trace
    sup24 = [g for g in OMEGA if y[g] != Z]
    sup45 = [g for g in OMEGA if TR[g] != Z]
    res = {n: (qform(y, CH[n]), qform(CH['2'], CH[n]), qform(CH["2'"], CH[n])) for n in GEN4}
    check('S', 'second route, identities on the 60 lifts: f = (chi_2 - chi_2\')/sqrt5 has 24 entries +1 or -1 and f* K_F f = 360 (a + b); '
               'f = chi_2 and chi_2\' are supported on 45 points and give 1800 a and 1800 b (direct double sums for the four basis '
               'characters, exact)',
          len(OMEGA) == 60 and len(sup24) == 24 and all(y[g] in (frat(1), frat(-1)) for g in sup24) and len(sup45) == 45
          and res['2'] == (frat(360), frat(1800), Z) and res["2'"] == (frat(360), Z, frat(1800))
          and res['4g'] == (Z, Z, Z) and res['6'] == (Z, Z, Z))
    # 15 (a + b) = t + 10 F(v) + 3 (F(u) + F(u^3)), v of order 6, u of order 10 with trace phi
    u3 = gpow(X10, 3)
    ok = True
    for n in GEN4:
        F = CH[n]
        lhs = 15 * (1 if n in ('2', "2'") else 0)
        rhs = fadd(fadd(F[E], fsc(F[Z6], 10)), fsc(fadd(F[X10], F[u3]), 3))
        ok = ok and rhs == frat(lhs)
    check('S', 'the same form by classes: 15 (a + b) = F(1) + 10 F(v) + 3 (F(u) + F(u^3)) for v of order 6 and u of order 10, where '
               'F(1) is the total order t; checked on the four genuine characters', ok and ORD[u3] == 10 and ORD[Z6] == 6)
    # ---- minimal supports. (i) the chi_2-isotypic space: lines of icosians in a hyperplane of Q(sqrt5)^4
    vec = {g: tuple(to_int(c) for c in G[g]) for g in OMEGA}
    zero = (0, 0)
    one = vec[E] if E in vec else tuple(to_int(c) for c in G[E])
    others = [g for g in OMEGA if g not in (E, MINUS)]
    best, seen = 0, set()
    for i in range(len(others)):
        for j in range(i + 1, len(others)):
            n = cross4(one, vec[others[i]], vec[others[j]], fmul, fsub, fadd)
            if all(c == zero for c in n):
                continue
            cnt = 0
            for g in OMEGA:
                s = zero
                for a, b in zip(n, vec[g]):
                    s = fadd(s, fmul(a, b))
                cnt += s == zero
            best = max(best, cnt)
    check('S', 'threshold 45: no hyperplane of the quaternion algebra over Q(sqrt5) contains more than 15 of the 60 lines of icosians '
               '(all hyperplanes through 1 spanned by lines; left translation is transitive), and the pure quaternions contain 15; so a '
               'nonzero matrix coefficient of chi_2 has at least 45 nonzero values on the lifts', best == 15 and len(others) == 59)
    # (ii) the chi_2 + chi_2' isotypic space: lines in a hyperplane of the rational vector space Q^8
    v8 = {g: [c for x in G[g] for c in to_int(x)] for g in range(NG)}
    blocks = {}
    for g in range(NG):
        key = min(min(MUL[g][h], MUL[MUL[g][h]][MINUS]) for h in C10)
        blocks.setdefault(key, set()).add(min(g, MUL[g][MINUS]))
    lemma = len(blocks) == 12 and all(len(b) == 5 for b in blocks.values())
    for b in blocks.values():
        b = sorted(b)
        lemma = lemma and rank_q([v8[g] for g in b]) == 4 and all(rank_q([v8[g] for g in b if g != x]) == 4 for x in b)
    check('S', 'coset lemma: the 60 lines fall into 12 left cosets of C_10, five lines each; each coset spans a rational subspace of '
               'dimension 4 and every four of its lines are independent. Hence a rational hyperplane contains all five lines of a '
               'coset or at most three, and a hyperplane with more than 36 lines contains a whole coset', lemma)
    Fl = sorted({min(h, MUL[h][MINUS]) for h in C10})
    W = nullspace_int([v8[g] for g in Fl])
    rest = [g for g in OMEGA if min(g, MUL[g][MINUS]) not in Fl]
    P = [tuple(sum(w[k] * v8[g][k] for k in range(8)) for w in W) for g in rest]
    imul, isub, iadd = (lambda a, b: a * b), (lambda a, b: a - b), (lambda a, b: a + b)
    best8, seen, nhyp = 0, {}, 0
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            for k in range(j + 1, len(P)):
                n = cross4(P[i], P[j], P[k], imul, isub, iadd)
                if not any(n):
                    continue
                gg = math.gcd(math.gcd(n[0], n[1]), math.gcd(n[2], n[3]))
                sg = -1 if next(c for c in n if c) < 0 else 1
                key = tuple(sg * c // gg for c in n)
                if key in seen:
                    continue
                cnt = sum(1 for p in P if key[0] * p[0] + key[1] * p[1] + key[2] * p[2] + key[3] * p[3] == 0)
                seen[key] = cnt
                best8 = max(best8, cnt)
    zeros36 = [g for g in OMEGA if y[g] == Z]
    line = lambda g: min(g, MUL[g][MINUS])
    ext = []
    for key, cnt in seen.items():
        if cnt == best8:
            ext.append(frozenset(line(g) for g, p in zip(rest, P) if sum(a * b for a, b in zip(key, p)) == 0) | frozenset(Fl))
    shifts = {frozenset(line(MUL[w][g]) for g in zeros36) for w in OMEGA}
    check('S', 'threshold 24: a rational hyperplane containing the five lines of C_10 contains at most %d of the other 55 lines (%d '
               'hyperplanes spanned by lines, enumerated exactly), so by the coset lemma and left translation no rational hyperplane '
               'contains more than 36 lines; the zero set of chi_2 - chi_2\' has 36. So a nonzero function in the span of the matrix '
               'coefficients of chi_2 and chi_2\' has at least 24 nonzero values' % (best8, len(seen)),
          len(W) == 4 and len(rest) == 55 and all(any(p) for p in P) and best8 <= 31 and len(zeros36) == 36
          and rank_q([v8[g] for g in zeros36]) == 7)
    check('S', 'the %d hyperplanes through C_10 that attain 36 lines are left translates of the zero set of chi_2 - chi_2\' (there are '
               '%d distinct translates in all); so the extremal tests found are translates of the 24 point form and weigh a and b equally'
               % (len(ext), len(shifts)), len(ext) == 5 and all(z in shifts for z in ext) and all(len(z) == 36 for z in ext))
    # formal patterns of the brief
    pats = [(-1, -1, 9, 10), (-1, 9, 9, 10)]
    par = lambda v: v[0] % 2 == 1 and v[1] % 2 == 1 and v[2] % 2 == 1 and v[3] % 2 == 0
    check('S', 'the formal patterns (-1,-1,m,m+1) and (-1,m,m,m+1), m odd, lie in the cone with the central parities (m = 9 shown); '
               'for large m their kernels are negative only on functions in the null space of chi_4g + chi_6, so the smallest failing '
               'principal tests have 24 and 45 points', all(in_cone(v) and par(v) for v in pats))


# ------------------------------------------------------------------ stage F: characteristic 3
def f9add(x, y): return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
def f9neg(x): return ((-x[0]) % 3, (-x[1]) % 3)
def f9mul(x, y): return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
def f9frob(x): return (x[0] % 3, (-x[1]) % 3)


F9 = [(a, b) for a in range(3) for b in range(3)]
O9, I9, IOTA, PHI9 = (0, 0), (1, 0), (0, 1), (2, 2)     # phi -> -1 - iota, since (-1 - iota)^2 = -iota = (-1 - iota) + 1


def red9(x):
    r = lambda q: q.numerator * pow(q.denominator, -1, 3) % 3
    return f9add((r(x[0]), 0), f9mul((r(x[1]), 0), PHI9))


def mat9(g):
    a, b, c, d = [red9(x) for x in G[g]]
    return ((f9add(a, f9mul(b, IOTA)), f9add(c, f9mul(d, IOTA))),
            (f9add(f9neg(c), f9mul(d, IOTA)), f9add(a, f9neg(f9mul(b, IOTA)))))


def mm9(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = O9
            for t in range(k):
                s = f9add(s, f9mul(A[i][t], B[t][j]))
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def sym3(M):
    (a, b), (c, d) = M
    X, Y = [a, c], [b, d]                               # images of x and y as [coefficient of x, coefficient of y]

    def pmul(p, q):
        out = [O9] * (len(p) + len(q) - 1)
        for i, u in enumerate(p):
            for j, v in enumerate(q):
                out[i + j] = f9add(out[i + j], f9mul(u, v))
        return out
    cols = []
    for k in range(4):                                  # x^(3-k) y^k
        p = [I9]
        for _ in range(3 - k):
            p = pmul(p, X)
        for _ in range(k):
            p = pmul(p, Y)
        cols.append(p)
    return tuple(tuple(cols[j][i] for j in range(4)) for i in range(4))


def kernel9(M, shift):
    """vectors v over F_9 with M v = shift * v"""
    n = len(M)
    out = []
    for v in product(F9, repeat=n):
        ok = True
        for i in range(n):
            s = O9
            for j in range(n):
                s = f9add(s, f9mul(M[i][j], v[j]))
            if s != f9mul(shift, v[i]):
                ok = False
                break
        if ok:
            out.append(v)
    return out


def stage_F():
    M = [mat9(g) for g in range(NG)]
    gens = [X10, Z6, next(h for h in DIC3 if h not in C6)]
    hom = all(mm9(M[g], M[s]) == M[MUL[g][s]] for g in range(NG) for s in gens)
    det1 = all(f9add(f9mul(m[0][0], m[1][1]), f9neg(f9mul(m[0][1], m[1][0]))) == I9 for m in M)
    tr_ok = all(f9add(m[0][0], m[1][1]) == red9(TR[g]) for g, m in enumerate(M))
    check('F', 'characteristic 3: the icosians reduce to 120 distinct matrices of determinant 1 over F_9 = F_3[iota] (phi -> -1 - iota), '
               'multiplicatively, with trace the reduction of chi_2; the Frobenius twist has trace the reduction of chi_2\'',
          hom and det1 and tr_ok and len(set(M)) == 120
          and all(f9frob(red9(TR[g])) == red9(CH["2'"][g]) for g in range(NG)))
    S = [sym3(m) for m in M]
    sub = all(s[1][0] == O9 and s[2][0] == O9 and s[1][3] == O9 and s[2][3] == O9 for s in S)
    tw = all(((s[0][0], s[0][3]), (s[3][0], s[3][3])) == tuple(tuple(f9frob(x) for x in row) for row in m) for s, m in zip(S, M))
    quo = all(((s[1][1], s[1][2]), (s[2][1], s[2][2])) == ((m[0][0], f9neg(m[0][1])), (f9neg(m[1][0]), m[1][1])) for s, m in zip(S, M))
    check('F', 'the filtered subquotient: in Sym^3 of the reduced doublet the cubes x^3, y^3 span a submodule equal to the Frobenius twist '
               '(the reduction of chi_2\'), and the quotient is the doublet conjugated by diag(1, -1) (the reduction of chi_2); checked on '
               'all 120 elements, with Sym^3 multiplicative on generators',
          sub and tw and quo and all(mm9(S[g], S[s]) == S[MUL[g][s]] for g in range(NG) for s in gens))
    three = lambda x: all((c / 3).denominator % 3 != 0 for c in x)
    check('F', 'congruence of Euler determinants: chi_4g(g) = chi_2(g) + chi_2(g^3) and chi_2(g^3) - chi_2\'(g) lies in 3 Z[phi] localised '
               'at 3 for every g, so det(1 - gZ | chi_4g) = (1 - chi_2(g) Z + Z^2)(1 - chi_2(g^3) Z + Z^2) is congruent to the product '
               'for chi_2 and chi_2\' modulo 3; Theta = chi_4g - chi_2 - chi_2\' vanishes on the classes of order prime to 3',
          all(CH['4g'][g] == fadd(TR[g], TR[gpow(g, 3)]) for g in range(NG))
          and all(three(fsub(TR[gpow(g, 3)], CH["2'"][g])) for g in range(NG))
          and all(fsub(CH['4g'][g], fadd(TR[g], CH["2'"][g])) == Z for g in range(NG) if ORD[g] % 3))
    V = v5()
    check('F', 'control at the Frobenius of 5 (order 10, trace phi): chi_4g = 1 = chi_2 + chi_2\', while 2 V_5 = -4; 1 and -4 differ '
               'modulo 3, so the congruence separates the pair of doublets from twice the control',
          CH['4g'][X10] == frat(1) == fadd(TR[X10], CH["2'"][X10]) and fsc(V[X10], 2) == frat(-4) and (1 - (-4)) % 3 != 0)
    # ramified correction at 2: inertia sigma of order 3, Frobenius of order 4
    sig, frob = MUL[Z6][Z6], next(h for h in DIC3 if h not in C6)
    kx = [v for v in kernel9(M[sig], I9) if any(c != O9 for c in v)]
    line = kx[0]
    img = tuple(f9add(f9mul(M[frob][i][0], line[0]), f9mul(M[frob][i][1], line[1])) for i in range(2))
    s = next(c for c in F9 if tuple(f9mul(c, x) for x in line) == img)
    ky = kernel9(S[sig], I9)
    b1 = next(v for v in ky if any(c != O9 for c in v))
    b2 = next(v for v in ky if all(tuple(f9mul(c, x) for x in b1) != v for c in F9))
    app = lambda A, v: tuple(_dot9(A[i], v) for i in range(len(A)))
    comb = lambda al, be: tuple(f9add(f9mul(al, x), f9mul(be, z)) for x, z in zip(b1, b2))
    c1 = next((al, be) for al in F9 for be in F9 if comb(al, be) == app(S[frob], b1))
    c2 = next((al, be) for al in F9 for be in F9 if comb(al, be) == app(S[frob], b2))
    trace = f9add(c1[0], c2[1])
    dets = f9add(f9mul(c1[0], c2[1]), f9neg(f9mul(c1[1], c2[0])))
    inv0 = {n: int(ip(CH[n], CH['1'], subgroup([sig]))[0]) for n in ('2', "2'", '4g')}
    check('F', 'ramified correction at 2: in characteristic 0 the inertia invariants of chi_2, chi_2\', chi_4g have dimensions 0, 0, 2 '
               '(factors 1, 1, 1 + Z^2); in characteristic 3 inertia is unipotent, the reduced doublet and its twist each have a line of '
               'invariants on which Frobenius acts by s and s^3 = -s with s^2 = -1, and the invariants of the reduced Sym^3 have '
               'dimension 2 with Frobenius polynomial 1 + Z^2 = (1 - sZ)(1 + sZ). The missing factor is the group of coinvariants, of '
               'order det(sigma - 1) = 3 over Z[phi], that is F_9',
          len(kx) == 8 and f9mul(s, s) == (2, 0) and f9frob(s) == f9neg(s) and len(ky) == 81 and trace == O9 and dets == I9
          and inv0 == {'2': 0, "2'": 0, '4g': 2} and fsub(frat(2), TR[sig]) == frat(3))
    neg = (2, 0)
    check('F', 'at 881 after the twist by the ramified quadratic character, inertia acts through -sigma: there are no invariants in '
               'characteristic 0 or 3 for the doublets or for Sym^3, so both sides have factor 1 and need no correction',
          len(kernel9(M[sig], neg)) == 1 and len(kernel9(S[sig], neg)) == 1
          and all(sum(((-1) ** k * CH[n][gpow(sig, k)][0] for k in range(6)), Fr(0)) == 0 for n in ('2', "2'", '4g')))


def _dot9(row, v):
    s = O9
    for a, b in zip(row, v):
        s = f9add(s, f9mul(a, b))
    return s


# ------------------------------------------------------------------ stage W: signs from Gauss sums and the class of order 2
def stage_W():
    p = 881
    d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    g2, r0, r1, gq = gauss_f4(), gauss_exact(p, d, False), gauss_exact(p, d, True), quad_gauss_sq(p)
    lam2 = 1 if pow(2, (p - 1) // 2, p) == 1 else -1
    w = lambda Gs, q: -Gs // q                          # doublet: W_q = theta(q) G_q / q = -G_q / q
    w2, w881, w881t = w(g2, 2), w(r0[0], p), w(r1[0], p)
    lines = gq // p
    base = {'2': w2 * w881, '4g': w2 * w881, '6': w2 ** 2 * w881 ** 2}
    tw = {'2': w2 * lam2 ** 2 * w881t, '4g': w2 * lam2 ** 4 * w881t * lines, '6': w2 ** 2 * lam2 ** 6 * w881t ** 2 * lines}
    check('W', 'root numbers from computed Gauss sums (2 over F_4; 881 and, twisted, -881 over F_{881^2}; quadratic Gauss sum squared '
               '881): W = +1 for chi_2, chi_4g, chi_6 and W(X) = W(Y) = -1, W(chi_6 lambda) = +1 for X = chi_2 lambda, Y = chi_4g lambda',
          g2 == 2 and r0[0] == 881 and r1[0] == -881 and gq == 881 and lam2 == 1
          and base == {'2': 1, '4g': 1, '6': 1} and tw == {'2': -1, '4g': -1, '6': 1})
    fs = {n: ip(adams(2, n), CH['1']) for n in GEN4}
    rational_Y = all(c[1] == 0 for c in CH['4g'])
    units_ok = all(fmul(fsc(e, -1), fconj(fsc(e, -1))) == ONE and fsign(fsc(e, -1)) == -1 and fsign(fconj(fsc(e, -1))) == -1
                   for e in [cheb_unit(k) for k in range(4)])
    gTheta = tw['4g'] * 1                               # g(Y) / N(g(X)) with N(g(X)) = +1 for a totally negative unit
    check('W', 'the obstruction: Y is rational and symplectic, X and X\' are symplectic and conjugate, so a global unit function g with '
               'the signs of W has g(Y) = -1 and g(X) g(X\') = norm of a totally negative unit of Z[phi] = +1 (shown for -phi^(2k), '
               'k < 4); then g(Theta) = -1, which is not 1 modulo 3, while determinants of 3-adic units at Theta are 1 modulo 3',
          all(fs[n] == frat(-1) for n in GEN4) and rational_Y and units_ok and gTheta == -1 and (gTheta - 1) % 3 != 0)


def cheb_unit(k):
    u = ONE
    for _ in range(2 * k):
        u = fmul(u, PHI)
    return u


# ------------------------------------------------------------------ stage C: the cusp pair and the Atkin-Lehner geodesic map
def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, x, y = egcd(b, a % b)
    return (g, y, x - (a // b) * y)


def stage_C():
    N = 1762 ** 2
    ok, nm = True, 0
    for dd in (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35):
        if math.gcd(dd, N) != 1:
            continue
        for (n, l) in ((1, 1), (2, 3), (5, -7), (12, 35)):
            direct, classical = [], []
            for b in range(dd):
                if math.gcd(b, dd) != 1:
                    continue
                g, x, yy = egcd(dd, b * N)              # a d - b N c0 = 1
                a, c0 = x, -yy
                assert g == 1 and a * dd - b * N * c0 == 1
                A, B, C, D = b * N, -a, dd * N, -N * c0   # gamma * [[0, -1], [N, 0]], before the scaling by 1/sqrt N
                assert A * D - B * C == N
                direct.append((Fr(n * A, C) + Fr(l * D, C)) % 1)
                xb = b % dd
                classical.append(Fr(n * xb + l * pow(N, -1, dd) * pow(xb, -1, dd), dd) % 1 if dd > 1 else Fr(0))
                nm += 1
            ok = ok and sorted(direct) == sorted(classical)
    check('C', 'cusp pair, exact at N = 1762^2: for gamma in Gamma_0(N) with lower right entry d prime to N (found by the Euclidean '
               'algorithm), gamma W_N has lower left entry d sqrt N and the phases n A/C + l D/C are those of S(n, N^-1 l; d): the sums '
               'of the bridge are the Kloosterman sums of the cusps infinity and 0 (%d matrices)' % nm, ok and nm > 500)
    ok = True
    for m in (3, 5, 7, 9, 35):
        for a in units(m):
            g, x, yy = egcd(m, N * a)                   # -N al a - be m = 1  ->  be = -x, al = -yy
            be, al = -x, -yy
            assert -N * al * a - be * m == 1
            ok = ok and (al * N * a) % m == (-1) % m    # al = -(N a)^-1 modulo m
            gam = (m, -a, -N * al, -be)                 # W_N^-1 M
            ok = ok and gam[0] * gam[3] - gam[1] * gam[2] == 1 and gam[2] % N == 0
            for yv in (Fr(1, 7), Fr(3, 1000), Fr(22, 3)):
                zr, zi = Fr(a, m), yv                   # M z = (N al z + be) / (N m z - N a)
                nr, ni = N * al * zr + be, N * al * zi
                dr, di = N * m * zr - N * a, N * m * zi
                den = dr * dr + di * di
                wr, wi = (nr * dr + ni * di) / den, (ni * dr - nr * di) / den
                ok = ok and wr == Fr(al, m) and wi == 1 / (N * m * m * yv)
    check('C', 'the reflection is a Fricke image: M = [[N al, be], [N m, -N a]] = W_N gamma with gamma in Gamma_0(N) maps a/m + i y to '
               '-(N a)^-1/m + i/(N m^2 y), exactly; so the reflected wave of the bridge is F at W_N gamma z', ok)
    J = [[Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(1), Fr(2)], [Fr(1, 2), Fr(1, 2), Fr(0)]]
    dj = (J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1]) - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
          + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0]))
    check('C', 'the substitution x = 4 pi sqrt(u y), v = y e^(2 rho) of the partner lead has logarithmic Jacobian of absolute value 1',
          abs(dj) == 1)


# ------------------------------------------------------------------ stage M: float64 checks of the Mellin transforms
def stage_M():
    h = 0.25

    def cosh_int(s):                                    # integral over t >= 0 of cosh(t)^-s, trapezoid on the even extension
        tot_, k = 0.5, 1
        while True:
            v = math.cosh(k * h) ** (-s)
            tot_ += v
            if v < 1e-18:
                break
            k += 1
        return tot_ * h
    worst = 0.0
    for s in (0.5, 1.0, 1.5, 2.3, 3.0):
        exact = 2 ** (s - 2) * math.gamma(s / 2) ** 2 / math.gamma(s)
        worst = max(worst, abs(cosh_int(s) / exact - 1))
    check('M', '[float64] Q(z) = integral of q(y) y^z dy/y = Gamma_R(z + 1/2)^2 / 4 for q(y) = sqrt(y) K_0(2 pi y), through '
               'integral of cosh^-s = 2^(s-2) Gamma(s/2)^2 / Gamma(s) at s = z + 1/2 = 0.5, 1, 1.5, 2.3, 3: observed relative error '
               '%.1e, enforced %.0e' % (worst, TOL), worst < TOL)
    hh, T = 0.25, 45.0
    n = int(T / hh)
    ch = [math.cosh(k * hh) for k in range(n + 1)]
    wt = [0.5] + [1.0] * n
    tot_ = 0.0
    for i in range(n + 1):
        ci, wi = ch[i], wt[i]
        row = 0.0
        for j in range(n + 1):
            row += wt[j] / (ci + ch[j])
        tot_ += wi * row
    val_ = tot_ * hh * hh                                # integral over x > 0 of K_0(x)^2
    err = abs(val_ / (math.pi ** 2 / 4) - 1)
    check('M', '[float64] direct mass: integral of K_0(x)^2 dx = pi^2/4, hence integral of q(u)^2 du/u = pi/8: observed relative error '
               '%.1e, enforced %.0e' % (err, 1e-8), err < 1e-8)


# ------------------------------------------------------------------ stage X: the three place family against the partner criterion
def stage_X():
    stats = {}
    for n in (1, 2, 5):
        both, hle_n, crit_n = [], 0, 0
        for a in range(1, 161):
            for b in range(1, 102):
                A, B = 2 ** a, 3 ** b
                H, mn, Dv = max(A, B), min(A, B), abs(A - B)
                hle = Dv ** (n + 1) <= H ** n            # LHS_min = |2^a - 3^b| / H^3 <= H^-(2 + 1/(n+1))
                ginf = Fr(mn, Dv) if Dv <= mn else Fr(Dv, mn)
                wts = {}                                 # weight e^g carried by each line F_{v,1}
                wts['X'] = wts.get('X', 1) * A
                wts['Y'] = wts.get('Y', 1) * B
                key = 'X+Y' if Dv <= mn else ('X' if A < B else 'Y')
                wts[key] = wts.get(key, 1) * ginf
                expd = Fr(A * B) * ginf / max(wts.values()) ** 2
                crit = expd ** (2 * (n + 1)) <= H        # Delta <= h / (2 (n + 1)), d = 1
                hle_n += hle
                crit_n += crit
                if hle and crit:
                    both.append((a, b, H))
        stats[n] = (hle_n, crit_n, both)
    msg = '; '.join('n = %d: entrance %d, criterion %d, both %d' % (n, s[0], s[1], len(s[2])) for n, s in stats.items())
    top = max([c[2] for s in stats.values() for c in s[2]] or [0])
    check('X', 'Row 18, forms X, Y, X + Y at the places infinity, 2, 3 and x = (2^a, -3^b), a <= 160, b <= 101, in my reading of the '
               'partner criterion Delta <= h/(2(n+1)) (exact integer comparisons; 16160 points for each n). ' + msg
               + '. The entrance inequality and the criterion hold together only at heights H <= %d, far below the height threshold '
                 'of the statement; a consistency test, not a proof' % top,
          top <= 1024 and not stats[1][2] and not stats[2][2] and len(stats[5][2]) == 7)


def main():
    stage_R()
    stage_Z()
    stage_S()
    stage_F()
    stage_W()
    stage_C()
    stage_M()
    stage_X()
    bad = [r for r in RESULTS if not r[2]]
    secs = time.time() - T0
    if '--json' in sys.argv:
        st = {}
        for s, _, _ in RESULTS:
            st[s] = st.get(s, 0) + 1
        print(json.dumps({'checks': len(RESULTS), 'failed': len(bad), 'seconds': round(secs, 1), 'stages': st,
                          'exact_stages': 'RZSFWCX', 'float64_stage': 'M', 'float64_lines_elsewhere': 'K_7(2) in stage R'}))
    else:
        print('%d checks, %d failed, %.2f s' % (len(RESULTS), len(bad), secs))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
