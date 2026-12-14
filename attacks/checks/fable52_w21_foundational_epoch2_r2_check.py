#!/usr/bin/env python3
"""Verifier for attacks/wave-21/fable52_w21_foundational_epoch2_r2.md (foundational seat, epoch 2, round 2).

Standard library only, exact arithmetic, well below 5 seconds.  Stages:
  G  genus 2: Igusa-Clebsch invariants by transvectants, the discriminant-5 Humbert equation
     (proved here on the whole Mestre-Poncelet family by a grid identity), the even sextic,
     its Frobenius fields and the F_4-trace invariant of the 2-torsion;
  H  5-adic height on E_t (Mazur-Stein-Tate normalisation): the constant s = E_2/12 by two
     routes, quadratic scaling, the isogeny identity with E_t/<P>, the bound 5*h in Z_5;
  K  carries: Kummer's theorem, the entropy bounds, the cocycle identity, Fermat quotients,
     and the failure of all of them in F_p[t];
  Z  adversarial mutations (each must be rejected).
Usage: python3 -B fable52_w21_foundational_epoch2_r2_check.py [--json]
"""
import json
import sys
import time
from fractions import Fraction as Fr
from math import comb, factorial, gcd, isqrt, log, log2

T0 = time.time()
CHECKS = []          # (stage, name, ok)
NOTES = {}


def check(stage, name, ok):
    CHECKS.append((stage, name, bool(ok)))
    return bool(ok)


def sqrt_fr(q):
    """Exact square root of a rational, or None."""
    q = Fr(q)
    if q < 0:
        return None
    a, b = q.numerator, q.denominator
    ra, rb = isqrt(a), isqrt(b)
    return Fr(ra, rb) if ra * ra == a and rb * rb == b else None


def squarefree_part(n):
    n = abs(int(n))
    out, p = 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e % 2:
            out *= p
        p += 1
    return out * n


def prime_factors(n):
    n = abs(int(n))
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


# ============================================================================= stage G: genus 2
def fmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def dform(c, ax, ay):
    """d^ax/dx^ax d^ay/dy^ay of the binary form sum c[i] x^(n-i) y^i."""
    n = len(c) - 1
    res = [Fr(0)] * (n - ax - ay + 1)
    for i, v in enumerate(c):
        ex, ey = n - i, i
        if ex >= ax and ey >= ay:
            res[ey - ay] += v * (factorial(ex) // factorial(ex - ax)) * (factorial(ey) // factorial(ey - ay))
    return res


def transvectant(f, g, k):
    m, n = len(f) - 1, len(g) - 1
    tot = [Fr(0)] * (m + n - 2 * k + 1)
    for j in range(k + 1):
        t = fmul(dform(f, k - j, j), dform(g, j, k - j))
        s = (-1) ** j * comb(k, j)
        tot = [a + s * b for a, b in zip(tot, t)]
    c = Fr(factorial(m - k) * factorial(n - k), factorial(m) * factorial(n))
    return [c * v for v in tot]


def igusa_clebsch(flow):
    """(I2, I4, I6, I10) of the sextic with coefficients low -> high (pad a quintic with a 0)."""
    f = [Fr(v) for v in reversed(flow)]
    A = transvectant(f, f, 6)[0]
    i = transvectant(f, f, 4)
    De = transvectant(i, i, 2)
    B = transvectant(i, i, 4)[0]
    C = transvectant(i, De, 4)[0]
    y1 = transvectant(f, i, 4)
    y2 = transvectant(i, y1, 2)
    y3 = transvectant(i, y2, 2)
    D = transvectant(y3, y1, 2)[0]
    I2 = -120 * A
    I4 = -720 * A * A + 6750 * B
    I6 = 8640 * A ** 3 - 108000 * A * B + 202500 * C
    I10 = -62208 * A ** 5 + 972000 * A ** 3 * B + 1620000 * A * A * C - 3037500 * A * B * B - 6075000 * B * C - 4556250 * D
    return I2, I4, I6, I10


def ic_roots(a0, r):
    """Igusa-Clebsch invariants from the roots (classical symmetric-function definitions)."""
    def d(i, j):
        return (r[i] - r[j]) ** 2
    idx = range(6)
    I2 = I4 = I6 = 0
    seen = set()
    for a in idx:
        for b in idx:
            for c in idx:
                if len({a, b, c}) < 3 or not a < b < c:
                    continue
                rest = [x for x in idx if x not in (a, b, c)]
                key = frozenset([frozenset((a, b, c)), frozenset(rest)])
                if key in seen:
                    continue
                seen.add(key)
                u, v, w = rest
                I4 += d(a, b) * d(b, c) * d(c, a) * d(u, v) * d(v, w) * d(w, u)
                for perm in ((u, v, w), (u, w, v), (v, u, w), (v, w, u), (w, u, v), (w, v, u)):
                    I6 += d(a, b) * d(b, c) * d(c, a) * d(u, v) * d(v, w) * d(w, u) * d(a, perm[0]) * d(b, perm[1]) * d(c, perm[2])
    for a in range(1, 6):
        rest = [x for x in idx if x not in (0, a)]
        b = rest[0]
        for c in rest[1:]:
            e, g = [x for x in rest if x not in (b, c)]
            I2 += d(0, a) * d(b, c) * d(e, g)
    I10 = 1
    for a in idx:
        for b in idx:
            if a < b:
                I10 *= d(a, b)
    return a0 ** 2 * I2, a0 ** 4 * I4, a0 ** 6 * I6, a0 ** 10 * I10


def ek_m(I2, w, I6):
    """m = h L^3 of the discriminant-5 parametrisation, as a polynomial in I2, w = sqrt(I4), I6."""
    L = (I2 - 8 * w) / 6
    return I6 / 36 - w ** 3 / 12 - w * w * L / 18


def ek_defect(I2, w, I6, I10):
    """Vanishes iff (I2 : w^2 : I6 : I10) lies on the surface S: I10 L = 4 m^2, L = (I2 - 8w)/6."""
    return I10 * (I2 - 8 * w) / 6 - 4 * ek_m(I2, w, I6) ** 2


def ek_PQ(I2, I4, I6, I10):
    """ek_defect = P + Q w after reducing with w^2 = I4 (so w = -P/Q when the point is on S)."""
    # m = c0 + c1 w with w^2 = I4:  m = I6/36 - w I4/12 - I4 (I2 - 8w)/108
    c0 = I6 / 36 - I4 * I2 / 108
    c1 = -I4 / 12 + 8 * I4 / 108
    P = I10 * I2 / 6 - 4 * (c0 * c0 + c1 * c1 * I4)
    Q = -8 * I10 / 6 - 8 * c0 * c1
    return P, Q


def on_S(I2, I4, I6, I10):
    w = sqrt_fr(I4)
    if w is None:
        return None
    for sg in (1, -1):
        if I2 - 8 * sg * w != 0 and ek_defect(I2, sg * w, I6, I10) == 0:
            L = (I2 - 8 * sg * w) / 6
            return (sg * w / (3 * L), ek_m(I2, sg * w, I6) / L ** 3, L)
    return None


def mestre(t, a):
    """Mestre-Poncelet quintic x^2 (x-t)^2 (X_t(x) - a) of round 1, low -> high, padded to a sextic."""
    return [t ** 4, t ** 3 * (t - 3), -t * t * (3 * t - 3 + a), t ** 3 + 3 * t * t - t + 2 * a * t, -(2 * t + a), 1, 0]


FEVEN = [29, 90, 61, -30, -26, 0, 1]          # y^2 = x^6 - 26x^4 - 30x^3 + 61x^2 + 90x + 29
GQUINT = [158628630418369373300, 75416804602228817, 13967336447828, 1267887766, 56656, 1]   # resolvent quintic, round 1
A5_TYPES = {(1, 5): 5, (3, 3): 3, (1, 1, 2, 2): 2, (1, 1, 1, 1, 1, 1): 1}


def lagrange_basis(nodes, x):
    out = []
    for i, xi in enumerate(nodes):
        v = Fr(1)
        for j, xj in enumerate(nodes):
            if j != i:
                v *= Fr(x - xj, xi - xj)
        out.append(v)
    return out


def newton_derivative(vals):
    """p'(x0) for the polynomial of degree < len(vals) with p(x0 + k) = vals[k]."""
    d, tot, k = list(vals), Fr(0), 0
    while len(d) > 1:
        d = [d[i + 1] - d[i] for i in range(len(d) - 1)]
        k += 1
        tot += Fr((-1) ** (k + 1), k) * d[0]
    return tot


# ----- arithmetic mod p
def ev(f, x, p):
    v = 0
    for c in reversed(f):
        v = (v * x + c) % p
    return v


def ptrim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, b, p):
    a, b = ptrim(a, p), ptrim(b, p)
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        for i, y in enumerate(b):
            a[s + i] = (a[s + i] - c * y) % p
        a = ptrim(a, p)
    return a


def pgcd(a, b, p):
    a, b = ptrim(a, p), ptrim(b, p)
    while b:
        a, b = b, pmod(a, b, p)
    return a


def pmulmod(a, b, m, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return pmod(r, m, p)


def pdiv(a, b, p):
    a, b = ptrim(a, p), ptrim(b, p)
    inv = pow(b[-1], p - 2, p)
    q = [0] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        q[s] = c
        for i, y in enumerate(b):
            a[s + i] = (a[s + i] - c * y) % p
        a = ptrim(a, p)
    return q


def squarefree_mod(f, p):
    return f[-1] % p != 0 and len(pgcd(f, [i * c for i, c in enumerate(f)][1:], p)) == 1


def factor_type(f, p):
    """Sorted degrees of the irreducible factors of a squarefree f mod p."""
    g = ptrim(f, p)
    types, xq, d = [], [0, 1], 0
    while len(g) > 1:
        d += 1
        if 2 * d > len(g) - 1:
            types.append(len(g) - 1)
            break
        base, r, k = pmod(xq, g, p), [1], p
        while k:
            if k & 1:
                r = pmulmod(r, base, g, p)
            base = pmulmod(base, base, g, p)
            k >>= 1
        xq = r
        diff = list(xq) + [0] * (2 - len(xq))
        diff[1] -= 1
        h = pgcd(diff, g, p)
        if len(h) > 1:
            types += [d] * ((len(h) - 1) // d)
            g = pdiv(g, h, p)
            if len(g) > 1:
                xq = pmod(xq, g, p)
    return tuple(sorted(types))


def count_fp(f, p):
    n = 0
    for x in range(p):
        v = ev(f, x, p)
        n += 1 if v == 0 else (2 if pow(v, (p - 1) // 2, p) == 1 else 0)
    lc = f[-1] % p
    return n + (1 if lc == 0 else (2 if pow(lc, (p - 1) // 2, p) == 1 else 0))


def count_fp2(f, p):
    nr = 2
    while pow(nr, (p - 1) // 2, p) != p - 1:
        nr += 1
    e = (p * p - 1) // 2

    def mul(u, v):
        return ((u[0] * v[0] + nr * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def powe(u, k):
        r = (1, 0)
        while k:
            if k & 1:
                r = mul(r, u)
            u = mul(u, u)
            k >>= 1
        return r

    n = 0
    for x0 in range(p):
        for x1 in range(p):
            x, v = (x0, x1), (0, 0)
            for c in reversed(f):
                v = mul(v, x)
                v = ((v[0] + c) % p, v[1])
            n += 1 if v == (0, 0) else (2 if powe(v, e) == (1, 0) else 0)
    return n + (1 if f[-1] % p == 0 else 2)


def lpoly(f, p):
    """(a1, a2) of the L-polynomial T^4 + a1 T^3 + a2 T^2 + p a1 T + p^2 (Frobenius char. polynomial)."""
    n1, n2 = count_fp(f, p), count_fp2(f, p)
    a1 = n1 - p - 1
    return a1, (n2 - p * p - 1 + a1 * a1) // 2


def stage_G():
    # G1: the transvectant formulas against the root definitions
    r = [Fr(v) for v in (0, 1, -2, 3, 5, -7)]
    f = [Fr(2)]
    for x in r:
        f = fmul(f, [-x, Fr(1)])
    check('G', 'Igusa-Clebsch by transvectants equals the root definitions on 2(x)(x-1)(x+2)(x-3)(x-5)(x+7)', igusa_clebsch(f) == ic_roots(Fr(2), r))
    # G2: reduction P + Q w of the surface equation
    I = igusa_clebsch(FEVEN)
    w = sqrt_fr(I[1])
    P, Q = ek_PQ(*I)
    check('G', 'ek_defect = P + Q w identically (checked at w = +-sqrt(I4) of the even sextic and at a random rational point)',
          all(ek_defect(I[0], sg * w, I[2], I[3]) == P + Q * sg * w for sg in (1, -1))
          and ek_defect(Fr(7), Fr(3), Fr(11), Fr(13)) == sum(x * y for x, y in zip(ek_PQ(Fr(7), Fr(9), Fr(11), Fr(13)), (1, Fr(3)))))
    # G3: grid proof that the whole Mestre-Poncelet family lies on S
    TN, AN = list(range(1, 10)), [1, 2, 3]
    W = {}
    okq = True
    for t in TN:
        for a in AN:
            Ii = igusa_clebsch(mestre(t, a))
            Pp, Qq = ek_PQ(*Ii)
            okq &= Qq != 0
            W[(t, a)] = -Pp / Qq if Qq else Fr(0)
    check('G', 'w = -P/Q is defined on the 9 x 3 interpolation grid', okq)

    def Wpoly(t, a):
        lt, la = lagrange_basis(TN, t), lagrange_basis(AN, a)
        return sum(W[(TN[i], AN[j])] * lt[i] * la[j] for i in range(9) for j in range(3) if lt[i] and la[j])

    ok_sq, ok_ek, n_sq, n_ek = True, True, 0, 0
    cache = {}
    for t in range(-24, 25):
        lt = lagrange_basis(TN, t)
        for a in range(-6, 7):
            la = lagrange_basis(AN, a)
            wv = sum(W[(TN[i], AN[j])] * lt[i] * la[j] for i in range(9) for j in range(3))
            Ii = igusa_clebsch(mestre(t, a))
            cache[(t, a)] = (Ii, wv)
            if -8 <= t <= 8 and -2 <= a <= 2:
                ok_sq &= wv * wv == Ii[1]
                n_sq += 1
            ok_ek &= ek_defect(Ii[0], wv, Ii[2], Ii[3]) == 0
            n_ek += 1
    check('G', 'W(t,a)^2 = I4(t,a) on a 17 x 5 grid (bidegree at most (16,4): polynomial identity)', ok_sq and n_sq == 85)
    check('G', 'I10 L = 4 m^2 with w = W(t,a) on a 49 x 13 grid (bidegree at most (48,12): the whole family lies on S)', ok_ek and n_ek == 637)
    NOTES['G_grid'] = {'interpolation': '9x3', 'square': n_sq, 'surface': n_ek}
    # G4: the family has two-dimensional image: Jacobian of (t,a) -> (g,h) at (2,1)
    t0, a0 = 2, 1
    vt = [igusa_clebsch(mestre(t0 + k, a0)) for k in range(41)]
    va = [igusa_clebsch(mestre(t0, a0 + k)) for k in range(11)]
    I0 = vt[0]
    w0 = Wpoly(t0, a0)

    def gh_jac(dI2, dI4, dI6):
        dw = dI4 / (2 * w0)
        L = (I0[0] - 8 * w0) / 6
        dL = (dI2 - 8 * dw) / 6
        g = w0 / (3 * L)
        dg = (dw * L - w0 * dL) / (3 * L * L)
        m = ek_m(I0[0], w0, I0[2])
        dm = dI6 / 36 - w0 * w0 * dw / 4 - (2 * w0 * dw * L + w0 * w0 * dL) / 18
        dh = (dm * L - 3 * m * dL) / L ** 4
        return dg, dh

    jt = gh_jac(*[newton_derivative([v[i] for v in vt]) for i in (0, 1, 2)])
    ja = gh_jac(*[newton_derivative([v[i] for v in va]) for i in (0, 1, 2)])
    jac = jt[0] * ja[1] - jt[1] * ja[0]
    check('G', 'Jacobian of (t,a) -> (g,h) is nonzero at (2,1): the family covers a dense subset of S', w0 * w0 == I0[1] and jac != 0)
    NOTES['G_jacobian'] = str(jac)
    # G5: the even sextic
    pt = on_S(*I)
    check('G', 'even sextic: (I2,I4,I6,I10) = (23816, 17859076, 120391960328, 4572891418624)', I == (23816, 17859076, 120391960328, 4572891418624))
    check('G', 'even sextic: I10 = 2^12 * 33413^2 (nonzero square) and I4 = (2 * 2113)^2', I[3] == 2 ** 12 * 33413 ** 2 and I[1] == (2 * 2113) ** 2)
    check('G', 'even sextic lies on S with (g,h,L) = (-2113/14406, 33413/7^10, 9604)', pt == (Fr(-2113, 14406), Fr(33413, 7 ** 10), Fr(9604)))
    ctrl = [[1, 1, 0, 0, 0, 0, 1], [30, 90, 61, -30, -26, 0, 1], [1, -1, 0, 0, 0, 1, 0], [29, 90, 61, -30, -25, 0, 1]]
    check('G', 'controls x^6+x+1, x^5-x+1 and two one-coefficient perturbations of the even sextic are off S', all(on_S(*igusa_clebsch(c)) is None for c in ctrl))
    samples = [(-3, 1), (-3, 2), (2, 1), (2, -1), (3, 5), (-2, 3), (5, 7)]
    check('G', 'seven named family members are on S with I10 != 0', all(on_S(*igusa_clebsch(mestre(t, a))) is not None and igusa_clebsch(mestre(t, a))[3] != 0 for t, a in samples))
    # G6: Frobenius data of the even sextic
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    table = {}
    ok_rm, ok_ord, ok_d, n3 = True, True, True, 0
    for p in primes:
        if not squarefree_mod(FEVEN, p):
            continue
        a1, a2 = lpoly(FEVEN, p)
        ty = factor_type(FEVEN, p)
        order = A5_TYPES.get(ty)
        disc = a1 * a1 - 4 * a2 + 8 * p
        ok_rm &= disc == 0 or sqrt_fr(Fr(disc, 5)) is not None
        par = (a1 % 2, a2 % 2)
        ok_ord &= order is not None and par == {1: (0, 0), 2: (0, 0), 3: (0, 1), 5: (1, 1)}[order]
        nf = sum(1 for d in ty if d == 1)
        dp = None
        if squarefree_mod(GQUINT, p):
            ng = sum(1 for d in factor_type(GQUINT, p) if d == 1)
            dp = nf - ng - 1
            ok_d &= dp == (-3 if order == 3 else 0)
            n3 += order == 3
        table[p] = (a1, a2, disc, ty, order, dp)
    NOTES['G_frobenius'] = {p: str(v) for p, v in table.items()}
    check('G', 'even sextic: a1^2 - 4 a2 + 8p is 0 or 5 times a square at every good p <= 37', ok_rm and len(table) >= 9)
    check('G', 'F_4-trace rule: Frobenius order 1,2 / 3 / 5 on the six roots <=> (a1,a2) mod 2 = (0,0) / (0,1) / (1,1)', ok_ord)
    check('G', 'd(p) = N_f(p) - N_g(p) - 1 equals -3 at Frobenius order 3 and 0 otherwise (and order 3 occurs)', ok_d and n3 >= 2)

    def norm_delta(p):
        a1, a2 = table[p][0], table[p][1]
        return (a2 + 2 * p) ** 2 - 4 * p * a1 * a1

    n13, n37 = norm_delta(13), norm_delta(37)
    s13, s37 = squarefree_part(n13), squarefree_part(n37)
    check('G', 'p = 13, 37: ordinary, Frobenius fields non-Galois quartic (norms 2^4*131 and 2^4*11*41), not isomorphic',
          n13 == 16 * 131 and n37 == 16 * 11 * 41 and table[13][1] % 13 and table[37][1] % 37 and table[13][2] not in (0,) and table[37][2] != 0
          and s13 not in (1, 5) and s37 not in (1, 5) and squarefree_part(s13 * s37) not in (1, 5))
    def legendre(d, p):
        return 1 if pow(d % p, (p - 1) // 2, p) == 1 else -1

    fields = [-1, 2, -2, 33413, -33413, 66826, -66826]
    wit = {d: next((p for p in sorted(table) if legendre(d, p) == -1 and table[p][0] != 0), None) for d in fields}
    NOTES['G_inert_witness'] = wit
    check('G', 'each quadratic field unramified outside {2, 33413} has an inert good prime p <= 37 with a1(p) != 0', all(v is not None for v in wit.values()))
    check('G', 'only A_5 cycle types occur among the good p <= 37, and orders 2, 3 and 5 all occur', {v[3] for v in table.values()} == set(A5_TYPES) - {(1, 1, 1, 1, 1, 1)})
    return I, table, cache


# ============================================================================= stage H: 5-adic height
def ainv(t):
    return (Fr(1 - t), Fr(-t), Fr(-t), Fr(0), Fr(0))


def cinv(E):
    a1, a2, a3, a4, a6 = E
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    D = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, c4, c6, D


def on_curve(E, Q):
    a1, a2, a3, a4, a6 = E
    x, y = Q
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def add(E, P, Q):
    a1, a2, a3, a4, a6 = E
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1) - a1 * x3 - a3)


def mul(E, n, P):
    R, Q = None, P
    while n:
        if n & 1:
            R = add(E, R, Q)
        Q = add(E, Q, Q)
        n >>= 1
    return R


def val(q, p=5):
    q = Fr(q)
    if q == 0:
        return 10 ** 9
    v, a, b = 0, q.numerator, q.denominator
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def modp(q, M, p=5):
    q = Fr(q)
    return q.numerator * pow(q.denominator, -1, p ** M) % p ** M


def smul(a, b, N):
    r = [Fr(0)] * (N + 1)
    for i, x in enumerate(a):
        if x == 0 or i > N:
            continue
        for j, y in enumerate(b):
            if i + j > N:
                break
            if y:
                r[i + j] += x * y
    return r


def sinv(a, N):
    r = [Fr(0)] * (N + 1)
    r[0] = 1 / a[0]
    for n in range(1, N + 1):
        r[n] = -sum(a[k] * r[n - k] for k in range(1, min(n, len(a) - 1) + 1)) * r[0]
    return r


def sexp(a, N):
    r = [Fr(0)] * (N + 1)
    r[0] = Fr(1)
    for n in range(1, N + 1):
        r[n] = sum(k * a[k] * r[n - k] for k in range(1, min(n, len(a) - 1) + 1)) / n
    return r


def formal_log(E, N):
    """z(t) = integral of the invariant differential in the parameter t = -x/y, to degree N."""
    a1, a2, a3, a4, a6 = E
    w = [Fr(0)] * (N + 4)
    for _ in range(N + 3):
        w2 = smul(w, w, N + 3)
        w3 = smul(w2, w, N + 3)
        nw = [Fr(0)] * (N + 4)
        nw[3] = Fr(1)
        for i in range(N + 3):
            nw[i + 1] += a1 * w[i] + a4 * w2[i]
            if i + 2 <= N + 3:
                nw[i + 2] += a2 * w[i]
        for i in range(N + 4):
            nw[i] += a3 * w2[i] + a6 * w3[i]
        if nw == w:
            break
        w = nw
    inv = sinv(w[3:3 + N + 1], N)                     # x = inv / t^2, y = -inv / t^3
    dinv = [(i + 1) * inv[i + 1] if i + 1 <= N else Fr(0) for i in range(N + 1)]
    num = [-2 * inv[i] + (dinv[i - 1] if i else 0) for i in range(N + 1)]
    den = [-2 * inv[i] + (a1 * inv[i - 1] if i else 0) for i in range(N + 1)]
    if N >= 3:
        den[3] += a3
    om = smul(num, sinv(den, N), N)
    return [Fr(0)] + [om[i] / (i + 1) for i in range(N)]


def wp_coeffs(E, K):
    """c_k with wp(z) = z^-2 + sum_{k>=2} c_k z^(2k-2) for g2 = c4/12, g3 = c6/216."""
    b2, c4, c6, D = cinv(E)
    c = {2: c4 / 240, 3: c6 / 6048}
    for k in range(4, K + 1):
        c[k] = Fr(3, (2 * k + 1) * (k - 3)) * sum(c[m] * c[k - m] for m in range(2, k - 1))
    return c


def sigma0(E, N):
    """The s = 0 member sigma_W(z(t)) and z(t)^2 as power series in t."""
    z = formal_log(E, N)
    c = wp_coeffs(E, N // 2 + 1)
    L = [Fr(0)] * (N // 2 + 1)
    for k in range(2, N // 2 + 1):
        L[k] = -c[k] / (2 * k * (2 * k - 1))
    ez = sexp(L, N // 2)
    z2 = smul(z, z, N)
    res, pw = [Fr(0)] * (N + 1), [Fr(1)] + [Fr(0)] * N
    for k in range(N // 2 + 1):
        if ez[k]:
            for i in range(N + 1):
                res[i] += ez[k] * pw[i]
        pw = smul(pw, z2, N)
    return smul(z, res, N), z2


DEG = (7, 11, 31)


def sigma_integral(sig0, z2, s, n):
    ser = smul(sig0[:n + 1], sexp([Fr(s) / 2 * v for v in z2[:n + 1]], n), n)
    return min(val(v) for v in ser if v != 0) >= 0


def find_s(E, digits=3):
    """s mod 5^digits with sigma_s(t) = sigma_W(z(t)) exp(s z(t)^2/2) 5-integral to degree DEG[digits-1]."""
    sig0, z2 = sigma0(E, DEG[digits - 1])
    s, hist = 0, []
    for k in range(digits):
        ok = [j for j in range(5) if sigma_integral(sig0, z2, s + j * 5 ** k, DEG[k])]
        hist.append(ok)
        if len(ok) != 1:
            return None, hist
        s += ok[0] * 5 ** k
    return s, hist


def s_eisenstein(E, with_v=True):
    """s = E_2/12 mod 25 from E_2 - 5 V(E_2) = (854513/253) E_22 mod 25 and V(E_2) = E_6^5/E_4^7 mod 5."""
    b2, c4, c6, D = cinv(E)
    E4, E6 = c4, -c6
    al = (Fr(1272) - Fr(6072, 854513)) / 1728
    E22 = al * E4 ** 4 * E6 + (1 - al) * E4 * E6 ** 3
    e2 = Fr(854513, 253) * E22 / E4 ** 5 + (5 * (E6 ** 5 / E4 ** 7) if with_v else 0)
    return modp(e2 / 12, 2)


def log5(u, M):
    """5-adic logarithm of a rational 5-adic unit, as an integer mod 5^M."""
    Pp = M + 4
    q = 5 ** Pp
    x = (pow(modp(u, Pp), 4, q) - 1) % q
    tot, xn = Fr(0), 1
    for n in range(1, Pp + 3):
        xn *= x
        tot += Fr((-1) ** (n + 1) * xn, n)
    return modp(tot / 4, M)


def denom_d(x, scale=1):
    d = isqrt(x.denominator)
    assert d * d == x.denominator
    return d * scale


def H5(E, Q, s, M, zser, wc, scale=1):
    """5 h(Q) = log_5(sigma_s(Q)/d(Q)) mod 5^M for Q in the formal group at 5; returns (H, v(z), z)."""
    x, y = Q
    tq = -x / y
    assert val(tq) >= 1
    z = sum(zser[n] * tq ** n for n in range(1, len(zser)))
    H = log5(z / denom_d(x, scale), M) + modp(Fr(s) * z * z / 2, M)
    for k in range(2, 7):
        H -= modp(wc[k] * z ** (2 * k) / (2 * k * (2 * k - 1)), M)
    return H % 5 ** M, val(z), tq


def nonsing(E, Q, l):
    a1, a2, a3, a4, a6 = E
    x, y = Q
    if val(x, l) < 0:
        return True
    fx = a1 * y - 3 * x * x - 2 * a2 * x - a4
    fy = 2 * y + a1 * x + a3
    return not (val(fx, l) > 0 and val(fy, l) > 0)


def velu(t):
    """E'' = E_t/<P> for P = (0,0) of order 5 (Velu model; the isogeny pulls dx/(2y+a1x+a3) back to itself)."""
    v = t ** 3 + 2 * t * t - t
    w = 2 * t ** 4 + t ** 3 + t * t
    return (Fr(1 - t), Fr(-t), Fr(-t), Fr(-5 * v), Fr(-((1 - t) ** 2 - 4 * t) * v - 7 * w))


def psi(t, Q):
    a1, a2, a3, a4, a6 = ainv(t)
    x, y = Q
    X, Y = x, y
    for xq, yq in ((Fr(0), Fr(0)), (Fr(t), Fr(t * t))):
        gx = 3 * xq * xq + 2 * a2 * xq + a4 - a1 * yq
        gy = -2 * yq - a1 * xq - a3
        vq, uq, dx = 2 * gx - a1 * gy, gy * gy, x - xq
        X += vq / dx + uq / dx ** 2
        Y -= uq * (2 * y + a1 * x + a3) / dx ** 3 + vq * (a1 * dx + y - yq) / dx ** 2 + (a1 * uq - gx * gy) / dx ** 2
    return (X, Y)


HCASES = [(-3, (-6, 12)), (-11, (Fr(21, 4), Fr(45, 8))), (-31, (-1, 6)), (-21, (-1, 5)), (-14, (-30, 400)), (37, (21, 784)), (22, (-44, -176))]


def height_case(t, R, ds=0, ds2=0, scale=1):
    """All data of one curve; ds, ds2 shift s, s'' (mutations), scale multiplies every denominator d."""
    R = (Fr(R[0]), Fr(R[1]))
    E, E2 = ainv(t), velu(t)
    D, D2 = cinv(E)[3], cinv(E2)[3]
    bad = prime_factors(D)
    R2 = psi(t, R)
    out = {'t': t, 'model': on_curve(E, R) and on_curve(E2, R2) and D == t ** 5 * (t * t - 11 * t - 1) and D2 == t * (t * t - 11 * t - 1) ** 5 and D % 5 != 0}
    m = next(k for k in (1, 2, 5, 10) if val(mul(E, k, R)[0]) < 0 and all(nonsing(E, mul(E, k, R), l) for l in bad))
    n = next(k for k in (1, 2) if val(mul(E2, k, R2)[0]) < 0)
    Q, Q2 = mul(E, m, R), mul(E2, n, R2)
    out['good'] = all(nonsing(E2, Q2, l) for l in bad)
    s, hist = find_s(E)
    s2, hist2 = find_s(E2)
    out.update(m=m, n=n, s=s, s2=s2, unique=all(len(h) == 1 for h in hist + hist2),
               eis=(s_eisenstein(E), s_eisenstein(E2)), eis_nov=(s_eisenstein(E, False), s_eisenstein(E2, False)))
    zs, wc = formal_log(E, 12), wp_coeffs(E, 7)
    zs2, wc2 = formal_log(E2, 12), wp_coeffs(E2, 7)
    Hk = {k: H5(E, mul(E, k, Q), s + ds, 7, zs, wc, scale) for k in (1, 2, 3)}
    H2 = H5(E2, Q2, s2 + ds2, 5, zs2, wc2, scale)
    out['quad'] = all((Hk[k][0] - k * k * Hk[1][0]) % 5 ** 7 == 0 for k in (2, 3))
    mod = 5 ** (5 + 2 * val(Fr(m)))
    out['isog'] = (m * m * H2[0] - 5 * n * n * Hk[1][0]) % mod == 0
    out['vH'] = val(Fr(Hk[1][0])) if Hk[1][0] else 7
    out['v_hR'] = out['vH'] - 1 - 2 * val(Fr(m))
    # leading digit of h''(Q'') against the Fermat-quotient formula
    x2, y2 = Q2
    u = (-x2 / y2) / denom_d(x2)
    fq = (pow(modp(u, 2), 4, 25) - 1) // 5
    lead = (-fq + modp(E2[0] / 2, 1) * modp(H2[2] / 5, 1)) % 5
    out['lead'] = (H2[0] // 5) % 5 == lead
    out['H'], out['H2'], out['vz'], out['vz2'] = Hk[1][0], H2[0], Hk[1][1], H2[1]
    out['five_h_R_mod125'] = modp(Fr(H2[0], 5) / (n * n), 3) if H2[0] % 5 == 0 else None
    nn = 3 * m
    out['real'] = log(denom_d(mul(E, nn, R)[0])) / nn ** 2
    out['logD'] = log(abs(D))
    return out


def stage_H():
    res = [height_case(t, R) for t, R in HCASES]
    NOTES['H_table'] = [{k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()} for r in res]
    check('H', 'models: R on E_t, psi(R) on E_t/<P>, discriminants t^5 (t^2-11t-1) and t (t^2-11t-1)^5, good reduction at 5 (7 curves)', all(r['model'] for r in res))
    check('H', 'psi(R) (or its double) lies in the formal group at 5 and is nonsingular at every bad prime (7 curves)', all(r['good'] for r in res))
    check('H', 's = E_2/12 mod 125 is pinned uniquely by 5-integrality of sigma_s up to degree 31, on E and on E/<P> (14 curves)', all(r['unique'] for r in res))
    check('H', 'integrality s agrees mod 25 with the weight-22 Eisenstein formula on all 14 curves', all((r['s'] % 25, r['s2'] % 25) == r['eis'] for r in res))
    check('H', 'quadratic scaling h(kQ) = k^2 h(Q) mod 5^7 for k = 2, 3 and Q = mR (7 curves)', all(r['quad'] for r in res))
    check('H', 'isogeny identity m^2 H(n psi R) = 5 n^2 H(mR) to the available precision (7 curves)', all(r['isog'] for r in res))
    check('H', 'integrality bound v_5(h_5(R)) >= -1 on all 7 curves, with equality on 6 and value 0 at t = 37',
          all(r['v_hR'] >= -1 for r in res) and sorted(r['v_hR'] for r in res) == [-1] * 6 + [0])
    check('H', "leading digit: h''(Q'') = -q_5(u) + (a1/2)(t_Q/5) mod 5 with u = t_Q/d_Q (7 curves)", all(r['lead'] for r in res))
    def max_exp(n):
        return max(vp(abs(n), l) for l in prime_factors(n))

    exps = {t: max_exp(t * (t * t - 11 * t - 1)) for t, _ in HCASES}
    NOTES['H_exponents'] = exps
    check('H', 't (t^2-11t-1) is squarefree in six cases and 37 * 31^2 at t = 37, so the constant c of Theorem I is 2 in all seven',
          sorted(exps.values()) == [1] * 6 + [2] and exps[37] == 2 and 37 * 37 - 11 * 37 - 1 == 31 ** 2)
    r3 = res[0]
    check('H', 'E_{-3}, R = (-6,12): m = 10, n = 2, s = 25 and s\'\' = 80 mod 125, 5 h(10R) = 10450 mod 5^7', (r3['m'], r3['n'], r3['s'], r3['s2'], r3['H']) == (10, 2, 25, 80, 10450))
    check('H', 'real canonical heights (log d(nR)/n^2, n = 3m) are positive while every 5-adic height tested has |h_5(R)|_5 in {1, 5}', all(r['real'] > 0.3 for r in res))
    return res


# ============================================================================= stage K: carries
def carries(a, b, p):
    c = k = 0
    while a or b or c:
        c = 1 if a % p + b % p + c >= p else 0
        k += c
        a //= p
        b //= p
    return k


def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def h2(x):
    return 0.0 if x in (0, 1) else -x * log2(x) - (1 - x) * log2(1 - x)


PRIMES = [2, 3, 5, 7, 11, 13]


def subsets_product(n, a, b):
    """Coefficient of a fixed (a+b)-subset monomial in e_a e_b inside Z[eps_1..eps_n]/(eps_i^2)."""
    target = (1 << (a + b)) - 1
    cnt = 0
    for mask in range(1 << n):
        if bin(mask).count('1') == a and mask & ~target == 0:
            cnt += 1                                 # the complement inside the target is the b-subset
    return cnt


def stage_K():
    ok = all(vp(comb(a + b, a), p) == carries(a, b, p) for p in PRIMES for a in range(1, 40) for b in range(1, 40))
    check('K', 'Kummer: v_p C(a+b,a) = number of carries of a + b in base p (6 primes, 1 <= a,b < 40)', ok)
    ok = all(carries(a, b, p) + carries(a + b, c, p) == carries(b, c, p) + carries(a, b + c, p)
             for p in (2, 3, 5) for a in range(1, 16) for b in range(1, 16) for c in range(1, 16))
    check('K', 'cocycle identity kappa(a,b) + kappa(a+b,c) = kappa(b,c) + kappa(a,b+c) (p = 2, 3, 5; 1 <= a,b,c < 16)', ok)
    ok, worst = True, 0.0
    for c in range(2, 120):
        for a in range(1, c):
            if gcd(a, c) == 1:
                lhs = log2(comb(c, a))
                ent = c * h2(a / c)
                ok &= ent - log2(c + 1) - 1e-9 <= lhs <= ent + 1e-9
                worst = max(worst, ent - lhs)
    check('K', 'entropy = carry mass: c h(a/c) - log2(c+1) <= sum_p kappa_p(a,c-a) log2 p <= c h(a/c) for coprime a < c < 120', ok)
    NOTES['K_worst_gap_bits'] = round(worst, 4)
    H13 = h2(1 / 3)
    ok = all(3 * n * H13 - log2(3 * n + 1) - 1e-9 <= log2(comb(3 * n, n)) <= 3 * n * H13 + 1e-9 for n in range(1, 400))
    dens = log2(comb(3000, 1000)) / 3000
    NOTES['K_density_n1000'] = round(dens, 6)
    check('K', 'h(1/3) = 0.918296 as carry density: 3n h(1/3) - log2(3n+1) <= log2 C(3n,n) <= 3n h(1/3) for n < 400, and at n = 1000',
          ok and abs(H13 - 0.9182958340544896) < 1e-12 and 0 < H13 - dens < log2(3001) / 3000)
    ok = True
    for p in (3, 5, 7, 11, 13):
        for a in range(1, 2 * p):
            for b in range(1, 2 * p):
                c = a + b
                if a % p == 0 or b % p == 0 or c % p == 0:
                    continue
                q = lambda x: ((pow(x, p - 1, p * p) - 1) // p) % p
                lhs = ((a ** p + b ** p - c ** p) // p) % p
                ok &= (a ** p + b ** p - c ** p) % p == 0 and lhs == (a * q(a) + b * q(b) - c * q(c)) % p
                series = -sum(pow(-1, k - 1) * pow(k, -1, p) * a ** k * b ** (p - k) for k in range(1, p)) % p
                ok &= lhs == series
    check('K', 'first-order carry: (a^p + b^p - c^p)/p = a q_p(a) + b q_p(b) - c q_p(c) = -sum (-1)^(k-1) a^k b^(p-k)/k mod p', ok)
    ok = all(all(comb(p ** k, i) % p == 0 for i in range(1, p ** k)) for p, k in ((2, 3), (3, 2), (5, 2), (7, 1)))
    check('K', 'F_p[t]: (t+1)^(p^k) = t^(p^k) + 1, so the triple (t^(p^k), 1, t^(p^k)+1) has no carries and radical degree 2', ok)
    ok = all(carries(1, c - 1, p) == vp(c, p) for p in PRIMES for c in range(2, 200))
    ok &= all(carries(a, c - a, p) >= vp(c, p) for p in PRIMES for c in range(2, 80) for a in range(1, c) if gcd(a, c) == 1)
    check('K', 'kappa_p(1, c-1) = v_p(c), and kappa_p(a, c-a) >= v_p(c) for gcd(a,c) = 1', ok)
    check('K', 'kill test: C(32,5) = 2^5 * 7 * 29 * 31, so the carry mass of 5 + 27 = 32 sits on primes outside rad(abc) = 30',
          comb(32, 5) == 2 ** 5 * 7 * 29 * 31 and all(carries(5, 27, p) == 1 for p in (7, 29, 31)) and carries(5, 27, 3) == 0 and carries(5, 27, 5) == 0)
    ok = all(subsets_product(6, a, b) == comb(a + b, a) for a in range(1, 6) for b in range(1, 6) if a + b <= 6)
    check('K', 'symmetric subalgebra of the n-fold power of the dual numbers: e_a e_b = C(a+b,a) e_(a+b) (n = 6)', ok)
    ok = all(all(comb(p ** i, a) % p == 0 for a in range(1, p ** i)) for p in (2, 3, 5) for i in (1, 2))
    ok &= all((factorial(k) // (factorial(4) ** (k // 4) * factorial(2) ** ((k % 4) // 2))) % 2 == 1 for k in range(1, 8))
    ok &= all(factorial(k) % p == 0 for p in (2, 3, 5) for k in range(p, 9)) and all(factorial(k) % 7 for k in range(1, 7))
    check('K', 'over F_p the generators are e_1, e_p, e_(p^2), ... (s^p = p! e_p = 0), over Q the single generator s = e_1', ok)


# ============================================================================= stage Z: mutations
def stage_Z(I, table):
    muts = []

    def mut(name, rejected):
        muts.append(name)
        check('Z', 'mutation rejected: ' + name, rejected)

    w = sqrt_fr(I[1])
    mut('surface equation with 5 m^2 in place of 4 m^2', all(I[3] * (I[0] - 8 * sg * w) / 6 != 5 * ek_m(I[0], sg * w, I[2]) ** 2 for sg in (1, -1)))
    mut('other sign of sqrt(I4) for the even sextic', ek_defect(I[0], w, I[2], I[3]) != 0 or ek_defect(I[0], -w, I[2], I[3]) != 0)
    bad_family = mestre(2, 1)
    bad_family[1] += 8                               # t^3 (t-3) -> t^3 (t-2) at t = 2
    mut('family with t^3 (t-2) x in place of t^3 (t-3) x', on_S(*igusa_clebsch(bad_family)) is None)
    f2 = list(FEVEN)
    f2[4] = -27
    mut('even sextic with -27 x^4 in place of -26 x^4', on_S(*igusa_clebsch(f2)) is None)
    mut('F_4-trace rule with orders 3 and 5 exchanged',
        not all((v[0] % 2, v[1] % 2) == {1: (0, 0), 2: (0, 0), 5: (0, 1), 3: (1, 1)}[v[4]] for v in table.values()))
    mut('d(p) claimed to vanish at Frobenius order 3', not all(v[5] in (None, 0) for v in table.values()))
    v19 = table[19]
    mut('p = 19 in place of p = 13 (its Frobenius field is cyclic: norm 5 * 21^2)', squarefree_part((v19[1] + 38) ** 2 - 76 * v19[0] ** 2) in (1, 5))
    t, R = HCASES[0]
    base = height_case(t, R)
    m1 = height_case(t, R, ds2=1)
    mut("s'' + 1 on E/<P>: quadratic scaling still holds but the isogeny identity fails", m1['quad'] and not m1['isog'])
    m2 = height_case(t, R, ds=1)
    mut('s + 1 on E: quadratic scaling still holds but the isogeny identity fails', m2['quad'] and not m2['isog'])
    try:
        m3 = height_case(t, R, scale=2)
        rej = not m3['quad']
    except Exception:
        rej = True
    mut('every denominator d doubled: quadratic scaling fails', rej)
    c11 = height_case(*HCASES[1])
    mut('Eisenstein formula without the Frobenius term 5 V(E_2) (t = -11)', c11['eis_nov'] != (c11['s'] % 25, c11['s2'] % 25))
    E = ainv(-3)
    sig0, z2 = sigma0(E, 31)
    mut('s = 30 on E_{-3}: sigma_s is not 5-integral at degree 11', sigma_integral(sig0, z2, 25, 11) and not sigma_integral(sig0, z2, 30, 11))
    mut('s = 50 on E_{-3}: integral to degree 11 but not to degree 31', sigma_integral(sig0, z2, 50, 11) and not sigma_integral(sig0, z2, 50, 31))
    mut('carries counted in base 2 against v_3', not all(vp(comb(a + b, a), 3) == carries(a, b, 2) for a in range(1, 12) for b in range(1, 12)))
    mut('entropy lower bound without the log2(c+1) term', not all(c * h2(a / c) <= log2(comb(c, a)) + 1e-9 for c in range(2, 40) for a in range(1, c)))
    q = lambda x, p: ((pow(x, p - 1, p * p) - 1) // p) % p
    mut('Fermat-quotient identity without the c q_p(c) term',
        not all(((a ** 7 + b ** 7 - (a + b) ** 7) // 7) % 7 == (a * q(a, 7) + b * q(b, 7)) % 7 for a in range(1, 6) for b in range(1, 6) if (a + b) % 7))
    mut('additivity of the p-th power over Z/p^2', all(comb(p, 1) % (p * p) != 0 for p in (2, 3, 5, 7)))
    mut('s^p = 0 claimed over Q', all(factorial(p) != 0 for p in (2, 3, 5)))
    return len(muts)


def main():
    I, table, _ = stage_G()
    stage_H()
    stage_K()
    nmut = stage_Z(I, table)
    secs = time.time() - T0
    check('Z', 'total runtime below 5 seconds', secs < 5.0)
    failed = [(s, n) for s, n, ok in CHECKS if not ok]
    by_stage = {}
    for s, _, ok in CHECKS:
        by_stage.setdefault(s, [0, 0])
        by_stage[s][0] += ok
        by_stage[s][1] += 1
    summary = {'checks_passed': sum(ok for _, _, ok in CHECKS), 'checks_total': len(CHECKS),
               'mutations_rejected': nmut - sum(1 for s, n in failed if s == 'Z' and n.startswith('mutation')), 'mutations_total': nmut,
               'by_stage': {k: f'{v[0]}/{v[1]}' for k, v in sorted(by_stage.items())}, 'seconds': round(secs, 2), 'failed': failed}
    if '--json' in sys.argv:
        print(json.dumps({'summary': summary, 'notes': NOTES}, indent=1, default=str))
    else:
        for s, n, ok in CHECKS:
            print(('PASS ' if ok else 'FAIL ') + s + '  ' + n)
        print(json.dumps(summary))
    return 0 if not failed else 1


if __name__ == '__main__':
    sys.exit(main())
