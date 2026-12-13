#!/usr/bin/env python3
"""LS-T2 of the Wave 20 dream-seat report: numeric audit at r = 2 of Lemma DS-C, Theorem DS-RD and
Theorem DS-RM (Sections 1.1-1.3 of fable52_bedrock_w20_dream_seat_41file_breakthroughs.md).

Setting.  E/Q in an integral Weierstrass model [a1,a2,a3,a4,a6], x0 = u/v rational, Q a point with
x(Q) = x0.  Then F = Q(Q) = Q(sqrt(D)) with D = 4 x0^3 + b2 x0^2 + 2 b4 x0 + b6, the conjugate of Q is
-Q, the conjugate difference is -2Q, and x(2Q) = phi(x0)/D is rational.  Canonical heights are in
Silverman's normalisation, hhat = (1/2) lim 4^-n h(x(2^n Q)), computed with exact integers.

Checks (all at r = 2; a prime dividing the discriminant of the model is treated as bad, which only
reduces coverage):
  C-local   at every prime p of good reduction that ramifies in F:  -v_p(x(2Q)) >= v_p(disc F)
  C-global  h_O^good(2Q) >= delta^good(F/Q)
  M-comp    at every multiplicative prime that ramifies in F, 2Q has non-singular reduction
  RD        hhat(Q) >= 3/(2A(A+1)) [ delta' - c(A)/(A-1) ],   delta' = delta^good - log 2 > 0
  RM        hhat(Q) >= 3/(2A(A+1)) [ H_ram/12 - c(A)/(A-1) ]
  PAIR      hhat(Q) >= 3/(2A(A+1)) [ g + m/12 - c(A)/(A-1) ]
            for 2 <= A <= 50, with c(A) = h(j)/12 + (log A)/2 + 16/5, g = h_O^good(2Q), m = H_ram
  RD-cor    the arithmetic step from the display of DS-RD to hhat >= eta^3 h(j)/11 (grid check)
  C3-local  an r = 3 instance of DS-C in its symmetric form.  For y^2 = x^3 + A x + B and rational y0 the
            three points Q_i = (x_i, y0) on the line y = y0 are conjugate over Q, F = Q(x_1) is a cubic
            field (instances are kept only when the cubic is irreducible), and x(Q_j - Q_k) =
            (A x_i - 3B - y0^2)/(3 x_i^2 + 4A) lies in Q(x_i).  With C(T) = c3 T^3 + ... + c0 the
            characteristic polynomial of that element, the lemma requires
            v_p(c3) - min_k v_p(c_k) >= v_p(disc F) at every good prime p; it is tested at the good
            primes p >= 5 that divide the polynomial discriminant to an odd power, where v_p(disc F) = 1.
  T5        computational half of test LS-T5 of the report.  For the two members of the p = 3 witness of
            the family B5_real^sq of carbon_w20_paid1 (its Theorem 2.4; q1 = 1871, q2 = 240197), it
            certifies N(a) = A^2, that a is divisible by neither q1 nor q2 (so the two conjugate curves
            have different poles), and that the odd primes of good reduction that ramify in the real
            quadratic parameter field K_0 have log mass at least H/2, H = log A.  The prime factors used
            were found by Pollard rho and are verified here by division and a primality test.
C-local, C-global and RD need the full factorisation of D and are skipped when trial division does not
finish; M-comp, RM and PAIR need only valuations at the bad primes and are always run.

Mutations (each has to produce violations, otherwise the corresponding check has no power):
  MUT1  PAIR with the prefactor doubled
  MUT2  C-local with the different exponent raised by one
  MUT3  M-comp at multiplicative primes that do not ramify in F
  MUT4  PAIR with the gain m/12 replaced by m/2
  MUT6  C3-local with the different exponent raised by one
Probe (reported, not required to bite):
  PROBE5  PAIR with the gain m/12 granted at every multiplicative prime, ramified in F or not.  In the
          tested range it produces no violation, so the inequality checks alone do not test the
          ramification hypothesis of DS-RM; M-comp and MUT3 do.

Standard library only, deterministic.  Usage: python3 -B <this file> [--quick]
Exit status 0 if every check passes and every mutation bites.
"""
import json
import math
import random
import sys
import time
from fractions import Fraction
from math import gcd, isqrt, log

QUICK = '--quick' in sys.argv
LIMIT = 3_000_000
NIT = 6            # number of duplications used for the canonical height
AMAX = 50


def sieve(n):
    bs = bytearray([1]) * (n + 1)
    bs[0] = bs[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if bs[i]:
            bs[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if bs[i]]


PRIMES = sieve(LIMIT)


def factor(n):
    """Factorisation by trial division; None if the cofactor cannot be certified prime."""
    n = abs(n)
    f = {}
    for p in PRIMES:
        if p * p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            f[p] = e
    if n > 1:
        if n > LIMIT * LIMIT:
            return None
        f[n] = f.get(n, 0) + 1
    return f


def is_prime(n):
    """Miller-Rabin with the first twelve prime bases (deterministic below 3.3e24)."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in bases:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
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


def rho(n):
    c = 1
    while True:
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factor_full(n):
    """Complete factorisation (used for the curve discriminants only)."""
    n = abs(n)
    f = {}
    for p in PRIMES[:20000]:
        while n % p == 0:
            n //= p
            f[p] = f.get(p, 0) + 1
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            f[m] = f.get(m, 0) + 1
        else:
            d = rho(m)
            stack += [d, m // d]
    return f


def vp(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def ramified(w, p):
    """Is p ramified in Q(sqrt(w)), w a non-zero integer that is not a square?"""
    e = vp(w, p)
    if e % 2:
        return True
    return p == 2 and (w // 2 ** e) % 4 == 3


class Curve:
    def __init__(self, a):
        a1, a2, a3, a4, a6 = a
        self.a = a
        self.b2 = a1 * a1 + 4 * a2
        self.b4 = 2 * a4 + a1 * a3
        self.b6 = a3 * a3 + 4 * a6
        self.b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
        self.c4 = self.b2 ** 2 - 24 * self.b4
        self.disc = (-self.b2 ** 2 * self.b8 - 8 * self.b4 ** 3 - 27 * self.b6 ** 2
                     + 9 * self.b2 * self.b4 * self.b6)
        assert self.disc != 0
        self.bad = sorted(factor_full(self.disc))
        self.mult = [p for p in self.bad if self.c4 % p != 0]
        g = gcd(self.c4 ** 3, self.disc)
        self.hj = log(max(abs(self.c4) ** 3, abs(self.disc)) // g) if self.c4 else 0.0
        self.R = (6 * self.disc) ** 6       # a multiple of the resultant of the duplication forms

    def xdouble(self, X, Z):
        X2, Z2 = X * X, Z * Z
        num = X2 * X2 - self.b4 * X2 * Z2 - 2 * self.b6 * X * Z2 * Z - self.b8 * Z2 * Z2
        den = Z * (4 * X2 * X + self.b2 * X2 * Z + 2 * self.b4 * X * Z2 + self.b6 * Z2 * Z)
        if den == 0:
            return None
        gb = gcd(gcd(num, self.R), gcd(den, self.R))
        if num.bit_length() < 6000:
            assert gb == gcd(num, den), 'bounded gcd differs from the full gcd'
        num //= gb
        den //= gb
        if den < 0:
            num, den = -num, -den
        return num, den

    def hhat(self, u, v):
        """Returns (approximation of hhat(Q), error estimate, x(2Q) as a reduced pair) or None."""
        X, Z = u, v
        h = log(max(abs(X), abs(Z)))
        first = None
        cmax = 0.0
        for n in range(NIT):
            nxt = self.xdouble(X, Z)
            if nxt is None:
                return None
            X, Z = nxt
            if first is None:
                first = (X, Z)
            h2 = log(max(abs(X), abs(Z)))
            cmax = max(cmax, abs(h2 - 4 * h))
            h = h2
        return h / (2 * 4 ** NIT), 3 * cmax / (6 * 4 ** NIT), first


def tate(s):
    """y^2 + xy = x^3 + t with t = 4 s^3: c4 = 1, disc = -t (1 + 12 s)(1 - 12 s + 144 s^2), all bad primes multiplicative."""
    return [1, 0, 0, 0, 4 * s ** 3]


CURVES = [
    [0, -1, 1, -10, -20], [1, 0, 1, 4, -6], [1, 1, 1, -10, -10], [1, -1, 1, -1, -14],
    [0, -1, 0, -4, 4], [0, 0, 1, 0, -7], [1, 0, 1, 1, 2], [0, 0, 0, -1, 0],
    [0, 0, 1, -1, 0], [0, 1, 1, -2, 0], [0, 0, 1, -7, 6],
    [0, 0, 0, -13392 * 121, -1080432 * 1331],          # a quadratic twist: additive, potentially multiplicative at 11
    [0, 0, 0, 1, 1], [0, 0, 0, -2, 2], [0, 0, 0, 3, -5], [0, 0, 0, 0, 17],
    [0, 0, 0, -25, 0], [0, 0, 0, -43, 166], [0, 0, 0, -7, 10], [0, 1, 0, -1000, 7],
    [1, 0, 0, -1, 137], [1, -1, 0, -6, -4], [0, 0, 1, -79, 342], [1, 1, 0, -2582, 48720],
    tate(2 ** 6), tate(2 ** 19), tate(2 ** 29), tate(3 ** 8), tate(-5 ** 6), tate(7 ** 5 * 2),
]


def instances(E, rng):
    small = [(u, v) for v in range(1, 13) for u in range(-30, 31) if gcd(u, v) == 1]
    big = []
    while len(big) < (30 if QUICK else 150):
        u, v = rng.randint(-10 ** 4, 10 ** 4), rng.randint(1, 10 ** 4)
        if gcd(u, v) == 1:
            big.append((u, v))
    targeted = []
    if E.a[:4] == [1, 0, 0, 0]:
        # the node modulo p | t is at x = 0: approach it p-adically to reach every component
        for p in E.mult:
            n = vp(E.a[4], p) if E.a[4] % p == 0 else 0
            for e in range(1, n + 2):
                for y in (1, -1, 3, -3, 5, -5, 7, 11):
                    for v in (1, 3, 5, 7):
                        u = p ** e * y
                        if y % p and gcd(u, v) == 1:
                            targeted.append((u, v))
    return (small[::7] if QUICK else small) + big + (targeted[::5] if QUICK else targeted)


def mulmod(e, f, g):
    """Product of e and f in Q[x]/(x^3 + g2 x^2 + g1 x + g0), elements as [c0, c1, c2]."""
    prod = [Fraction(0)] * 5
    for i in range(3):
        for j in range(3):
            prod[i + j] += e[i] * f[j]
    for k in (4, 3):
        c = prod[k]
        prod[k] = Fraction(0)
        for i in range(3):
            prod[k - 3 + i] -= c * g[i]
    return prod[:3]


def mulmatrix(e, g):
    cols, xk = [], [Fraction(1), Fraction(0), Fraction(0)]
    for _ in range(3):
        cols.append(mulmod(e, xk, g))
        xk = mulmod(xk, [Fraction(0), Fraction(1), Fraction(0)], g)
    return cols


def det3(c):
    return (c[0][0] * (c[1][1] * c[2][2] - c[1][2] * c[2][1])
            - c[1][0] * (c[0][1] * c[2][2] - c[0][2] * c[2][1])
            + c[2][0] * (c[0][1] * c[1][2] - c[0][2] * c[1][1]))


def vfrac(x, p):
    return math.inf if x == 0 else vp(x.numerator, p) - vp(x.denominator, p)


def cubic_test(S, fails):
    """C3-local and MUT6."""
    small_primes = PRIMES[:15]
    for a in CURVES:
        if a[:3] != [0, 0, 0]:
            continue
        A, B = a[3], a[4]
        discE = -16 * (4 * A ** 3 + 27 * B * B)
        for t in range(1, (3 if QUICK else 7)):
            for s in range(1, (25 if QUICK else 61)):
                if gcd(s, t) != 1:
                    continue
                # G(X) = t^6 g(X/t^2) is monic with integer coefficients
                G1, G0 = A * t ** 4, B * t ** 6 - s * s * t ** 4
                if not any(all((x ** 3 + G1 * x + G0) % q for x in range(q)) for q in small_primes):
                    S['c3_skipped_reducible'] += 1
                    continue
                n3 = 4 * A ** 3 * t ** 4 + 27 * (B * t * t - s * s) ** 2      # -t^4 disc(g)
                f3 = factor(n3)
                if f3 is None:
                    continue
                y2 = Fraction(s * s, t * t)
                g = [B - y2, Fraction(A), Fraction(0)]
                Dm = mulmatrix([Fraction(4 * A), Fraction(0), Fraction(3)], g)
                Nm = mulmatrix([-3 * B - y2, Fraction(A), Fraction(0)], g)
                w = [det3([[T * Dm[c][r] - Nm[c][r] for r in range(3)] for c in range(3)]) for T in range(4)]
                d1, d2, d3 = w[1] - w[0], w[2] - 2 * w[1] + w[0], w[3] - 3 * w[2] + 3 * w[1] - w[0]
                c = [w[0], d1 - d2 / 2 + d3 / 3, d2 / 2 - d3 / 2, d3 / 6]
                assert c[3] != 0
                S['c3_instances'] += 1
                for p, e in f3.items():
                    if p < 5 or e % 2 == 0 or discE % p == 0:
                        continue
                    have = vfrac(c[3], p) - min(vfrac(x, p) for x in c)
                    S['c3_tests'] += 1
                    S['c3_equal'] += (have == 1)
                    if have < 1:
                        S['c3_fail'] += 1
                        fails.append(('C3-local', a, s, t, p))
                    if have < 2:
                        S['mut6_violations'] += 1


def t5_witness(S, fails):
    """Computational half of LS-T5 on the p = 3 witness of B5_real^sq."""
    d0, p, q1, q2 = 1727, 3, 1871, 240197
    assert q1 == 12 ** 2 + d0 and q2 == 483 ** 2 + d0 * 2 ** 2

    def mul(a, b):                       # (x + y sqrt(-1727))
        return (a[0] * b[0] - d0 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def power(a, n):
        r = (1, 0)
        for _ in range(n):
            r = mul(r, a)
        return r

    big_a = (q1 * q2) ** p
    height = log(big_a)
    known = {1: [5, 13, 127, 251, 32829835021, 90118450619, 5883330636191, 37520076658861],
             -1: [5, 1236857339]}
    masses = []
    for c2 in (1, -1):
        x, y = mul(power((12, 1), 2 * p), power((483, 2 * c2), 2 * p))
        if (x + 1) % d0:
            x, y = -x, -y
        assert (x + 1) % d0 == 0
        u0, v0 = abs(y), (x + 1) // d0
        assert (d0 * v0 - 1) ** 2 + d0 * u0 * u0 == big_a * big_a          # N(a) = A^2
        assert gcd(gcd(x, u0), q1 * q2) == 1                               # neither q1 nor q2 divides a
        disc = (1728 * u0) ** 2 - 4 * (1728 * v0 - 1)                      # of beta^2 - 1728 U0 beta + (1728 V0 - 1)
        assert disc > 0 and disc % 4 == 0 and (disc // 4) % 2 == 1
        n, mass = disc // 4, 0.0
        for q in known[c2]:
            assert is_prime(q) and n % q == 0 and (n // q) % q != 0 and (6 * d0 * q1 * q2) % q != 0
            n //= q
            mass += log(q)
        if n != 1:
            # no prime factor below LIMIT and not a square: one further prime above LIMIT has odd exponent
            assert all(n % q for q in PRIMES) and isqrt(n) ** 2 != n and gcd(n, 6 * d0 * q1 * q2) == 1
            mass += log(LIMIT)
        masses.append((round(mass, 2), n == 1))
        S['t5_members'] += 1
        if mass < height / 2:
            S['t5_fail'] += 1
            fails.append(('T5', c2, round(mass, 2), round(height, 2)))
    return round(height, 2), masses


def main():
    t0 = time.time()
    rng = random.Random(20261213)
    S = dict(instances=0, full_instances=0, skipped_torsion=0, skipped_rational=0,
             c_local_tests=0, c_local_fail=0, c_local_equal=0, c_local_at_2=0,
             c_global_tests=0, c_global_fail=0,
             m_comp_tests=0, m_comp_fail=0, m_comp_nontrivial=0,
             rd_instances=0, rd_active=0, rd_fail=0,
             rm_instances=0, rm_active=0, rm_fail=0,
             pair_instances=0, pair_active=0, pair_fail=0,
             mut1_violations=0, mut2_violations=0, mut3_tests=0, mut3_violations=0,
             mut4_violations=0, probe5_violations=0,
             c3_instances=0, c3_tests=0, c3_fail=0, c3_equal=0, c3_skipped_reducible=0, mut6_violations=0,
             t5_members=0, t5_fail=0)
    slack = dict(rd=math.inf, rm=math.inf, pair=math.inf)
    best = dict(rd=0.0, rm=0.0, pair=0.0)      # largest rhs/lhs, a measure of how sharp each test is
    max_err = 0.0
    fails = []
    for a in CURVES:
        E = Curve(a)
        for (u, v) in instances(E, rng):
            nd = 4 * u ** 3 + E.b2 * u * u * v + 2 * E.b4 * u * v * v + E.b6 * v ** 3
            if nd == 0:
                S['skipped_torsion'] += 1
                continue
            w = nd * v
            if w > 0 and isqrt(w) ** 2 == w:
                S['skipped_rational'] += 1
                continue
            res = E.hhat(u, v)
            if res is None or res[0] < 0.01:
                S['skipped_torsion'] += 1
                continue
            hh, err, (X1, Z1) = res
            max_err = max(max_err, err)
            S['instances'] += 1
            zgood = abs(Z1)
            for p in E.bad:
                while zgood % p == 0:
                    zgood //= p
            g = 0.5 * log(zgood)
            # ---- DS-C (needs the full factorisation)
            dgood = None
            fn, fv = factor(nd), factor(v)
            if fn is not None and fv is not None:
                S['full_instances'] += 1
                ex = dict(fn)
                for p, e in fv.items():
                    ex[p] = ex.get(p, 0) + e
                s = 1 if w > 0 else -1
                for p, e in ex.items():
                    if e % 2:
                        s *= p
                dF = s if s % 4 == 1 else 4 * s
                ram = sorted(p for p in ex if ex[p] % 2 and p != 2)
                if dF % 2 == 0:
                    ram = [2] + ram
                assert all(ramified(w, p) == (p in ram) for p in set(ram) | set(E.bad))
                dgood = 0.0
                for p in ram:
                    if E.disc % p == 0:
                        continue
                    need = vp(dF, p)
                    have = vp(Z1, p) if Z1 % p == 0 else 0
                    S['c_local_tests'] += 1
                    S['c_local_at_2'] += (p == 2)
                    S['c_local_equal'] += (have == need)
                    if have < need:
                        S['c_local_fail'] += 1
                        fails.append(('C-local', a, u, v, p))
                    if have < need + 1:
                        S['mut2_violations'] += 1
                    dgood += 0.5 * need * log(p)
                S['c_global_tests'] += 1
                if g < dgood - 1e-9:
                    S['c_global_fail'] += 1
                    fails.append(('C-global', a, u, v))
            # ---- DS-RM, component claim
            m = m_all = 0.0
            for p in E.mult:
                if Z1 % p == 0:
                    singular = False
                elif p == 2:
                    singular = (a[0] * X1 * pow(Z1, -1, 2) + a[2]) % 2 == 0
                else:
                    x = X1 * pow(Z1, -1, p) % p
                    singular = ((4 * x ** 3 + E.b2 * x * x + 2 * E.b4 * x + E.b6) % p == 0
                                and (12 * x * x + 2 * E.b2 * x + 2 * E.b4) % p == 0)
                mass = vp(E.disc, p) * log(p)
                m_all += mass
                if ramified(w, p):
                    S['m_comp_tests'] += 1
                    # is Q itself on a non-identity component?  (then the claim about 2Q has content)
                    S['m_comp_nontrivial'] += (v % p != 0 and (
                        (a[0] * u * pow(v, -1, 2) + a[2]) % 2 == 0 if p == 2 else
                        ((4 * u ** 3 + E.b2 * u * u * v + 2 * E.b4 * u * v * v + E.b6 * v ** 3) % p == 0
                         and (12 * u * u + 2 * E.b2 * u * v + 2 * E.b4 * v * v) % p == 0)))
                    m += mass
                    if singular:
                        S['m_comp_fail'] += 1
                        fails.append(('M-comp', a, u, v, p))
                else:
                    S['mut3_tests'] += 1
                    S['mut3_violations'] += singular
            # ---- inequalities
            tests = [('pair', g + m / 12.0)]
            if m > 0:
                tests.append(('rm', m / 12.0))
            if dgood is not None and dgood > log(2):
                tests.append(('rd', dgood - log(2)))
            for name, X in tests:
                S[name + '_instances'] += 1
                active = False
                for A in range(2, AMAX + 1):
                    cA = E.hj / 12.0 + 0.5 * log(A) + 3.2
                    pre = 3.0 / (2 * A * (A + 1))
                    rhs = pre * (X - cA / (A - 1))
                    active = active or rhs > 0
                    slack[name] = min(slack[name], hh - rhs)
                    best[name] = max(best[name], rhs / hh)
                    if hh + err < rhs:
                        S[name + '_fail'] += 1
                        fails.append((name, a, u, v, A))
                    if name == 'pair':
                        S['mut1_violations'] += hh + err < 2 * rhs
                        S['mut4_violations'] += hh + err < pre * (g + m / 2.0 - cA / (A - 1))
                        S['probe5_violations'] += hh + err < pre * (g + m_all / 12.0 - cA / (A - 1))
                S[name + '_active'] += active
    cubic_test(S, fails)
    t5_height, t5_masses = t5_witness(S, fails)
    # ---- RD-cor: arithmetic step to the eta^3 h(j)/11 form
    cor_tests = cor_fail = 0
    cor_min = math.inf
    for k in range(1, 4001):
        for eta in (1.0 / k, min(1.0, 1.0 / k + 1e-9), 1.0 / (k + 0.5), (k / 4000.0)):
            if not 0 < eta <= 1:
                continue
            A = 1 + math.ceil(1 / (3 * eta) - 1e-12)
            for extra in (0.0, 1.0, 10.0, 1e3, 1e6):
                h = 44 + 6 * log(1 / eta) + extra
                lhs = 3.0 / (2 * A * (A + 1)) * (eta * h - (h / 12.0 + 0.5 * log(A) + 3.2) / (A - 1))
                cor_tests += 1
                cor_min = min(cor_min, (lhs - eta ** 3 * h / 11.0) / (eta ** 3 * h / 11.0))
                cor_fail += lhs < eta ** 3 * h / 11.0
    S['rd_cor_tests'], S['rd_cor_fail'] = cor_tests, cor_fail
    checks_ok = not any(S[k] for k in ('c_local_fail', 'c_global_fail', 'm_comp_fail', 'rd_fail',
                                       'rm_fail', 'pair_fail', 'rd_cor_fail', 'c3_fail', 't5_fail'))
    coverage_ok = all(S[k] > 0 for k in ('c_local_tests', 'c_local_at_2', 'm_comp_tests', 'm_comp_nontrivial',
                                         'rd_active', 'rm_active', 'pair_active', 'c3_tests')) and S['t5_members'] == 2
    muts_ok = all(S[k] > 0 for k in ('mut1_violations', 'mut2_violations', 'mut3_violations',
                                     'mut4_violations', 'mut6_violations'))
    out = {k: int(x) for k, x in S.items()}
    out.update(min_slack={k: round(x, 6) for k, x in slack.items()},
               max_rhs_over_lhs={k: round(x, 4) for k, x in best.items()},
               rd_cor_min_relative_margin=round(cor_min, 6), max_height_error_estimate=round(max_err, 6),
               t5_height=t5_height, t5_certified_log_mass_and_fully_factored=t5_masses,
               curves=len(CURVES), duplications=NIT, quick=QUICK, checks_ok=checks_ok,
               coverage_ok=coverage_ok, mutations_bite=muts_ok, first_failures=fails[:10])
    print(json.dumps(out, indent=1, sort_keys=True))
    ok = checks_ok and coverage_ok and muts_ok
    print('LS-T2', 'PASS' if ok else 'FAIL', '| seconds %.1f' % (time.time() - t0))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
