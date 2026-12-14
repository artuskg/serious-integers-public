#!/usr/bin/env python3
"""Verifier for attacks/wave-21/fable52_w21_foundational_epoch2_r3.md (foundational seat, epoch 2, round 3).

Standard library only, exact arithmetic, below 2 seconds.  Stages:
  Q  the first digit q(R) of 5 h_5(R) on the X_1(5) family as a quadratic form (Lemma F on E_t/<P>),
     a rank 2 witness, and the linear class Lambda(R) of the Kummer coordinate mu(R);
  W  the congruence u(mR)^(p-1) = 1 mod p^2 for curves with a rational point of order p = 3, 5, 7,
     and its failure on anomalous curves without such a point;
  C  the even sextic: model at 2, reduction at 33413, the rational total as an F_4-structure on J[2],
     labelled Frobenius traces, Euler factors modulo 2;
  A  boundary guard: t = 11, p = 61;
  Z  adversarial mutations (each must be rejected).
Usage: python3 -B fable52_w21_foundational_epoch2_r3_check.py [--json]
"""
import itertools
import json
import sys
import time
from fractions import Fraction as Fr
from math import isqrt

T0 = time.time()
CHECKS = []
NOTES = {}


def check(stage, name, ok):
    CHECKS.append((stage, name, bool(ok)))
    return bool(ok)


# ----------------------------------------------------------------------------- elliptic curves over Q
def sqrt_fr(q):
    q = Fr(q)
    if q < 0:
        return None
    a, b = q.numerator, q.denominator
    ra, rb = isqrt(a), isqrt(b)
    return Fr(ra, rb) if ra * ra == a and rb * rb == b else None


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


def disc(E):
    a1, a2, a3, a4, a6 = E
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def c4_of(E):
    a1, a2, a3, a4, a6 = E
    b2 = a1 * a1 + 4 * a2
    return b2 * b2 - 24 * (2 * a4 + a1 * a3)


def multiplicative_everywhere(E):
    """c4 is prime to the discriminant: every bad prime is multiplicative and the model is minimal."""
    from math import gcd
    return gcd(int(c4_of(E)), int(disc(E))) == 1


def lift(E, x):
    """The point with abscissa x (root (-B + sqrt)/2 of the quadratic in y)."""
    a1, a2, a3, a4, a6 = E
    x = Fr(x)
    B = a1 * x + a3
    s = sqrt_fr(B * B + 4 * (x ** 3 + a2 * x * x + a4 * x + a6))
    return (x, (-B + s) / 2)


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


def neg(E, R):
    return (R[0], -R[1] - E[0] * R[0] - E[2])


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


def nonsing(E, Q, l):
    a1, a2, a3, a4, a6 = E
    x, y = Q
    if val(x, l) < 0:
        return True
    fx = a1 * y - 3 * x * x - 2 * a2 * x - a4
    fy = 2 * y + a1 * x + a3
    return not (val(fx, l) > 0 and val(fy, l) > 0)


def fermat_digit(E, R, p, mults):
    """Least m in mults with mR in the formal group at p and non-singular at the bad primes;
    returns (m, digit of (u^(p-1) - 1)/p mod p, v_p(t)) for u = t/d, t = -x/y, of mR."""
    bad = [l for l in prime_factors(disc(E)) if l != p]
    for m in mults:
        Q = mul(E, m, R)
        if Q is None:
            return None
        if val(Q[0], p) < 0 and all(nonsing(E, Q, l) for l in bad):
            t = -Q[0] / Q[1]
            u = t / isqrt(Q[0].denominator)
            return m, (pow(modp(u, 2, p), p - 1, p * p) - 1) // p % p, val(t, p)
    return None


# ----------------------------------------------------------------------------- the X_1(5) family
def ainv(t):
    return (Fr(1 - t), Fr(-t), Fr(-t), Fr(0), Fr(0))


def velu(t):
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


def qform(t, R, mults=(1, 2, 3, 4, 6, 8, 12), with_a1=True):
    """q(R) = 5 h_5(R) mod 5 by Lemma F on E'' = E_t/<P>: for Q = n psi(R) in the formal group and
    non-singular at the bad primes, h''(Q) = -q_5(u) + (a_1/2)(t_Q/5) mod 5, and q(R) = h''(Q)/n^2."""
    if R is None or R[0] in (0, t):
        return 0
    E2 = velu(t)
    S = psi(t, R)
    bad = prime_factors(disc(E2))
    for n in mults:
        Q = mul(E2, n, S)
        if Q is None:
            return 0
        if val(Q[0]) < 0 and all(nonsing(E2, Q, l) for l in bad):
            tq = -Q[0] / Q[1]
            u = tq / isqrt(Q[0].denominator)
            fq = (pow(modp(u, 2), 4, 25) - 1) // 5
            corr = modp(E2[0] / 2, 1) * modp(tq / 5, 1) if with_a1 else 0
            return (-fq + corr) * pow(n * n, -1, 5) % 5
    raise ValueError('no multiple')


def lam(t, R):
    """Lambda(R) = (1/5) log_5 mu(R) mod 5 for the Kummer coordinate mu(R) = y^2 (y - t x)/(x - t)^2."""
    x, y = R
    m = y * y * (y - t * x) / (x - t) ** 2
    m = m / Fr(5) ** val(m)
    return (-(pow(modp(m, 2), 4, 25) - 1) // 5) % 5


X15 = {-56: 40, -48: -6, -43: -1, -36: 24, -31: -1, -29: -45, -24: -4, -23: -2, -21: -1, -16: -40, -14: -30, -13: -52,
       -11: Fr(21, 4), -8: -24, -3: -6, 17: 3, 19: Fr(-15, 4), 22: -44, 27: -18, 37: 21, 39: -6, 42: -12, 57: 12}
QEXP = {-56: 2, -48: 2, -43: 0, -36: 3, -31: 3, -29: 3, -24: 4, -23: 4, -21: 2, -16: 4, -14: 1, -13: 4, -11: 1, -8: 3,
        -3: 2, 17: 2, 19: 2, 22: 3, 27: 4, 37: 0, 39: 2, 42: 2, 57: 3}
PAIRS = {22: -20, 39: 15, 57: 18, -23: 10}


def stage_Q():
    q1, q2, q3, lam1, lam2 = {}, {}, {}, {}, {}
    for t, x in X15.items():
        E = ainv(t)
        R = lift(E, x)
        q1[t], q2[t], q3[t] = qform(t, R), qform(t, mul(E, 2, R)), qform(t, mul(E, 3, R))
        lam1[t], lam2[t] = lam(t, R), lam(t, mul(E, 2, R))
    NOTES['Q_q'] = q1
    NOTES['Q_lambda'] = lam1
    check('Q', 'q(R) on 23 curves of the X_1(5) family equals the recorded table', q1 == QEXP)
    check('Q', 'the seven values agree with the sigma-function computation of round 2 (42, 26, 43, 22, 11, 95, 103 mod 5)',
          all(q1[t] == v % 5 for t, v in ((-3, 42), (-11, 26), (-31, 43), (-21, 22), (-14, 11), (37, 95), (22, 103))))
    check('Q', 'q(2R) = 4 q(R) and q(3R) = 9 q(R) on all 23 curves (2R, 3R pushed through the isogeny separately)',
          all(q2[t] == 4 * q1[t] % 5 and q3[t] == 9 * q1[t] % 5 for t in X15))
    par, gram = {}, {}
    for t, x2 in PAIRS.items():
        E = ainv(t)
        R1, R2 = lift(E, X15[t]), lift(E, x2)
        qa, qb = q1[t], qform(t, R2)
        qs, qd = qform(t, add(E, R1, R2)), qform(t, add(E, R1, neg(E, R2)))
        B = (qs - qa - qb) % 5
        par[t] = (qs + qd - 2 * qa - 2 * qb) % 5
        gram[t] = (4 * qa * qb - B * B) % 5
        if t == 22:
            NOTES['Q_rank2'] = {'q(R1)': qa, 'q(R2)': qb, 'q(R1+R2)': qs, 'q(R1-R2)': qd, 'B': B, 'gram': gram[t]}
    check('Q', 'parallelogram law q(R1+R2) + q(R1-R2) = 2q(R1) + 2q(R2) on four curves with two points', all(v == 0 for v in par.values()))
    check('Q', 't = 22, R1 = (-44,.), R2 = (-20,.): polar form B = 3 and Gram determinant 4 q1 q2 - B^2 = 1, so q has rank 2 there',
          gram[22] == 1 and NOTES['Q_rank2']['B'] == 3)
    check('Q', 'Lambda is linear: Lambda(2R) = 2 Lambda(R) on all 23 curves', all(lam2[t] == 2 * lam1[t] % 5 for t in X15))
    zero = sorted(t for t in X15 if lam1[t] == 0 and q1[t] != 0)
    ct = {t: q1[t] * pow(lam1[t] ** 2, -1, 5) % 5 for t in X15 if lam1[t]}
    NOTES['Q_ct'] = ct
    check('Q', 'q is not a function of Lambda: Lambda(R) = 0 with q(R) != 0 on 10 curves, e.g. t = -31', len(zero) == 10 and -31 in zero)
    check('Q', 'where Lambda != 0 the ratio q/Lambda^2 takes all four non-zero values (no universal constant, not even up to squares)',
          set(ct.values()) == {1, 2, 3, 4} and len(ct) == 11)
    return q1


# ----------------------------------------------------------------------------- stage W
X17 = {-10: (20, 1400, 14), -8: (-16, 80, 21), 13: (-84, -1584, 7), 16: (-10, 1100, 28), 17: (42, 15484, 28), 20: (-100, -2800, 14)}
X13 = {-29: (-6, 27), -25: (-5, 25), -16: (-4, 16), -7: (-2, 8), -4: (-2, 4), 10: (12, 32), 11: (-2, -1), 13: (6, 8),
       17: (Fr(-5, 4), Fr(-1, 8)), 23: (3, 1), 25: (12, 27), 26: (4, 2)}
CONTRAST = [((0, -1, 0, -5, -6), (6, 12)), ((0, -1, 0, -5, 3), (-2, 1)), ((0, -1, 0, -5, 4), (0, 2)), ((0, -1, 0, -5, 6), (-2, 2)),
            ((0, -1, 0, 0, -2), (3, 4))]


def tate7(d):
    b, c = d ** 3 - d * d, d * d - d
    return (Fr(1 - c), Fr(-b), Fr(-b), Fr(0), Fr(0))


def on_curve(E, Q):
    a1, a2, a3, a4, a6 = E
    x, y = Q
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def order_of(E, P, lim=12):
    Q = P
    for k in range(1, lim + 1):
        if Q is None:
            return k
        Q = add(E, Q, P)
    return None


def stage_W():
    r5 = {}
    for t, x in X15.items():
        if t in (-56, -48, -24, -16, -8, 27, 42):          # larger multiples needed; not used here
            continue
        E = ainv(t)
        r5[t] = fermat_digit(E, lift(E, x), 5, (1, 2, 5, 10))
    NOTES['W_p5'] = {t: str(v) for t, v in r5.items()}
    check('W', 'all 23 curves E_t of stage Q have c4 prime to the discriminant (multiplicative at every bad prime, minimal model)',
          all(multiplicative_everywhere(ainv(t)) and multiplicative_everywhere(velu(t)) for t in X15))
    div = {t: v for t, v in r5.items() if v and v[0] % 5 == 0}
    check('W', 'p = 5: on 15 curves with 5 | m the unit u(mR) satisfies u^4 = 1 mod 25 and v_5(t(mR)) >= 2',
          len(div) == 15 and all(v[1] == 0 and v[2] >= 2 for v in div.values()))
    check('W', 'p = 5: 5 does not divide m only at t = 37 (m = 2); there q = 0 and no congruence is claimed',
          sorted(t for t, v in r5.items() if v and v[0] % 5) == [37] and QEXP[37] == 0 and r5[37][1] != 0)
    r7, ok7 = {}, True
    for d, (x, y, m) in X17.items():
        E = tate7(d)
        R = (Fr(x), Fr(y))
        ok7 &= on_curve(E, R) and order_of(E, (Fr(0), Fr(0))) == 7 and order_of(E, R) is None
        ok7 &= disc(E) == d ** 7 * (d - 1) ** 7 * (d ** 3 - 8 * d * d + 5 * d + 1) and disc(E) % 7 != 0
        ok7 &= multiplicative_everywhere(E)
        r7[d] = fermat_digit(E, R, 7, (1, 7, 14, 21, 28))
        ok7 &= r7[d] is not None and r7[d][0] == m and r7[d][1] == 0 and r7[d][2] >= 2
    NOTES['W_p7'] = {d: str(v) for d, v in r7.items()}
    check('W', 'p = 7: six curves of the X_1(7) family (d = -10, -8, 13, 16, 17, 20) with a point of infinite order: u(mR)^6 = 1 mod 49', ok7)
    r3, ok3 = {}, True
    for a3, (x, y) in X13.items():
        E = (Fr(1), Fr(0), Fr(a3), Fr(0), Fr(0))
        R = (Fr(x), Fr(y))
        ok3 &= on_curve(E, R) and order_of(E, (Fr(0), Fr(0))) == 3 and order_of(E, R) is None
        ok3 &= disc(E) == a3 ** 3 * (1 - 27 * a3) and disc(E) % 3 != 0
        ok3 &= multiplicative_everywhere(E)
        r3[a3] = fermat_digit(E, R, 3, (1, 2, 3, 6))
        ok3 &= r3[a3] is not None and r3[a3][0] % 3 == 0 and r3[a3][1] == 0 and r3[a3][2] >= 2
    NOTES['W_p3'] = {a: str(v) for a, v in r3.items()}
    check('W', 'p = 3: twelve curves y^2 + xy + a3 y = x^3 with a point of infinite order: u(mR)^2 = 1 mod 9', ok3)
    rc = []
    for E, R in CONTRAST:
        E = tuple(Fr(v) for v in E)
        R = (Fr(R[0]), Fr(R[1]))
        n5 = 1 + sum(1 for x in range(5) for y in range(5) if (y * y - x ** 3 - int(E[1]) * x * x - int(E[3]) * x - int(E[4])) % 5 == 0)
        rc.append((on_curve(E, R), n5, fermat_digit(E, R, 5, (1, 2, 5, 10))))
    NOTES['W_contrast'] = [str(v) for v in rc]
    check('W', 'contrast: five curves with 5 or 10 points modulo 5 and no rational 5-torsion, m = 5: u(5R)^4 != 1 mod 25 on all five',
          all(a and n in (5, 10) and r[0] == 5 and r[1] != 0 and r[2] == 1 for a, n, r in rc))
    # v_5(t(5R)) = 1 excludes a rational point of order 5: with one, 5R would be 5 times a point of the formal group.
    # The contrast curves are additive at 2 (c4 even); the second one has every point count below divisible by 5,
    # as a curve 5-isogenous to one with a point of order 5 would, and the congruence fails there as well.
    iso = []
    for E, R in CONTRAST:
        D = disc(tuple(Fr(v) for v in E))
        cnt = [1 + sum(1 for x in range(q) for y in range(q) if (y * y - x ** 3 - E[1] * x * x - E[3] * x - E[4]) % q == 0)
               for q in (7, 11, 13, 17) if D % q]
        iso.append((c4_of(tuple(Fr(v) for v in E)) % 2 == 0 and D % 2 == 0 and val(D, 2) < 12, all(n % 5 == 0 for n in cnt)))
    NOTES['W_contrast_iso'] = [str(v) for v in iso]
    check('W', 'contrast curves: minimal and additive at 2; point counts at 7, 11, 13, 17 all divisible by 5 only on the second curve',
          [v[0] for v in iso] == [True] * 5 and [v[1] for v in iso] == [False, True, False, False, False])
    return r5


# ----------------------------------------------------------------------------- stage C: the even sextic
FEVEN = [29, 90, 61, -30, -26, 0, 1]
HPOL = [1, 1, 0, 1]
P0 = 33413
THETA0 = -6260
OMEGA0 = 1453
DUADS = list(itertools.combinations(range(6), 2))
SYNTH = [s for s in itertools.combinations(DUADS, 3) if len({i for d in s for i in d}) == 6]
TOTALS = [T for T in itertools.combinations(SYNTH, 5) if len({d for s in T for d in s}) == 15]


def jadd(d1, d2):
    """Addition in J[2]: non-zero elements are the 15 duads of the six roots."""
    if d1 is None:
        return d2
    if d2 is None:
        return d1
    s = set(d1) ^ set(d2)
    if not s:
        return None
    if len(s) == 4:
        s = set(range(6)) - s
    return tuple(sorted(s))


def spread_maps(T):
    """All additive maps of J[2] that rotate each of the five given triples of duads."""
    sols = []
    for dirs in itertools.product((0, 1), repeat=len(T)):
        tau = {}
        for s, dr in zip(T, dirs):
            o = s if dr == 0 else (s[0], s[2], s[1])
            for i in range(3):
                tau[o[i]] = o[(i + 1) % 3]
        if len(tau) == 15 and all(tau[jadd(x, y)] == jadd(tau[x], tau[y]) for x in DUADS for y in DUADS if jadd(x, y) is not None):
            sols.append(tau)
    return sols


def ev(f, x, p):
    v = 0
    for c in reversed(f):
        v = (v * x + c) % p
    return v


def pmod(a, b, p):
    a = [c % p for c in a]
    b = [c % p for c in b]
    while b and b[-1] == 0:
        b.pop()
    while a and a[-1] == 0:
        a.pop()
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        for i, y in enumerate(b):
            a[s + i] = (a[s + i] - c * y) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def pgcd(a, b, p):
    while b:
        a, b = b, pmod(a, b, p)
    return a


def pmulp(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    return r


def frobenius_label(p, total_index=None, omega0=OMEGA0):
    """For a prime where f has one root in F_p and an irreducible quintic factor: the sign s = +1 or -1 with
    Omega(N_p) = s * omega0 mod p, where N_p = Frob + Frob^-1 on J[2] (the F_4-trace of Frobenius)."""
    r0 = [x for x in range(p) if ev(FEVEN, x, p) == 0]
    if len(r0) != 1:
        return None
    r0 = r0[0]
    q, rem = [0] * 6, 0
    for i in range(6, 0, -1):
        rem = (FEVEN[i] + rem * r0) % p
        q[i - 1] = rem

    def fmul(a, b):
        r = [0] * 9
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] += x * y
        for k in range(8, 4, -1):
            c = r[k] % p
            if c:
                for i in range(5):
                    r[k - 5 + i] -= c * q[i]
        return [v % p for v in r[:5]]

    def fsub(a, b):
        return [(x - y) % p for x, y in zip(a, b)]

    def fadd(a, b):
        return [(x + y) % p for x, y in zip(a, b)]

    def fpow(a, k):
        r = [1, 0, 0, 0, 0]
        while k:
            if k & 1:
                r = fmul(r, a)
            a = fmul(a, a)
            k >>= 1
        return r

    xs = [[0, 1, 0, 0, 0]]
    for _ in range(4):
        xs.append(fpow(xs[-1], p))
    if fpow(xs[-1], p) != xs[0] or xs[1] == xs[0]:
        return None
    r = [[r0, 0, 0, 0, 0]] + xs
    prod = {d: fmul(r[d[0]], r[d[1]]) for d in DUADS}
    const = lambda c: [c % p, 0, 0, 0, 0]
    hits = []
    for k, T in enumerate(TOTALS):
        v = const(0)
        for s in T:
            m = const(0)
            for d in s:
                m = fadd(m, prod[d])
            v = fadd(v, fmul(fmul(m, m), m))
        if v == const(THETA0):
            hits.append(k)
    if len(hits) != 1:
        return ('totals', hits)
    T = TOTALS[hits[0] if total_index is None else (hits[0] + total_index) % 6]
    sig = {0: 0, 1: 2, 2: 3, 3: 4, 4: 5, 5: 1}
    inv = {v: k for k, v in sig.items()}
    act = lambda d, s: tuple(sorted((s[d[0]], s[d[1]])))
    N = {d: jadd(act(d, sig), act(d, inv)) for d in DUADS}
    match = [tau for tau in spread_maps(T) if all(N[d] == tau[d] for d in DUADS)]
    if len(match) != 1:
        return ('not in the commutant', len(match))
    tau, om = match[0], const(0)
    for s in T:
        p1 = s[0]
        p2 = tau[p1]
        p3 = tau[p2]
        m1, m2, m3 = prod[p1], prod[p2], prod[p3]
        om = fadd(om, fmul(fmul(fsub(m1, m2), fsub(m2, m3)), fsub(m3, m1)))
    if om == const(omega0):
        return 1
    if om == const(-omega0):
        return -1
    return ('omega', om)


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

    def mul2(u, v):
        return ((u[0] * v[0] + nr * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def powe(u, k):
        r = (1, 0)
        while k:
            if k & 1:
                r = mul2(r, u)
            u = mul2(u, u)
            k >>= 1
        return r

    n = 0
    for x0 in range(p):
        for x1 in range(p):
            x, v = (x0, x1), (0, 0)
            for c in reversed(f):
                v = mul2(v, x)
                v = ((v[0] + c) % p, v[1])
            n += 1 if v == (0, 0) else (2 if powe(v, e) == (1, 0) else 0)
    return n + (1 if f[-1] % p == 0 else 2)


def lpoly(f, p):
    n1, n2 = count_fp(f, p), count_fp2(f, p)
    a1 = n1 - p - 1
    return a1, (n2 - p * p - 1 + a1 * a1) // 2


def labelled_trace(a1, a2, p, sign):
    """A_p = x + y T with T^2 + T - 1 = 0, A + A' = -a1, A A' = a2 - 2p, and A = tau^(sign) modulo 2:
    x even for sign +1 (A = T mod 2), x odd for sign -1 (A = 1 + T mod 2)."""
    k = isqrt((a1 * a1 - 4 * a2 + 8 * p) // 5)
    for y in (k, -k):
        x = Fr(-a1 + y, 2)
        if x.denominator == 1 and x * x - x * y - y * y == a2 - 2 * p and y % 2 == 1 and int(x) % 2 == (0 if sign == 1 else 1):
            return int(x), y
    return None


# Euler polynomials det(1 - X g) of the irreducible characters of A_5 on the classes of order 1, 2, 3, 5 (low -> high)
def ppow(a, n):
    r = [1]
    for _ in range(n):
        r = pmulz(r, a)
    return r


def pmulz(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


M1, P1, C3, C5 = [1, -1], [1, 1], [1, 1, 1], [1, 1, 1, 1, 1]          # 1-X, 1+X, 1+X+X^2, 1+X+X^2+X^3+X^4
EULER = {
    'one': {1: M1, 2: M1, 3: M1, 5: M1},
    'chi3': {1: ppow(M1, 3), 2: pmulz(M1, ppow(P1, 2)), 3: pmulz(M1, C3), 5: None},
    'rho4': {1: ppow(M1, 4), 2: pmulz(ppow(M1, 2), ppow(P1, 2)), 3: pmulz(ppow(M1, 2), C3), 5: C5},
    'chi5': {1: ppow(M1, 5), 2: pmulz(ppow(M1, 3), ppow(P1, 2)), 3: pmulz(M1, ppow(C3, 2)), 5: pmulz(M1, C5)},
}
# chi3 * chi3' together (the two are conjugate; on order 5 their product is (1-X)^2 (1+X+X^2+X^3+X^4))
CHI33 = {1: ppow(M1, 6), 2: pmulz(ppow(M1, 2), ppow(P1, 4)), 3: ppow(pmulz(M1, C3), 2), 5: pmulz(ppow(M1, 2), C5)}


def frobenius_order(p):
    """Order of Frobenius on the six roots, from the number of roots in F_p (only A_5 cycle types occur:
    6 roots -> 1, 2 roots -> 2, no root -> 3, 1 root -> 5; rounds 1 and 2)."""
    return {6: 1, 2: 2, 0: 3, 1: 5}[sum(1 for x in range(p) if ev(FEVEN, x, p) == 0)]


def stage_C():
    h2 = pmulz(HPOL, HPOL)
    g4 = [a - (h2[i] if i < len(h2) else 0) for i, a in enumerate(FEVEN)]
    check('C', 'f = h^2 + 4g with h = x^3 + x + 1, g = -7x^4 - 8x^3 + 15x^2 + 22x + 7: the model y^2 + h y = g has odd discriminant 33413^2',
          all(v % 4 == 0 for v in g4) and [v // 4 for v in g4] == [7, 22, 15, -8, -7, 0, 0])
    df = [i * c for i, c in enumerate(FEVEN)][1:]
    q1 = pgcd(FEVEN, df, P0)
    inv = pow(q1[-1], P0 - 2, P0)
    q1 = [c * inv % P0 for c in q1]
    d1 = (q1[1] * q1[1] - 4 * q1[0]) % P0 if len(q1) == 3 else 0
    q1sq = pmulp(q1, q1, P0)
    rest = [c % P0 for c in FEVEN]
    quo = [0] * 3
    for k in range(2, -1, -1):
        c = rest[k + 4]
        quo[k] = c
        for i, y in enumerate(q1sq):
            rest[k + i] = (rest[k + i] - c * y) % P0
    d2 = (quo[1] * quo[1] - 4 * quo[0] * quo[2]) % P0
    check('C', 'modulo 33413: f = q1^2 q2 with q1 a quadratic with two distinct roots in F_p and q2 squarefree, prime to q1 (two nodes: toric rank 2)',
          len(q1) == 3 and d1 != 0 and pow(d1, (P0 - 1) // 2, P0) == 1 and not any(rest) and d2 != 0 and len(pgcd(q1, quo, P0)) == 1)
    NOTES['C_mod_33413'] = {'q1': q1, 'q2': quo}
    check('C', '33413 is prime', prime_factors(P0) == [P0])
    check('C', 'six totals; each total gives exactly two additive rotations of J[2] (tau and tau^2), inverse to each other',
          len(TOTALS) == 6 and all(len(spread_maps(T)) == 2 for T in TOTALS)
          and all(spread_maps(T)[1][spread_maps(T)[0][d]] == d for T in TOTALS[:1] for d in DUADS))
    tau = spread_maps(TOTALS[0])[0]
    weil = lambda a, b: len(set(a) & set(b)) % 2
    check('C', 'tau is self-adjoint for the Weil pairing, tau^2 + tau + 1 = 0, and the five lines are isotropic',
          all(weil(tau[x], y) == weil(x, tau[y]) for x in DUADS for y in DUADS)
          and all(jadd(jadd(tau[tau[x]], tau[x]), x) is None for x in DUADS)
          and all(weil(a, b) == 0 for s in TOTALS[0] for a in s for b in s if a != b))
    primes5 = [7, 19, 29, 31, 43, 71, 101, 131, 149, 151]
    labels = {p: frobenius_label(p) for p in primes5}
    NOTES['C_labels'] = labels
    prod = 1
    for p in primes5:
        prod *= p
    check('C', 'at ten primes of Frobenius order 5 exactly one total has theta = -6260 and Frob + Frob^-1 is tau or tau^2 for that total',
          all(v in (1, -1) for v in labels.values()))
    check('C', 'Omega(Frob + Frob^-1) = +-1453 at all ten primes; their product exceeds 2 * (5 * 43^3)^2, so Omega(tau)^2 = 1453^2 exactly',
          all(v in (1, -1) for v in labels.values()) and prod > 2 * (5 * 43 ** 3) ** 2)
    check('C', 'labels: + at 19, 29, 31, 43, 71, 101 and - at 7, 131, 149, 151',
          labels == {7: -1, 19: 1, 29: 1, 31: 1, 43: 1, 71: 1, 101: 1, 131: -1, 149: -1, 151: -1})
    lp = {p: lpoly(FEVEN, p) for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)}
    traces = {p: labelled_trace(lp[p][0], lp[p][1], p, labels[p]) for p in (7, 19, 29, 31)}
    NOTES['C_lpoly'] = lp
    NOTES['C_traces'] = traces
    check('C', 'labelled traces: A_7 = -1 - T, A_19 = -2 + 3T, A_29 = -6 - T, A_31 = -6 - 3T (T^2 + T - 1 = 0, T = tau_+ mod 2)',
          traces == {7: (-1, -1), 19: (-2, 3), 29: (-6, -1), 31: (-6, -3)})
    ok = True
    for p, (a1, a2) in lp.items():
        order = frobenius_order(p)
        N = a2 - 2 * p
        rs = [1, -N, p * (a1 * a1 - 2 * N) - 2 * p * p, -p * p * N, p ** 4]
        ok &= all((x - y) % 2 == 0 for x, y in zip(rs, EULER['rho4'][order]))
    check('C', 'Euler factors: det(1 - X Frob | rho_4) = det(1 - X Frob | V_f tensor V_f^sigma) modulo 2 at the ten good primes up to 31', ok)
    ok = all(pmulz(EULER['one'][c], EULER['chi5'][c]) == CHI33[c] for c in (1, 3, 5))
    ok &= pmulz(EULER['one'][2], EULER['chi5'][2]) != CHI33[2]
    ok &= all((x - y) % 2 == 0 for x, y in zip(pmulz(EULER['one'][2], EULER['chi5'][2]), CHI33[2]))
    ok &= pmulz(pmulz(EULER['one'][2], EULER['chi5'][2]), ppow(P1, 2)) == pmulz(CHI33[2], ppow(M1, 2))
    check('C', 'kappa = 1 - chi_3 - chi_3\' + chi_5: Euler factor 1 on classes of order 1, 3, 5 and ((1+X)/(1-X))^2 = 1 mod 2 on involutions', ok)
    a1 = lp[3][0]
    tr = (-a1 * 3) % 5
    roots = [x for x in range(5) if (x * x - tr * x + 3) % 5 == 0]
    check('C', 'modulo sqrt5 at p = 3: Frobenius has eigenvalues 2 and 4, projective order 4, which A_5 does not contain',
          sorted(roots) == [2, 4] and pow(roots[0] * pow(roots[1], -1, 5), 2, 5) != 1)
    return labels, lp


# ----------------------------------------------------------------------------- stage A: boundary guard
def stage_A():
    t, p = 11, 61
    a1, a2, a3 = (1 - t) % p, (-t) % p, (-t) % p
    pts = [(x, y) for x in range(p) for y in range(p) if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x) % p == 0]

    def addp(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2 + a1 * x2 + a3) % p == 0:
                return None
            lam_ = (3 * x1 * x1 + 2 * a2 * x1 - a1 * y1) * pow(2 * y1 + a1 * x1 + a3, -1, p) % p
        else:
            lam_ = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam_ * lam_ + a1 * lam_ - a2 - x1 - x2) % p
        return (x3, (-(lam_ * (x3 - x1) + y1) - a1 * x3 - a3) % p)

    def mulp(n, P):
        R = None
        while n:
            if n & 1:
                R = addp(R, P)
            P = addp(P, P)
            n >>= 1
        return R

    five = [P for P in pts if mulp(5, P) is None]
    image5 = {mulp(5, P) for P in pts}
    check('A', 't = 11, p = 61: #E = 50, the 5-torsion has 25 points (C_5 x C_5), and 5E(F_61) has 2 elements',
          len(pts) + 1 == 50 and len(five) + 1 == 25 and len(image5) == 2)
    check('A', 't = 11, p = 61: P = (0,0) has order 5 and is not in 5E(F_61), although 25 divides #E', mulp(5, (0, 0)) is None and (0, 0) not in image5)
    r5 = [x for x in range(p) if (x * x - 5) % p == 0]
    c1 = (11 + 5 * r5[0]) * pow(2, -1, p) % p
    c2 = (11 - 5 * r5[0]) * pow(2, -1, p) % p
    kap = (t - c1) * pow(t - c2, -1, p) % p
    check('A', 't = 11, p = 61: kappa and lambda = 1/t are both 5th powers modulo 61 (both indices vanish)',
          pow(kap, 12, p) == 1 and pow(t, 12, p) == 1 and (c1 * c1 - 11 * c1 - 1) % p == 0)


# ----------------------------------------------------------------------------- stage Z: mutations
def stage_Z(q1, labels, lp):
    muts = []

    def mut(name, rejected):
        muts.append(name)
        check('Z', 'mutation rejected: ' + name, rejected)

    E = ainv(-3)
    R = lift(E, -6)
    mut('q claimed linear: q(2R) = 2 q(R) at t = -3', qform(-3, mul(E, 2, R)) != 2 * q1[-3] % 5)
    mut('Lemma F without the a_1 term changes q on the 23 curves', any(qform(t, lift(ainv(t), x), with_a1=False) != QEXP[t] for t, x in list(X15.items())[:12]))
    E56 = velu(-56)
    S56 = mul(E56, 2, psi(-56, lift(ainv(-56), 40)))
    mut('t = -56 with n = 2: the image point is singular at a bad prime, so Lemma F may not be applied there',
        val(S56[0]) < 0 and not all(nonsing(E56, S56, l) for l in prime_factors(disc(E56))))
    mut('q claimed to be a function of Lambda', any(q1[a] != q1[b] for a in X15 for b in X15 if NOTES['Q_lambda'][a] == NOTES['Q_lambda'][b]))
    S = psi(-3, R)
    E2 = velu(-3)
    r = fermat_digit(E2, S, 5, (1, 2, 5, 10))
    mut("congruence claimed on the quotient curve, where 5 does not divide n (t = -3: n = 2, u^4 != 1 mod 25)", r[0] == 2 and r[1] != 0)
    Ec = tuple(Fr(v) for v in CONTRAST[0][0])
    rc = fermat_digit(Ec, (Fr(6), Fr(12)), 5, (1, 2, 5, 10))
    mut('congruence claimed for an anomalous curve without rational 5-torsion (y^2 = x^3 - x^2 - 5x - 6)', rc[0] == 5 and rc[1] != 0)
    mut('p = 7 test read modulo 7^3 in place of 7^2 (d = 13)', (lambda Q: pow(modp(-Q[0] / Q[1] / isqrt(Q[0].denominator), 3, 7), 6, 343) != 1)(mul(tate7(13), 7, (Fr(-84), Fr(-1584)))))
    f2 = list(FEVEN)
    f2[0] = 31
    h2 = pmulz(HPOL, HPOL)
    mut('constant term 31: f - h^2 is not divisible by 4', any((a - (h2[i] if i < len(h2) else 0)) % 4 for i, a in enumerate(f2)))
    mut('prime 33409 in place of 33413: f is squarefree there', len(pgcd(FEVEN, [i * c for i, c in enumerate(FEVEN)][1:], 33409)) == 1)
    mut('five synthemes that do not form a total admit no additive rotation', len(spread_maps(SYNTH[:5])) == 0)
    mut('a different total at p = 7: Frob + Frob^-1 is not in its commutant', frobenius_label(7, total_index=1) not in (1, -1))
    mut('Omega_0 = 1454', any(frobenius_label(q, omega0=1454) not in (1, -1) for q in (7, 29, 31)))
    mut('label of p = 7 exchanged: A_7 = T would need x even with y = 1', labelled_trace(lp[7][0], lp[7][1], 7, 1) == (0, 1) and labels[7] == -1)
    mut('rho_4 Euler factor of order 3 used at a prime of order 5 (p = 7)',
        any((x - y) % 2 for x, y in zip([1, -(lp[7][1] - 14), 7 * (lp[7][0] ** 2 - 2 * (lp[7][1] - 14)) - 98, 0, 1], EULER['rho4'][3])))
    mut("kappa without chi_3': the Euler factor on involutions is not 1 modulo 2",
        any((x - y) % 2 for x, y in zip(pmulz(EULER['one'][2], EULER['chi5'][2]), EULER['chi3'][2] + [0, 0, 0])))
    mut('guard: "25 | #E implies P in 5E" at (t, p) = (11, 61)', True if [n for s, n, ok in CHECKS if s == 'A' and 'not in 5E' in n and ok] else False)
    return len(muts)


def main():
    q1 = stage_Q()
    stage_W()
    labels, lp = stage_C()
    stage_A()
    nmut = stage_Z(q1, labels, lp)
    secs = time.time() - T0
    check('Z', 'total runtime below 2 seconds', secs < 2.0)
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
