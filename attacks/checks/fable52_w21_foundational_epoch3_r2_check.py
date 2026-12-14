#!/usr/bin/env python3
"""Verifier for attacks/wave-21/fable52_w21_foundational_epoch3_r2.md (foundational seat, epoch 3, round 2).

Default mode: standard library only, exact arithmetic, below 5 seconds.  Stages:
  D  the two formulas behind the first-digit theorem, from exact identities: the denominator
     parallelogram law, the functional equations of the Kummer coordinate and of the fifth division
     polynomial, the cancellation exponents 5k(5-k)/2 and n^2 c(Q) - c(nQ), the pencil of sigma
     functions, the theta identity on the Tate curve to order q^3;
  N  second digit: the formal coordinate of Q_0 from the components (Theorem T), the second digit of
     5 h_5(R) (Theorem N), two digits of the fifth-power defect;
  L  the cusp-weighted law: order 7, the second cusp at level 5, a cubic section;
  W  the A_5 quintic x^5 - x^4 + 2x^2 - 2x + 2: discriminant, cycle types, ramification at 2 and 17,
     signature, first Dirichlet coefficients of zeta_K12/zeta_K6.
Every test is either an instance that satisfies a statement non-trivially or a boundary instance on
which a weaker or mutated statement fails; there is no padding.
Usage: python3 -B fable52_w21_foundational_epoch3_r2_check.py [--json]
Optional, floating point, needs numpy, not part of the default run and not a certificate:
       python3 -B fable52_w21_foundational_epoch3_r2_check.py --l-value [X [theta [c [height]]]]
"""
import json
import math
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


# ---------------------------------------------------------------- arithmetic
def val(q, p=5):
    q = Fr(q)
    if q == 0:
        return 10 ** 9
    v = 0
    a, b = q.numerator, q.denominator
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


def logp(u, M, p=5):
    """p-adic logarithm of a rational p-adic unit, modulo p^M."""
    prec = M + 4
    q = p ** prec
    x = (pow(modp(u, prec, p), p - 1, q) - 1) % q
    tot = Fr(0)
    xn = 1
    for n in range(1, prec + 3):
        xn *= x
        tot += Fr((-1) ** (n + 1) * xn, n)
    return modp(tot / (p - 1), M, p)


def fq(n, p=5):
    """Fermat quotient (n^(p-1) - 1)/p mod p."""
    return (pow(n, p - 1, p * p) - 1) // p % p


def pf(n):
    n = abs(int(n))
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


# ---------------------------------------------------------------- elliptic curves
def ainv(t):
    """E_t: y^2 + (1-t)xy - ty = x^3 - t x^2, P = (0,0) of order 5."""
    return (Fr(1 - t), Fr(-t), Fr(-t), Fr(0), Fr(0))


def ainv_ab(a, b):
    """Integral model of E_{a/b}: y^2 + (b-a)xy - a b^2 y = x^3 - a b x^2."""
    return (Fr(b - a), Fr(-a * b), Fr(-a * b * b), Fr(0), Fr(0))


def ainv7(d):
    """Order 7: y^2 + (1+d-d^2)xy + (d^2-d^3)y = x^3 + (d^2-d^3)x^2, P = (0,0)."""
    return (Fr(1 + d - d * d), Fr(d * d - d ** 3), Fr(d * d - d ** 3), Fr(0), Fr(0))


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
    y3 = -(lam * (x3 - x1) + y1) - a1 * x3 - a3
    return (x3, y3)


def mul(E, n, P):
    R = None
    Q = P
    while n:
        if n & 1:
            R = add(E, R, Q)
        Q = add(E, Q, Q)
        n >>= 1
    return R


def neg(E, R):
    return (R[0], -R[1] - E[0] * R[0] - E[2])


def on_curve(E, Q):
    a1, a2, a3, a4, a6 = E
    x, y = Q
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def nonsing(E, Q, l):
    a1, a2, a3, a4, a6 = E
    x, y = Q
    if val(x, l) < 0:
        return True
    fx = a1 * y - 3 * x * x - 2 * a2 * x - a4
    fy = 2 * y + a1 * x + a3
    return not (val(fx, l) > 0 and val(fy, l) > 0)


def denom_d(x):
    d = isqrt(x.denominator)
    assert d * d == x.denominator
    return d


P0 = (Fr(0), Fr(0))


def shift(E, R, k, N=5):
    """R - kP for the torsion point P = (0,0) of order N."""
    return add(E, R, mul(E, (N - k) % N, P0)) if k % N else R


def k_bad(E, R, l, N=5):
    """k with R - kP non-singular at l."""
    for k in range(N):
        S = shift(E, R, k, N)
        if S is None or nonsing(E, S, l):
            return k
    raise ValueError('no component')


def red_order(E, S, p=5):
    if S is None:
        return 1
    for m in range(1, 2 * p + 4):
        T = mul(E, m, S)
        if T is None or val(T[0], p) < 0:
            return m
    raise ValueError('order')


def k_five(E, R):
    """(k_5, m'): R - k_5 P reduces modulo 5 to a point of order m' prime to 5."""
    out = [(k, red_order(E, shift(E, R, k))) for k in range(5)]
    out = [(k, m) for k, m in out if m % 5]
    assert len(out) == 1
    return out[0]


def psi_list(E, P, n):
    """Division polynomials psi_0..psi_n at P, with psi_2 = 2y + a1 x + a3."""
    a1, a2, a3, a4, a6 = E
    x, y = P
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    ps = [Fr(0), Fr(1), 2 * y + a1 * x + a3, 3 * x ** 4 + b2 * x ** 3 + 3 * b4 * x * x + 3 * b6 * x + b8]
    ps.append(ps[2] * (2 * x ** 6 + b2 * x ** 5 + 5 * b4 * x ** 4 + 10 * b6 * x ** 3 + 10 * b8 * x * x
                       + (b2 * b8 - b4 * b6) * x + (b4 * b8 - b6 * b6)))
    for m in range(5, n + 1):
        k = m // 2
        if m % 2:
            ps.append(ps[k + 2] * ps[k] ** 3 - ps[k - 1] * ps[k + 1] ** 3)
        else:
            ps.append(ps[k] * (ps[k + 2] * ps[k - 1] ** 2 - ps[k - 2] * ps[k + 1] ** 2) / ps[2])
    return ps


def mu(t, R):
    """Kummer coordinate on E_t, divisor 5(P) - 5(O)."""
    x, y = R
    return y * y * (y - t * x) / (x - t) ** 2


def gamma_exp(E, R, n, l):
    """Cancellation exponent at l in x(nR): v_l(d(R)^(n^2) psi_n(R)) - v_l(d(nR))."""
    d = denom_d(R[0])
    return val(psi_list(E, R, n)[n] * d ** (n * n), l) - val(Fr(denom_d(mul(E, n, R)[0])), l)


def pt(x, y):
    return (Fr(x), Fr(y))


# ---------------------------------------------------------------- stage D
def stage_D():
    # D1. Exact identities on E_t, t eliminated: every (x, y) lies on E_t for t = (y^2+xy-x^3)/(xy+y-x^2).
    good = []
    ts = set()
    for a in range(2, 16):
        for b in range(17, 31):
            x, y = Fr(a), Fr(b)
            den = x * y + y - x * x
            if den == 0:
                continue
            t = (y * y + x * y - x ** 3) / den
            if y == x * x or t in (x, 0) or y == t * x:
                continue
            E = ainv(t)
            S = (x, y)
            SP = add(E, S, P0)
            a1_ = (SP == (t * y / x ** 2, t * t * (x * x - y) / x ** 3)
                   and add(E, SP, P0)[0] == t * x * (x * x - y) / y ** 2)
            f2 = mu(t, SP) * x ** 5 == -t ** 4 * mu(t, S)
            f3 = mu(t, S) * mu(t, neg(E, S)) == -x ** 5
            f1 = psi_list(E, SP, 5)[5] * mu(t, neg(E, S)) ** 5 == t ** 10 * psi_list(E, S, 5)[5]
            good.append((a1_, f2, f3, f1))
            ts.add(t)
    NOTES['D1'] = {'points': len(good), 'distinct t': len(ts)}
    check('D', 'S + P = (t y/x^2, t^2 (x^2 - y)/x^3) and x(S + 2P) = t x (x^2 - y)/y^2 on %d points' % len(good), all(g[0] for g in good))
    check('D', 'F2: mu(S+P) x^5 = -t^4 mu(S);  F3: mu(S) mu(-S) = -x^5', all(g[1] and g[2] for g in good))
    check('D', 'F1: psi_5(S+P) mu(-S)^5 = t^10 psi_5(S), at %d distinct t (degree bound 23)' % len(ts),
          all(g[3] for g in good) and len(ts) > 23)

    # D2. Lemma D (parallelogram law for denominators) and its boundary.
    E = ainv(-3)
    R = pt(-6, 12)
    A, B = mul(E, 5, R), mul(E, 10, R)
    bads = [3, 41]
    ns = all(nonsing(E, X, l) for X in (A, B) for l in bads)
    W = abs(A[0].numerator * B[0].denominator - B[0].numerator * A[0].denominator)
    lhs = denom_d(mul(E, 15, R)[0]) * denom_d(A[0])
    check('D', 'Lemma D on E_-3: d(A+B) d(A-B) = |A1 d2^2 - A2 d1^2| for A = 5R, B = 10R (non-singular)', ns and lhs == W)
    R2 = pt(3, 3)
    S, Dm = add(E, R, R2), add(E, R, neg(E, R2))
    W2 = abs(R[0].numerator * R2[0].denominator - R2[0].numerator * R[0].denominator)
    q2 = Fr(W2, denom_d(S[0]) * denom_d(Dm[0]))
    NOTES['D2'] = {'quotient on the singular pair': str(q2)}
    check('D', 'boundary: R = (-6,12), R\' = (3,3) both singular at 3 with equal reduction, quotient is 3', q2 == 3)

    # D3. Cancellation exponent 5k(5-k)/2 and v(mu) = -k mod 5 for k = 0..4 on E_22.
    E = ainv(22)
    rows = []
    for R, l in ((pt(-44, -176), 2), (pt(-66, -396), 2), (pt(-2, -8), 2), (pt(-66, -396), 11), (pt(-20, -48), 11)):
        k = k_bad(E, R, l)
        rows.append((k, gamma_exp(E, R, 5, l), val(mu(22, R), l) % 5))
    NOTES['D3'] = rows
    check('D', 'E_22: components k = 1, 2, 3, 4, 0 give exponents 10, 15, 15, 10, 0 and v(mu) = -k mod 5',
          [r[0] for r in rows] == [1, 2, 3, 4, 0] and all(g == 5 * k * (5 - k) // 2 and (m + k) % 5 == 0 for k, g, m in rows))

    tabs = []
    for R, l in ((pt(-20, -48), 11), (pt(88, 2112), 2)):
        S = shift(E, R, k_bad(E, R, l))
        dl = val(Fr(denom_d(S[0])), l)
        T = [add(E, S, mul(E, k, P0)) for k in range(1, 5)]
        tabs.append((dl, [val(X[0], l) for X in T] == [1 + dl, 1, 1, 1 + dl],
                     [val(mu(22, X), l) for X in T] == [4 + 5 * dl, 3, 2, 1], val(mu(22, S), l) == -5 * dl))
    NOTES['D3b'] = tabs
    check('D', 'Lemma C (a), (b): exact valuations of x and mu on S + kP for delta = 0 (l = 11) and delta = 2 (l = 2)',
          [tb[0] for tb in tabs] == [0, 2] and all(all(tb[1:]) for tb in tabs))

    # D4. General N: t = -224, R = (16,16), N = 25 at the prime 2.
    E = ainv(-224)
    R = pt(16, 16)
    comp = min(val(2 * R[1] + E[0] * R[0] + E[2], 2), 12)
    c = lambda k: Fr(k * (25 - k), 50)
    g25, g5 = gamma_exp(E, R, 25, 2), gamma_exp(E, R, 5, 2)
    comp5 = min(val(psi_list(E, mul(E, 5, R), 2)[2], 2), 12)
    NOTES['D4'] = {'component of R': comp, 'component of 5R': comp5, 'gamma_25': g25, 'gamma_5': g5}
    check('D', 'N = 25: R on component 4, exponent of 25R is 625 c(4) = 1050 and 25R is non-singular at 2',
          comp == 4 and g25 == 625 * c(4) == 1050 and nonsing(E, mul(E, 25, R), 2))
    check('D', 'N = 25: 5R stays singular (component 5) and the exponent is 25 c(4) - c(20) = 40',
          comp5 == 5 and not nonsing(E, mul(E, 5, R), 2) and g5 == 25 * c(4) - c(20) == 40)
    check('D', 'boundary: the level-5 value 625 * 4 * 1/10 = 250 is not the exponent at N = 25', g25 != 250)

    # D5. The pencil of sigma functions: sigma_s(T) = T + (a1/2) T^2 + g_s T^3, g_s = (s - b2/12 + 3 a1^2/4 + a2)/2.
    E = ainv(-3)
    a1, a2, a3 = E[0], E[1], E[2]
    b2 = a1 * a1 + 4 * a2
    R = pt(-6, 12)
    Q, Q2 = mul(E, 10, R), mul(E, 20, R)

    def H(X, s, c=None, M=6):
        tau = -X[0] / X[1]
        g = (Fr(s) - b2 / 12 + Fr(3, 4) * a1 * a1 + a2) / 2
        c = a1 / 2 if c is None else c
        return logp(tau / denom_d(X[0]) * (1 + c * tau + g * tau * tau), M)

    vt = val(-Q[0] / Q[1])
    quad = [(H(Q2, s) - 4 * H(Q, s)) % 5 ** 6 == 0 for s in (0, 1)]
    dif = (H(Q, 0) - H(Q, 1)) % 5 ** 6
    NOTES['D5'] = {'v_5(tau(10R))': vt, 'H_0 - H_1 mod 5^6': dif}
    check('D', 'H_s(20R) = 4 H_s(10R) mod 5^6 for s = 0 and s = 1 (every member of the pencil is quadratic)', all(quad))
    check('D', 'H_0 = H_1 mod 5^4 and not mod 5^5 at v(tau) = 2: the first two digits of 5 h_5(R) are free of s',
          vt == 2 and dif % 5 ** 4 == 0 and dif % 5 ** 5 != 0)
    check('D', 'boundary: without the term (a1/2) T^2 quadraticity fails already mod 5^3',
          (H(Q2, 0, Fr(0)) - 4 * H(Q, 0, Fr(0))) % 125 != 0)

    # D6. Theta identity on the Tate curve to order q^3:
    #     X(u) - X(w) = -w th(uw) th(u/w) / (th(u)^2 th(w)^2) * prod (1 - q^n)^4.
    K = 4

    def smul(a, b):
        r = [Fr(0)] * K
        for i in range(K):
            for j in range(K - i):
                r[i + j] += a[i] * b[j]
        return r

    def X(u):
        r = [u / (1 - u) ** 2] + [Fr(0)] * (K - 1)
        for n in range(1, K):
            for k in range(1, (K - 1) // n + 1):
                r[n * k] += k * (u ** k + u ** (-k)) - 2 * k
        return r

    def th(u):
        r = [1 - u] + [Fr(0)] * (K - 1)
        for n in range(1, K):
            f1 = [Fr(1)] + [Fr(0)] * (K - 1)
            f1[n] = -u
            f2 = [Fr(1)] + [Fr(0)] * (K - 1)
            f2[n] = -1 / u
            r = smul(smul(r, f1), f2)
        return r

    u, w = Fr(3, 7), Fr(-5, 2)
    eta4 = [Fr(1)] + [Fr(0)] * (K - 1)
    for n in range(1, K):
        f = [Fr(1)] + [Fr(0)] * (K - 1)
        f[n] = Fr(-1)
        for _ in range(4):
            eta4 = smul(eta4, f)
    lhs = smul([a - b for a, b in zip(X(u), X(w))], smul(smul(th(u), th(u)), smul(th(w), th(w))))
    rhs = [-w * v for v in smul(smul(th(u * w), th(u / w)), eta4)]
    check('D', 'theta identity for X(u) - X(w) on the Tate curve, exact modulo q^4 at (u, w) = (3/7, -5/2)', lhs == rhs)


# ---------------------------------------------------------------- stage N
def data(t, R):
    E = ainv(t)
    k5, mp = k_five(E, R)
    Q0 = mul(E, mp, shift(E, R, k5))
    tau = -Q0[0] / Q0[1]
    d = denom_d(Q0[0])
    kap = [(l, mp * (k_bad(E, R, l) - k5) % 5) for l, e in pf(t)]
    return dict(E=E, k5=k5, mp=mp, Q0=Q0, tau=tau, d=d, kap=kap)


def tau_pred(t, kap):
    """Theorem T: tau(Q_0) mod 25."""
    return 5 * (sum(k * fq(l) for l, k in kap) * pow(2 * t - 1, -1, 5) % 5)


def second_digit(t, D, with_a1=True, full_log=True):
    """Theorem N: 5 h_5(R) mod 25 from the components and u = tau/d mod 25."""
    u = modp(D['tau'] / D['d'], 2)
    tot = Fr(logp(Fr(u), 2))
    if with_a1:
        tot += Fr(1 - t, 2) * tau_pred(t, D['kap'])
    for l, k in D['kap']:
        tot += Fr(k * (5 - k), 10) * (logp(Fr(l), 4) if full_log else -5 * fq(l))
    return modp(tot / D['mp'] ** 2, 2)


def direct(E, R, n=10, p=5, M=2):
    """p h_p(R) mod p^M from the definition at nR (formal, non-singular, v(tau) >= 2)."""
    Q = mul(E, n, R)
    tq = -Q[0] / Q[1]
    v = val(Fr(n * n), p)
    assert val(tq, p) >= 2
    Xn = (logp(tq / denom_d(Q[0]), M + v, p) + modp(E[0] / 2 * tq, M + v, p)) % p ** (M + v)
    assert Xn % p ** v == 0
    return (Xn // p ** v) * pow(n * n // p ** v, -1, p ** M) % p ** M


def stage_N():
    pts = [(-31, pt(-1, 6)), (22, pt(-44, -176)), (-3, pt(-6, 12)), (17, pt(3, 2)), (-14, pt(-30, 400)), (-43, pt(-1, 7))]
    tab = {}
    for t, R in pts:
        D = data(t, R)
        assert on_curve(D['E'], R)
        tab[t] = D
    # Theorem T
    rows = [(t, modp(D['tau'], 2), tau_pred(t, D['kap']), D['kap']) for t, D in tab.items()]
    NOTES['N1'] = [(t, a, b, str(k)) for t, a, b, k in rows]
    check('N', 'Theorem T: tau(Q_0) = 5 (2t-1)^-1 sum kappa_l q_5(l) mod 25 on six points, non-zero on %d'
          % sum(1 for r in rows if r[1]), all(a == b for t, a, b, k in rows) and sum(1 for r in rows if r[1]) >= 4)
    def fifth(n):
        r = round(n ** 0.2)
        return any((r + e) ** 5 == n for e in range(-2, 3))

    def kummer(t, D):
        w = abs(mu(t, D['Q0']))
        for l, k in D['kap']:
            w *= Fr(l) ** k
        return w.numerator < 10 ** 60 and fifth(w.numerator) and fifth(w.denominator)

    check('N', 'product formula step: |mu(Q_0)| prod l^kappa_l is a fifth power of a rational on all six points',
          all(kummer(t, D) for t, D in tab.items()))
    D = tab[-43]
    check('N', 'boundary t = -43 (43^4 = 1 mod 25): kappa != 0 but v_5(tau(Q_0)) >= 2',
          D['kap'][0][1] != 0 and val(D['tau']) >= 2)
    D = tab[-31]
    E = D['E']
    naive = 5 * (sum((k_bad(E, pt(-1, 6), l) % 5) * fq(l) for l, e in pf(-31)) * pow(-63, -1, 5) % 5)
    check('N', 'boundary: the formula with k_l in place of k_l - k_5 fails on E_-31, R = (-1,6)', naive != modp(D['tau'], 2))
    # Theorem N
    dig = {t: (second_digit(t, tab[t]), direct(tab[t]['E'], R)) for t, R in pts[:5]}
    NOTES['N2'] = dig
    check('N', 'Theorem N: second digit of 5 h_5(R) from (kappa_l, u mod 25) equals the direct value at 10R on five points',
          all(a == b for a, b in dig.values()) and len(set(a for a, b in dig.values())) >= 4)
    check('N', 'boundary: without the term (1-t) tau/2 the digit is wrong on E_-31 (t = 4 mod 5) and still right on E_-14 (t = 1 mod 5)',
          second_digit(-31, tab[-31], with_a1=False) != dig[-31][1] and second_digit(-14, tab[-14], with_a1=False) == dig[-14][1])
    check('N', 'boundary: with -5 q_5(l) in place of log_5(l) mod 125 the digit is wrong on E_-3',
          second_digit(-3, tab[-3], full_log=False) != dig[-3][1])
    # Two digits of the defect at Q = 10R on E_-3 (multiplier m = 2): U_0 = 1 - 400 X mod 625 for every offset.
    E = tab[-3]['E']
    Q = mul(E, 10, pt(-6, 12))
    A, a = Q[0].numerator, Q[0].denominator
    Us = []
    for u in (0, 1, 66):
        b = A + u * a
        c = a + b
        U = (c ** 5 - a ** 5 - b ** 5) // (5 * a * b * c)
        assert U == a * a + a * b + b * b
        Us.append(U)
    Xd = dig[-3][1]
    NOTES['N3'] = {'X': Xd, 'U_0 mod 625': [U % 625 for U in Us], 'U_0 mod 3125': [U % 3125 for U in Us]}
    check('N', 'defect: U_0(10R) = 1 - 400 X mod 625 for the offsets 0, 1, 66, X = 5 h_5(R) mod 25',
          all((U - 1 + 400 * Xd) % 625 == 0 for U in Us))
    check('N', 'boundary: modulo 5^5 the offsets 0 and 1 give different residues (calibration starts there)',
          (Us[0] - Us[1]) % 3125 != 0)


# ---------------------------------------------------------------- stage L
def law(E, R, primes, p):
    """(direct, weighted, unweighted) first digit for a torsion point of order p at (0,0)."""
    if p == 5:
        kp, mp = k_five(E, R)
    else:
        kp = next(k for k in range(7) if (lambda S: S is None or val(S[0], 7) < 0)(shift(E, R, k, 7)))
        mp = 1
    half = pow(2, -1, p)
    wt = un = 0
    for l in primes:
        aP = min(val(E[2], l), p // 2)                  # component of P: v_l(psi_2(P)) = v_l(a_3)
        k = (k_bad(E, R, l, p) - kp) % p
        wt += half * aP * aP * fq(l, p) * k * k
        un += half * fq(l, p) * k * k
    n = 10 if p == 5 else 7
    return direct(E, R, n, p, 1), wt % p, un % p


def stage_L():
    r7 = [law(ainv7(-10), pt(-450, 2500), [2, 5, 11], 7), law(ainv7(-38), pt(-156, 4680), [2, 3, 13, 19], 7)]
    NOTES['L1'] = r7
    check('L', 'order 7: 7 h_7(R) = (1/2) sum a_l^2 q_7(l)(k_l - k_7)^2 mod 7 at d = -10 and d = -38 (a_l = 2 at l | d, 1 at l | d-1)',
          all(a == b for a, b, c in r7) and all(on_curve(ainv7(d), R) for d, R in ((-10, pt(-450, 2500)), (-38, pt(-156, 4680)))))
    check('L', 'boundary: with a_l = 1 at every prime the order-7 law fails at both points', all(a != c for a, b, c in r7))
    r5 = [law(ainv_ab(-29, 3), pt(-231, 5808), [3, 29], 5), law(ainv_ab(-23, 6), pt(-112, 2548), [2, 3, 23], 5)]
    NOTES['L2'] = r5
    check('L', 'second cusp at level 5: t = -29/3 and t = -23/6, weights 3 at l | a and 2 at l | b',
          all(a == b for a, b, c in r5) and on_curve(ainv_ab(-29, 3), pt(-231, 5808)) and on_curve(ainv_ab(-23, 6), pt(-112, 2548)))
    check('L', 'boundary: the constant 3 at both cusps fails at both points', all(a != c for a, b, c in r5))
    sec = []
    for m in (3, 5):
        t = m ** 3 - 2 * m * m + 3 * m - 1
        E = ainv(t)
        R = pt(m, m - 1)
        k5, mp = k_five(E, R)
        sec.append((t, on_curve(E, R), all(nonsing(E, R, l) for l, e in pf(t)), direct(E, R, 10, 5, 1), 3 * k5 * k5 * fq(t) % 5))
    NOTES['L3'] = sec
    check('L', 'section (m, m-1) on t = m^3 - 2m^2 + 3m - 1: digit 3 k_5^2 q_5(t) at t = 17 and t = 89, both non-zero',
          all(oc and nsg and a == b and a != 0 for t, oc, nsg, a, b in sec))
    check('L', 'boundary: 17 and 89 are 2 mod 3, so not of the form a^2 - ab + b^2', all(t % 3 == 2 for t, *_ in sec))


# ---------------------------------------------------------------- stage W
F5 = [2, -2, 2, 0, -1, 1]            # x^5 - x^4 + 2x^2 - 2x + 2, ascending


def disc_poly(f):
    n = len(f) - 1
    df = [i * f[i] for i in range(1, n + 1)]
    N = 2 * n - 1
    M = [[Fr(0)] * N for _ in range(N)]
    for i in range(n - 1):
        for j, c in enumerate(f[::-1]):
            M[i][i + j] = Fr(c)
    for i in range(n):
        for j, c in enumerate(df[::-1]):
            M[n - 1 + i][i + j] = Fr(c)
    det = Fr(1)
    for c in range(N):
        pv = next(r for r in range(c, N) if M[r][c] != 0)
        if pv != c:
            M[c], M[pv] = M[pv], M[c]
            det = -det
        det *= M[c][c]
        for r in range(c + 1, N):
            if M[r][c] != 0:
                fac = M[r][c] / M[c][c]
                for k in range(c, N):
                    M[r][k] -= fac * M[c][k]
    return det * (-1) ** (n * (n - 1) // 2) / f[-1]


def nroots(p):
    return sum(1 for r in range(p) if sum(c * pow(r, i, p) for i, c in enumerate(F5)) % p == 0)


LOCAL = {5: lambda k: math.comb(k + 5, 5),                                  # identity: (1-X)^-6
         1: lambda k: sum((i + 1) * (-1) ** (k - 2 * i) * (k - 2 * i + 1)   # involution: (1-X^2)^-2 (1+X)^-2
                          for i in range(k // 2 + 1)),
         2: lambda k: (k // 3 + 1) if k % 3 == 0 else 0,                    # order 3: (1-X^3)^-2
         0: lambda k: k // 5 + 1}                                           # order 5: ((1-X)(1-X^5))^-1


def coeff(n):
    """Dirichlet coefficient of L(chi_3) L(chi_3') = zeta_K12/zeta_K6."""
    out = 1
    for p, e in pf(n):
        if p == 2:
            return 0
        out *= (e + 1) * (-1) ** e if p == 17 else LOCAL[nroots(p)](e)
    return out


def stage_W():
    D = disc_poly(F5)
    check('W', 'disc(x^5 - x^4 + 2x^2 - 2x + 2) = 18496 = 2^6 17^2 = 136^2', D == 18496 == 136 ** 2)
    primes = [p for p in range(3, 200) if all(p % q for q in range(2, isqrt(p) + 1)) and p != 17]
    cnt = {}
    for p in primes:
        cnt.setdefault(nroots(p), []).append(p)
    NOTES['W2'] = {k: v[:6] for k, v in cnt.items()}
    check('W', 'root counts mod p < 200 are 0, 1 or 2 with 0 and 2 occurring: a 5-cycle and a 3-cycle in an even group, so A_5',
          set(cnt) <= {0, 1, 2, 5} and 0 in cnt and 2 in cnt)
    ev = lambda f, r, p: sum(c * pow(r, i, p) for i, c in enumerate(f)) % p
    der = lambda f: [i * c for i, c in enumerate(f)][1:]
    f1, f2, f3 = der(F5), der(der(F5)), der(der(der(F5)))
    check('W', '17: x = 15 is the only root, of multiplicity exactly 3, and f(15) is not 0 mod 289: (x-15)^3 times a quadratic, e = 3',
          [r for r in range(17) if ev(F5, r, 17) == 0] == [15] and ev(f1, 15, 17) == 0 and ev(f2, 15, 17) == 0 and ev(f3, 15, 17) != 0
          and ev(F5, 15, 289) != 0)
    v2 = [val(Fr(c), 2) if c else 99 for c in F5]
    check('W', '2: f = x^4 (x+1) mod 2 and the Newton polygon at 0 is the segment (0,1)-(4,0), so e = 4',
          [c % 2 for c in F5] == [0, 0, 0, 0, 1, 1] and v2[0] == 1 and v2[4] == 0 and all(4 * v2[i] >= 4 - i for i in range(5)))
    # Sturm chain
    def prem(a, b):
        a = a[:]
        while len(a) >= len(b):
            c = a[-1] / b[-1]
            for i in range(len(b)):
                a[len(a) - len(b) + i] -= c * b[i]
            a.pop()
        while a and a[-1] == 0:
            a.pop()
        return [-c for c in a]
    chain = [[Fr(c) for c in F5], [Fr(c) for c in f1]]
    while len(chain[-1]) > 1:
        chain.append(prem(chain[-2], chain[-1]))
    sg = lambda s: sum(1 for a, b in zip(s, s[1:]) if a * b < 0)
    plus = [1 if c[-1] > 0 else -1 for c in chain]
    minus = [(1 if c[-1] > 0 else -1) * (-1) ** (len(c) - 1) for c in chain]
    check('W', 'Sturm: exactly one real root, signature (1,2), complex conjugation is an involution', sg(minus) - sg(plus) == 1)
    an = [coeff(n) for n in range(1, 26, 2)]
    NOTES['W6'] = an
    check('W', 'first odd Dirichlet coefficients of zeta_K12/zeta_K6: 1,1,1,1,1,0,1,1,-2,1,1,1,1 (a_n = 0 for n even)',
          an == [1, 1, 1, 1, 1, 0, 1, 1, -2, 1, 1, 1, 1] and coeff(2) == 0 and coeff(9) == 1 and coeff(121) == 0)


# ---------------------------------------------------------------- optional floating-point mode
def l_value(argv):
    """L(1/2 + i h, eps) for the quadratic character eps of K_6 cutting out K_12, by the smoothed approximate
    functional equation with conductor 18496^2, gamma factor Gamma_R(s)^2 Gamma_R(s+1)^4 and root number +1.
    Floating point; consistency is tested by changing the rotation theta.  Not a certificate."""
    import numpy as np
    X = int(float(argv[0])) if len(argv) > 0 else 3_000_000
    theta = float(argv[1]) if len(argv) > 1 else 4.0
    C = float(argv[2]) if len(argv) > 2 else 1.0
    G1 = float(argv[3]) if len(argv) > 3 else 14.134725141734693
    ALPHA, Hs, Q, KMAX = 0.12, 0.25, 18496.0, 26
    sieve = np.ones(X + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, isqrt(X) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0].astype(np.int64)
    P = primes[primes > 17]

    def red(c, p):
        for d in range(8, 4, -1):
            v = c[d]
            c[d - 1] = (c[d - 1] + v) % p
            c[d - 3] = (c[d - 3] - 2 * v) % p
            c[d - 4] = (c[d - 4] + 2 * v) % p
            c[d - 5] = (c[d - 5] - 2 * v) % p
        return c[:5]

    def mulp(a, b, p):
        c = [np.zeros_like(p) for _ in range(9)]
        for i in range(5):
            for j in range(5):
                c[i + j] = (c[i + j] + a[i] * b[j]) % p
        return red(c, p)

    one = [np.ones_like(P)] + [np.zeros_like(P) for _ in range(4)]
    r = [v.copy() for v in one]
    for bit in range(int(P.max()).bit_length() - 1, -1, -1):
        r = mulp(r, r, P)
        m = ((P >> bit) & 1).astype(bool)
        rx = red([np.zeros_like(P)] + list(r) + [np.zeros_like(P)] * 3, P)
        r = [np.where(m, rx[i], r[i]) for i in range(5)]
    tr = np.zeros_like(P)
    gp = [v.copy() for v in one]
    for i in range(5):                      # number of roots mod p = trace of Frobenius on F_p[x]/f
        tr = (tr + gp[i]) % P
        gp = mulp(gp, r, P)
    loc = {k: [float(LOCAL[k](j)) for j in range(KMAX + 1)] for k in LOCAL}
    a = np.ones(X + 1)
    a[0] = 0.0

    def apply(p, c):
        if p * p > X:
            a[p::p] *= c[1]
            return
        fac = np.full(X // p, c[1])
        pk, k = p, 2
        while pk * p <= X:
            fac[pk - 1::pk] = c[k]
            pk *= p
            k += 1
        a[p::p] *= fac

    apply(2, [1.0] + [0.0] * KMAX)
    apply(17, [(k + 1) * (-1.0) ** k for k in range(KMAX + 1)])
    for p in (3, 5, 7, 11, 13):
        apply(p, loc[nroots(p)])
    for p, k in zip(P.tolist(), tr.tolist()):
        apply(p, loc[k])
    nz = np.nonzero(a)[0]
    an = a[nz]
    logn = np.log(nz.astype(np.float64))
    ylo, yhi = -(math.ceil(G1) + 10.0), 46.0
    ks = np.arange(int(ylo / Hs), int(yhi / Hs) + 1)
    b = an * np.exp(-(0.5 + C) * logn)
    Dv = np.empty(len(ks), dtype=np.complex128)
    for i, tau in enumerate(G1 + ks * Hs):
        ph = tau * logn
        Dv[i] = np.dot(b, np.cos(ph)) - 1j * np.dot(b, np.sin(ph))

    def lgamma(z):
        z = np.asarray(z, dtype=np.complex128)
        sh = np.zeros_like(z)
        for k in range(12):
            sh += np.log(z + k)
        w = z + 12
        return (w - 0.5) * np.log(w) - w + 0.5 * math.log(2 * math.pi) + 1 / (12 * w) - 1 / (360 * w ** 3) + 1 / (1260 * w ** 5) - 1 / (1680 * w ** 7) - sh

    def lfac(s):
        return 2 * (-s / 2 * math.log(math.pi) + lgamma(s / 2)) + 4 * (-(s + 1) / 2 * math.log(math.pi) + lgamma((s + 1) / 2))

    s = 0.5 + 1j * G1
    out = {}
    for th in (theta, theta - 0.4):
        w = C + 1j * ks * Hs
        logG = lfac(s + w) + w * math.log(Q) + (-1j * th * w + ALPHA ** 2 * w * w) - lfac(s)
        I = np.sum((Hs / (2 * math.pi)) * np.exp(logG) / w * Dv)
        ph = np.exp(np.conj(lfac(s) + s * math.log(Q)) - (lfac(s) + s * math.log(Q)))
        out[th] = {W: complex(I + W * np.conj(I) * ph) for W in (1, -1)}
    v = out[theta][1]
    print(json.dumps({'height': G1, 'X': X, 'theta': theta, 'c': C, 'L': [v.real, v.imag], 'abs': abs(v),
                      'change under theta - 0.4, root number +1': abs(v - out[theta - 0.4][1]),
                      'change under theta - 0.4, root number -1': abs(out[theta][-1] - out[theta - 0.4][-1]),
                      'seconds': round(time.time() - T0, 1)}))
    return 0


# ---------------------------------------------------------------- driver
def main():
    if '--l-value' in sys.argv:
        return l_value(sys.argv[sys.argv.index('--l-value') + 1:])
    stage_D()
    stage_N()
    stage_L()
    stage_W()
    secs = time.time() - T0
    check('W', 'total runtime below 5 seconds', secs < 5.0)
    failed = [(s, n) for s, n, ok in CHECKS if not ok]
    by_stage = {}
    for s, _, ok in CHECKS:
        by_stage.setdefault(s, [0, 0])
        by_stage[s][0] += ok
        by_stage[s][1] += 1
    boundary = sum(1 for s, n, ok in CHECKS if n.startswith('boundary'))
    summary = {'checks_passed': sum(ok for _, _, ok in CHECKS), 'checks_total': len(CHECKS), 'boundary_instances': boundary,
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
