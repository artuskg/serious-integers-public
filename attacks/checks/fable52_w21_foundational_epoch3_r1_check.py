#!/usr/bin/env python3
"""Verifier for attacks/wave-21/fable52_w21_foundational_epoch3_r1.md (foundational seat, epoch 3, round 1).

Standard library only, exact arithmetic, below 2 seconds.  Stages:
  L  Theorem L: the first digit q(R) = 5 h_5(R) mod 5 on E_t (rational point P = (0,0) of order 5) equals
     3 * sum_{l | t} q_5(l) (k_l(R) - k_5(R))^2; three routes (component formula, sigma jet on 10R,
     isogenous curve), the valuations of the Kummer coordinate, vanishing curves, rank 2, a family;
  K  K2 kill: t = -224, R = (16,16) has a component of order 25 at 2 and v_5(h_5(R)) = -2;
  X  cross-wall: the defect U_j = a^2 + ab + b^2 of CP-W1-003, its residues, the torsion law
     U_j(5m'R) = 1 + 5^(2j+2) m'^2 q(R) mod 5^(2j+3), the boundary of the normalisation, a contrast curve;
  C  K3 kill: Frobenius of order 3 on the even sextic with irrational trace (p = 47);
  A  K4: characters of A_5, the kernel kappa of reduction mod 2, ghosts at every 2-adic level,
     the pole cone of L(rho_4, s);
  Z  adversarial mutations (each must be rejected).
Usage: python3 -B fable52_w21_foundational_epoch3_r1_check.py [--json]
"""
import itertools
import json
import sys
import time
from fractions import Fraction as Fr
from math import gcd, isqrt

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


def log5(u, M):
    """5-adic logarithm of a rational 5-adic unit, modulo 5^M."""
    prec = M + 4
    q = 5 ** prec
    x = (pow(modp(u, prec), 4, q) - 1) % q
    tot = Fr(0)
    xn = 1
    for n in range(1, prec + 3):
        xn *= x
        tot += Fr((-1) ** (n + 1) * xn, n)
    return modp(tot / 4, M)


def q5(n):
    """Fermat quotient (n^4 - 1)/5 mod 5."""
    return (n ** 4 - 1) // 5 % 5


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
    return b2, b4, b6, c4, c6, D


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


PT = (Fr(0), Fr(0))
SMALL = [p for p in range(3, 500, 2) if all(p % r for r in range(3, isqrt(p) + 1, 2))]


def shift(E, R, k):
    """R - k P for the point P = (0,0) of order 5."""
    k %= 5
    return add(E, R, mul(E, 5 - k, PT)) if k else R


def k_bad(E, R, l):
    """k in Z/5 with R - kP non-singular at a prime l exactly dividing t."""
    ks = [k for k in range(5) if (lambda S: S is None or nonsing(E, S, l))(shift(E, R, k))]
    assert len(ks) == 1, ks
    return ks[0]


def k_five(E, R):
    """k in Z/5 with R - kP of order prime to 5 in E(F_5)."""
    ks = []
    for k in range(5):
        S = shift(E, R, k)
        m = 1
        while S is not None and val(mul(E, m, S)[0]) >= 0:
            m += 1
        if m % 5:
            ks.append(k)
    assert len(ks) == 1, ks
    return ks[0]


def q_local(t, R, const=3, use_k5=True):
    """Theorem L for t with v_l(t) = 1 at every l | t."""
    E = ainv(t)
    k5 = k_five(E, R) if use_k5 else 0
    return sum(const * q5(l) * (k_bad(E, R, l) - k5) ** 2 for l, e in pf(t)) % 5


def frac_local(t, R):
    """Theorem L', general t: 5 h_5(R) modulo 5 Z_5 as a rational number, from the components of m'(R - k_5 P)."""
    E = ainv(t)
    R0 = shift(E, R, k_five(E, R))
    mp = 1 if val(R0[0]) < 0 else 2
    Q0 = mul(E, mp, R0)
    assert val(Q0[0]) < 0
    tot = Fr(0)
    comps = []
    for l, e in pf(t ** 5 * (t * t - 11 * t - 1)):
        if l == 5 or nonsing(E, Q0, l):
            continue
        k = min(val(2 * Q0[1] + E[0] * Q0[0] + E[2], l), Fr(e, 2))
        tot += Fr(k * (e - k), 2 * e) * log5(Fr(l), 6)
        comps.append((l, e, int(k) if k == int(k) else str(k)))
    return tot / (mp * mp), comps


def frac_sigma(t, R):
    """5 h_5(R) from sigma(T) = T + (a1/2) T^2 + O(T^3) on Q = MR; returns (value, precision exponent)."""
    E = ainv(t)
    M = 10
    for l, e in pf(t):
        M *= e
    for l, e in pf(t * t - 11 * t - 1):
        M *= e
    Q = mul(E, M, R)
    assert all(nonsing(E, Q, l) for l, e in pf(t * (t * t - 11 * t - 1)) if l != 5)
    x, y = Q
    T = -x / y
    v = val(T)
    assert v >= 2 and val(Fr(denom_d(x))) == v
    prec = 2 * v
    H = (log5(T / denom_d(x), prec) + modp(E[0] / 2 * T, prec)) % 5 ** prec
    return Fr(H) / (M * M), prec - val(Fr(M * M))


def velu(t):
    v = t ** 3 + 2 * t * t - t
    w = 2 * t ** 4 + t ** 3 + t * t
    return (Fr(1 - t), Fr(-t), Fr(-t), Fr(-5 * v), Fr(-((1 - t) ** 2 - 4 * t) * v - 7 * w))


def psi(t, Q):
    a1, a2, a3, a4, a6 = ainv(t)
    x, y = Q
    X = x
    Y = y
    for xq, yq in ((Fr(0), Fr(0)), (Fr(t), Fr(t * t))):
        gx = 3 * xq * xq + 2 * a2 * xq + a4 - a1 * yq
        gy = -2 * yq - a1 * xq - a3
        vq = 2 * gx - a1 * gy
        uq = gy * gy
        dx = x - xq
        X += vq / dx + uq / dx ** 2
        Y -= uq * (2 * y + a1 * x + a3) / dx ** 3 + vq * (a1 * dx + y - yq) / dx ** 2 + (a1 * uq - gx * gy) / dx ** 2
    return (X, Y)


def q_velu(t, R):
    """q(R) = h_5(psi R) mod 5 on E'' = E_t/<P> by the first-digit formula for formal points."""
    E = ainv(t)
    E2 = velu(t)
    S = psi(t, shift(E, R, k_five(E, R)))
    assert on_curve(E2, S)
    m = 1
    while val(mul(E2, m, S)[0]) >= 0:
        m += 1
    assert m % 5
    x, y = mul(E2, m, S)
    T = -x / y
    u = modp(T / denom_d(x), 2)
    h = (-((pow(u, 4, 25) - 1) // 5) + modp(E2[0] / 2 * T / 5, 1)) % 5
    return h * pow(m * m, -1, 5) % 5


def mu(t, R):
    x, y = R
    return y * y * (y - t * x) / (x - t) ** 2


def search(t, B, D):
    """non-torsion points with x = a/d^2, |a| <= B d^2, d <= D."""
    a1, a2, a3 = 1 - t, -t, -t
    E = ainv(t)
    out = []
    for d in range(1, D + 1):
        for a in range(-B * d * d, B * d * d + 1):
            if gcd(a, d) != 1:
                continue
            lin = a1 * a * d + a3 * d ** 3
            disc = lin * lin + 4 * (a ** 3 + a2 * a * a * d * d)
            if disc < 0:
                continue
            r = isqrt(disc)
            if r * r != disc or (r - lin) % 2:
                continue
            R = (Fr(a, d * d), Fr((r - lin) // 2, d ** 3))
            if mul(E, 5, R) is not None and mul(E, 10, R) is not None:
                out.append(R)
    return out


POINTS = {
    -3: [(-6, 12), (-1, 2), (3, 3), (6, 9), (105, 900), (Fr(-3, 4), Fr(9, 8)), (Fr(-20, 9), Fr(175, 27))],
    22: [(-66, -396), (-44, -176), (-20, -48), (-2, -8), (6, 144), (88, 2112), (264, 7744), (Fr(-77, 4), Fr(-363, 8)),
         (Fr(-45, 4), Fr(-175, 8))],
    -31: [(-186, 4805), (-1, 6), (155, 775)],
    -43: [(-301, 11094), (-1, 7), (258, 1548), (425, 3757)],
    -601: [(-1, 25)],
    257: [(Fr(13, 9), Fr(16900, 27))],
}
SQFREE = (-3, 22, -31, -43)          # t (t^2 - 11 t - 1) squarefree: the isogeny route applies as stated


def frpt(R):
    return (Fr(R[0]), Fr(R[1]))


def stage_L():
    table = {}
    n = 0
    ok_loc = ok_sig = ok_vel = ok_mu = True
    for t, pts in POINTS.items():
        E = ainv(t)
        for R in pts:
            R = frpt(R)
            assert on_curve(E, R)
            ql = q_local(t, R)
            fl, comps = frac_local(t, R)
            fs, known = frac_sigma(t, R)
            ok_loc &= (val(fl - ql) >= 1)
            ok_sig &= (known >= 1 and val(fs - ql) >= 1)
            if t in SQFREE:
                ok_vel &= (q_velu(t, R) == ql)
            m = mu(t, R)
            ok_mu &= all((val(m, l) + k_bad(E, R, l)) % 5 == 0 for l, e in pf(t))
            ok_mu &= all(val(m, l) % 5 == 0 for l, e in pf(m.numerator * m.denominator) if t % l)
            table[(t, R[0])] = ql
            n += 1
    NOTES['L_points'] = n
    NOTES['L_q_values'] = {f't={t}, x={x}': q for (t, x), q in table.items()}
    check('L', f'general component formula agrees with 3 sum q_5(l)(k_l - k_5)^2 on {n} points of 6 curves', ok_loc)
    check('L', 'sigma-jet route on M R (M = 10) gives the same first digit on every point', ok_sig)
    check('L', 'isogeny route h_5(psi R) mod 5 on E_t/<P> gives the same digit (t = -3, 22, -31, -43)', ok_vel)
    check('L', 'v_l(mu(R)) = -k_l(R) mod 5 at l | t, and mu(R) is a fifth power up to units at every other prime', ok_mu)
    check('L', 'baton values at t = 22: q = 3 at x = -44 and q = 0 at x = -20', table[(22, Fr(-44))] == 3 and table[(22, Fr(-20))] == 0)
    check('L', 'brief value at t = -3: q((-6,12)) = 2', table[(-3, Fr(-6))] == 2)
    # rank 2 at t = 22
    E = ainv(22)
    R, S = frpt((-44, -176)), frpt((-20, -48))
    RS = add(E, R, S)
    pol = (q_local(22, RS) - 3 - 0) % 5
    fs, known = frac_sigma(22, RS)
    NOTES['L_polar_22'] = pol
    check('L', 'rank 2 at t = 22: polar form nonzero, Gram determinant 4 q(R) q(S) - b^2 nonzero mod 5',
          pol != 0 and (4 * 3 * 0 - pol * pol) % 5 != 0 and val(fs - q_local(22, RS)) >= 1)
    vec = lambda X: tuple((k_bad(E, X, l) - k_five(E, X)) % 5 for l in (2, 11))
    vR, vS = vec(R), vec(S)
    NOTES['L_component_vectors_22'] = {'x=-44': vR, 'x=-20': vS}
    check('L', 'the component vectors (k_2 - k_5, k_11 - k_5) of the two points are independent over F_5',
          (vR[0] * vS[1] - vR[1] * vS[0]) % 5 != 0)
    # vanishing curves: q_5(l) = 0 for every l | t, components not all equal
    zero_ok = True
    nontrivial = 0
    for t in (-43, -601, 257):
        E = ainv(t)
        for R in POINTS[t]:
            R = frpt(R)
            fs, known = frac_sigma(t, R)
            zero_ok &= all(q5(l) == 0 for l, e in pf(t)) and val(fs) >= 1
            nontrivial += any(k_bad(E, R, l) != k_five(E, R) for l, e in pf(t))
    check('L', f'kill test for K1 cannot fire: q = 0 on t = -43, -601, 257 where every q_5(l) = 0 ({nontrivial} points with k_l != k_5)',
          zero_ok and nontrivial >= 5)
    # family t = -(n^2 - n + 1), R_n = (-1, n)
    fam_ok = True
    nf = 0
    for n in range(2, 34):
        if n % 5 == 3:
            continue
        t = -(n * n - n + 1)
        E = ainv(t)
        R = (Fr(-1), Fr(n))
        assert on_curve(E, R)
        fs, known = frac_sigma(t, R)
        fam_ok &= (k_five(E, R) in (2, 3)) and known >= 1 and val(fs - 2 * q5(n * n - n + 1)) >= 1
        nf += 1
    NOTES['L_family_n'] = nf
    check('L', f'family law q((-1,n)) = 2 q_5(n^2-n+1) on E_t, t = -(n^2-n+1), for {nf} values of n (t not required squarefree)', fam_ok)
    # sweep with a point search
    ns = 0
    sw_ok = True
    for t in range(-60, 61):
        if t == 0 or t % 5 in (0, 3):
            continue
        for R in search(t, 40, 1)[:3]:
            fl, comps = frac_local(t, R)
            fs, known = frac_sigma(t, R)
            sw_ok &= known >= 1 and val(fl - fs) >= 1
            ns += 1
    NOTES['L_sweep_points'] = ns
    check('L', f'sweep |t| <= 60 (all t = 1, 2, 4 mod 5, squarefree or not): component formula = sigma route on {ns} points', sw_ok and ns >= 25)
    return table


def stage_K():
    t = -224
    E = ainv(t)
    R = frpt((16, 16))
    assert on_curve(E, R)
    order = next(m for m in range(1, 26) if nonsing(E, mul(E, m, R), 2))
    check('K', 't = -224 = -2^5 * 7 is 1 mod 5 and R = (16,16) has a component of exact order 25 at 2', t % 5 == 1 and order == 25)
    fs, known = frac_sigma(t, R)
    fl, comps = frac_local(t, R)
    NOTES['K_components'] = comps
    NOTES['K_v5_5h'] = val(fs)
    check('K', 'K2 kill: v_5(5 h_5(R)) = -1, so v_5(h_5(R)) = -2 on a curve with a rational point of order 5', val(fs) == -1 and known >= 1)
    check('K', 'the component formula predicts the same class of 5 h_5(R) modulo 5 Z_5 (N = 25 at 2, N = 5 at 7)', val(fl - fs) >= 1 and val(fl) == -1)
    return fs


# ---------------------------------------------------------------- cross-wall
def defect(E, Q, j, C=None, shift_s=0):
    """Triple of CP-W1-003 for the point Q = P_j; C modulo 5^(j+1) (default: s - b2/12, s = -c6/(12 c4) mod 5)."""
    b2, b4, b6, c4, c6, D = cinv(E)
    x, y = Q
    A = x.numerator
    d = denom_d(x)
    if C is None:
        assert j <= 1
        C = Fr(modp(-c6 / (12 * c4), 1) + shift_s) - b2 / 12
    L = int(2 + abs(b2) + abs(2 * b4) + abs(b6))
    u = modp(-C - Fr(1, 2), j + 1)
    u += 5 ** (j + 1) * max(0, -((u - L) // 5 ** (j + 1)))          # least u >= L in its class
    a = d * d
    b = A + u * a
    c = a + b
    U = a * a + b * c
    assert b > 0 and gcd(a, b) == 1
    return U, a, b, c, u


def stage_X(qtab):
    # identity and norm form
    E = ainv(-3)
    R = frpt((-6, 12))
    Q0 = mul(E, 10, R)
    C3 = Fr(25) - Fr(28, 12)                   # specified input of CP-W1-003
    res = []
    offs = []
    ident = True
    for j in (0, 1):
        Pj = mul(E, 5 ** j, Q0)
        x, y = Pj
        check('X', f'E_-3, Q = 10(-6,12), j = {j}: v_5(t_j) = v_5(d_j) >= j + 1', val(-x / y) == val(Fr(denom_d(x))) >= j + 1)
        U, a, b, c, u = defect(E, Pj, j, C=C3)
        ident &= (c ** 5 - a ** 5 - b ** 5 == 5 * a * b * c * U) and U == a * a + a * b + b * b and gcd(U, a * b * c) == 1
        ident &= U % 9 != 0 and U % 2 == 1 and all(l == 3 or l % 3 == 1 for l in SMALL if U % l == 0)
        H = (-log5(Fr(U), 3 * j + 3) // 5 ** (2 * j + 1)) * pow(4, -1, 5 ** (j + 2)) % 5 ** (j + 2)
        res.append(H)
        offs.append(u)
        NOTES[f'X_bits_U{j}'] = U.bit_length()
        check('X', f'j = {j}: v_5(U_j - 1) = {2 * j + 2} and (U_j - 1)/5^{2 * j + 2} = -q(R) = 3 mod 5',
              val(Fr(U - 1)) == 2 * j + 2 and (U - 1) // 5 ** (2 * j + 2) % 5 == (-qtab[(-3, Fr(-6))]) % 5)
    check('X', 'defect identity (c^5 - a^5 - b^5)/(5abc) = a^2 + ab + b^2 = N(a - omega b), gcd(U, abc) = 1, U odd, 9 not dividing U, '
          'prime factors below 500 are 3 or 1 mod 3', ident)
    check('X', 'CP-W1-003 offsets 66, 81 and residues 15 mod 25, 90 mod 125 reproduced', offs == [66, 81] and res == [15, 90])
    NOTES['X_residues'] = res
    # torsion law at j = 0 on the points of stage L and at j = 1 on four of them
    ok0 = free = True
    n0 = 0
    for t, pts in POINTS.items():
        E = ainv(t)
        for R in pts:
            R = frpt(R)
            Q = mul(E, 10, R)
            U = defect(E, Q, 0)[0]
            ok0 &= (U - 1) % 25 == 0 and ((U - 1) // 25 + qtab[(t, R[0])]) % 5 == 0
            A, d = Q[0].numerator, denom_d(Q[0])
            free &= val(Fr(d)) >= 2 and (U - A * A) % 5 ** (2 * val(Fr(d))) == 0
            free &= all((defect(E, Q, 0, shift_s=k)[0] - U) % 625 == 0 for k in (1, 2, 3, 4))
            n0 += 1
    check('X', f'torsion law j = 0: U_0(10R) = 1 - 25 q(R) mod 125 on {n0} points (m\' = 2, m\'^2 = -1 mod 5)', ok0)
    check('X', 'the law does not use the calibration: v_5(d_0) >= 2, U_0 = A_0^2 mod 5^(2 v_5(d_0)), and all five offset classes agree mod 625', free)
    okm = True
    nm = 0
    for t, pts in POINTS.items():
        E = ainv(t)
        for R in pts:
            R0 = shift(E, frpt(R), k_five(E, frpt(R)))
            if val(R0[0]) < 0:                 # m' = 1: R - k_5 P is itself in the formal group
                U = defect(E, mul(E, 5, R0), 0)[0]
                okm &= (U - 1) % 25 == 0 and ((U - 1) // 25 - qtab[(t, Fr(R[0]))]) % 5 == 0
                nm += 1
    NOTES['X_m1_points'] = nm
    check('X', f'the factor m\'^2: on the {nm} points with m\' = 1 the law reads U_0(5(R - k_5 P)) = 1 + 25 q(R) mod 125', okm and nm >= 3)
    ok1 = True
    for t, R in ((22, (-44, -176)), (-31, (-1, 6))):
        E = ainv(t)
        R = frpt(R)
        U = defect(E, mul(E, 50, R), 1)[0]
        ok1 &= (U - 1) % 625 == 0 and ((U - 1) // 625 + qtab[(t, R[0])]) % 5 == 0
    check('X', 'torsion law j = 1: U_1(50R) = 1 - 625 q(R) mod 3125 at t = 22 (x = -44) and t = -31 (x = -1)', ok1)
    # fifth-power form with bad primes: U_0(10R) = prod l^(-20 m'^2 k(5-k)/2)
    okp = True
    for t in SQFREE:
        E = ainv(t)
        for R in POINTS[t]:
            R = frpt(R)
            U = defect(E, mul(E, 10, R), 0)[0]
            k5 = k_five(E, R)
            rhs = 1
            for l, e in pf(t):
                k = (k_bad(E, R, l) - k5) % 5
                rhs = rhs * pow(l, -20 * 4 * (k * (5 - k) // 2), 125) % 125
            okp &= (U - rhs) % 125 == 0
    check('X', 'multiplicative form: U_0(10R) = prod_{l | t} l^(-40 k_l (5 - k_l)) mod 125, k_l = k_l(R) - k_5(R) in 0..4', okp)
    # boundary of the second normalisation hypothesis
    E = ainv(-3)
    R0 = shift(E, R := frpt((-6, 12)), k_five(E, R))
    Q = mul(E, 2, R0)
    v = []
    for j in (0, 1):
        Pj = mul(E, 5 ** j, Q)
        v.append(val(Fr(defect(E, Pj, j, C=C3)[0] - 1)))
    NOTES['X_boundary_valuations'] = v
    check('X', 'boundary: Q = 2(R - 2P) on E_-3 is formal at 5 but singular at 3; v_5(U_0 - 1) = 1 and v_5(U_1 - 1) = 2 < 3',
          val(Q[0]) < 0 and not nonsing(E, Q, 3) and v == [1, 2])
    # contrast curve 43a (no torsion, no isogeny, anomalous at 5)
    E43 = tuple(Fr(c) for c in (0, 1, 1, 0, 0))
    P43 = (Fr(0), Fr(0))
    n5 = 1 + sum(1 for x in range(5) for y in range(5) if (y * y + y - x ** 3 - x * x) % 5 == 0)
    Q = mul(E43, 10, P43)
    U = defect(E43, Q, 0)[0]
    U5 = defect(E43, mul(E43, 5, Q), 0)[0]
    NOTES['X_contrast_43a'] = {'#E(F_5)': n5, 'v_5(U_0(10P) - 1)': val(Fr(U - 1)), 'v_5(U_0(50P) - 1)': val(Fr(U5 - 1))}
    check('X', 'contrast y^2 + y = x^3 + x^2 (conductor 43, #E(F_5) = 10, no torsion): v_5(U_0(10P) - 1) = 1',
          cinv(E43)[5] == -43 and n5 == 10 and val(Q[0]) < 0 and val(Fr(U - 1)) == 1)
    check('X', 'the same curve at 5 * 10P: v_5(U_0 - 1) >= 2 without any torsion (the congruence is a property of the point)', val(Fr(U5 - 1)) >= 2)
    return U


# ---------------------------------------------------------------- the even sextic
FEVEN = [29, 90, 61, -30, -26, 0, 1]


def lpoly(f, p):
    nr = 2
    while pow(nr, (p - 1) // 2, p) != p - 1:
        nr += 1

    def mulq(u, v):
        return ((u[0] * v[0] + nr * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    par = {}
    for g in itertools.product(range(p), range(1, p)):
        par = {}
        x = (1, 0)
        k = 0
        while x not in par:
            par[x] = k & 1
            x = mulq(x, g)
            k += 1
        if k == p * p - 1:
            break
    n1 = n2 = 2
    roots = 0
    for x0 in range(p):
        for x1 in range(p):
            v = (0, 0)
            for c in reversed(f):
                v = mulq(v, (x0, x1))
                v = ((v[0] + c) % p, v[1])
            w = 0 if v == (0, 0) else (2 if par[v] == 0 else 0)
            w = 1 if v == (0, 0) else w
            n2 += w
            if x1 == 0:
                roots += (v == (0, 0))
                n1 += 1 if v == (0, 0) else (2 if pow(v[0], (p - 1) // 2, p) == 1 else 0)
    a1 = n1 - p - 1
    a2 = (n2 - p * p - 1 + a1 * a1) // 2
    return a1, a2, roots


def stage_C():
    rows = {}
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79):
        a1, a2, roots = lpoly(FEVEN, p)
        d = a1 * a1 - 4 * (a2 - 2 * p)
        b = isqrt(d // 5) if d >= 0 else -1
        assert d >= 0 and d % 5 == 0 and 5 * b * b == d, (p, a1, a2)
        rows[p] = (a1, a2, roots, b)
    order = {6: 1, 2: 2, 0: 3, 1: 5}
    par = {1: (0, 0), 2: (0, 0), 3: (0, 1), 5: (1, 1)}
    check('C', 'root count of the sextic mod p (6, 2, 0, 1) matches (a1, a2) mod 2 at 21 primes (baton fact 8)',
          all((r[0] % 2, r[1] % 2) == par[order[r[2]]] for r in rows.values()))
    o3 = [p for p, r in rows.items() if r[2] == 0]
    rat = [p for p in o3 if rows[p][3] == 0]
    irr = [p for p in o3 if rows[p][3] != 0]
    NOTES['C_order3_primes'] = {p: {'a1': rows[p][0], 'a2': rows[p][1], 'A': f'({-rows[p][0]} +- {rows[p][3]} sqrt5)/2'} for p in o3}
    check('C', 'the trace is rational at the order 3 primes 3, 11, 17, 23 (baton) and also at 41, 79', rat == [3, 11, 17, 23, 41, 79])
    check('C', 'K3 kill: p = 47 has Frobenius of order 3, (a1, a2) = (-4, 93), A_47 = 2 +- sqrt5 = 3 + 2T, 1 - 2T; also p = 67',
          irr == [47, 67] and rows[47][:2] == (-4, 93) and rows[47][3] == 2 and rows[67][3] == 2)
    check('C', 'what survives: A_p = 1 mod 2 Z[phi] at every prime of order 3 (b even, (-a1 + b)/2 odd)',
          all(rows[p][3] % 2 == 0 and ((-rows[p][0] + rows[p][3]) // 2) % 2 == 1 for p in o3))
    return rows


# ---------------------------------------------------------------- characters of A_5
def r5(a, b=0):
    return (Fr(a), Fr(b))                   # a + b sqrt5


def m5(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


PHI = (Fr(1, 2), Fr(1, 2))
PHC = (Fr(1, 2), Fr(-1, 2))
CLS = ('1', '2A', '3A', '5A', '5B')
SIZE = dict(zip(CLS, (1, 15, 20, 12, 12)))
CHARS = {
    'one': dict(zip(CLS, (r5(1), r5(1), r5(1), r5(1), r5(1)))),
    'chi3': dict(zip(CLS, (r5(3), r5(-1), r5(0), PHI, PHC))),
    "chi3'": dict(zip(CLS, (r5(3), r5(-1), r5(0), PHC, PHI))),
    'rho4': dict(zip(CLS, (r5(4), r5(0), r5(1), r5(-1), r5(-1)))),
    'chi5': dict(zip(CLS, (r5(5), r5(1), r5(-1), r5(0), r5(0)))),
}
NAMES = ('one', 'chi3', "chi3'", 'rho4', 'chi5')
# proper subgroups: (order, [(class of A_5, size)], {real character: values})
MPHC = (Fr(-1, 2), Fr(1, 2))                # 2 cos(72 deg) = -phi'
MPHI = (Fr(-1, 2), Fr(-1, 2))               # 2 cos(144 deg) = -phi
SUBGROUPS = {
    'A4': (12, [('1', 1), ('2A', 3), ('3A', 8)],
           {'1': (r5(1), r5(1), r5(1)), 'w+wbar': (r5(2), r5(2), r5(-1)), 'psi3': (r5(3), r5(-1), r5(0))}),
    'D5': (10, [('1', 1), ('5A', 2), ('5B', 2), ('2A', 5)],
           {'1': (r5(1), r5(1), r5(1), r5(1)), 'eps': (r5(1), r5(1), r5(1), r5(-1)),
            'tau': (r5(2), MPHC, MPHI, r5(0)), "tau'": (r5(2), MPHI, MPHC, r5(0))}),
    'S3': (6, [('1', 1), ('3A', 2), ('2A', 3)],
           {'1': (r5(1), r5(1), r5(1)), 'eps': (r5(1), r5(1), r5(-1)), 'pi': (r5(2), r5(-1), r5(0))}),
}


def inner(x, y):
    tot = (Fr(0), Fr(0))
    for c in CLS:
        v = m5(x[c], y[c])
        tot = (tot[0] + SIZE[c] * v[0], tot[1] + SIZE[c] * v[1])
    return (tot[0] / 60, tot[1] / 60)


def restr_rows():
    """for each proper H and real character psi of H: the vector (<chi|H, psi>)_chi."""
    rows = {}
    for H, (order, fusion, chars) in SUBGROUPS.items():
        for nm, vals in chars.items():
            row = []
            for chi in NAMES:
                tot = (Fr(0), Fr(0))
                for (c, size), v in zip(fusion, vals):
                    w = m5(CHARS[chi][c], v)
                    tot = (tot[0] + size * w[0], tot[1] + size * w[1])
                assert tot[1] == 0 and (tot[0] / order).denominator == 1
                row.append(int(tot[0] / order))
            rows[(H, nm)] = tuple(row)
    return rows


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmulz(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def ppow(a, n):
    r = [1]
    for _ in range(n):
        r = pmulz(r, a)
    return r


def stage_A():
    orth = all(inner(CHARS[a], CHARS[b]) == r5(1 if a == b else 0) for a in NAMES for b in NAMES)
    check('A', 'character table of A_5 is orthonormal (exact arithmetic in Q(sqrt5))', orth)
    kap = {c: tuple(CHARS['one'][c][i] - CHARS['chi3'][c][i] - CHARS["chi3'"][c][i] + CHARS['chi5'][c][i] for i in (0, 1)) for c in CLS}
    check('A', "kappa = 1 - chi3 - chi3' + chi5 vanishes on the classes of odd order and equals 4 on involutions; <kappa, 1> = 1",
          all(kap[c] == r5(0) for c in ('1', '3A', '5A', '5B')) and kap['2A'] == r5(4) and inner(kap, CHARS['one']) == r5(1))
    # ghosts: Euler factor of 2^j kappa at an involution is ((1-X)/(1+X))^(2^(j+1))
    gh = True
    for j in range(0, 6):
        e = 2 ** (j + 1)
        diff = padd(ppow([1, -1], e), [-c for c in ppow([1, 1], e)])
        gh &= all(c % 2 ** (j + 2) == 0 for c in diff) and any(c % 2 ** (j + 3) for c in diff)
    check('A', 'ghosts: (1-X)^(2^(j+1)) = (1+X)^(2^(j+1)) mod 2^(j+2) and not mod 2^(j+3), j = 0..5 (Euler factors of 2^j kappa are 1 mod 2^(j+2))', gh)
    par = padd(ppow([1, -1], 4), [-c for c in pmulz(ppow([1, -1], 2), ppow([1, 1], 2))])
    check('A', 'parity: (1-X)^4 (rho_4 at complex conjugation) and (1-X)^2 (1+X)^2 (odd type) agree mod 4 and differ mod 8',
          all(c % 4 == 0 for c in par) and any(c % 8 for c in par))
    rows = restr_rows()
    NOTES['A_restriction_rows'] = {f'{H}:{nm}': r for (H, nm), r in rows.items()}
    check('A', "Ind_{S3} eps = chi3 + chi3' + rho4, Ind_{D5} eps = chi3 + chi3', Ind_{A4} 1 = 1 + rho4, Ind_{D5} 1 = 1 + chi5",
          rows[('S3', 'eps')] == (0, 1, 1, 1, 0) and rows[('D5', 'eps')] == (0, 1, 1, 0, 0)
          and rows[('A4', '1')] == (1, 0, 0, 1, 0) and rows[('D5', '1')] == (1, 0, 0, 0, 1))
    check('A', "Ind_{C5}^{A5} of a faithful character = chi3 + rho4 + chi5 (row of tau), and chi3' + rho4 + chi5 (row of tau')",
          rows[('D5', 'tau')] == (0, 1, 0, 1, 1) and rows[('D5', "tau'")] == (0, 0, 1, 1, 1))
    sols = []
    for n in itertools.product(range(-3, 4), repeat=5):
        if n[3] > -1:
            continue
        if all(sum(x * y for x, y in zip(r, n)) >= 0 for r in rows.values()):
            sols.append(n)
    cone = all(n[0] >= -n[3] and n[1] + n[2] >= -n[3] and n[1] + n[4] >= -n[3] and n[2] + n[4] >= -n[3] and n[4] >= 0 for n in sols)
    rank = lambda n: n[0] + 3 * n[1] + 3 * n[2] + 4 * n[3] + 5 * n[4]
    rmin = min(rank(n) for n in sols)
    mins = [n for n in sols if rank(n) == rmin]
    NOTES['A_pole_cone'] = {'solutions_in_box': len(sols), 'min_order_of_zeta_L': rmin, 'minimal_pattern': mins}
    check('A', "pole cone: every pattern with n(rho4) = -m < 0 that is genuine on A4, D5, S3 has n(1) >= m and n(chi3) + n(chi3') >= m", cone and len(sols) > 0)
    check('A', "the minimal pattern is 1 + chi3 + chi3' - rho4 with ord zeta_L = 3; Theta and Theta - 1 are in the cone",
          rmin == 3 and mins == [(1, 1, 1, -1, 0)] and (2, 1, 0, -1, 1) in sols and (1, 1, 0, -1, 1) in sols)
    packets = [(1, 1, 1, -1, 0), (1, 1, 0, -1, 1), (1, 0, 1, -1, 1)]
    single = [n for n in sols if n[3] == -1 and n[1] >= 0 and n[2] >= 0]
    check('A', "a simple pole of L(rho4) alone: every such pattern dominates 1 + chi3 + chi3' - rho4, 1 + chi3 + chi5 - rho4 or its conjugate",
          all(any(all(x >= y for x, y in zip(n, m)) for m in packets) for n in single) and all(m in single for m in packets))
    return rows, sols


# ---------------------------------------------------------------- mutations
def stage_Z(qtab, fsK, U43, crow, rows, sols):
    muts = []

    def mut(name, rejected):
        muts.append(name)
        check('Z', 'mutation rejected: ' + name, rejected)

    pts = [(t, frpt(R)) for t in SQFREE for R in POINTS[t]]
    mut('constant 2 in place of 3 in Theorem L', any(q_local(t, R, const=2) != qtab[(t, R[0])] for t, R in pts))
    mut('Theorem L without the term k_5 (components at l | t alone)', any(q_local(t, R, use_k5=False) != qtab[(t, R[0])] for t, R in pts))
    mut('"5 h_5 is 5-integral on every E_t" at t = -224', val(fsK) < 0)
    E = ainv(22)
    R = frpt((-44, -176))
    U = defect(E, mul(E, 10, R), 0)[0]
    mut('torsion law with the opposite sign, U_0 = 1 + 25 q(R), at t = 22, x = -44', ((U - 1) // 25 - 3) % 5 != 0)
    mut('family law with constant 3 in place of 2 (n = 2)', (3 * q5(3) - qtab[(-3, Fr(-1))]) % 5 != 0)
    mut('"U_0 = 1 mod 25 at 10P" on the curve of conductor 43', (U43 - 1) % 25 != 0)
    mut('"A_p is rational at every Frobenius of order 3" at p = 47', crow[47][3] != 0)
    diff = padd(ppow([1, -1], 4), [-c for c in ppow([1, 1], 4)])
    mut('ghost 2 kappa one level higher (mod 16)', any(c % 16 for c in diff))
    mut("pole pattern chi3 + chi3' - rho4 without a zero of zeta", (0, 1, 1, -1, 0) not in sols)
    mut("pole pattern 1 + chi5 - rho4 without chi3, chi3'", (1, 0, 0, -1, 1) not in sols)
    return len(muts)


def main():
    qtab = stage_L()
    fsK = stage_K()
    U43 = stage_X(qtab)
    crow = stage_C()
    rows, sols = stage_A()
    nmut = stage_Z(qtab, fsK, U43, crow, rows, sols)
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
