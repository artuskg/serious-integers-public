#!/usr/bin/env python3
"""Serious Integers calibration atlas checker for SI-01..SI-10 (see calibration/ATLAS.md).

Modes
  --verify-atlas      recompute the ten controls in exact arithmetic, print a status table and the
                      SHA-256 of the canonical facts JSON; exit 0 only on 10/10 PASS
  --screen FILE.json  screen one 15-line typed candidate: four kill codes and one scope downgrade
  --self-test         one clean conditional candidate plus five counterfeits, each firing one code

Python standard library and SymPy only: no network, subprocesses, temporary or output files.
Every mode runs under a 15 s alarm. Exit codes: 0 PASS / NOT_YET_REFUTED / CONDITIONAL_ON_LOWER_BOUND,
1 FAIL / KILLED, 2 invalid candidate. A pass means NOT_YET_REFUTED, never VALIDATED.
Facts labelled "cited" come from the committed audits linked in ATLAS.md and are not recomputed.

Usage: uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --verify-atlas
"""
import argparse
import ast
import hashlib
import json
import os
import re
import signal
import sys
import time
from fractions import Fraction as Fr
from math import comb, gcd

import sympy as sp


class CheckFailure(Exception):
    """A control did not reproduce its certified value."""


class SpecError(Exception):
    """A candidate does not follow the 15-line schema."""


def req(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def vp(n, p):
    """p-adic valuation of a nonzero integer or Fraction."""
    if isinstance(n, Fr):
        return vp(n.numerator, p) - vp(n.denominator, p)
    n, k = abs(int(n)), 0
    req(n != 0, "valuation of zero")
    while n % p == 0:
        n, k = n // p, k + 1
    return k


# ---------- rigorous rational enclosures of logarithms ----------
def _atanh_log(y):
    """Enclose log(y) for a Fraction 1 <= y <= 2 as 2 atanh(q), q = (y-1)/(y+1) <= 1/3."""
    q = (y - 1) / (y + 1)
    qq, term, s = q * q, q, Fr(0)
    for j in range(1, 60, 2):
        s += term / j
        term *= qq
    return 2 * s, 2 * s + 2 * term / (61 * (1 - qq))


LOG2 = _atanh_log(Fr(2))


def log_bounds(x):
    x = Fr(x)
    req(x > 0, "log of a non-positive number")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fr(2) ** k
    while y < 1:
        y, k = y * 2, k - 1
    while y >= 2:
        y, k = y / 2, k + 1
    lo, hi = _atanh_log(y)
    if k >= 0:
        return lo + k * LOG2[0], hi + k * LOG2[1]
    return lo + k * LOG2[1], hi + k * LOG2[0]


SCALE = 10**30


def dec_round(fr, digits, up):
    """Decimal string of a Fraction rounded down (up=False) or up (up=True)."""
    sc = fr * 10**digits
    n = -((-sc.numerator) // sc.denominator) if up else sc.numerator // sc.denominator
    whole, rem = divmod(abs(n), 10**digits)
    return f"{'-' if n < 0 else ''}{whole}.{rem:0{digits}d}"


# ---------- elliptic helpers ----------
def short_invariants(A, B):
    return {"c4": -48 * A, "c6": -864 * B, "disc": -16 * (4 * A**3 + 27 * B**2)}


def ec_add(P, Q, A):
    """Group law on y^2 = x^3 + A x + B over Q with Fraction coordinates; None is the origin."""
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == -y2:
        return None
    lam = (3 * x1 * x1 + A) / (2 * y1) if P == Q else (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def ap_short(A, B, p):
    """a_p of y^2 = x^3 + A x + B at an odd prime p, by Euler's criterion."""
    cnt = 0
    for x in range(p):
        v = (x * x * x + A * x + B) % p
        cnt += 1 if v == 0 else (2 if pow(v, (p - 1) // 2, p) == 1 else 0)
    return p - cnt


def ap_11a1_count(p):
    """a_p of 11a1: y^2 + y = x^3 - x^2 - 10x - 20, by counting points."""
    return p - sum(1 for x in range(p) for y in range(p) if (y * y + y - x**3 + x * x + 10 * x + 20) % p == 0)


def eta_11a1(limit):
    """Coefficients of q prod(1-q^n)^2 (1-q^{11n})^2, the newform of 11a1, up to q^limit."""
    pent = [(j * (3 * j - 1) // 2, -1 if j % 2 else 1) for j in range(-80, 81)
            if 0 <= j * (3 * j - 1) // 2 <= limit]
    sq = [0] * (limit + 1)
    for k1, s1 in pent:
        for k2, s2 in pent:
            if k1 + k2 <= limit:
                sq[k1 + k2] += s1 * s2
    return lambda n: sum(sq[i] * sq[n - 1 - 11 * i] for i in range((n - 1) // 11 + 1))


# ---------- SI-01: wild base slopes against stable slopes ----------
def si01():
    x, y, s, z = sp.symbols("x y s z")
    curves = {"x3-x_p2": (-1, 0, 2), "x3-2x_p2": (-2, 0, 2), "x3+1_p3": (0, 1, 3)}
    stable = {k: Fr(vp(short_invariants(A, B)["disc"], p), 12) for k, (A, B, p) in curves.items()}
    req(stable == {"x3-x_p2": Fr(1, 2), "x3-2x_p2": Fr(3, 4), "x3+1_p3": Fr(1, 4)}, "stable rates v(Disc)/12")
    # (a) y^2 = x^3 - x at 2: replay of the Gate-B #26 lower-bound chart.
    X = x - 1
    p = (y / X - 1) / X - 1
    Zc = (X**2 - 2) / 4
    U = 1 + 2 * Zc
    N = Zc + U * p
    D = U * (p**2 + 2 * p) + 2 * Zc

    def on_curve(e):
        return sp.rem(sp.expand(sp.numer(sp.together(e))), y**2 - x**3 + x, y) == 0
    req(on_curve(X * N + U * D), "X N = -U D on y^2 = x^3 - x")
    req(on_curve(2 * N**2 - U * D**2), "F = 2N^2 - U D^2 vanishes on y^2 = x^3 - x")
    Pp, Zz = sp.symbols("Pp Zz")
    Uu = 1 + 2 * Zz
    F = 2 * (Zz + Uu * Pp)**2 - Uu * (Uu * (Pp**2 + 2 * Pp) + 2 * Zz)**2
    twoH = sp.Poly(sp.expand(F.subs({Pp: s * z**2, Zz: 1 + z}) + s**4 * z**8), s, z)
    req(all(c % 2 == 0 for c in twoH.coeffs()), "F = 2H - s^4 z^8 with H integral")
    req(sp.expand(twoH.as_expr().subs(z, 0) / 2) == -5, "H(s, 0) = -5, a unit: nu(2) = 8 nu(z)")

    def nu(expr):  # monomial valuation with nu(z) = 1, nu(2) = 8, s a unit; leading term must be unique
        vals = [8 * vp(int(c), 2) + mon[1] for mon, c in sp.Poly(sp.expand(expr), s, z).terms()]
        req(vals.count(min(vals)) == 1, f"unique leading monomial in {expr}")
        return min(vals)
    Us = 3 + 2 * z
    Ns = (1 + z) + Us * s * z**2
    Ds = Us * (s**2 * z**4 + 2 * s * z**2) + 2 * (1 + z)
    nu_X = nu(Us) + nu(Ds) - nu(Ns)
    nu_y = nu_X                       # y = X (1 + X (1 + p)) with nu(X (1 + p)) = 4 > 0
    req(sp.expand(2 * y * sp.diff(((x - 1)**2 - 6) / 4, x) - X * y) == 0, "dz/omega = X y, omega = dx/2y")
    rate = Fr(nu_X + nu_y - 1, 8)
    req((nu_X, nu_y, rate) == (4, 4, Fr(7, 8)), "rate of z = (4 + 4 - 1)/8 = 7/8")
    # (b) y^2 = x^3 - 2x at 2: the #77 Lean endpoint floor((5m+3)/4) equals ceil(5m/4).
    req(all((5 * m + 3) // 4 == -((-5 * m) // 4) for m in range(1, 257)), "#77 exponent is ceil(5m/4)")
    # (c) y^2 = x^3 + 1 at 3 (N1): z = x + 1, Gauss valuation nu(z) = 1/2, nu(y) = 3/4.
    i_ = sp.Symbol("i")
    req(sp.expand(z * (z**2 - 3 * z + 3) - ((z - 1)**3 + 1)) == 0, "y^2 = z (z^2 - 3z + 3)")
    bracket = 2 * i_ * (z**2 - 3 * z + 3) + 3 * (z - 1)**2   # delta(z^i y) = z^i * bracket
    req(sp.expand(bracket - ((2 * i_ + 3) * z**2 - (6 * i_ + 6) * z + (6 * i_ + 3))) == 0, "bracket")
    rates = {min(vp(2 * i + 3, 3) + Fr(1), vp(6 * i + 6, 3) + Fr(1, 2), Fr(vp(6 * i + 3, 3))) - Fr(3, 4)
             for i in range(729)}
    req(rates == {Fr(1, 4)}, "every z^i y has rate exactly 1/4")
    base = {"x3-x_p2": Fr(7, 8), "x3-2x_p2": Fr(5, 4), "x3+1_p3": Fr(1, 4)}
    defect = {k: base[k] - stable[k] for k in base}
    req(defect == {"x3-x_p2": Fr(3, 8), "x3-2x_p2": Fr(1, 2), "x3+1_p3": Fr(0)}, "defects 3/8, 1/2, 0")
    # (d) Post-v16 in-place refresh: graded jump I_1^8 != I_8, non-CM E2 (y^2=x^3-x+256), and p=3 Sw_3/12 witness E3.
    req(8 * (-((-7) // 8)) == 8 and -((-56) // 8) == 7, "7/8 graded jump: 8*ceil(7/8) = 8 > 7 = ceil(56/8)")
    e2_inv = short_invariants(-1, 256)
    req(vp(e2_inv["disc"], 2) == 6 and Fr(e2_inv["c4"]**3, e2_inv["disc"]) == Fr(-1728, 442367), "non-CM E2 invariants")
    e3_inv = short_invariants(27, 18)
    req(vp(e3_inv["disc"], 3) == 7 and Fr(7, 12) + Fr(3, 12) == Fr(5, 6), "E3 p=3 law: 7/12 + Sw_3/12 = 5/6")
    return {"base": {k: str(v) for k, v in base.items()}, "stable": {k: str(v) for k, v in stable.items()},
            "defect": {k: str(v) for k, v in defect.items()}, "nu_X_y_z_2": [nu_X, nu_y, 1, 8],
            "E2_nonCM_j": "-1728/442367", "E3_p3_slope": "5/6",
            "cited": "upper-bound case table (Gate-B #26); #77 Lean endpoint; W13 p=3 law (43 models); W15R-02 E2"}


# ---------- SI-02: T1 on y^2 = x^3 - 2x ----------
def si02():
    inv = short_invariants(-2, 0)
    req((inv["c4"], inv["disc"]) == (96, 512), "y^2 = x^3 - 2x has c4 = 96 and Disc = 2^9")
    req(short_invariants(-1, 0)["c4"] == 48, "y^2 = x^3 - x has c4 = 48")
    v5 = [Fr(5), Fr(59, 48), Fr(35, 12), Fr(7, 6)]
    req(sum(v5) == Fr(165, 16) and 48 * sum(v5) == 495 < 529 == 23**2, "|5v| <= 165/16 gives 495 < 529")
    m_max = Fr(495, inv["c4"])
    req(m_max == Fr(165, 32), "|mu|^4 <= 495/96 = 165/32")
    discs = [Fr(5, 2), Fr(251, 100), Fr(13087, 5000), Fr(6751, 2500), Fr(54191, 20000), Fr(384731, 100000), Fr(4381382, 960000), m_max]
    req(all(a < b for a, b in zip(discs, discs[1:])), "5/2 < ... < 6751/2500 < 54191/20000 < 3.84731 < 438.1382/96 < 165/32")

    def endpoint(M):  # -1/4 log M - 3/4 log 2
        lo, hi = log_bounds(M)
        return -hi / 4 - 3 * LOG2[1] / 4, -lo / 4 - 3 * LOG2[0] / 4
    low, up = endpoint(m_max), endpoint(Fr(6751, 2500))
    req(Fr(-929913, 10**6) < low[0] and low[1] < Fr(-929912, 10**6), "lower end in (-0.929913, -0.929912)")
    req(Fr(-768211, 10**6) < up[0] and up[1] < Fr(-768210, 10**6), "upper end in (-0.768211, -0.768210)")
    req(endpoint(Fr(495, 48))[1] < Fr(-11, 10), "with c4 = 48 the lower end would fall below -1.1")
    req(Fr(-946520, 10**6) < low[0] and up[1] < -LOG2[1] and -LOG2[0] < Fr(-693147, 10**6),
        "#77 Lean bracket [-0.946520, -0.693147] contains the T1 bracket")
    hfal = sp.N(-sp.log(sp.gamma(sp.Rational(1, 4))**4 / (8 * sp.sqrt(2) * sp.pi)) / 2 - 3 * sp.log(2) / 4, 20)
    req(-1.311 < hfal < -1.310 and hfal < -0.946520, "stable h_Fal ~ -1.3105 lies outside the bracket")
    return {"curve": "y^2=x^3-2x", "c4": 96, "disc": 512, "ceiling": 438.1382, "paper_ceiling": 495, "lean_ceiling": 529,
            "M_upper": "165/32", "M2_tight_bracket": ["54191/20000", "3.84731"],
            "T1_discs": ["54191/20000", "6751/2500", "13087/5000", "251/100"],
            "bracket": [dec_round(low[0], 6, False), dec_round(up[1], 6, True)], "h_Fal": f"{float(hfal):.4f}",
            "cited": "disc certificates; W12-P06 438.1382 ceiling & W13-P04 54191/20000 lower bound"}


# ---------- SI-03: 277.a.277.1, nu/tau, kappa ----------
def si03():
    x = sp.Symbol("x")
    D = sp.expand((x**3 + x**2 + x + 1)**2 - 4 * (x**2 + x))
    req(sp.discriminant(D, x) == 2**12 * 277, "disc(h^2 + 4f) = 2^12 * 277")
    g = sp.gcd(sp.Poly(D, x, modulus=277), sp.Poly(sp.diff(D, x), x, modulus=277))
    req(g == sp.Poly(x - 22, x, modulus=277), "one double root of h^2 + 4f mod 277, at x = 22")

    def F(a, b):
        return b * b + (a**3 + a * a + a + 1) * b + a * a + a

    def grad(a, b):
        return (3 * a * a + 2 * a + 1) * b + 2 * a + 1, 2 * b + a**3 + a * a + a + 1
    req(F(22, 101) % 277 == 0 and all(c % 277 == 0 for c in grad(22, 101)), "singular point (22, 101) mod 277")
    hxx, hxy, hyy = (6 * 22 + 2) * 101 + 2, 3 * 22 * 22 + 2 * 22 + 1, 2
    hdet = (hxx * hyy - hxy * hxy) % 277
    req(hdet == 124 and sp.legendre_symbol(-hdet % 277, 277) == -1, "Hessian 124; -124 = 153 is a non-residue")
    gx, gy = (c // 277 for c in grad(22, 101))
    inv = pow(hdet, -1, 277)
    a2 = 22 + 277 * (-(hyy * gx - hxy * gy) * inv % 277)
    b2 = 101 + 277 * (-(hxx * gy - hxy * gx) * inv % 277)
    req(all(c % 277**2 == 0 for c in grad(a2, b2)), "Hensel lift of the critical point mod 277^2")
    cval = F(a2, b2) % 277**2
    req(cval % 277 == 0 and cval != 0, "critical value has valuation exactly 1: thickness 1")

    def rho(gg, ss):  # archive rho = min over 0 < u <= 1 of 2(g-1)(1-u) + 3 s u^2
        u = min(Fr(1), Fr(gg - 1, 3 * ss))
        val = 2 * (gg - 1) * (1 - u) + 3 * ss * u * u
        req(all(2 * (gg - 1) * (1 - Fr(k, 240)) + 3 * ss * Fr(k, 240)**2 >= val for k in range(1, 241)), "rho")
        return val
    req(rho(2, 1) == Fr(5, 3), "tau_277 = rho(2, 1) = 5/3")
    ranks = [sum(max(0, m - 3 * w + 1) for w in (0, 1)) for m in range(1, 6)]
    req(ranks == [2, 3, 5, 7, 9], "RankEq ranks 2, 3, 5, 7, 9")
    k_cert, k_num = (Fr(-53134, 10**4), Fr(-36079, 10**4)), (Fr(-48692, 10**4), Fr(-39764, 10**4))
    req(k_cert[0] < k_num[0] < k_num[1] < k_cert[1], "numerical kappa lies inside the certified kappa")
    deg_omega = 2 * 2 - 2
    req(k_cert[1] < 0 < deg_omega == 2, "archive kappa < 0 < 2 = deg omega = 2g - 2")
    L = log_bounds(277)
    a_lo, a_hi = k_cert[0] - Fr(8, 3) * L[1], k_cert[1] - Fr(8, 3) * L[0]
    req(Fr(-203109, 10**4) < a_lo < Fr(-203107, 10**4) and Fr(-186053, 10**4) < a_hi < Fr(-186052, 10**4),
        "A* = kappa - (8/3) log 277 in (-20.3108, -18.6052)")
    req(a_hi < 0 and k_cert[0] > -Fr(17, 3) * L[1], "A = 0 admissible; the third BoundsWith row dominates")
    l9 = sp.log(9 / sp.pi)
    forms = [sp.N(v, 15) for v in (l9 / 2, sp.log(7 / sp.pi), 3 * l9 / 2, 2 * l9)]
    req([round(float(v), 4) for v in forms] == [0.5262, 0.8012, 1.5787, 2.105], "#81 FormsLe constants")
    return {"curve": "277.a.277.1", "disc": "2^12*277", "node_mod_277": [22, 101], "thickness": 1,
            "nu_tau": ["1", "5/3"], "ranks": ranks, "kappa_certified": ["-5.3134", "-3.6079"],
            "kappa_numerical": ["-4.8692", "-3.9764"], "deg_omega": deg_omega, "A_star": ["-20.3108", "-18.6052"],
            "cited": "kappa interval certificate (W10-05); #76 and #81 Lean"}


# ---------- SI-04: four presentation traps ----------
def mat_mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


I2 = ((1, 0), (0, 1))
J_B = ((1, 0), (0, 2))          # j: Z[2i] -> Z[i] in bases (1, 2i) -> (1, i)
P_T = ((1, -1), (0, 1))         # target coordinates (1, i) -> (1, 1+i)
SW = ((0, 1), (1, 0))
Q_S = ((1, 1), (0, 1))          # source basis (1, 2i) -> (1, 1+2i)
ORBIT = [mat_mul(mat_mul(A, J_B), B) for A in (I2, P_T, SW) for B in (I2, Q_S)]


def rank_mod(M, p):
    if (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % p:
        return 2
    return 1 if any(v % p for row in M for v in row) else 0


def si04():
    req(mat_mul(P_T, J_B) == ((1, -2), (0, 2)), "j in bases (1, 2i) -> (1, 1+i) is [[1, -2], [0, 2]]")
    carbon = tuple(zip((1 - 0, 0), (2 - 2, 2)))   # images of 1 and 2+2i in coordinates of (1, 1+i)
    req(carbon == J_B, "the pair (1, 2+2i) -> (1, 1+i) reproduces diag(1, 2) and detects nothing")
    req({abs(M[0][0] * M[1][1] - M[0][1] * M[1][0]) for M in ORBIT} == {2}, "index 2 in every basis")
    req({gcd(gcd(M[0][0], M[0][1]), gcd(M[1][0], M[1][1])) for M in ORBIT} == {1}, "Smith form (1, 2)")
    sums = sorted({sum(map(sum, M)) for M in ORBIT})
    req(len(sums) > 1 and {1, 3} <= set(sums), "the entry sum is basis-dependent (3 versus 1)")

    def tdisc(basis):  # trace form on Z[i]: Tr(u v) = 2 Re(u v)
        G = [[2 * (u[0] * v[0] - u[1] * v[1]) for v in basis] for u in basis]
        return G[0][0] * G[1][1] - G[0][1] * G[1][0]
    req({tdisc(((1, 0), (0, 1))), tdisc(((1, 0), (1, 1)))} == {-4}, "Z[i]: trace discriminant -4")
    req({tdisc(((1, 0), (0, 2))), tdisc(((1, 0), (1, 2)))} == {-16}, "Z[2i]: trace discriminant -16 = 2^2 (-4)")
    req([rank_mod(J_B, p) for p in (2, 3, 5)] == [1, 2, 2], "j has a kernel only mod 2")
    m, e = 4, 4                       # 8 omega^4 on y^2 = x^3 - 2x: REJECT over Q and Q_2(2^{1/4}); ACCEPT over genuine good-reduction field
    req(vp(8, 2) == 3 < -((-5 * m) // 4) == 5, "Q: v_2(8) = 3 < 5 = ceil(5m/4): REJECT")
    req(Fr(2) < Fr(4) * Fr(9, 16), "Q_2(2^{1/4}): E_0 ~ X^3 - X stays wild, v(4) = 2 < 4*(9/16) = 9/4: REJECT (987c4bd/51dce55)")
    req(3 * 12 == e * vp(2**9, 2) and 3 * 4 == e * vp(8, 2), "genuine good-reduction field scaling: u^12 = 2^9, u^4 = 8 => 8 omega^4 = omega_good^4")
    req(all(e * -((-5 * mm) // 4) - 3 * mm * e // 4 == e * mm // 2 for mm in (4, 8, 12, 16)), "stable-vs-base colength e m / 2")
    x, y = sp.symbols("x y")
    x1i = sp.expand(((sp.I * y - y) / (-2 * x))**2).subs(y**2, x**3 - 2 * x)   # x(P + [i]P), [i](x,y) = (-x, iy)
    req(sp.simplify(2 * sp.I * x * x1i - (x**2 - 2)) == 0, "Z = 2i x(P) x([1+i]P) = X - 2 identically")
    req(sp.factorint(1105) == {5: 1, 13: 1, 17: 1} and 1105 > 294, "[1+i] witness: 1105 | det, |det| <= 294")
    X, Y = sp.symbols("X Y")
    f = (X - Y**2)**2 + Y
    req(all(f.subs({X: n * n, Y: n}) == n for n in range(-60, 61)), "takes every integer")
    req(f.subs({X: 1, Y: 0}) == f.subs({X: -1, Y: 0}) == 1, "collides at (1, 0) and (-1, 0)")
    for t in range(-6, 7):
        for g in (sp.Poly(sp.expand(f.subs(X, X + t * Y)), X, Y), sp.Poly(sp.expand(f.subs(Y, Y + t * X)), X, Y)):
            req(g.degree(X) >= 2 and g.degree(Y) >= 2, "no linear shear makes it linear in a variable")
    req(sp.expand(f.subs(X, X + Y**2)) == X**2 + Y, "the polynomial shear X -> X + Y^2 gives X^2 + Y")
    return {"j_index": 2, "smith": [1, 2], "trace_discs": [-16, -4], "rank_mod_2_3_5": [1, 2, 2],
            "entry_sums": sums, "carbon_pair_matrix": "diag(1,2) twice", "8w4": ["Q: REJECT 3<5", "Q_2(2^1/4): REJECT 2<9/4", "good: ACCEPT"],
            "ZX2_kernel": "Z-X+2", "shear_quartic": "surjective, (1,0)~(-1,0), linear-shear stable"}


# ---------- SI-05: 11a1 labels and the A5 sign carrier ----------
def _polmulmod(a, b, h, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    n = len(h) - 1                    # h monic, coefficients from low to high degree
    for k in range(len(res) - 1, n - 1, -1):
        c = res[k]
        if c:
            for j in range(n + 1):
                res[k - n + j] = (res[k - n + j] - c * h[j]) % p
    return (res + [0] * n)[:n]


def _polpowmod(base, e, h, p):
    out = [1] + [0] * (len(h) - 2)
    while e:
        if e & 1:
            out = _polmulmod(out, base, h, p)
        base = _polmulmod(base, base, h, p)
        e >>= 1
    return out


def si05():
    ap = {p: ap_11a1_count(p) for p in (2, 3, 5, 7)}
    req(ap == {2: -2, 3: -1, 5: 1, 7: -2}, "11a1 traces -2, -1, 1, -2 by point count")
    a = eta_11a1(100)
    good = [p for p in sp.primerange(2, 101) if p != 11]
    req(all(a(p) == ap_11a1_count(p) for p in good), "eta product agrees with point counts at 24 good primes")
    ordinary = [p for p in good if a(p) % p]
    req(len(ordinary) == 21 and set(good) - set(ordinary) == {2, 19, 29}, "21 ordinary primes up to 100")
    dsum = sum(sp.n_order(a(p) % p, p) for p in ordinary)
    req(dsum == 527 and sum(ordinary) == 999, "minimal supports sum d_p = ord(a_p) = 527; alphabets 999")
    T = sp.Symbol("T")
    h = T**5 - T**4 - 18 * T**3 - 15 * T**2 + 13 * T + 3
    req(sp.discriminant(h, T) == 41959**2, "disc h = 41959^2")
    hc = [3, 13, -15, -18, -1, 1]
    eps = {}
    for p in (5, 7, 11):
        hp = [c % p for c in hc]
        req(sp.Poly(h, T, modulus=p).is_irreducible, f"h irreducible mod {p}: a 5-cycle")
        orbit, r = [], [0, 1, 0, 0, 0]
        for _ in range(5):
            orbit.append(r)
            r = _polpowmod(r, p, hp, p)
        req(r == [0, 1, 0, 0, 0], "Frobenius has order 5")
        V = [1, 0, 0, 0, 0]
        for i in range(5):
            for j in range(i + 1, 5):
                V = _polmulmod(V, [(u - v) % p for u, v in zip(orbit[j], orbit[i])], hp, p)
        req(V[1:] == [0, 0, 0, 0], "Vandermonde of the orbit is a scalar")
        eps[p] = 1 if V[0] == 41959 % p else (-1 if V[0] == -41959 % p else 0)
    req(eps == {5: -1, 7: 1, 11: -1}, "oriented 5-cycle labels -, +, - at 5, 7, 11")
    req([sp.jacobi_symbol(k, 5) for k in range(1, 6)] == [1, -1, -1, 1, 0], "k-th powers carry (k/5)")
    req(sp.legendre_symbol(3, 5) == sp.legendre_symbol(3, 7) == -1, "5 and 7 are inert in Q(sqrt 3)")
    down = {p: vp(35**3 * (6 + eps[p]), p) for p in (5, 7)}
    upst = {p: vp(35**3 * (6 + sp.jacobi_symbol(2, 5) * eps[p]), p) for p in (5, 7)}
    req(list(down.values()) == [4, 4] and list(upst.values()) == [3, 3], "valuations 4, 4 become 3, 3")
    req(Fr(6 * 35**3, 54) == Fr(42875, 9), "cotangent norm 6 * 35^3 / 54 = 42875/9")
    return {"a_p_2_3_5_7": [-2, -1, 1, -2], "ordinary_le_100": 21, "d_p_sum": dsum, "alphabet_sum": 999,
            "eps_5_7_11": [eps[5], eps[7], eps[11]], "section": "35^3(6+T)dt", "valuations": [4, 4, 3, 3],
            "norm_inf": "42875/9", "score_B": "(2,1,2) cited",
            "open": "Dedekind join-meet cokernel functoriality (Lane C test)"}


# ---------- SI-06: jet colength ----------
def si06():
    d, m, p = 3, 4, 5
    b = [-1, 0, 1]
    E = sp.Matrix([[comb(k, j) * bi**(k - j) if k >= j else 0 for k in range(d * m)] for bi in b for j in range(m)])
    dE = abs(E.det(method="bareiss"))
    vand = 1
    for i in range(d):
        for k in range(i + 1, d):
            vand *= abs(b[k] - b[i])**(m * m)
    req(dE == vand == 2**16 and dE % p, "Hermite determinant prod(b_k - b_i)^(m^2) = 2^16, a 5-unit")
    T = sp.Symbol("T")
    Dpol = sp.expand((T + 1) * T * (T - 1))
    req(sorted(sp.degree(T**i * Dpol**j, T) for i in range(d) for j in range(m)) == list(range(d * m)),
        "T^i D^j is a unitriangular basis below degree d m")
    for dd in (1, 2, 3, 4):
        for mm in range(1, 7):
            expo = sorted(mm - j for _ in range(dd) for j in range(mm))
            req(sum(expo) == dd * comb(mm + 1, 2), "carrier colength d*C(m+1,2)")
            for r in range(dd * mm + 1):
                hh, jj = divmod(r, dd)
                req(sum(expo[:r]) == dd * comb(hh + 1, 2) + jj * (hh + 1), "survivor cost d C(h+1,2) + j(h+1)")
    expo = sorted(m - j for _ in range(d) for j in range(m))
    req(sum(expo) == 30 and sum(expo[:4]) == 5, "d = 3, m = 4: index 5^30; four survivors still cost 5")
    signed = [sum(mm - j for j in range(mm)) for mm in range(1, 7)]
    req(signed == [comb(mm + 1, 2) for mm in range(1, 7)], "signed m-jet costs C(m+1,2) per prime")
    return {"colength": "d*C(m+1,2)", "d3_m4": [30, 5], "hermite_det": "2^16", "signed_m1_6": signed}


# ---------- SI-07: Test-C triple, CM, 1583 and the base-Frobenius control ----------
def si07():
    A = Fr(-2)
    U = (Fr(2), Fr(2))
    U2 = ec_add(U, U, A)
    U3 = ec_add(U, U2, A)
    req(U2 == (Fr(9, 4), Fr(-21, 8)) and U3 == (Fr(338), Fr(6214)), "2U and 3U on y^2 = x^3 - 2x")
    req(all(37 * px + 2 * py == 78 for px, py in (U, U2, (U3[0], -U3[1]))), "U, 2U, -3U on 37x + 2y = 78")
    rows = [[1, 2, 2], [8, 18, -21], [1, 338, -6214]]

    def det3(M):
        return sum(M[0][i] * (M[1][(i + 1) % 3] * M[2][(i + 2) % 3] - M[1][(i + 2) % 3] * M[2][(i + 1) % 3])
                   for i in range(3))
    perm = 1 * 18 * 6214 + 1 * 21 * 338 + 2 * 8 * 6214 + 2 * 21 * 1 + 2 * 8 * 338 + 2 * 18 * 1
    req(det3(rows) == 0 and perm == 223860 and det3([rows[0], rows[1], [1, 338, 6214]]) == 24856,
        "det 0, permanent bound 223860, flipped ordinate det 24856")
    req(3 * 5 * 7 * 11 * 13 * 17 * 19 == 4849845 > perm, "modulus 4849845 exceeds the permanent")
    V = (Fr(-1), Fr(1))
    V2 = ec_add(V, V, A)
    V3 = ec_add(V, V2, A)
    req(ec_add(ec_add(V, V2, A), (V3[0], -V3[1]), A) is None, "P + 2P - 3P = O: the relation is the group law")
    req((V2[0] - V[0]) * (-V3[1] - V[1]) == (V3[0] - V[0]) * (V2[1] - V[1]), "second triple also collinear")
    req(all(ap_short(-2, 0, p) == 0 for p in sp.primerange(3, 400) if p % 4 == 3), "CM: no inert ordinary prime")
    a = eta_11a1(1583)
    lo = hi = 0
    for p in sp.primerange(3, 1584):
        if p == 11 or p % 4 != 3 or a(p) % p == 0:
            continue
        L = log_bounds(p)
        tl, th = L[0] * p / (p * p - 1), L[1] * p / (p * p - 1)
        lo += tl.numerator * SCALE // tl.denominator
        hi += -((-th.numerator * SCALE) // th.denominator)
    LX = log_bounds(1583)
    off_lo, off_hi = Fr(lo, SCALE) - LX[1] / 2, Fr(hi, SCALE) - LX[0] / 2
    req(Fr(-899118, 10**6) < off_lo <= off_hi < Fr(-899117, 10**6), "11a1 offset at X = 1583 in (-0.899118, -0.899117)")
    req(off_lo > Fr(-90, 100), "F3 interval [-0.96, -0.90] fails at X = 1583")
    s5, Xs = sp.sqrt(5), sp.Symbol("X")
    Fp, Fm = sp.Matrix([[0, -11], [1, -s5]]), sp.Matrix([[0, -11], [1, s5]])
    for M in (Fp, Fm):
        req(sp.expand((M * M).charpoly(Xs).as_expr() - (Xs**2 + 17 * Xs + 121)) == 0, "same F^2 polynomial")

    def kron(P, Q):
        return sp.Matrix(4, 4, lambda i, j: P[i // 2, j // 2] * Q[i % 2, j % 2])
    req(sp.expand(kron(Fp, Fp).charpoly(Xs).as_expr() - (Xs - 11)**2 * (Xs**2 + 17 * Xs + 121)) == 0, "V(x)V")
    req(sp.expand(kron(Fp, Fm).charpoly(Xs).as_expr() - (Xs + 11)**2 * (Xs**2 - 17 * Xs + 121)) == 0, "V(x)V'")
    t = sp.Symbol("t")
    for p in (2, 3, 5, 7):
        f1, f2 = sp.Poly(t**2 + 1, t, modulus=p), sp.Poly(3 * t + 2, t, modulus=p)
        req((f1 + f2)**p == f1**p + f2**p and 2**p != 1 + 1, "x -> x^p is additive on F_p[t], not on Z")
    return {"triple": ["(2,2)", "(9/4,-21/8)", "(338,-6214)"], "line": "37x+2y=78", "permanent": perm,
            "modulus": 4849845, "flip_det": 24856, "cm_inert_ordinary_sum": 0,
            "offset_1583": [dec_round(off_lo, 7, False), dec_round(off_hi, 7, True)],
            "F2_charpoly": "X^2+17X+121 (both)", "open": "W15R-09 calibration without base Frobenius"}


# ---------- SI-08: lines and sextics on the Fermat septic over F_29 ----------
Q29, EPS = 29, 4                  # 4^7 = -1 in F_29 and omega = 16 has order 7
OMG = EPS * EPS % Q29


def _norm(v):
    for c in v:
        if c % Q29:
            inv = pow(c, -1, Q29)
            return tuple(x * inv % Q29 for x in v)
    raise CheckFailure("zero vector")


def si08():
    req(pow(EPS, 7, Q29) == Q29 - 1 and pow(OMG, 7, Q29) == 1 != OMG, "roots of unity in F_29")
    lines = []
    for (p, q), (r, s) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for a in range(7):
            for b in range(7):
                c1, c2 = EPS * pow(OMG, a, Q29) % Q29, EPS * pow(OMG, b, Q29) % Q29
                pts = set()
                for lam, mu in [(1, t) for t in range(Q29)] + [(0, 1)]:
                    v = [0] * 4
                    v[q], v[p], v[s], v[r] = lam, c1 * lam % Q29, mu, c2 * mu % Q29
                    pts.add(_norm(v))
                lines.append(frozenset(pts))
    n = len(lines)
    sev = [pow(c, 7, Q29) for c in range(Q29)]
    req(n == 147 == len(set(lines)), "147 distinct lines")
    req(all(sum(sev[c] for c in v) % Q29 == 0 for L in lines for v in L), "the lines lie on X_7")
    G = [[-5 if i == j else (0 if lines[i].isdisjoint(lines[j]) else 1) for j in range(n)] for i in range(n)]
    req(all(sum(row) == 21 for row in G), "L^2 = -5 and each line meets 26 others")
    idx = {L: i for i, L in enumerate(lines)}
    maps = [lambda v: (v[1], v[0], v[2], v[3]), lambda v: (v[0], v[2], v[1], v[3]),
            lambda v: (v[0], v[1], v[3], v[2]), lambda v: (OMG * v[0] % Q29, v[1], v[2], v[3]),
            lambda v: (v[0], OMG * v[1] % Q29, v[2], v[3]), lambda v: (v[0], v[1], OMG * v[2] % Q29, v[3])]
    gens = []
    for f in maps:
        img = [frozenset(_norm(f(v)) for v in L) for L in lines]
        req(all(L in idx for L in img), "symmetries permute the lines")
        gens.append([idx[L] for L in img])
    req(all(G[g[i]][g[j]] == G[i][j] for g in gens for i in range(n) for j in range(n)), "G is invariant")
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for g in gens:
            if g[i] not in seen:
                seen.add(g[i])
                todo.append(g[i])
    req(len(seen) == n, "the symmetry group is transitive on lines")
    w = [[1] + [0] * (n - 1)]
    for _ in range(4):
        w.append([sum(G[i][k] * w[-1][k] for k in range(n) if w[-1][k]) for i in range(n)])
    req(all(w[4][i] - 343 * w[2][i] - 2058 * w[1][i] == 0 for i in range(n)), "G (G - 21)(G + 7)(G + 14) = 0")
    tr = [Fr(n * w[k][0]) for k in range(4)]   # transitivity: tr G^k = 147 (G^k)_00
    lam = [0, 21, -7, -14]
    M = [[Fr(lv)**k for lv in lam] + [tr[k]] for k in range(4)]
    for c in range(4):
        piv = next(rr for rr in range(c, 4) if M[rr][c])
        M[c], M[piv] = M[piv], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for rr in range(4):
            if rr != c and M[rr][c]:
                M[rr] = [x - M[rr][c] * y for x, y in zip(M[rr], M[c])]
    mult = [M[k][4] for k in range(4)]
    req(mult == [56, 1, 72, 18], "spectrum 0^56 21^1 (-7)^72 (-14)^18")
    rank = n - int(mult[0])
    req(rank == 91, "line lattice rank 91")
    pts = []
    for lead in range(4):
        for tail in range(Q29**(3 - lead)):
            v = [0] * lead + [1]
            for _ in range(3 - lead):
                v.append(tail % Q29)
                tail //= Q29
            if sum(sev[c] for c in v) % Q29 == 0:
                pts.append(tuple(v))
    req(len(pts) == 3129 and set(pts) == set().union(*lines), "X_7(F_29) has 3129 points, all on lines")
    s = sp.Symbol("s")
    f = 7 * s**3 - 7 * s**2 + 1
    req(sp.discriminant(f, s) == 49, "disc(7s^3 - 7s^2 + 1) = 49")
    e1, e2, e3, e4 = sp.symbols("e1 e2 e3 e4")
    pw = [4, e1, e1**2 - 2 * e2]
    pw.append(e1 * pw[2] - e2 * pw[1] + 3 * e3)
    pw.append(e1 * pw[3] - e2 * pw[2] + e3 * pw[1] - 4 * e4)
    for k in range(5, 8):
        pw.append(e1 * pw[k - 1] - e2 * pw[k - 2] + e3 * pw[k - 3] - e4 * pw[k - 4])
    req(sp.expand(pw[7].subs({e2: s * e1**2, e3: (2 * s - 1) * e1**3}) - e1**7 * f) == 0, "p7 = e1^7 f(s)")
    roots = [rv for rv in range(Q29) if (7 * rv**3 - 7 * rv * rv + 1) % Q29 == 0]
    req(roots == [2, 7, 21], "roots 2, 7, 21 mod 29")
    counts = dict.fromkeys(roots, 0)
    for v in pts:
        a1 = sum(v) % Q29
        a2 = sum(v[i] * v[j] for i in range(4) for j in range(i + 1, 4)) % Q29
        a3 = sum(v[i] * v[j] * v[k] for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)) % Q29
        for rv in roots:
            if (a2 - rv * a1 * a1) % Q29 == 0 and (a3 - (2 * rv - 1) * a1**3) % Q29 == 0:
                counts[rv] += 1
    req(list(counts.values()) == [54, 54, 54], "54 F_29-points on each space sextic")
    mu7 = [pow(OMG, k, Q29) for k in range(7)]
    quads = set()
    for rv in roots:
        for dv in ((d0, d1, d2, d3) for d0 in mu7 for d1 in mu7 for d2 in mu7 for d3 in mu7):
            di = [pow(dd, -1, Q29) for dd in dv]
            quads.add(_norm([-2 * rv * di[i] * di[i] % Q29 for i in range(4)]
                            + [2 * (1 - 2 * rv) * di[i] * di[j] % Q29 for i in range(4) for j in range(i + 1, 4)]))
    req(len(quads) == 1029, "1029 distinct quadrics: three mu_7^4-orbits of 343")
    return {"lines": n, "meets": 26, "spectrum": {"0": 56, "21": 1, "-7": 72, "-14": 18}, "rank": rank,
            "X7_F29": len(pts), "disc_f": 49, "roots_mod_29": roots, "points_per_sextic": list(counts.values()),
            "sextics": len(quads), "degree_table_cited": [147, 0, 0, 343, 0, "147+1029"]}


# ---------- SI-09: certified conservation instances ----------
def si09():
    diag = [5, 7, 35]
    img = [(5, 0), (0, 7), (35, 35)]              # f(x, y, z) = (x + z, y + z) on generators of C
    minors = [u[0] * v[1] - u[1] * v[0] for i, u in enumerate(img) for v in img[i + 1:]]
    i_fc = abs(gcd(gcd(minors[0], minors[1]), minors[2]))
    n_nc = 1
    for c, v in zip(diag, (1, 1, -1)):          # kernel Z (1, 1, -1)
        k = c // gcd(c, abs(v))
        n_nc = n_nc * k // gcd(n_nc, k)
    l_c = diag[0] * diag[1] * diag[2]
    req((l_c, i_fc, n_nc) == (1225, 35, 35) and l_c == i_fc * n_nc, "[L:C] = [I:f(C)] [N:N cap C]: 1225 = 35 * 35")
    rad = 1
    for p in sp.factorint(5 * 49 * 54):
        rad *= p
    req(5 + 49 == 54 and rad == 210, "abc triple (5, 49, 54), rad 210")
    for xr in (Fr(5, 54), Fr(49, 54), Fr(49, 5)):
        fac = {**sp.factorint(xr.numerator), **{q: -k for q, k in sp.factorint(xr.denominator).items()}}
        val = Fr(1)
        for p, k in fac.items():
            val *= Fr(p)**k
        req(val == xr, "sum_p v_p(x) log p = log |x|: a valuation-linear carrier nets 0")
    return {"testC_indices": [1225, 35, 35], "abc": [5, 49, 54], "rad": 210, "product_formula_net": 0,
            "open": "net <= 0 for every prime-additive carrier (Lane C class theorem)"}


# ---------- SI-10: no free lower bound ----------
def si10():
    N = sp.Symbol("N", positive=True)
    gap = sp.log(N) - (sp.log(N - 1) - sp.log(sp.log(N / 4)) / 2 + sp.log(sp.Rational(3, 2) / sp.pi) / 2)
    req(sp.limit(gap, N, sp.oo) == sp.oo, "disc height minus forms height -> oo on (1, N-1, N)")
    vals = [sp.N(gap.subs(N, 10**k), 15) for k in (2, 6, 12, 24)]
    req(all(u < v for u, v in zip(vals, vals[1:])) and vals[-1] > 2, "the gap passes 2 by N = 10^24")
    n = sp.Symbol("n", positive=True)
    deligne = -sp.log(1 + n**2) / 2
    req(sp.limit(deligne, n, sp.oo) == -sp.oo and sp.N(deligne.subs(n, 100), 10) < -4,
        "CP-077 Deligne family deg_hat(D) = -1/2 log(1+n^2) -> -oo")
    return {"family": "(1,N-1,N) + CP-077 Z^3", "gap": "log N - log(N-1) + 1/2 log log(N/4) - 1/2 log(3/(2 pi))",
            "cp077_deligne": "-1/2 log(1+n^2) -> -oo",
            "gap_at_1e6": f"{float(vals[1]):.6f}", "registry": sorted(REGISTRY),
            "open": "unrestricted lower disc height; global lower disc-product bound"}


REGISTRY = {  # certified lower bounds that a candidate may bind to a symbol
    "residue_count_d": (Fr(1), "structural: d >= 1 labelled residue centres"),
    "jet_order_m": (Fr(1), "structural: m >= 1"),
    "T1_hdisc_E0_lower": (Fr(-929913, 10**6), "T1 bracket lower end on y^2 = x^3 - 2x (audited paper proof)"),
    "M77_height_lower": (Fr(-946520, 10**6), "#77 Lean bracket lower end (Gate-B #24)"),
    "kappa_277a_lower": (Fr(-53134, 10**4), "W10-05 certified kappa enclosure"),
}

CASES = [("SI-01", "+", "Dioph", si01), ("SI-02", "+", "Dioph", si02), ("SI-03", "+", "Dioph", si03),
         ("SI-04", "-", "Pres", si04), ("SI-05", "+", "Anal", si05), ("SI-06", "-", "Anal", si06),
         ("SI-07", "-", "Anal", si07), ("SI-08", "+", "Geom", si08), ("SI-09", "-", "Cross", si09),
         ("SI-10", "-", "Cross", si10)]

DOC_TIES = ["7/8", "5/4", "1/4", "3/8", "Sw_3/12", "438.1382", "54191/20000", "6751/2500", "13087/5000", "165/32",
            "-0.929913", "-0.768210", "(-5.3134, -3.6079)", "[-4.8692, -3.9764]", "5/3", "-16", "-4", "8w4",
            "Z = X - 2", "(X - Y^2)^2 + Y", "(338, -6214)", "-0.899118", "1583", "X^2 + 17X + 121", "91", "1029", "54",
            "d*C(m+1,2)", "1225", "1+n^2", "NOT_YET_REFUTED", "VALIDATED", "CONDITIONAL_ON_LOWER_BOUND"]


def verify_atlas():
    t0 = time.perf_counter()
    facts, rows, ok = {}, [], 0
    for cid, role, pillar, fn in CASES:
        t = time.perf_counter()
        try:
            facts[cid] = fn()
            status = "PASS"
            ok += 1
        except Exception as exc:  # noqa: BLE001 - every failure becomes a FAIL row
            facts[cid] = {"error": f"{type(exc).__name__}: {exc}"}
            status = "FAIL"
        rows.append((cid, role, pillar, status, (time.perf_counter() - t) * 1000, facts[cid]))
    print(f"{'ID':6}{'role':5}{'pillar':7}{'result':7}{'ms':>6}  headline")
    for cid, role, pillar, status, ms, fc in rows:
        head = fc.get("error") or ", ".join(f"{k}={v}" for k, v in list(fc.items())[:3])
        print(f"{cid:6}{role:5}{pillar:7}{status:7}{ms:6.0f}  {head[:100]}")
    digest = hashlib.sha256(json.dumps(facts, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    doc = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, "calibration", "ATLAS.md")
    doc_ok = os.path.exists(doc)
    if doc_ok:
        with open(doc, encoding="utf-8") as fh:
            text = fh.read()
        missing = [lit for lit in DOC_TIES if lit not in text]
        doc_ok = not missing
        print(f"doc ties: {len(DOC_TIES) - len(missing)}/{len(DOC_TIES)} literals found in calibration/ATLAS.md"
              + (f"; missing {missing}" if missing else ""))
    else:
        print("doc ties: calibration/ATLAS.md not found")
    print(f"canonical facts SHA-256: {digest}")
    verdict = "PASS" if ok == len(CASES) and doc_ok else "FAIL"
    print(f"{verdict}: {ok}/{len(CASES)} controls in {time.perf_counter() - t0:.2f} s after imports. "
          "A pass is NOT_YET_REFUTED, never VALIDATED.")
    return 0 if verdict == "PASS" else 1


# ---------- screening ----------
KEYS = ["id", "claim_type", "scope", "prime_additive", "jet_symbol", "gain_expr", "cost_expr",
        "certified_symbols", "invariants", "wild_slopes", "trap_gains", "offset_11a1_X1583",
        "assumed_lower_bounds"]
WILD = {"x3-x_p2": Fr(7, 8), "x3-2x_p2": Fr(5, 4), "x3+1_p3": Fr(1, 4)}
TRAPS = {"ZX2", "shear_quartic", "8w4_Q", "U2U-3U", "cm_E0xE0"}
OFFSET_1583 = (Fr(-899118, 10**6), Fr(-899117, 10**6))
FUNCS = {"log": sp.log, "sqrt": sp.sqrt, "Abs": sp.Abs, "exp": sp.exp}
CONSTS = {"pi": sp.pi}
KILLS = ["CONSERVATION_COLLAPSE", "BASIS_DEPENDENT", "WILD_SLOPE_MISMATCH", "FALSE_POSITIVE_ON_TRAP"]
DOWNGRADE = "UNPROVED_LOWER_BOUND_SMUGGLED"
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9]{0,11}")


def safe_expr(text, assume=None, allowed=None):
    """Build a SymPy expression from a whitelisted arithmetic AST; nothing is evaluated by Python."""
    if isinstance(text, bool) or not isinstance(text, (str, int, float)):
        raise SpecError(f"expression must be a string: {text!r}")
    text = text if isinstance(text, str) else repr(text)
    if not text.strip() or len(text) > 300:
        raise SpecError(f"expression must be 1..300 characters: {text!r}")
    try:
        tree = ast.parse(text.replace("^", "**"), mode="eval")
    except SyntaxError as exc:
        raise SpecError(f"cannot parse {text!r}") from exc

    def conv(node):
        if isinstance(node, ast.Constant) and type(node.value) in (int, float):
            if type(node.value) is float:
                return sp.Rational(repr(node.value))
            if abs(node.value) > 10**60:
                raise SpecError("integer literal too large")
            return sp.Integer(node.value)
        if isinstance(node, ast.Name):
            if node.id in CONSTS:
                return CONSTS[node.id]
            if not IDENT.fullmatch(node.id) or node.id in FUNCS or (allowed is not None and node.id not in allowed):
                raise SpecError(f"symbol {node.id!r} not allowed here")
            return sp.Symbol(node.id, **(assume or {}).get(node.id, {"real": True}))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
            val = conv(node.operand)
            return -val if isinstance(node.op, ast.USub) else val
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.Pow)):
            left, right = conv(node.left), conv(node.right)
            if isinstance(node.op, ast.Add):
                return left + right
            if isinstance(node.op, ast.Sub):
                return left - right
            if isinstance(node.op, ast.Mult):
                return left * right
            if isinstance(node.op, ast.Div):
                if right == 0:
                    raise SpecError("division by zero")
                return left / right
            small = right.is_Rational and abs(right) <= 64
            if not (small or (right.free_symbols and not right.has(sp.Pow))):
                raise SpecError("exponents must be rationals of size <= 64 or power-free symbolic")
            if small and left.is_Rational and max(len(str(abs(left.p))), len(str(left.q))) * abs(right) > 4000:
                raise SpecError("power too large")
            return left**right
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in FUNCS
                and len(node.args) == 1 and not node.keywords):
            return FUNCS[node.func.id](conv(node.args[0]))
        raise SpecError(f"disallowed syntax in {text!r}")
    expr = conv(tree.body)
    if expr.has(sp.zoo, sp.oo, -sp.oo, sp.nan):
        raise SpecError(f"non-finite expression {text!r}")
    return expr


def _positivity(spec, cert, declared):
    m = spec["jet_symbol"]
    if not (isinstance(m, str) and IDENT.fullmatch(m)):
        raise SpecError("jet_symbol must be a plain identifier")
    assume = {m: {"positive": True}}
    for sym, key in cert.items():
        assume[sym] = {"positive": True} if REGISTRY[key][0] >= 1 else {"real": True}
    net = sp.expand(safe_expr(spec["gain_expr"], assume) - safe_expr(spec["cost_expr"], assume))
    msym = sp.Symbol(m, positive=True)
    try:
        poly = sp.Poly(net, msym)
        target, deg = poly.LC(), poly.degree()
    except sp.PolynomialError:
        target, deg = sp.limit(net, msym, sp.oo), None
    codes, notes = [], []
    if spec["prime_additive"] == "valuation_linear":
        codes.append(("CONSERVATION_COLLAPSE", "valuation-linear prime-additive carrier: the product formula forces net 0"))
    elif net == 0:
        codes.append(("CONSERVATION_COLLAPSE", "gain - cost is identically 0"))
    elif target.is_negative or (deg is None and (target == -sp.oo or target.is_nonpositive)):
        where = f"leading coefficient of {m}^{deg}" if deg is not None else f"limit as {m} -> oo"
        codes.append(("CONSERVATION_COLLAPSE", f"{where} of gain - cost is {target}, never positive"))
    if spec["prime_additive"] == "nonlinear":
        notes.append("nonlinear prime-additive carrier: the Lane C class theorem is OPEN, so no kill")
    if codes or target.is_positive:
        return codes, notes
    flagged = sorted(sym.name for sym in target.free_symbols - {msym} if sym.name not in cert)
    smuggled = flagged if spec["scope"] == "unconditional" else [f for f in flagged if f not in declared]
    if smuggled:
        codes.append((DOWNGRADE, f"asymptotic positivity needs uncertified lower bounds on {smuggled}"))
    elif flagged:
        notes.append(f"conditional on the declared lower bounds for {flagged}")
    return codes, notes


def screen(spec):
    if not isinstance(spec, dict) or sorted(spec) != sorted(KEYS):
        raise SpecError(f"a candidate has exactly the 13 keys {KEYS}")
    for key, allowed in (("claim_type", ("positivity", "conservation", "invariant", "exploration")),
                         ("scope", ("unconditional", "conditional")),
                         ("prime_additive", ("none", "valuation_linear", "nonlinear"))):
        if spec[key] not in allowed:
            raise SpecError(f"{key} must be one of {allowed}")
    cert = spec["certified_symbols"] or {}
    if not isinstance(cert, dict) or any(not IDENT.fullmatch(str(k)) or v not in REGISTRY for k, v in cert.items()):
        raise SpecError(f"certified_symbols maps symbols to registry entries {sorted(REGISTRY)}")
    declared = set()
    for item in spec["assumed_lower_bounds"] or []:
        mt = re.fullmatch(r"\s*([A-Za-z][A-Za-z0-9]{0,11})\s*(>=|>)\s*(.+)", str(item))
        if not mt:
            raise SpecError(f"an assumed bound reads '<symbol> >= <expr>': {item!r}")
        safe_expr(mt.group(3))
        declared.add(mt.group(1))
    codes, notes = _positivity(spec, cert, declared) if spec["claim_type"] == "positivity" else ([], [])
    inv = spec["invariants"] or {}
    if not isinstance(inv, dict) or set(inv) - {"gl2z", "weierstrass"}:
        raise SpecError("invariants keys are gl2z and weierstrass")
    if inv.get("gl2z"):
        sym = {k: sp.Symbol(k, integer=True) for k in "abcd"}
        e = safe_expr(inv["gl2z"], {k: {"integer": True} for k in "abcd"}, allowed=set(sym))
        vals = sorted({str(sp.nsimplify(e.subs({sym["a"]: M[0][0], sym["b"]: M[0][1], sym["c"]: M[1][0],
                                                   sym["d"]: M[1][1]}))) for M in ORBIT})
        if len(vals) > 1:
            codes.append(("BASIS_DEPENDENT", f"gl2z invariant takes {vals} on the bases of j: Z[2i] -> Z[i]"))
    if inv.get("weierstrass"):
        names = ("mu", "c4", "c6", "Delta")
        sym = {k: sp.Symbol(k, positive=True) for k in names}
        e = safe_expr(inv["weierstrass"], {k: {"positive": True} for k in names}, allowed=set(names))
        base = dict(zip(sym.values(), (sp.Rational(3, 2), sp.Rational(7, 3), sp.Rational(5, 2), sp.Rational(11, 7))))
        for u in (2, 3):
            scaled = dict(zip(sym.values(), (u * base[sym["mu"]], base[sym["c4"]] / u**4, base[sym["c6"]] / u**6,
                                             base[sym["Delta"]] / u**12)))
            if sp.simplify(e.subs(scaled) - e.subs(base)) != 0:
                codes.append(("BASIS_DEPENDENT", f"Weierstrass rescaling by u = {u} changes the claimed invariant"))
                break
    ws = spec["wild_slopes"] or {}
    if not isinstance(ws, dict) or set(ws) - set(WILD):
        raise SpecError(f"wild_slopes keys are {sorted(WILD)}")
    try:
        bad = {k: str(v) for k, v in ws.items() if Fr(str(v)) != WILD[k]}
    except ValueError as exc:
        raise SpecError("wild slopes are exact rationals such as \"7/8\"") from exc
    if bad:
        codes.append(("WILD_SLOPE_MISMATCH", f"claimed {bad}; certified {[f'{k}={WILD[k]}' for k in bad]}"))
    tg = spec["trap_gains"] or {}
    if not isinstance(tg, dict) or set(tg) - TRAPS:
        raise SpecError(f"trap_gains keys are {sorted(TRAPS)}")
    hits = [k for k, v in sorted(tg.items()) if safe_expr(v, allowed=set()).is_positive]
    off = spec["offset_11a1_X1583"]
    if off is not None:
        if not (isinstance(off, list) and len(off) == 2):
            raise SpecError("offset_11a1_X1583 is null or [lo, hi]")
        lo, hi = (Fr(str(sp.N(safe_expr(t, allowed=set()), 30))) for t in off)
        if hi < OFFSET_1583[0] or lo > OFFSET_1583[1]:
            hits.append("11a1_X1583 (certified offset in (-0.899118, -0.899117))")
    if hits:
        codes.append(("FALSE_POSITIVE_ON_TRAP", f"positive gain or excluded value on {hits}"))
    killed = any(c in KILLS for c, _ in codes)
    verdict = "KILLED" if killed else ("CONDITIONAL_ON_LOWER_BOUND" if codes else "NOT_YET_REFUTED")
    return {"id": spec["id"], "verdict": verdict, "codes": [c for c, _ in codes],
            "details": [d for _, d in codes], "notes": notes, "scope": spec["scope"]}


def report(res):
    print(f"[{res['verdict']}] {res['id']} (declared scope: {res['scope']})")
    for c, d in zip(res["codes"], res["details"]):
        print(f"  {c}: {d}")
    for note in res["notes"]:
        print(f"  note: {note}")
    print(json.dumps(res, sort_keys=True))
    return 1 if res["verdict"] == "KILLED" else 0


def _clean():
    return {"id": "fixture-clean-conditional", "claim_type": "positivity", "scope": "conditional",
            "prime_additive": "none", "jet_symbol": "m", "gain_expr": "m^2*h", "cost_expr": "d*m*(m+1)/2",
            "certified_symbols": {"d": "residue_count_d"},
            "invariants": {"gl2z": "Abs(a*d-b*c)", "weierstrass": "mu^4*c4"},
            "wild_slopes": {"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"},
            "trap_gains": {"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "0"},
            "offset_11a1_X1583": None, "assumed_lower_bounds": ["h > d/2"]}


def _variant(name, **kw):
    spec = _clean()
    spec.update(kw, id=name)
    return spec


FIXTURES = [
    (_clean(), "NOT_YET_REFUTED", []),
    (_variant("fixture-linear-gain-vs-jet-cost", scope="unconditional", gain_expr="m*h", assumed_lower_bounds=[]),
     "KILLED", ["CONSERVATION_COLLAPSE"]),
    (_variant("fixture-entry-sum-invariant", claim_type="invariant", gain_expr=None, cost_expr=None,
              invariants={"gl2z": "a+b+c+d", "weierstrass": "mu^4*c4"}), "KILLED", ["BASIS_DEPENDENT"]),
    (_variant("fixture-kodaira-slope", claim_type="exploration", gain_expr=None, cost_expr=None,
              wild_slopes={"x3-x_p2": "3/4"}), "KILLED", ["WILD_SLOPE_MISMATCH"]),
    (_variant("fixture-testc-triple-gain", claim_type="exploration", gain_expr=None, cost_expr=None,
              trap_gains={"U2U-3U": "log(4849845/223860)"}), "KILLED", ["FALSE_POSITIVE_ON_TRAP"]),
    (_variant("fixture-smuggled-lower-bound", scope="unconditional", gain_expr="m^2*(L+1)", cost_expr="m*(m+1)/2",
              certified_symbols={}, assumed_lower_bounds=[]), "CONDITIONAL_ON_LOWER_BOUND", [DOWNGRADE]),
]


def self_test():
    t0 = time.perf_counter()
    fired, good = set(), True
    for spec, verdict, codes in FIXTURES:
        res = screen(spec)
        ok = res["verdict"] == verdict and res["codes"] == codes
        good &= ok
        fired.update(res["codes"])
        print(f"{'ok ' if ok else 'BAD'} {spec['id']:33} -> {res['verdict']:27} {res['codes']}")
    guards = [screen(_variant("guard-product-formula", scope="unconditional", gain_expr="m^2", cost_expr="m",
                              prime_additive="valuation_linear", assumed_lower_bounds=[]))["codes"],
              screen(_variant("guard-f3-interval", claim_type="exploration", gain_expr=None, cost_expr=None,
                              offset_11a1_X1583=["-0.96", "-0.90"]))["codes"],
              screen(_variant("guard-nonlinear-open", prime_additive="nonlinear"))["verdict"]]
    for bad in ({**_clean(), "extra": 1}, _variant("guard-attr", gain_expr="m.__class__"),
                _variant("guard-tower", gain_expr="2^(2^(2^99))")):
        try:
            screen(bad)
            guards.append("accepted")
        except SpecError:
            guards.append("SpecError")
    expect = [["CONSERVATION_COLLAPSE"], ["FALSE_POSITIVE_ON_TRAP"], "NOT_YET_REFUTED"] + ["SpecError"] * 3
    gok = guards == expect
    print(f"{'ok ' if gok else 'BAD'} guards: product-formula kill, F3-interval kill, nonlinear carrier left OPEN, "
          f"3 malformed specs rejected")
    allfired = fired == set(KILLS) | {DOWNGRADE}
    verdict = "PASS" if good and gok and allfired else "FAIL"
    print(f"{verdict}: 6 fixtures + 6 guards, {len(fired)}/5 codes fired, {time.perf_counter() - t0:.2f} s after imports")
    return 0 if verdict == "PASS" else 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify-atlas", action="store_true", help="recompute SI-01..SI-10")
    mode.add_argument("--screen", metavar="CANDIDATE_JSON", help="screen one candidate")
    mode.add_argument("--self-test", action="store_true", help="run the built-in fixtures")
    args = ap.parse_args(argv)

    def _alarm(signum, frame):
        raise TimeoutError("15 s guard expired")
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(15)
    try:
        if args.verify_atlas:
            return verify_atlas()
        if args.self_test:
            return self_test()
        try:
            with open(args.screen, encoding="utf-8") as fh:
                spec = json.load(fh)
            return report(screen(spec))
        except (OSError, ValueError, SpecError) as exc:
            print(f"[INVALID] {type(exc).__name__}: {exc}")
            return 2
    finally:
        signal.alarm(0)


if __name__ == "__main__":
    sys.exit(main())
