#!/usr/bin/env python3
"""Second-family adversarial audit & Wave 17 red-team SymPy checks (Carbon).

NOTE: Holdout H1 remains strictly sealed and is NEVER referenced or evaluated.
"""

from __future__ import annotations
import math
import mpmath as mp
import sympy as sp


def v2_rat(q: sp.Rational) -> int:
    q = sp.Rational(q)
    if q == 0:
        return 10**6
    n, d = abs(int(q.p)), abs(int(q.q))
    return ((n & -n).bit_length() - 1) - ((d & -d).bit_length() - 1)


def check_part1_q8_and_breaks() -> None:
    """Verify Q_8 inertia and exact lower/upper breaks for x^3-2x, x^3+x, x^3-x."""
    s, w, u, T = sp.symbols("s w u T")

    # 1. E1: y^2 = x^3 - 2x over K = Q_2^nr (s^2 = -3 in K, w^4 = 3).
    def red_w(e: sp.Expr) -> sp.Expr:
        return sp.rem(sp.rem(sp.expand(e), s**2 + 3, s), w**4 - 3, w)

    i_w = s * w**2 / 3
    assert red_w(i_w**2 + 1) == 0
    assert red_w((w + s * w**3 / 3) ** 2 - 2 * s) == 0
    assert red_w((w - s * w**3 / 3) ** 2 + 2 * s) == 0
    x1 = (1 + w**2) * w**3 / 3
    x2 = i_w * (w**2 - 1) * w**3 / 3
    assert red_w(3 * x1**4 - 12 * x1**2 - 4) == 0
    assert red_w(3 * x2**4 - 12 * x2**2 - 4) == 0
    y1_sq = red_w(x1**3 - 2 * x1)
    y2_sq = red_w(x2**3 - 2 * x2)
    # y1^2 * y2^2 is a square in K(w) => [K(E1[3]):K] = 8, Gal = Q_8.
    assert red_w(y1_sq * y2_sq - (sp.Rational(4, 3) * (w - s * w**3 / 3)) ** 2) == 0
    Y = sp.Symbol("Y")
    eisen_w = sp.Poly((Y + 1) ** 4 - 3, Y)
    assert [v2_rat(c) for c in eisen_w.all_coeffs()] == [0, 2, 1, 2, 1]
    assert v2_rat(sp.discriminant(eisen_w)) == 8  # lower breaks (1,3), upper (1,2)

    # 2. E2: y^2 = x^3 + x and E0: y^2 = x^3 - x over M = K(12^(1/4)), u^4 = 12.
    def red_u(e: sp.Expr) -> sp.Expr:
        return sp.rem(sp.rem(sp.expand(e), s**2 + 3, s), u**4 - 12, u)

    i_u = s * u**2 / 6
    assert red_u(i_u**2 + 1) == 0
    for A_coeff, x_u in [(1, (6 * u - u**3) / 12), (-1, (6 * u + u**3) / 12)]:
        x_u2 = red_u(x_u.subs(u, i_u * u))
        assert red_u(3 * x_u**4 + 6 * A_coeff * x_u**2 - 1) == 0
        assert red_u(3 * x_u2**4 + 6 * A_coeff * x_u2**2 - 1) == 0
        ya, yb = red_u(x_u**3 + A_coeff * x_u), red_u(x_u2**3 + A_coeff * x_u2)
        assert red_u(ya * yb - (sp.Rational(1, 3) * (u - 2 * s * u**3 / 12)) ** 2) == 0

    # Exact Eisenstein uniformizer T of K(12^(1/4)): T^4 + 2T^3 - 12T^2 + 8T - 2 = 0.
    minp = T**4 + 2 * T**3 - 12 * T**2 + 8 * T - 2
    assert [v2_rat(c) for c in sp.Poly(minp, T).all_coeffs()] == [0, 1, 2, 3, 1]
    assert v2_rat(sp.discriminant(sp.Poly(minp, T))) == 6  # lower breaks (1), V_4

    u_in_T = (-5 * T**3 - 11 * T**2 + 62 * T - 22) / 7
    assert sp.rem(sp.expand(u_in_T**4 - 12), minp, T) == 0
    inv_T4 = sp.rem(((T**3 + 2 * T**2 - 12 * T + 8) / 2) ** 4, minp, T)

    def vM(expr: sp.Expr) -> int:
        cols = [
            [sp.Poly(sp.rem(expr * T**k, minp, T), T).coeff_monomial(T**j) for j in range(4)]
            for k in range(4)
        ]
        return v2_rat(sp.Matrix(cols).det())

    # Square-defect k in {1,3,5,7} gives top break t_top = 8 - k.
    U_E2 = sp.rem(((6 * u_in_T - u_in_T**3) / 12) ** 3 + (6 * u_in_T - u_in_T**3) / 12, minp, T)
    U_E2 = sp.rem(U_E2 * inv_T4, minp, T)
    U_E0 = sp.rem(((6 * u_in_T + u_in_T**3) / 12) ** 3 - (6 * u_in_T + u_in_T**3) / 12, minp, T)
    U_E0 = sp.rem(U_E0 * inv_T4, minp, T)
    assert vM(U_E2 - (1 + T) ** 2) == 3  # k=3 => t_top=5, lower (1,5), upper (1,2), Sw=4
    assert vM(U_E0 - 1) == 5  # k=5 => t_top=3, lower (1,3), upper (1,3/2), Sw=3


def check_part1_lemma_r_and_t4_and_h3_and_si04() -> None:
    """Check Lemma R Q-denominator example, T-4+/T-4++ growth, H3, and SI-04(b) locus."""
    # Lemma R: r(x,y) = (x - y)/6 lies in Q[x,y] \ Z[x,y] yet rad(ab(a+b))*r(a,b) in Z!
    for a in range(1, 25):
        for b in range(1, 25):
            if math.gcd(a, b) == 1:
                rad = math.prod(sp.primefactors(a * b * (a + b)))
                assert (rad * (a - b)) % 6 == 0

    # T-4+ closed form & exponential vertical growth vs T-4++ finite-order break (A = 11/14 < 1).
    mp.mp.dps = 30
    ep, em = mp.exp(1j * mp.pi / 4), mp.exp(-1j * mp.pi / 4)

    def G_t4p(z_val: complex) -> mp.mpc:
        zv = mp.mpc(z_val)
        return (mp.sqrt(mp.pi) / 4) * (
            ep * mp.exp(1j * zv**2 / 4) * mp.erfc(ep * zv / 2)
            + em * mp.exp(-1j * zv**2 / 4) * mp.erfc(em * zv / 2)
        )

    z0 = mp.mpc(1.1, 0.6)
    rot_quad = 0.5 * (
        ep * mp.quad(lambda r: mp.exp(-(r**2) - ep * z0 * r), [0, mp.inf])
        + em * mp.quad(lambda r: mp.exp(-(r**2) - em * z0 * r), [0, mp.inf])
    )
    assert abs(G_t4p(z0) - rot_quad) < mp.mpf("1e-24")
    ratio_40 = abs(G_t4p(-0.25 + 40j)) / ((mp.sqrt(mp.pi) / 2) * mp.exp(0.125 * 40))
    assert abs(ratio_40 - 1) < mp.mpf("1e-4")

    # T-4++: int_1^inf y^(z-1) cos(y) dy has removable poles at z = -2k and polynomial |t| growth.
    z = sp.Symbol("z")
    gc = sp.gamma(z) * sp.cos(sp.pi * z / 2)
    for k in range(4):
        assert sp.limit((z + 2 * k) * gc, z, -2 * k) == sp.Rational((-1) ** k, sp.factorial(2 * k))
    mp.mp.dps = 60
    vals = []
    for t_val in (20, 40):
        s_mp = mp.mpc("0.5", t_val)
        z_mp = (mp.mpf("0.6") - s_mp) / mp.mpf("0.35")
        ser = mp.nsum(lambda k: (-1) ** int(k) / (mp.fac(2 * int(k)) * (z_mp + 2 * int(k))), [0, 90])
        M_val = (mp.gamma(z_mp) * mp.cos(mp.pi * z_mp / 2) - ser) / mp.mpf("0.35")
        vals.append(float(abs(s_mp * M_val) / (t_val ** (mp.mpf(11) / 14))))
    assert abs(vals[0] - vals[1]) / vals[1] < 0.01  # order 11/14 < 1 confirmed!

    # H3: A_5 character difference sqrt(5) and Perron pole 2/sqrt(5) * 2Z = (4/sqrt(5))Z.
    phi, phip = (1 + sp.sqrt(5)) / 2, (1 - sp.sqrt(5)) / 2
    assert sp.simplify(phi - phip - sp.sqrt(5)) == 0
    assert sp.simplify((1 / sp.sqrt(5)) * (1 / sp.Rational(1, 2)) * 2 - 4 / sp.sqrt(5)) == 0

    # SI-04(b): E0 splits P0 = (1+pi^2, pi^2*(1+pi^2)) over K4=Q_2(pi) while w^4+pi^2 stays irreducible.
    pi, w = sp.symbols("pi w")
    assert sp.rem((1 + pi**2) ** 3 - (1 + pi**2) - (pi**2 * (1 + pi**2)) ** 2, pi**4 - 2, pi) == 0
    assert sp.Poly(w**4 + sp.sqrt(2), w, extension=[sp.root(2, 4)]).is_irreducible


def check_part2_rival3_and_h2_cheat() -> None:
    """Verify Rival 3' semistable Frey dyadic collapse and H2 pure-ring Frobenius cheat."""
    # Semistable Frey minimal models: (-5, 32, 27) -> N=30, (-1, 64, 63) -> N=42 have v2(c4_min)=0.
    for A, B in [(-5, 32), (-1, 64)]:
        a1, a2, a4 = 1, (B - A - 1) // 4, -(A * B) // 16
        c4_min = (a1**2 + 4 * a2) ** 2 - 48 * a4
        assert v2_rat(c4_min) == 0  # multiplicative reduction at 2 => f_2 = 1, Sw_2 = 0

    # Pure-ring Frobenius reconstruction of d/dt in R = GF(3)[t] without d/dt or P^1_lambda:
    t = sp.Symbol("t")
    u = sp.Poly(2 * t + (t**2 + 1) ** 3, t, domain=sp.GF(3))
    a = sp.Poly(t**7 + t**6 + t**3, t, domain=sp.GF(3))  # (t^3*(t^4+t^3+1), 1, a+1)
    a0 = sp.Poly(t**6 + t**3 + t**6 * (t**2 + 1) ** 3, t, domain=sp.GF(3))
    a1 = sp.Poly(2 * t**6, t, domain=sp.GF(3))
    assert a0 + a1 * u == a
    assert all(m[0] % 3 == 0 for p_i in (a0, a1) for m in p_i.monoms())
    D_u_a = a1  # reconstructs (u')^{-1} * a'(t) purely from R^3-module coordinates
    assert sp.Poly(2, t, domain=sp.GF(3)) * D_u_a == a.diff()


if __name__ == "__main__":
    check_part1_q8_and_breaks()
    check_part1_lemma_r_and_t4_and_h3_and_si04()
    check_part2_rival3_and_h2_cheat()
    print("ALL CARBON W17 RED-TEAM & FABLE AUDIT CHECKS PASSED.")
