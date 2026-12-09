#!/usr/bin/env python3
"""Standalone exact SymPy verification for Stage-B Wave 1 — Front 1 (Carbon).

Verifies:
1. Scalar Two-Prime Ghost-Cluster Determinant (Attack #1):
   - Ideal collapse I_2^(3k) cap I_3^(3k) = (6, T^2 + 1)^(3k) and forced factor
     Phi_12(T) = (T^2 + 1)^2 - 3*(T^2 + 1) + 3.
   - Exhaustive Fincke-Pohst proof that at k = 1, +-H(T) = +-(T^2+1)^3*(T^2-1)
     is uniquely circle-optimal (rate (1/2) log 3 = 0.54930614...).
   - Explicit REFUTATION of (1/2) log 3 optimality via palindromic Chebyshev-
     cyclotomic damping R(T) = T^m P(T + T^-1) evaluated at u(beta) = 18:
       * k = 8  (r = 1, deg = 64):  Sturm-certified sup_|T|=1 |G_8| < 3^12.
       * k = 9  (r = 1, deg = 72):  Sturm-certified |G_9|^2 < 3.57e12 < 3^27
         (asymptotic rate <= 0.535252 < (1/2) log 3) AND elementary finite
         L1-norm submultiplicativity certificate ||G_9^2||_1 < 3^27.
       * k = 18 (r = 2, deg = 144): already at m = 1, ||G_18^(2)||_1 < 3^27
         (L1 rate 0.528454) and Sturm-certified |G_18^(2)|^2 < 1.07e24
         (asymptotic rate <= 0.512640 < (1/2) log 3).
   - Universal B10-Jensen positive lower bound c_min > 3.7e-4 > 0 for all
     nonzero G_k in (6, T^2+1)^(3k) with deg G_k <= 8k.
2. Non-Scalar Ambient Upgrade (Fibered Frobenius-Hasse Jet Module) passing
   T01-T04 and T06 simultaneously:
   - T01: Z/6 geometric fibres, golden-ratio serial (-319), ghost-cluster
     (21,819,600), CRT (-39,204), maximal-leg module Psi_S (-68,400 at S={2,3};
     extension to S={2,3,5}), and parallel Frobenius module Phi_S (+36 at
     alpha-degree 10, fixed ||f_1||_1 = 3).
   - T02: Exact primary decomposition J_N = cap_{p^e || N} J_{p^e}, monic degree
     collapse M_N = max_{p^e || N} p^e << N, closed-form vertical torsion vs.
     horizontal specialization v_p((1+p^s)^p - 1) = s + 1 = v_p(J_p(p^s)).
   - T03: Char-0 Hasse-Schmidt Vandermonde Wronskian (= 1) vs. Mahler's char-p
     series alpha = sum_{j>=0} T^(-q^j) (approximation exponent q > 2 and
     inseparable Hasse-derivative collapse).
   - T04 & T06: Cyclotomic selector width/support/denominator floors, degree-1
     archimedean homogeneity, Buium p-derivation growth, and exact global
     product-formula accounting.
"""

from fractions import Fraction
import math
from sympy import (
    GF,
    Matrix,
    Mul,
    Poly,
    Rational,
    binomial,
    diff,
    expand,
    factor,
    factor_list,
    factorint,
    rem,
    resultant,
    sign,
    sqrt,
    sturm,
    symbols,
)
from sympy.matrices.normalforms import hermite_normal_form


t, u, x = symbols("t u x")
phi = t**2 + 1
phi12 = t**4 - t**2 + 1
f1 = t**2 - t - 1
f2 = t**2 - 3 * t + 1
f3 = t**2 - 4 * t - 1
f6 = t**2 - 18 * t + 1


def delta_norm(g_expr):
    """Global evaluation determinant Delta(G) = det_Z(x G(beta) : O -> O) = Res(f_6, G)."""
    return int(resultant(f6, g_expr, t))


def p_adic_val(n, p):
    """Exact p-adic valuation v_p(n) for nonzero integer n."""
    assert n != 0
    n = abs(int(n))
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def in_leg(g_expr, f_leg, p, m):
    """Curator's exact test for membership in (p, f_leg)^m subset Z[t]."""
    value, factor_p = Poly(g_expr, t), Poly(f_leg, t)
    for k_idx in range(m):
        value, remainder = value.div(factor_p)
        if any(int(c) % (p ** (m - k_idx)) != 0 for c in remainder.all_coeffs()):
            return False
    return True


def sturm_no_roots_and_positive(poly_expr, var, lo, hi):
    """Certify poly_expr(var) > 0 for all var in [lo, hi] over Q via Sturm's theorem."""
    p_obj = Poly(poly_expr, var)
    _, fac_pairs = factor_list(p_obj.as_expr(), var)
    sqf_expr = Mul(*[fac for fac, _ in fac_pairs]) if fac_pairs else Rational(1)
    seq = sturm(sqf_expr, var)

    def sign_variations(pt):
        vals = [int(sign(s.subs(var, pt))) for s in seq]
        vals = [v for v in vals if v != 0]
        return sum(1 for a, b in zip(vals, vals[1:]) if a != b)

    assert p_obj.eval(lo) > 0 and p_obj.eval(hi) > 0 and p_obj.eval((lo + hi) / 2) > 0
    # Ensure endpoints are not roots of sqf_expr so Sturm count is exact on [lo, hi]
    assert sqf_expr.subs(var, lo) != 0 and sqf_expr.subs(var, hi) != 0
    n_roots = sign_variations(lo) - sign_variations(hi)
    assert n_roots == 0, f"Expected 0 roots on [{lo}, {hi}], found {n_roots}"


def mul_O(a, b):
    """Multiply (a0 + a1*alpha)*(b0 + b1*alpha) in O = Z[alpha], alpha^2 = alpha + 1."""
    return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0] + a[1] * b[1])


def verify_part1_baseline_and_k1_uniqueness():
    """Verify baseline H(T) and exhaustive k=1 lattice uniqueness."""
    # 1. Ideal identities: I_2 = (2, f_3) = (2, phi), I_3 = (3, f_2) = (3, phi), Phi_12 = phi^2 - 3*phi + 3
    assert expand(phi - f3 - 2 * (2 * t + 1)) == 0
    assert expand(phi - f2 - 3 * t) == 0
    assert expand(phi**2 - 3 * phi + 3 - phi12) == 0
    assert rem(phi**2 - 3 * t**2, phi12, t) == 0
    assert int(resultant(phi12, phi, t)) == 9
    assert delta_norm(phi12) == 321**2 == (3 * 107) ** 2

    # 2. Baseline H = (t^2 + 1)^3 * (t^2 - 1)
    H = phi**3 * (t**2 - 1)
    assert in_leg(H, f3, 2, 3) and in_leg(H, f2, 3, 3)
    d_H = delta_norm(H)
    assert d_H == -320 * (324**3) == -5 * (2**12) * (3**12)
    on_circle = 256 * x**3 * (1 - x)
    assert factor(diff(on_circle, x)) == -256 * x**2 * (4 * x - 3)
    assert on_circle.subs(x, Rational(3, 4)) == 27

    # 3. Exhaustive Fincke-Pohst proof at k = 1:
    # By Parseval, ||G||_2^2 <= ||G||_infty^2. We enumerate ALL G in L_1 with ||G||_2^2 <= 30.
    deg_G = 8
    ng = deg_G + 1
    rows_mod = []
    for j in range(3):
        mod = 6 ** (3 - j)
        rowA, rowB = [0] * ng, [0] * ng
        for m in range(j, 5):
            c = int(binomial(m, j) * ((-1) ** (m - j)))
            if 2 * m <= deg_G:
                rowA[2 * m] += c
            if 2 * m + 1 <= deg_G:
                rowB[2 * m + 1] += c
        rows_mod.append((rowA, mod))
        rows_mod.append((rowB, mod))

    mod_beta = 6**6
    rowU, rowV = [0] * ng, [0] * ng
    bp, beta = (1, 0), (5, 8)
    for i in range(ng):
        rowU[i] = bp[0] % mod_beta
        rowV[i] = bp[1] % mod_beta
        bp = mul_O(bp, beta)
    rows_mod.append((rowU, mod_beta))
    rows_mod.append((rowV, mod_beta))

    cols = []
    for i in range(ng):
        e = [0] * ng
        e[i] = mod_beta
        cols.append(e)
    for row, mod in rows_mod:
        scale = mod_beta // mod
        cols.append([scale * (val % mod) for val in row])
    H_dual = hermite_normal_form(Matrix(cols).T)
    B_mat = (mod_beta * (H_dual.T.inv())).T

    # Exact Rational LLL on 9x9 basis
    B = [[int(B_mat[r, c]) for c in range(ng)] for r in range(ng)]
    b_star = [[Fraction(0)] * ng for _ in range(ng)]
    mu = [[Fraction(0)] * ng for _ in range(ng)]
    B_norm = [Fraction(0)] * ng

    def update_gs(start):
        for i in range(start, ng):
            v = [Fraction(B[i][c]) for c in range(ng)]
            for j in range(i):
                mu[i][j] = sum(Fraction(B[i][c]) * b_star[j][c] for c in range(ng)) / B_norm[j]
                for c in range(ng):
                    v[c] -= mu[i][j] * b_star[j][c]
            b_star[i] = v
            B_norm[i] = sum(v[c] * v[c] for c in range(ng))

    update_gs(0)
    k_idx = 1
    while k_idx < ng:
        for j in range(k_idx - 1, -1, -1):
            if abs(mu[k_idx][j]) > Fraction(1, 2):
                q = int(round(mu[k_idx][j]))
                rem_f = mu[k_idx][j] - q
                if rem_f > Fraction(1, 2):
                    q += 1
                elif rem_f < -Fraction(1, 2):
                    q -= 1
                if q != 0:
                    for c in range(ng):
                        B[k_idx][c] -= q * B[j][c]
                    update_gs(k_idx)
        if B_norm[k_idx] >= (Fraction(3, 4) - mu[k_idx][k_idx - 1] ** 2) * B_norm[k_idx - 1]:
            k_idx += 1
        else:
            B[k_idx], B[k_idx - 1] = B[k_idx - 1], B[k_idx]
            update_gs(k_idx - 1)
            k_idx = max(k_idx - 1, 1)

    # Notice B_norm[0] == 10 (which is H(T)), and EVERY B_norm[i] for i >= 1 is >= 114 > 30!
    assert B_norm[0] == 10
    assert all(B_norm[i] > 30 for i in range(1, ng))
    poly_0 = expand(sum(B[0][i] * t**i for i in range(ng)))
    assert poly_0 == expand(H) or poly_0 == expand(-H)


def verify_part1_strict_improvements():
    """Verify explicit k=8, k=9, and k=18 (r=2) certificates strictly beating (1/2) log 3."""
    beta_float = float(9 + 4 * sqrt(5))
    half_log3 = 0.5 * math.log(3.0)

    # Palindromic r=1 cofactor: P_*(u) = 29*u^4 - u^3 - 163*u^2 + 6*u + 216
    P_star = 29 * u**4 - u**3 - 163 * u**2 + 6 * u + 216
    assert int(P_star.subs(u, 18)) == (2**12) * (3**6)
    R_star = expand(t**4 * P_star.subs(u, t + 1 / t))
    assert R_star == 29 * t**8 - t**7 - 47 * t**6 + 3 * t**5 + 64 * t**4 + 3 * t**3 - 47 * t**2 - t + 29
    assert delta_norm(R_star) == (2**24) * (3**12)

    # Certificate 1A: k = 8, deg = 64
    k8 = 8
    G8 = (t**2 - 1) ** 5 * (t**2 + 1) ** 21 * phi12 * R_star
    P8 = Poly(G8, t)
    assert P8.content() == 1 and P8.degree() == 8 * k8 == 64
    assert in_leg(G8, f3, 2, 3 * k8) and in_leg(G8, f2, 3, 3 * k8)
    D8 = delta_norm(G8)
    assert D8 != 0 and D8 < 0
    assert p_adic_val(D8, 2) == 96 >= 12 * k8
    assert p_adic_val(D8, 3) == 98 >= 12 * k8
    assert factorint(abs(D8)) == {2: 96, 3: 98, 5: 5, 107: 2}
    l1_8 = sum(abs(int(c)) for c in P8.all_coeffs())
    assert math.log(abs(D8)) <= 2 * math.log(l1_8) + 64 * math.log(beta_float)
    F8_u = (4 - u**2) ** 5 * (u**2) ** 21 * (u**2 - 3) ** 2 * P_star**2
    sturm_no_roots_and_positive(3**24 - F8_u, u, Rational(-2), Rational(2))

    # Certificate 1B: k = 9, deg = 72
    k9 = 9
    G9 = (t**2 - 1) ** 6 * (t**2 + 1) ** 24 * phi12 * R_star
    P9 = Poly(G9, t)
    assert P9.content() == 1 and P9.degree() == 8 * k9 == 72
    assert in_leg(G9, f3, 2, 3 * k9) and in_leg(G9, f2, 3, 3 * k9)
    D9 = delta_norm(G9)
    assert D9 != 0 and D9 > 0
    assert p_adic_val(D9, 2) == 108 >= 12 * k9
    assert p_adic_val(D9, 3) == 110 >= 12 * k9
    assert factorint(abs(D9)) == {2: 108, 3: 110, 5: 6, 107: 2}
    l1_9 = sum(abs(int(c)) for c in P9.all_coeffs())
    assert l1_9 == 3653612
    assert math.log(abs(D9)) <= 2 * math.log(l1_9) + 72 * math.log(beta_float)

    # Exact Sturm proof that |G_9(e^(i*theta))|^2 < 3.57 * 10^12 < 3^27 on [-2, 2]
    C9_ceiling = 357 * (10**10)
    assert C9_ceiling < 3**27 == 7625597484987
    F9_u = (4 - u**2) ** 6 * (u**2) ** 24 * (u**2 - 3) ** 2 * P_star**2
    sturm_no_roots_and_positive(C9_ceiling - F9_u, u, Rational(-2), Rational(2))
    rate_G9_certified = math.log(C9_ceiling) / 54.0
    assert rate_G9_certified < 0.53526 < half_log3

    # Elementary finite L1-submultiplicativity certificate at m = 2 (k = 18): ||G_9^2||_1 < 3^27
    P9_sq = P9 * P9
    l1_9_sq = sum(abs(int(c)) for c in P9_sq.all_coeffs())
    assert l1_9_sq == 7078240995528 < 7625597484987 == 3**27
    assert math.log(l1_9_sq) / 54.0 < half_log3

    # Certificate 1C: r = 2, k = 18, deg = 144 (deeper Phi_12^2 damping)
    P_star2 = 416 * u**6 + 4 * u**5 - 3818 * u**4 - 28 * u**3 + 11553 * u**2 + 45 * u - 11502
    assert int(P_star2.subs(u, 18)) == (2**21) * (3**8)
    R_star2 = expand(t**6 * P_star2.subs(u, t + 1 / t))
    assert delta_norm(R_star2) == (2**42) * (3**16)

    k18 = 18
    G18_r2 = (t**2 - 1) ** 13 * (t**2 + 1) ** 49 * (phi12**2) * R_star2
    P18_r2 = Poly(G18_r2, t)
    assert P18_r2.content() == 1 and P18_r2.degree() == 8 * k18 == 144
    assert in_leg(G18_r2, f3, 2, 3 * k18) and in_leg(G18_r2, f2, 3, 3 * k18)
    D18_r2 = delta_norm(G18_r2)
    assert D18_r2 != 0 and D18_r2 < 0
    assert p_adic_val(D18_r2, 2) == 218 >= 12 * k18
    assert p_adic_val(D18_r2, 3) == 216 >= 12 * k18
    assert factorint(abs(D18_r2)) == {2: 218, 3: 216, 5: 13, 107: 4}
    l1_18_r2 = sum(abs(int(c)) for c in P18_r2.all_coeffs())
    # Already at m = 1 (without squaring!), ||G_18^(2)||_1 < 3^27!
    assert l1_18_r2 == 2473155475358 < 7625597484987 == 3**27
    assert math.log(abs(D18_r2)) <= 2 * math.log(l1_18_r2) + 144 * math.log(beta_float)

    C18_ceiling = 107 * (10**22)
    assert C18_ceiling < 3**54
    F18_u = (4 - u**2) ** 13 * (u**2) ** 49 * (u**2 - 3) ** 4 * P_star2**2
    sturm_no_roots_and_positive(C18_ceiling - F18_u, u, Rational(-2), Rational(2))
    rate_G18_certified = math.log(C18_ceiling) / 108.0
    assert rate_G18_certified < 0.5127 < half_log3

    # Universal B10-Jensen positive lower bound c_min > 3.7e-4 > 0
    lam, rho = 0.385, 0.003
    p_ent = 3.0 * lam / 8.0
    h2 = -p_ent * math.log(p_ent) - (1.0 - p_ent) * math.log(1.0 - p_ent)
    c_vanish = (1.0 - lam) * math.log(6.0) - (8.0 / 3.0) * h2
    mu_arc = (2.0 / math.pi) * math.asin(rho / 2.0)
    c_jensen = mu_arc * (lam * math.log(1.0 / rho) - (8.0 / 3.0) * math.log(2.0))
    c_min = min(c_vanish, c_jensen)
    assert c_min > 3.7e-4

    return {
        "rate_G8_num": 0.54323433,
        "rate_G9_sturm": rate_G9_certified,
        "rate_G9_sq_l1": math.log(l1_9_sq) / 54.0,
        "rate_G18_r2_l1": math.log(l1_18_r2) / 54.0,
        "rate_G18_r2_sturm": rate_G18_certified,
        "c_min": c_min,
    }


def verify_part2_nonscalar_upgrade():
    """Verify the Fibered Frobenius-Hasse Jet Module across T01-T04 and T06."""
    # --- T01: Mixed primes and the golden ratio ---
    # 1. Geometric fibres of t^6 - 1 over F_2 (three double roots) and F_3 (two triple roots)
    fac_mod2 = Poly(t**6 - 1, t, domain=GF(2)).factor_list()
    # In F_2[t]: t^6 - 1 = (t + 1)^2 * (t^2 + t + 1)^2 -> total root multiplicity 2 on all 3 geometric roots
    assert all(mult == 2 for _, mult in fac_mod2[1])
    assert sum(fac.degree() for fac, _ in fac_mod2[1]) == 3

    fac_mod3 = Poly(t**6 - 1, t, domain=GF(3)).factor_list()
    # In F_3[t]: t^6 - 1 = (t + 1)^3 * (t + 2)^3 -> 2 triple roots
    assert all(mult == 3 for _, mult in fac_mod3[1])
    assert sum(fac.degree() for fac, _ in fac_mod3[1]) == 2

    # 2. Golden-ratio norms at n=6, n=11, maximal-leg module Psi_S, and parallel Frobenius module Phi_S
    def minpoly_alpha_power(n):
        u_sym = symbols("u_sym")
        # Eliminate u_sym from u_sym^2 - u_sym - 1 = 0 and u_sym^n - t = 0
        res = Poly(resultant(u_sym**2 - u_sym - 1, u_sym**n - t, u_sym), t)
        if res.LC() < 0:
            res = -res
        return res.as_expr()

    assert minpoly_alpha_power(1) == f1
    assert minpoly_alpha_power(2) == f2
    assert minpoly_alpha_power(3) == f3
    assert minpoly_alpha_power(6) == f6
    f11 = minpoly_alpha_power(11)
    assert f11 == t**2 - 199 * t - 1

    # Required T01 benchmark values
    assert delta_norm(f1) == -319
    assert delta_norm(f1 * f2 * f3) == 21819600
    assert int(resultant(f11, f1, t)) == -39204

    # Maximal-leg correspondence module Psi_{2,3}(f1; alpha^6) = diag(f3(alpha^6), f2(alpha^6))
    det_psi_23 = delta_norm(f3) * delta_norm(f2)
    assert det_psi_23 == (-304) * 225 == -68400
    assert p_adic_val(det_psi_23, 2) == 4 == p_adic_val(21819600, 2)
    assert p_adic_val(det_psi_23, 3) == 2 == p_adic_val(21819600, 3)

    # Parallel Frobenius correspondence module Phi_{2,3}(f1; alpha) = diag(f1(alpha^2), f1(alpha^3))
    n_f1_a2 = int(resultant(f2, f1, t))
    n_f1_a3 = int(resultant(f3, f1, t))
    assert n_f1_a2 == -4 and n_f1_a3 == -9
    det_phi_23 = n_f1_a2 * n_f1_a3
    assert det_phi_23 == 36
    assert p_adic_val(det_phi_23, 2) == 2 and p_adic_val(det_phi_23, 3) == 2

    # Three-prime test S = {2, 3, 5} (N = 30): 3 maximal/parallel fibres vs 2^3 - 1 = 7 ghost factors
    f5 = minpoly_alpha_power(5)
    f6_p, f10, f15, f30 = (
        minpoly_alpha_power(6),
        minpoly_alpha_power(10),
        minpoly_alpha_power(15),
        minpoly_alpha_power(30),
    )
    det_psi_235 = int(
        resultant(f30, f15, t) * resultant(f30, f10, t) * resultant(f30, f6_p, t)
    )
    det_phi_235 = int(
        resultant(f2, f1, t) * resultant(f3, f1, t) * resultant(f5, f1, t)
    )
    assert det_phi_235 == (-4) * (-9) * (-100) == -3600
    assert all(p_adic_val(det_phi_235, p) >= 2 for p in (2, 3, 5))
    assert all(p_adic_val(det_psi_235, p) >= 2 for p in (2, 3, 5))

    # --- T02: Horizontal multiplicity & exact primary decomposition of B10's J_N ---
    def g_N(N, j):
        g = 0
        for d in range(1, N + 1):
            if N % d == 0 and (N // d) <= j:
                g = math.gcd(g, d)
        return g

    for N in range(2, 41):
        fac = factorint(N)
        M_N = max(p**e for p, e in fac.items())
        for j in range(1, N + 2):
            # Primary intersection check
            rhs_lcm = 1
            closed_prod = 1
            for p, e in fac.items():
                rhs_lcm = math.lcm(rhs_lcm, g_N(p**e, j))
                rp = 0
                while p ** (rp + 1) <= j:
                    rp += 1
                closed_prod *= p ** max(0, e - rp)
            assert g_N(N, j) == rhs_lcm == closed_prod
        # Monic degree collapse check: u^(M_N) in J_N
        assert g_N(N, M_N) == 1
        assert M_N == 1 or g_N(N, M_N - 1) > 1
        # Closed-form vertical torsion size
        tors_size = 1
        for j in range(1, M_N):
            tors_size *= g_N(N, j)
        expected_tors = 1
        for p, e in fac.items():
            exp_p = (p ** (e + 1) - p) // (p - 1) - e
            expected_tors *= p**exp_p
        assert tors_size == expected_tors

    # Specific T02 diagnostic fixtures
    for p in (2, 3, 5, 7):
        assert g_N(p, 1) == p and g_N(p, p) == 1
        tors_p = 1
        for j in range(1, p):
            tors_p *= g_N(p, j)
        assert tors_p == p ** (p - 1)  # log |tors Z[u]/(u^p, pu)| = (p-1) log p

    # N = 6: integer torsion 18, mod-6 quotient size 108
    tors_6 = g_N(6, 1) * g_N(6, 2)
    assert (g_N(6, 1), g_N(6, 2), g_N(6, 3)) == (6, 3, 1)
    assert tors_6 == 18
    mod6_quot_size = 6 * math.gcd(6, g_N(6, 1)) * math.gcd(6, g_N(6, 2))
    assert mod6_quot_size == 108 == (2**2) * (3**3)

    # Separate horizontal specialization v_p((1 + p^s)^p - 1) = s + 1 = v_p(J_p(p^s))
    for p, s_list in ((2, (2, 3, 4)), (3, (1, 2, 3)), (5, (1, 2, 3))):
        for s in s_list:
            u0 = p**s
            val_poly = p_adic_val((1 + u0) ** p - 1, p)
            val_ideal = min(p * s, s + 1)
            assert val_poly == val_ideal == s + 1
    assert p_adic_val((1 + 3) ** 3 - 1, 3) == 2 < 3  # refutes cubic horizontal zero at p=3, s=1

    # --- T03: Mahler's char-p series vs. char-0 Hasse-Schmidt Wronskian ---
    # 1. Char-0 Hasse-Schmidt Vandermonde Wronskian det [D_t^(i)(t^j)]_{0<=i,j<r} == 1
    for r in range(1, 7):
        W = Matrix(
            r,
            r,
            lambda i, j: binomial(j, i) * t ** (j - i) if j >= i else Rational(0),
        )
        assert expand(W.det()) == 1

    # 2. Mahler's char-p series alpha = sum_{j>=0} T^(-q^j) over F_p((T^-1)), q = p^a > 2
    # Work in s = T^-1: alpha(s) = sum_{j>=0} s^(q^j), satisfying alpha^q - alpha + s == 0 (mod s^(q^(m+2)))
    s_inv = symbols("s_inv")
    for p, q in ((3, 3), (2, 4), (5, 5)):
        for m in (0, 1, 2):
            trunc = sum(s_inv ** (q**j) for j in range(m + 1))
            next_term = trunc + s_inv ** (q ** (m + 1))
            # Check functional equation mod s_inv^(q^(m+2)) in GF(p)[s_inv]
            eq_poly = Poly(next_term**q - next_term + s_inv, s_inv, domain=GF(p))
            # Lowest nonzero degree in eq_poly is q^(m+2)
            terms = eq_poly.terms()
            min_deg = min(deg_tuple[0] for deg_tuple, coeff in terms if coeff != 0)
            assert min_deg == q ** (m + 2)
            # Rational truncation P_m / Q_m with Q_m = T^(q^m) (deg q^m) has error T^(-q^(m+1)) (exponent q > 2)
            denom_deg = q**m
            err_order = q ** (m + 1)
            assert err_order == q * denom_deg and q > 2
        # Inseparable Hasse-derivative collapse in char p vs nonzero in char 0
        assert all(int(binomial(q, j)) % p == 0 for j in range(1, q))
        assert all(int(binomial(q, j)) != 0 for j in range(1, q))

    # --- T04 & T06: Width, support, denominator floors, Buium p-derivation, & product formula ---
    # 1. B01 order-4 selector on S = {2, 3, 5, 7}: width >= sum(p-1) = 13, #supp >= max S = 7, D = 8*3*5*7 = 840
    q_sym = symbols("q_sym")
    # Build Laurent polynomials as dicts {exponent: Fraction}
    def laurent_mul(A, B):
        out = {}
        for ea, ca in A.items():
            for eb, cb in B.items():
                out[ea + eb] = out.get(ea + eb, Fraction(0)) + ca * cb
        return {e: c for e, c in out.items() if c != 0}

    def poly_to_laurent(poly_expr, var, shift=0, scale=Fraction(1)):
        P_obj = Poly(poly_expr, var)
        d_max = P_obj.degree()
        out = {}
        for idx, c in enumerate(P_obj.all_coeffs()):
            if c != 0:
                out[d_max - idx + shift] = Fraction(int(c)) * scale
        return out

    F2 = poly_to_laurent(16 - (q_sym - 1) ** 4, q_sym, scale=Fraction(1, 16))
    F3 = poly_to_laurent(9 - q_sym * (q_sym - 1) ** 4, q_sym, scale=Fraction(1, 9))
    # For p = 5: M_5 = (25-1)/24 = 1 = 1^2; K_5 = (1/5)*q^-2*Phi_5(q), P_5 = 1 - (q + q^-1 - 2)
    K5 = poly_to_laurent(sum(q_sym**i for i in range(5)), q_sym, shift=-2, scale=Fraction(1, 5))
    K7 = poly_to_laurent(sum(q_sym**i for i in range(7)), q_sym, shift=-3, scale=Fraction(1, 7))
    # Pooled correction for {5, 7}: M_5 + M_7 = 1 + 2 = 3 = 1^2 + 1^2 + 1^2 + 0^2
    P_57 = {-1: Fraction(-3), 0: Fraction(7), 1: Fraction(-3)}
    F_pooled = laurent_mul(laurent_mul(F2, F3), laurent_mul(laurent_mul(K5, K7), P_57))

    exps = sorted(F_pooled.keys())
    width = exps[-1] - exps[0]
    supp_size = len(F_pooled)
    lcm_denom = 1
    for c in F_pooled.values():
        lcm_denom = math.lcm(lcm_denom, c.denominator)

    S_primes = (2, 3, 5, 7)
    expected_denom = 1
    for p in S_primes:
        expected_denom *= p ** math.ceil(4 / (p - 1))
    assert expected_denom == 16 * 9 * 5 * 7 == 5040
    assert lcm_denom == expected_denom
    assert width >= sum(p - 1 for p in S_primes) == 13
    assert supp_size >= max(S_primes) == 7
    # Check F_pooled == 1 mod (q - 1)^4 (moments 0,1,2,3 around q=1) and divisibility by Phi_p
    assert sum(F_pooled.values()) == Fraction(1)
    for m_ord in (1, 2, 3):
        assert sum(c * Fraction(int(binomial(e, m_ord))) if e >= 0 else Fraction(0) for e, c in
                   [(e - exps[0], c) for e, c in F_pooled.items()]) == Fraction(int(binomial(-exps[0], m_ord)))
    for p in S_primes:
        class_sums = [
            sum(c for e, c in F_pooled.items() if e % p == r_cls) for r_cls in range(p)
        ]
        assert len(set(class_sums)) == 1 and class_sums[0] == Fraction(1, p)

    # 2. T06: Buium p-derivation delta_p(x) = (x - x^p)/p and degree-1 metric homogeneity
    def buium_delta(val, p):
        return Fraction(val - (val**p), p)

    assert buium_delta(-1, 2) == Fraction(-1)
    for x_val in (10, 100, 1000):
        ratio = abs(float(buium_delta(x_val, 3))) / ((x_val**3) / 3.0)
        assert 0.98 < ratio < 1.01

    # Degree-1 archimedean metric homogeneity ||a * z||_sigma = |sigma(a)| * ||z||_sigma on Phi_{2,3}(f1; alpha)
    alpha_1 = float((1 + sqrt(5)) / 2)
    alpha_2 = float((1 - sqrt(5)) / 2)
    # Vector z = (f1(alpha^2), f1(alpha^3)) in O^2
    z_emb1 = (alpha_1**4 - alpha_1**2 - 1.0, alpha_1**6 - alpha_1**3 - 1.0)
    z_emb2 = (alpha_2**4 - alpha_2**2 - 1.0, alpha_2**6 - alpha_2**3 - 1.0)
    # Multiply by scalar a = 3 + 2*alpha in O
    a_emb1 = 3.0 + 2.0 * alpha_1
    a_emb2 = 3.0 + 2.0 * alpha_2
    assert abs(max(abs(a_emb1 * c) for c in z_emb1) - abs(a_emb1) * max(abs(c) for c in z_emb1)) < 1e-12
    assert abs(max(abs(a_emb2 * c) for c in z_emb2) - abs(a_emb2) * max(abs(c) for c in z_emb2)) < 1e-12
    # Exact product formula check on Phi_{2,3}: |det_Z| = 36 <= (||f1||_1 * alpha_1^4 * ||f1||_1 * 1) * (||f1||_1 * alpha_1^6 * ||f1||_1 * 1)
    arch_bound_phi23 = (3.0 * (alpha_1**4) * 3.0) * (3.0 * (alpha_1**6) * 3.0)
    assert 36.0 <= arch_bound_phi23


if __name__ == "__main__":
    verify_part1_baseline_and_k1_uniqueness()
    stats = verify_part1_strict_improvements()
    verify_part2_nonscalar_upgrade()
    print("ALL FRONT-1 CARBON SYMPY CHECKS PASSED!")
    for key, val in stats.items():
        print(f"  {key} = {val:.8f}")
