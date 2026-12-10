"""Independent Carbon cross-family verifier for Wave 10 Wall 2 (Fermat septic X_7).

Audits Astra's nonplanar quintic exclusion, rational sextic symmetry/secant
exclusions, and closes the full 21-polynomial single-transposition C_2 (and
intransitive V_4) rational-sextic stratum over Q-bar.
"""

import argparse
from functools import lru_cache
import hashlib
import itertools
import json
from math import factorial
import os
from pathlib import Path
import signal
import tempfile
import time

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.polys.rings import ring
from sympy.polys.subresultants_qq_zz import sylvester


HEAD_PIN = "867c78d92235ab5fc00285fae8d905cdc7bd69d4"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sylvester_mod_certificate(poly_a, poly_b, expected_degrees, mod_p, expected_residue):
    """Certify gcd == 1 over Q[x] and exact primitive positive-LC Sylvester residue mod p."""
    check([poly_a.degree(), poly_b.degree()] == list(expected_degrees),
          f"unexpected degrees {[poly_a.degree(), poly_b.degree()]} != {expected_degrees}")
    check(poly_a.gcd(poly_b).degree() == 0, "polynomials are not coprime over Q")
    reduced = []
    for poly in (poly_a, poly_b):
        prim = poly.clear_denoms(convert=True)[1].primitive()[1]
        if prim.LC() < 0:
            prim = -prim
        mod_poly = prim.set_modulus(mod_p)
        check(mod_poly.degree() == poly.degree(), "leading coefficient vanished modulo prime")
        reduced.append(mod_poly)
    residue = int(reduced[0].resultant(reduced[1])) % mod_p
    check(residue == expected_residue and residue != 0,
          f"Sylvester residue {residue} != {expected_residue} (mod {mod_p})")


@lru_cache(maxsize=1)
def build_fermat_line_gram():
    """Construct the 147-line Gram matrix independently via projective incidence over F_29.

    Since 29 = 1 + 4*7, F_29 contains seven distinct 7th roots of -1 (namely -16^a mod 29).
    Every Fermat line L_(p,a,b) is determined by two linear equations x_i = alpha x_j,
    x_k = beta x_l with alpha^7 = beta^7 = -1. Because distinct 7th roots of -1 stay
    distinct in F_29, two Fermat lines over Q(zeta_7) meet in P^3(Q-bar) iff their
    spanning pairs in (F_29)^4 have 4x4 determinant 0 mod 29.
    """
    mod_p = 29
    zeta = 16  # ord_29(16) = 7
    check(pow(zeta, 7, mod_p) == 1 and len({pow(zeta, k, mod_p) for k in range(7)}) == 7,
          "invalid primitive 7th root mod 29")
    roots_neg1 = [(-pow(zeta, k, mod_p)) % mod_p for k in range(7)]
    check(all((pow(r, 7, mod_p) + 1) % mod_p == 0 for r in roots_neg1), "not 7th roots of -1")

    # Pairings: 0 -> (0,1)|(2,3), 1 -> (0,2)|(1,3), 2 -> (0,3)|(1,2)
    pairings = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    labels = []
    spans = []
    for p_idx, ((i0, i1), (j0, j1)) in enumerate(pairings):
        for a in range(7):
            ra = roots_neg1[a]
            for b in range(7):
                rb = roots_neg1[b]
                v1 = [0, 0, 0, 0]
                v2 = [0, 0, 0, 0]
                v1[i0], v1[i1] = ra, 1
                v2[j0], v2[j1] = rb, 1
                labels.append((p_idx, a, b))
                spans.append((tuple(v1), tuple(v2)))

    def det4_mod29(m):
        # Bareiss-free 4x4 determinant mod 29 via 2x2 Laplace expansion on rows 0,1
        r0, r1, r2, r3 = m
        total = 0
        pairs = ((0, 1, 2, 3, 1), (0, 2, 1, 3, -1), (0, 3, 1, 2, 1),
                 (1, 2, 0, 3, 1), (1, 3, 0, 2, -1), (2, 3, 0, 1, 1))
        for c0, c1, d0, d1, sign in pairs:
            top = r0[c0] * r1[c1] - r0[c1] * r1[c0]
            if top:
                bot = r2[d0] * r3[d1] - r2[d1] * r3[d0]
                total += sign * top * bot
        return total % mod_p

    n_lines = len(labels)
    check(n_lines == 147, "expected 147 Fermat lines")
    gram = [[0] * n_lines for _ in range(n_lines)]
    neighbors = [[] for _ in range(n_lines)]
    for i in range(n_lines):
        gram[i][i] = -5
        u1, u2 = spans[i]
        for j in range(i + 1, n_lines):
            w1, w2 = spans[j]
            meet = int(det4_mod29((u1, u2, w1, w2)) == 0)
            gram[i][j] = gram[j][i] = meet
            if meet:
                neighbors[i].append(j)
                neighbors[j].append(i)

    # Verify each line meets 12 in own pairing + 7 + 7 = 26 lines, row sum = 21
    for i, nbs in enumerate(neighbors):
        own = sum(1 for j in nbs if labels[j][0] == labels[i][0])
        other = len(nbs) - own
        check((own, other, -5 + len(nbs)) == (12, 14, 21), "line incidence counts mismatch")

    # Verify minimal polynomial G*(G - 21I)*(G + 7I)*(G + 14I) = G^4 - 343 G^2 - 2058 G = 0
    # and traces Tr(G^k) for k = 0..3 -> multiplicities (56, 72, 18, 1) at (0, -7, -14, 21)
    def mat_vec(vec):
        return [-5 * vec[idx] + sum(vec[nb] for nb in neighbors[idx]) for idx in range(n_lines)]

    traces = [0, 0, 0, 0]
    for i in range(n_lines):
        e_i = [int(j == i) for j in range(n_lines)]
        g1 = mat_vec(e_i)
        g2 = mat_vec(g1)
        g3 = mat_vec(g2)
        g4 = mat_vec(g3)
        traces[0] += e_i[i]
        traces[1] += g1[i]
        traces[2] += g2[i]
        traces[3] += g3[i]
        check(all(g4[k] == 343 * g2[k] + 2058 * g1[k] for k in range(n_lines)),
              "Gram minimal polynomial failed")

    spec = ((0, 56), (-7, 72), (-14, 18), (21, 1))
    for power in range(4):
        check(traces[power] == sum(mult * (eig ** power) for eig, mult in spec),
              f"trace mismatch at power {power}")

    # Shioda character count: primitive characters in (Z/7Z)^4 and permanent (1,1) Hodge orbits
    prim_chars = [tup for tup in itertools.product(range(1, 7), repeat=4) if sum(tup) % 7 == 0]
    hodge_11 = [tup for tup in prim_chars
                if all(sum((mult * c) % 7 for c in tup) == 14 for mult in range(1, 7))]
    check((len(prim_chars), len(hodge_11), 1 + len(hodge_11)) == (186, 90, 91),
          "Shioda Picard number 91 check failed")
    return labels, neighbors, mat_vec


def stage_quintic():
    """Independently verify exclusion of every integral nonplanar quintic on X_7 over Q-bar."""
    build_fermat_line_gram()

    # 1. Axis-avoidance identity for d < 7 at [a : b : 0 : 0] with a^7 + b^7 = 0
    a, b, x0, x1 = sp.symbols("a b x0 x1")
    tangent_form = a**6 * x0 + b**6 * x1
    cofactor = sum((-1)**k * (a**6 * x0)**(6 - k) * (b**6 * x1)**k for k in range(7))
    check(sp.expand(tangent_form * cofactor - (a**42 * x0**7 + b**42 * x1**7)) == 0,
          "seventh-power tangent factorization failed")
    check(sp.rem(sp.Poly(a**42 * x0**7 + b**42 * x1**7, a), sp.Poly(a**7 + b**7, a)).as_expr()
          == sp.expand(b**42 * (x0**7 + x1**7)),
          "axis-avoidance reduction mod a^7 + b^7 failed")
    check(sp.rem(sp.Poly(cofactor.subs({x0: a, x1: b}), a), sp.Poly(a**7 + b**7, a)).as_expr()
          == 7 * b**42,
          "cofactor must be nonzero 7*b^42 at [a:b:0:0]")

    # 2. Ambient surface blowup ideal & arithmetic-genus inequalities
    u, v, w, alpha, beta = sp.symbols("u v w alpha beta")
    phi_u = sum(u**k * alpha**(6 - k) for k in range(7))
    phi_v = sum(v**k * beta**(6 - k) for k in range(7))
    fermat_chart = w**7 * (u**7 + 1) + (v**7 + 1)
    blown_chart = w**7 * (u - alpha) * phi_u + (v - beta) * phi_v
    diff_poly = sp.Poly(sp.expand(fermat_chart - blown_chart), alpha, beta)
    diff_rem = sp.rem(sp.rem(diff_poly, sp.Poly(alpha**7 + 1, alpha, beta)),
                      sp.Poly(beta**7 + 1, alpha, beta))
    check(diff_rem.is_zero, "blowup local equation on X_7 failed")
    check(phi_u.subs(u, alpha) == 7 * alpha**6 and phi_v.subs(v, beta) == 7 * beta**6,
          "divided-difference units at Fermat grid point failed")

    # Verify adjunction on Bl_Sigma(P^1 x P^1) and NS orthogonal decomposition on X_7
    d, p, T, m_q = sp.symbols("d p T m_q")
    # Strict transform of (d,d) curve at multiplicity m_q drops arithmetic genus by m_q*(m_q-1)/2
    check(sp.expand((2 * d * d - m_q**2) + (-2 * d - 2 * d + m_q) - (2 * (d - 1)**2 - 2 - m_q * (m_q - 1))) == 0,
          "blowup strict-transform adjunction failed")
    norm_21 = 3 * d**2
    B_proj = 4 * T - 8 * d**2 + 28 * p - 28
    A_proj = (21 * d + 2 * T) - norm_21 - B_proj
    c_sq = norm_21 / 21 - A_proj / 7 - B_proj / 14
    check(sp.expand(c_sq - (2 * p - 2 - 3 * d)) == 0, "X_7 Neron-Severi adjunction failed")

    # Castelnuovo arithmetic-genus bound in P^3 via general plane section Hilbert function:
    # h_Z(0)=1, h_Z(1)=3, h_Z(k)=min(d, 2k+1) for k >= 1 => p_a <= sum_{k>=1} max(0, d - (2k+1))
    def castelnuovo_p3(deg):
        return sum(max(0, deg - (2 * k + 1)) for k in range(1, deg))

    check(castelnuovo_p3(5) == 2 and castelnuovo_p3(6) == 4, "Castelnuovo P^3 bound mismatch")
    t_low = 2 * d**2 - 7 * p + 7
    t_high = 3 * ((d - 1)**2 - p)
    check(sp.expand((t_high - t_low).subs(d, 5)) == 4 * p - 9, "quintic upper-lower gap formula")
    quintic_intervals = [(int(t_low.subs({d: 5, p: pa})), int(t_high.subs({d: 5, p: pa})))
                         for pa in range(castelnuovo_p3(5) + 1)]
    check(quintic_intervals == [(57, 48), (50, 45), (43, 42)]
          and all(lo > hi for lo, hi in quintic_intervals),
          "quintic T-intervals must all be empty")

    # Exact integer resultant Res_T(H, J) = det Syl_T(H, J) = 43! * 44! * 45! / 2
    # (Note: SymPy's sp.resultant(f, g) drops (-1)^(deg f * deg g) when deg f < deg g,
    #  so we check both the literal Sylvester matrix determinant and Res(J, H) where deg J > deg H.)
    H_poly = sp.prod(T - i for i in range(43, 46))
    J_poly = sp.prod(T - j for j in range(43))
    expected_res = factorial(43) * factorial(44) * factorial(45) // 2
    check(sp.prod(J_poly.subs(T, i) for i in range(43, 46)) == expected_res
          and sylvester(H_poly, J_poly, T).det() == expected_res
          and sp.resultant(J_poly, H_poly, T) == -expected_res
          and expected_res > 0,
          "quintic T-eliminant resultant mismatch")

    # 3. Independent Weierstrass expansion in Q[A,B,x,y]/(y^2 - x^3 - A x - B)
    x, y, A, B = sp.symbols("x y A B")
    cubic = x**3 + A * x + B

    def weierstrass_seventh_sum(sections, cubic_poly):
        even_sum = sp.Integer(0)
        odd_sum = sp.Integer(0)
        for u_x, v_x in sections:
            # Binomial expansion of (u_x + v_x * y)^7 with y^(2k) = cubic^k
            for k in range(0, 8, 2):
                even_sum += sp.binomial(7, k) * u_x**(7 - k) * v_x**k * cubic_poly**(k // 2)
            for k in range(1, 8, 2):
                odd_sum += sp.binomial(7, k) * u_x**(7 - k) * v_x**k * cubic_poly**((k - 1) // 2)
        p_even = sp.Poly(sp.expand(even_sum), x)
        p_odd = sp.Poly(sp.expand(odd_sum), x)
        check(p_even.degree() <= 17 and p_odd.degree() <= 16, "Weierstrass pole degree exceeded 35*O")
        return [p_even.nth(i) for i in range(18)], [p_odd.nth(i) for i in range(17)]

    # Generic symbolic verification of both double-transposition C_2 characters (eps = +1, -1)
    u0, u1, u2, v0, v1 = sp.symbols("u0 u1 u2 v0 v1")
    a0, a1, a2, b0, b1 = sp.symbols("a0 a1 a2 b0 b1")
    sec_f = (u0 + u1 * x + u2 * x**2, v0 + v1 * x)
    sec_h = (a0 + a1 * x + a2 * x**2, b0 + b1 * x)
    for eps in (1, -1):
        quartet = [
            sec_f,
            (eps * sec_f[0], -eps * sec_f[1]),
            sec_h,
            (eps * sec_h[0], -eps * sec_h[1]),
        ]
        ev_rows, od_rows = weierstrass_seventh_sum(quartet, cubic)
        if eps == 1:
            check(not any(od_rows) and ev_rows[17] == 14 * (u2 * v1**6 + a2 * b1**6),
                  "generic C_2 (+1) parity/top-coefficient check failed")
        else:
            check(not any(ev_rows) and od_rows[16] == 2 * (v1**7 + b1**7),
                  "generic C_2 (-1) parity/top-coefficient check failed")

    # Quadric-incidence controls (rank-4 cusp, rank-4 node, rank-3 cone) + SL_4(Z) invariance
    cubic_fix = x**3 + x + 1
    check(sp.discriminant(cubic_fix, x) == -31, "elliptic fixture discriminant mismatch")
    controls = (
        ("rank4_cusp", [(1, 0), (x, 0), (0, 1), (0, x)], 4),
        ("rank4_node", [(x, 0), (x**2, 0), (0, 1), (0, x)], 4),
        ("rank3_cone", [(1, 0), (x, 0), (x**2, 0), (0, x)], 3),
    )
    astra_mix = sp.Matrix([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 2]])
    carbon_mix = (sp.Matrix([[1, 0, 0, 0], [2, 1, 0, 0], [-1, 1, 1, 0], [1, -2, 1, 1]])
                  * sp.Matrix([[1, -1, 2, 1], [0, 1, -1, 2], [0, 0, 1, -1], [0, 0, 0, 1]]))
    check(astra_mix.det() == 1 and carbon_mix.det() == 1, "basis-change matrices must be invertible")

    quad_pairs = list(itertools.combinations_with_replacement(range(4), 2))
    for label, base_sections, expected_rank in controls:
        for basis_change in (sp.eye(4), astra_mix, carbon_mix):
            transformed = (basis_change * sp.Matrix(base_sections)).tolist()
            # Build 10x10 multiplication table in H^0(E, 10*O) = span(1..x^5, y..x^3*y)
            mat_rows = []
            for i, j in quad_pairs:
                ui, vi = transformed[i]
                uj, vj = transformed[j]
                ev_part = sp.Poly(sp.expand(ui * uj + vi * vj * cubic_fix), x)
                od_part = sp.Poly(sp.expand(ui * vj + vi * uj), x)
                check(ev_part.degree() <= 5 and od_part.degree() <= 3, "H^0(10*O) degree overflow")
                mat_rows.append([ev_part.nth(k) for k in range(6)] + [od_part.nth(k) for k in range(4)])
            null_vecs = sp.Matrix(mat_rows).T.nullspace()
            check(len(null_vecs) == 1, f"{label}: expected unique quadric in kernel")
            q_form = sp.zeros(4, 4)
            for coeff, (i, j) in zip(null_vecs[0], quad_pairs):
                q_form[i, j] += coeff
                q_form[j, i] += coeff
            check(q_form.rank() == expected_rank, f"{label}: quadric rank != {expected_rank}")
            ev_r, od_r = weierstrass_seventh_sum(transformed, cubic_fix)
            check(any(ev_r) or any(od_r), f"{label}: control fixture unexpectedly satisfied X_7")

    # Verify local singularity types of the 3 controls on y^2 = x^3 + x + 1
    # Control 1 at O (x = t^-2, y = t^-3 * sqrt(1 + t^4 + t^6)): (t^5, t^3+..., t^2+...) -> cusp
    # Controls 2 & 3 at (0, +1) vs (0, -1): distinct tangent vectors
    t_loc = sp.Symbol("t_loc")
    y_branch_pos = sp.series(sp.sqrt(1 + t_loc + t_loc**3), t_loc, 0, 2).removeO()
    y_branch_neg = -y_branch_pos
    # Control 2 in chart z_2 = y = 1 near x = t_loc = 0: [x/y, x^2/y, x/1]
    c2_pos = [sp.Poly(sp.series(expr, t_loc, 0, 2).removeO(), t_loc).nth(1)
              for expr in (t_loc / y_branch_pos, t_loc**2 / y_branch_pos, t_loc)]
    c2_neg = [sp.Poly(sp.series(expr, t_loc, 0, 2).removeO(), t_loc).nth(1)
              for expr in (t_loc / y_branch_neg, t_loc**2 / y_branch_neg, t_loc)]
    check(c2_pos == [1, 0, 1] and c2_neg == [-1, 0, 1] and sp.Matrix([c2_pos, c2_neg]).rank() == 2,
          "rank4_node must have two distinct branch tangents at x=0")
    # Control 3 in chart z_0 = 1 near x = t_loc = 0: [x, x^2, x*y]
    c3_pos = [1, 0, int(y_branch_pos.subs(t_loc, 0))]
    c3_neg = [1, 0, int(y_branch_neg.subs(t_loc, 0))]
    check(c3_pos == [1, 0, 1] and c3_neg == [1, 0, -1] and sp.Matrix([c3_pos, c3_neg]).rank() == 2,
          "rank3_cone must have two distinct branch tangents at x=0")

    return ("147-line Gram rank 91, Castelnuovo p_a<=2 gaps (-9,-5,-1), "
            "Res=43!44!45!/2, generic C2(+/-1) & rank-4/rank-3 quadrics verified")


def compute_r_diff_from_ode(polys_t, t_sym):
    """Directly compute (R_1 - R_0, R_2 - R_0, R_3 - R_0) by polynomial differentiation."""
    F_prod = sp.expand(sp.prod(polys_t))
    G_list = [sp.quo(F_prod, f, t_sym) for f in polys_t]
    f_d1 = [sp.diff(f, t_sym) for f in polys_t]
    f_d2 = [sp.diff(fd, t_sym) for fd in f_d1]
    f_d3 = [sp.diff(fd, t_sym) for fd in f_d2]
    R_vals = []
    for i in range(4):
        Gi = G_list[i]
        Gi_d1 = sp.diff(Gi, t_sym)
        Gi_d2 = sp.diff(Gi_d1, t_sym)
        Si = sp.Integer(0)
        for j in range(4):
            if j != i:
                prod_other = sp.Integer(1)
                for k in range(4):
                    if k != i and k != j:
                        prod_other *= polys_t[k]
                Si += prod_other * f_d2[j]
        Ri = -7 * sp.expand(Gi * f_d3[i] - 5 * Gi_d1 * f_d2[i] + (15 * Gi_d2 - 28 * Si) * f_d1[i])
        R_vals.append(Ri)
    return [sp.expand(R_vals[i] - R_vals[0]) for i in (1, 2, 3)], R_vals


@lru_cache(maxsize=None)
def monomial_r_diffs(exps):
    """Exact coefficients of t^(sum(exps)-3) in (R_1-R_0, R_2-R_0, R_3-R_0) on monomials."""
    r_vals = []
    total = sum(exps)
    for i, ai in enumerate(exps):
        si = total - ai
        sum_b = sum(aj * (aj - 1) for idx, aj in enumerate(exps) if idx != i)
        r_vals.append(-7 * ai * ((ai - 1) * (ai - 2) - 5 * si * (ai - 1)
                                 + 15 * si * (si - 1) - 28 * sum_b))
    return (r_vals[1] - r_vals[0], r_vals[2] - r_vals[0], r_vals[3] - r_vals[0])


def build_57x7_matrix(triple_coeffs):
    """Build the 57x7 linear matrix for the fourth sextic in basis 1, t, ..., t^6."""
    mat = [[0] * 7 for _ in range(57)]
    for a0, a1, a2 in itertools.product(range(7), repeat=3):
        c012 = triple_coeffs[0][a0] * triple_coeffs[1][a1] * triple_coeffs[2][a2]
        if c012 == 0:
            continue
        s012 = a0 + a1 + a2
        for a3 in range(7):
            deg = s012 + a3 - 3
            diffs = monomial_r_diffs((a0, a1, a2, a3))
            if 0 <= deg <= 18:
                for row_block, val in enumerate(diffs):
                    mat[19 * row_block + deg][a3] += c012 * val
            else:
                check(diffs == (0, 0, 0), f"non-vanishing outer degree {deg}")
    return sp.Matrix(mat)


def verify_full_c2_single_transposition_closure():
    """Construct and completely close Astra's 21-polynomial single-transposition C_2 system over Q-bar.

    Proves that the 21-polynomial residual system in (b, s, q=r^2, d) has NO solution
    over Q-bar with q != 0, thereby unconditionally excluding ALL compatible
    single-transposition C_2 (and hence all intransitive V_4) nonplanar rational sextics on X_7.
    """
    R_full, b_r, s_r, r_r, d_r, z_r = ring("b,s,r,d,Z", sp.QQ)
    R_red, b_q, s_q, q_q, d_q = ring("b,s,q,d", sp.QQ)
    one, zero = R_full.one, R_full.zero
    solved = dict.fromkeys(("c", "e", "g", "v", "j", "w", "k"), zero)

    def eval_delta_row(forms, deg, idx):
        acc = zero
        for a0, a1, a2 in itertools.product(range(7), repeat=3):
            a3 = deg + 3 - a0 - a1 - a2
            if 0 <= a3 <= 6:
                w = monomial_r_diffs((a0, a1, a2, a3))[idx - 1] // -7
                if w:
                    acc += w * forms[0][a0] * forms[1][a1] * forms[2][a2] * forms[3][a3]
        return acc

    def sym_antisym_row(deg, is_diff):
        c_v, e_v, g_v, v_v, j_v, w_v, k_v = (
            solved[k] for k in ("c", "e", "g", "v", "j", "w", "k")
        )
        F_p = [one, one, b_r, c_v, d_r, e_v, g_v]
        F_m = [(-1)**i * coeff for i, coeff in enumerate(F_p)]
        U_p = [one, zero, s_r + r_r, zero, v_v + r_r * j_v, zero, g_v + w_v + r_r * k_v]
        V_p = [one, zero, s_r - r_r, zero, v_v - r_r * j_v, zero, g_v + w_v - r_r * k_v]
        r2 = eval_delta_row((F_p, F_m, U_p, V_p), deg, 2)
        r3 = eval_delta_row((F_p, F_m, U_p, V_p), deg, 3)
        return (r2 - r3).exquo(2 * r_r) if is_diff else (r2 + r3) / 2

    pivot_schedule = (
        (0, False, "c", -6),
        (1, False, "v", 24),
        (1, True, "j", 24),
        (2, False, "e", -60),
        (3, False, "w", 120),
        (3, True, "k", 120),
        (4, False, "g", 1140),
    )
    for deg, is_diff, var_name, expected_pivot in pivot_schedule:
        solved[var_name] = z_r
        poly_z = sym_antisym_row(deg, is_diff)
        check(poly_z.diff(z_r) == expected_pivot, f"pivot mismatch for {var_name}")
        solved[var_name] = -poly_z.evaluate(z_r, 0).set_ring(R_full) / expected_pivot

    residual = []
    for deg in range(5, 19):
        for is_diff in (False, True) if deg % 2 == 1 else (False,):
            raw = sym_antisym_row(deg, is_diff)
            check(all(er % 2 == 0 and ez == 0 for (_, _, er, _, ez) in raw.keys()),
                  "unexpected odd power of r in residual C_2 system")
            residual.append(R_red.from_dict({
                (eb, es, er // 2, ed): coeff
                for (eb, es, er, ed, _), coeff in raw.items()
            }))
    check(len(residual) == 21 and all(residual), "expected 21 nonzero residual C_2 polynomials")

    # Convert the first 5 residual polynomials P_0..P_4 to primitive Z[b, s, q, d] expressions
    b, s, q, d = sp.symbols("b s q d")
    P = [sp.Poly.from_dict(dict(residual[i]), (b, s, q, d)).clear_denoms(convert=True)[1]
         .primitive()[1].as_expr() for i in range(5)]

    # Verify Wronskian W(F^7, U^7, V^7)(0) = 196*r => q = r^2 != 0 is mandatory
    t, r_sym = sp.symbols("t r_sym")
    F_jet = 1 + t + b * t**2
    U_jet = 1 + (s + r_sym) * t**2
    V_jet = 1 + (s - r_sym) * t**2
    wr_0 = sp.Matrix([
        [expr.subs(t, 0) for expr in (F_jet**7, U_jet**7, V_jet**7)],
        [sp.diff(expr, t).subs(t, 0) for expr in (F_jet**7, U_jet**7, V_jet**7)],
        [sp.diff(expr, t, 2).subs(t, 0) for expr in (F_jet**7, U_jet**7, V_jet**7)],
    ]).det()
    check(sp.expand(wr_0 - 196 * r_sym) == 0, "Wronskian at t=0 must equal 196*r")

    # P_1 is linear in d with LC_d(P_1) = 36 * L(b, s), L = -2845*b + 5486*s + 2822
    L = -2845 * b + 5486 * s + 2822
    P1_d = sp.Poly(P[1], d)
    check(P1_d.degree() == 1 and sp.expand(P1_d.LC() - 36 * L) == 0, "unexpected LC_d(P_1)")

    # --- Branch 1: L(b, s) == 0 (i.e. b = (5486*s + 2822)/2845) ---
    b_sub = (5486 * s + 2822) / sp.Integer(2845)
    PA = [sp.Poly(sp.together(P[i].subs(b, b_sub)).as_numer_denom()[0], s, q, d).primitive()[1].as_expr()
          for i in (0, 1, 2, 4)]
    check(sp.Poly(PA[1], d).degree() == 0, "PA[1] must be independent of d on L=0")
    PA1_q = sp.Poly(PA[1], q)
    check(PA1_q.degree() == 1, "PA[1] must be linear in q on L=0")
    lc_q_PA1 = sp.Poly(PA1_q.LC(), s)
    tc_q_PA1 = sp.Poly(PA1_q.TC(), s)
    check(lc_q_PA1.gcd(tc_q_PA1).degree() == 0, "PA[1] cannot vanish when LC_q(PA[1]) == 0")

    q0A = sp.Poly(sp.resultant(PA[1], PA[0], q), s, d).primitive()[1].as_expr()
    q2A = sp.Poly(sp.resultant(PA[1], PA[2], q), s, d).primitive()[1].as_expr()
    q4A = sp.Poly(sp.resultant(PA[1], PA[3], q), s, d).primitive()[1].as_expr()
    rA_02, rem_02 = sp.div(sp.resultant(q0A, q2A, d), lc_q_PA1.as_expr()**2, s)
    rA_04, rem_04 = sp.div(sp.resultant(q0A, q4A, d), lc_q_PA1.as_expr()**2, s)
    check(rem_02 == 0 and rem_04 == 0, "exact division on Branch 1 failed")
    sylvester_mod_certificate(sp.Poly(rA_02, s), sp.Poly(rA_04, s), (12, 12), 101, 41)

    # --- Branch 2: L(b, s) != 0 ---
    Q0 = sp.Poly(sp.resultant(P[1], P[0], d), b, s, q).primitive()[1].as_expr()
    Q2 = sp.Poly(sp.resultant(P[1], P[2], d), b, s, q).primitive()[1].as_expr()
    Q3 = sp.Poly(sp.resultant(P[1], P[3], d), b, s, q).primitive()[1].as_expr()
    Q4 = sp.Poly(sp.resultant(P[1], P[4], d), b, s, q).primitive()[1].as_expr()

    q02_quo, q02_rem = sp.div(sp.resultant(Q0, Q2, q), L**2, b, s)
    q04_quo, q04_rem = sp.div(sp.resultant(Q0, Q4, q), L**2, b, s)
    q03_quo, q03_rem = sp.div(sp.resultant(Q0, Q3, q), L**2, b, s)
    check(q02_rem == 0 and q04_rem == 0 and q03_rem == 0, "L^2 factor division failed")

    B02 = sp.Poly(q02_quo, b, s).primitive()[1]
    B04 = sp.Poly(q04_quo, b, s).primitive()[1]
    B03 = sp.Poly(q03_quo, b, s).primitive()[1]
    B02 = B02 if sp.Poly(B02.as_expr(), b).LC() > 0 else -B02
    B04 = B04 if sp.Poly(B04.as_expr(), b).LC() > 0 else -B04
    B03 = B03 if sp.Poly(B03.as_expr(), b).LC() > 0 else -B03
    # Verify Bezout total degrees (12, 12, 14) => deg_s(Res_b(B02,B04)) <= 144, deg_s(Res_b(B02,B03)) <= 168
    check((B02.total_degree(), B04.total_degree(), B03.total_degree()) == (12, 12, 14),
          "unexpected total degrees of B02, B04, B03")
    check((B02.degree(0), B04.degree(0), B03.degree(0)) == (12, 12, 14),
          "unexpected b-degrees of B02, B04, B03")
    # At (b,s) = (0,0), all three vanish, so s divides U1 = Res_b(B02,B04) and U2 = Res_b(B02,B03) in Z[s]
    check(B02.eval((0, 0)) == 0 and B04.eval((0, 0)) == 0 and B03.eval((0, 0)) == 0,
          "expected common trivial root at (b,s)=(0,0)")

    # Certify Res_s(U1/s, U2/s) != 0 in Z via no-degree-drop reduction mod 101 (residue 64)
    B02_m = sp.Poly(B02.as_expr(), b, s, modulus=101)
    B04_m = sp.Poly(B04.as_expr(), b, s, modulus=101)
    B03_m = sp.Poly(B03.as_expr(), b, s, modulus=101)
    check((B02_m.degree(0), B04_m.degree(0), B03_m.degree(0)) == (12, 12, 14),
          "b-leading coefficient vanished mod 101")
    U1_m = sp.Poly(B02_m.resultant(B04_m), s, modulus=101)
    U2_m = sp.Poly(B03_m.resultant(B02_m), s, modulus=101)
    check(U1_m.degree() == 144 and U2_m.degree() == 168,
          "s-leading coefficient of U1 or U2 vanished mod 101")
    s_mod = sp.Poly(s, s, modulus=101)
    U1_quot = U1_m.exquo(s_mod)
    U2_quot = U2_m.exquo(s_mod)
    check(U1_quot.degree() == 143 and U2_quot.degree() == 167,
          "unexpected degree after dividing by s mod 101")
    # Put deg 167 first so SymPy PRS resultant matches det Syl_s(U2/s, U1/s) without swap sign loss
    res_u21_mod = int(U2_quot.resultant(U1_quot)) % 101
    check(res_u21_mod == 64, f"Branch 2 mod-101 Sylvester residue {res_u21_mod} != 64")

    # --- Branch 2a: s = 0, L(b, 0) != 0 ---
    Q0_s0 = Q0.subs(s, 0)
    Q2_s0 = Q2.subs(s, 0)
    Q4_s0 = Q4.subs(s, 0)
    L_s0 = L.subs(s, 0)
    s0_02, s0_rem02 = sp.div(sp.resultant(Q0_s0, Q2_s0, q), b * L_s0**2, b)
    s0_04, s0_rem04 = sp.div(sp.resultant(Q0_s0, Q4_s0, q), b * L_s0**2, b)
    check(s0_rem02 == 0 and s0_rem04 == 0, "exact division on s=0 subbranch failed")
    sylvester_mod_certificate(sp.Poly(s0_02, b), sp.Poly(s0_04, b), (11, 11), 101, 62)

    # --- Branch 2b: s = 0, b = 0, q != 0 ---
    q0_00, rem_q0 = sp.div(Q0.subs({b: 0, s: 0}), q, q)
    q2_00, rem_q2 = sp.div(Q2.subs({b: 0, s: 0}), q, q)
    check(rem_q0 == 0 and rem_q2 == 0, "q must divide Q0(0,0,q) and Q2(0,0,q)")
    p_q0 = sp.Poly(q0_00, q).primitive()[1]
    p_q2 = sp.Poly(q2_00, q).primitive()[1]
    p_q0 = p_q0 if p_q0.LC() > 0 else -p_q0
    p_q2 = p_q2 if p_q2.LC() > 0 else -p_q2
    check(p_q0.degree() == 1 and p_q2.degree() == 1, "expected linear q-equations at b=s=0")
    check(sp.resultant(p_q0.as_expr(), p_q2.as_expr(), q) == -219143378662715605,
          "exact linear resultant at b=s=0 mismatch")


def stage_sextic():
    """Independently verify all rational-sextic exclusions + close full single-transposition C_2."""
    labels, _, mat_vec = build_fermat_line_gram()
    t = sp.Symbol("t")

    # 1. Cross-check monomial_r_diffs against direct symbolic ODE differentiation on a non-monic
    #    degree-(6,6,6,5) test tuple (also certifying the deg F = 23 zero-at-infinity boundary!)
    test_tuple = [1 + 2 * t + t**6, 1 - t + 3 * t**4 + t**6, 2 + t**2 - t**5 + t**6, t + 2 * t**3 + t**5]
    direct_diffs, R_vals = compute_r_diff_from_ode(test_tuple, t)
    F_23 = sp.expand(sp.prod(test_tuple))
    G_23 = [sp.quo(F_23, f, t) for f in test_tuple]
    Q1_23 = sp.expand(15 * sp.diff(F_23, t, 2) - 28 * sum(G_23[i] * sp.diff(test_tuple[i], t, 2) for i in range(4)))
    check(sp.Poly(F_23, t).degree() == 23 and sp.Poly(Q1_23, t).degree() <= 21,
          "deg F = 23 boundary must keep deg Q_1 <= 21 < 23")
    Q0_sym = sp.Symbol("Q0_sym")
    for idx in range(4):
        fi7 = test_tuple[idx]**7
        lhs = (F_23 * sp.diff(fi7, t, 3) - 5 * sp.diff(F_23, t) * sp.diff(fi7, t, 2)
               + Q1_23 * sp.diff(fi7, t) + Q0_sym * fi7)
        check(sp.expand(lhs - fi7 * (Q0_sym - R_vals[idx])) == 0,
              "universal 3rd-order Fuchsian differential identity failed")

    # Verify build_57x7_matrix against direct symbolic ODE differentiation
    triple_c = [[sp.Poly(p, t).nth(i) for i in range(7)] for p in test_tuple[:3]]
    fourth_vec = sp.Matrix([sp.Poly(test_tuple[3], t).nth(i) for i in range(7)])
    mat_vec_diffs = build_57x7_matrix(triple_c) * fourth_vec
    for block in range(3):
        poly_d = sp.Poly(direct_diffs[block], t)
        check(poly_d.degree() <= 18, "R_i - R_0 degree exceeded 18")
        for deg in range(19):
            check(mat_vec_diffs[19 * block + deg] == poly_d.nth(deg),
                  "57x7 matrix entry disagreed with direct ODE differentiation")

    # Reference determinant 461218491850757636323328
    ref_triple = [[sp.Poly(p, t).nth(i) for i in range(7)]
                  for p in (t**6 + 1, t**6 + t + 2, t**6 + t**2 + 3)]
    check(build_57x7_matrix(ref_triple)[:7, :].det() == 461218491850757636323328,
          "reference 7x7 minor mismatch")

    # 2. Cusp exclusion (all p_a) & p_a = 1 trivial monomial stabilizer
    lam, a0, b0, c0, d2_0, d2_1, d2_2 = sp.symbols("lam a0 b0 c0 d2_0 d2_1 d2_2")
    cusp_wr = sp.Matrix([[a0**7, b0**7, c0**7],
                         [7 * lam * a0**7, 7 * lam * b0**7, 7 * lam * c0**7],
                         [d2_0, d2_1, d2_2]])
    check(cusp_wr.det() == 0, "torus cusp must force Wronskian zero")

    sextic_intervals = [(2 * 36 - 7 * pa + 7, 3 * (25 - pa)) for pa in range(1, 5)]
    check(sextic_intervals == [(72, 72), (65, 69), (58, 66), (51, 63)],
          "sextic T-intervals mismatch")

    # Centered ruling-difference vector of x_0*x_3 - x_1*x_2 = 0 in our independent Gram basis:
    # In build_fermat_line_gram, pairing 0 is (x0 = r_a x1, x2 = r_b x3), so x0*x3 = x1*x2 <=> a == b.
    # Pairing 1 is (x0 = r_a x2, x1 = r_b x3), so x0*x3 = x1*x2 <=> a == b.
    ruling_diff = [(7 * int(a == b) - 1) * (1 if p_idx == 0 else -1 if p_idx == 1 else 0)
                   for p_idx, a, b in labels]
    check(sum(ruling_diff) == 0 and any(ruling_diff), "ruling vector must be nonzero centered")
    check(mat_vec(ruling_diff) == [-14 * val for val in ruling_diff],
          "ruling-difference vector must be a -14 eigenvector of G")
    check(all((-2 * j) % 7 != 0 for j in range(1, 7)), "pair-scaling translates must stay distinct")

    # 3. Independent full C_3 (and S_3) exclusion via cyclotomic ring Q[w]/(w^2 + w + 1)
    b, c, d, e, g, h, j, w = sp.symbols("b c d e g h j w")
    cyc_mod = sp.Poly(w**2 + w + 1, w)
    F_coeffs = [sp.Integer(1), sp.Integer(1), b, c, d, e, g]
    f3_coeffs = {0: sp.Integer(1), 3: h, 6: j}
    c3_rows_w = [sp.Integer(0)] * 19
    for a0, a1, a2 in itertools.product(range(7), repeat=3):
        prod_f = F_coeffs[a0] * F_coeffs[a1] * F_coeffs[a2]
        phase = w**((a1 + 2 * a2) % 3)
        for a3, c3_val in f3_coeffs.items():
            deg = a0 + a1 + a2 + a3 - 3
            if 0 <= deg <= 18:
                weight = monomial_r_diffs((a0, a1, a2, a3))[2] // -7
                if weight:
                    c3_rows_w[deg] += weight * prod_f * c3_val * phase

    c3_rows = []
    for row_expr in c3_rows_w:
        rem_w = sp.rem(sp.Poly(sp.expand(row_expr), w), cyc_mod)
        check(rem_w.degree() <= 0, "C_3 row failed to descend to Q")
        c3_rows.append(sp.expand(rem_w.nth(0)))

    c3_subs = {}
    for row_expr, sym_var, expected_piv in zip(c3_rows[:5], (h, d, e, j, g), (6, -24, -60, 120, 1140)):
        cur = sp.Poly(sp.expand(row_expr.subs(c3_subs)), sym_var)
        check(cur.degree() == 1 and cur.LC() == expected_piv, f"C_3 pivot failed for {sym_var}")
        c3_subs[sym_var] = sp.expand(-cur.TC() / expected_piv)
    c3_subs[j] = sp.expand(c3_subs[j].subs(g, c3_subs[g]))
    check(sp.expand(c3_subs[h] - (6 * b + c + 5)) == 0, "expected h = 6*b + c + 5")

    P5, P6, P7 = [sp.Poly(r.subs(c3_subs), c, b).clear_denoms(convert=True)[1].primitive()[1].as_expr()
                  for r in c3_rows[5:8]]
    elim_56 = sp.Poly(sp.resultant(P5, P6, c), b)
    elim_57 = sp.Poly(sp.resultant(P5, P7, c), b)
    sylvester_mod_certificate(elim_56, elim_57, (11, 14), 101, 55)

    # 4. Double-transposition negative lift, normal-V_4 two-jet collapse, C_2 slice, & 4 secant pencils
    # Double-transposition positive eigenvalue at t=0 makes both affine power-plane coords odd:
    u_odd, v_odd = sp.symbols("u_odd v_odd")
    check(sp.Matrix([[1, 0, 0], [0, u_odd, v_odd], [0, 0, 0]]).det() == 0,
          "positive double-transposition lift must kill Wronskian")

    # Normal-V_4 quartet (F(t), -F(-t), -rev F(t), rev F(-t)): verify negative lift at t = i as well!
    a_v, b_v, c_v, d_v, e_v = sp.symbols("a_v b_v c_v d_v e_v")
    for eps in (1, -1):
        F_v = 1 + a_v * t + b_v * t**2 + c_v * t**3 + d_v * t**4 + e_v * t**5 + eps * t**6
        rev_v = eps + e_v * t + d_v * t**2 + c_v * t**3 + b_v * t**4 + a_v * t**5 + t**6
        quartet_v = [F_v, -F_v.subs(t, -t), -rev_v, rev_v.subs(t, -t)]
        # At t = I (fixed point of t -> -1/t, perm (0 3)(1 2)), check x_3 = -x_0 and x_2 = -x_1:
        at_i = [sp.expand(q.subs(t, sp.I)) for q in quartet_v]
        check(sp.expand(at_i[3] + at_i[0]) == 0 and sp.expand(at_i[2] + at_i[1]) == 0,
              "normal-V_4 third involution failed negative-eigenspace condition at t = i")
        mod_t4 = sp.Poly(t**4, t)
        jet_diff = (sp.Poly(F_v, t).rem(mod_t4)**7 - sp.Poly(rev_v, t).rem(mod_t4)**7).rem(mod_t4)
        check(sp.expand(jet_diff.nth(1) - 7 * (a_v - e_v)) == 0, "V_4 linear jet mismatch")
        check(sp.expand(jet_diff.nth(3).subs(e_v, a_v) - 42 * a_v * (b_v - eps * d_v)) == 0,
              "V_4 cubic jet mismatch")
        collapsed_q = [sp.Poly(sp.expand(q.subs({e_v: a_v, d_v: eps * b_v})), t) for q in quartet_v]
        span_mat = sp.Matrix([[p.nth(k) for k in range(7)] for p in collapsed_q])
        check(span_mat.rank() == 2, "collapsed V_4 quartet must have rank 2")

    # C_2 normalized slice U = 1 + (t^2 + t^6)/2 -> (12, 12) eliminants, residue 8 mod 101
    R_sl, b_s, h_s, z_s = ring("b,h,Z", sp.QQ)
    U_fixed = [R_sl.one, R_sl.zero, R_sl.one / 2, R_sl.zero, R_sl.zero, R_sl.zero, R_sl.one / 2]
    sl_vars = dict.fromkeys(("c", "d", "e", "g", "j", "k"), R_sl.zero)

    def slice_row(deg, idx):
        Fp = [R_sl.one, R_sl.one, b_s, sl_vars["c"], sl_vars["d"], sl_vars["e"], sl_vars["g"]]
        Fm = [(-1)**i * val for i, val in enumerate(Fp)]
        Vp = [R_sl.one, R_sl.zero, h_s, R_sl.zero, sl_vars["j"], R_sl.zero, sl_vars["k"]]
        acc = R_sl.zero
        for a0, a1, a2 in itertools.product(range(7), repeat=3):
            a3 = deg + 3 - a0 - a1 - a2
            if 0 <= a3 <= 6:
                w_val = monomial_r_diffs((a0, a1, a2, a3))[idx - 1] // -7
                if w_val:
                    acc += w_val * Fp[a0] * Fm[a1] * U_fixed[a2] * Vp[a3]
        return acc

    for deg, idx, vname, piv in ((0, 2, "c", -6), (1, 2, "d", -24), (1, 3, "j", 24),
                                 (2, 2, "e", -60), (3, 2, "g", -120), (3, 3, "k", 120)):
        sl_vars[vname] = z_s
        p_z = slice_row(deg, idx)
        check(p_z.diff(z_s) == piv, f"C_2 slice pivot failed for {vname}")
        sl_vars[vname] = -p_z.evaluate(z_s, 0).set_ring(R_sl) / piv

    sl_eqs = [slice_row(deg, idx).as_expr() for deg, idx in ((4, 2), (5, 2), (5, 3))]
    b_sym, h_sym = b_s.as_expr(), h_s.as_expr()
    sylvester_mod_certificate(sp.Poly(sp.resultant(sl_eqs[0], sl_eqs[1], b_sym), h_sym),
                              sp.Poly(sp.resultant(sl_eqs[0], sl_eqs[2], b_sym), h_sym),
                              (12, 12), 101, 8)

    # Four nodal / triple-point secant pencils -> residues (78, 37, 91, 61) mod 101
    k_sym = sp.Symbol("k_sym")
    P_base = 1 + t**6
    H_odd = t**5 + t**3 - 2 * t
    D_pair = t**2 + t**3 - t
    quads = [t, t**2 - 1, (t - 2) * (t - 3), (t - 4) * (t - 6)]
    hs = [sp.expand(sp.prod(quads[:i] + quads[i + 1:])) for i in range(4)]

    def coeffs7(expr):
        poly = sp.Poly(expr, t)
        return [poly.nth(i) for i in range(7)]

    def eval_row(pt):
        return sp.Matrix([[int(i == 6) if pt is None else sp.Integer(pt)**i for i in range(7)]])

    check(sp.Matrix([coeffs7(q)[:3] for q in quads]).rank() == 3, "quadratics must span H^0(O(2))")
    glue_four_rows = []
    scalars_four = []
    for hi, (pt_a, pt_b) in zip(hs, ((0, None), (1, -1), (2, 3), (4, 6))):
        c_vec = sp.Matrix(coeffs7(hi))
        va, vb = (eval_row(pt_a) * c_vec)[0], (eval_row(pt_b) * c_vec)[0]
        scalars_four.append(va / vb)
        glue_four_rows.append(eval_row(pt_a) - (va / vb) * eval_row(pt_b))
    check(scalars_four[0] == -144, "first 4-node gluing scalar must be -144")
    glue_four = sp.Matrix.vstack(*glue_four_rows)
    check(glue_four.rank() == 3, "four-node gluing rows must have rank 3")

    glue_one = eval_row(0) - eval_row(None)
    glue_two = glue_one.col_join(eval_row(1) - eval_row(-1))
    glue_triple = glue_one.col_join(eval_row(1) - 2 * eval_row(None))
    pencils = (
        ("1_node", P_base, P_base + t**5 + t**2 - 2 * t, P_base, t**2 + t**3 + 2 * t,
         [t**i for i in range(1, 6)] + [P_base], glue_one, 6, 78),
        ("2_nodes", P_base, P_base + H_odd, P_base, D_pair,
         [P_base, t**2, t**4, t**3 - t, t**5 - t], glue_two, 5, 37),
        ("triple_pt", P_base, P_base + H_odd, P_base, t**2 - t,
         [P_base] + [t**i - t for i in range(2, 6)], glue_triple, 5, 91),
        ("4_nodes", sum(hs), hs[0] + 2 * hs[1] - hs[2] + 3 * hs[3],
         hs[0] - hs[1] + 2 * hs[2] + hs[3], hs[3], hs, glue_four, 4, 61),
    )
    for name, f0, f1, f2_0, f2_dir, basis_polys, glue_mat, ncols, res_mod in pencils:
        S_mat = sp.Matrix([coeffs7(bp) for bp in basis_polys]).T
        check(S_mat.cols == ncols and S_mat.rank() == ncols == 7 - glue_mat.rank(),
              f"{name}: basis dimension mismatch")
        check(glue_mat * S_mat == sp.zeros(glue_mat.rows, ncols), f"{name}: basis fails gluing")
        sec_vecs = [coeffs7(p) for p in (f0, f1, f2_0, f2_dir)]
        check(glue_mat * sp.Matrix(sec_vecs).T == sp.zeros(glue_mat.rows, 4),
              f"{name}: first three sections fail gluing")
        M_k = build_57x7_matrix(sec_vecs[:3]) * S_mat + k_sym * (
            build_57x7_matrix([sec_vecs[0], sec_vecs[1], sec_vecs[3]]) * S_mat
        )
        m0 = sp.Poly(M_k[:ncols, :].det(method="domain-ge"), k_sym)
        m1 = sp.Poly(M_k[1:ncols + 1, :].det(method="domain-ge"), k_sym)
        sylvester_mod_certificate(m0, m1, (ncols, ncols), 101, res_mod)
        prod_k1 = sp.Poly(sp.expand(f0 * f1 * (f2_0 + f2_dir)), t)
        check(prod_k1.degree() == 18 and prod_k1.gcd(prod_k1.diff()).degree() == 0,
              f"{name}: k=1 triple product is not squarefree of degree 18")

    # 5. Bonus check: close the full 21-polynomial single-transposition C_2 system over Q-bar!
    verify_full_c2_single_transposition_closure()

    return ("C3/S3 (55 mod 101), p_a=1 trivial stab, cusps, V4 fixed-secant, "
            "4 pencils (78,37,91,61), AND full 21-poly single-transposition C2/intrans-V4 CLOSED")


STAGES = {
    "quintic": stage_quintic,
    "sextic": stage_sextic,
}


def atomic_write_checkpoint(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                     prefix=".carbon-x7-", delete=False) as tmp:
        staged = Path(tmp.name)
        try:
            json.dump(data, tmp, sort_keys=True)
            tmp.write("\n")
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        staged.replace(path)
    finally:
        staged.unlink(missing_ok=True)


def run_stages(stage_arg, checkpoint_path=None, resume=False):
    start = time.monotonic()
    ident = {
        "head_pin": HEAD_PIN,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "sympy": sp.__version__,
        "ground_types": GROUND_TYPES,
    }
    completed = []
    if resume:
        if checkpoint_path is None or not checkpoint_path.is_file():
            raise ValueError("--resume requires an existing --checkpoint file")
        payload = json.loads(checkpoint_path.read_text(encoding="utf-8"))
        check(payload.get("identity") == ident, "checkpoint identity mismatch")
        completed = payload.get("completed", [])
        check(isinstance(completed, list) and all(s in STAGES for s in completed)
              and len(set(completed)) == len(completed), "corrupt checkpoint stage list")
    elif checkpoint_path is not None and checkpoint_path.exists():
        raise ValueError("checkpoint already exists; pass --resume to continue")

    def on_alarm(signum, frame):
        raise TimeoutError("stage exceeded 15-second alarm")

    old_handler = signal.signal(signal.SIGALRM, on_alarm)
    target_stages = tuple(STAGES.keys()) if stage_arg == "all" else (stage_arg,)
    try:
        for name in target_stages:
            if name in completed:
                print(f"RESUMED {name}", flush=True)
                continue
            t_stage = time.monotonic()
            signal.alarm(15)
            try:
                summary = STAGES[name]()
            finally:
                signal.alarm(0)
            elapsed = time.monotonic() - t_stage
            completed.append(name)
            if checkpoint_path is not None:
                atomic_write_checkpoint(checkpoint_path, {"identity": ident, "completed": completed})
            print(f"OK {name} {elapsed:.3f}s | {summary}", flush=True)
    finally:
        signal.signal(signal.SIGALRM, old_handler)
    total = time.monotonic() - start
    check(total < 30.0, f"total runtime {total:.3f}s exceeded 30s budget")
    print(f"PASS {stage_arg} | ground={GROUND_TYPES} | {total:.3f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=(*STAGES.keys(), "all"), default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--roundtrip-test", action="store_true",
                        help="execute a self-contained TemporaryDirectory checkpoint/resume roundtrip")
    args = parser.parse_args()
    try:
        if args.roundtrip_test:
            with tempfile.TemporaryDirectory() as tmpdir:
                ckpt = Path(tmpdir) / "ckpt.json"
                run_stages("quintic", ckpt, resume=False)
                run_stages("all", ckpt, resume=True)
                run_stages("all", ckpt, resume=True)
        else:
            run_stages(args.stage, args.checkpoint, args.resume)
    except (ValueError, TimeoutError) as exc:
        parser.exit(1, f"FAIL: {exc}\n")


if __name__ == "__main__":
    main()
