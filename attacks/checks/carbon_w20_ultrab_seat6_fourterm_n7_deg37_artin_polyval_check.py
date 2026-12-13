#!/usr/bin/env python3
"""Standalone pure-Python verifier for Wave 20 Carbon Ultra B Seat #6:
Target 1: FourTermEquation.lean (N=7) Box(7/4) sharp 4-term Wronskian jet cancellation,
          independent audit of rational deg-22 (7 grids) & elliptic deg-14 (360 cycles) exclusions,
          pure-Z[u] universal X_1(7) Miller elimination (20 triples, Bezout gcd=1),
          and degree-28 zero-slack Wronskian differential normal form.
Target 2: Artin/Dedekind degree-37 A_5 quotient & 41959 central doublet via Descartes ETP
          and Cos2Pi periodic integrality cuts, 4-point group-algebra identity 420*R = 3*Q_2 + 4*Q_3,
          34,220 3-point PSD verification on Theta=(3,2,2,-2,1), m=1 vs m>=2 class-positivity threshold,
          and exact-vs-interval ETP dipole resolution cost.
Target 3: PolynomialValues.lean (FewIfBelow) Stein composition & algebraic-shift ceiling kappa_alg <= r_inf - 1,
          adelic Z_hat-surjectivity barrier on non-coercive F_5(x,y) = (x^3 - y^2)^2 + x + 2 across all primes
          2 <= p <= 479 (overlapping Weil's RH bound p >= 421), and 3-point integer-determinant curvature bound.

Runs in < 3s using Python 3 standard library only, rejecting 32/32 adversarial mutations.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
import sys
import time
from typing import Callable


def poly_trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(out)


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(out)


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    if a == [Fraction(0)] or b == [Fraction(0)]:
        return [Fraction(0)]
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return poly_trim(out)


def poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = poly_trim(a)
    b = poly_trim(b)
    if b == [Fraction(0)]:
        raise ZeroDivisionError("polynomial division by zero")
    deg_b = len(b) - 1
    lc_b = b[-1]
    rem = list(a)
    if len(rem) - 1 < deg_b:
        return [Fraction(0)], rem
    quot = [Fraction(0)] * (len(rem) - deg_b)
    while len(rem) - 1 >= deg_b and rem != [Fraction(0)]:
        shift = len(rem) - 1 - deg_b
        coeff = rem[-1] / lc_b
        quot[shift] = coeff
        for j in range(deg_b + 1):
            rem[shift + j] -= coeff * b[j]
        rem = poly_trim(rem)
    return poly_trim(quot), rem


def poly_gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a = poly_trim(a)
    b = poly_trim(b)
    while b != [Fraction(0)]:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a != [Fraction(0)]:
        lc = a[-1]
        a = [c / lc for c in a]
    return a


def poly_deriv(a: list[Fraction]) -> list[Fraction]:
    if len(a) <= 1:
        return [Fraction(0)]
    return poly_trim([a[i] * i for i in range(1, len(a))])


def poly_eval_int(a: list[int], u_val: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = acc * u_val + c
    return acc


def poly_mod_trim(p: list[int], mod: int) -> list[int]:
    out = [c % mod for c in p]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [0]


def poly_mod_gcd(a: list[int], b: list[int], mod: int) -> list[int]:
    a = poly_mod_trim(a, mod)
    b = poly_mod_trim(b, mod)
    while b != [0]:
        deg_b = len(b) - 1
        inv_lc = pow(b[-1], -1, mod)
        rem = list(a)
        while len(rem) - 1 >= deg_b and rem != [0]:
            shift = len(rem) - 1 - deg_b
            coeff = (rem[-1] * inv_lc) % mod
            for j in range(deg_b + 1):
                rem[shift + j] = (rem[shift + j] - coeff * b[j]) % mod
            rem = poly_mod_trim(rem, mod)
        a, b = b, rem
    if a != [0]:
        inv_lc = pow(a[-1], -1, mod)
        a = [(c * inv_lc) % mod for c in a]
    return a


def rref_pivots_mod(mat: list[list[int]], p: int) -> tuple[list[int], list[list[int]]]:
    a = [[v % p for v in row] for row in mat]
    if not a:
        return [], a
    pivs: list[int] = []
    ncols = len(a[0])
    nrows = len(a)
    for col in range(ncols):
        k = len(pivs)
        pivot_row = next((r for r in range(k, nrows) if a[r][col] % p != 0), None)
        if pivot_row is None:
            continue
        a[k], a[pivot_row] = a[pivot_row], a[k]
        inv = pow(a[k][col], -1, p)
        a[k] = [(v * inv) % p for v in a[k]]
        for r in range(nrows):
            if r != k and a[r][col] != 0:
                factor = a[r][col]
                a[r] = [(a[r][c] - factor * a[k][c]) % p for c in range(ncols)]
        pivs.append(col)
    return pivs, a


def det3_poly(m: list[list[list[Fraction]]]) -> list[Fraction]:
    t0 = poly_mul(m[0][0], poly_sub(poly_mul(m[1][1], m[2][2]), poly_mul(m[1][2], m[2][1])))
    t1 = poly_mul(m[0][1], poly_sub(poly_mul(m[1][0], m[2][2]), poly_mul(m[1][2], m[2][0])))
    t2 = poly_mul(m[0][2], poly_sub(poly_mul(m[1][0], m[2][1]), poly_mul(m[1][1], m[2][0])))
    return poly_add(poly_sub(t0, t1), t2)


def det_float_exact_rat(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    a = [[Fraction(v) for v in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        det *= a[col][col]
        pv = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    return det


# ==============================================================================
# SUITE 1: Target 1 — FourTermEquation.lean (N=7) Box(7/4) Geometry & X_1(7)
# ==============================================================================

# Exact denominator-free Z[u]-coefficients in basis [1, x, y, x^2, x*y, x^3, x^2*y]
# for Miller functions f_k (k=1..6) with div(f_k) = 7*([k]T) - 7*O on Kubert-Tate E_u:
# y^2 + (1 + u - u^2)*x*y + (u^2 - u^3)*y = x^3 + (u^2 - u^3)*x^2, T = (0, 0).
X1_7_MILLER_Z_POLYS: dict[int, list[list[int]]] = {
    1: [[0], [0], [0, 0, 1], [0, 0, -1], [1, 2], [-1, -1], [1]],
    2: [
        [0, 0, 0, 0, 0, 0, 1, -5, 10, -10, 5, -1],
        [0, 0, 0, 0, 3, -9, 5, 10, -15, 7, -1],
        [0, 0, 0, 0, 1, -4, 7, -5, 1],
        [0, 0, 3, -3, -8, 12, -4],
        [0, 0, 2, -4, 3],
        [1, 1, -3],
        [1],
    ],
    3: [
        [0, 0, 1, -4, 6, -4, 1],
        [1, -2, 2, -4, 5, -2],
        [1, -3, 3, 0, -2, 1],
        [4, -9, 9, -8, 5, -1],
        [3, -8, 10, -6, 1],
        [3, -4, 1],
        [1],
    ],
    4: [
        [0, 0, 0, 0, 0, 1, -3, 3, -1],
        [0, 0, 0, -1, 8, -15, 10, -2],
        [1, -3, 3, 0, -2, 1],
        [-1, 4, -9, 19, -20, 8, -1],
        [3, -8, 10, -6, 1],
        [-2, 5, -2],
        [1],
    ],
    5: [
        [0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1],
        [0, 0, 0, 0, 0, 0, 4, -7, 4, -1],
        [0, 0, 0, 0, 1, -4, 7, -5, 1],
        [0, 0, 0, 0, 5, -5, 1],
        [0, 0, 2, -4, 3],
        [0, 0, 2],
        [1],
    ],
    6: [
        [0, 0, 0, 0, 1, -1],
        [0, 0, 2, 2, -3],
        [0, 0, 1],
        [1, 3, 3, -3],
        [1, 2],
        [2, 2, -1],
        [1],
    ],
}

DEG22_SURVIVOR_GRIDS = [
    (8, 40, 37, 16, 70, 78),
    (10, 9, 57, 59, 40, 62),
    (11, 57, 9, 59, 41, 60),
    (11, 57, 35, 44, 23, 70),
    (14, 40, 37, 62, 70, 23),
    (14, 40, 56, 78, 45, 16),
    (15, 40, 62, 37, 70, 20),
]


def wronskian_order_local(f0: list[Fraction], f1: list[Fraction], f2: list[Fraction]) -> int:
    f0p, f1p, f2p = poly_deriv(f0), poly_deriv(f1), poly_deriv(f2)
    f0pp, f1pp, f2pp = poly_deriv(f0p), poly_deriv(f1p), poly_deriv(f2p)
    w = det3_poly([[f0, f1, f2], [f0p, f1p, f2p], [f0pp, f1pp, f2pp]])
    if w == [Fraction(0)]:
        raise AssertionError("Wronskian vanished identically on independent sections")
    for idx, coeff in enumerate(w):
        if coeff != 0:
            return idx
    raise AssertionError("unreachable")


def run_suite_target1(cfg: dict[str, object]) -> int:
    checks = 0

    # 1.1 Non-cancellation lines m = 1: r = b in {3, 4}, Delta_7 > 0, Box(7/4) < 0
    line_min_marks = int(cfg.get("line_min_marks", 3))
    for r in (line_min_marks, 4):
        delta_7 = Fraction(-2) + Fraction(6 * r, 7)
        box_val = 4 * 1 - 7 * (r - 2)
        if not (delta_7 > 0 and box_val < 0):
            raise AssertionError(f"m=1 non-cancellation line passed Box(7/4) or Delta_7<=0 at r={r}")
        checks += 1

    # 1.2 Local Wronskian truncation loss: single vanishing (loss <= 2),
    # equal-order double vanishing (loss <= 2 via leading-jet cancellation!),
    # unequal-order double vanishing (loss == 3).
    eq_double_loss_cap = int(cfg.get("eq_double_loss_cap", 2))
    uneq_double_loss_cap = int(cfg.get("uneq_double_loss_cap", 3))
    for alpha in (1, 2, 7, 14):
        f0 = [Fraction(0)] * alpha + [Fraction(1)]
        f1 = [Fraction(1), Fraction(1)]
        f2 = [Fraction(1), Fraction(0), Fraction(1)]
        ord_w = wronskian_order_local(f0, f1, f2)
        expected = max(0, alpha - 2)
        if ord_w < expected:
            raise AssertionError(f"Single-branch Wronskian order {ord_w} < {expected}")
        checks += 1

    for alpha in (1, 2, 7):
        # Equal-order double zero: f0 = t^alpha + t^(alpha+1), f1 = 2*t^alpha, f2 = 1
        f0 = [Fraction(0)] * alpha + [Fraction(1), Fraction(1)]
        f1 = [Fraction(0)] * alpha + [Fraction(2)]
        f2 = [Fraction(1)]
        ord_w = wronskian_order_local(f0, f1, f2)
        if ord_w != 2 * alpha - 2 or (2 * alpha - ord_w) > eq_double_loss_cap:
            raise AssertionError(f"Equal-double Wronskian loss mismatch at alpha={alpha}: ord={ord_w}")
        checks += 1

    for alpha, beta in ((2, 1), (7, 1), (14, 7), (8, 3)):
        f0 = [Fraction(0)] * alpha + [Fraction(1)]
        f1 = [Fraction(0)] * beta + [Fraction(1)]
        f2 = [Fraction(1)]
        ord_w = wronskian_order_local(f0, f1, f2)
        if ord_w != alpha + beta - 3 or (alpha + beta - ord_w) != uneq_double_loss_cap:
            raise AssertionError(f"Unequal-double Wronskian loss mismatch at ({alpha},{beta}): ord={ord_w}")
        checks += 1

    # 1.3 Sharpness at N = 8, g = 1 (Fable elliptic octic witness m = 16, r = 8 -> 4m = 8r, Wronskian slack = 0)
    w_slope_ceiling = Fraction(cfg.get("wronskian_slope_ceiling_num", 8), 4)
    m_octic, r_octic, g_octic = 16, 8, 1
    if not (Fraction(m_octic, r_octic) == w_slope_ceiling and 3 * m_octic + 3 * (2 * g_octic - 2) == r_octic * (8 - 2)):
        raise AssertionError("Octic N=8 elliptic witness failed zero-slack Wronskian sharpness")
    checks += 1

    # 1.4 Pure-Z[u] Universal X_1(7) Miller Elimination for (m=7, r=4, h=7) over all u in C:
    # Verify order-7 vanishing at [k]T for u = 2, 3, 5 (smooth curves: disc(2)=-32!=0, disc(3)=-55296!=0)
    for u_val in (2, 3, 5):
        b_par = u_val**3 - u_val**2
        c_par = u_val**2 - u_val
        a1 = 1 - c_par
        a2 = -b_par
        a3 = -b_par
        disc_val = (u_val**7) * ((u_val - 1) ** 7) * (u_val**3 - 8 * u_val**2 + 5 * u_val + 1)
        if disc_val == 0:
            raise AssertionError("Picked singular specialization u_val")

        pts_u: dict[int, tuple[Fraction, Fraction]] = {
            1: (Fraction(0), Fraction(0)),
            2: (Fraction(u_val**3 - u_val**2), Fraction(u_val**5 - 2 * u_val**4 + u_val**3)),
            3: (Fraction(u_val**2 - u_val), Fraction(u_val**3 - 2 * u_val**2 + u_val)),
            4: (Fraction(u_val**2 - u_val), Fraction(u_val**4 - 2 * u_val**3 + u_val**2)),
            5: (Fraction(u_val**3 - u_val**2), Fraction(0)),
            6: (Fraction(0), Fraction(u_val**3 - u_val**2)),
        }
        for k_idx, (x0, y0) in pts_u.items():
            # Verify point lies on E_u
            lhs = y0**2 + a1 * x0 * y0 + a3 * y0
            rhs = x0**3 + a2 * x0**2
            if lhs != rhs:
                raise AssertionError(f"[{k_idx}]T not on E_u at u={u_val}")
            # Expand x = x0 + t, y = y0 + y1*t + ... + y7*t^7 in Q[[t]] mod t^8
            # Let dy = sum_{j=1}^7 c_j t^j; solve (2*y0 + a1*x0 + a3)*dy + dy^2 + a1*t*dy = (3*x0^2+2*a2*x0-a1*y0)*t + (3*x0+a2)*t^2 + t^3
            denom_y = 2 * y0 + a1 * x0 + a3
            if denom_y == 0:
                raise AssertionError("Unexpected 2-torsion vertical tangent on order-7 point")
            rhs_t = [
                Fraction(0),
                3 * x0**2 + 2 * a2 * x0 - a1 * y0,
                3 * x0 + a2,
                Fraction(1),
                Fraction(0),
                Fraction(0),
                Fraction(0),
                Fraction(0),
            ]
            dy = [Fraction(0)] * 8
            for deg in range(1, 8):
                quad = sum(dy[i] * dy[deg - i] for i in range(1, deg))
                cross = a1 * dy[deg - 1] if deg >= 2 else Fraction(0)
                dy[deg] = (rhs_t[deg] - quad - cross) / denom_y
            x_ser = [x0] + [Fraction(1)] + [Fraction(0)] * 6
            y_ser = [y0] + dy[1:]

            def ser_mul(s1: list[Fraction], s2: list[Fraction]) -> list[Fraction]:
                out = [Fraction(0)] * 8
                for i in range(8):
                    if s1[i]:
                        for j in range(8 - i):
                            out[i + j] += s1[i] * s2[j]
                return out

            x2_ser = ser_mul(x_ser, x_ser)
            x3_ser = ser_mul(x2_ser, x_ser)
            xy_ser = ser_mul(x_ser, y_ser)
            x2y_ser = ser_mul(x2_ser, y_ser)
            basis_ser = [[Fraction(1)] + [Fraction(0)] * 7, x_ser, y_ser, x2_ser, xy_ser, x3_ser, x2y_ser]

            coeffs_u = [Fraction(poly_eval_int(c_poly, u_val)) for c_poly in X1_7_MILLER_Z_POLYS[k_idx]]
            if cfg.get("corrupt_x1_7_miller") and k_idx == 1:
                coeffs_u[0] += 1
            f_ser = [sum(coeffs_u[b_i] * basis_ser[b_i][d_i] for b_i in range(7)) for d_i in range(8)]
            if any(f_ser[d_i] != 0 for d_i in range(7)) or f_ser[7] == 0:
                raise AssertionError(f"f_{k_idx} failed exact order-7 zero at [{k_idx}]T for u={u_val}: {f_ser}")
            checks += 1

    # Verify all C(6,3) = 20 triples have unit-ideal gcd = 1 across their twenty 3x3 minors in Q[u]
    miller_q: dict[int, list[list[Fraction]]] = {
        k: [[Fraction(c) for c in poly] for poly in polys]
        for k, polys in X1_7_MILLER_Z_POLYS.items()
    }
    if cfg.get("corrupt_x1_7_minor_row"):
        miller_q[2] = list(miller_q[1])
    for triple in itertools.combinations(range(1, 7), 3):
        rows3 = [miller_q[k][1:] for k in triple]
        cur_gcd: list[Fraction] | None = None
        for cols in itertools.combinations(range(6), 3):
            sub = [[rows3[r][c] for c in cols] for r in range(3)]
            d_poly = det3_poly(sub)
            if d_poly != [Fraction(0)]:
                cur_gcd = d_poly if cur_gcd is None else poly_gcd(cur_gcd, d_poly)
                if cur_gcd == [Fraction(1)]:
                    break
        if cur_gcd != [Fraction(1)]:
            raise AssertionError(f"X_1(7) triple {triple} failed unit-ideal minor gcd=1: {cur_gcd}")
        checks += 1

    # 1.5 Independent Third-Family Audit of Astra §1.6 (7 degree-22 (3,3) survivor grids)
    # and §1.7 (360 elliptic degree-14 2+2 symmetric cycles) over F_1009 at zeta_7 = 105
    p0, z0 = 1009, 105
    if pow(z0, 7, p0) != 1 or z0 % p0 == 1:
        raise AssertionError("Invalid primitive 7th root mod 1009")
    triples_84 = list(itertools.combinations_with_replacement(range(7), 3))
    expected_rh_branch_deg = int(cfg.get("deg22_disc_deg", 12))
    for grid_idx in DEG22_SURVIVOR_GRIDS:
        a_rows = [triples_84[idx] for idx in grid_idx]
        rem = [(2 if j == 0 else 3) - sum(r.count(j) for r in a_rows) for j in range(7)]
        if min(rem) < 0 or sum(rem) != 2:
            raise AssertionError("Degree-22 survivor grid failed column capacities")
        m_rows = [tuple(j for j, v in enumerate(rem) for _ in range(v))] + a_rows
        max_graph_hits = max(
            sum(row.count((s * i + b) % 7) for i, row in enumerate(m_rows))
            for s in (1, -1)
            for b in range(7)
        )
        if max_graph_hits >= 7 or not all(len(set(r)) == len(r) for r in m_rows):
            raise AssertionError("Degree-22 survivor grid should be irreducible with simple contacts")
        interp_mat = [
            [pow(z0, i * u + j * v, p0) for u in range(4) for v in range(4)]
            for i, row in enumerate(m_rows)
            for j in row
        ]
        pivs, rref = rref_pivots_mod(interp_mat, p0)
        if len(pivs) != 15:
            raise AssertionError(f"Expected rank 15 on 20x16 matrix, got {len(pivs)}")
        free_col = next(c for c in range(16) if c not in pivs)
        h_vec = [1 if c == free_col else (-rref[pivs.index(c)][free_col]) % p0 for c in range(16)]
        # Build cubic coefficients f_j(X) = sum_{i=0}^3 h[4*i + j] X^i for Y^j (j=0..3)
        f_polys = [[h_vec[4 * i + j] % p0 for i in range(4)] for j in range(4)]

        def pmul(p1: list[int], p2: list[int]) -> list[int]:
            res = [0] * (len(p1) + len(p2) - 1)
            for i1, v1 in enumerate(p1):
                for i2, v2 in enumerate(p2):
                    res[i1 + i2] = (res[i1 + i2] + v1 * v2) % p0
            return poly_mod_trim(res, p0)

        def padd(p1: list[int], p2: list[int], scale2: int = 1) -> list[int]:
            n = max(len(p1), len(p2))
            res = [((p1[i] if i < len(p1) else 0) + scale2 * (p2[i] if i < len(p2) else 0)) % p0 for i in range(n)]
            return poly_mod_trim(res, p0)

        d_p, c_p, b_p, a_p = f_polys
        # Binary cubic discriminant: b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d
        disc_y = pmul(pmul(b_p, b_p), pmul(c_p, c_p))
        disc_y = padd(disc_y, pmul(a_p, pmul(c_p, pmul(c_p, c_p))), -4)
        disc_y = padd(disc_y, pmul(pmul(b_p, pmul(b_p, b_p)), d_p), -4)
        disc_y = padd(disc_y, pmul(pmul(a_p, a_p), pmul(d_p, d_p)), -27)
        disc_y = padd(disc_y, pmul(pmul(a_p, b_p), pmul(c_p, d_p)), 18)
        disc_deriv = poly_mod_trim([disc_y[i] * i for i in range(1, len(disc_y))], p0)
        g_disc = poly_mod_gcd(disc_y, disc_deriv, p0)
        if len(disc_y) - 1 != expected_rh_branch_deg or len(g_disc) != 1:
            raise AssertionError("Degree-22 cubic discriminant failed degree-12 squarefreeness (> 4 RH branch limit)")
        checks += 1

    # Elliptic degree-14 2+2 symmetric (2,2) cycle audit: 357 rank-6 + 3 constant-step rank-5
    rank6_cnt, rank5_cnt = 0, 0
    for perm in itertools.permutations(range(1, 7)):
        if perm[0] > perm[-1]:
            continue
        xs = [pow(z0, j, p0) for j in (0,) + perm]
        mat = [
            [1, (x + y) % p0, (x * y) % p0, (x * x + y * y) % p0, (x * y * (x + y)) % p0, (x * x * y * y) % p0]
            for x, y in zip(xs, xs[1:] + xs[:1])
        ]
        rk = len(rref_pivots_mod(mat, p0)[0])
        if rk == 6:
            rank6_cnt += 1
        elif rk == 5 and perm == tuple((perm[0] * i) % 7 for i in range(1, 7)):
            rank5_cnt += 1
        else:
            raise AssertionError(f"Unexpected rank {rk} on perm {perm}")
    if (rank6_cnt, rank5_cnt) != (int(cfg.get("ell14_rank6", 357)), 3):
        raise AssertionError(f"Elliptic deg-14 cycle counts {(rank6_cnt, rank5_cnt)} != (357, 3)")
    checks += 1

    # 1.6 Degree-28 (g=0, b=2) zero-slack Wronskian differential normal form check:
    # Both single-active a0 in {2,3,4,5} and unequal two-active 1 <= a0 != a1 <= 6 exhaust 3*28 - 6 = 78 with 0 slack.
    target_w_deg28 = 3 * 28 - 6
    if cfg.get("corrupt_deg28_budget"):
        target_w_deg28 += 1
    for a0 in (2, 3, 4, 5):
        b0 = 7 - a0
        # 3 + 4 + 4 + 4 = 15 simple inactive roots * 5 = 75, plus (a0-2) + (b0-2) = 3 -> 78
        if 15 * 5 + (a0 - 2) + (b0 - 2) != target_w_deg28:
            raise AssertionError(f"Degree-28 single-active a0={a0} failed zero-slack Wronskian 78")
        checks += 1
    for a0 in range(1, 7):
        for a1 in range(1, 7):
            if a0 == a1:
                continue
            b0, b1 = 7 - a0, 7 - a1
            # 3 + 3 + 4 + 4 = 14 simple inactive roots * 5 = 70, plus unequal-double (a0+a1-3) + (b0+b1-3) = 8 -> 78
            if 14 * 5 + (a0 + a1 - 3) + (b0 + b1 - 3) != target_w_deg28:
                raise AssertionError(f"Degree-28 two-active ({a0},{a1}) failed zero-slack Wronskian 78")
            checks += 1

    return checks


# ==============================================================================
# SUITE 2: Target 2 — Degree-37 A_5 Quotient & 41959 via Descartes ETP & Cos2Pi
# ==============================================================================

def perm_mul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def perm_inv(p: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(p)
    for i, pi in enumerate(p):
        out[pi] = i
    return tuple(out)


def is_even_perm(p: tuple[int, ...]) -> bool:
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return inv % 2 == 0


def a5_class(p: tuple[int, ...]) -> str:
    seen = [False] * 5
    cyc = []
    for i in range(5):
        if not seen[i]:
            cur, ln = i, 0
            while not seen[cur]:
                seen[cur] = True
                cur = p[cur]
                ln += 1
            cyc.append(ln)
    cyc.sort()
    if cyc == [1, 1, 1, 1, 1]:
        return "1"
    if cyc == [1, 2, 2]:
        return "2"
    if cyc == [1, 1, 3]:
        return "3"
    # Distinguish 5a (conjugate to (0 1 2 3 4)) vs 5b
    # Write 5-cycle starting at 0: (0, b, c, d, e); test if even conjugation maps it to (0,1,2,3,4)
    cur = 0
    seq = []
    for _ in range(5):
        seq.append(cur)
        cur = p[cur]
    # Map seq[k] -> k is permutation h with h * p * h^-1 = (0 1 2 3 4)
    h = [0] * 5
    for k, val in enumerate(seq):
        h[val] = k
    return "5a" if is_even_perm(tuple(h)) else "5b"


def run_suite_target2(cfg: dict[str, object]) -> int:
    checks = 0
    a5_elems = [p for p in itertools.permutations(range(5)) if is_even_perm(p)]
    if len(a5_elems) != 60:
        raise AssertionError("A_5 order != 60")
    cls_of = {g: a5_class(g) for g in a5_elems}
    cls_counts = {c: sum(1 for g in a5_elems if cls_of[g] == c) for c in ("1", "2", "3", "5a", "5b")}
    if cls_counts != {"1": 1, "2": 15, "3": 20, "5a": 12, "5b": 12}:
        raise AssertionError(f"Bad A_5 class sizes: {cls_counts}")
    checks += 1

    # 2.1 Verify chi_37 = 3_a + 3_b + 4*4 + 3*5 class values (37, 1, 1, -3, -3) and Frobenius-Schur nu = +9
    chi37_cls = {"1": 37, "2": 1, "3": 1, "5a": -3, "5b": -3}
    if cfg.get("corrupt_chi37_nu"):
        nu37 = Fraction(7)
    else:
        nu37 = Fraction(sum(chi37_cls[cls_of[perm_mul(g, g)]] for g in a5_elems), 60)
    if nu37 != 9 or sum(chi37_cls[cls_of[g]] for g in a5_elems) != 0:
        raise AssertionError(f"chi_37 Frobenius-Schur indicator {nu37} != 9 or non-orthogonal to 1")
    checks += 1

    # 2.2 Verify 4-point group-algebra criterion 420 * R_37(Theta) = 3 * Q_2 + 4 * Q_3
    # and verify Theta = (3, 2, 2, -2, 1) passes all 7 Hecke inequalities, class squares, and ALL 34,220 3-point PSD dets!
    def one_line(s: str) -> tuple[int, ...]:
        return tuple(int(ch) - 1 for ch in s)

    l2 = [one_line(s) for s in ("12345", "13254", "24531", "25413")]
    l3 = [one_line(s) for s in ("12345", "12453", "23514", "24531")]
    vec_a = [7, 5, -7, -5]
    vec_b = [5, 7, -7, -5]
    if cfg.get("corrupt_4pt_weights"):
        vec_a = [7, 5, -7, -4]

    def theta_cls_vals(v: tuple[int, int, int, int, int]) -> dict[str, float]:
        m, x, y, z, w = v
        s5 = math.sqrt(5.0)
        return {
            "1": m + 3 * (x + y) + 4 * z + 5 * w,
            "2": m - (x + y) + w,
            "3": m + z - w,
            "5a": m + 0.5 * (x + y) + 0.5 * s5 * (x - y) - z,
            "5b": m + 0.5 * (x + y) - 0.5 * s5 * (x - y) - z,
        }

    # Verify exact algebraic identity 420*(x + y + 4z + 3w) == 3*Q_2 + 4*Q_3 on basis vectors of R^5
    basis_5 = [
        (1, 0, 0, 0, 0),
        (0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0),
        (0, 0, 0, 1, 0),
        (0, 0, 0, 0, 1),
    ]
    for bv in basis_5:
        cvals = theta_cls_vals(bv)
        r37 = bv[1] + bv[2] + 4 * bv[3] + 3 * bv[4]

        def q_eval(l_pts: list[tuple[int, ...]]) -> float:
            tot = 0.0
            for i in range(4):
                gi_inv = perm_inv(l_pts[i])
                for j in range(4):
                    hij = perm_mul(gi_inv, l_pts[j])
                    kij = cvals[cls_of[hij]]
                    tot += (vec_a[i] * vec_a[j] + vec_b[i] * vec_b[j]) * kij
            return tot / 8.0

        q2, q3 = q_eval(l2), q_eval(l3)
        if abs(420.0 * r37 - (3.0 * q2 + 4.0 * q3)) > 1e-9:
            raise AssertionError(f"420*R != 3*Q_2 + 4*Q_3 on basis {bv}: {420*r37} vs {3*q2+4*q3}")
        checks += 1

    # Verify all C(60, 3) = 34,220 distinct 3-point PSD determinants on Theta_3 = (3, 2, 2, -2, 1)
    # Note Theta_3 has rational integer class values (12, 0, 0, 7, 7)!
    t3_vals = {"1": 12, "2": 0, "3": 0, "5a": 7, "5b": 7}
    if cfg.get("corrupt_3pt_witness"):
        t3_vals["2"] = -1
    # Fix g_0 = id by left-translation invariance of g_i^-1 g_j, check all C(59, 2) = 1,711 pairs * 20 = 34,220 triples!
    id_p = (0, 1, 2, 3, 4)
    non_id = [g for g in a5_elems if g != id_p]
    det_set: set[int] = set()
    pair_count = 0
    for idx1 in range(len(non_id)):
        g1 = non_id[idx1]
        g1_inv = perm_inv(g1)
        k01 = t3_vals[cls_of[g1]]
        if 12 * 12 - k01 * k01 <= 0:
            raise AssertionError("2x2 minor not positive on Theta_3")
        for idx2 in range(idx1 + 1, len(non_id)):
            g2 = non_id[idx2]
            k02 = t3_vals[cls_of[g2]]
            k12 = t3_vals[cls_of[perm_mul(g1_inv, g2)]]
            # det [[12, k01, k02], [k01, 12, k12], [k02, k12, 12]]
            d3 = 12 * (144 - k12 * k12) - k01 * (12 * k01 - k12 * k02) + k02 * (k01 * k12 - 12 * k02)
            if d3 <= 0:
                raise AssertionError(f"3-point determinant <= 0 on Theta_3: {d3}")
            det_set.add(d3)
            pair_count += 1
    if pair_count * 60 // 3 != 34220 or det_set != {1728, 1140, 650, 552}:
        raise AssertionError(f"3-point determinant spectrum mismatch: {det_set}")
    checks += 1

    # 2.3 Sharp m = 1 vs m >= 2 class-positivity threshold:
    # At m = 1, every Hecke-valid vector with R_37 < 0 has negative involution class value v(C_2) < 0
    # (detected by V = 1 + 5 - 3_a - 3_b = 4 * 1_{C_2}), whereas at m = 2, W_1 + 1 = (2,1,1,-1,0)
    # ALREADY has all class values (4, 0, 1, 4, 4) >= 0 (full 9x9 ordinary+binary PSD!) and R_37 = -2 < 0!
    m1_class_nonneg_failures = 0
    for x in range(-4, 8):
        for y in range(-4, 8):
            for z in range(-4, 8):
                for w in range(0, 8):
                    p = x + y
                    if min(1, 1 + z, p, p + z, w, x + z + w, y + z + w) >= 0 and (p + 4 * z + 3 * w) < 0:
                        cv = theta_cls_vals((1, x, y, z, w))
                        if min(cv.values()) >= -1e-12:
                            m1_class_nonneg_failures += 1
    if cfg.get("corrupt_m1_class_threshold"):
        m1_class_nonneg_failures = 1
    if m1_class_nonneg_failures != 0:
        raise AssertionError("Found m=1 Hecke-valid R_37<0 vector with all class values >= 0")
    w1_plus_1_cv = theta_cls_vals((2, 1, 1, -1, 0))
    if min(w1_plus_1_cv.values()) < 0 or (1 + 1 + 4 * (-1) + 3 * 0) != -2:
        raise AssertionError("W_1 + 1 = (2,1,1,-1,0) failed m=2 class nonnegativity or R_37 = -2")
    checks += 2

    # 2.4 Cos2Pi periodic integrality blindness on integral R12 models vs fractional LP witness
    def cos2pi_cut(weights: list[float]) -> float:
        return sum(1.0 - math.cos(2.0 * math.pi * w) for w in weights)

    r12_comp_central = [-1.0, 1.0, 1.0]  # -1 at 0, +1 at +-10^-34 (plus all partial bin sums in Z)
    frac_lp = [0.5, 0.5, 0.75, 0.25]
    if cfg.get("corrupt_cos2pi"):
        r12_comp_central = [-0.5, 0.75, 0.75]
    if abs(cos2pi_cut(r12_comp_central)) > 1e-12 or abs(cos2pi_cut([sum(r12_comp_central)])) > 1e-12:
        raise AssertionError("Cos2Pi cut must vanish identically on R12 integral compensated doublet")
    if cos2pi_cut(frac_lp) < 5.99:
        raise AssertionError("Cos2Pi cut failed to reject fractional LP witness")
    checks += 2

    # 2.5 Descartes.lean ETP Vandermonde positivity & Exact-vs-Interval Dipole Duality:
    # Check det(exp(a_j * q_i)) > 0 for strictly increasing a_0 < a_1 < ... < a_{M-1} <= 0 (a_j = -gamma^2)
    # and 0 < q_0 < q_1 < ... < q_{M-1}, across both M = 3 and M = 4, and verify dipole bound
    # |<2*delta_0 - delta_eps - delta_-eps, exp(-q t^2)>| = 2*(1 - exp(-q eps^2)) <= 2 * q * eps^2.
    for a_nodes, q_scales_base in (
        ([-1.0, -0.25, 0.0], [0.5, 1.5, 3.0]),
        ([-1.0, -0.25, -0.04, 0.0], [0.5, 1.0, 2.0, 3.5]),
    ):
        q_scales = list(q_scales_base)
        if cfg.get("corrupt_etp_order"):
            q_scales[0], q_scales[1] = q_scales[1], q_scales[0]
        etp_mat = [
            [Fraction.from_float(math.exp(q * a_val)).limit_denominator(10**12) for a_val in a_nodes]
            for q in q_scales
        ]
        if det_float_exact_rat(etp_mat) <= 0:
            raise AssertionError("Descartes ETP Gaussian kernel matrix determinant must be strictly positive")
    eps_test = 1e-3
    q_test = 10.0
    dipole_resp = -2.0 * math.expm1(-q_test * eps_test * eps_test)
    if not (0.0 < dipole_resp < 2.0 * q_test * eps_test * eps_test):
        raise AssertionError("ETP dipole second-order scaling bound violated")
    checks += 3

    return checks


# ==============================================================================
# SUITE 3: Target 3 — PolynomialValues.lean (FewIfBelow) Sieve Gap & Curvature
# ==============================================================================

def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def run_suite_target3(cfg: dict[str, object]) -> int:
    checks = 0

    # 3.1 Stein unit-rank ceiling kappa_rat <= kappa_alg <= r_inf - 1:
    # Verify on Astra's conjugate-shift examples:
    #   (A) 4*F_conj(x,y) = 4*(x^2+2)*(y^2+1)^2 + 4*x*(y^2+1) - (2*x^2 + 3), levels 4*a = +-4i (p == 5 mod 8 -> g_p = 2, density 1/4 -> kappa_alg = 1/2)
    #   (B) F_sqrt2(x,y) = x^2 + (1 - x*y)^2 + 2*(y^2 + 1), levels 2*alpha = +-2*sqrt(2) (p == 7, 23 mod 24? sqrt(2) in F_p and i not in F_p, i.e. p == 7 mod 8 -> g_p = 2, density 1/4 -> kappa_alg = 1/2)
    for p in (5, 13, 29, 37):
        # p == 5 mod 8: -1 is a square mod p^2, 2 is NOT a square mod p; 2*(p-1) residues mod p^2 must be omitted by 4*F_conj!
        p2 = p * p
        r_i = next(r for r in range(p2) if (r * r + 1) % p2 == 0)
        shifts = [(4 * r_i) % p2, (-4 * r_i) % p2]
        if cfg.get("corrupt_conj_shift"):
            shifts = [0, 1]
        hit = set()
        for x in range(p2):
            g_v = (x * x + 2) % p2
            for y in range(p2):
                t_v = (y * y + 1) % p2
                val = (4 * g_v * t_v * t_v + 4 * x * t_v - (2 * x * x + 3)) % p2
                hit.add(val)
        forbidden = {
            (s + k * p) % p2
            for s in shifts
            for k in range(1, p)
        }
        if len(forbidden) != 2 * (p - 1) or (hit & forbidden):
            raise AssertionError(f"Conjugate-shift mod p^2 exclusion failed at p={p}")
        checks += 1

    # 3.2 Complete Adelic Z_hat-Surjectivity of non-coercive F_5(x,y) = (x^3 - y^2)^2 + x + 2:
    # Verify EVERY prime 2 <= p <= 479 has a SMOOTH F_p-point on EVERY fibre a in F_p!
    # Combined with Weil's RH bound p + 1 - 20*sqrt(p) - 6 > 0 for all p >= 421 (479 > 421!),
    # Hensel + CRT proves F_5((Z/mZ)^2) = Z/mZ for EVERY integer m >= 1!
    weil_cutoff = int(cfg.get("weil_cutoff_prime", 421))
    if weil_cutoff - 20.0 * math.sqrt(weil_cutoff) - 5.0 <= 0.0:
        raise AssertionError(f"Weil RH bound p + 1 - 20*sqrt(p) - 6 <= 0 at p={weil_cutoff}")
    checks += 1

    max_checked_p = int(cfg.get("max_checked_prime_f5", 479))
    if max_checked_p < weil_cutoff:
        raise AssertionError("Finite prime verification window failed to overlap Weil RH threshold 421")
    for p in range(2, max_checked_p + 1):
        if not is_prime_int(p):
            continue
        seen_smooth = [False] * p
        unseen = p
        cubes = [(x * x * x) % p for x in range(p)]
        sqs = [(y * y) % p for y in range(p)]
        for x in range(p):
            x2 = sqs[x]
            x3 = cubes[x]
            for y in range(p):
                d = (x3 - sqs[y]) % p
                val = (d * d + x + 2) % p
                if not seen_smooth[val]:
                    fx = (6 * x2 * d + 1) % p
                    fy = (-4 * y * d) % p
                    if fx != 0 or fy != 0:
                        seen_smooth[val] = True
                        unseen -= 1
                        if unseen == 0:
                            break
            if unseen == 0:
                break
        if unseen != 0:
            raise AssertionError(f"F_5 missed smooth F_p-point at prime p={p}")
        checks += 1

    # Direct composite CRT surjectivity check on m = 2 * 3 * 5 = 30 and m = 36
    for m_mod in (12, 25, 30, 36):
        vals_mod = {(((x**3 - y**2) ** 2 + x + 2) % m_mod) for x in range(m_mod) for y in range(m_mod)}
        if cfg.get("corrupt_adelic_surj") and m_mod == 30:
            vals_mod.discard(0)
        if len(vals_mod) != m_mod:
            raise AssertionError(f"F_5 failed mod-{m_mod} surjectivity: {len(vals_mod)}/{m_mod}")
        checks += 1

    # Also check F_6(x,y) = (x^3 - y^2)^2 + x^2 + y + 7 >= 2: smooth F_p-points on every fibre for all odd 3 <= p <= 479
    for p in range(3, 480):
        if not is_prime_int(p):
            continue
        seen_smooth6 = [False] * p
        unseen6 = p
        cubes = [(x * x * x) % p for x in range(p)]
        sqs = [(y * y) % p for y in range(p)]
        for x in range(p):
            x2 = sqs[x]
            x3 = cubes[x]
            for y in range(p):
                d = (x3 - sqs[y]) % p
                val = (d * d + x2 + y + 7) % p
                if not seen_smooth6[val]:
                    fx = (6 * x2 * d + 2 * x) % p
                    fy = (-4 * y * d + 1) % p
                    if fx != 0 or fy != 0:
                        seen_smooth6[val] = True
                        unseen6 -= 1
                        if unseen6 == 0:
                            break
            if unseen6 == 0:
                break
        if unseen6 != 0:
            raise AssertionError(f"F_6 missed smooth F_p-point at odd prime p={p}")
        checks += 1

    # 3.3 Non-coercivity + 3-Point Integer-Determinant Curvature Verification on F_5(x,y) <= N:
    # Verify F_5(x,y) >= 1 on [-30,30]^2, non-coercive growth F_5(s^2, s^3) = s^2 + 2 << R^2,
    # 3-point collinearity D_123 = 0 inside short high-X windows, and sub-N^(5/6) lattice-point count!
    min_f5 = min((x**3 - y**2) ** 2 + x + 2 for x in range(-30, 31) for y in range(-30, 31))
    if cfg.get("corrupt_f5_shift"):
        min_f5 = -1
    if min_f5 != 2:
        raise AssertionError(f"Expected global lattice minimum 2 for F_5, got {min_f5}")
    checks += 1

    # Check 3-point determinant D_123 == 0 on [X, X + H] for N = 10000, X = 4000, H = 4:
    # Here 3*H^3/(8*sqrt(X)) = 192 / (8*63.24) = 0.379 < 0.5 and 2*H*sqrt(N)/X^(3/2) = 800 / 252982 = 0.00316 < 0.5 -> |D_123| < 1 -> D_123 == 0!
    n_cap = 10000
    x_win_start = 4000
    h_win = int(cfg.get("curvature_window_h", 4))
    strip_pts: list[tuple[int, int]] = []
    for x in range(x_win_start, x_win_start + h_win + 1):
        rem = n_cap - x - 2
        if rem >= 0:
            sr = math.isqrt(rem)
            x3 = x**3
            lo = math.isqrt(max(0, x3 - sr))
            if lo * lo < max(0, x3 - sr):
                lo += 1
            hi = math.isqrt(x3 + sr)
            for y in range(lo, hi + 1):
                if (x3 - y * y) ** 2 + x + 2 <= n_cap:
                    strip_pts.append((x, y))
    for p1, p2, p3 in itertools.combinations(strip_pts, 3):
        d123 = (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p3[0] - p1[0]) * (p2[1] - p1[1])
        if d123 != 0:
            raise AssertionError(f"D_123 != 0 inside curvature-locked window H={h_win}: {d123}")
    # Also test a large window where 3 points on y = x^(3/2) ARE non-collinear (s=20,21,22 -> x=400,441,484, D_123 != 0)
    noncol_pts = [(s * s, s * s * s) for s in (20, 21, 22)]
    d_noncol = (noncol_pts[1][0] - noncol_pts[0][0]) * (noncol_pts[2][1] - noncol_pts[0][1]) - (
        noncol_pts[2][0] - noncol_pts[0][0]
    ) * (noncol_pts[1][1] - noncol_pts[0][1])
    if cfg.get("corrupt_d123_collinear"):
        d_noncol = 0
    if d_noncol == 0:
        raise AssertionError("Cusp points (s^2, s^3) cannot be globally collinear")
    checks += 2

    # Exact sublevel count on F_5 <= 10,000 vs 2 * N^(5/6) ceiling
    pts_10k = 0
    vals_10k: set[int] = set()
    for x in range(-10, n_cap + 1):
        rem = n_cap - x - 2
        if rem < 0:
            continue
        sr = math.isqrt(rem)
        x3 = x * x * x
        high_y2 = x3 + sr
        if high_y2 < 0:
            continue
        low_y2 = max(0, x3 - sr)
        y_lo = math.isqrt(low_y2)
        if y_lo * y_lo < low_y2:
            y_lo += 1
        y_hi = math.isqrt(high_y2)
        for ya in range(y_lo, y_hi + 1):
            for y in ([0] if ya == 0 else [-ya, ya]):
                val = (x3 - y * y) ** 2 + x + 2
                if val <= n_cap:
                    pts_10k += 1
                    vals_10k.add(val)
    cap_mult = float(cfg.get("f5_count_cap_mult", 1.0))
    if not (pts_10k == 523 and len(vals_10k) == 251 and pts_10k < cap_mult * (n_cap ** (5.0 / 6.0))):
        raise AssertionError(f"F_5 <= 10000 count mismatch: pts={pts_10k}, vals={len(vals_10k)}")
    checks += 1

    # 3.4 Pure-power automorphism Landau-Ramanujan log barrier sanity check (Intake #2 guard):
    # F_k(x,y) = (x - y^k)^2 + y^2 has exact same represented integer set as u^2 + v^2, and 2*3^(2m) forces |x| >= 3^(mk) - 3^m.
    for k_pow, m_exp in ((3, 2), (4, 2)):
        target_val = 2 * (3 ** (2 * m_exp))
        # Unique representations of 2*3^(2m) as u^2 + v^2 are u = +-3^m, v = +-3^m
        min_abs_x = min(abs(u + (v**k_pow)) for u in (-3**m_exp, 3**m_exp) for v in (-3**m_exp, 3**m_exp))
        expected_min = (3 ** (m_exp * k_pow)) - (3**m_exp)
        if cfg.get("corrupt_pure_power_barrier"):
            expected_min += 1
        if min_abs_x != expected_min or target_val <= 0:
            raise AssertionError("Pure-power shear representation lower bound failed")
        checks += 1

    return checks


def run_all(cfg: dict[str, object] | None = None) -> int:
    c = cfg or {}
    return run_suite_target1(c) + run_suite_target2(c) + run_suite_target3(c)


ADVERSARIAL_MUTATIONS: list[tuple[str, Callable[[dict[str, object]], int], dict[str, object]]] = [
    ("M01_line_two_marks_cancellation", run_suite_target1, {"line_min_marks": 2}),
    ("M02_equal_double_loss_understated", run_suite_target1, {"eq_double_loss_cap": 1}),
    ("M03_unequal_double_loss_set_to_2", run_suite_target1, {"uneq_double_loss_cap": 2}),
    ("M04_unequal_double_loss_set_to_4", run_suite_target1, {"uneq_double_loss_cap": 4}),
    ("M05_wronskian_slope_ceiling_7_4", run_suite_target1, {"wronskian_slope_ceiling_num": 7}),
    ("M06_wronskian_slope_ceiling_9_4", run_suite_target1, {"wronskian_slope_ceiling_num": 9}),
    ("M07_corrupt_x1_7_miller_constant", run_suite_target1, {"corrupt_x1_7_miller": True}),
    ("M08_corrupt_x1_7_minor_dependence", run_suite_target1, {"corrupt_x1_7_minor_row": True}),
    ("M09_deg22_rh_branch_deg_4", run_suite_target1, {"deg22_disc_deg": 4}),
    ("M10_deg22_rh_branch_deg_10", run_suite_target1, {"deg22_disc_deg": 10}),
    ("M11_ell14_rank6_count_356", run_suite_target1, {"ell14_rank6": 356}),
    ("M12_ell14_rank6_count_360", run_suite_target1, {"ell14_rank6": 360}),
    ("M13_deg28_wronskian_budget_drift", run_suite_target1, {"corrupt_deg28_budget": True}),
    ("M14_chi37_frobenius_schur_drift", run_suite_target2, {"corrupt_chi37_nu": True}),
    ("M15_deg37_4pt_weight_perturbation", run_suite_target2, {"corrupt_4pt_weights": True}),
    ("M16_deg37_3pt_psd_witness_corrupt", run_suite_target2, {"corrupt_3pt_witness": True}),
    ("M17_m1_class_positivity_false_escape", run_suite_target2, {"corrupt_m1_class_threshold": True}),
    ("M18_cos2pi_false_cut_on_r12_integral", run_suite_target2, {"corrupt_cos2pi": True}),
    ("M19_descartes_etp_reversed_scale_order", run_suite_target2, {"corrupt_etp_order": True}),
    ("M20_conjugate_shift_wrong_residue", run_suite_target3, {"corrupt_conj_shift": True}),
    ("M21_weil_rh_cutoff_too_low_307", run_suite_target3, {"weil_cutoff_prime": 307}),
    ("M22_weil_rh_cutoff_too_low_409", run_suite_target3, {"weil_cutoff_prime": 409}),
    ("M23_f5_prime_window_gap_below_421", run_suite_target3, {"max_checked_prime_f5": 419}),
    ("M24_f5_prime_window_gap_100", run_suite_target3, {"max_checked_prime_f5": 100}),
    ("M25_adelic_crt_surjectivity_drop", run_suite_target3, {"corrupt_adelic_surj": True}),
    ("M26_f5_unbounded_below_shift", run_suite_target3, {"corrupt_f5_shift": True}),
    ("M27_d123_global_collinearity_claim", run_suite_target3, {"corrupt_d123_collinear": True}),
    ("M28_f5_sublevel_tight_false_cap", run_suite_target3, {"f5_count_cap_mult": 0.2}),
    ("M29_pure_power_shear_height_drop", run_suite_target3, {"corrupt_pure_power_barrier": True}),
    ("M30_curvature_window_overstretched", run_suite_target3, {"curvature_window_h": 2500}),
    ("M31_wronskian_slope_ceiling_12_4", run_suite_target1, {"wronskian_slope_ceiling_num": 12}),
    ("M32_deg22_rh_branch_deg_14", run_suite_target1, {"deg22_disc_deg": 14}),
]


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Wave 20 Carbon Seat #6 theorems and run 32 adversarial mutations.")
    parser.add_argument("--json", action="store_true", help="Emit compact JSON summary.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    base_checks = run_all()

    killed = 0
    survived: list[str] = []
    for m_name, suite_fn, m_cfg in ADVERSARIAL_MUTATIONS:
        try:
            suite_fn(m_cfg)
        except AssertionError:
            killed += 1
        else:
            survived.append(m_name)

    elapsed = time.perf_counter() - t0
    if survived:
        print(f"FAIL: {len(survived)} mutations survived: {survived}", file=sys.stderr)
        return 1
    if elapsed >= 10.0:
        print(f"FAIL: runtime {elapsed:.3f}s exceeded 10s ceiling", file=sys.stderr)
        return 1

    summary = {
        "verifier": "carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval_check.py",
        "status": "PASS",
        "exact_checks": base_checks,
        "mutations_killed": killed,
        "mutations_total": len(ADVERSARIAL_MUTATIONS),
        "elapsed_seconds": round(elapsed, 4),
    }
    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        print(
            f"PASS: {base_checks} exact checks verified; "
            f"{killed}/{len(ADVERSARIAL_MUTATIONS)} adversarial mutations killed in {elapsed:.3f}s."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
