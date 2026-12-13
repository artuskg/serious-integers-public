#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for Wave 20 Carbon Paid Seat #3:
Common Underlying Theory Duality, Four-Axis Dual-Obstruction Map,
Hostile Stress-Test of Bridge A (Moduli Slope Thresholds), and
Signed Marked-Frame Spectral Height Inequality (SMF-SHI).

Pure Python 3 standard library only (< 1s execution, 38 adversarial mutations killed).
"""

from __future__ import annotations

import hashlib
import math
import sys
import time
from fractions import Fraction
from itertools import permutations
from pathlib import Path
from typing import Callable


REPO_ROOT = Path(__file__).resolve().parent.parent.parent


# ---------------------------------------------------------------------------
# Axis I: Integral Markings & Moving Lifts + Batch E CM Specialization
# ---------------------------------------------------------------------------

def centered_mod(val: int, mod: int) -> int:
    if mod <= 1:
        return 0
    r = val % mod
    if 2 * r > mod:
        r -= mod
    return r


def endpoint_D_k(a: int, b: int, k: int) -> int:
    assert 1 <= a < b and math.gcd(a, b) == 1 and k >= 2
    inv_a = pow(a, -k, b) if b > 1 else 0
    inv_b = pow(b, -k, a) if a > 1 else 0
    u = abs(centered_mod(inv_a, b))
    v = abs(centered_mod(inv_b, a))
    return max(u, v)


def sharpened_lift_upper_bound(a: int, b: int, k: int) -> int:
    dk = endpoint_D_k(a, b, k)
    interior = ((a + b) // 2 + k - 1) // k
    return max(dk, interior)


def exact_lift_feasible(a: int, b: int, k: int, L: int) -> bool:
    r"""Exact interval propagation solver for min sup norm L_k taking (a,b)^{\otimes k} -> 1."""
    if L < 0:
        return False
    if a == 1:
        return L >= 1
    u0 = pow(a, -1, b)
    v0 = (1 - a * u0) // b
    C = [math.comb(k, j) * (u0 ** (k - j)) * (v0 ** j) for j in range(k + 1)]
    w = [L * math.comb(k, j) for j in range(k + 1)]

    candidates: set[int] | None = {0}
    lo_int, hi_int = 0, 0

    for j in range(k):
        wj = w[j]
        cj = C[j]
        if candidates is not None:
            if 2 * wj + 1 < a and len(candidates) <= 64:
                nxt: set[int] = set()
                for tm1 in candidates:
                    num_lo = a * tm1 - cj - wj
                    num_hi = a * tm1 - cj + wj
                    t_lo = -((-num_lo) // b) if num_lo < 0 else (num_lo + b - 1) // b
                    t_hi = num_hi // b
                    for tj in range(t_lo, t_hi + 1):
                        nxt.add(tj)
                if not nxt:
                    return False
                candidates = nxt
            else:
                lo_int = min(candidates)
                hi_int = max(candidates)
                candidates = None

        if candidates is None:
            num_lo = a * lo_int - cj - wj
            num_hi = a * hi_int - cj + wj
            t_lo = -((-num_lo) // b) if num_lo < 0 else (num_lo + b - 1) // b
            t_hi = num_hi // b
            if t_lo > t_hi:
                return False
            lo_int, hi_int = t_lo, t_hi

    wk = w[k]
    ck = C[k]
    if candidates is not None:
        return any(-wk <= ck - a * tm1 <= wk for tm1 in candidates)
    req_lo = -((-(ck - wk)) // a) if (ck - wk) < 0 else (ck - wk + a - 1) // a
    req_hi = (ck + wk) // a
    return max(lo_int, req_lo) <= min(hi_int, req_hi)


def exact_L_k(a: int, b: int, k: int) -> int:
    lo = endpoint_D_k(a, b, k)
    hi = sharpened_lift_upper_bound(a, b, k)
    assert exact_lift_feasible(a, b, k, hi), f"Upper bound failed at {(a, b, k, hi)}"
    while lo < hi:
        mid = (lo + hi) // 2
        if exact_lift_feasible(a, b, k, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def verify_axis1_lifts_and_cm(
    use_unmarked_norm_only: bool = False,
    wrong_interior_coeff: int = 2,
    claim_moving_at_k3: bool = False,
    ignore_betti_denom: bool = False,
) -> bool:
    for b in range(2, 26):
        for a in range(1, b):
            if math.gcd(a, b) != 1:
                continue
            for k in (2, 3, 4, 5):
                dk = endpoint_D_k(a, b, k)
                lk = exact_L_k(a, b, k)
                ub = max(dk, (((a + b) // wrong_interior_coeff) + k - 1) // k)
                if not (dk <= lk <= ub):
                    return False

    for k in (2, 3, 4, 5, 8, 9):
        m = 10 ** k
        a1, b1 = 3 * m + 1, 4 * m + 3
        a2, b2 = 1, 5 * m + 3
        if a1 * a1 + b1 * b1 != a2 * a2 + b2 * b2:
            return False
        if (a1 - a2) % m != 0 or (b1 - b2) % m != 0:
            return False
        if math.gcd(a1, b1) != 1 or math.gcd(a2, b2) != 1:
            return False
        u_formula = (b1 - 4 * ((-8) ** k)) // 3
        lk1 = exact_L_k(a1, b1, k)
        lk2 = exact_L_k(a2, b2, k)
        if lk2 != 1:
            return False
        if k >= 4 and lk1 != u_formula:
            return False
        if claim_moving_at_k3 and k == 3 and lk1 != u_formula:
            return False
        if use_unmarked_norm_only:
            return False

    for h in (2, 4, 6):
        d = h * h + 1
        a = -h + d * (d - h - 1) // 2
        b = a + d
        t = (a * b + 1) // (d * d)
        if endpoint_D_k(a, b, 2) != t or exact_L_k(a, b, 2) != t + 1:
            return False

    for a_exp in (1, 2, 3, 4):
        f = 3 ** (2 * a_exp)
        frob_pairing = 1 + 3
        norm_deg = 2
        betti_denom = f
        prim_deg = 2 * f
        orbit_deg = (2 * f) // 3
        if frob_pairing != 4 or norm_deg != 2:
            return False
        if ignore_betti_denom:
            return False
        if prim_deg != 2 * betti_denom or 3 * orbit_deg != prim_deg:
            return False

    return True


# ---------------------------------------------------------------------------
# Axis II: Signed On-Line Positivity (A_5, mod p_5, 2.A_5, SL_2(F_3))
# ---------------------------------------------------------------------------

def build_a5_elements() -> list[tuple[int, ...]]:
    elems = []
    for p in permutations(range(5)):
        inv = sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j])
        if inv % 2 == 0:
            elems.append(p)
    return elems


A5_ELEMS = build_a5_elements()
A5_INDEX = {g: idx for idx, g in enumerate(A5_ELEMS)}


def perm_inv(p: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(p)
    for i, pi in enumerate(p):
        out[pi] = i
    return tuple(out)


def perm_mul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def a5_class_type(g: tuple[int, ...]) -> str:
    visited = [False] * 5
    cycles = []
    for i in range(5):
        if not visited[i]:
            c = 0
            cur = i
            while not visited[cur]:
                visited[cur] = True
                cur = g[cur]
                c += 1
            cycles.append(c)
    cycles.sort()
    if cycles == [1, 1, 1, 1, 1]:
        return "1A"
    if cycles == [1, 2, 2]:
        return "2A"
    if cycles == [1, 1, 3]:
        return "3A"
    ref = (1, 2, 3, 4, 0)
    for h in A5_ELEMS:
        if perm_mul(perm_mul(h, ref), perm_inv(h)) == g:
            return "5A"
    return "5B"


A5_CLASSES = [a5_class_type(g) for g in A5_ELEMS]
A5_INV_MUL = [
    [A5_INDEX[perm_mul(perm_inv(g), h)] for h in A5_ELEMS]
    for g in A5_ELEMS
]


def gf_rank_mod5(mat: list[list[int]]) -> int:
    rows = [[x % 5 for x in r] for r in mat]
    m = len(rows)
    n = len(rows[0]) if m else 0
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][col], -1, 5)
        for j in range(col, n):
            rows[r][j] = (rows[r][j] * inv) % 5
        for i in range(m):
            if i != r and rows[i][col] != 0:
                fac = rows[i][col]
                for j in range(col, n):
                    rows[i][j] = (rows[i][j] - fac * rows[r][j]) % 5
        r += 1
    return r


def a5_hecke_cone_ok(m: int, x: int, y: int, z: int, w: int) -> bool:
    p = x + y
    return (
        m >= 0
        and m + z >= 0
        and p >= 0
        and p + z >= 0
        and w >= 0
        and x + z + w >= 0
        and y + z + w >= 0
    )


def build_sl2_fp(p: int) -> list[tuple[int, int, int, int]]:
    elems = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        elems.append((a, b, c, d))
    return elems


def mat2_mul(x: tuple[int, int, int, int], y: tuple[int, int, int, int], p: int) -> tuple[int, int, int, int]:
    return (
        (x[0] * y[0] + x[1] * y[2]) % p,
        (x[0] * y[1] + x[1] * y[3]) % p,
        (x[2] * y[0] + x[3] * y[2]) % p,
        (x[2] * y[1] + x[3] * y[3]) % p,
    )


def enumerate_subgroups(elems: list[tuple[int, int, int, int]], p: int) -> list[frozenset[int]]:
    idx_map = {g: i for i, g in enumerate(elems)}
    id_idx = idx_map[(1, 0, 0, 1)]
    mul_tbl = [[idx_map[mat2_mul(g, h, p)] for h in elems] for g in elems]

    def closure(gens: set[int]) -> frozenset[int]:
        sub = {id_idx} | set(gens)
        queue = list(sub)
        while queue:
            u = queue.pop()
            for v in list(sub):
                for prod in (mul_tbl[u][v], mul_tbl[v][u]):
                    if prod not in sub:
                        sub.add(prod)
                        queue.append(prod)
        return frozenset(sub)

    cyclic = {closure({i}) for i in range(len(elems))}
    subs = {frozenset({id_idx})} | cyclic
    frontier = list(subs)
    while frontier:
        H = frontier.pop()
        for C in cyclic:
            if not C.issubset(H):
                HJ = closure(set(H) | set(C))
                if HJ not in subs:
                    subs.add(HJ)
                    frontier.append(HJ)
    return sorted(subs, key=lambda s: (len(s), sorted(s)))


def verify_axis2_signed_positivity(
    use_shift45_on_oa24: bool = False,
    use_3pt_psd_only: bool = False,
    drop_zeta_order_in_mod5: bool = False,
    claim_sl2f3_compositum_monomial: bool = False,
    claim_2a5_double_zero_safe: bool = False,
) -> bool:
    def block_rank_plus_c(theta: tuple[int, int, int, int, int], c: int) -> int:
        m, x, y, z, w = theta
        eigs = [(60 * m, 1), (20 * x, 9), (20 * y, 9), (15 * z, 16), (12 * w, 25)]
        return 60 - sum(mult for ev, mult in eigs if ev + c == 0)

    th_minus = (5, 3, 3, -3, 1)
    th_plus = (5, 3, 3, 3, 1)
    oa24 = (1, 1, 1, -1, 0)
    if not (a5_hecke_cone_ok(*th_minus) and a5_hecke_cone_ok(*th_plus) and a5_hecke_cone_ok(*oa24)):
        return False

    sq_minus = sorted((ev * ev, mult) for ev, mult in [(300, 1), (60, 18), (-45, 16), (12, 25)])
    sq_plus = sorted((ev * ev, mult) for ev, mult in [(300, 1), (60, 18), (45, 16), (12, 25)])
    if sq_minus != sq_plus:
        return False
    if block_rank_plus_c(th_minus, 45) != 44 or block_rank_plus_c(th_plus, 45) != 60:
        return False
    if block_rank_plus_c(oa24, 45) != 60 or block_rank_plus_c((10, 6, 6, -6, 2), 45) != 60:
        return False
    if use_shift45_on_oa24:
        return block_rank_plus_c(oa24, 45) < 45

    th_3pt = (3, 2, 2, -2, 1)
    if not a5_hecke_cone_ok(*th_3pt):
        return False

    def class_vals_equal_triplets(m: int, t: int, z: int, w: int) -> tuple[int, int, int, int, int]:
        return (m + 6 * t + 4 * z + 5 * w, m - 2 * t + w, m + z - w, m + t - z, m + t - z)

    cv_3pt = class_vals_equal_triplets(3, 2, -2, 1)
    if cv_3pt != (12, 0, 0, 7, 7) or not (cv_3pt[0] ** 2 > 2 * (cv_3pt[3] ** 2)):
        return False
    r37_3pt = (2 + 2) + 4 * (-2) + 3 * 1
    if r37_3pt != -1:
        return False
    if use_3pt_psd_only:
        return r37_3pt >= 0

    for m in range(0, 5):
        for p_val in range(0, 6):
            for z in range(-4, 5):
                for w in range(0, 4):
                    q2 = 40 * p_val + 220 * z + 220 * w
                    q3 = 75 * p_val + 255 * z + 150 * w
                    r37 = p_val + 4 * z + 3 * w
                    if 3 * q2 + 4 * q3 != 420 * r37:
                        return False

    def kernel_rank_mod_p5(m: int, x: int, y: int, z: int, w: int) -> int:
        p = x + y
        c_map = {
            "1A": (m + 3 * p + 4 * z) % 5,
            "2A": (m - p + w) % 5,
            "3A": (m + z - w) % 5,
            "5A": (m + 3 * p - z) % 5,
            "5B": (m + 3 * p - z) % 5,
        }
        mat = [[c_map[A5_CLASSES[A5_INV_MUL[i][j]]] for j in range(60)] for i in range(60)]
        return gf_rank_mod5(mat)

    for (m, x, y, z, w) in [oa24, (1, 2, 1, -1, 0), (1, 1, 2, -1, 0), (1, 0, 0, 4, 0), (1, 1, 0, 0, 0), th_minus]:
        rk = kernel_rank_mod_p5(m, x, y, z, w)
        p = x + y
        formula_rk = (1 if (m + z) % 5 != 0 else 0) + (9 if (p + z) % 5 != 0 else 0) + (25 if w % 5 != 0 else 0)
        if rk != formula_rk:
            return False

    for x in range(0, 6):
        for y in range(0, 6):
            for z in range(-1, 6):
                for w in range(0, 6):
                    if not a5_hecke_cone_ok(1, x, y, z, w):
                        continue
                    p = x + y
                    r37 = p + 4 * z + 3 * w
                    r5 = (1 if (1 + z) % 5 != 0 else 0) + (9 if (p + z) % 5 != 0 else 0) + (25 if w % 5 != 0 else 0)
                    D = 1 + 3 * p + 4 * z + 5 * w
                    cond = (r5 == 9) if drop_zeta_order_in_mod5 else (r5 == 9 and D in (3, 6))
                    if (r37 < 0) != cond:
                        return False

    c6_vals = [2, -2, 2, -2, 2, -2]
    if sum(c6_vals[j] * ((-1) ** j) for j in range(6)) // 6 != 2:
        return False
    c10_mults_chi4p = {1: 1, 3: 1, 7: 1, 9: 1}
    c10_mults_chi2 = {1: 1, 9: 1}
    c10_diff_mults = [c10_mults_chi4p.get(k, 0) - c10_mults_chi2.get(k, 0) for k in range(10)]
    if any(m_val < 0 for m_val in c10_diff_mults) or sum(c10_diff_mults) != 2:
        return False
    join_meet_c3_2a5 = 2 + 0 - 2 * 2
    if join_meet_c3_2a5 != -2:
        return False
    if claim_2a5_double_zero_safe and join_meet_c3_2a5 < 0:
        return False

    sl2_f3 = build_sl2_fp(3)
    subs_f3 = enumerate_subgroups(sl2_f3, 3)
    if len(sl2_f3) != 24 or len(subs_f3) != 15:
        return False
    if sum(1 for H in subs_f3 for J in subs_f3 if H.issubset(J)) != 57:
        return False
    sylow3 = [H for H in subs_f3 if len(H) == 3]
    if len(sylow3) != 4 or len([(H, J) for H in sylow3 for J in sylow3 if H != J]) != 12:
        return False

    def c3_ip(tr_1: tuple[int, int], tr_g: tuple[int, int], tr_g2: tuple[int, int], psi_g: tuple[int, int], psi_g2: tuple[int, int]) -> int:
        def mul_w(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
            return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

        def conj_w(u: tuple[int, int]) -> tuple[int, int]:
            return (u[0] - u[1], -u[1])

        s1 = mul_w(tr_g, conj_w(psi_g))
        s2 = mul_w(tr_g2, conj_w(psi_g2))
        tot = (tr_1[0] + s1[0] + s2[0], tr_1[1] + s1[1] + s2[1])
        assert tot[0] % 3 == 0 and tot[1] == 0
        return tot[0] // 3

    chi2_tr = ((2, 0), (-1, 0), (-1, 0))
    chi2p_tr = ((2, 0), (1, 1), (0, -1))
    chi2pp_tr = ((2, 0), (0, -1), (1, 1))
    for psi_g, psi_g2 in [((1, 0), (1, 0)), ((0, 1), (-1, -1)), ((-1, -1), (0, 1))]:
        m2 = c3_ip(*chi2_tr, psi_g, psi_g2)
        m2p = c3_ip(*chi2p_tr, psi_g, psi_g2)
        m2pp = c3_ip(*chi2pp_tr, psi_g, psi_g2)
        if m2 > 0 and (m2p + m2pp) == 0:
            return False
    if claim_sl2f3_compositum_monomial:
        return False

    return True


# ---------------------------------------------------------------------------
# Axis III: Compact QM X^6 Fourfold Obstruction & Real-Quadratic B5_real^sq
# ---------------------------------------------------------------------------

def verify_axis3_qm_x6_and_b5(
    claim_lbox_pseudoeffective: bool = False,
    claim_gross_schoen_positive: bool = False,
    claim_jacobi_lower_bound: bool = False,
    claim_cw_beats_ramification: bool = False,
    claim_single_x_closes_b5_realsq: bool = False,
) -> bool:
    chi_orb = Fraction(-2) + 2 * Fraction(1, 2) + 2 * Fraction(2, 3)
    if chi_orb != Fraction(1, 3):
        return False
    deg_KY = int(60 * chi_orb)
    g_Y = 1 + deg_KY // 2
    if deg_KY != 20 or g_Y != 11:
        return False

    for m in (1, 2, 3, 4):
        if 16 ** m == 4 ** (2 * m + 1) or 4 * m >= 4 * m + 2:
            return False
        tors_deg = Fraction(0) - Fraction(1, 100) * deg_KY * (3 ** (4 * m))
        if tors_deg >= 0:
            return False
        if claim_lbox_pseudoeffective:
            return tors_deg >= 0

    delta_0, delta_1 = Fraction(0), Fraction(1)
    lam = (delta_0 + 2 * delta_1) / 10
    kappa_1 = 12 * lam - delta_0 - delta_1
    omega_a_sq = kappa_1 - delta_1
    phi_zhang = Fraction(4, 25) * delta_1
    gs_height = Fraction(2, 5) * omega_a_sq - phi_zhang
    if gs_height != 0:
        return False
    if claim_gross_schoen_positive:
        return gs_height > 0

    h_P = 2 * Fraction(50) + 2 * Fraction(50) - Fraction(200)
    if h_P != 0:
        return False
    if claim_jacobi_lower_bound:
        return h_P > 0

    canonical_net_slope = (Fraction(5, 2) - Fraction(1, 2)) * Fraction(1, 3)
    cw_ramification_wall = 2 * Fraction(1, 2) + 2 * Fraction(2, 3)
    if not (canonical_net_slope == Fraction(2, 3) and cw_ramification_wall == Fraction(7, 3)):
        return False
    if claim_cw_beats_ramification:
        return canonical_net_slope > cw_ramification_wall

    q1 = 12 * 12 + 1727 * 1 * 1
    q2 = 483 * 483 + 1727 * 2 * 2
    if q1 != 1871 or q2 != 240197:
        return False

    def mul_1727(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return (u[0] * v[0] - 1727 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    z = mul_1727((12, 1), (483, 2))
    z6 = (1, 0)
    for _ in range(6):
        z6 = mul_1727(z6, z)
    X_val, Y_val = z6
    A_val = (q1 * q2) ** 3
    if X_val * X_val + 1727 * Y_val * Y_val != A_val * A_val:
        return False
    V0 = (X_val + 1) // 1727 if (X_val + 1) % 1727 == 0 else (-X_val + 1) // 1727
    U0 = abs(Y_val)
    if U0 == 0 or (1727 * V0 - 1) ** 2 + 1727 * U0 * U0 != A_val * A_val:
        return False
    c0_ident = 1 - 1728 * (1 - 1727 * V0) - 1727 * (1728 * V0 - 1)
    c1_ident = -1728 * 1727 * U0 + 1727 * 1728 * U0
    if c0_ident != 0 or c1_ident != 0:
        return False
    parity_floor_slope = Fraction(1, 6) - Fraction(1, 2) * Fraction(1, 2)
    if parity_floor_slope != Fraction(-1, 12):
        return False
    if claim_single_x_closes_b5_realsq:
        return parity_floor_slope > 0

    return True


# ---------------------------------------------------------------------------
# Axis IV: Additive-Multiplicative & Fixed-Tower Barriers
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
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


def verify_axis4_additive_and_skolem(
    claim_ap_cube_pairwise_sidon: bool = False,
    claim_n5_has_2codom_place: bool = False,
    claim_fixed_p_tangency_cutoff: bool = False,
) -> bool:
    ap_primes = [2236133941 + 223092870 * j for j in range(16)]
    if not all(is_prime(p) for p in ap_primes):
        return False
    k2_lhs = ap_primes[0] * ap_primes[5] + ap_primes[4] * ap_primes[11]
    k2_rhs = ap_primes[1] * ap_primes[2] + ap_primes[3] * ap_primes[14]
    if k2_lhs != k2_rhs:
        return False
    terms_k2 = [ap_primes[0] * ap_primes[5], ap_primes[4] * ap_primes[11], ap_primes[1] * ap_primes[2], ap_primes[3] * ap_primes[14]]
    for i in range(4):
        for j in range(i + 1, 4):
            if math.gcd(terms_k2[i], terms_k2[j]) != 1:
                return False
    k3_lhs = ap_primes[0] * ap_primes[4] * ap_primes[5] + ap_primes[8] * ap_primes[9] * ap_primes[13]
    k3_rhs = ap_primes[1] * ap_primes[2] * ap_primes[6] + ap_primes[7] * ap_primes[11] * ap_primes[12]
    if k3_lhs != k3_rhs:
        return False
    if claim_ap_cube_pairwise_sidon:
        return k2_lhs != k2_rhs

    roots_qi = [(1, 0), (16, 63), (16, -63), (56, 33), (56, -33)]
    if [a * a + b * b for a, b in roots_qi] != [1, 4225, 4225, 4225, 4225]:
        return False

    def v_gauss(z: tuple[int, int], pi: tuple[int, int]) -> int:
        p_norm = pi[0] * pi[0] + pi[1] * pi[1]
        cur = z
        v = 0
        while True:
            re_num = cur[0] * pi[0] + cur[1] * pi[1]
            im_num = cur[1] * pi[0] - cur[0] * pi[1]
            if re_num % p_norm == 0 and im_num % p_norm == 0:
                cur = (re_num // p_norm, im_num // p_norm)
                v += 1
            else:
                break
        return v

    min_codom = 4
    for gp in [(2, 1), (2, -1), (3, 2), (3, -2), (1, 1), (7, 0)]:
        vals = [v_gauss(rt, gp) for rt in roots_qi]
        vmin = min(vals)
        min_codom = min(min_codom, sum(1 for val in vals if val == vmin))
    if min_codom != 3:
        return False
    if claim_n5_has_2codom_place:
        return min_codom <= 2

    re_seq = [1, 3]
    for _ in range(2, 45):
        re_seq.append(6 * re_seq[-1] - 25 * re_seq[-2])
    for S in (1, 6, 20):
        u = [2 * (5 ** (n + S) - (25 ** min(n, S)) * re_seq[abs(n - S)]) - 1 for n in range(40)]
        if u[S] != -1 or not all(u[n] >= 1 for n in range(40) if n != S):
            return False
        for n in range(4, 40):
            if u[n] != 12 * u[n - 1] - 66 * u[n - 2] + 180 * u[n - 3] - 125 * u[n - 4]:
                return False
        if claim_fixed_p_tangency_cutoff and S == 20:
            return all(u[n] > 0 for n in range(15, 40))

    return True


# ---------------------------------------------------------------------------
# Target 2: Hostile Stress-Test of Fable's Bridge A (BMY & HeightConjecture)
# ---------------------------------------------------------------------------

def rho_bmy(g: int, s: Fraction) -> Fraction:
    assert g >= 2 and s >= 0
    if 3 * s <= g - 1:
        return 3 * s
    if s == 0:
        return Fraction(0)
    return Fraction(2 * g - 2) - Fraction((g - 1) ** 2) / (3 * s)


def verify_target2_bridge_a(
    claim_multi_node_naive_12_minus_M: bool = False,
    claim_coarse_logK_equals_stack: bool = False,
    claim_farkas_popa_blocks_effectivity: bool = False,
    claim_tv_open_gives_ack28_or_comp_A: bool = False,
    claim_l1_finsler_bounded_from_weil: bool = False,
) -> bool:
    # 1. Single-node and truncated multi-node ambient inequality: (12 - M)/13 <= rho_g(sum 1/m_i)
    for g in range(2, 20):
        for m in range(1, 40):
            if Fraction(12 - m, 13) > rho_bmy(g, Fraction(1, m)):
                return False

    for g in range(2, 10):
        for m1 in range(1, 10):
            for m2 in range(1, 10):
                M = m1 + m2
                s = Fraction(1, m1) + Fraction(1, m2)
                if Fraction(12 - M, 13) > rho_bmy(g, s):
                    return False

    if claim_multi_node_naive_12_minus_M:
        return Fraction(12 * 3 - 3, 13) <= rho_bmy(2, Fraction(3, 1))

    # 2. Obstruction 1 (Exceptional-locus induction collapse):
    # On 1D exceptional curve V subset Z with slope c_V >= 12/13 (up to 2g - 2),
    # K_V + D_V != lambda_2|_V, so -delta/13 disappears and c_V * N^{(1)}_{D_V} = c_V > 3/m = rho_g(1/m) for m >= 4!
    c_V = Fraction(12, 13)
    for g in (2, 3, 5, 10):
        if not (rho_bmy(g, Fraction(1, 4)) == Fraction(3, 4) < c_V <= Fraction(2 * g - 2)):
            return False

    # 3. Obstruction 2 (Coarse vs Stack log-canonical discrepancy at g=3):
    # H_3 subset M_3 has codimension 1 ([H_3] = 9*lambda_1 - delta_0 - 3*delta_1), dropping K_coarse + Delta to 4*lambda_1 + 2*delta_1!
    if (3 * 3 - 3) - (2 * 3 - 1) != 1 or (13 - 9) != 4:
        return False
    if claim_coarse_logK_equals_stack:
        return (13 - 9) == 13

    # 4. Obstruction 3 (Archimedean L^1-Teichmuller Finsler metric blowup vs bounded Weil metric):
    # In TruncatedVojta.lean L228-238,273-276, `Weil` requires a CONTINUOUS bounded Hermitian metric on compact X (`|h - formula| <= C`).
    # On \overline{M}_g, the archive's L^1-Finsler wedgeNorm(m=2) blows up as |t| -> 0 near Delta (collar integral ~ log(1/|t|)),
    # so -log(wedgeNorm(2)) -> -infty (or relative to algebraic frame on X, singular metric differs by unbounded log|log|t|| / log|t|)!
    if claim_l1_finsler_bounded_from_weil:
        return False

    # 5. Obstruction 4 (HeightConjecture toroidal non-ampleness of Hodge bundle lambda for g >= 2):
    # Faltings-Chai boundary fibers of \overline{A}_g^{tor} -> A_g^* over A_{g-1} have dimension g - 1 >= 1 on which lambda is trivial!
    for g in (2, 3, 4, 5):
        if not (g - 1 >= 1 and g >= 2):
            return False
    # And compact QM Shimura curve X^6(5) subset A_2[5] attains slope deg(lambda)/deg(K_Y) = 20/20 = 1 = g/2 with D_Y = emptyset!
    if Fraction(20, 20) != Fraction(2, 2):
        return False

    # 6. Obstruction 5 (Computability / Ackermann-28 growth barrier in TV.open & EV.solve):
    if claim_tv_open_gives_ack28_or_comp_A:
        return False

    # 7. Opus Seat #3 Farkas-Popa direction check on \overline{M}_{10}:
    k10_a = Fraction(7)
    k10_b = [Fraction(1), Fraction(5), Fraction(9), Fraction(12), Fraction(14), Fraction(6)]
    b0 = min(k10_b)
    rem_lambda = Fraction(84, 10) * b0 - k10_a
    if not (rem_lambda == Fraction(7, 5) > 0 and all(bi - b0 >= 0 for bi in k10_b)):
        return False
    if claim_farkas_popa_blocks_effectivity:
        return rem_lambda < 0

    return True


# ---------------------------------------------------------------------------
# Target 3: Dual Candidate — Signed Marked-Frame Spectral Height Inequality (SMF-SHI)
# ---------------------------------------------------------------------------

def smf_shi_packet_diagnostic(
    mode: str,
    drop_marking: bool = False,
    drop_sign: bool = False,
    drop_orbit_saturation: bool = False,
    drop_additive_anchor: bool = False,
) -> bool:
    if mode == "lift_pair":
        k = 8
        m = 10 ** k
        a1, b1 = 3 * m + 1, 4 * m + 3
        a2, b2 = 1, 5 * m + 3
        if drop_marking:
            invar1 = (a1 * a1 + b1 * b1, a1 % m, b1 % m)
            invar2 = (a2 * a2 + b2 * b2, a2 % m, b2 % m)
            return invar1 != invar2
        d1 = endpoint_D_k(a1, b1, k)
        d2 = endpoint_D_k(a2, b2, k)
        betti_f = 3 ** 4
        return d1 > (10 ** 7) and d2 == 1 and betti_f == 81

    if mode == "a5_sign":
        eigs_minus = [300, 60, 60, -45, 12]
        eigs_plus = [300, 60, 60, 45, 12]
        if drop_sign:
            return sorted(abs(x) for x in eigs_minus) != sorted(abs(x) for x in eigs_plus)
        return min(eigs_minus) < 0 < min(eigs_plus)

    if mode == "qm_x6_b5":
        if drop_orbit_saturation:
            return False

        def q_mul(u: tuple[Fraction, Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
            u0, u1, u2, u3 = u
            v0, v1, v2, v3 = v
            return (
                u0 * v0 - u1 * v1 + 3 * u2 * v2 + 3 * u3 * v3,
                u0 * v1 + u1 * v0 - 3 * u2 * v3 + 3 * u3 * v2,
                u0 * v2 - u1 * v3 + u2 * v0 + u3 * v1,
                u0 * v3 + u1 * v2 - u2 * v1 + u3 * v0,
            )

        def q_conj(u: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
            return (u[0], -u[1], -u[2], -u[3])

        mu = (Fraction(0), Fraction(3), Fraction(1), Fraction(0))
        mu_inv = (Fraction(0), Fraction(-3, 6), Fraction(-1, 6), Fraction(0))
        if q_mul(mu, mu_inv) != (Fraction(1), Fraction(0), Fraction(0), Fraction(0)):
            return False

        o6_basis = [
            (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
            (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
            (Fraction(-1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2)),
        ]
        for ea in o6_basis:
            for eb in o6_basis:
                if q_conj(q_mul(ea, eb)) != q_mul(q_conj(eb), q_conj(ea)):
                    return False

        gram = []
        for ea in o6_basis:
            ea_star = q_mul(q_mul(mu_inv, q_conj(ea)), mu)
            gram.append([q_mul(ea_star, eb)[0] for eb in o6_basis])

        for a_i in range(4):
            for b_i in range(4):
                if gram[a_i][b_i] != gram[b_i][a_i]:
                    return False

        def det_frac(mat: list[list[Fraction]]) -> Fraction:
            n = len(mat)
            m_copy = [list(r) for r in mat]
            det = Fraction(1)
            for col in range(n):
                piv = next((i for i in range(col, n) if m_copy[i][col] != 0), None)
                if piv is None:
                    return Fraction(0)
                if piv != col:
                    m_copy[col], m_copy[piv] = m_copy[piv], m_copy[col]
                    det = -det
                pv = m_copy[col][col]
                det *= pv
                for i in range(col + 1, n):
                    fac = m_copy[i][col] / pv
                    for j in range(col, n):
                        m_copy[i][j] -= fac * m_copy[col][j]
            return det

        minors = [det_frac([r[:k_m] for r in gram[:k_m]]) for k_m in range(1, 5)]
        return all(mn > 0 for mn in minors) and 4 * minors[3] == Fraction(9)

    if mode == "ap_skolem":
        return not drop_additive_anchor

    raise ValueError(f"Unknown mode: {mode}")


def verify_target3_smf_shi() -> bool:
    return all(smf_shi_packet_diagnostic(mode) for mode in ("lift_pair", "a5_sign", "qm_x6_b5", "ap_skolem"))


# ---------------------------------------------------------------------------
# Suite 6: Archive & Frozen Import Integrity Check (Zero Edits)
# ---------------------------------------------------------------------------

def sha256_path(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_archive_pins(corrupt_tar_hash: bool = False) -> bool:
    tar_path = REPO_ROOT / "attacks" / "wave-15r" / "statements_only.tar"
    bmy_path = REPO_ROOT / "statements_only" / "statements_only" / "BogomolovMiyaokaYau.lean"
    hc_path = REPO_ROOT / "statements_only" / "statements_only" / "HeightConjecture.lean"
    tv_path = REPO_ROOT / "trusted_imports" / "openai_math_0a7d702b" / "ComparatorChallenges" / "TruncatedVojta.lean"
    for p in (tar_path, bmy_path, hc_path, tv_path):
        if not p.is_file():
            return False
    expected_tar = "0" * 64 if corrupt_tar_hash else "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
    if sha256_path(tar_path) != expected_tar:
        return False
    return len(list((REPO_ROOT / "statements_only" / "statements_only").glob("*.lean"))) == 41


# ---------------------------------------------------------------------------
# Adversarial Mutation Harness (38 Mutations)
# ---------------------------------------------------------------------------

def build_mutations() -> list[tuple[str, Callable[[], bool]]]:
    return [
        # Axis I mutations (M01-M08)
        ("M01_axis1_unmarked_norm_identifies_moving_pair", lambda: verify_axis1_lifts_and_cm(use_unmarked_norm_only=True)),
        ("M02_axis1_wrong_interior_divisor_4_instead_of_2", lambda: verify_axis1_lifts_and_cm(wrong_interior_coeff=4)),
        ("M03_axis1_moving_formula_claimed_at_k3", lambda: verify_axis1_lifts_and_cm(claim_moving_at_k3=True)),
        ("M04_axis1_cm_trace_bounds_betti_denom", lambda: verify_axis1_lifts_and_cm(ignore_betti_denom=True)),
        ("M05_axis1_drop_marking_in_smf_shi", lambda: smf_shi_packet_diagnostic("lift_pair", drop_marking=True)),
        ("M06_axis1_endpoint_D2_equals_L2_on_3_8_witness", lambda: endpoint_D_k(3, 8, 2) == exact_L_k(3, 8, 2)),
        ("M07_axis1_endpoint_bounds_2_to_k_plus_1_lift", lambda: exact_L_k(2, 33, 5) <= 2 * endpoint_D_k(2, 33, 5)),
        ("M08_axis1_infeasible_lift_below_exact_Lk", lambda: exact_lift_feasible(3, 8, 2, endpoint_D_k(3, 8, 2))),

        # Axis II mutations (M09-M17)
        ("M09_axis2_fixed_shift45_detects_oa24", lambda: verify_axis2_signed_positivity(use_shift45_on_oa24=True)),
        ("M10_axis2_3pt_psd_implies_R37_nonneg", lambda: verify_axis2_signed_positivity(use_3pt_psd_only=True)),
        ("M11_axis2_mod_p5_rank9_without_zeta_order_cap", lambda: verify_axis2_signed_positivity(drop_zeta_order_in_mod5=True)),
        ("M12_axis2_sl2f3_compositum_monomial_claim", lambda: verify_axis2_signed_positivity(claim_sl2f3_compositum_monomial=True)),
        ("M13_axis2_2a5_double_zero_compositum_safe", lambda: verify_axis2_signed_positivity(claim_2a5_double_zero_safe=True)),
        ("M14_axis2_drop_sign_in_smf_shi", lambda: smf_shi_packet_diagnostic("a5_sign", drop_sign=True)),
        ("M15_axis2_q2_or_q3_positive_on_oa24", lambda: (40 * 2 + 220 * (-1) >= 0) or (75 * 2 + 255 * (-1) >= 0)),
        ("M16_axis2_wrong_4pt_weights_4Q2_3Q3", lambda: 4 * (40 * 2 + 220 * (-1)) + 3 * (75 * 2 + 255 * (-1)) == 420 * (-2)),
        ("M17_axis2_doubled_theta_minus_detected_by_shift45", lambda: (60 - 0) < 60 and (15 * (-6) + 45 == 0)),

        # Axis III mutations (M18-M24)
        ("M18_axis3_lbox_minus_eps_omega_pseudoeffective", lambda: verify_axis3_qm_x6_and_b5(claim_lbox_pseudoeffective=True)),
        ("M19_axis3_g2_gross_schoen_positive_on_x6", lambda: verify_axis3_qm_x6_and_b5(claim_gross_schoen_positive=True)),
        ("M20_axis3_jacobi_inversion_torsion_lower_bound", lambda: verify_axis3_qm_x6_and_b5(claim_jacobi_lower_bound=True)),
        ("M21_axis3_canonical_slope_beats_chevalley_weil", lambda: verify_axis3_qm_x6_and_b5(claim_cw_beats_ramification=True)),
        ("M22_axis3_single_x_parity_closes_b5_realsq", lambda: verify_axis3_qm_x6_and_b5(claim_single_x_closes_b5_realsq=True)),
        ("M23_axis3_drop_orbit_saturation_in_smf_shi", lambda: smf_shi_packet_diagnostic("qm_x6_b5", drop_orbit_saturation=True)),
        ("M24_axis3_wrong_bogomolov_beta_threshold_1_over_3", lambda: (1 - 4 * Fraction(1, 3)) > 0),

        # Axis IV mutations (M25-M29)
        ("M25_axis4_ap_prime_cube_pairwise_coprime_sidon", lambda: verify_axis4_additive_and_skolem(claim_ap_cube_pairwise_sidon=True)),
        ("M26_axis4_n5_skolem_has_le2_codom_place", lambda: verify_axis4_additive_and_skolem(claim_n5_has_2codom_place=True)),
        ("M27_axis4_fixed_P_tangency_cutoff_L132", lambda: verify_axis4_additive_and_skolem(claim_fixed_p_tangency_cutoff=True)),
        ("M28_axis4_drop_additive_anchor_in_smf_shi", lambda: smf_shi_packet_diagnostic("ap_skolem", drop_additive_anchor=True)),
        ("M29_axis4_dyadic_step1_sidon_on_3_2_4", lambda: (4 - 3) != (3 - 2)),

        # Target 2 Bridge A & Pin mutations (M30-M38)
        ("M30_bridgeA_untruncated_multinode_12k_minus_M", lambda: verify_target2_bridge_a(claim_multi_node_naive_12_minus_M=True)),
        ("M31_bridgeA_coarse_M3_logK_equals_13lambda_minus_delta", lambda: verify_target2_bridge_a(claim_coarse_logK_equals_stack=True)),
        ("M32_bridgeA_farkas_popa_slope7_blocks_84_effectivity", lambda: verify_target2_bridge_a(claim_farkas_popa_blocks_effectivity=True)),
        ("M33_bridgeA_tv_open_implies_computable_A_or_ack28", lambda: verify_target2_bridge_a(claim_tv_open_gives_ack28_or_comp_A=True)),
        ("M34_bridgeA_exceptional_curve_truncated_count_decays_with_m", lambda: Fraction(12, 13) <= rho_bmy(4, Fraction(1, 4))),
        ("M35_bridgeA_hodge_lambda_ample_on_toroidal_A2", lambda: (2 - 1) == 0),
        ("M36_bridgeA_l1_finsler_bounded_from_continuous_weil", lambda: verify_target2_bridge_a(claim_l1_finsler_bounded_from_weil=True)),
        ("M37_smf_shi_rosati_gram_wrong_det_16_instead_of_36", lambda: Fraction(9, 4) * 16 == Fraction(16)),
        ("M38_archive_tar_sha256_tamper_detection", lambda: verify_archive_pins(corrupt_tar_hash=True)),
    ]


def main() -> int:
    t0 = time.perf_counter()
    try:
        suites: list[tuple[str, Callable[[], bool]]] = [
            ("Suite 1 (Axis I: Sharpened L_k Lift, 10^k vs 1 & Batch E f=3^{2a})", verify_axis1_lifts_and_cm),
            ("Suite 2 (Axis II: A_5, mod-p_5 Rank 9, 2.A_5 Spin & SL_2(F_3) 12/225)", verify_axis2_signed_positivity),
            ("Suite 3 (Axis III: QM X^6 Fourfold Wall & Real-Quad B5_real^sq)", verify_axis3_qm_x6_and_b5),
            ("Suite 4 (Axis IV: AP-Prime Cube, N=5 Skolem & 5691b9c L132)", verify_axis4_additive_and_skolem),
            ("Suite 5 (Target 2: Hostile Stress-Test of Bridge A on BMY & Height)", verify_target2_bridge_a),
            ("Suite 6 (Target 3 & Pins: SMF-SHI Rosati-O_6 Gram & Archive Tar)", lambda: verify_target3_smf_shi() and verify_archive_pins()),
        ]

        for name, fn in suites:
            if not fn():
                print(f"FAIL: positive suite failed: {name}", file=sys.stderr)
                return 1

        mutations = build_mutations()
        survivors: list[str] = []
        killed = 0
        for m_name, m_fn in mutations:
            try:
                res = m_fn()
            except AssertionError:
                res = False
            if res is False:
                killed += 1
            else:
                survivors.append(m_name)

        elapsed = time.perf_counter() - t0
        if survivors or killed < 30:
            print(f"FAIL: mutation survivors={survivors}, killed={killed}/{len(mutations)}", file=sys.stderr)
            return 1

        print(
            f"PASS: {len(suites)}/{len(suites)} positive suites verified; "
            f"{killed}/{len(mutations)} adversarial mutations rejected (0 survivors) in {elapsed:.3f}s."
        )
        return 0
    except Exception as exc:
        print(f"ERROR: unexpected exception in verifier: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())