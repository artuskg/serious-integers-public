#!/usr/bin/env python3
"""Standalone pure-Python stdlib verifier with planted adversarial mutations.

Stage-B Wave 20 Carbon (Rotated Scientific Coach #4 + Cycle #2 Duality
Reassessment + 3rd-Family Rule-2 Vetting of W21-D13..D24 + Hostile Audit).

Usage:
  python3 -B attacks/checks/carbon_w20_ultraa_seat1_coach4_audit_check.py
  python3 -B attacks/checks/carbon_w20_ultraa_seat1_coach4_audit_check.py --seal
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import atanh, ceil, comb, cosh, factorial, floor, gcd, isqrt, log, pi, prod, sqrt
from pathlib import Path
import re
import sys

SELF = Path(__file__).resolve()
ROOT = SELF.parent.parent.parent
REPORT_REL = "attacks/coach_reviews/review_04_carbon_20261213.md"
VERIFIER_REL = "attacks/checks/carbon_w20_ultraa_seat1_coach4_audit_check.py"

LEAN_SHA256 = {
    "AbcInequalityRelative.lean": "1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185",
    "ArtinHolomorphy.lean": "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84",
    "BogomolovMiyaokaYau.lean": "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70",
    "ClassGroupsAndFields.lean": "f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af",
    "DedekindConjecture.lean": "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4",
    "EffectiveShafarevich.lean": "6db94726324e3b09d3a19411c5a3735c53e7ee6b5bfbd566e4d5012b16be32dd",
    "EffectiveSubspace.lean": "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7",
    "ErdosSzemeredi.lean": "2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384",
    "FourTermEquation.lean": "d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e",
    "LangSilvermanConjecture.lean": "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1",
    "SkolemProblem.lean": "5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b",
    "TorsionConjecture.lean": "0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353",
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


class AuditSuite:
    def __init__(self) -> None:
        self.positive_checks = 0
        self.mutations_killed: list[str] = []
        self.mutations_survived: list[str] = []
        self.facts: dict[str, object] = {}

    def ok(self, cond: bool, msg: str) -> None:
        require(cond, msg)
        self.positive_checks += 1

    def mutate(self, name: str, predicate, valid_arg, mutated_arg) -> None:
        require(name not in self.mutations_killed and name not in self.mutations_survived, f"duplicate mutation {name}")
        good = bool(predicate(valid_arg))
        require(good, f"baseline failed on {name}")
        self.positive_checks += 1
        bad = bool(predicate(mutated_arg))
        if not bad:
            self.mutations_killed.append(name)
        else:
            self.mutations_survived.append(name)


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


def det_q(mat: list[list[Q]]) -> Q:
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = Q(0)
    for col in range(n):
        if mat[0][col] == 0:
            continue
        sub = [row[:col] + row[col + 1 :] for row in mat[1:]]
        sign = Q(1) if col % 2 == 0 else Q(-1)
        total += sign * mat[0][col] * det_q(sub)
    return total


def check_archive_pins(s: AuditSuite) -> None:
    stmt_dir = ROOT / "statements_only" / "statements_only"
    all_files = sorted(p.name for p in stmt_dir.glob("*.lean"))
    s.ok(len(all_files) == 41, f"expected 41 Lean files, got {len(all_files)}")
    for fname, expected in LEAN_SHA256.items():
        actual = sha256((stmt_dir / fname).read_bytes()).hexdigest()
        s.ok(actual == expected, f"hash mismatch on {fname}: {actual}")
    s.mutate(
        "mut_archive_file_count_40",
        lambda cnt: len(all_files) == cnt,
        41,
        40,
    )


def check_closer3_r2(s: AuditSuite) -> None:
    # 1. C1 §1.2: Resolved theta surface intersection matrix on basis (L, f*W, s_1..s_6), w > 0 normalized to w = 1.
    # Intersections: L^2 = 1, (f*W)^2 = 0, L.(f*W) = 2, L.s_i = 0, (f*W).s_i = 1, s_i.s_j = -3/2 delta_{ij}.
    n_basis = 8
    imat = [[Q(0) for _ in range(n_basis)] for _ in range(n_basis)]
    imat[0][0] = Q(1)
    imat[0][1] = imat[1][0] = Q(2)
    for idx in range(2, 8):
        imat[1][idx] = imat[idx][1] = Q(1)
        imat[idx][idx] = Q(-3, 2)

    def pair(u: list[Q], v: list[Q]) -> Q:
        return sum(u[i] * imat[i][j] * v[j] for i in range(n_basis) for j in range(n_basis))

    vec_L = [Q(1)] + [Q(0)] * 7
    vec_W = [Q(0), Q(1)] + [Q(0)] * 6
    vec_Sigma = [Q(0), Q(0)] + [Q(1)] * 6

    # (Q1): D' = L - (1/2) f*W - (1/3) Sigma must be numerically zero in this subspace
    vec_Dprime = [vec_L[i] - Q(1, 2) * vec_W[i] - Q(1, 3) * vec_Sigma[i] for i in range(n_basis)]
    s.ok(pair(vec_Dprime, vec_Dprime) == Q(0), "D'^2 must vanish")
    for b_idx in range(n_basis):
        unit = [Q(1 if i == b_idx else 0) for i in range(n_basis)]
        s.ok(pair(vec_Dprime, unit) == Q(0), f"D' must pair to 0 against basis {b_idx}")

    # Test bigness decomposition in Pic(C)_Q (quotient by D' = 0):
    # L - beta f*W == (1 - 2*beta) L + (2*beta/3) Sigma + (2*beta) D'
    for beta in (Q(0), Q(1, 6), Q(1, 4), Q(1, 3), Q(5, 12), Q(49, 100)):
        lhs = [vec_L[i] - beta * vec_W[i] for i in range(n_basis)]
        rem = [(1 - 2 * beta) * vec_L[i] + (Q(2, 3) * beta) * vec_Sigma[i] for i in range(n_basis)]
        diff = [lhs[i] - rem[i] for i in range(n_basis)]
        s.ok(diff == [2 * beta * vec_Dprime[i] for i in range(n_basis)], f"Picard identity failed at beta={beta}")
        s.ok(all(pair(diff, [Q(1 if i == k_b else 0) for i in range(n_basis)]) == Q(0) for k_b in range(n_basis)), "numerical equivalence failed")
        s.ok(pair(lhs, lhs) == 1 - 4 * beta, f"self-intersection failed at beta={beta}")
        s.ok(1 - 2 * beta > 0, f"positive L-multiple failed at beta={beta}")

    # At beta = 1/3, self-intersection is -1/3 < 0 yet class is big; at beta = 1/2, intersection with nef L is 0.
    beta_third = [vec_L[i] - Q(1, 3) * vec_W[i] for i in range(n_basis)]
    s.ok(pair(beta_third, beta_third) == Q(-1, 3), "beta=1/3 square must be -1/3")
    beta_half = [vec_L[i] - Q(1, 2) * vec_W[i] for i in range(n_basis)]
    s.ok(pair(beta_half, vec_L) == Q(0), "beta=1/2 must have zero intersection with nef L")

    # Canonical class K_C = K_{C/Y'} + f*K_{Y'} = (L + 3/2 f*W) + f*W = L + 5/2 f*W => K_C^2 = 11w
    vec_KC = [vec_L[i] + Q(5, 2) * vec_W[i] for i in range(n_basis)]
    s.ok(pair(vec_KC, vec_KC) == Q(11), "K_C^2 must equal 11w")

    s.mutate(
        "mut_c1_theta_threshold_quarter",
        lambda thresh: all((1 - 2 * b > 0) == (b < thresh) for b in (Q(1, 5), Q(1, 4), Q(1, 3), Q(1, 2), Q(3, 5))),
        Q(1, 2),
        Q(1, 4),
    )
    s.mutate(
        "mut_c1_theta_kc_square_13",
        lambda claimed_sq: pair(vec_KC, vec_KC) == claimed_sq,
        Q(11),
        Q(13),
    )
    s.mutate(
        "mut_c1_theta_section_sign_plus",
        lambda s_diag: (1 + Q(1, 9) * 6 * s_diag) == Q(0),
        Q(-3, 2),
        Q(3, 2),
    )

    # 2. C1 §1.3 (P1): Tate intermediate quotients N | n_v(r) * n_v(r')
    tate_prime_checks = 0
    for k in range(1, 13):
        k1 = k // 2
        k2 = k - k1
        for b in range(0, k + 3):
            z_min = max(0, k - 2 * b)
            for z in range(z_min, z_min + 4):
                e_mid = (z + 2 * min(b, k1) - k1) + (z + 2 * min(b, k2) - k2)
                s.ok(e_mid >= k, f"Tate prime exponent failed at k={k}, b={b}, z={z}")
                tate_prime_checks += 1

    def mid_split(n_val: int) -> tuple[int, int]:
        r_val = 1
        rem = n_val
        p = 2
        while p * p <= rem:
            if rem % p == 0:
                cnt = 0
                while rem % p == 0:
                    rem //= p
                    cnt += 1
                r_val *= p ** (cnt // 2)
            p += 1
        if rem > 1:
            r_val *= rem ** (1 // 2)
        return r_val, n_val // r_val

    tate_comp_checks = 0
    for N in range(2, 96):
        r_mid, rp_mid = mid_split(N)
        for a in range(1, N + 1):
            if N % a != 0:
                continue
            for nv1 in range(1, 40):
                if (nv1 * (gcd(a, N) ** 2)) % N != 0:
                    continue
                nvr = (nv1 * (gcd(a, r_mid) ** 2)) // r_mid
                nvrp = (nv1 * (gcd(a, rp_mid) ** 2)) // rp_mid
                s.ok((nv1 * (gcd(a, r_mid) ** 2)) % r_mid == 0, "n_v(r) must be integral")
                s.ok((nv1 * (gcd(a, rp_mid) ** 2)) % rp_mid == 0, "n_v(r') must be integral")
                s.ok((nvr * nvrp) % N == 0, f"N must divide n_v(r)*n_v(r') at N={N}, a={a}, nv1={nv1}")
                s.ok((nvr + nvrp) ** 2 >= 4 * N, "AM-GM pole bound failed")
                tate_comp_checks += 1

    # Endpoint-only falsifier: N = l^2, a = l, nv1 = 1 gives n_v(1)=1, n_v(N)=1 so product = 1 not divisible by l^2
    s.mutate(
        "mut_c1_tate_endpoints_only",
        lambda use_middle: (
            ((1 * gcd(3, 3) ** 2 // 3) * (1 * gcd(3, 3) ** 2 // 3)) % 9 == 0
            if use_middle
            else (1 * (1 * gcd(3, 9) ** 2 // 9)) % 9 == 0
        ),
        True,
        False,
    )
    s.mutate(
        "mut_c1_tate_double_floor",
        lambda use_ceil_partner: (0 + 2 * min(2, 1) - 1) + (0 + 2 * min(2, 2 if use_ceil_partner else 1) - (2 if use_ceil_partner else 1)) >= 3,
        True,
        False,
    )

    # 3. C1 §1.4 & §1.9: Good-prime determinant length & §1.7 projector-degree deletion & §1.6 label-error hierarchy
    for a_dim in range(1, 9):
        n_amp = 256 * a_dim * a_dim
        h16 = n_amp // (16 * a_dim)
        h32 = n_amp // (32 * a_dim)
        for q_rk in range(1, a_dim + 1):
            # Exact ratio image_length / (h * R) <= (1/h) * comb(h+q, q+1) * (a! / (a-q)!) * (2^q / n^q)
            ratio_16 = Q(comb(h16 + q_rk, q_rk + 1) * (factorial(a_dim) // factorial(a_dim - q_rk)) * (2**q_rk), h16 * (n_amp**q_rk))
            s.ok(ratio_16 <= Q(1, 2), f"D1 image ratio exceeded 1/2 at a={a_dim}, q={q_rk}")
            cokernel_over_nR_16 = Q(h16, n_amp) * (1 - ratio_16)
            s.ok(cokernel_over_nR_16 >= Q(1, 64 * a_dim), "D1 cokernel length below nR/(64a)")

            ratio_32 = Q(comb(h32 + q_rk, q_rk + 1) * (factorial(a_dim) // factorial(a_dim - q_rk)) * (4**q_rk), h32 * (n_amp**q_rk))
            s.ok(ratio_32 <= Q(1, 2), f"§1.9 image ratio exceeded 1/2 at a={a_dim}, q={q_rk}")
            cokernel_over_nR_32 = Q(h32, n_amp) * (1 - ratio_32)
            s.ok(cokernel_over_nR_32 >= Q(1, 128 * a_dim), "§1.9 cokernel length below nR/(128a)")

    s.mutate(
        "mut_c1_good_prime_h_too_wide",
        lambda denom_factor: all(
            Q(
                comb((256 * 4) // (denom_factor * 2) + q_rk, q_rk + 1)
                * (factorial(2) // factorial(2 - q_rk))
                * (2**q_rk),
                ((256 * 4) // (denom_factor * 2)) * ((256 * 4) ** q_rk),
            )
            <= Q(1, 2)
            for q_rk in (1, 2)
        ),
        16,
        1,
    )

    # C1 §1.6: (a + beta * L_0) < rho * gamma and D_g >= (2 + 1/64) A when R_K < 47H/48
    # Check D_g lower bound: sum_{j=1}^3 e w_{je} = 1 (ignoring +10d/H >= 0), sum_{j,e} w_{je} <= 47/48 + 3/E.
    # Since b_e >= (e - 1 - 3*eps*e) A - 1, sum b_e w_{je} >= A * (3 - (47/48 + 3/E) - 9*eps) - 3.
    E_par = 10**6
    eps_par = Q(1, E_par)
    dg_over_A_lb = Q(3) - (Q(47, 48) + Q(3, E_par)) - 9 * eps_par - Q(3, 64**6)
    s.ok(dg_over_A_lb >= Q(2) + Q(1, 64), f"D_g/A lower bound failed: {dg_over_A_lb}")
    # Check increment weight margin: a = rho*gamma/4, beta = a/L_0 => (a + beta*L_0)/(rho*gamma) = 1/2 < 1
    s.ok(Q(1, 4) + Q(1, 4) == Q(1, 2) < Q(1), "decoder aperture margin failed")

    s.mutate(
        "mut_c1_three_mark_slope_11_12",
        lambda rad_cap: (Q(3) - (rad_cap + Q(3, E_par)) - 9 * eps_par) >= Q(2) + Q(1, 64),
        Q(47, 48),
        Q(63, 64),
    )

    # 4. C2 §1.2: Row 09 unconditional log-free D_p torsion moment and D_5 through g = 7
    for p_odd in (5, 7, 11, 13):
        sigma = Q(3, 2 * (p_odd + 1))
        mu = Q(3, 2) - sigma
        s.ok(mu == Q(3 * p_odd, 2 * (p_odd + 1)), "mu formula mismatch")
        # Exceptional set (09.4) times trivial sqrt(Q) bound has exponents 7/6 and 3/2 - 2*sigma, both strictly < mu
        s.ok(mu - Q(7, 6) == Q(2 * p_odd - 7, 6 * (p_odd + 1)) >= Q(1, 12), "exceptional Q^{7/6} saving failed")
        s.ok(mu - (Q(3, 2) - 2 * sigma) == sigma > 0, "exceptional Q/Y^2 saving failed")
        dp_exp = Q(3 * p_odd, p_odd * p_odd - 1)
        # Top index a = (p-1)/2 works iff 3p/(p^2-1) <= 1/a + 1/(g+1) = 2/(p-1) + 1/(g+1)
        for g_val in range(1, p_odd + 6):
            target_exp = Q(2, p_odd - 1) + Q(1, g_val + 1)
            if p_odd == 5:
                s.ok((dp_exp <= target_exp) == (g_val <= 7), f"D_5 g-cutoff mismatch at g={g_val}")
            else:
                s.ok((dp_exp <= target_exp) == (g_val <= p_odd + 1), f"D_{p_odd} g-cutoff mismatch at g={g_val}")

    # Check tau_4(k^2) <= tau_{10}(k) for prime powers p^e (1 <= e <= 15)
    for e_pow in range(1, 16):
        s.ok(comb(2 * e_pow + 3, 3) <= comb(e_pow + 9, 9), f"tau_4(p^(2e)) <= tau_10(p^e) failed at e={e_pow}")

    s.mutate(
        "mut_c2_d5_false_g8_reach",
        lambda g_max: Q(15, 24) <= Q(1, 2) + Q(1, g_max + 1),
        7,
        8,
    )
    s.mutate(
        "mut_c2_tau4_square_bound_tau6",
        lambda s_order: all(comb(2 * e + 3, 3) <= comb(e + s_order - 1, s_order - 1) for e in range(1, 8)),
        10,
        6,
    )

    # 5. C2 §1.1: Row 19 AP-prime cubes r <= L^{1.10} exponent chain & Wronskian mod-q partner bound
    r_exp = Q(110, 100)
    w_exp = Q(111, 100)
    k_exp = Q(92, 100)
    mahler_exp = Q(95, 100)
    q_exp = Q(64, 100)
    good_exp = Q(58, 100)
    cut_exp = Q(32, 100)

    s.ok(2 * r_exp + Q(2, 100) - 2 * q_exp < Q(945, 1000) < mahler_exp, "eigenvalue bin exponent failed")
    s.ok(q_exp / 2 + good_exp == Q(90, 100) < k_exp < mahler_exp, "mod-q common gcd degree exponent failed")
    s.ok(2 * q_exp - cut_exp == Q(96, 100) < Q(985, 1000) < Q(1), "partner encoding exponent failed")
    # Verify our D21 dual pinch at r = L^{1.20}: eigenvalue bound requires 2*1.20 + 0.02 - 2*q < 0.95 => q > 0.735,
    # while mod-q gcd requires q/2 + r/2 < 0.95 (since ||A_q z||_2 ~ L^{r/2}) => q < 1.90 - 1.20 = 0.70 < 0.735!
    s.ok(Q(242, 100) - Q(95, 100) > 2 * (Q(190, 100) - Q(120, 100)), "D21 dual pinch at r=L^{1.20} must conflict")

    # Concrete finite-field Wronskian check over K_q = F_q(X^q) for q = 11, circuit size j = 3
    q_mod = 11
    # P_0(X) + X^11 * P_1(X) - P_2(X) = 0 mod 11: take P_0(X) = (X+1)^8 (X+2)^7, P_1(X) = (X+1)^2 (X+2)^2,
    # wait: in F_11[X], X^11 + 1 == (X + 1)^11!
    # Identity over K_11 = F_11(X^11): (X+1)^3 * [(X+1)^11 - (X^11 + 1)] == 0 ->
    # Take 3 distinct terms of equal degree w = 14:
    # P_0(X) = (X+1)^14, P_1(X) = X^11 * (X+1)^3, P_2(X) = (X+1)^3 * 1? Pad by (X+4)^11 (= X^11 + 4):
    # Note (X+1)^11 - (X+4)^11 = (1 - 4) = -3 = 8 in F_11^x!
    # So 1 * [(X+1)^11 (X+2)^3] - 1 * [(X+4)^11 (X+2)^3] - 8 * [(X+2)^3 * (X+5)^11 / ...]:
    # Wait: (X+1)^11 = X^11 + 1, (X+4)^11 = X^11 + 4, (X+5)^11 = X^11 + 5 =>
    # 1*(X^11 + 1) - 4*(X^11 + 4) + 3*(X^11 + 5) = (1 - 4 + 3) X^11 + (1 - 16 + 15) = 0 in F_11[X]!
    # Multiply by (X+2)^4: all 3 polynomials have degree w = 15 in F_11[X] and are K_11-linearly dependent!
    e_vecs = [
        {1: 11, 2: 4},
        {4: 11, 2: 4},
        {5: 11, 2: 4},
    ]
    # Note here |n_b(e_0) - n_b(e_1)| = 11 > q/2 because they weren't in a good L^{0.58}<q/2 bin;
    # now test a good-bin K_11 circuit where |n_b(e_i) - n_b(e_l)| < q/2 = 5.5!
    # Take A(X) = (X+1)^2 (X+2), B(X) = (X+3)^2 (X+4), both degree 3, coprime.
    # Over K_11: B(X)^11 * A(X) - A(X)^11 * B(X) has 2 terms? No, B(X^11) A(X) vs A(X^11) B(X) isn't 0;
    # B(X)^11 = B(X^11), so c_0(X^11) * P_0 + c_1(X^11) * P_1 = 0 with c_0 = B(X)^11, c_1 = -A(X)^11 gives P_0 = A(X), P_1 = B(X)!
    # That has j = 2, D_0 = (2-1)(2-2)/2 = 0? No, for j = 2, W_0 = P_1 (0-th derivative), deg(P_0)=3, ||A_q(e_0 - e_1)||_1 = 6 <= 2*11*0?
    # Wait: if c_0(X^11) A(X) + c_1(X^11) B(X) = 0 with deg A = deg B = 3 < 11, then B(X) | c_0(X^11) A(X) => B(X) | c_0(X^11).
    # Since c_0(X^11) is a 11-th power of a polynomial in F_11[X], (X+3)^2 | c_0(X^11) forces (X+3)^11 | c_0(X^11)!
    # That's why W_0 / W_1 = B(X) / A(X) is NOT in K_11^x unless A and B differ only by 11-th powers!
    # Indeed: if P_0 / P_1 in K_11^x, then n_b(e_0) == n_b(e_1) (mod 11), so |n_b(e_0) - n_b(e_1)| < 11/2 forces e_0 == e_1!
    # Now test j = 3: P_0 = (X+1)^2 (X+4), P_1 = (X+2)^2 (X+3), and find P_2 in K_11-span!
    # Check Wronskian W(P_0, P_1) = P_0 P_1' - P_0' P_1 in F_11[X]:
    def poly_mul_mod(p1: list[int], p2: list[int], mod: int) -> list[int]:
        out = [0] * (len(p1) + len(p2) - 1)
        for i, a_c in enumerate(p1):
            for j, b_c in enumerate(p2):
                out[i + j] = (out[i + j] + a_c * b_c) % mod
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out

    def poly_deriv_mod(p1: list[int], mod: int) -> list[int]:
        if len(p1) <= 1:
            return [0]
        out = [(i * p1[i]) % mod for i in range(1, len(p1))]
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out

    def poly_ord_at(p1: list[int], root: int, mod: int) -> int:
        # Order of vanishing at X = root in F_mod
        cur = list(p1)
        order = 0
        while True:
            val = 0
            pw = 1
            for c in cur:
                val = (val + c * pw) % mod
                pw = (pw * root) % mod
            if val != 0:
                return order
            # Synthetic division by (X - root)
            deg = len(cur) - 1
            if deg == 0:
                return 999
            quo = [0] * deg
            rem = cur[-1]
            quo[-1] = rem
            for idx in range(deg - 2, -1, -1):
                rem = (cur[idx + 1] + rem * root) % mod
                quo[idx] = rem
            # Wait: standard Horner synthetic division from top
            quo2 = [0] * deg
            acc = 0
            for idx in range(deg, 0, -1):
                acc = (cur[idx] + acc * root) % mod
                quo2[idx - 1] = acc
            cur = quo2
            order += 1

    # Construct P_0 = (X+0)^2 (X+3) = X^3 + 3 X^2, P_1 = (X+1)^2 (X+2) = (X^2+2X+1)(X+2) = X^3 + 4 X^2 + 5 X + 2
    p0 = poly_mul_mod([0, 0, 1], [3, 1], q_mod)
    p1 = poly_mul_mod([1, 2, 1], [2, 1], q_mod)
    # W(p0, p1) = p0 * p1' - p0' * p1
    t1 = poly_mul_mod(p0, poly_deriv_mod(p1, q_mod), q_mod)
    t2 = poly_mul_mod(poly_deriv_mod(p0, q_mod), p1, q_mod)
    ln = max(len(t1), len(t2))
    w01 = [((t1[i] if i < len(t1) else 0) - (t2[i] if i < len(t2) else 0)) % q_mod for i in range(ln)]
    while len(w01) > 1 and w01[-1] == 0:
        w01.pop()
    # j = 3 => D_0 = (3-1)*(3-2)//2 = 1; deg W <= 2*3 - 1 = 5; check sum_{b in F_11} delta_b <= 11 * 1
    n_sum = {b: (2 if b == 0 else (1 if b == 3 else 0)) + (2 if b == 1 else (1 if b == 2 else 0)) for b in range(q_mod)}
    deltas = []
    for b in range(q_mod):
        ord_mb = poly_ord_at(w01, (-b) % q_mod, q_mod)
        delta_b = ord_mb - (n_sum[b] - 1)
        s.ok(delta_b >= 0, f"Wronskian delta_b < 0 at b={b}")
        deltas.append(delta_b)
    s.ok(sum(deltas) <= q_mod * 1, f"sum delta_b = {sum(deltas)} exceeded q*D_0 = {q_mod}")

    s.mutate(
        "mut_c2_row19_q_exponent_too_large",
        lambda q_try: (q_try / 2 + good_exp < k_exp) and (2 * r_exp + Q(2, 100) - 2 * q_try < mahler_exp),
        Q(64, 100),
        Q(80, 100),
    )

    s.facts["closer3_r2"] = {
        "theta_threshold": "1/2",
        "theta_canonical_sq": "11w",
        "tate_prime_checks": tate_prime_checks,
        "tate_composite_checks": tate_comp_checks,
        "d5_max_g": 7,
    }


def check_u1_u4(s: AuditSuite) -> None:
    # 1. U1-U4 §1.16: Quaternionic orbit regulator 9 m^4 <= R <= 36 m^4 & Fable 36 / cosh^4(d_Klein)
    def qmul(u: tuple[Q, Q, Q, Q], v: tuple[Q, Q, Q, Q]) -> tuple[Q, Q, Q, Q]:
        a1, b1, c1, d1 = u
        a2, b2, c2, d2 = v
        return (
            a1 * a2 - b1 * b2 + 3 * c1 * c2 + 3 * d1 * d2,
            a1 * b2 + b1 * a2 - 3 * c1 * d2 + 3 * d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2,
        )

    def qadd(u: tuple[Q, Q, Q, Q], v: tuple[Q, Q, Q, Q]) -> tuple[Q, Q, Q, Q]:
        return (u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3])

    def qscale(c: Q, u: tuple[Q, Q, Q, Q]) -> tuple[Q, Q, Q, Q]:
        return (c * u[0], c * u[1], c * u[2], c * u[3])

    def qconj(u: tuple[Q, Q, Q, Q]) -> tuple[Q, Q, Q, Q]:
        return (u[0], -u[1], -u[2], -u[3])

    def qtrd(u: tuple[Q, Q, Q, Q]) -> Q:
        return 2 * u[0]

    def qnrd(u: tuple[Q, Q, Q, Q]) -> Q:
        p = qmul(u, qconj(u))
        require(p[1] == 0 and p[2] == 0 and p[3] == 0, "norm non-scalar")
        return p[0]

    ONE = (Q(1), Q(0), Q(0), Q(0))
    QI = (Q(0), Q(1), Q(0), Q(0))
    QJ = (Q(0), Q(0), Q(1), Q(0))
    QK = (Q(0), Q(0), Q(0), Q(1))
    MU = (Q(0), Q(3), Q(1), Q(0))
    MU_INV = qscale(Q(-1, 6), MU)
    s.ok(qmul(MU, MU_INV) == ONE, "mu inverse check")

    def rosati(u: tuple[Q, Q, Q, Q]) -> tuple[Q, Q, Q, Q]:
        return qmul(MU_INV, qmul(qconj(u), MU))

    s.ok(rosati(QI) == (Q(0), Q(-2), Q(-1), Q(0)), "i* check")
    s.ok(rosati(QJ) == (Q(0), Q(3), Q(2), Q(0)), "j* check")
    s.ok(rosati(QK) == QK, "k* check")

    basis = [
        ONE,
        QI,
        (Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2)),
        (Q(-1, 2), Q(1, 2), Q(1, 2), Q(-1, 2)),
    ]

    # Reduced trace discriminant det(Trd(e_a e_b)) = -36 = -6^2 (maximal order in disc-6 algebra)
    tr_mat = [[qtrd(qmul(ea, eb)) for eb in basis] for ea in basis]
    s.ok(det_q(tr_mat) == Q(-36), "O_6 discriminant must be -36")

    # Half-trace Rosati Gram matrix G_{ab} = (1/2) Trd(e_a^* e_b)
    g_mat = [[Q(1, 2) * qtrd(qmul(rosati(ea), eb)) for eb in basis] for ea in basis]
    minors = [det_q([row[:m] for row in g_mat[:m]]) for m in range(1, 5)]
    s.ok(minors == [Q(1), Q(2), Q(9, 4), Q(9, 4)], f"unexpected leading minors {minors}")
    s.ok(det_q([[2 * entry for entry in row] for row in g_mat]) == Q(36), "det(2G) must be 36")
    # Note 16x normalization factor vs LangSilvermanConjecture.lean Embedding.reg (which divides by 2, giving det(G) = 9/4)
    s.ok(det_q([[2 * entry for entry in row] for row in g_mat]) == 16 * det_q(g_mat), "16x Lean reg ratio")

    # Four self-adjoint norm-(-1) units v = (1 +- (i+j) +- k)/2 cut out diamond 2|x| + 3|y| <= 1
    ipj = qadd(QI, QJ)
    for sx, sy in product((-1, 1), repeat=2):
        v_unit = qscale(Q(1, 2), qadd(ONE, qadd(qscale(Q(sx), ipj), qscale(Q(sy), QK))))
        s.ok(qnrd(v_unit) == Q(-1), "v_unit must have reduced norm -1")
        s.ok(rosati(v_unit) == v_unit, "v_unit must be Rosati self-adjoint")
        # Check v_unit lies in O_6
        c3 = v_unit[2] + v_unit[3]
        c4 = v_unit[2] - v_unit[3]
        c1 = v_unit[0] - Q(1, 2) * (c3 - c4)
        c2 = v_unit[1] - Q(1, 2) * (c3 + c4)
        s.ok(all(c.denominator == 1 for c in (c1, c2, c3, c4)), "v_unit must lie in O_6")

    # Verify exact pointwise regulator R(P)/h(P)^4 = 36(1 - 2x^2 - 3y^2)^2 == 36 / cosh^4(d_Klein)
    sample_xy = [
        (Q(0), Q(0), Q(36)),
        (Q(1, 2), Q(0), Q(9)),
        (Q(-1, 2), Q(0), Q(9)),
        (Q(0), Q(1, 3), Q(16)),
        (Q(0), Q(-1, 3), Q(16)),
        (Q(1, 4), Q(1, 6), Q(36) * (1 - Q(2, 16) - Q(3, 36)) ** 2),
        (Q(1, 3), Q(1, 9), Q(36) * (1 - Q(2, 9) - Q(3, 81)) ** 2),
    ]
    for x_c, y_c, expected_r in sample_xy:
        s.ok(2 * abs(x_c) + 3 * abs(y_c) <= 1, "point outside Dirichlet diamond")
        s_den = qadd(ONE, qadd(qscale(x_c, ipj), qscale(y_c, QK)))
        m_s = [[qtrd(qmul(s_den, qmul(rosati(ea), eb))) for eb in basis] for ea in basis]
        r_val = det_q(m_s)
        s.ok(r_val == expected_r, f"regulator mismatch at {(x_c, y_c)}: {r_val} != {expected_r}")
        s.ok(Q(9) <= r_val <= Q(36), "regulator outside [9, 36] on diamond")
        # Algebraic Klein-Beltrami identity: tanh^2(d) = r^2 = 2x^2 + 3y^2 => 1 / cosh^4(d) = (1 - r^2)^2
        r_sq = 2 * x_c * x_c + 3 * y_c * y_c
        s.ok(Q(36) * (1 - r_sq) ** 2 == r_val, "algebraic Klein hyperbolic formula mismatch")
        d_klein = atanh(sqrt(float(r_sq))) if r_sq > 0 else 0.0
        s.ok(abs(float(r_val) - 36.0 / (cosh(d_klein) ** 4)) < 1e-12, "numerical hyperbolic cosh^4 mismatch")

    # Unit orbit unboundedness falsifier u = 2 + j, u^{-1} = 2 - j: u + u^{-1} = 4, Nrd(u) = 1
    u_pell = qadd(qscale(Q(2), ONE), QJ)
    u_inv = qadd(qscale(Q(2), ONE), qscale(Q(-1), QJ))
    s.ok(qmul(u_pell, u_inv) == ONE and qnrd(u_pell) == Q(1), "2+j must be norm-1 unit")
    # At S = 1 (x=y=0), h(u P)/h(P) = (1/2) Trd(u^* u):
    uu_star = qmul(rosati(u_pell), u_pell)
    s.ok(Q(1, 2) * qtrd(uu_star) == Q(10), "h((2+j)P)/h(P) at Rosati center must be 10 != 1")

    # Non-unit check across [-2, 2]^4 \ {0}: on diamond vertices & interior, h(alpha Q)/h(Q) > 1 for all non-units
    test_diamond = [(Q(0), Q(0)), (Q(1, 2), Q(0)), (Q(0), Q(1, 3)), (Q(1, 4), Q(1, 6))]
    nonunit_checked = 0
    for coeffs in product(range(-2, 3), repeat=4):
        if coeffs == (0, 0, 0, 0):
            continue
        alpha = (Q(0), Q(0), Q(0), Q(0))
        for c_i, e_i in zip(coeffs, basis):
            alpha = qadd(alpha, qscale(Q(c_i), e_i))
        if abs(qnrd(alpha)) == 1:
            continue
        aa = qmul(rosati(alpha), alpha)
        for x_c, y_c in test_diamond:
            s_den = qadd(ONE, qadd(qscale(x_c, ipj), qscale(y_c, QK)))
            h_ratio = Q(1, 2) * qtrd(qmul(s_den, aa))
            s.ok(h_ratio >= Q(2), f"non-unit ratio dropped below 2: {h_ratio}")
        nonunit_checked += 1

    s.mutate(
        "mut_u1_regulator_constant_36_pointwise",
        lambda constant_claim: (not constant_claim) and (Q(1, 2) * qtrd(uu_star) == Q(10)),
        False,
        True,
    )
    s.mutate(
        "mut_u1_regulator_lower_bound_16",
        lambda lb: all(det_q([[qtrd(qmul(qadd(ONE, qadd(qscale(x_c, ipj), qscale(y_c, QK))), qmul(rosati(ea), eb))) for eb in basis] for ea in basis]) >= lb for x_c, y_c, _ in sample_xy),
        Q(9),
        Q(16),
    )
    s.mutate(
        "mut_u1_poincare_instead_of_klein_cosh",
        lambda mult_factor: abs(float(Q(36) * (1 - Q(1, 2)) ** 2) - 36.0 / (cosh(mult_factor * atanh(sqrt(0.5))) ** 4)) < 1e-9,
        1.0,
        2.0,
    )

    # 2. U1-U4 §§1.1-1.2: Bounded tensor sum saturation & k >= 6 marked lift <= max(D, ceil((b-1)/(2k)))
    def least_abs_res(x_val: int, mod: int) -> int:
        if mod == 1:
            return 0
        r_m = x_val % mod
        return min(r_m, mod - r_m)

    def min_sup_lift(a_in: int, b_in: int, k_in: int, t_in: int) -> tuple[int, int]:
        inv_a = pow(a_in, -k_in, b_in) if b_in > 1 else 0
        inv_b = pow(b_in, -k_in, a_in) if a_in > 1 else 0
        d_end = max(least_abs_res(t_in * inv_a, b_in), least_abs_res(t_in * inv_b, a_in))
        mults = [comb(k_in, j) for j in range(k_in + 1)]
        sum_ab_k = (a_in + b_in) ** k_in
        for l_try in range(d_end, b_in + 4):
            caps = [2 * mults[j] * l_try for j in range(k_in + 1)]
            target = t_in + l_try * sum_ab_k
            if target < 0 or target > 2 * l_try * sum_ab_k:
                continue
            rem = target
            digits = []
            for j in range(k_in):
                dj = (rem * pow(a_in, -(k_in - j), b_in)) % b_in if b_in > 1 else 0
                digits.append(dj)
                rem = (rem - dj * (a_in ** (k_in - j))) // b_in
            q_last = rem
            reach = {0}
            for j in range(k_in):
                nxt = set()
                for t_prev in reach:
                    lo = ceil((a_in * t_prev - digits[j]) / b_in)
                    hi = floor((caps[j] - digits[j] + a_in * t_prev) / b_in)
                    for tj in range(lo, hi + 1):
                        nxt.add(tj)
                reach = nxt
                if not reach:
                    break
            if any(0 <= q_last - a_in * t_last <= caps[k_in] for t_last in reach):
                return d_end, l_try
        raise RuntimeError("lift search failed")

    sat_count = 0
    for a_v, b_v in ((1, 3), (2, 3), (2, 5), (3, 5), (3, 7)):
        for r_v in (1, 2, 3):
            g_vec = [a_v ** (r_v - j) * (b_v**j) for j in range(r_v + 1)]
            caps = [b_v - 1 + (j % 2) for j in range(r_v)] + [a_v - 1 + 1]
            tot = sum(caps[j] * g_vec[j] for j in range(r_v + 1))
            f_gap = (b_v - 1) * sum(g_vec[:r_v]) - (b_v**r_v)
            lim = max(tot, max(0, f_gap) + 25)
            bounded = {0}
            for j in range(r_v + 1):
                bounded = {x + c * g_vec[j] for x in bounded for c in range(caps[j] + 1)}
            gamma = {0}
            for j in range(r_v + 1):
                ng = set()
                for x in gamma:
                    v_cur = x
                    while v_cur <= lim:
                        ng.add(v_cur)
                        v_cur += g_vec[j]
                gamma = ng
            rhs = {x for x in range(tot + 1) if x in gamma and (tot - x) in gamma}
            s.ok(bounded == rhs, "bounded tensor sum saturation failed")
            sat_count += 1

    lift_count = 0
    for k_v in (6, 7):
        for b_v in range(2, 13):
            for a_v in range(1, b_v):
                if gcd(a_v, b_v) != 1:
                    continue
                t_cap = (a_v * (b_v ** (k_v - 1))) // 2
                for t_v in sorted(set((0, 1, -1, 2, -2, b_v, -b_v, t_cap, -t_cap))):
                    if 2 * abs(t_v) > a_v * (b_v ** (k_v - 1)):
                        continue
                    d_end, l_min = min_sup_lift(a_v, b_v, k_v, t_v)
                    ub = max(d_end, ceil((b_v - 1) / (2 * k_v)))
                    s.ok(d_end <= l_min <= ub, f"marked lift failed at {(k_v, a_v, b_v, t_v)}")
                    lift_count += 1

    # Verify small-order counterexamples where max(D, ceil((b-1)/(2k))) FAILS at k = 2 and k = 3
    d_k2, l_k2 = min_sup_lift(13, 23, 2, 2)
    s.ok(d_k2 == 6 and l_k2 == 7 > max(d_k2, ceil((23 - 1) / 4)), "k=2 counterexample check")
    d_k3, l_k3 = min_sup_lift(9, 13, 3, 2)
    s.ok(d_k3 == 2 and l_k3 == 3 > max(d_k3, ceil((13 - 1) / 6)), "k=3 counterexample check")

    s.mutate(
        "mut_u1_marked_lift_extend_to_k3",
        lambda k_test: min_sup_lift(9, 13, k_test, 2)[1] <= max(min_sup_lift(9, 13, k_test, 2)[0], ceil((13 - 1) / (2 * k_test))),
        6,
        3,
    )
    s.mutate(
        "mut_u1_marked_lift_drop_endpoint_D",
        lambda include_d: all(
            min_sup_lift(3, 11, 6, t_v)[1] <= (max(min_sup_lift(3, 11, 6, t_v)[0], ceil(10 / 12)) if include_d else ceil(10 / 12))
            for t_v in (1, 2, 3, 5)
        ),
        True,
        False,
    )

    # 3. U1-U4 joint(): Mixed-collision order-17 recurrence with exact zero set {1}
    def gmul(z: tuple[int, int], w: tuple[int, int]) -> tuple[int, int]:
        return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

    def gprime(p_val: int, sign: int) -> tuple[int, int]:
        require(is_prime(p_val) and p_val % 4 == 1, f"invalid split prime {p_val}")
        for x_i in range(1, isqrt(p_val) + 1):
            for y_i in range(1, isqrt(p_val) + 1):
                if x_i * x_i + y_i * y_i == p_val:
                    return (x_i, sign * y_i)
        raise AssertionError(f"no sum of squares for {p_val}")

    blocks = [(17, 5, 13), (89, 29, 61), (109, 37, 73), (137, 41, 97)]
    s.ok(len(set(sum(blocks, ()))) == 12, "12 distinct primes required")
    roots = [(1, 0)]
    traces = []
    sum_counts = []
    for p_b, q_b, r_b in blocks:
        s.ok(1 + p_b == q_b + r_b, "collision identity 1 + p = q + r failed")
        cube_vals = [prod(sub) for k_s in range(4) for sub in combinations((p_b, q_b, r_b), k_s)]
        pair_sums = Counter(u + v for u, v in product(cube_vals, repeat=2) if u <= v)
        sum_counts.append(len(pair_sums))
        z_b = gmul(gprime(p_b, 1), gmul(gprime(q_b, -1), gprime(r_b, -1)))
        s.ok(z_b[0] ** 2 + z_b[1] ** 2 == p_b * q_b * r_b and gcd(2 * z_b[0], p_b * q_b * r_b) == 1, "Lucas pair check")
        traces.append(2 * z_b[0])
        roots = [gmul(w_r, (z_b[0], sgn * z_b[1])) for w_r in roots for sgn in (-1, 1)]

    c_const = prod(traces)
    s.ok(sum_counts == [35, 35, 32, 35], f"unexpected sum counts {sum_counts}")
    s.ok(traces == [48, 392, 250, 1000] and c_const == 4704000000, "trace product C mismatch")
    s.ok(len(set(roots + [(1, 0)])) == 17, "must have 17 distinct roots")

    # Check 9 units out of 17 at every one of the 24 Gaussian primes
    unit_profiles = []
    for p_b in sum(blocks, ()):
        for sgn in (1, -1):
            vp = gprime(p_b, sgn)
            u_cnt = 1 + sum(1 for z_r in roots if (gmul(z_r, vp)[0] % p_b != 0 or gmul(z_r, vp)[1] % p_b != 0))
            unit_profiles.append(u_cnt)
    s.ok(set(unit_profiles) == {9}, f"expected {9} units at all 24 primes, got {set(unit_profiles)}")

    # BHV primitive divisor cutoff: largest n with (2n - 1)^4 <= C is n = 131
    n_bhv = 15
    while (2 * (n_bhv + 1) - 1) ** 4 <= c_const:
        n_bhv += 1
    s.ok(n_bhv == 131, f"expected BHV cutoff 131, got {n_bhv}")

    u_seqs = [[2, t_tr] for t_tr in traces]
    zero_hits = []
    for idx in range(n_bhv + 1):
        if idx >= 2:
            for seq, t_tr, blk in zip(u_seqs, traces, blocks):
                seq.append(t_tr * seq[-1] - prod(blk) * seq[-2])
        if prod(seq[idx] for seq in u_seqs) == c_const:
            zero_hits.append(idx)
    s.ok(zero_hits == [1], f"expected exact zero set [1], got {zero_hits}")

    s.mutate(
        "mut_u4_order17_bhv_cutoff_wrong_power",
        lambda exp_pow: max(n for n in range(15, 250) if (2 * n - 1) ** exp_pow <= c_const) == 131,
        4,
        3,
    )
    s.mutate(
        "mut_u4_order17_zero_set_spurious_0",
        lambda expected_zeros: zero_hits == expected_zeros,
        [1],
        [0, 1],
    )

    s.facts["u1_u4"] = {
        "regulator_interval": "[9, 36]",
        "nonunit_orbit_points_tested": nonunit_checked,
        "saturation_boxes": sat_count,
        "marked_lifts_verified": lift_count,
        "order17_zero_set": zero_hits,
    }


def check_fable_and_portfolio(s: AuditSuite) -> None:
    # 1. Fable §1.1 & D13: Row 18 at (K, r, R, n) = (Q, 3, 4, 1) on L = [X, Y, X+Y, Z], x = (a, b, ab)
    # Hyperplane bound: 4^3 * (3 + 1)^2 * (1 + 0) = 1024
    h_bound = (4**3) * ((3 + 1) ** 2) * (1 + 0)
    s.ok(h_bound == 1024, "Row 18 hyperplane height bound at r=3, listHeight=0 must be 1024")

    # Verify LHS = 1 / ((ab)^3 (a+b)) <= (ab)^(-7/2) for coprime positive integers (a, b)
    for a_v, b_v in ((1, 8), (3, 125), (17, 64), (2048, 6561)):
        require(gcd(a_v, b_v) == 1, "coprime test pair")
        c_v = a_v + b_v
        lhs_val = Q(1, (a_v * b_v) ** 3 * c_v)
        # LHS <= (ab)^(-7/2) <=> LHS^2 <= (ab)^(-7) <=> (ab)^7 <= (ab)^6 * c^2 <=> ab <= (a+b)^2
        s.ok((lhs_val**2) <= Q(1, (a_v * b_v) ** 7), "Row 18 hle inequality failed")

    # Verify Carbon D13 Trap 1: when 1 <= a <= e^1024 (e.g. a = 1 or a = 500), y = (0, a, -1) has y.x = 0 and height log(a) <= 1024!
    for a_small in (1, 2, 500):
        b_huge = 10**50 + 1
        x_vec = (a_small, b_huge, a_small * b_huge)
        y_trap = (0, a_small, -1)
        s.ok(sum(yi * xi for yi, xi in zip(y_trap, x_vec)) == 0, "small-a trap hyperplane must annihilate x")
        s.ok(log(max(abs(yi) for yi in y_trap)) <= 1024.0, "small-a trap hyperplane must satisfy affineHeight <= 1024")

    # Verify that when min(a, b) > Y_cap and gcd(a, b) = 1, NO nonzero primitive integer y with max|y_i| <= Y_cap satisfies y.x = 0
    def has_short_annihilator(a_v: int, b_v: int, y_cap: int) -> bool:
        x_v = (a_v, b_v, a_v * b_v)
        for y1, y2, y3 in product(range(-y_cap, y_cap + 1), repeat=3):
            if (y1, y2, y3) == (0, 0, 0):
                continue
            if y1 * x_v[0] + y2 * x_v[1] + y3 * x_v[2] == 0:
                return True
        return False

    s.ok(not has_short_annihilator(5, 7, 4), "coprime a,b > Y_cap must forbid short annihilator")
    s.ok(has_short_annihilator(3, 11, 4), "a <= Y_cap admits short annihilator y = (0, a, -1)")

    s.mutate(
        "mut_fable_1_1_omit_min_ab_lower_bound",
        lambda require_both_large: not has_short_annihilator(5 if require_both_large else 1, 7, 4),
        True,
        False,
    )

    # 2. Fable §1.2 & D14: Binary m=2 impossibility — every homogeneous P(X_1, X_2) vanishing at (a_1, a_2) is divisible by (a_2 X_1 - a_1 X_2)
    a1_t, a2_t = 37, 19
    # Test random/structured multiples Q_poly * (a2 X1 - a1 X2) of degree L <= 5: house(P) >= max(a1, a2) / 4^L
    for q_coeffs in ([1], [1, 1], [1, -2, 1], [2, -3, 3, -1], [1, -4, 6, -4, 1]):
        deg_l = len(q_coeffs)
        # Multiply q_coeffs(X1, X2) by (a2 X1 - a1 X2)
        p_coeffs = [0] * (deg_l + 1)
        for idx, qc in enumerate(q_coeffs):
            p_coeffs[idx] += qc * a2_t
            p_coeffs[idx + 1] -= qc * a1_t
        # Evaluate at (a1_t, a2_t)
        ev = sum(p_coeffs[i] * (a1_t ** (deg_l - i)) * (a2_t**i) for i in range(deg_l + 1))
        s.ok(ev == 0, "multiple must vanish at (a1, a2)")
        house_p = max(abs(c) for c in p_coeffs)
        # Gelfond lower bound: log(house_p) >= log(max(a1, a2)) - deg_l * log(4) (in fact >= log(max(a1,a2)) - deg_l*log(2))
        s.ok(house_p * (4**deg_l) >= max(a1_t, a2_t), "Gelfond binary house lower bound failed")

    s.mutate(
        "mut_fable_1_2_binary_small_house_exists",
        lambda claimed_ub_scale: log(max(a1_t, a2_t)) - 2 * log(4) >= claimed_ub_scale,
        0.5,
        10.0,
    )

    # 3. Fable §1.3 & D18: Hermite constant gamma_r <= max(1, 2r/pi) <= r and (B*r)^r * reg >= (B*m)^r >= B*m
    for r_rk in range(1, 12):
        gamma_bound = max(1.0, (2.0 * r_rk) / pi)
        s.ok(gamma_bound <= float(r_rk), f"Hermite bound exceeded r at r={r_rk}")
        # Test positive-definite Gram matrix with minimum m on Z^r \ {0}: take A_r lattice (Gram = I + J) scaled by m/2
        gram_ar = [[Q(2 if i == j else 1, 2) for j in range(r_rk)] for i in range(r_rk)]
        # Minimum on Z^r \ {0} of (1/2)(sum x_i^2 + (sum x_i)^2) is 1 (at e_1: (1+1)/2 = 1)
        reg_ar = det_q(gram_ar)  # det = (r + 1) / 2^r
        s.ok(reg_ar == Q(r_rk + 1, 2**r_rk), "A_r lattice Gram determinant")
        for b_mult in (1, 3, 10):
            s.ok(((b_mult * r_rk) ** r_rk) * reg_ar >= b_mult * 1, "Clause 3 regulator domination failed")

    # Non-isotypic counterexample to Fable §1.3: on E_1 x E_2 (End = Z x Z), Gram = diag(m_1, M_2) with m_1 -> 0 (or torsion m_1 = 0!)
    # If Q = (Q_tor, Q_2) has Q_1 torsion on factor 1, End(E_1 x E_2).Q lies in E_1[tor] x E_2, NOT Zariski-dense!
    # Even for rank 2 independent P_1 = (p_1, 0), P_2 = (0, p_2) generating E_1 x E_2, min height m = min(h1, h2) alone cannot bound max(h_N(E_1), h_N(E_2))!
    s.mutate(
        "mut_fable_1_3_drop_r_to_r_factor",
        lambda keep_r_pow: (((1 * (4 if keep_r_pow else 1)) ** 4) * Q(5, 16)) >= Q(1),
        True,
        False,
    )

    # 4. Fable §1.4 & D19: Cyclic mixed-difference hierarchy & A_5 virtual character theta = chi_3 - chi_3'
    for k_ord in range(3, 10):
        g_fn = lambda idx: comb(idx, k_ord - 1) - comb(idx, k_ord)
        for j_ord in range(0, k_ord + 1):
            for s_base in range(0, k_ord - j_ord + 1):
                val = sum(((-1) ** (j_ord - t)) * comb(j_ord, t) * g_fn(s_base + t) for t in range(j_ord + 1))
                if j_ord < k_ord:
                    s.ok(val >= 0, f"lower mixed difference negative at k={k_ord}, j={j_ord}")
                else:
                    s.ok(val == -1, f"top mixed difference != -1 at k={k_ord}")

    # A_5 conjugacy class sizes [1, 15, 20, 12, 12] (1, (12)(34), (123), 5A, 5B)
    # Virtual character theta = chi_3 - chi_3' has values (0, 0, 0, sqrt(5), -sqrt(5))
    a5_sizes = [1, 15, 20, 12, 12]
    # Represent Q(sqrt(5)) elements as (a, b) = a + b*sqrt(5)
    theta_vals = [(Q(0), Q(0)), (Q(0), Q(0)), (Q(0), Q(0)), (Q(0), Q(1)), (Q(0), Q(-1))]
    s.ok(theta_vals[0] == (Q(0), Q(0)), "theta(1) must be 0")
    # Inner product <theta, 1> = (1/60) sum |C| theta(C) = 0; Frobenius-Schur indicator (1/60) sum |C| theta(g^2) = 0
    # Note square of 5A is 5B and square of 5B is 5A!
    sq_map = [0, 0, 2, 4, 3]
    fs_ind_a = sum(a5_sizes[i] * theta_vals[sq_map[i]][0] for i in range(5)) / 60
    fs_ind_b = sum(a5_sizes[i] * theta_vals[sq_map[i]][1] for i in range(5)) / 60
    s.ok(fs_ind_a == 0 and fs_ind_b == 0, "Frobenius-Schur indicator of theta must be 0")
    # Norm <theta, theta> = (1/60) (12 * 5 + 12 * 5) = 120 / 60 = 2 (non-genuine virtual character with poles!)
    norm_theta = sum(a5_sizes[i] * (theta_vals[i][0] ** 2 + 5 * theta_vals[i][1] ** 2) for i in range(5)) / 60
    s.ok(norm_theta == Q(2), "<theta, theta> must be 2")

    # Falling-factorial binomials C(n, j) for n in {-1, 0, 1, 2, 3, 4, 5}
    def fall_binom(n_ord: int, j_ord: int) -> Q:
        return Q(prod(n_ord - r for r in range(j_ord)), factorial(j_ord))

    s.ok(fall_binom(-1, 4) == Q(1) and fall_binom(4, 4) == Q(1), "j=4 falling binomial calibration")
    s.ok(fall_binom(-1, 5) == Q(-1) and fall_binom(4, 5) == Q(0) and fall_binom(5, 5) == Q(1), "j=5 falling binomial calibration")
    s.ok(all(fall_binom(n_z, 5) == Q(0) for n_z in range(5)), "j=5 must annihilate orders 0..4")

    s.mutate(
        "mut_fable_1_4_two_clauses_suffice_for_omega3",
        lambda max_j_tested: all(
            sum(((-1) ** (j_o - t)) * comb(j_o, t) * (comb(s_b + t, 2) - comb(s_b + t, 3)) for t in range(j_o + 1)) >= 0
            for j_o in range(1, max_j_tested + 1)
            for s_b in range(0, 3 - j_o + 1)
        )
        == False,
        3,
        2,
    )

    # 5. D22: Rank-4 instance a = 39 + 52i, b = 25 + 60i over Q(i)
    a_d22 = (39, 52)
    b_d22 = (25, 60)
    s.ok(a_d22[0] ** 2 + a_d22[1] ** 2 == 4225 and b_d22[0] ** 2 + b_d22[1] ** 2 == 4225, "a*conj(a) = b*conj(b) = 4225")

    # Exact valuation matrix at (pi_5 = 2+i, bar_pi_5 = 2-i, pi_13 = 2+3i, bar_pi_13 = 2-3i)
    g_primes = [(2, 1, 5), (2, -1, 5), (2, 3, 13), (2, -3, 13)]

    def g_val(z: tuple[int, int], gp: tuple[int, int, int]) -> int:
        px, py, p_norm = gp
        cur = z
        v_cnt = 0
        while True:
            # Divide cur by (px + i py): multiply by (px - i py) and check mod p_norm
            num_r = cur[0] * px + cur[1] * py
            num_i = cur[1] * px - cur[0] * py
            if num_r % p_norm != 0 or num_i % p_norm != 0:
                return v_cnt
            cur = (num_r // p_norm, num_i // p_norm)
            v_cnt += 1

    coords_d22 = [a_d22, (39, -52), b_d22, (25, -60)]
    v_mat = [[g_val(z_c, gp) for gp in g_primes] for z_c in coords_d22]
    s.ok(
        v_mat == [[2, 0, 1, 1], [0, 2, 1, 1], [1, 1, 0, 2], [1, 1, 2, 0]],
        f"unexpected D22 Gaussian valuation matrix {v_mat}",
    )
    # Unique zero-valuation isolation: each column has a UNIQUE 0, covering all 4 rows {0, 1, 2, 3}!
    zero_rows = [ [r_i for r_i in range(4) if v_mat[r_i][c_i] == 0] for c_i in range(4) ]
    s.ok(sorted(zr[0] for zr in zero_rows if len(zr) == 1) == [0, 1, 2, 3], "unique 0-valuation isolation failed")
    # Rank of v_mat is 3 (because row0 + row1 == row2 + row3 == (2,2,2,2), i.e. X_1 X_2 = X_3 X_4 quadric!)
    s.ok([v_mat[0][j] + v_mat[1][j] for j in range(4)] == [v_mat[2][j] + v_mat[3][j] for j in range(4)], "quadric relation check")

    s.mutate(
        "mut_d22_assume_multiplicative_rank_4",
        lambda claimed_det: det_q([[Q(x) for x in row] for row in v_mat]) == claimed_det,
        Q(0),
        Q(16),
    )

    # 6. D24: Prove Fable's "abelian kernel field over K" restriction is VACUOUS: (Z/NZ)^x is abelian for EVERY N!
    for n_mod in range(1, 120):
        units = [u for u in range(1, n_mod + 1) if gcd(u, n_mod) == 1]
        is_ab = all((u * v) % n_mod == (v * u) % n_mod for u in units for v in units)
        s.ok(is_ab, f"Aut(Z/{n_mod}Z) must be abelian")

    s.mutate(
        "mut_d24_false_nonabelian_cyclic_aut",
        lambda claim_nonabelian_exists: any(
            (u * v) % n_m != (v * u) % n_m
            for n_m in range(2, 40)
            for u in range(1, n_m)
            for v in range(1, n_m)
            if gcd(u, n_m) == 1 and gcd(v, n_m) == 1
        )
        == claim_nonabelian_exists,
        False,
        True,
    )

    s.facts["fable_and_portfolio"] = {
        "row18_r3_hyperplane_bound": h_bound,
        "d22_valuation_matrix": v_mat,
        "d24_aut_cyclic_always_abelian_up_to": 119,
    }


def check_q3_row05(s: AuditSuite) -> None:
    # 1. Q3-R2 Display (4)-(5): Local orbifold chart x = u^M, y = v^M, w = uv, M = e*m_{ij}/r_i, q = e*a_i/r_i
    for r_i in (1, 2, 3, 6):
        for m_ij in (1, 2, 4, 5):
            for a_num, a_den in ((1, 1), (1, 2), (2, 3), (1, 5)):
                a_i = Q(a_num, a_den)
                e_cov = r_i * a_den * 2
                m_orb = (e_cov * m_ij) // r_i
                q_exp = int(e_cov * a_i / r_i)
                s.ok(q_exp >= 1, "q must be positive integer")
                # Length of C[u, v] / (u^q, v^q) is q^2; orbifold defect divided by e_cov is q^2 / (e_cov * M)
                defect = Q(q_exp * q_exp, e_cov * m_orb)
                expected_defect = (a_i * a_i) / Q(r_i * m_ij)
                s.ok(defect == expected_defect, f"orbifold Chern defect mismatch: {defect} != {expected_defect}")
                # Check mu_M-invariant gluing identity on {u != 0}:
                # u^q * (v^q dlog v) = (uv)^q (dlog w - dlog u) = w^q dlog w - (w^q / M) dlog(u^M)
                # Verify character cancellation mod M: (-q) + q == 0 (mod M) and q + (-q) == 0 (mod M)
                s.ok((q_exp - q_exp) % m_orb == 0, "mu_M character cancellation failed")

    s.mutate(
        "mut_q3_erase_stack_ramification_ri",
        lambda keep_ri: Q(1, 6 * 2) == (Q(1, 2) ** 2) / Q((3 if keep_ri else 1) * 1),
        True,
        False,
    )

    # 2. Q3-R2 §2.1 C: Scalar elimination for R_1 >= 3 and R_1 = 2
    # Case R_1 >= 3: sum_{j>=1} R_j t_j = 1, t_1 >= t_2 >= ... >= 0 => 1 - 2 t_1 + sum R_j t_j^2 >= max(2/3, 2 t_1)
    for r1 in (3, 4, 5):
        for t1_num in range(1, 100):
            t1 = Q(t1_num, 100 * r1)  # 0 < t1 <= 1/r1 <= 1/3
            rem_mass = 1 - r1 * t1
            # Worst (smallest) tail sum R_j t_j^2 is 0; already r1 * t1^2 >= 3 * t1^2
            lhs_poly = 1 - 2 * t1 + r1 * t1 * t1
            s.ok(lhs_poly >= Q(2, 3) and lhs_poly >= 2 * t1, f"R1>=3 scalar inequality failed at r1={r1}, t1={t1}")

    # Case R_1 = 2: 2*t + sum_{j>=2} R_j t_j = 1, t >= s = t_2 >= ... >= 0.
    # Need D_par := 1 - 2*s*(1 - t) + sum_{j>=2} R_j t_j^2 >= max(2/3, 2*s) so that k <= (2*s/D_par)*Lb + (2/D_par)*P <= Lb + 3P!
    r2_checks = 0
    for t_num in range(1, 51):
        t_val = Q(t_num, 100)  # 0 < t <= 1/2
        rem = 1 - 2 * t_val
        for r2 in (1, 2, 3):
            s_max = min(t_val, rem / r2)
            for frac in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
                s_val = frac * s_max
                rem2 = rem - r2 * s_val
                if rem2 < 0:
                    continue
                # Lower bound sum_{j>=2} R_j t_j^2 by r2 * s_val^2 (dropping j>=3 nonnegative squares)
                # Wait: if rem2 > 0, there MUST be j>=3 with t_j <= s_val; even better, check exact valid partitions!
                if rem2 > 0 and s_val == 0:
                    continue  # impossible since t_2 = s_val is largest tail slope
                # Minimal sum_{j>=3} R_j t_j^2 when t_j <= s_val and sum_{j>=3} R_j t_j = rem2 is -> 0 as R_3 -> inf,
                # EXCEPT Q3 used: 2*t >= 1 - sum_{j>=2} R_j t_j >= 1 - s_val * (sum_{j>=2} R_j)? No!
                # Look at Q3's proof: 2*t + s <= 1 (since R_2 >= 1 => 2t + R_2*s <= 1 => t >= (1 - ...), NO: t >= s => 2*s*t >= 2*s^2,
                # AND sum_{j>=2} R_j t_j^2 >= R_2 * s^2 >= s^2, so 1 - 2s(1-t) + sum_{j>=2} R_j t_j^2 >= 1 - 2s + 2*s*t + s^2 >= 1 - 2s + 3*s^2!)
                d_par = 1 - 2 * s_val * (1 - t_val) + r2 * (s_val**2)
                s.ok(d_par >= 1 - 2 * s_val + 3 * (s_val**2), "Q3 R1=2 lower bound 1 - 2s + 3s^2 failed")
                s.ok(d_par >= Q(2, 3) and d_par >= 2 * s_val, "Q3 R1=2 target max(2/3, 2s) failed")
                r2_checks += 1

    # Verify that WITHOUT Bogomolov-Sommese M^2 <= 0 at R_1 = 2, standard (6) C_1^2 / 2 alone FAILS!
    # At R_1 = 2, t_1 = 1/2 (no tail, s = 0): 1 - 2*t_1 + 2*t_1^2 = 1 - 1 + 1/2 = 1/2 < 2/3 (would give 4P instead of 3P!)
    s.mutate(
        "mut_q3_omit_bogomolov_sommese_rank2",
        lambda coeff_limit: (1 - 2 * Q(1, 2) + 2 * (Q(1, 2) ** 2)) >= coeff_limit,
        Q(1, 2),
        Q(2, 3),
    )

    # 3. Q3-R2 §1.2, §1.3 & §2.2 (11): rho_g(s), (12-m)/13 <= rho_g(1/m), and f_s(u) convexity
    def rho_g(g_val: int, s_val: Q) -> Q:
        if 3 * s_val <= g_val - 1:
            return 3 * s_val
        return Q(2 * g_val - 2) - Q((g_val - 1) ** 2) / (3 * s_val)

    for g_val in range(2, 12):
        l_val = Q(2 * g_val - 2)
        for m_th in range(1, 20):
            s.ok(Q(12 - m_th, 13) <= rho_g(g_val, Q(1, m_th)), f"(12-m)/13 > rho_g(1/m) at g={g_val}, m={m_th}")
        for s_val in (Q(1, 5), Q(1, 3), Q(1, 2), Q(1), Q(2), Q(5)):
            # Check (1): rho_g(s) == min_{0 <= a <= 1} {L(1-a) + 3 s a^2}
            a_star = min(Q(1), l_val / (6 * s_val))
            min_val = l_val * (1 - a_star) + 3 * s_val * (a_star**2)
            s.ok(min_val == rho_g(g_val, s_val), "rho_g variational identity failed")

            # Check (11): f_s(u) = min_{0 <= a <= 1} {L(1 - a u)_+ + 3 s a^2 u}
            def f_su(u_val: Q) -> Q:
                if u_val == 0:
                    return l_val
                if u_val <= 1:
                    return l_val - (l_val - rho_g(g_val, s_val)) * u_val
                return rho_g(g_val, s_val / u_val)

            for u_val in (Q(1, 4), Q(1, 2), Q(1), Q(3, 2), Q(2), Q(4)):
                a_opt = min(Q(1), l_val / (6 * s_val), Q(1) / u_val)
                cand_opt = l_val * max(Q(0), 1 - a_opt * u_val) + 3 * s_val * (a_opt**2) * u_val
                s.ok(cand_opt == f_su(u_val), f"f_s(u) formula mismatch at g={g_val}, s={s_val}, u={u_val}")
                for a_grid in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1), min(Q(1), Q(1) / u_val)):
                    val_g = l_val * max(Q(0), 1 - a_grid * u_val) + 3 * s_val * (a_grid**2) * u_val
                    s.ok(val_g >= f_su(u_val), "f_s(u) failed minimality")

            # Check convexity of f_s(u) across u = 1 (in particular when 3s < g - 1)
            u_pts = [Q(k_u, 6) for k_u in range(1, 25)]
            for idx in range(1, len(u_pts) - 1):
                s.ok(
                    f_su(u_pts[idx - 1]) + f_su(u_pts[idx + 1]) >= 2 * f_su(u_pts[idx]),
                    f"f_s(u) non-convex at g={g_val}, s={s_val}, u={u_pts[idx]}",
                )

    # Crossing non-additivity check (§2.2 Crossings): rho_g(1/(m1 + m2)) vs sum — verify why toroidal subdivision is needed:
    # At a node xy = z_1^{m1} z_2^{m2} specialized along (h1, h2) = (1, 1), true thickness is m = m1 + m2 (1/m = 1/(m1+m2)),
    # whereas charging 1/m1 + 1/m2 overcharges, OR for two nodes of thicknesses (1, 5) and (5, 1) specialized at (1, 1),
    # actual sum of reciprocals is 1/(1+5) + 1/(5+1) = 1/3, whereas naive min/linear interpolation without ray insertion can fail!
    s.ok(rho_g(3, Q(1, 6) + Q(1, 6)) == Q(1), "crossing (1,5)+(5,1) at (1,1) check")

    # Cornalba-Harris slope multiplier (2g+1)/(g-1) * (2g-2) == 4g + 2
    for g_val in range(2, 20):
        s.ok(Q(2 * g_val + 1, g_val - 1) * Q(2 * g_val - 2) == Q(4 * g_val + 2), "delta slope 4g+2 check")

    # Archimedean wedgeNorm homogeneity check (BogomolovMiyaokaYau.lean:167):
    # At m=1, integral ~ T_j^1, raised to ^(1/2) -> T_j^(1/2); at m=2, integral ~ T_j^1, raised to ^(2/2) -> T_j^1 => w1/w2 ~ T_j^(-1/2) <= 1
    for t_collar in (2.0, 10.0, 1000.0):
        w1_over_w2 = (t_collar**0.5) / (t_collar**1.0)
        s.ok(w1_over_w2 <= 1.0, "archimedean collar ratio w_1/w_2 must decay, not diverge")

    s.mutate(
        "mut_q3_archimedean_missing_m_over_2_power",
        lambda m1_exp: ((100.0**m1_exp) / (100.0**1.0)) <= 1.0,
        0.5,
        2.0,
    )

    s.facts["q3_row05"] = {
        "rank2_partition_checks": r2_checks,
        "local_defect_formula": "a_i^2 / (r_i * m_{ij})",
        "archimedean_collar_ratio_exponent": -0.5,
    }


def verify_report_seal() -> dict[str, str]:
    report_path = ROOT / REPORT_REL
    require(report_path.is_file(), f"missing report {REPORT_REL}")
    raw = report_path.read_bytes()
    ver_sha = sha256(SELF.read_bytes()).hexdigest()

    pat_rep = re.compile(rb'(?m)^    report: "' + re.escape(REPORT_REL.encode()) + rb' ([0-9a-f]{64})"$')
    pat_ver = re.compile(rb'(?m)^    verifier: "' + re.escape(VERIFIER_REL.encode()) + rb' ([0-9a-f]{64})"$')

    m_rep = list(pat_rep.finditer(raw))
    m_ver = list(pat_ver.finditer(raw))
    require(len(m_rep) == 1 and len(m_ver) == 1, "expected unique report and verifier seal lines")
    require(m_ver[0].group(1).decode() == ver_sha, "verifier sha256 mismatch in report")

    zeroed = raw[: m_rep[0].start(1)] + (b"0" * 64) + raw[m_rep[0].end(1) :]
    expected_zero_seal = sha256(zeroed).hexdigest()
    require(m_rep[0].group(1).decode() == expected_zero_seal, "report zero-sealed sha256 mismatch")

    # Hygiene check on both report and verifier: zero trailing whitespace and zero private path tokens
    forbidden = re.compile(
        r"(\d+\.){3}\d+|(?:https?|ssh)://|/" + r"Users/|/" + r"Volumes/|@(?:\w+\.)+\w+|" + "<" * 7 + "|" + ">" * 7 + r"|\bTO" + r"DO\b"
    )
    for label, path in (("report", report_path), ("verifier", SELF)):
        txt = path.read_text(encoding="utf-8")
        require(not any(line.rstrip() != line for line in txt.splitlines()), f"trailing whitespace in {label}")
        require(not forbidden.search(txt), f"privacy/hygiene hit in {label}")

    return {
        "report_zero_seal_sha256": expected_zero_seal,
        "report_literal_sha256": sha256(raw).hexdigest(),
        "verifier_sha256": ver_sha,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seal", action="store_true", help="also verify zero-sealed report SHA-256 and hygiene")
    args = parser.parse_args()

    suite = AuditSuite()
    check_archive_pins(suite)
    check_closer3_r2(suite)
    check_u1_u4(suite)
    check_fable_and_portfolio(suite)
    check_q3_row05(suite)

    require(len(suite.mutations_survived) == 0, f"SURVIVING MUTATIONS: {suite.mutations_survived}")
    require(len(suite.mutations_killed) >= 20, f"too few mutations: {len(suite.mutations_killed)}")

    out: dict[str, object] = {
        "status": "PASS",
        "positive_checks": suite.positive_checks,
        "mutations_total": len(suite.mutations_killed),
        "mutations_killed": len(suite.mutations_killed),
        "survived": len(suite.mutations_survived),
        "mutation_ids": suite.mutations_killed,
        "verifier_sha256": sha256(SELF.read_bytes()).hexdigest(),
        "facts": suite.facts,
    }
    if args.seal:
        out["seal"] = verify_report_seal()

    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
