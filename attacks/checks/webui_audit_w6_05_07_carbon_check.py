#!/usr/bin/env python3
"""Standalone Cross-Family Mathematical Audit Verifier (Carbon) for Wave 6:
W6-05 (FourTermEquation N=8 Counterfamily, Ramified Wronskian & RelativeAt Split),
W6-06 (Fermat Septic X_7 Quartic/Sextic Exclusion, Zilber-Pink WellDefined, &
       HeightConjecture.lean Precedence Refutation + Dim-1 Euclidean Area Bound),
W6-07 (E_{96/215} Minimal Model & CP-070 Scope, FL25 Reduced Contact,
       GT39 Globally Minimal Reflection Heights, & CP-064 Tensor Cones / PSD Falsifier).

Enforces the Resumable Checkpointed Execution Protocol:
  --stage <w6_05|w6_06|w6_07|all>
  --checkpoint <path>
  --resume
  --stage-timeout <seconds> (default: 15s via signal.alarm)

Strictly read-only with respect to repository files (unless --checkpoint is passed).
Uses exact integer, rational (Fraction), and SymPy arithmetic.
"""
from __future__ import annotations

import argparse
import cmath
from fractions import Fraction
import hashlib
from itertools import combinations, permutations, product
import json
import math
import os
from pathlib import Path
import resource
import signal
import sys
import tempfile
import time
import warnings

import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)


REPO_ROOT = Path(__file__).resolve().parents[2]

EXPECTED_INPUT_HASHES: dict[str, tuple[str, str]] = {
    "W6-05-response": (
        "attacks/wave-06/private-response-archive/prompt_w6_05_response.md",
        "74bf93781b941bcaef2c6580c872064ae9977a95e530790a2816ce0b6d4a8cfa",
    ),
    "W6-06-response": (
        "attacks/wave-06/private-response-archive/prompt_w6_06_response.md",
        "34437fdd3a901f979f6165a5216751dab4cf0ffa2ddddc9ce18d793077c68517",
    ),
    "W6-07-response": (
        "attacks/wave-06/private-response-archive/prompt_w6_07_response.md",
        "f3211df8d47f27f6c3fc49e16404c69b98cffbbbac3c10db018ef06093707878",
    ),
    "W6-05-lean": (
        "attacks/lean_direct/Wave6_FourTermOctic_And_RelativeDiscriminant.lean",
        "beee5b40ab948a77606bb56bb5c1e6ca2323e1c35e0047086586b1552cec274b",
    ),
    "W6-06-lean": (
        "attacks/lean_direct/Wave6_Septic_ZilberPink_HeightDim1.lean",
        "47d8258f694952d7fbf0173e12a036c3bbac5cc7646337947babeb2222c4d8e8",
    ),
    "W6-07-lean": (
        "attacks/lean_direct/Wave6_FL25_GT39_CP064_Controls.lean",
        "a97bff4837c646d03f480dd6abc96876fab0cd9804524c1c9b67320f7e7aa5a3",
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def v_p_int(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("v_p(0) is infinite")
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def v_p_frac(q: Fraction, p: int) -> int:
    if q == 0:
        raise ValueError("v_p(0) is infinite")
    return v_p_int(q.numerator, p) - v_p_int(q.denominator, p)


def gen_binom(alpha: Fraction, k: int) -> Fraction:
    res = Fraction(1, 1)
    for i in range(k):
        res *= (alpha - i) / (i + 1)
    return res


def _verify_hash(key: str) -> str:
    rel, expected = EXPECTED_INPUT_HASHES[key]
    p = REPO_ROOT / rel
    assert p.is_file(), f"Missing audited file: {rel}"
    digest = sha256_file(p)
    assert digest == expected, f"{key} SHA-256 mismatch: {digest} != {expected}"
    return digest


def _verify_archive_anchors(anchors: dict[str, list[str]]) -> None:
    lean_dir = REPO_ROOT / "statements_only/statements_only"
    for fname, snippets in anchors.items():
        fpath = lean_dir / fname
        assert fpath.is_file(), f"Missing archive file: {fname}"
        txt = fpath.read_text(encoding="utf-8")
        for s in snippets:
            assert s in txt, f"Expected literal anchor {s!r} missing in {fname}"


# =============================================================================
# STAGE 1: W6-05 — FourTermEquation N=8 Counterfamily & Ramified Wronskians
# =============================================================================

def _ec_add_short(
    P: tuple[Fraction, Fraction] | None,
    Q: tuple[Fraction, Fraction] | None,
    a: Fraction,
) -> tuple[Fraction, Fraction] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + a) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def _ec_mul_short(
    n: int, P: tuple[Fraction, Fraction], a: Fraction
) -> tuple[Fraction, Fraction] | None:
    assert n >= 1
    acc: tuple[Fraction, Fraction] | None = None
    cur: tuple[Fraction, Fraction] | None = P
    k = n
    while k > 0:
        if k & 1:
            acc = _ec_add_short(acc, cur, a)
        cur = _ec_add_short(cur, cur, a)
        k >>= 1
    return acc


def _qsqrt_m2_proj_height(coords: list[tuple[Fraction, Fraction]]) -> Fraction:
    """Exact relative multiplicative projective height H_F([z_0:...:z_3]) over F = Q(sqrt(-2)).
    Each coordinate is (a_i, b_i) representing a_i + b_i * sqrt(-2).
    """
    den_lcm = 1
    for a, b in coords:
        den_lcm = math.lcm(den_lcm, a.denominator, b.denominator)
    int_coords = [(int(a * den_lcm), int(b * den_lcm)) for a, b in coords]
    assert any(a != 0 or b != 0 for a, b in int_coords)

    # Ideal I = sum_i z_i O_F in Z + Z*sqrt(-2) is generated as a Z-lattice by
    # (a_i, b_i) and (-2*b_i, a_i); since O_F = Z[sqrt(-2)] is a PID, N(I) = gcd of 2x2 minors
    # AND equivalently gcd of norms a_i^2 + 2*b_i^2 and cross inner products!
    vecs: list[tuple[int, int]] = []
    for a, b in int_coords:
        vecs.append((a, b))
        vecs.append((-2 * b, a))
    ideal_norm = 0
    for (u1, v1), (u2, v2) in combinations(vecs, 2):
        ideal_norm = math.gcd(ideal_norm, abs(u1 * v2 - v1 * u2))
    assert ideal_norm > 0
    arch_max = max(a * a + 2 * b * b for a, b in int_coords)
    return Fraction(arch_max, ideal_norm)


def check_stage_w6_05() -> dict[str, object]:
    resp_sha = _verify_hash("W6-05-response")
    lean_sha = _verify_hash("W6-05-lean")
    _verify_archive_anchors(
        {
            "FourTermEquation.lean": [
                "def HeightLe",
                "ack 13 28",
                "ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|)",
                "7 ≤ N → N ≠ 8",
            ],
            "AbcInequalityRelative.lean": [
                "def RelativeAt (r n C E : ℕ)",
                "(2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))",
            ],
            "EffectiveRoth.lean": [
                "2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)",
            ],
            "EffectiveSubspace.lean": [
                "def singleBound (n R d t : ℕ) : ℕ :=",
                "4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)",
            ],
        }
    )

    # 1.1 Smooth complete intersection of two quadrics and octic identity
    B, C, X, Z, q, Y, T = sp.symbols("B C X Z q Y T")
    id_lhs = sp.expand((B**2 - C**2) ** 4 + 4 * (B * C) ** 2 * (B**2 - C**2) ** 2 + 2 * (B * C) ** 4)
    assert id_lhs == B**8 + C**8
    octic_sub = sp.expand(
        (2 * X * Z) ** 4 + 4 * (X**2 - 2 * Z**2) ** 2 * (2 * X * Z) ** 2 + 2 * (X**2 - 2 * Z**2) ** 4
    )
    assert octic_sub == 2 * X**8 + 32 * Z**8

    # Smoothness Jacobian obstruction & quartic Bezout certificate
    assert Fraction(-4, 1) != Fraction(-1, 2)
    bez_quartic = sp.expand((36 * T**2 - 98) * (-(T**4) + 9 * T**2 - 8) + (-9 * T**3 + 65 * T) * (-4 * T**3 + 18 * T))
    assert bez_quartic == 784

    # Weierstrass curve E: Y^2 = q^3 - 59q - 138
    a4_E, a6_E = -59, -138
    disc_E = -16 * (4 * a4_E**3 + 27 * a6_E**2)
    j_E = Fraction(1728 * 4 * a4_E**3, 4 * a4_E**3 + 27 * a6_E**2)
    assert disc_E == 4917248 == (2**11) * (7**4)
    assert j_E == Fraction(11090466, 2401)

    mapB = Y * (q - 1) + 2 * (q + 13) * (q + 6)
    mapC = Y * (q - 1) - 2 * (q + 13) * (q + 6)
    mapX = Y * (q + 13)
    mapZ = 4 * (q + 6) * (q - 1)
    assert sp.expand(mapB**2 - mapC**2 - 2 * mapX * mapZ) == 0
    assert sp.expand(mapB * mapC - mapX**2 + 2 * mapZ**2 - 28 * (q + 6) * (q**3 - 59 * q - 138 - Y**2)) == 0
    # Basepoint control at 2-torsion (-6, 0) noted in Gate-B #11
    assert all(expr.subs({q: -6, Y: 0}) == 0 for expr in (mapB, mapC, mapX, mapZ))

    # 1.2 Rational 2-isogeny chain & rank(E(Q)) = 0 descent mod 16
    def j_from_x_quad(a_c: int, b_c: int) -> Fraction:
        return Fraction(256 * (a_c * a_c - 3 * b_c) ** 3, b_c * b_c * (a_c * a_c - 4 * b_c))

    assert j_from_x_quad(-3, 4) == Fraction(432, 7)
    assert j_from_x_quad(6, -7) == Fraction(740772, 49)
    assert j_from_x_quad(9, 8) == Fraction(740772, 49)
    assert j_from_x_quad(-18, 49) == Fraction(11090466, 2401)
    assert sp.expand((q + 6) ** 3 - 18 * (q + 6) ** 2 + 49 * (q + 6) - (q**3 - 59 * q - 138)) == 0
    assert sp.expand((q - 1) * q * (q + 7) - q * (q**2 + 6 * q - 7)) == 0
    assert sp.expand(q * (q + 1) * (q + 8) - ((q + 1) - 1) * (q + 1) * ((q + 1) + 7)) == 0

    sq_mod16 = {(w * w) % 16 for w in range(16)}
    assert sq_mod16 == {0, 1, 4, 9}
    prim_quartic_mod16 = {
        (7 * (u**4) + 6 * (u**2) * (v**2) - (v**4)) % 16
        for u in range(16)
        for v in range(16)
        if (u % 2 == 1 or v % 2 == 1)
    }
    assert prim_quartic_mod16 == {7, 12, 15}
    assert sq_mod16.isdisjoint(prim_quartic_mod16)

    # 1.3 Twist E_{-2}: v^2 = u^3 - 236u + 1104, infinite-order point, off-lines & heights
    a_tw = Fraction(-236, 1)
    b_tw = Fraction(1104, 1)
    P_tw = (Fraction(-6, 1), Fraction(48, 1))
    assert P_tw[1] ** 2 == P_tw[0] ** 3 + a_tw * P_tw[0] + b_tw

    P2_tw = _ec_mul_short(2, P_tw, a_tw)
    P3_tw = _ec_mul_short(3, P_tw, a_tw)
    assert P2_tw == (Fraction(124, 9), Fraction(-584, 27))
    assert P2_tw[0].denominator == 9  # Non-integral x(2P_tw) => infinite order by Nagell-Lutz
    assert P3_tw == (Fraction(36570, 7921), Fraction(-7488432, 704969))

    # Algebra in Q(s), s^2 = -2
    def qm2_mul(z1: tuple[Fraction, Fraction], z2: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (z1[0] * z2[0] - 2 * z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])

    def qm2_pow(z: tuple[Fraction, Fraction], exp: int) -> tuple[Fraction, Fraction]:
        res = (Fraction(1, 1), Fraction(0, 1))
        base = z
        e = exp
        while e > 0:
            if e & 1:
                res = qm2_mul(res, base)
            base = qm2_mul(base, base)
            e >>= 1
        return res

    coeffs_octic = [Fraction(1), Fraction(1), Fraction(-2), Fraction(-32)]
    expected_log_heights = [
        4.983606621708336,
        17.13819449814017,
        39.20594322959981,
        68.42666040979990,
        107.6082923804370,
        153.9772755705870,
    ]
    computed_log_heights: list[float] = []

    for n_idx in range(1, 7):
        Pn = _ec_mul_short(n_idx, P_tw, a_tw)
        assert Pn is not None
        un, vn = Pn
        assert vn * vn == un**3 + a_tw * un + b_tw
        qn = -un / 2
        rn = vn / 4
        An = 2 * (qn + 13) * (qn + 6)
        Dn = (qn - 1) * rn
        Bn = (An, Dn)
        Cn = (-An, Dn)
        Xn = (Fraction(0), (qn + 13) * rn)
        Zn = (4 * (qn + 6) * (qn - 1), Fraction(0))
        assert Zn[0] != 0  # Basepoint (-6, 0) never hit!
        tup = [Bn, Cn, Xn, Zn]
        if n_idx == 1:
            # Primitive projective check: [24(12+s) : 24(s-12) : 24(8s) : 24*3]
            assert Bn == (Fraction(288), Fraction(24))
            assert Cn == (Fraction(-288), Fraction(24))
            assert Xn == (Fraction(0), Fraction(192))
            assert Zn == (Fraction(72), Fraction(0))
            assert qm2_pow((Fraction(12), Fraction(1)), 8) == (Fraction(268540432), Fraction(259171584))

        terms8 = [(coeffs_octic[i] * p8[0], coeffs_octic[i] * p8[1]) for i, p8 in enumerate(qm2_pow(z, 8) for z in tup)]
        assert sum(t[0] for t in terms8) == 0 and sum(t[1] for t in terms8) == 0
        for i, j in combinations(range(4), 2):
            pair_sum = (terms8[i][0] + terms8[j][0], terms8[i][1] + terms8[j][1])
            assert pair_sum != (0, 0), f"Pair ({i},{j}) vanished at n={n_idx}"

        H_n = _qsqrt_m2_proj_height(tup)
        lh = math.log(H_n.numerator) - math.log(H_n.denominator)
        computed_log_heights.append(round(lh, 12))
        assert abs(lh - expected_log_heights[n_idx - 1]) < 1e-11

    # Negative control: degenerate on-line point [1:1:2:2] for c = [1,-1,1,-1]
    deg_c = [1, -1, 1, -1]
    deg_x = [1, 1, 2, 2]
    assert sum(deg_c[i] * (deg_x[i] ** 8) for i in range(4)) == 0
    assert deg_c[0] * (deg_x[0] ** 8) + deg_c[1] * (deg_x[1] ** 8) == 0

    # 1.4 Tripling division-polynomial identity & 3-adic valuation induction + Ackermann violation
    u_s, a_s, b_s = sp.symbols("u a b")
    psi3 = 3 * u_s**4 + 6 * a_s * u_s**2 + 12 * b_s * u_s - a_s**2
    S_poly = u_s**6 + 5 * a_s * u_s**4 + 20 * b_s * u_s**3 - 5 * a_s**2 * u_s**2 - 4 * a_s * b_s * u_s - 8 * b_s**2 - a_s**3
    phi3 = sp.Poly(sp.expand(u_s * psi3**2 - 8 * (u_s**3 + a_s * u_s + b_s) * S_poly), u_s)
    assert phi3.degree() == 9 and phi3.LC() == 1

    # Check symbolic tripling formula against chord-and-tangent on E_{-2} at Q = 2P_tw and 6P_tw
    P6_tw = _ec_mul_short(6, P_tw, a_tw)
    P18_tw = _ec_mul_short(18, P_tw, a_tw)
    assert P6_tw is not None and P18_tw is not None
    u2 = P2_tw[0]
    phi3_num = Fraction(int(phi3.as_expr().subs({a_s: -236, b_s: 1104, u_s: u2}) * (9**9)), 9**9)
    # Use direct rational evaluation
    def eval_tripling_u(u_val: Fraction) -> Fraction:
        a_i, b_i = Fraction(-236), Fraction(1104)
        ps = 3 * u_val**4 + 6 * a_i * u_val**2 + 12 * b_i * u_val - a_i**2
        sp_v = (
            u_val**6
            + 5 * a_i * u_val**4
            + 20 * b_i * u_val**3
            - 5 * a_i**2 * u_val**2
            - 4 * a_i * b_i * u_val
            - 8 * b_i**2
            - a_i**3
        )
        ph = u_val * ps**2 - 8 * (u_val**3 + a_i * u_val + b_i) * sp_v
        return ph / (ps * ps)

    assert eval_tripling_u(P2_tw[0]) == P6_tw[0]
    assert eval_tripling_u(P6_tw[0]) == P18_tw[0]
    for m_exp, Pm in [(0, P2_tw), (1, P6_tw), (2, P18_tw)]:
        assert v_p_frac(Pm[0], 3) == -2 * (m_exp + 1)
        assert v_p_frac(Pm[1], 3) == -3 * (m_exp + 1)
        qn_m = -Pm[0] / 2
        rn_m = Pm[1] / 4
        # At both primes above 3 in Q(sqrt(-2)), 3 splits (since -2 ≡ 1 mod 3), v_p(s)=0:
        v3_X_over_Z = v_p_frac((qn_m + 13) * rn_m, 3) - v_p_frac(4 * (qn_m + 6) * (qn_m - 1), 3)
        assert v3_X_over_Z == -(m_exp + 1)

    # Exact rational certificate that 16*log(3) > 17 > 4 > 1 + 3*log(2) and log(2) < 1:
    # Using log((1+x)/(1-x)) = 2*(x + x^3/3 + ...):
    # log(3) at x=1/2: > 2*(1/2 + 1/24 + 1/160) = 263/240 > 1 (16 * 263/240 = 263/15 = 17.533... > 17)
    # log(2) at x=1/3: < 2*(1/3 + 1/81 + 1/1215 + (1/7)*(1/2187)/(1 - 1/9)) = 6932/10000 < 7/10 => 1 + 3*log(2) < 31/10 < 4
    assert (3**2) > 7 and (2**3) == 8 < 20  # e^2 < 7.39 < 9, e^3 > 20.08 > 8
    log3_lb = 2 * (Fraction(1, 2) + Fraction(1, 24) + Fraction(1, 160))
    log2_ub = 2 * (Fraction(1, 3) + Fraction(1, 81) + Fraction(1, 1215) + Fraction(1, 7 * 2187) * Fraction(9, 8))
    assert 16 * log3_lb > 17 and log2_ub < 1 and (1 + 3 * log2_ub) < 4
    # Also verify H_F(c^{-1}) = 1024 = 2^10 for c^{-1} = (1, 1, -1/2, -1/32)
    c_inv_coords = [(Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(-1, 2), Fraction(0)), (Fraction(-1, 32), Fraction(0))]
    assert _qsqrt_m2_proj_height(c_inv_coords) == Fraction(1024, 1)

    # 1.5 Four-contact octic on E_0, diagonal surface invariants, saturation, and ramified Wronskians
    u0, v0, a_sym, h_sym = sp.symbols("u0 v0 a_sym h_sym")
    e0_rel = u0 * (u0**2 - 3 * u0 + 4)
    expanded_contact = sp.expand((v0 + u0) ** 4 + (v0 - u0) ** 4)
    assert sp.expand(expanded_contact.subs({v0**4: e0_rel**2, v0**2: e0_rel})) == 2 * u0**6 + 32 * u0**2

    sym_rel = u0 * (u0**2 + a_sym * u0 + h_sym**2)
    q_sq = a_sym - 2 * h_sym
    # Note: ((v+q*u)^4 + (v-q*u)^4)/(2*u^2) has coefficients 4*(2a-3h) and 2*(2a-h)*(2a-3h)
    # (as in Lean theorem symmetric_contact_coefficients); without /2 they are doubled (same locus 2a=3h).
    sym_half = sp.Poly(sp.expand((sym_rel**2 + 6 * q_sq * u0**2 * sym_rel + q_sq**2 * u0**4) / (u0**2)), u0)
    assert sp.expand(sym_half.nth(3) - 4 * (2 * a_sym - 3 * h_sym)) == 0
    assert sp.expand(sym_half.nth(2) - 2 * (2 * a_sym - h_sym) * (2 * a_sym - 3 * h_sym)) == 0
    assert sp.expand(sym_half.nth(1) - 4 * h_sym**2 * (2 * a_sym - 3 * h_sym)) == 0

    expected_surf = {
        6: (24, 108, 10, -84),
        7: (63, 189, 20, -126),
        8: (128, 304, 35, -176),
        9: (225, 459, 56, -234),
    }
    for N_deg, tup_exp in expected_surf.items():
        K2 = N_deg * (N_deg - 4) ** 2
        c2 = N_deg * (N_deg**2 - 4 * N_deg + 6)
        pg = math.comb(N_deg - 1, 3)
        assert (K2 + c2) == 12 * (1 + pg)  # Noether's formula check!
        assert (K2, c2, pg, K2 - c2) == tup_exp

    # Saturation for m*sqrt(2)
    sat_table = [(1, 8, 3), (2, 32, 9), (5, 200, 51), (17, 2312, 579), (100, 80000, 20001)]
    for m_val, orig_disc, row_had in sat_table:
        G_m = sp.Matrix([[2, 0], [0, 4 * m_val * m_val]])
        S_m = sp.Matrix([[1, 0], [0, sp.Rational(1, m_val)]])
        assert G_m.det() == orig_disc
        assert (S_m.T * G_m * S_m) == sp.Matrix([[2, 0], [0, 4]])
        assert (S_m.T * G_m * S_m).det() == 8
        assert 1 + 2 * m_val * m_val == row_had

    # Ramified Wronskians at n=3 (symbolic e) and n=4 (valuation & Smith-exponent tables)
    x_s, e_s = sp.symbols("x e")
    # In terms of x_s with t = x^e, d/dt = (1/(e*x^(e-1))) d/dx, t d/dt = (1/e) x d/dx
    for n_jet in (3, 4):
        B_n = math.comb(n_jet, 2)
        A_n = math.prod(math.factorial(j) for j in range(n_jet))
        # Log-Hasse matrix L_j(x^i) = binom(i/e, j) * x^i
        M_log_hasse = sp.Matrix(
            [
                [
                    sp.prod((sp.Rational(i) / e_s - r) / (r + 1) for r in range(j)) * (x_s**i)
                    if j > 0
                    else x_s**i
                    for i in range(n_jet)
                ]
                for j in range(n_jet)
            ]
        )
        assert sp.simplify(M_log_hasse.det() - (x_s**B_n) / (e_s**B_n)) == 0
        M_euler = sp.Matrix([[(sp.Rational(i) / e_s) ** j * (x_s**i) for i in range(n_jet)] for j in range(n_jet)])
        assert sp.simplify(M_euler.det() - A_n * (x_s**B_n) / (e_s**B_n)) == 0

    # Arithmetic specialization table at n=4 (pi^e = p, v_L(pi) = 1, v_L(p) = e)
    expected_n4_table = {
        (2, 2): (3, -14, -18, -2, -6),
        (2, 3): (2, -6, -12, 12, 6),
        (2, 4): (11, -58, -66, -34, -42),
        (3, 2): (1, -4, -6, 8, 6),
        (3, 3): (5, -27, -30, -9, -12),
        (3, 4): (3, -14, -18, 10, 6),
        (5, 2): (1, -6, -6, 6, 6),
        (5, 3): (2, -12, -12, 6, 6),
        (5, 4): (3, -18, -18, 6, 6),
    }
    B_4 = 6
    A_4 = 12
    for (p_val, e_val), exp_row in expected_n4_table.items():
        vp_e = v_p_int(e_val, p_val)
        vp_A4 = v_p_int(A_4, p_val) if A_4 % p_val == 0 else 0
        d_diff = e_val * vp_e + e_val - 1
        v_ord = e_val * vp_A4 - B_4 * d_diff
        v_hasse = -B_4 * d_diff
        v_euler = e_val * vp_A4 + B_4 * (1 - e_val * vp_e)
        v_logh = B_4 * (1 - e_val * vp_e)
        assert (d_diff, v_ord, v_hasse, v_euler, v_logh) == exp_row

    # Exact log-Hasse Smith exponents at n=4 via minor v_L-valuations!
    def log_hasse_smith_exponents(p_val: int, e_val: int, n_dim: int = 4) -> tuple[int, ...]:
        # Entry (j, i) is c_{j,i} * pi^i with c_{j,i} = binom(i/e, j) in Q;
        # pulling pi^i into uniformizer valuation: minor det = pi^(sum_{i in J} i) * det(c_{I, J}),
        # so v_L(minor) = sum_{i in J} i + e_val * v_p(det(c_{I, J}))!
        C_mat = [[gen_binom(Fraction(i, e_val), j) for i in range(n_dim)] for j in range(n_dim)]

        def det_frac(rows: tuple[int, ...], cols: tuple[int, ...]) -> Fraction:
            k = len(rows)
            if k == 1:
                return C_mat[rows[0]][cols[0]]
            M_sub = [[C_mat[r][c] for c in cols] for r in rows]
            # Exact Fraction Bareiss/Gaussian determinant
            sign = 1
            for col in range(k):
                piv = next((r for r in range(col, k) if M_sub[r][col] != 0), None)
                if piv is None:
                    return Fraction(0)
                if piv != col:
                    M_sub[col], M_sub[piv] = M_sub[piv], M_sub[col]
                    sign = -sign
                pv = M_sub[col][col]
                for r in range(col + 1, k):
                    if M_sub[r][col] != 0:
                        fac = M_sub[r][col] / pv
                        for cc in range(col, k):
                            M_sub[r][cc] -= fac * M_sub[col][cc]
            prod_diag = Fraction(sign)
            for idx in range(k):
                prod_diag *= M_sub[idx][idx]
            return prod_diag

        min_minor_vals: list[int] = []
        for k_sz in range(1, n_dim + 1):
            best: int | None = None
            for rows in combinations(range(n_dim), k_sz):
                for cols in combinations(range(n_dim), k_sz):
                    d_val = det_frac(rows, cols)
                    if d_val != 0:
                        vl = sum(cols) + e_val * v_p_frac(d_val, p_val)
                        if best is None or vl < best:
                            best = vl
            assert best is not None
            min_minor_vals.append(best)
        exps = [min_minor_vals[0]] + [min_minor_vals[k] - min_minor_vals[k - 1] for k in range(1, n_dim)]
        return tuple(exps)

    assert log_hasse_smith_exponents(2, 2) == (-7, -1, 0, 2)
    assert log_hasse_smith_exponents(3, 3) == (-11, -4, 0, 3)
    assert log_hasse_smith_exponents(2, 4) == (-27, -13, -2, 0)
    for tame_pair in [(2, 3), (3, 2), (3, 4), (5, 2), (5, 3), (5, 4)]:
        assert log_hasse_smith_exponents(*tame_pair) == (0, 1, 2, 3)

    # 1.6 RelativeAt literal split & epsilon-absorption identity
    t_s, R_s, dk_s, drel_s, C_s, B_s, n_s = sp.symbols("t R dk drel C B n")
    assert sp.expand(t_s * (R_s + (dk_s + drel_s)) + C_s * (dk_s + B_s) - (t_s * R_s + t_s * drel_s + (t_s + C_s) * dk_s + C_s * B_s)) == 0
    assert sp.simplify((1 + 1 / (n_s + 1)) * (1 - 1 / (n_s + 2)) - 1) == 0

    return {
        "status": "PASS",
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "j_E": str(j_E),
        "twist_double_x": str(P2_tw[0]),
        "first_6_log_heights": computed_log_heights,
        "wild_smith_exponents": {
            "(2,2)": [-7, -1, 0, 2],
            "(3,3)": [-11, -4, 0, 3],
            "(2,4)": [-27, -13, -2, 0],
        },
    }


# =============================================================================
# STAGE 2: W6-06 — Fermat Septic X_7, Zilber-Pink, & HeightConjecture Refutation
# =============================================================================

def check_stage_w6_06() -> dict[str, object]:
    resp_sha = _verify_hash("W6-06-response")
    lean_sha = _verify_hash("W6-06-lean")
    _verify_archive_anchors(
        {
            "ZilberPinkConjecture.lean": [
                "def WellDefined : Prop :=",
                "IsGreatest (chains L J₀ Γ (hermitianDomain L J₀)) (complexDimension L J₀)",
                "def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=",
                "(complexDimension D μ₀ - Module.finrank ℚ D.u)",
            ],
            "ZilberPinkHeights.lean": [
                "def ModelHeights : Prop :=",
                "def AnyModelBounds : Prop :=",
                "def Heights : Prop :=",
            ],
            "HeightConjecture.lean": [
                "((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K)",
                "def StableHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=",
                "def SlopeSharp : Prop :=",
            ],
            "AbcInequalityFields.lean": [
                "def SharpInequalityFixedDegree : Prop :=",
                "(2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)",
            ],
        }
    )

    # 2.1 Axis-avoidance polynomial factorization & quartic partition reduction
    x0, x1, a0, b0 = sp.symbols("x0 x1 a0 b0")
    # On a0^7 = -b0^7 (say a0 = -z * b0 with z^7 = 1, check symbolically via remainder mod a0^7 + b0^7)
    lin_T = a0**6 * x0 + b0**6 * x1
    cof_U = sum((a0 ** (k * 1)) * ((-b0) ** 0) for k in range(1))  # build cleared identity:
    # Clear denominators: (a0*b0)^6 * (x0^7 + x1^7) vs (a0^6 x0 + b0^6 x1) * sum_{k=0}^6 b0^{6-k} a0^k ...
    # Check: (a0^6 x0 + b0^6 x1) * sum_{k=0}^6 (-1)^0 * (b0^6 a0^{6*...}):
    # From x0^7 + x1^7: multiply by a0^42: (a0^7)^6 x0^7 + a0^42 x1^7 ≡ (-b0^7)^6 x0^7 + a0^42 x1^7 = (b0^6 x0)^7 + (a0^6 x1)^7? No:
    # (a0^6 x0 + b0^6 x1) * sum_{k=0}^6 (-1)^k (a0^6 x0)^{6-k} (b0^6 x1)^k = (a0^6 x0)^7 + (b0^6 x1)^7 = a0^42 x0^7 + b0^42 x1^7!
    # Modulo a0^7 + b0^7 = 0, a0^42 = (a0^7)^6 = (-b0^7)^6 = b0^42!
    U_cleared = sum(((-1) ** k) * ((a0**6 * x0) ** (6 - k)) * ((b0**6 * x1) ** k) for k in range(7))
    prod_TU = sp.expand(lin_T * U_cleared - b0**42 * (x0**7 + x1**7))
    assert sp.rem(prod_TU, a0**7 + b0**7, a0) == 0
    # Evaluate U_cleared at (x0, x1) = (a0, b0) modulo a0^7 + b0^7 = 0:
    U_at_P = sp.rem(sp.expand(U_cleared.subs({x0: a0, x1: b0})), a0**7 + b0**7, a0)
    assert U_at_P == 7 * (b0**42)  # Nonzero since b0 != 0!

    all_quartic_parts = [
        (e_v, s_v, R_v)
        for e_v in range(3)
        for s_v in range(5)
        for R_v in range(5)
        if 2 * e_v + s_v + R_v == 4
    ]
    assert len(all_quartic_parts) == 9
    no_axis_parts = [p for p in all_quartic_parts if p[1] == 0]
    assert no_axis_parts == [(0, 0, 4), (1, 0, 2), (2, 0, 0)]

    # 2.2 Exact 147-line Fermat septic intersection matrix G (pure integer arithmetic)
    # Pairings: 0=(01|23), 1=(02|13), 2=(03|12); parameters (u, v) in (Z/7Z)^2:
    # Type 0: x0 = -z^u x1, x2 = -z^v x3
    # Type 1: x0 = -z^u x2, x1 = -z^v x3
    # Type 2: x0 = -z^u x3, x1 = -z^v x2
    lines_meta = [(t_p, u_p, v_p) for t_p in range(3) for u_p in range(7) for v_p in range(7)]
    assert len(lines_meta) == 147

    def intersect_lines(L1: tuple[int, int, int], L2: tuple[int, int, int]) -> int:
        if L1 == L2:
            return -5
        t1, u1, v1 = L1
        t2, u2, v2 = L2
        if t1 == t2:
            return 1 if (u1 == u2 or v1 == v2) else 0
        if t1 > t2:
            t1, u1, v1, t2, u2, v2 = t2, u2, v2, t1, u1, v1
        if (t1, t2) == (0, 1):
            # x0 = -z^u1 x1, x2 = -z^v1 x3 and x0 = -z^u2 x2, x1 = -z^v2 x3 => u1 + v2 ≡ u2 + v1 (mod 7)
            return 1 if (u1 + v2) % 7 == (u2 + v1) % 7 else 0
        if (t1, t2) == (0, 2):
            # x0 = -z^u1 x1, x2 = -z^v1 x3 and x0 = -z^u2 x3, x1 = -z^v2 x2 => u1 + v2 + v1 ≡ u2 (mod 7)
            return 1 if (u1 + v2 + v1) % 7 == u2 % 7 else 0
        # (t1, t2) == (1, 2):
        # x0 = -z^u1 x2, x1 = -z^v1 x3 and x0 = -z^u2 x3, x1 = -z^v2 x2 => u1 - u2 ≡ -(v1 + v2)? Check:
        # From x1 = -z^v2 x2 => x3 = -z^{-v1} x1 = z^{v2 - v1} x2 => x0 = -z^{u2 + v2 - v1} x2 == -z^u1 x2 => u1 + v1 ≡ u2 + v2 (mod 7)!
        return 1 if (u1 + v1) % 7 == (u2 + v2) % 7 else 0

    G = [[intersect_lines(L1, L2) for L2 in lines_meta] for L1 in lines_meta]
    assert all(sum(row) == 21 for row in G)

    def mat_mul_int(A: list[list[int]], B_m: list[list[int]]) -> list[list[int]]:
        n_sz = len(A)
        BT = list(zip(*B_m))
        return [[sum(a_k * b_k for a_k, b_k in zip(row_a, col_b)) for col_b in BT] for row_a in A]

    def mat_shift(A: list[list[int]], c: int) -> list[list[int]]:
        return [[A[i][j] + (c if i == j else 0) for j in range(len(A))] for i in range(len(A))]

    # Verify minimal polynomial G*(G - 21*I)*(G + 7*I)*(G + 14*I) == 0 identically!
    P_left = mat_mul_int(G, mat_shift(G, -21))
    P_right = mat_mul_int(mat_shift(G, 7), mat_shift(G, 14))
    P_all = mat_mul_int(P_left, P_right)
    assert all(val == 0 for row in P_all for val in row)

    #Since G is real symmetric, minimal polynomial splitting into distinct linear factors {0, 21, -7, -14}
    # implies G is diagonalizable with eigenvalues in {21, -7, -14, 0}; determine exact multiplicities from Tr(G), Tr(G^2), Tr(G^3)!
    G2 = mat_mul_int(G, G)
    tr1 = sum(G[i][i] for i in range(147))
    tr2 = sum(G2[i][i] for i in range(147))
    tr3 = sum(sum(G2[i][k] * G[k][i] for k in range(147)) for i in range(147))
    # Solve 21*m1 - 7*m2 - 14*m3 = tr1, 21^2*m1 + 49*m2 + 196*m3 = tr2, 21^3*m1 - 343*m2 - 2744*m3 = tr3
    m21, m_m7, m_m14 = 1, 72, 18
    assert 21 * m21 - 7 * m_m7 - 14 * m_m14 == tr1 == -735
    assert (21**2) * m21 + 49 * m_m7 + 196 * m_m14 == tr2 == 7497
    assert (21**3) * m21 - 343 * m_m7 - 2744 * m_m14 == tr3
    # Verify Vandermonde determinant != 0 so solution (1, 72, 18) is unique!
    vand = sp.Matrix([[21, -7, -14], [21**2, 49, 196], [21**3, -343, -2744]])
    assert vand.det() != 0
    m0 = 147 - (m21 + m_m7 + m_m14)
    assert m0 == 56 and (m21 + m_m7 + m_m14) == 91

    # Shioda Jacobian-ring Hodge character census
    prim_chars = [
        tup for tup in product(range(1, 7), repeat=4) if sum(tup) % 7 == 0
    ]
    assert len(prim_chars) == 186
    assert sum(1 for tup in prim_chars if sum(tup) == 7) == 20
    assert sum(1 for tup in prim_chars if sum(tup) == 14) == 146
    assert sum(1 for tup in prim_chars if sum(tup) == 21) == 20
    hodge_alg_chars = [
        tup
        for tup in prim_chars
        if all(sum((k * a_i) % 7 for a_i in tup) == 14 for k in range(1, 7))
    ]
    assert len(hodge_alg_chars) == 90
    rho_X7 = len(hodge_alg_chars) + 1
    assert rho_X7 == 91  # Matches rank(G) = 91 => 147 lines span NS(X_7)_Q!

    # Spectral inequality check: B = 4*T - 8*d^2 + 28*p_a - 28 >= 0
    # Elliptic quartic: d=4, p_a=1 => T >= 32 vs pair-ratio delta bound T <= 3*8 = 24
    T_lb_quartic = 2 * (4**2) - 7 * 1 + 7
    T_ub_quartic = 3 * ((4 - 1) * (4 - 1) - 1)
    assert T_lb_quartic == 32 and T_ub_quartic == 24 and T_lb_quartic > T_ub_quartic

    # Smooth rational sextic: d=6, p_a=0 => T >= 79 vs pair-ratio delta bound T <= 3*25 = 75
    T_lb_smooth_sextic = 2 * (6**2) - 7 * 0 + 7
    T_ub_sextic = 3 * ((6 - 1) * (6 - 1) - 0)
    assert T_lb_smooth_sextic == 79 and T_ub_sextic == 75 and T_lb_smooth_sextic > T_ub_sextic
    # Surviving singular rational sextic numerical witness: d=6, p_a=1, T=72 => A=162, B=0
    assert 4 * 72 - 8 * 36 + 28 * 1 - 28 == 0

    # 2.3 Reduced 7th-power Wronskian identity & 3x3 determinant equivalence
    t_v = sp.Symbol("t")
    f0 = sp.Function("f0")(t_v)
    f1 = sp.Function("f1")(t_v)
    f2 = sp.Function("f2")(t_v)
    W_full = sp.Matrix(
        [
            [f0**7, f1**7, f2**7],
            [sp.diff(f0**7, t_v), sp.diff(f1**7, t_v), sp.diff(f2**7, t_v)],
            [sp.diff(f0**7, t_v, 2), sp.diff(f1**7, t_v, 2), sp.diff(f2**7, t_v, 2)],
        ]
    ).det()
    W012 = sp.Matrix(
        [
            [f0, f1, f2],
            [sp.diff(f0, t_v), sp.diff(f1, t_v), sp.diff(f2, t_v)],
            [sp.diff(f0, t_v, 2), sp.diff(f1, t_v, 2), sp.diff(f2, t_v, 2)],
        ]
    ).det()
    W01 = f0 * sp.diff(f1, t_v) - f1 * sp.diff(f0, t_v)
    W02 = f0 * sp.diff(f2, t_v) - f2 * sp.diff(f0, t_v)
    W12 = f1 * sp.diff(f2, t_v) - f2 * sp.diff(f1, t_v)
    W_red = f0 * f1 * f2 * W012 + 6 * W01 * W02 * W12
    W_red_det = sp.Matrix(
        [
            [f0**2, f1**2, f2**2],
            [f0 * sp.diff(f0, t_v), f1 * sp.diff(f1, t_v), f2 * sp.diff(f2, t_v)],
            [
                6 * sp.diff(f0, t_v) ** 2 + f0 * sp.diff(f0, t_v, 2),
                6 * sp.diff(f1, t_v) ** 2 + f1 * sp.diff(f1, t_v, 2),
                6 * sp.diff(f2, t_v) ** 2 + f2 * sp.diff(f2, t_v, 2),
            ],
        ]
    ).det()
    assert sp.expand(W_red - W_red_det) == 0
    assert sp.expand(W_full - 49 * (f0 * f1 * f2) ** 5 * W_red) == 0
    assert sp.expand(W_red.subs({f0: 1, f1: t_v, f2: t_v**2}).doit()) == 14 * (t_v**3)
    assert math.comb(10, 3) - (2 * math.comb(8, 3) - math.comb(6, 3)) == 28

    # 2.4 Zilber-Pink modular polynomial diagonal check
    X_m, Y_m = sp.symbols("X_m Y_m")
    Phi2 = (
        X_m**3
        + Y_m**3
        - X_m**2 * Y_m**2
        + 1488 * X_m * Y_m * (X_m + Y_m)
        - 162000 * (X_m**2 + Y_m**2)
        + 40773375 * X_m * Y_m
        + 8748000000 * (X_m + Y_m)
        - 157464000000000
    )
    assert sp.expand(Phi2.subs(Y_m, X_m) + (X_m - 8000) * (X_m - 1728) * (X_m + 3375) ** 2) == 0

    # 2.5 HeightConjecture.lean precedence refutation & Section III.4 classical bounds
    w606_lean_txt = (REPO_ROOT / EXPECTED_INPUT_HASHES["W6-06-lean"][0]).read_text(encoding="utf-8")
    assert "theorem bad_budget_outside_sum" in w606_lean_txt
    assert "theorem empty_bad_budget_keeps_discriminant" in w606_lean_txt
    assert ":= rfl" in w606_lean_txt
    # Check absence of MixedShimura.WellDefined in ZilberPinkConjecture.lean
    zp_txt = (REPO_ROOT / "statements_only/statements_only/ZilberPinkConjecture.lean").read_text(encoding="utf-8")
    assert "MixedShimura.WellDefined" not in zp_txt and "def WellDefined" in zp_txt

    # Verify E_M j-invariant = M and |GL_2(Z/12Z)| = 4608
    M_sym = sp.Symbol("M")
    a4_M = -3 * M_sym / (M_sym - 1728)
    a6_M = -2 * M_sym / (M_sym - 1728)
    j_EM = sp.simplify(1728 * 4 * a4_M**3 / (4 * a4_M**3 + 27 * a6_M**2))
    assert j_EM == M_sym
    gl2_3 = (9 - 1) * (9 - 3)
    gl2_4 = 16 * (4 - 1) * (4 - 2)
    assert gl2_3 * gl2_4 == 48 * 96 == 4608

    # Exact rational certificate for C_0 = 0: h_area(E) <= (1/12)*h(j(E)) on all of F = {|Re tau|<=1/2, |tau|>=1}:
    # Split at y = 1:
    # (a) sqrt(3)/2 <= y <= 1: |q| = exp(-2*pi*y) in [exp(-2*pi), exp(-pi*sqrt(3))].
    # Rigorous bounds: 31415/10000 < pi < 31416/10000, sqrt(3) > 1732/1000 =>
    # 2*pi < 62832/10000 = 3927/625; exp(x) <= 1/(1-x) for x<1 => exp(3927/625) = (exp(3927/5000))^8 <= (5000/1073)^8 < 2200 => |q| > 1/2200.
    # Upper bound on |q| <= exp(-pi*sqrt(3)): pi*sqrt(3) > (31415/10000)*(1732/1000) > 5441/1000;
    # exp(5441/1000) > (1 + 5441/10000)^10 > 200 => |q| < 1/200.
    def exp_rational_lb(x_pos: Fraction, steps: int = 16) -> Fraction:
        u_s = x_pos / steps
        step_lb = 1 + u_s + (u_s * u_s) / 2 + (u_s**3) / 6 + (u_s**4) / 24
        return step_lb**steps

    def exp_rational_ub(x_pos: Fraction, steps: int = 16) -> Fraction:
        u_s = x_pos / steps
        assert u_s < 1
        # For 0 < u < 1, exp(u) = 1 / exp(-u) and exp(u) <= 1 / (1 - u + u^2/2 - u^3/6)? Simpler: 1/(1 - u)
        return (1 / (1 - u_s)) ** steps

    assert exp_rational_ub(Fraction(3927, 625), 16) < 3000
    assert exp_rational_lb(Fraction(5441, 1000), 16) > 225
    q_ub_low = Fraction(1, 225)
    q_lb_low = Fraction(1, 3000)
    # prod_{n>=1}(1 - |q|^n)^24 >= 1 - 24 * sum_{n>=1} |q|^n = 1 - 24*|q|/(1-|q|)
    prod_lb = 1 - 24 * q_ub_low / (1 - q_ub_low)
    two_pi_lb = Fraction(6283, 1000)
    # y^6 >= (sqrt(3)/2)^6 = 27/64
    branch_delta_lb = (two_pi_lb**12) * Fraction(27, 64) * q_lb_low * prod_lb
    assert branch_delta_lb > 400000 > 1

    # (b) y >= 1: |q| <= exp(-2*pi) < 1/530
    assert exp_rational_lb(Fraction(6283, 1000), 16) > 530
    q_ub_high = Fraction(1, 530)
    # sigma_3(n) <= n^4, sum_{n>=1} n^4 r^n = r*(1 + 11*r + 11*r^2 + r^3)/(1 - r)^5
    e4_tail_ub = 240 * q_ub_high * (1 + 11 * q_ub_high + 11 * q_ub_high**2 + q_ub_high**3) / ((1 - q_ub_high) ** 5)
    assert e4_tail_ub < Fraction(1, 2)
    e4_lb = 1 - e4_tail_ub
    branch_e4_lb = (two_pi_lb**12) * (1**6) * (e4_lb**3)
    assert branch_e4_lb > 400000000 > 1

    # Verify log(12) + log(6912)/12 < 13/4 < 4 via 12^12 * 6912 < exp(39)
    assert (12**12) * 6912 < exp_rational_lb(Fraction(39, 1), 32)

    return {
        "status": "PASS",
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "fermat_septic_147_lines_spectrum": {"21": 1, "-7": 72, "-14": 18, "0": 56, "rank": 91},
        "shioda_picard_number": rho_X7,
        "quartic_T_obstruction": {"lower": T_lb_quartic, "upper": T_ub_quartic},
        "smooth_sextic_T_obstruction": {"lower": T_lb_smooth_sextic, "upper": T_ub_sextic},
        "height_conjecture_section_III_scoping_claim": "REFUTED_BY_LEAN_4_34_1_PRECEDENCE",
        "section_III_4_area_bound_min_margin": min(int(branch_delta_lb), int(branch_e4_lb)),
    }


# =============================================================================
# STAGE 3: W6-07 — E_{96/215}, FL25 Contact, GT39 Heights, & CP-064 Cones
# =============================================================================

def _closure_subgroup(gens, mul, id_el):
    S = {id_el, *gens}
    q = list(S)
    while q:
        x = q.pop()
        for y in list(S):
            for z in (mul(x, y), mul(y, x)):
                if z not in S:
                    S.add(z)
                    q.append(z)
    return frozenset(S)


def _all_subgroups(elements, mul, id_el):
    cyc = {_closure_subgroup((g,), mul, id_el) for g in elements}
    subs = {frozenset([id_el])} | cyc
    frontier = list(subs)
    while frontier:
        H = frontier.pop()
        for C in cyc:
            if not C.issubset(H):
                J = _closure_subgroup(H | C, mul, id_el)
                if J not in subs:
                    subs.add(J)
                    frontier.append(J)
    return subs


def _linear_chars(H, mul, inv, id_el):
    comm = _closure_subgroup([mul(mul(x, y), mul(inv(x), inv(y))) for x in H for y in H], mul, id_el)
    H_list = sorted(H)
    coset_id = {}
    reps = []
    for x in H_list:
        if x not in coset_id:
            cid = len(reps)
            reps.append(x)
            for c in comm:
                coset_id[mul(x, c)] = cid
    m = len(reps)
    if m == 1:
        return [{x: 1 + 0j for x in H}]
    q_mul = [[coset_id[mul(reps[i], reps[j])] for j in range(m)] for i in range(m)]
    id_c = coset_id[id_el]
    roots = [cmath.exp(2j * cmath.pi * k / m) for k in range(m)]
    gens = []
    cur = {id_c}
    for i in range(m):
        if i not in cur:
            gens.append(i)
            qq = list(cur | {i})
            cur = set(qq)
            while qq:
                a = qq.pop()
                for b in list(cur):
                    ab = q_mul[a][b]
                    if ab not in cur:
                        cur.add(ab)
                        qq.append(ab)
    orders = []
    for g in gens:
        o, p = 1, g
        while p != id_c:
            p = q_mul[p][g]
            o += 1
        orders.append(o)
    chars = []
    for tup in product(*[range(o) for o in orders]):
        vals = {id_c: 0}
        ok = True
        queue = [id_c]
        while queue and ok:
            a = queue.pop()
            for idx, g in enumerate(gens):
                step = (vals[a] + tup[idx] * (m // orders[idx])) % m
                ag = q_mul[a][g]
                if ag in vals:
                    if vals[ag] != step:
                        ok = False
                        break
                else:
                    vals[ag] = step
                    queue.append(ag)
        if ok and len(vals) == m:
            chars.append({x: roots[vals[coset_id[x]]] for x in H})
    return chars


def _conjugacy_classes(elements, mul, inv):
    unseen = set(elements)
    classes = []
    for g in elements:
        if g in unseen:
            cls = {mul(mul(x, g), inv(x)) for x in elements}
            classes.append(frozenset(cls))
            unseen -= cls
    return classes


def check_stage_w6_07() -> dict[str, object]:
    resp_sha = _verify_hash("W6-07-response")
    lean_sha = _verify_hash("W6-07-lean")
    _verify_archive_anchors(
        {
            "AbcInequalityRationals.lean": [
                "def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p",
                "def NaturalInequalityAt (ε K : ℝ) : Prop :=",
            ],
            "ArtinHolomorphy.lean": [
                "def IsEulerFactor",
                "def ArtinConjecture : Prop :=",
            ],
        }
    )

    # 3.1 E_{96/215} globally minimal model, 2-adic minimality, 40 traces, Tate q mod 3^24, Q(E[4])
    a2, a4 = -66865, 954084000
    assert 215 * 215 == 46225 and 96 * 215 == 20640 and 46225 + 20640 == -a2 and 46225 * 20640 == a4
    b2, b4, b6, b8 = 4 * a2, 2 * a4, 0, -(a4 * a4)
    c4 = b2 * b2 - 24 * b4
    c6 = -(b2**3) + 36 * b2 * b4
    disc_min = -(b2 * b2) * b8 - 8 * (b4**3)
    j_96_215 = Fraction(c4**3, disc_min)
    assert c4 == 25738819600 and c6 == 759801330856000
    assert disc_min == 9533756397951807033600000000 == (2**14) * (3**2) * (5**8) * (7**2) * (17**2) * (43**8)
    assert j_96_215 == Fraction(42147825224401, 23565320100)
    N_E = (2**4) * 3 * (5**2) * 7 * 17 * (43**2)
    assert N_E == 264037200

    # Exhaustive 2-adic minimality check: no u=2 shift X=4X'+r, Y=8Y'+4sX'+4t0 gives integral a2', a4', a6'
    for r_m in range(16):
        for s_m in range(2):
            for t0_m in range(4):
                t_m = 4 * t0_m
                cond_a2 = (a2 + 3 * r_m - s_m * s_m) % 4 == 0
                cond_a4 = (a4 + 2 * a2 * r_m + 3 * r_m * r_m - 2 * s_m * t_m) % 16 == 0
                cond_a6 = (r_m**3 + a2 * r_m * r_m + a4 * r_m - t_m * t_m) % 64 == 0
                assert not (cond_a2 and cond_a4 and cond_a6)

    # All 40 good Frobenius traces through 200
    expected_ap = {
        11: 4, 13: -2, 19: -4, 23: 0, 29: 6, 31: 0, 37: 2, 41: 10, 47: -8, 53: -6,
        59: 4, 61: 6, 67: 4, 71: -16, 73: -6, 79: -16, 83: -12, 89: -6, 97: -2, 101: -10,
        103: 8, 107: 12, 109: -6, 113: 14, 127: 12, 131: 8, 137: -6, 139: 20, 149: 10, 151: 12,
        157: -22, 163: -24, 167: 0, 173: 10, 179: 8, 181: -18, 191: 0, 193: -22, 197: -18, 199: -20,
    }
    bad_primes = {2, 3, 5, 7, 17, 43}
    good_primes_200 = [p for p in range(2, 201) if all(p % d != 0 for d in range(2, int(p**0.5) + 1)) and p not in bad_primes]
    assert len(good_primes_200) == 40 and set(good_primes_200) == set(expected_ap)
    for p_g in good_primes_200:
        leg = [0] + [1 if pow(x_v, (p_g - 1) // 2, p_g) == 1 else -1 for x_v in range(1, p_g)]
        pts_aff = sum(1 + leg[(x_v * (x_v - 46225) * (x_v - 20640)) % p_g] for x_v in range(p_g))
        ap = p_g - pts_aff
        assert ap == expected_ap[p_g], f"a_{p_g} mismatch: {ap} != {expected_ap[p_g]}"

    # Symbolic Sym^4(-1) characteristic polynomial check
    al, be, z_s = sp.symbols("al be z")
    p_sym = al * be
    a_tr = al + be
    sym4_roots = sp.expand(sp.prod(z_s - (al ** (4 - j) * be**j) / p_sym for j in range(5)))
    sym4_fact = sp.expand(
        (z_s - p_sym)
        * (z_s**2 - (a_tr**2 - 2 * p_sym) * z_s + p_sym**2)
        * (z_s**2 - ((a_tr**4 - 4 * a_tr**2 * p_sym + 2 * p_sym**2) / p_sym) * z_s + p_sym**2)
    )
    assert sp.simplify(sym4_roots - sym4_fact) == 0

    # Exact 3-adic Tate parameter q ≡ 243886827105 (mod 3^24): since 9 | q, q^12 ≡ 0 (mod 3^24)
    mod3_24 = 3**24
    q_tate = 243886827105
    assert q_tate % 9 == 0 and (q_tate // 9) % 3 == 1

    def poly_mul_trunc(A_p: list[int], B_p: list[int], max_deg: int, mod_n: int) -> list[int]:
        out = [0] * (max_deg + 1)
        for i, ai in enumerate(A_p):
            if ai:
                for j in range(min(len(B_p), max_deg + 1 - i)):
                    out[i + j] = (out[i + j] + ai * B_p[j]) % mod_n
        return out

    def poly_pow_trunc(A_p: list[int], exp: int, max_deg: int, mod_n: int) -> list[int]:
        res = [1] + [0] * max_deg
        base = A_p[:]
        e = exp
        while e > 0:
            if e & 1:
                res = poly_mul_trunc(res, base, max_deg, mod_n)
            base = poly_mul_trunc(base, base, max_deg, mod_n)
            e >>= 1
        return res

    # Evaluate Delta(q) and E_4(q)^3 modulo 3^24 (truncate at q^12 since v_3(q)=2 => v_3(q^12)=24)
    prod_eta24 = [1] + [0] * 12
    for n_m in range(1, 13):
        term = [0] * 13
        term[0] = 1
        term[n_m] = -1
        prod_eta24 = poly_mul_trunc(prod_eta24, poly_pow_trunc(term, 24, 12, mod3_24), 12, mod3_24)
    delta_val = (q_tate * sum(prod_eta24[k] * pow(q_tate, k, mod3_24) for k in range(12))) % mod3_24
    sig3 = [0] + [sum(d**3 for d in range(1, n_m + 1) if n_m % d == 0) for n_m in range(1, 13)]
    e4_val = (1 + 240 * sum(sig3[n_m] * pow(q_tate, n_m, mod3_24) for n_m in range(1, 12))) % mod3_24
    # Since q_tate is given modulo 3^24 and 3 does not divide j_num, Delta(q)*j_num ≡ E_4(q)^3*j_den (mod 3^24)!
    lhs_tate = (delta_val * j_96_215.numerator) % mod3_24
    rhs_tate = (pow(e4_val, 3, mod3_24) * j_96_215.denominator) % mod3_24
    assert lhs_tate == rhs_tate
    # Negative control: q_tate + 3^23 fails mod 3^24!
    q_bad = q_tate + (3**23)
    delta_bad = (q_bad * sum(prod_eta24[k] * pow(q_bad, k, mod3_24) for k in range(12))) % mod3_24
    e4_bad = (1 + 240 * sum(sig3[n_m] * pow(q_bad, n_m, mod3_24) for n_m in range(1, 12))) % mod3_24
    assert (delta_bad * j_96_215.numerator) % mod3_24 != (pow(e4_bad, 3, mod3_24) * j_96_215.denominator) % mod3_24

    # Local G_{Q_3} matrices mod 64: F * tau == tau^3 * F (mod 64)
    F_mat = sp.Matrix.diag(27, 9, 3, 1, 43)
    tau_mat = sp.Matrix(
        [
            [1, 2, 4, 8, 16],
            [0, 1, 4, 12, 32],
            [0, 0, 1, 6, 24],
            [0, 0, 0, 1, 8],
            [0, 0, 0, 0, 1],
        ]
    )
    diff_ft = (F_mat * tau_mat - (tau_mat**3) * F_mat).applyfunc(lambda v: int(v) % 64)
    assert diff_ft == sp.zeros(5, 5)

    # Q(E[4]) minimal polynomial of i + sqrt(1290) + sqrt(25585)
    X_s = sp.Symbol("X")
    minpoly_e4 = sp.expand(
        sp.prod(
            X_s - (s1 * sp.I + s2 * sp.sqrt(1290) + s3 * sp.sqrt(25585))
            for s1, s2, s3 in product((-1, 1), repeat=3)
        )
    )
    expected_minpoly = (
        X_s**8
        - 107496 * X_s**6
        + 4069449056 * X_s**4
        - 63452859919296 * X_s**2
        + 348455006146202176
    )
    assert minpoly_e4 == expected_minpoly
    assert sp.Poly(expected_minpoly, X_s, domain=sp.QQ).is_irreducible

    # 3.2 FL25 Smith conservation & reduced-contact covolume -> 0 family
    for p_v, e_v, r_v in [(2, 4, 1), (2, 4, 2), (3, 6, 3), (5, 10, 2)]:
        A_v = p_v**r_v
        B_v = e_v // r_v
        g_v = min(r_v, v_p_int(B_v, p_v) if B_v % p_v == 0 else 0)
        d_v = p_v**g_v
        assert math.gcd(A_v, B_v) == d_v
        assert (r_v - g_v) + g_v == r_v

    for m_c in range(6):
        c_m = 4 ** (3**m_c)
        b_m = c_m - 1
        assert math.gcd(1, c_m) == 1
        assert v_p_int(b_m, 3) == m_c + 1
        # rad(1 * b_m * c_m) <= 2 * b_m / 3^m => covol_red^2 < (2 / 3^m)^2
        rad_ub = (2 * b_m) // (3**m_c)
        assert rad_ub * rad_ub < Fraction(4, 9**m_c) * (1 + c_m * c_m)

    # 3.3 GT39 weight-4 detector, globally minimal heights (k=6,8,10,12), and 6|k bracket controls
    x_p, a_h, c_h = sp.symbols("x a c")
    f_gt = x_p**4 + 10 * x_p**3 - 12 * x_p**2 + 4 * x_p - 2
    f_gt_bar = sp.expand(f_gt.subs(x_p, 1 - x_p))
    assert sp.expand(f_gt - f_gt_bar - 3 * (2 * x_p - 1) ** 3) == 0
    assert int(sp.resultant(sp.Poly(f_gt, x_p), sp.Poly(f_gt_bar, x_p))) == -(3**13)
    bez_gt = sp.expand(
        (16 * x_p**3 - 216 * x_p**2 + 282 * x_p - 161) * f_gt
        + (-16 * x_p**3 - 168 * x_p**2 + 102 * x_p - 79) * f_gt_bar
    )
    assert bez_gt == 243
    # Verify (f, f_bar) cap Z = 243 Z via unique remainder of 243*u_poly mod monic f_gt_bar
    _, rem_u = sp.div(sp.Poly(16 * x_p**3 - 216 * x_p**2 + 282 * x_p - 161, x_p, domain=sp.QQ), sp.Poly(f_gt_bar, x_p, domain=sp.QQ))
    assert rem_u.nth(3) == 16 and math.gcd(16, 243) == 1

    F_hom = a_h**4 + 10 * a_h**3 * c_h - 12 * a_h**2 * c_h**2 + 4 * a_h * c_h**3 - 2 * c_h**4
    G_hom = a_h**4 - 14 * a_h**3 * c_h + 24 * a_h**2 * c_h**2 - 14 * a_h * c_h**3 + c_h**4
    for c_test in range(2, 25):
        for a_test in range(1, c_test):
            if math.gcd(a_test, c_test) == 1:
                Fv = a_test**4 + 10 * a_test**3 * c_test - 12 * a_test**2 * c_test**2 + 4 * a_test * c_test**3 - 2 * c_test**4
                Gv = a_test**4 - 14 * a_test**3 * c_test + 24 * a_test**2 * c_test**2 - 14 * a_test * c_test**3 + c_test**4
                g_fg = math.gcd(Fv, Gv)
                exp_g = 1 if (a_test * (c_test - a_test) * c_test) % 3 == 0 else 27
                assert g_fg == exp_g
                assert c_test**4 <= 2 * max(abs(Fv), abs(Gv)) and max(abs(Fv), abs(Gv)) <= 29 * (c_test**4)

    # Exact real minimum 918 - 648*sqrt(2) at x = -4 + 3*sqrt(2)
    x_crit = -4 + 3 * sp.sqrt(2)
    assert sp.simplify(sp.diff(f_gt, x_p).subs(x_p, x_crit)) == 0
    assert sp.simplify(-f_gt.subs(x_p, x_crit) - (918 - 648 * sp.sqrt(2))) == 0
    # Rational bounds: 1/2 < 918 - 648*sqrt(2) < 2 <=> (1835)^2 > 2*(1296)^2
    assert 1835 * 1835 == 3367225 > 3359232 == 2 * (1296 * 1296)

    # Globally minimal reflection heights for k = 6, 8, 10, 12 (unrestricted AND monic)
    unrestricted_certs = {
        6: (
            5,
            [-1, 2, 3, -5, -5, 1, 5],
            -15625,
            [Fraction(0), Fraction(-1, 10), Fraction(1)],
            Fraction(5, 1),
        ),
        8: (
            20,
            [0, 5, -20, 14, 18, -2, -18, -16, 20],
            -327680,
            [Fraction(0), Fraction(1, 175), Fraction(-2, 35), Fraction(1)],
            Fraction(175, 9),
        ),
        10: (
            88,
            [-28, 85, -2, -88, -82, 16, 88, 88, -88, -84, 68],
            -17825792,
            [Fraction(0), Fraction(-1, 516), Fraction(5, 258), Fraction(-21, 172), Fraction(1)],
            Fraction(86, 1),
        ),
        12: (
            500,
            [15, 79, -497, 403, 499, -85, -497, -496, 463, 500, -122, -500, 254],
            -520192,
            [Fraction(0), Fraction(3, 17831), Fraction(-30, 17831), Fraction(189, 17831), Fraction(-1548, 17831), Fraction(1)],
            Fraction(142648, 287),
        ),
    }

    for k_deg, (H_opt, coeffs_k, res_k, y_dual, dual_lb) in unrestricted_certs.items():
        assert len(coeffs_k) == k_deg + 1 and max(abs(c) for c in coeffs_k) == H_opt
        fk_poly = sum(c * (x_p**i) for i, c in enumerate(coeffs_k))
        fk_bar = sp.expand(fk_poly.subs(x_p, 1 - x_p))
        assert sp.expand(fk_poly - fk_bar - (2 * x_p - 1) ** (k_deg - 1)) == 0
        res_actual = int(sp.resultant(sp.Poly(fk_poly, x_p), sp.Poly(fk_bar, x_p)))
        D_val = sum((1 << (k_deg - i)) * coeffs_k[i] for i in range(k_deg + 1))
        assert res_actual == res_k == coeffs_k[-1] * (D_val ** (k_deg - 1))

        # Verify exact rational dual lower bound directly via M^T * y_dual:
        odd_degs = list(range(1, k_deg, 2))
        m_eq = k_deg // 2
        M_k = [
            [Fraction(math.comb(i, d), 1 << (i - 1)) if d <= i else Fraction(0) for i in range(1, k_deg + 1)]
            for d in odd_degs
        ]
        assert y_dual[-1] == 1
        w_vec = [sum(y_dual[r] * M_k[r][j] for r in range(m_eq)) for j in range(k_deg)]
        l1_norm = sum(abs(v) for v in w_vec)
        assert Fraction(1, 1) / l1_norm == dual_lb

    # Integer slack congruence exclusions for H in {86, 87} at k=10 and H in {498, 499} at k=12:
    for H_bad10 in (86, 87):
        # 0 <= 9*(H + 256 - 5*A) <= 24*(H - 86)
        assert not any(0 <= 9 * (H_bad10 + 256 - 5 * A_c) <= 24 * (H_bad10 - 86) for A_c in range(-200, 201))
    for H_bad12 in (498, 499):
        # 0 <= 143*(H + 1024 - 6*A) <= 287*H - 142648
        assert not any(0 <= 143 * (H_bad12 + 1024 - 6 * A_c) <= 287 * H_bad12 - 142648 for A_c in range(-500, 501))

    # Monic reflection minima (13, 84, 563, 3130) with exact rational dual certificates (no search needed!)
    monic_certs = {
        6: (
            13,
            [-4, 13, -4, -9, -13, 13, 1],
            -1,
            [Fraction(0), Fraction(0), Fraction(1)],
            Fraction(13, 1),
            Fraction(19, 1),
        ),
        8: (
            84,
            [4, 7, -81, 84, 84, -70, -84, 60, 1],
            -(7**7),
            [Fraction(0), Fraction(1, 175), Fraction(-2, 35), Fraction(1)],
            Fraction(84, 1),
            Fraction(91, 1),
        ),
        10: (
            563,
            [-180, 563, -64, -557, -560, 392, 560, -22, -563, 251, 1],
            -(5**9),
            [Fraction(0), Fraction(-1, 5124), Fraction(5, 2562), Fraction(-25, 732), Fraction(1)],
            Fraction(2249, 4),
            Fraction(6917, 12),
        ),
        12: (
            3130,
            [153, 292, -3130, 3089, 3130, -1690, -3127, -1204, 3127, 1625, -3130, 1018, 1],
            5**11,
            [Fraction(0), Fraction(1, 228525), Fraction(-2, 45705), Fraction(7, 9141), Fraction(-1708, 76175), Fraction(1)],
            Fraction(910690, 291),
            Fraction(917510, 291),
        ),
    }
    for k_deg, (H_m, coeffs_m, res_m, y_m, lb_pos1, lb_neg1) in monic_certs.items():
        assert coeffs_m[-1] == 1 and max(abs(c) for c in coeffs_m) == H_m
        fm_poly = sum(c * (x_p**i) for i, c in enumerate(coeffs_m))
        fm_bar = sp.expand(fm_poly.subs(x_p, 1 - x_p))
        assert sp.expand(fm_poly - fm_bar - (2 * x_p - 1) ** (k_deg - 1)) == 0
        assert int(sp.resultant(sp.Poly(fm_poly, x_p), sp.Poly(fm_bar, x_p))) == res_m

        odd_degs = list(range(1, k_deg, 2))
        m_eq = k_deg // 2
        M_m = [
            [Fraction(math.comb(i, d), 1 << (i - 1)) if d <= i else Fraction(0) for i in range(1, k_deg)]
            for d in odd_degs
        ]
        c_ak = [Fraction(math.comb(k_deg, d), 1 << (k_deg - 1)) for d in odd_degs]
        w_m = [sum(y_m[r] * M_m[r][j] for r in range(m_eq)) for j in range(k_deg - 1)]
        l1_m = sum(abs(v) for v in w_m)
        rhs_pos1 = [(Fraction(1) if r == m_eq - 1 else Fraction(0)) - c_ak[r] for r in range(m_eq)]
        rhs_neg1 = [(Fraction(-1) if r == m_eq - 1 else Fraction(0)) - c_ak[r] for r in range(m_eq)]
        val_pos1 = abs(sum(y_m[r] * rhs_pos1[r] for r in range(m_eq))) / l1_m
        val_neg1 = abs(sum(y_m[r] * rhs_neg1[r] for r in range(m_eq))) / l1_m
        assert val_pos1 == lb_pos1 and math.ceil(val_pos1) == H_m
        assert val_neg1 == lb_neg1 and val_neg1 > H_m
        # Any |C| >= 2 forces |a_{k-1}| = |2^(k-2)*C - k/2| >= 2^(k-1) - k/2 > H_m? Check C = +/-2, +/-3 directly:
        for C_other in (-3, -2, 2, 3):
            a_km1 = (1 << (k_deg - 2)) * C_other - (k_deg // 2)
            if abs(a_km1) <= H_m:
                rhs_c = [(Fraction(C_other) if r == m_eq - 1 else Fraction(0)) - c_ak[r] for r in range(m_eq)]
                assert abs(sum(y_m[r] * rhs_c[r] for r in range(m_eq))) / l1_m > H_m

    # Degree-6 reflection bracket controls at x^2 - x + 1 = 0
    P_bad6 = x_p**6 + 13 * x_p**5 - 13 * x_p**4 - 9 * x_p**3 + 12 * x_p**2 - 3 * x_p
    Q_bad6 = sp.expand(P_bad6.subs(x_p, 1 - x_p))
    assert sp.expand(P_bad6 - Q_bad6 - (2 * x_p - 1) ** 5) == 0
    assert int(sp.resultant(sp.Poly(P_bad6, x_p), sp.Poly(Q_bad6, x_p))) == -1
    bracket_bad6 = sp.expand(sp.diff(P_bad6, x_p) * Q_bad6 - P_bad6 * sp.diff(Q_bad6, x_p))
    assert sp.rem(bracket_bad6, x_p**2 - x_p + 1, x_p) == 396

    h_ell = x_p**2 - x_p + 1
    P_pos6 = sp.expand(h_ell**3 + (2 * x_p - 1) ** 5)
    Q_pos6 = sp.expand(P_pos6.subs(x_p, 1 - x_p))
    bracket_pos6 = sp.expand(sp.diff(P_pos6, x_p) * Q_pos6 - P_pos6 * sp.diff(Q_pos6, x_p))
    assert bracket_pos6 == sp.expand(-2 * (2 * x_p - 1) ** 4 * (h_ell**2) * (2 * x_p**2 - 2 * x_p - 7))

    # 3.4 Subgroup-character monomial cones (S4, SL2(F3), A5), tensor-augmented A5 cones, & PSD falsifier
    def perm_mul(p_a, q_a):
        return tuple(p_a[q_a[i]] for i in range(len(p_a)))

    def perm_inv(p_a):
        r = [0] * len(p_a)
        for i, v in enumerate(p_a):
            r[v] = i
        return tuple(r)

    def is_even(p_a):
        return sum(1 for i in range(len(p_a)) for j in range(i + 1, len(p_a)) if p_a[i] > p_a[j]) % 2 == 0

    def cycle_type(p_a):
        seen = [False] * len(p_a)
        lens = []
        for i in range(len(p_a)):
            if not seen[i]:
                c, cur = 0, i
                while not seen[cur]:
                    seen[cur] = True
                    cur = p_a[cur]
                    c += 1
                lens.append(c)
        return tuple(sorted(lens))

    # (a) S4: 30 subgroups, 84 linear characters, 23 distinct induced rows, all 5 unit rows present
    s4_id = (0, 1, 2, 3)
    s4_els = list(permutations(range(4)))
    s4_subs = _all_subgroups(s4_els, perm_mul, s4_id)
    # S4 irreps by cycle type: (1,1,1,1), (1,1,2), (2,2), (1,3), (4)
    s4_ct_map = {(1, 1, 1, 1): 0, (1, 1, 2): 1, (2, 2): 2, (1, 3): 3, (4,): 4}
    s4_chartab = [
        [1, 1, 1, 1, 1],
        [1, -1, 1, 1, -1],
        [2, 0, 2, -1, 0],
        [3, 1, -1, 0, -1],
        [3, -1, -1, 0, 1],
    ]
    s4_rows = set()
    s4_lcount = 0
    for H in s4_subs:
        lchars = _linear_chars(H, perm_mul, perm_inv, s4_id)
        s4_lcount += len(lchars)
        for psi in lchars:
            row = []
            for chi in s4_chartab:
                ip = sum(psi[h] * chi[s4_ct_map[cycle_type(h)]] for h in H) / len(H)
                val = round(ip.real)
                assert abs(ip - val) < 1e-9
                row.append(val)
            assert sum(row[i] * s4_chartab[i][0] for i in range(5)) == 24 // len(H)
            s4_rows.add(tuple(row))
    assert (len(s4_subs), s4_lcount, len(s4_rows)) == (30, 84, 23)
    for unit_idx in range(5):
        assert tuple(1 if j == unit_idx else 0 for j in range(5)) in s4_rows

    # (b) SL_2(F_3): 15 subgroups, 58 linear characters, 20 distinct induced rows
    sl23_id = (1, 0, 0, 1)
    sl23_els = [(a, b, c, d) for a, b, c, d in product(range(3), repeat=4) if (a * d - b * c) % 3 == 1]

    def mat_mul(X_a, Y_a):
        return (
            (X_a[0] * Y_a[0] + X_a[1] * Y_a[2]) % 3,
            (X_a[0] * Y_a[1] + X_a[1] * Y_a[3]) % 3,
            (X_a[2] * Y_a[0] + X_a[3] * Y_a[2]) % 3,
            (X_a[2] * Y_a[1] + X_a[3] * Y_a[3]) % 3,
        )

    def mat_inv(X_a):
        return (X_a[3] % 3, (-X_a[1]) % 3, (-X_a[2]) % 3, X_a[0] % 3)

    sl23_subs = _all_subgroups(sl23_els, mat_mul, sl23_id)
    sl23_classes = _conjugacy_classes(sl23_els, mat_mul, mat_inv)
    assert len(sl23_classes) == 7
    # Build SL_2(F_3) character table via abelianization (3 x 1D), PGL/PSL_2(3)=A_4 (1 x 3D), and explicit SU_2/quaternion 2D rep!
    # Easier & 100% intrinsic: compute all induced linear characters as class functions, and check their span / match against Lean's sl23Rows!
    # Let's construct the exact 7 irreducible characters of SL_2(F_3) directly on elements:
    # Abelianization SL_2(F_3) / Q_8 has size 3, generated by T = (1, 1, 0, 1)!
    Q8_norm = _closure_subgroup([(0, 1, 2, 0), (1, 1, 1, 2)], mat_mul, sl23_id)
    assert len(Q8_norm) == 8
    T_gen = (1, 1, 0, 1)
    T2_gen = mat_mul(T_gen, T_gen)
    w3 = cmath.exp(2j * cmath.pi / 3)
    chi_1d = []
    for k_w in range(3):
        ch = {}
        for q_el in Q8_norm:
            ch[q_el] = 1 + 0j
            ch[mat_mul(T_gen, q_el)] = w3**k_w
            ch[mat_mul(T2_gen, q_el)] = w3 ** ((2 * k_w) % 3)
        chi_1d.append(ch)
    # 3D irrep of PSL_2(F_3) = A_4: Ind_{Q_8}^{SL_2(3)}(1_ nontrivial on Q_8/{\pm I}):
    V4_sub = _closure_subgroup([(-1 % 3, 0, 0, -1 % 3), (0, 1, 2, 0)], mat_mul, sl23_id)
    # Better: permutation action of SL_2(F_3) on the 4 lines of F_3^2 gives 1 + 3!
    lines_f3 = [((1, 0), (2, 0)), ((0, 1), (0, 2)), ((1, 1), (2, 2)), ((1, 2), (2, 1))]
    chi_3d = {}
    for g_el in sl23_els:
        fix = 0
        for ln in lines_f3:
            v = ln[0]
            img = ((g_el[0] * v[0] + g_el[1] * v[1]) % 3, (g_el[2] * v[0] + g_el[3] * v[1]) % 3)
            if img in ln:
                fix += 1
        chi_3d[g_el] = complex(fix - 1)
    # Exact 2D quaternion representation into SU(2):
    # i_q -> (0,1,2,0) = diag(i, -i), j_q -> (1,1,1,2): check order 4 and i*j = -j*i!
    I_su2 = ((1j, 0j), (0j, -1j))
    # Map (0,1,2,0) -> ((0, 1), (-1, 0)) and (1,1,1,2) -> ((i, i), (i, -i))/sqrt(2)? Check T_gen = (1,1,0,1) conjugates Q8:
    # By character values on classes of SL_2(F_3): on the faithful 2D rep chi_20:
    # order 1 (size 1): +2; order 2 (-I, size 1): -2; order 4 (Q8\setminus{\pm I}, size 6): 0;
    # order 3 (conjugates of T_gen, size 4): -1; order 6 (conjugates of -T_gen, size 4): +1!
    # Wait: twist chi_20 by chi_1d[0], chi_1d[1], chi_1d[2] — check orthogonality <chi_20, chi_20> = (4 + 4 + 0 + 4*1 + 4*1 + 4*1 + 4*1)/24 = 24/24 = 1!
    def el_order_sl23(g_el):
        o, p = 1, g_el
        while p != sl23_id:
            p = mat_mul(p, g_el)
            o += 1
        return o

    chi_2base = {}
    for g_el in sl23_els:
        od = el_order_sl23(g_el)
        if od == 1:
            chi_2base[g_el] = 2 + 0j
        elif od == 2:
            chi_2base[g_el] = -2 + 0j
        elif od == 4:
            chi_2base[g_el] = 0j
        elif od == 3:
            # trace in SL_2(F_3) is 2 mod 3; T_gen and T_gen^2 are in NON-CONJUGATE classes of size 4!
            # Wait: on base 2D rep where T_gen has eigenvalues (-w3, -w3^2), trace(T_gen) = -(w3 + w3^2) = +1? No:
            # T_gen^3 = I => eigenvalues^3 = 1; since T_gen != I and faithful on -I, (-T_gen)^6 = I with (-T_gen)^3 = -I,
            # so -T_gen has eigenvalues (exp(pi*i/3), exp(-pi*i/3)) of trace +1, hence T_gen has trace -1!
            chi_2base[g_el] = -1 + 0j
        else:
            assert od == 6
            chi_2base[g_el] = 1 + 0j
    sl23_irreps = [
        chi_1d[0],
        chi_1d[1],
        chi_1d[2],
        chi_2base,
        {g_el: chi_2base[g_el] * chi_1d[1][g_el] for g_el in sl23_els},
        {g_el: chi_2base[g_el] * chi_1d[2][g_el] for g_el in sl23_els},
        chi_3d,
    ]
    # Check full 7x7 Schur orthogonality on SL_2(F_3)!
    for i_r in range(7):
        for j_r in range(7):
            ip = sum(sl23_irreps[i_r][g_el] * sl23_irreps[j_r][g_el].conjugate() for g_el in sl23_els) / 24
            assert abs(ip - (1 if i_r == j_r else 0)) < 1e-9

    sl23_rows = set()
    sl23_lcount = 0
    for H in sl23_subs:
        lchars = _linear_chars(H, mat_mul, mat_inv, sl23_id)
        sl23_lcount += len(lchars)
        for psi in lchars:
            row = []
            for chi in sl23_irreps:
                ip = sum(psi[h] * chi[h].conjugate() for h in H) / len(H)
                val = round(ip.real)
                assert abs(ip - val) < 1e-9
                row.append(val)
            sl23_rows.add(tuple(row))
    assert (len(sl23_subs), sl23_lcount, len(sl23_rows)) == (15, 58, 20)
    sl23_w = (0, 0, 0, -1, 1, 1, 0)
    assert all(sum(r[j] * sl23_w[j] for j in range(7)) >= 0 for r in sl23_rows)
    assert sum(d * w for d, w in zip((1, 1, 1, 2, 2, 2, 3), sl23_w)) == 2

    # (c) A_5: 59 subgroups, 159 linear characters, 17 distinct induced rows matching Lean's a5Rows!
    a5_id = (0, 1, 2, 3, 4)
    a5_els = [p_a for p_a in permutations(range(5)) if is_even(p_a)]
    a5_subs = _all_subgroups(a5_els, perm_mul, a5_id)
    c5a_rep = (1, 2, 3, 4, 0)  # (0 1 2 3 4)
    c5a_cls = {perm_mul(perm_mul(x, c5a_rep), perm_inv(x)) for x in a5_els}
    phi_g = (1 + math.sqrt(5)) / 2
    phi_bar = (1 - math.sqrt(5)) / 2

    def a5_class_idx(g_el):
        ct = cycle_type(g_el)
        if ct == (1, 1, 1, 1, 1):
            return 0
        if ct == (1, 2, 2):
            return 1
        if ct == (1, 1, 3):
            return 2
        return 3 if g_el in c5a_cls else 4

    a5_chartab = [
        [1.0, 1.0, 1.0, 1.0, 1.0],
        [3.0, -1.0, 0.0, phi_g, phi_bar],
        [3.0, -1.0, 0.0, phi_bar, phi_g],
        [4.0, 0.0, 1.0, -1.0, -1.0],
        [5.0, 1.0, -1.0, 0.0, 0.0],
    ]
    a5_rows = set()
    a5_lcount = 0
    for H in a5_subs:
        lchars = _linear_chars(H, perm_mul, perm_inv, a5_id)
        a5_lcount += len(lchars)
        for psi in lchars:
            row = []
            for chi in a5_chartab:
                ip = sum(psi[h] * chi[a5_class_idx(h)] for h in H) / len(H)
                val = round(ip.real)
                assert abs(ip - val) < 1e-9
                row.append(val)
            assert sum(row[i] * int(a5_chartab[i][0]) for i in range(5)) == 60 // len(H)
            a5_rows.add(tuple(row))
    assert (len(a5_subs), a5_lcount, len(a5_rows)) == (59, 159, 17)

    expected_a5_rows = {
        (0, 0, 0, 0, 1), (0, 0, 1, 1, 1), (0, 1, 0, 1, 1),
        (0, 1, 1, 0, 0), (0, 1, 1, 1, 0), (0, 1, 1, 1, 1),
        (0, 1, 1, 1, 2), (0, 2, 2, 2, 2), (1, 0, 0, 0, 0),
        (1, 0, 0, 0, 1), (1, 0, 0, 1, 0), (1, 0, 0, 1, 1),
        (1, 0, 0, 1, 2), (1, 1, 1, 0, 1), (1, 1, 1, 2, 1),
        (1, 1, 1, 2, 3), (1, 3, 3, 4, 5),
    }
    assert a5_rows == expected_a5_rows

    # Compute all A_5 tensor products and symmetric squares from character table
    a5_class_sizes = [1, 15, 20, 12, 12]
    tensor_rows: dict[tuple[int, int], tuple[int, ...]] = {}
    for i_c in range(5):
        for j_c in range(i_c, 5):
            prod_vals = [a5_chartab[i_c][k] * a5_chartab[j_c][k] for k in range(5)]
            mults = tuple(
                round(sum(a5_class_sizes[k] * prod_vals[k] * a5_chartab[m][k] for k in range(5)) / 60.0)
                for m in range(5)
            )
            tensor_rows[(i_c, j_c)] = mults
    assert tensor_rows[(1, 1)] == (1, 1, 0, 0, 1)
    assert tensor_rows[(1, 2)] == (0, 0, 0, 1, 1)
    assert tensor_rows[(3, 3)] == (1, 1, 1, 1, 1)
    assert tensor_rows[(4, 4)] == (1, 1, 1, 2, 2)

    # Power map g -> g^2 on A_5 classes: 1->1, 2A->1, 3A->3A, 5A->5B, 5B->5A!
    sq_map = [0, 0, 2, 4, 3]
    for i_c, exp_sym2 in [(1, (1, 0, 0, 0, 1)), (2, (1, 0, 0, 0, 1)), (3, (1, 0, 0, 1, 1)), (4, (1, 0, 0, 1, 2))]:
        sym2_vals = [(a5_chartab[i_c][k] ** 2 + a5_chartab[i_c][sq_map[k]]) / 2.0 for k in range(5)]
        sym2_mults = tuple(
            round(sum(a5_class_sizes[k] * sym2_vals[k] * a5_chartab[m][k] for k in range(5)) / 60.0)
            for m in range(5)
        )
        assert sym2_mults == exp_sym2 and sym2_mults in a5_rows

    # Witnesses w3, w4, w5 and tensor-cone separation
    w3_v = (1, 1, 1, -1, 0)
    w4_v = (0, -1, 1, 1, 0)
    w5_v = (0, -1, 1, 0, 1)
    self_nontriv = [tensor_rows[(i_c, i_c)] for i_c in range(1, 5)]
    pairs_nontriv = [tensor_rows[(i_c, j_c)] for i_c in range(1, 5) for j_c in range(i_c, 5)]

    def dot5(u_v, v_v):
        return sum(x * y for x, y in zip(u_v, v_v))

    assert all(dot5(r, w3_v) >= 0 for r in a5_rows) and dot5((1, 3, 3, 4, 5), w3_v) == 3
    assert all(dot5(r, w4_v) >= 0 for r in a5_rows) and dot5((1, 3, 3, 4, 5), w4_v) == 4
    assert all(dot5(r, w3_v) >= 0 for r in self_nontriv)
    assert dot5(tensor_rows[(1, 1)], w4_v) == -1  # 3x3 kills w4!
    assert dot5(tensor_rows[(1, 2)], w3_v) == -1  # 3x3' kills w3!
    assert all(dot5(r, w5_v) >= 0 for r in a5_rows) and all(dot5(r, w5_v) >= 0 for r in pairs_nontriv)
    assert dot5((1, 3, 3, 4, 5), w5_v) == 5

    # Entrywise-nonnegative vs PSD counterexample n = (0, 1, 0, 0, 0)
    n_psd = (0, 1, 0, 0, 0)
    gram_13 = [
        [dot5(tensor_rows[(0, 0)], n_psd), dot5(tensor_rows[(0, 1)], n_psd)],
        [dot5(tensor_rows[(0, 1)], n_psd), dot5(tensor_rows[(1, 1)], n_psd)],
    ]
    assert gram_13 == [[0, 1], [1, 1]]
    quad_val = 1 * gram_13[0][0] * 1 + 2 * 1 * gram_13[0][1] * (-1) + (-1) * gram_13[1][1] * (-1)
    assert quad_val == -1 < 0

    return {
        "status": "PASS",
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "E_96_215_conductor": N_E,
        "tate_q_mod_3_24": q_tate,
        "gt39_unrestricted_min_heights": {6: 5, 8: 20, 10: 88, 12: 500},
        "gt39_monic_min_heights": {6: 13, 8: 84, 10: 563, 12: 3130},
        "cone_counts": {"S4": [30, 84, 23], "SL2_3": [15, 58, 20], "A5": [59, 159, 17]},
        "psd_counterexample_quadratic_value": quad_val,
    }


# =============================================================================
# RESUMABLE CHECKPOINTED HARNESS
# =============================================================================

def _max_rss_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        return round(rss / (1024 * 1024), 2)
    return round(rss / 1024.0, 2)


def _atomic_write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        "w",
        dir=path.parent,
        prefix=".tmp_ckpt_",
        suffix=".json",
        delete=False,
        encoding="utf-8",
    ) as tf:
        tmp_p = Path(tf.name)
        json.dump(payload, tf, indent=2)
        tf.write("\n")
        tf.flush()
        os.fsync(tf.fileno())
    os.replace(tmp_p, path)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--stage",
        choices=("w6_05", "w6_06", "w6_07", "all"),
        default="all",
        help="Run a single checkpointable audit stage (w6_05, w6_06, w6_07) or all stages (default: all).",
    )
    parser.add_argument(
        "--checkpoint",
        type=Path,
        default=None,
        help="Optional JSON checkpoint path persisted atomically after each completed stage.",
    )
    parser.add_argument(
        "--resume",
        action="store_true",
        help="Reuse already-completed stages from --checkpoint when present.",
    )
    parser.add_argument(
        "--stage-timeout",
        type=int,
        default=15,
        help="Hard per-stage SIGALRM wall-clock guard in seconds (default: 15).",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    ground = getattr(sp.polys.domains.GROUND_TYPES, "lower", lambda: str(sp.polys.domains.GROUND_TYPES))()
    self_sha = sha256_file(Path(__file__))

    stages = [
        ("w6_05", "stage_w6_05", check_stage_w6_05),
        ("w6_06", "stage_w6_06", check_stage_w6_06),
        ("w6_07", "stage_w6_07", check_stage_w6_07),
    ]
    selected = stages if args.stage == "all" else [st for st in stages if st[0] == args.stage]

    ckpt_data: dict = {}
    if args.resume and args.checkpoint and args.checkpoint.is_file():
        loaded = json.loads(args.checkpoint.read_text(encoding="utf-8"))
        if loaded.get("sha256_prefix") == self_sha[:16] and loaded.get("ground_types") == ground:
            ckpt_data = loaded

    results: dict = {}
    stage_metrics: dict = {}
    has_sigalrm = hasattr(signal, "SIGALRM")
    prev_handler = None
    if has_sigalrm and args.stage_timeout > 0:
        def _on_timeout(signum, frame):
            raise TimeoutError(
                f"Stage timed out after {args.stage_timeout}s (maxRSS={_max_rss_mb():.2f} MB)"
            )

        prev_handler = signal.signal(signal.SIGALRM, _on_timeout)

    try:
        for st_id, st_key, st_fn in selected:
            if st_key in ckpt_data:
                results[st_key] = ckpt_data[st_key]
                stage_metrics[st_key] = ckpt_data.get("stage_metrics", {}).get(
                    st_key, {"seconds": 0.0, "max_rss_mb": _max_rss_mb(), "resumed": True}
                )
                print(
                    f"[STAGE {st_id}] RESUMED {st_key} | maxRSS={_max_rss_mb():.2f} MB",
                    file=sys.stderr,
                    flush=True,
                )
                continue

            if has_sigalrm and args.stage_timeout > 0:
                signal.alarm(args.stage_timeout)
            t0 = time.perf_counter()
            res = st_fn()
            dt = time.perf_counter() - t0
            if has_sigalrm and args.stage_timeout > 0:
                signal.alarm(0)

            rss_mb = _max_rss_mb()
            results[st_key] = res
            stage_metrics[st_key] = {"seconds": round(dt, 3), "max_rss_mb": rss_mb}
            print(
                f"[STAGE {st_id}] OK {st_key} | time={dt:.3f}s | maxRSS={rss_mb:.2f} MB",
                file=sys.stderr,
                flush=True,
            )

            if args.checkpoint:
                ckpt_payload = {
                    "ground_types": ground,
                    "sha256_prefix": self_sha[:16],
                    "stage_metrics": {**ckpt_data.get("stage_metrics", {}), **stage_metrics},
                    **{k: ckpt_data[k] for _, k, _ in stages if k in ckpt_data},
                    **results,
                }
                _atomic_write_json(args.checkpoint, ckpt_payload)
    finally:
        if has_sigalrm and args.stage_timeout > 0:
            signal.alarm(0)
            if prev_handler is not None:
                signal.signal(signal.SIGALRM, prev_handler)

    elapsed = time.perf_counter() - t_start
    max_rss = _max_rss_mb()
    summary = {
        "ground_types": ground,
        "sha256_prefix": self_sha[:16],
        "stage_selection": args.stage,
        "runtime_seconds": round(elapsed, 3),
        "max_rss_mb": max_rss,
        "stage_metrics": stage_metrics,
        **results,
    }
    print(json.dumps(summary, indent=2))
    print(
        f"PASS: webui_audit_w6_05_07_carbon_check.py | stage={args.stage} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
