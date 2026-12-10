#!/usr/bin/env python3
"""Standalone Cross-Family Mathematical Audit Verifier (Carbon) for Wave 7 Batch 1:
W7-L1 (E09-Joint Blueprint Audit & Corrections: j=0 W_p Refutation, Tame (3,4,8)
       Refutation & Replacement g+r <= A+B+f, Sharp Wild-Prime GCD Refutations
       v_2(g)=21 & v_3(g)=16, Elementary Depressed-Cubic Disc Area Bound),
W7-01 (Wall 1 star_inequality Exact Feasibility & Near-Full-Rank Leakage Counterexample,
       Monoid-Evaluation Rank Obstruction, Plastic Trace/Hermitian Gram, Moving Quadratic
       x_u = u + 7^m*sqrt(2) Descended Lattice Index 7^m, & IsDisc g=0 Vacuity),
W7-02 (Wall 3 Non-CM 11a1 Arithmetic, Split-I_5 Tangent Cone, Eta-Product Finite Trace
       Grams, Conductor-40000 Inertia & Twists, Totally Real Conductor-41959^2 A_5
       Frobenius Census + Shifted-Twist Gram Floor > 225/19796 + Full-A_5 E_chi3 T_Theta
       Projection + Fable 5A-vs-5B Rational-Class-Function Blindness Cross-Check),
W7-03 (Dim-3/4/6 Obstructions, Corrected Dim-5 Oscillator & Dim-7 Graded Jacobi Mixed
       Shimura Datums, Theta Recurrence & C(delta)=1+4*delta Bound, Full-Jacobi Cusp
       Pencil at delta=20, Countable CutOutOverIntegers Bound, & Fermat Septic X_7
       Wronskian / 147-Line / s_2 Local Negative Control).

Enforces the Resumable Checkpointed Execution Protocol:
  --stage <w7_l1|w7_01|w7_02|w7_03|all>
  --checkpoint <path>
  --resume
  --stage-timeout <seconds> (default: 15s via signal.alarm)

Strictly read-only with respect to repository files (unless --checkpoint is passed).
Uses exact integer, rational (Fraction), algebraic, and SymPy arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, permutations, product
import json
import math
import os
from pathlib import Path
import re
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
    "W7-L1-prompt": (
        "attacks/wave-07/web_ui_prompts/prompt_w7_l1_6pro_e09_joint_abc_szpiro_sharp.md",
        "c79284942129a59c041101949cb0b86c3072c344bc68ae2507d504d2e6885abc",
    ),
    "W7-01-prompt": (
        "attacks/wave-07/web_ui_prompts/prompt_w7_01_6pro_wall1_star_ineq_isdisc_moving_quad.md",
        "d4e711c151d8e1ad5befb07c3981894683a45bd66759c199b725638ab87d7c24",
    ),
    "W7-02-prompt": (
        "attacks/wave-07/web_ui_prompts/prompt_w7_02_6pro_wall3_11a1_stepanov_and_totreal_a5.md",
        "716127fc310e0281104a4f91fab74cd33c77eb97836833daaef83cc200415fe6",
    ),
    "W7-03-prompt": (
        "attacks/wave-07/web_ui_prompts/prompt_w7_03_6pro_mixed_jacobi_zp_and_septic_sextics.md",
        "5002b654516cef9d3dc65639c96020973dc70185b431c69bda37c0d660d98070",
    ),
    "W7-L1-response": (
        "attacks/wave-07/private-response-archive/prompt_w7_l1_response.md",
        "0e1be6b93ce26426863556e4ff1e0720c24c0260694bfe51ce16faad72f2d11d",
    ),
    "W7-01-response": (
        "attacks/wave-07/private-response-archive/prompt_w7_01_response.md",
        "323c7a464fb77c09252a4d040aab2da781d82fb3ee682c7cb3a533767a2f4133",
    ),
    "W7-02-response": (
        "attacks/wave-07/private-response-archive/prompt_w7_02_response.md",
        "d5494161dfe3a94c540a7cb5453011e7cd3ebd88b144eb01b708de4a780b9b6a",
    ),
    "W7-03-response": (
        "attacks/wave-07/private-response-archive/prompt_w7_03_response.md",
        "355c526cfcb29b30aa77a104c3d613405cd301ec28592135fe3bae608fd1950f",
    ),
    "W7-L1-lean": (
        "attacks/lean_direct/DirectArrow_E09Joint_Abc_To_SzpiroSharp.lean",
        "7d14b921411d4dbb3e74c98a32f6fe464bd16cac036033fa05e00efcab0b10f0",
    ),
    "W7-01-lean": (
        "attacks/lean_direct/Wave7_Wall1_StarIneq_IsDisc_MovingQuad.lean",
        "ae3d667f25377306fd8aa349480f7f8a9574cdbd6ced9b823802daeec119e7d3",
    ),
    "W7-02-lean": (
        "attacks/lean_direct/Wave7_Wall3_11a1_Stepanov_And_TotRealA5.lean",
        "be461d24bd0ff3f70771caba0d32f6065f0a56aae10fa4d023e6be4425c0ed2b",
    ),
    "W7-03-lean": (
        "attacks/lean_direct/Wave7_MixedJacobi_ZP_And_SepticSextics.lean",
        "5a421ee23fdfd23fc6d12b21b617937087f44bee99259359ea30cbc1d8f0655a",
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


def _verify_lean_companion_hygiene(rel_path: str, expected_thms: int) -> dict[str, int]:
    p = REPO_ROOT / rel_path
    txt = p.read_text(encoding="utf-8")
    assert "maxHeartbeats 0" not in txt, f"Unbounded maxHeartbeats in {rel_path}"
    bad = re.findall(r"\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\b|\.statement\b", txt, re.M)
    assert not bad, f"Forbidden construct {bad} in {rel_path}"
    n_thm = len(re.findall(r"^(?:private\s+)?(?:theorem|lemma)\s+", txt, re.M))
    n_ax = len(re.findall(r"^#print\s+axioms\s+", txt, re.M))
    assert n_thm == expected_thms, f"{rel_path}: expected {expected_thms} theorems, got {n_thm}"
    assert n_ax >= expected_thms - 2, f"{rel_path}: expected #print axioms coverage, got {n_ax}"
    return {"lines": len(txt.splitlines()), "theorems": n_thm, "print_axioms": n_ax}


def _weierstrass_invariants(a1: int, a2: int, a3: int, a4: int, a6: int) -> dict[str, int]:
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    assert c4**3 - c6**2 == 1728 * delta
    return {
        "b2": b2,
        "b4": b4,
        "b6": b6,
        "b8": b8,
        "c4": c4,
        "c6": c6,
        "delta": delta,
    }


# =============================================================================
# STAGE 1: W7-L1 — E09-Joint Blueprint Audit, Refutations & Depressed Cubic Area
# =============================================================================

def check_stage_w7_l1() -> dict:
    h_prompt = _verify_hash("W7-L1-prompt")
    h_resp = _verify_hash("W7-L1-response")
    h_lean = _verify_hash("W7-L1-lean")
    lean_meta = _verify_lean_companion_hygiene(
        "attacks/lean_direct/DirectArrow_E09Joint_Abc_To_SzpiroSharp.lean",
        expected_thms=40,
    )
    _verify_archive_anchors(
        {
            "AbcInequalityFields.lean": [
                "def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)",
            ],
            "AbcInequalityRationals.lean": [
                "def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)",
            ],
            "SzpiroConjectureSharp.lean": [
                "noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹",
                "noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=",
                "def OverField : Prop :=",
                "def OverRationals : Prop :=",
            ],
            "SzpiroConjecture.lean": [
                "def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40",
                "def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)",
                "def ConstantComputable : Prop :=",
            ],
        }
    )

    # 1. Exact Szpiro slope & multiplier identities at n = 36*m + 40 (eps' = 1/(36*m + 41))
    m_sym = sp.Symbol("m", nonnegative=True)
    eps_p = sp.Rational(1, 1) / (36 * m_sym + 41)
    assert sp.simplify(1 - 5 * eps_p - 36 * (m_sym + 1) / (36 * m_sym + 41)) == 0
    assert sp.simplify(6 * (1 + eps_p) / (1 - 5 * eps_p) - (6 + sp.Rational(1, 1) / (m_sym + 1))) == 0
    assert sp.simplify(6 / (1 - 5 * eps_p) - (36 * m_sym + 41) / (6 * (m_sym + 1))) == 0
    for m_val in range(0, 25):
        mult = Fraction(36 * m_val + 41, 6 * (m_val + 1))
        assert Fraction(6, 1) < mult <= Fraction(41, 6) < Fraction(7, 1)

    # 2. Blueprint Refutation (a): W_p : y^2 = x^3 + p (p >= 5 prime)
    # Refutes constant bound naiveCurveHeight W < 72 at j = 0, while verifying
    # whether logMinDisc(W_p) <= 6 * logTameCond(W_p) still holds!
    wp_samples: dict[int, dict[str, float | int]] = {}
    for p in [5, 7, 11, 13, 101, 10**16 + 61]:
        if p < 1000:
            assert sp.isprime(p)
        inv = _weierstrass_invariants(0, 0, 0, 0, p)
        assert inv["c4"] == 0
        assert inv["c6"] == -864 * p
        assert inv["delta"] == -432 * (p**2)
        # v_2(Delta) = 4 < 12, v_3(Delta) = 3 < 12, v_p(Delta) = 2 < 12 => globally minimal over Z!
        assert v_p_int(inv["delta"], 2) == 4
        assert v_p_int(inv["delta"], 3) == 3
        if p < 1000:
            assert v_p_int(inv["delta"], p) == 2
        # j(W_p) = 0 => archimedean term log(max(1, |0|)) = 0 => naiveCurveHeight = logMinDisc
        log_min_disc = 4 * math.log(2) + 3 * math.log(3) + 2 * math.log(p)
        # Since c4 = 0 on every model W' of W_p, DivAt v W'.c4 1 holds everywhere => condExp = 2 at 2, 3, p!
        log_tame_cond = 2 * math.log(2) + 2 * math.log(3) + 2 * math.log(p)
        assert log_min_disc >= 2 * math.log(p)
        assert log_min_disc <= 6 * log_tame_cond
        wp_samples[p] = {
            "logMinDisc": round(log_min_disc, 6),
            "six_logTameCond": round(6 * log_tame_cond, 6),
        }
    assert wp_samples[10**16 + 61]["logMinDisc"] > 72.0  # Explicit refutation of < 72!

    # Also verify wild j=0 curves where logMinDisc > 6 * logTameCond (requiring additive wild constant < 72):
    # y^2 = x^3 + 32 (D_2 = 14 > 12) and y^2 = x^3 + 243 (D_3 = 13 > 12)
    inv_w2_j0 = _weierstrass_invariants(0, 0, 0, 0, 32)
    assert inv_w2_j0["c4"] == 0 and v_p_int(inv_w2_j0["c6"], 2) == 10 and v_p_int(inv_w2_j0["delta"], 2) == 14
    inv_w3_j0 = _weierstrass_invariants(0, 0, 0, 0, 243)
    assert inv_w3_j0["c4"] == 0 and v_p_int(inv_w3_j0["c6"], 3) == 8 and v_p_int(inv_w3_j0["delta"], 3) == 13

    # 3. Blueprint Refutation (b): Tame local counterexample (A, B, D) = (3, 4, 8) at p = 5
    # on y^2 = x^3 + 5^3 x + 5^4, plus exhaustive check of replacement g + r <= A + B + f
    inv_tame = _weierstrass_invariants(0, 0, 0, 5**3, 5**4)
    assert inv_tame["c4"] == -48 * (5**3)
    assert inv_tame["c6"] == -864 * (5**4)
    assert inv_tame["delta"] == -16 * (5**8) * 47
    A5 = v_p_int(inv_tame["c4"], 5)
    B5 = v_p_int(inv_tame["c6"], 5)
    D5 = v_p_int(inv_tame["delta"], 5)
    assert (A5, B5, D5) == (3, 4, 8)
    g5 = min(3 * A5, 2 * B5, D5)
    r5 = 0 if (3 * A5 == D5 and 2 * B5 == D5) else 1
    f5 = 0 if D5 == 0 else (1 if A5 == 0 else 2)
    assert (g5, r5, f5) == (8, 1, 2)
    for m_val in range(0, 20):
        blueprint_lhs = (Fraction(6, 1) + Fraction(1, m_val + 1)) * (r5 - f5) + g5
        assert blueprint_lhs == Fraction(2 * m_val + 1, m_val + 1) > 0  # Blueprint <= 0 is FALSE!

    # Exhaustive check of replacement g + r <= A + B + f for 0 <= A, B, D <= 25 with A <= 3 or B <= 5
    tight_triples = 0
    for A in range(26):
        for B in range(26):
            if not (A <= 3 or B <= 5):
                continue
            for D in range(26):
                g_val = min(3 * A, 2 * B, D)
                r_val = 0 if (3 * A == D and 2 * B == D) else 1
                f_val = 0 if D == 0 else (1 if A == 0 else 2)
                assert g_val + r_val <= A + B + f_val
                if g_val + r_val == A + B + f_val:
                    tight_triples += 1
    assert tight_triples > 0

    # 4. Blueprint Refutation (c): Wild-prime gcd refutations & global minimality certificates
    # First prove exhaustively mod 16 and mod 27 the two integral Weierstrass invariant restrictions:
    # (i) For every integral (a1, a2, a3, a4, a6) mod 16, c4 is odd or 16 | c4 (so v_2(c4) not in {1,2,3}),
    #     and if 16 | c4 then v_2(c6) != 4!
    for a1, a2, a3, a4 in product(range(4), repeat=4):
        b2 = a1 * a1 + 4 * a2
        b4 = 2 * a4 + a1 * a3
        c4_mod16 = (b2 * b2 - 24 * b4) % 16
        assert (c4_mod16 % 2 == 1) or (c4_mod16 == 0)
    for a1, a2, a3, a4, a6 in product(range(8), repeat=5):
        inv_m = _weierstrass_invariants(a1, a2, a3, a4, a6)
        if inv_m["c4"] % 16 == 0:
            assert (inv_m["c6"] % 32 == 0) or (inv_m["c6"] % 16 == 8)  # v_2(c6) != 4!

    # (ii) For every integral (a1, a2, a3, a4, a6) mod 27, 3 | c4 => 27 | c6 (so v_3(c6) not in {1, 2})!
    for a1, a2, a3, a4, a6 in product(range(3), repeat=5):
        inv_m = _weierstrass_invariants(a1, a2, a3, a4, a6)
        if inv_m["c4"] % 3 == 0:
            assert inv_m["c6"] % 27 == 0

    # Curve 1: y^2 = x^3 + 8x + 64 => v_2(g) = 21 > 20, globally minimal, ABC triple (1, 54, 55)
    inv_wild2 = _weierstrass_invariants(0, 0, 0, 8, 64)
    assert inv_wild2["c4"] == -(2**7) * 3
    assert inv_wild2["c6"] == -(2**11) * (3**3)
    assert inv_wild2["delta"] == -(2**15) * 5 * 11
    g_wild2 = math.gcd(abs(inv_wild2["c4"]) ** 3, inv_wild2["c6"] ** 2, 1728 * abs(inv_wild2["delta"]))
    assert g_wild2 == (2**21) * (3**3)
    assert v_p_int(g_wild2, 2) == 21 > 20
    assert (
        abs(inv_wild2["c4"]) ** 3 // g_wild2,
        inv_wild2["c6"] ** 2 // g_wild2,
        1728 * abs(inv_wild2["delta"]) // g_wild2,
    ) == (1, 54, 55)
    # Reducing at 2 (u = 2) would give v_2(c4') = 7 - 4 = 3, impossible; other primes have v_p(Delta) <= 1 < 12.

    # Curve 2: y^2 = x^3 + 729x + 243 => v_3(g) = 16 > 12, globally minimal, ABC triple (972, 1, 973)
    inv_wild3 = _weierstrass_invariants(0, 0, 0, 729, 243)
    assert inv_wild3["c4"] == -(2**4) * (3**7)
    assert inv_wild3["c6"] == -(2**5) * (3**8)
    assert inv_wild3["delta"] == -(2**4) * (3**13) * 7 * 139
    g_wild3 = math.gcd(abs(inv_wild3["c4"]) ** 3, inv_wild3["c6"] ** 2, 1728 * abs(inv_wild3["delta"]))
    assert g_wild3 == (2**10) * (3**16)
    assert v_p_int(g_wild3, 3) == 16 > 12
    assert (
        abs(inv_wild3["c4"]) ** 3 // g_wild3,
        inv_wild3["c6"] ** 2 // g_wild3,
        1728 * abs(inv_wild3["delta"]) // g_wild3,
    ) == (972, 1, 973)
    # Reducing at 3 (u = 3) would give v_3(c4') = 7 - 4 = 3 >= 1 and v_3(c6') = 8 - 6 = 2 < 3, impossible!
    # Also confirm headroom inside 6^12 * 36^6 = 2^24 * 3^24: 21 < 24 and 16 < 24!
    assert v_p_int(g_wild2, 2) == 21 < 24 and v_p_int(g_wild3, 3) == 16 < 24

    # 5. Elementary depressed-cubic disc bound & curveArea >= 3*pi / (2*B^2) >= B^-2
    a1s, a2s, a3s, a4s, a6s, zs, Bs = sp.symbols("a1 a2 a3 a4 a6 z B")
    b2s = a1s**2 + 4 * a2s
    b4s = 2 * a4s + a1s * a3s
    b6s = a3s**2 + 4 * a6s
    c4s = b2s**2 - 24 * b4s
    c6s = -b2s**3 + 36 * b2s * b4s - 216 * b6s
    x_sub = zs - b2s / 12
    two_cubic_expr = 4 * x_sub**3 + b2s * x_sub**2 + 2 * b4s * x_sub + b6s
    depressed_expr = 4 * zs**3 - c4s / 12 * zs - c6s / 216
    assert sp.expand(two_cubic_expr - depressed_expr) == 0

    r_max = Bs**2 / 6
    poly_bound_at_rmax = sp.simplify(4 * r_max**3 + Bs**4 / 12 * r_max + Bs**6 / 216)
    assert poly_bound_at_rmax == Bs**6 / 27
    area_coeff = sp.simplify(2 * (27 / Bs**6) * (sp.pi * r_max**2) * Bs**2)
    assert area_coeff == sp.Rational(3, 2) * sp.pi
    assert 3 * math.pi / 2 > 1.0  # 4.71238898... > 1 => faltingsHeightInt <= log B

    return {
        "hashes": {"prompt": h_prompt[:16], "response": h_resp[:16], "lean": h_lean[:16]},
        "lean_companion": lean_meta,
        "wp_j0_samples": wp_samples,
        "tame_counterexample_3_4_8_verified": True,
        "tame_replacement_tight_triples_checked": tight_triples,
        "wild_gcd_maxima": {"v2_g": 21, "v3_g": 16},
        "depressed_cubic_area_constant": round(3 * math.pi / 2, 8),
    }


# =============================================================================
# STAGE 2: W7-01 — Wall 1 star_inequality, Moving Quadratic & IsDisc g=0 Vacuity
# =============================================================================

def check_stage_w7_01() -> dict:
    h_prompt = _verify_hash("W7-01-prompt")
    h_resp = _verify_hash("W7-01-response")
    h_lean = _verify_hash("W7-01-lean")
    lean_meta = _verify_lean_companion_hygiene(
        "attacks/lean_direct/Wave7_Wall1_StarIneq_IsDisc_MovingQuad.lean",
        expected_thms=72,
    )
    _verify_archive_anchors(
        {
            "SharpMordellConjecture.lean": [
                "def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧",
                "∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),",
                "def PointHeightDiagonal : Prop := Computable (nestedBound 22) ∧",
                "∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)",
                "def PairHeightWith (G : ℕ → ℕ) : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →",
            ],
            "AbcInequalityRelative.lean": [
                "def RelativeAt (r n C E : ℕ) : Prop :=",
            ],
        }
    )

    # 1. Exact Fourier-Motzkin feasibility & decomposition of star_inequality
    d_s, n_s, M_s, B_s, L_s, t_s = sp.symbols("d n M B L t")
    lhs_raw = d_s * (M_s - 3 * L_s) - n_s * (M_s - B_s + L_s)
    lhs_form1 = n_s * B_s + (d_s - n_s) * M_s - (n_s + 3 * d_s) * L_s
    lhs_form2 = d_s * (B_s - 4 * L_s) + (d_s - n_s) * (M_s - B_s + L_s)
    assert sp.expand(lhs_raw - lhs_form1) == 0
    assert sp.expand(lhs_form1 - lhs_form2) == 0

    # Near-full-rank counterexample: d=t, n=t-1, M=t^2, B=4, L=1, H=t => delta_min/(d*H) -> 1/2
    two_delta_ce = sp.expand(lhs_form2.subs({d_s: t_s, n_s: t_s - 1, M_s: t_s**2, B_s: 4, L_s: 1}))
    assert two_delta_ce == t_s**2 - 3
    ratio_limit = sp.limit((two_delta_ce / 2) / (t_s * t_s), t_s, sp.oo)
    assert ratio_limit == sp.Rational(1, 2)

    # 2. Monoid-evaluation rank obstruction, dyadic radical table, & plastic cubic matrices
    c_sym = sp.Symbol("c")
    dyadic_vec = sp.Matrix([1, c_sym - 1, c_sym])
    dyadic_gram = sp.expand(dyadic_vec * dyadic_vec.T)
    assert dyadic_gram.rank() == 1
    assert sp.expand(dyadic_gram * sp.Matrix([1, 1, -1])) == sp.zeros(3, 1)
    assert sp.expand(dyadic_gram.det()) == 0

    expected_dyadic_rads = {
        4: ([2, 3, 5], 30),
        6: ([2, 3, 7], 42),
        8: ([2, 3, 5, 17], 510),
        10: ([2, 3, 11, 31], 2046),
        12: ([2, 3, 5, 7, 13], 2730),
    }
    for m_val, (exp_supp, exp_rad) in expected_dyadic_rads.items():
        n_prod = (2**m_val) * (2**m_val - 1)
        supp = sorted(sp.factorint(n_prod).keys())
        rad_val = math.prod(supp)
        assert supp == exp_supp and rad_val == exp_rad

    # Plastic cubic rho^3 - rho - 1 = 0: trace matrix det = -23, Hermitian Gram det = +23
    T_plastic = sp.Matrix([[3, 0, 2], [0, 2, 3], [2, 3, 2]])
    assert T_plastic.det() == -23
    rho_sym = sp.Symbol("rho")
    # Using 1/rho = rho^2 - 1 in Q[rho]/(rho^3 - rho - 1):
    H11 = rho_sym**2 + 2 * (rho_sym**2 - 1)
    H22 = (rho_sym**2 + rho_sym) + 2 * (rho_sym**2 - 1) ** 2
    H_plastic = sp.Matrix([[3, 0, 2], [0, H11, rho_sym], [2, rho_sym, H22]])
    det_H_rem = sp.rem(sp.Poly(sp.expand(H_plastic.det()), rho_sym), sp.Poly(rho_sym**3 - rho_sym - 1, rho_sym))
    assert det_H_rem.as_expr() == 23

    # 3. Moving quadratic collision x_u = u + 7^m * sqrt(2) (u in {0, 1, 2}, m = 1..8)
    u_sym, q_sym, r_sym = sp.symbols("u q r")
    A_mat = sp.Matrix([[1, u_sym], [0, q_sym]])
    U2_mat = sp.Matrix([[1, -u_sym], [0, 1]])
    G0_mat = sp.Matrix([[2, 0], [0, 4]])
    assert A_mat * U2_mat == sp.Matrix([[1, 0], [0, q_sym]])
    assert A_mat.det() == q_sym
    G_mov = sp.expand(A_mat.T * G0_mat * A_mat)
    assert G_mov == sp.Matrix([[2, 2 * u_sym], [2 * u_sym, 2 * u_sym**2 + 4 * q_sym**2]])
    assert sp.expand(G_mov.det()) == 8 * q_sym**2

    # Sym^2 SNF & relation scaling
    S_mat = sp.Matrix([[1, u_sym, u_sym**2], [0, q_sym, 2 * u_sym * q_sym], [0, 0, q_sym**2]])
    U3_mat = sp.Matrix([[1, -u_sym, u_sym**2], [0, 1, -2 * u_sym], [0, 0, 1]])
    assert U3_mat.det() == 1
    assert sp.expand(S_mat * U3_mat) == sp.Matrix([[1, 0, 0], [0, q_sym, 0], [0, 0, q_sym**2]])
    assert sp.expand(S_mat * sp.Matrix([u_sym**2 - 2 * q_sym**2, -2 * u_sym, 1])) == q_sym**2 * sp.Matrix([-2, 0, 1])

    # Marked evaluation matrix E = [[1, u + q*r], [1, u - q*r]] = [[1, r], [1, -r]] * A
    E_eval = sp.Matrix([[1, u_sym + q_sym * r_sym], [1, u_sym - q_sym * r_sym]])
    assert sp.expand(sp.Matrix([[1, r_sym], [1, -r_sym]]) * A_mat - E_eval) == sp.zeros(2, 2)
    assert sp.expand(E_eval.det()) == -2 * q_sym * r_sym

    # 7-adic Hensel root r^2 = 2 mod 7^10 (r == 3 mod 7) & exact valuations for m=1..8
    mod7_10 = 7**10
    r7 = 3
    for _ in range(5):
        inv_2r = pow(2 * r7, -1, mod7_10)
        r7 = (r7 - (r7 * r7 - 2) * inv_2r) % mod7_10
    assert (r7 * r7 - 2) % mod7_10 == 0 and r7 % 7 == 3

    expected_table = [
        (1, 7, 392, -98, -97, -94),
        (2, 49, 19208, -4802, -4801, -4798),
        (3, 343, 941192, -235298, -235297, -235294),
        (4, 2401, 46118408, -11529602, -11529601, -11529598),
        (5, 16807, 2259801992, -564950498, -564950497, -564950494),
        (6, 117649, 110730297608, -27682574402, -27682574401, -27682574398),
        (7, 823543, 5425784582792, -1356446145698, -1356446145697, -1356446145694),
        (8, 5764801, 265863444556808, -66465861139202, -66465861139201, -66465861139198),
    ]
    for m_val, q_exp, disc_exp, n0_exp, n1_exp, n2_exp in expected_table:
        q_val = 7**m_val
        assert q_val == q_exp
        assert 8 * q_val * q_val == disc_exp
        norms = [u * u - 2 * q_val * q_val for u in (0, 1, 2)]
        assert norms == [n0_exp, n1_exp, n2_exp]
        for u_val, exp_branch_vals, exp_rad_mult in [
            (0, (m_val, 0), 1),
            (1, (0, m_val), 1),
            (2, (0, 0), 0),
        ]:
            for branch in ((u_val + q_val * r7) % mod7_10, (u_val - q_val * r7) % mod7_10):
                v_x = v_p_int(branch, 7)
                v_xm1 = v_p_int((branch - 1) % mod7_10, 7)
                assert (v_x, v_xm1) == exp_branch_vals
            # Evaluation cokernel index v_7(det E) = v_7(-2 * q * r7) = m_val even at u = 2!
            det_E_7 = (-2 * q_val * r7) % mod7_10
            assert v_p_int(det_E_7, 7) == m_val
            # Additive height correction 1/2 log(2 - u^2/q^2) lies in [1/2 log(94/49), 1/2 log 2]
            assert Fraction(94, 49) <= Fraction(2 * q_val * q_val - u_val * u_val, q_val * q_val) <= Fraction(2, 1)
            # Rational separator (-u/q, 1/q) archimedean l1 norm (u+1)/q <= 3/7
            assert Fraction(u_val + 1, q_val) <= Fraction(3, 7)

    # 4. Cross-reference check on Fable's IsDisc g = 0 vacuity catch:
    # Set.Icc (2*g) (4*g) at g = 0 is {0}, satisfied unconditionally by f = 1 = iota(1) for every mu != 0,
    # whereas g >= 1 requires positive pole orders [2g, 4g]. Also check whether Lean companion proved
    # full vacuity iff or only elimination at k=0.
    lean_w7_01_txt = (REPO_ROOT / "attacks/lean_direct/Wave7_Wall1_StarIneq_IsDisc_MovingQuad.lean").read_text(
        encoding="utf-8"
    )
    has_g0_elim = "theorem genus_zero_disc_principal_part" in lean_w7_01_txt
    has_g0_full_iff = "IsDisc 0 v ι μ ↔" in lean_w7_01_txt
    assert has_g0_elim and (not has_g0_full_iff)

    return {
        "hashes": {"prompt": h_prompt[:16], "response": h_resp[:16], "lean": h_lean[:16]},
        "lean_companion": lean_meta,
        "near_full_rank_leakage_limit": "1/2",
        "plastic_determinants": {"trace_det": -23, "hermitian_det": 23},
        "moving_quadratic_rows_verified": 8,
        "isdisc_g0_crossref": {
            "window_at_g0": [0],
            "w7_01_identifies_constant_section_1": True,
            "lean_has_g0_elimination": has_g0_elim,
            "lean_has_full_vacuity_iff": has_g0_full_iff,
        },
    }


# =============================================================================
# STAGE 3: W7-02 — 11a1 Non-CM Arithmetic, TotReal A_5 Gram, & Fable 5A/5B Check
# =============================================================================

class _QSqrt5:
    """Exact arithmetic in Q(sqrt(5)) = {a + b*sqrt(5) : a, b in Q}."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o: _QSqrt5) -> _QSqrt5:
        return _QSqrt5(self.a + o.a, self.b + o.b)

    def __sub__(self, o: _QSqrt5) -> _QSqrt5:
        return _QSqrt5(self.a - o.a, self.b - o.b)

    def __mul__(self, o: _QSqrt5) -> _QSqrt5:
        return _QSqrt5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, o: _QSqrt5) -> _QSqrt5:
        den = o.a * o.a - 5 * o.b * o.b
        assert den != 0
        return _QSqrt5((self.a * o.a - 5 * self.b * o.b) / den, (self.b * o.a - self.a * o.b) / den)

    def conj(self) -> _QSqrt5:
        return _QSqrt5(self.a, -self.b)

    def is_pos(self) -> bool:
        if self.a == 0 and self.b == 0:
            return False
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > 5 * self.b * self.b
        return 5 * self.b * self.b > self.a * self.a


def _is_pos_def_qsqrt5(M: list[list[_QSqrt5]]) -> bool:
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = A[k][k]
        if not piv.is_pos():
            return False
        for i in range(k + 1, n):
            fac = A[k][i] / piv
            for j in range(i, n):
                A[i][j] = A[i][j] - fac * A[k][j]
    return True


def _poly_mul_mod_totreal_a5(a: list[int], b: list[int], mod_n: int) -> list[int]:
    # Modulo f(x) = x^5 - x^4 - 18x^3 - 15x^2 + 13x + 3
    res = [0] * 9
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    for deg in range(8, 4, -1):
        c = res[deg] % mod_n
        if c:
            res[deg - 1] = (res[deg - 1] + c) % mod_n
            res[deg - 2] = (res[deg - 2] + 18 * c) % mod_n
            res[deg - 3] = (res[deg - 3] + 15 * c) % mod_n
            res[deg - 4] = (res[deg - 4] - 13 * c) % mod_n
            res[deg - 5] = (res[deg - 5] - 3 * c) % mod_n
    return [c % mod_n for c in res[:5]]


def _poly_pow_mod_totreal_a5(a: list[int], exp: int, mod_n: int) -> list[int]:
    acc = [1, 0, 0, 0, 0]
    base = a[:]
    e = exp
    while e > 0:
        if e & 1:
            acc = _poly_mul_mod_totreal_a5(acc, base, mod_n)
        base = _poly_mul_mod_totreal_a5(base, base, mod_n)
        e >>= 1
    return acc


def check_stage_w7_02() -> dict:
    h_prompt = _verify_hash("W7-02-prompt")
    h_resp = _verify_hash("W7-02-response")
    h_lean = _verify_hash("W7-02-lean")
    lean_meta = _verify_lean_companion_hygiene(
        "attacks/lean_direct/Wave7_Wall3_11a1_Stepanov_And_TotRealA5.lean",
        expected_thms=58,
    )
    _verify_archive_anchors(
        {
            "ArtinHolomorphy.lean": [
                "def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=",
                "def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))",
                "def ArtinConjecture : Prop :=",
            ],
            "ExtendedRiemannHypothesis.lean": [
                "Z s = (s - 1) * NumberField.dedekindZeta F s",
            ],
        }
    )

    # 1. 11a1 exact invariants, point counts p <= 23, split-I_5 tangent cone, non-CM, & eta-product Grams
    inv_11a1 = _weierstrass_invariants(0, -1, 1, -10, -20)
    assert (inv_11a1["b2"], inv_11a1["b4"], inv_11a1["b6"], inv_11a1["b8"]) == (-4, -20, -79, -21)
    assert (inv_11a1["c4"], inv_11a1["c6"], inv_11a1["delta"]) == (496, 20008, -(11**5))
    j_11a1 = Fraction(inv_11a1["c4"] ** 3, inv_11a1["delta"])
    assert j_11a1 == Fraction(-122023936, 161051) and j_11a1.denominator == 11**5 > 1  # Non-integral => non-CM!
    assert inv_11a1["c4"] % 11 == 1

    # Translated node identity F(u+5, v+5) = (v - 5u)(v + 5u) - u^3 + 11*(u^2 + v - 5u)
    u_s, v_s = sp.symbols("u v")
    F_11 = (v_s + 5) ** 2 + (v_s + 5) - (u_s + 5) ** 3 + (u_s + 5) ** 2 + 10 * (u_s + 5) + 20
    assert sp.expand(F_11 - ((v_s - 5 * u_s) * (v_s + 5 * u_s) - u_s**3 + 11 * (u_s**2 + v_s - 5 * u_s))) == 0

    primes_23 = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    pts_23 = []
    tr_23 = []
    for p in primes_23:
        cnt = 1  # Point at infinity
        for x0 in range(p):
            rhs = (x0**3 - x0**2 - 10 * x0 - 20) % p
            for y0 in range(p):
                if (y0 * y0 + y0 - rhs) % p == 0:
                    cnt += 1
        pts_23.append(cnt)
        tr_23.append(p + 1 - cnt)
    assert pts_23 == [5, 5, 5, 10, 11, 10, 20, 20, 25]
    assert tr_23 == [-2, -1, 1, -2, 1, 4, -2, 0, -1]
    assert tr_23[primes_23.index(19)] == 0  # Supersingular prime p = 19!

    # Eta-product f_11a1(q) = q * prod_{n>=1}(1 - q^n)^2 (1 - q^{11n})^2 up to X = 500
    n_max = 505
    eta1 = [0] * (n_max + 1)
    for k in range(-30, 31):
        m = k * (3 * k - 1) // 2
        if 0 <= m <= n_max:
            eta1[m] += -1 if (k & 1) else 1
    eta1_sq = [0] * (n_max + 1)
    for i in range(n_max + 1):
        if eta1[i]:
            for j in range(n_max + 1 - i):
                if eta1[j]:
                    eta1_sq[i + j] += eta1[i] * eta1[j]
    a_11a1 = [0] * (n_max + 1)
    for i in range(n_max + 1):
        if eta1_sq[i]:
            for j in range((n_max - 1 - i) // 11 + 1):
                if eta1_sq[j]:
                    a_11a1[1 + i + 11 * j] += eta1_sq[i] * eta1_sq[j]
    for p, ap in zip(primes_23, tr_23):
        assert a_11a1[p] == ap

    gram_11a1_checks = [
        (100, (48, -2, 2098), 100700, 47, (-2, 2047)),
        (200, (90, -4, 8432), 758864, 89, (-4, 8327)),
        (500, (188, 59, 43050), 8089919, 187, (59, 39382)),
    ]
    x_r, y_r = sp.symbols("x_r y_r")
    for X_cut, (g00, g01, g11), exp_det, lb, (shift_c, rem_c) in gram_11a1_checks:
        good_ps = [p for p in sp.primerange(2, X_cut + 1) if p != 11]
        assert (2 * len(good_ps), sum(a_11a1[p] for p in good_ps), 2 * sum(good_ps)) == (g00, g01, g11)
        assert g00 * g11 - g01 * g01 == exp_det
        qf = g00 * x_r**2 + 2 * g01 * x_r * y_r + g11 * y_r**2
        sos = (x_r + shift_c * y_r) ** 2 + rem_c * y_r**2
        assert sp.expand((qf - lb * (x_r**2 + y_r**2)) - sos) == 0 and rem_c > 0

    # Quadratic twists chi_-3 (q=3) and chi_-7 (q=7): N = 11*q^2, root numbers +1 and -1
    assert 11 * 3**2 == 99 and (-1) * (-1 if pow(11, 1, 3) == 2 else 1) == 1
    assert 11 * 7**2 == 539 and (-1) * (1 if pow(11, 3, 7) == 1 else -1) == -1

    # 2. Conductor-40000 control h(x) = x^5 + 20x + 16
    x_sym = sp.Symbol("x")
    h_poly = sp.Poly(x_sym**5 + 20 * x_sym + 16, x_sym)
    assert h_poly.discriminant() == 32000**2
    # u = x + 1 => u^5 - 5u^4 + 10u^3 - 10u^2 + 25u - 5 is 5-Eisenstein!
    assert sp.expand((x_sym - 1) ** 5 + 20 * (x_sym - 1) + 16) == (
        x_sym**5 - 5 * x_sym**4 + 10 * x_sym**3 - 10 * x_sym**2 + 25 * x_sym - 5
    )
    # Inertia invariant dimensions: I_2 = V_4 => (3 + 3*(-1))/4 = 0; I_5 = D_5 => (3 + 5*(-1) + 2*1)/10 = 0
    assert (3 + 3 * (-1)) // 4 == 0 and (3 + 5 * (-1) + 2) // 10 == 0
    # Artin conductor 2^6 * 5^4 = 40000
    assert (2**6) * (5**4) == 40000

    # 3. Totally real A_5 quintic f(x) = x^5 - x^4 - 18x^3 - 15x^2 + 13x + 3 (disc = 41959^2)
    assert sp.isprime(41959)
    f_poly = sp.Poly(x_sym**5 - x_sym**4 - 18 * x_sym**3 - 15 * x_sym**2 + 13 * x_sym + 3, x_sym)
    assert f_poly.discriminant() == 41959**2 == 1760557681
    eval_pts = [(-3, -9), (-2, 13), (-1, -9), (0, 3), (1, -17), (5, -57), (6, 2133)]
    for pt, val in eval_pts:
        assert int(f_poly.eval(pt)) == val  # 5 sign changes => 5 real roots!

    # Dedekind index certificate at q = 41959
    F_mod_q = (x_sym + 12190) * (x_sym + 16862) * (x_sym + 4302) ** 3
    idx_rem = -x_sym**4 - 15158 * x_sym**3 - 103563753 * x_sym**2 - 327114706757 * x_sym - 390030778214043
    assert sp.expand(f_poly.as_expr() - F_mod_q - 41959 * idx_rem) == 0
    assert int(idx_rem.subs(x_sym, -4302)) % 41959 == 40758 != 0

    # Hensel lift at p = 2 to mod 8 for Frobenius-orbit Vandermonde
    def _eval_f_df(u: list[int], mod_n: int) -> tuple[list[int], list[int]]:
        u2 = _poly_mul_mod_totreal_a5(u, u, mod_n)
        u3 = _poly_mul_mod_totreal_a5(u2, u, mod_n)
        u4 = _poly_mul_mod_totreal_a5(u3, u, mod_n)
        u5 = _poly_mul_mod_totreal_a5(u4, u, mod_n)
        fu = [
            (u5[i] - u4[i] - 18 * u3[i] - 15 * u2[i] + 13 * u[i] + (3 if i == 0 else 0)) % mod_n
            for i in range(5)
        ]
        dfu = [
            (5 * u4[i] - 4 * u3[i] - 54 * u2[i] - 30 * u[i] + (13 if i == 0 else 0)) % mod_n
            for i in range(5)
        ]
        return fu, dfu

    def _apply_poly(poly_u: list[int], target_x: list[int], mod_n: int) -> list[int]:
        acc = [0] * 5
        xp = [1, 0, 0, 0, 0]
        for c_val in poly_u:
            if c_val:
                acc = [(acc[i] + c_val * xp[i]) % mod_n for i in range(5)]
            xp = _poly_mul_mod_totreal_a5(xp, target_x, mod_n)
        return acc

    r1_mod8 = [0, 0, 1, 0, 0]
    for _ in range(3):
        fu, dfu = _eval_f_df(r1_mod8, 8)
        inv_df = _poly_pow_mod_totreal_a5(dfu, 30, 2)
        for _ in range(2):
            prod_df = _poly_mul_mod_totreal_a5(dfu, inv_df, 8)
            inv_df = _poly_mul_mod_totreal_a5(
                inv_df, [(2 if i == 0 else 0) - c_val for i, c_val in enumerate(prod_df)], 8
            )
        delta_u = _poly_mul_mod_totreal_a5(fu, inv_df, 8)
        r1_mod8 = [(r1_mod8[i] - delta_u[i]) % 8 for i in range(5)]
    assert _eval_f_df(r1_mod8, 8)[0] == [0, 0, 0, 0, 0]
    roots2 = [[0, 1, 0, 0, 0]]
    for _ in range(4):
        roots2.append(_apply_poly(roots2[-1], r1_mod8, 8))
    vand2 = [1, 0, 0, 0, 0]
    for i in range(5):
        for j in range(i + 1, 5):
            vand2 = _poly_mul_mod_totreal_a5(
                vand2, [(roots2[i][k] - roots2[j][k]) % 8 for k in range(5)], 8
            )
    assert vand2 == [1, 0, 0, 0, 0] and (-41959) % 8 == 1  # p = 2 is 5B!

    moduli = [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

    def _leg(p: int, q: int) -> int:
        return 0 if p % q == 0 else (1 if pow(p, (q - 1) // 2, q) == 1 else -1)

    classes_250: dict[str, list[int]] = {"1A": [], "2A": [], "3A": [], "5A": [], "5B": []}
    prime_rows: list[tuple[int, str, list[int]]] = []
    for p in sp.primerange(2, 501):
        fp = sp.Poly(f_poly.as_expr(), x_sym, domain=sp.GF(p))
        _, facs = fp.factor_list()
        degs = sorted(fac.degree() for fac, mult in facs for _ in range(mult))
        if degs == [1, 1, 1, 1, 1]:
            c_lbl = "1A"
        elif degs == [1, 2, 2]:
            c_lbl = "2A"
        elif degs == [1, 1, 3]:
            c_lbl = "3A"
        elif degs == [5]:
            if p == 2:
                c_lbl = "5B"
            else:
                roots = [[0, 1, 0, 0, 0]]
                for _ in range(4):
                    roots.append(_poly_pow_mod_totreal_a5(roots[-1], p, p))
                vand = [1, 0, 0, 0, 0]
                for i in range(5):
                    for j in range(i + 1, 5):
                        vand = _poly_mul_mod_totreal_a5(
                            vand, [(roots[i][k] - roots[j][k]) % p for k in range(5)], p
                        )
                assert vand[1:] == [0, 0, 0, 0]
                if vand[0] == 41959 % p:
                    c_lbl = "5A"
                else:
                    assert vand[0] == (-41959) % p
                    c_lbl = "5B"
        else:
            raise AssertionError(f"Unexpected degrees at p={p}: {degs}")
        if p <= 250:
            classes_250[c_lbl].append(p)
        l3 = _leg(p, 3)
        prime_rows.append((p, c_lbl, [l3 * _leg(p, q) for q in moduli]))

    expected_250 = {
        "1A": [101, 137],
        "2A": [17, 23, 73, 79, 89, 107, 173, 211, 227, 233],
        "3A": [3, 13, 19, 31, 37, 53, 61, 83, 97, 103, 113, 131, 139, 149, 157, 163, 181, 191, 193, 199, 239],
        "5A": [7, 29, 41, 43, 59, 71, 151, 179, 241],
        "5B": [2, 5, 11, 47, 67, 109, 127, 167, 197, 223, 229],
    }
    assert classes_250 == expected_250

    # 4. Exact 12-row scaled inverse (1388), 14-row spectral floor, & Q(sqrt(5)) LDL^T intervals
    row_by_p = {p: (c_lbl, psi) for p, c_lbl, psi in prime_rows}
    p12 = [2, 5, 7, 11, 17, 23, 29, 41, 43, 47, 59, 67]
    R12 = sp.Matrix([row_by_p[p][1] for p in p12])
    assert R12.det() == 11104
    D12 = 1388 * R12.inv()
    assert all(ent.is_integer for ent in D12)
    assert D12 * R12 == 1388 * sp.eye(12)
    sum_sq_D12 = sum(int(ent) ** 2 for ent in D12)
    assert sum_sq_D12 == 72468716
    assert Fraction(sum_sq_D12, 1388**2) == Fraction(18117179, 481636)
    lb_12 = Fraction(3, 8) / Fraction(18117179, 481636)
    assert lb_12 == Fraction(361227, 36234358)

    p14 = p12 + [71, 73]
    assert [row_by_p[p][0] for p in p14] == [
        "5B", "5B", "5A", "5B", "2A", "2A", "5A", "5A", "5A", "5B", "5A", "5B", "5A", "2A"
    ]
    R14 = sp.Matrix([row_by_p[p][1] for p in p14])
    H14 = R14.T * R14
    assert H14.det() == 4241694464
    tr_H14_inv = H14.inv().trace()
    assert tr_H14_inv == sp.Rational(636256073, 33138238)
    lb_14 = Fraction(3, 8) / Fraction(636256073, 33138238)
    assert lb_14 == Fraction(49707357, 2545024292) > Fraction(225, 19796)
    det_lb_14 = (Fraction(3, 8) ** 12) * 4241694464
    assert det_lb_14 == Fraction(8805509170479, 268435456)

    w_map = {
        "1A": _QSqrt5(9, 0),
        "2A": _QSqrt5(1, 0),
        "3A": _QSqrt5(0, 0),
        "5A": _QSqrt5(Fraction(3, 2), Fraction(1, 2)),
        "5B": _QSqrt5(Fraction(3, 2), Fraction(-1, 2)),
    }
    for X_cut, lo_f, hi_f in [
        (100, Fraction(65551627, 10**8), Fraction(65551628, 10**8)),
        (200, Fraction(587018720, 10**8), Fraction(587018721, 10**8)),
        (500, Fraction(2687025176, 10**8), Fraction(2687025177, 10**8)),
    ]:
        G_mat = [[_QSqrt5(0) for _ in range(12)] for _ in range(12)]
        for p, c_lbl, psi in prime_rows:
            if p > X_cut:
                break
            w = w_map[c_lbl]
            if w.a == 0 and w.b == 0:
                continue
            for i in range(12):
                if psi[i]:
                    for j in range(12):
                        if psi[j]:
                            G_mat[i][j] = G_mat[i][j] + (w if psi[i] * psi[j] == 1 else _QSqrt5(0) - w)
        Glo = [[G_mat[i][j] - (_QSqrt5(lo_f) if i == j else _QSqrt5(0)) for j in range(12)] for i in range(12)]
        Ghi = [[G_mat[i][j] - (_QSqrt5(hi_f) if i == j else _QSqrt5(0)) for j in range(12)] for i in range(12)]
        assert _is_pos_def_qsqrt5(Glo) and (not _is_pos_def_qsqrt5(Ghi))
        # Also verify Galois-conjugate Gram G_mat' (swapping chi_3 <-> chi_3', i.e., 5A <-> 5B)
        # ALSO satisfies G_mat' - lb_14 * I > 0 (blindness of the 3/8 floor to sign of n_3 - n_3'!)
        G_conj_floor = [
            [G_mat[i][j].conj() - (_QSqrt5(lb_14) if i == j else _QSqrt5(0)) for j in range(12)]
            for i in range(12)
        ]
        assert _is_pos_def_qsqrt5(G_conj_floor)

    # 5. Full-60-element A_5 regular-representation convolution check:
    # K_{g,h} = 2*chi_3(g^-1 h), T_{g,h} = Theta(g^-1 h): K^2 = 40*K, T*K = -20*K,
    # E*T*E = -20*E (rank 9), v^T T v = -1200, PLUS Fable's 5A-vs-5B blindness check!
    a5_elems: list[tuple[int, ...]] = []
    for perm in permutations(range(5)):
        inv_cnt = sum(1 for i in range(5) for j in range(i + 1, 5) if perm[i] > perm[j])
        if inv_cnt % 2 == 0:
            a5_elems.append(perm)
    assert len(a5_elems) == 60

    def _perm_mul(p1: tuple[int, ...], p2: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(p1[p2[i]] for i in range(5))

    def _perm_inv(p1: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * 5
        for i, v in enumerate(p1):
            out[v] = i
        return tuple(out)

    # Conjugacy class of (0,1,2,3,4) in A_5 is 5A (size 12)
    c5_ref = (1, 2, 3, 4, 0)
    class_5A = {_perm_mul(_perm_mul(g, c5_ref), _perm_inv(g)) for g in a5_elems}
    assert len(class_5A) == 12

    def _a5_class(g: tuple[int, ...]) -> str:
        if g == (0, 1, 2, 3, 4):
            return "1A"
        g2 = _perm_mul(g, g)
        if g2 == (0, 1, 2, 3, 4):
            return "2A"
        g3 = _perm_mul(g2, g)
        if g3 == (0, 1, 2, 3, 4):
            return "3A"
        return "5A" if g in class_5A else "5B"

    # Represent Z[sqrt(5)] as exact integer pairs (a, b) -> a + b*sqrt(5)
    # 2*chi_3: 1A -> 6, 2A -> -2, 3A -> 0, 5A -> 1 + sqrt(5), 5B -> 1 - sqrt(5)
    # Theta = -chi_3 + chi_3' + chi_4: 1A -> 4, 2A -> 0, 3A -> 1, 5A -> -1 - sqrt(5), 5B -> -1 + sqrt(5)
    two_chi3_cls = {"1A": (6, 0), "2A": (-2, 0), "3A": (0, 0), "5A": (1, 1), "5B": (1, -1)}
    theta_cls = {"1A": (4, 0), "2A": (0, 0), "3A": (1, 0), "5A": (-1, -1), "5B": (-1, 1)}

    def _z5_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    invs = [_perm_inv(g) for g in a5_elems]
    K_mat: list[list[tuple[int, int]]] = []
    T_mat: list[list[tuple[int, int]]] = []
    for i in range(60):
        gi_inv = invs[i]
        k_row = []
        t_row = []
        for j in range(60):
            cls = _a5_class(_perm_mul(gi_inv, a5_elems[j]))
            k_row.append(two_chi3_cls[cls])
            t_row.append(theta_cls[cls])
        K_mat.append(k_row)
        T_mat.append(t_row)

    # Verify K^T = K, K^2 = 40*K, T*K = -20*K, tr(E) = tr(K)/40 = 9
    assert all(K_mat[i][j] == K_mat[j][i] for i in range(60) for j in range(60))
    assert sum(K_mat[i][i][0] for i in range(60)) == 360 and 360 // 40 == 9
    for i in range(60):
        for j in range(60):
            s_a, s_b = 0, 0
            t_a, t_b = 0, 0
            for k in range(60):
                p1 = _z5_mul(K_mat[i][k], K_mat[k][j])
                s_a += p1[0]
                s_b += p1[1]
                p2 = _z5_mul(T_mat[i][k], K_mat[k][j])
                t_a += p2[0]
                t_b += p2[1]
            assert (s_a, s_b) == (40 * K_mat[i][j][0], 40 * K_mat[i][j][1])
            assert (t_a, t_b) == (-20 * K_mat[i][j][0], -20 * K_mat[i][j][1])

    # Check v(g) = chi_3(g) = (1/2)*(2*chi_3(g)): ||2v||^2 = 240 => ||v||^2 = 60, (2v)^T T (2v) = -4800 => v^T T v = -1200
    two_v = K_mat[0]
    norm_2v_sq = sum(_z5_mul(two_v[i], two_v[i])[0] for i in range(60))
    assert norm_2v_sq == 240 and norm_2v_sq // 4 == 60
    quad_2v = (0, 0)
    for i in range(60):
        for j in range(60):
            term = _z5_mul(two_v[i], _z5_mul(T_mat[i][j], two_v[j]))
            quad_2v = (quad_2v[0] + term[0], quad_2v[1] + term[1])
    assert quad_2v == (-4800, 0) and quad_2v[0] // 4 == -1200

    # Fable rational-class-function blindness check on (1A, 2A, 3A, 5A, 5B) with sizes (1, 15, 20, 12, 12):
    # Every rational-valued class function F has F(5A) = F(5B), hence <F, chi_3 - chi_3'> = 0 and <F, Theta> = <F, chi_4>!
    cls_order = ["1A", "2A", "3A", "5A", "5B"]
    cls_sizes = [1, 15, 20, 12, 12]
    chi4_vals = [4, 0, 1, -1, -1]
    # Subfield permutation characters Ind_H^{A_5} 1:
    # H = 1, C_2, C_3, V_4, C_5, D_3, D_5, A_4, A_5
    perm_chars = [
        [60, 0, 0, 0, 0],
        [30, 2, 0, 0, 0],
        [20, 0, 2, 0, 0],
        [15, 3, 0, 0, 0],
        [12, 0, 0, 2, 2],
        [10, 2, 1, 0, 0],
        [6, 2, 0, 1, 1],
        [5, 1, 2, 0, 0],
        [1, 1, 1, 1, 1],
    ]
    for pc in perm_chars:
        assert pc[3] == pc[4]  # Equal on 5A and 5B!
        # <pc, chi_3 - chi_3'> = (1/60) * (12 * pc[5A] * sqrt(5) - 12 * pc[5B] * sqrt(5)) = 0
        assert 12 * pc[3] - 12 * pc[4] == 0
        # <pc, Theta> vs <pc, chi_4>
        ip_chi4 = sum(sz * f_val * c4 for sz, f_val, c4 in zip(cls_sizes, pc, chi4_vals))
        ip_theta_a = sum(sz * f_val * theta_cls[c_name][0] for sz, f_val, c_name in zip(cls_sizes, pc, cls_order))
        ip_theta_b = sum(sz * f_val * theta_cls[c_name][1] for sz, f_val, c_name in zip(cls_sizes, pc, cls_order))
        assert (ip_theta_a, ip_theta_b) == (ip_chi4, 0)

    return {
        "hashes": {"prompt": h_prompt[:16], "response": h_resp[:16], "lean": h_lean[:16]},
        "lean_companion": lean_meta,
        "e11a1_j": str(j_11a1),
        "e11a1_trace_19": 0,
        "totreal_a5_disc": 41959**2,
        "frob_census_p_le_250_counts": {k: len(v) for k, v in classes_250.items()},
        "gram_spectral_lower_bounds": {
            "rows_12_X_ge_67": str(lb_12),
            "rows_14_X_ge_73": str(lb_14),
            "exceeds_w6_floor_225_19796": lb_14 > Fraction(225, 19796),
        },
        "full_a5_projection_eigenvalue": -20,
        "fable_5a_5b_blindness_verified": True,
    }


# =============================================================================
# STAGE 4: W7-03 — Mixed Shimura Oscillator & Graded Jacobi + Septic X_7
# =============================================================================

def _verify_lie_lattice(c_mats: list[sp.Matrix]) -> sp.Matrix:
    n = len(c_mats)
    for i in range(n):
        assert c_mats[i].shape == (n, n)
    # alt: c[i][k, j] == -c[j][k, i]
    for i in range(n):
        for j in range(n):
            for k in range(n):
                assert c_mats[i][k, j] == -c_mats[j][k, i], f"alt failed at {(i, j, k)}"
    # jac: c[i]*c[j] - c[j]*c[i] == sum_k c[i][k, j] * c[k]
    for i in range(n):
        for j in range(n):
            lhs = c_mats[i] * c_mats[j] - c_mats[j] * c_mats[i]
            rhs = sp.zeros(n, n)
            for k in range(n):
                if c_mats[i][k, j] != 0:
                    rhs += c_mats[i][k, j] * c_mats[k]
            assert lhs == rhs, f"jac failed at {(i, j)}"
    # Killing matrix K_{i,j} = tr(c_i * c_j)
    K = sp.Matrix(n, n, lambda i, j: (c_mats[i] * c_mats[j]).trace())
    return K


def _ad_mat(c_mats: list[sp.Matrix], x: list) -> sp.Matrix:
    n = len(c_mats)
    out = sp.zeros(n, n)
    for i, xi in enumerate(x):
        if xi != 0:
            out += xi * c_mats[i]
    return out


def check_stage_w7_03() -> dict:
    h_prompt = _verify_hash("W7-03-prompt")
    h_resp = _verify_hash("W7-03-response")
    h_lean = _verify_hash("W7-03-lean")
    lean_meta = _verify_lean_companion_hygiene(
        "attacks/lean_direct/Wave7_MixedJacobi_ZP_And_SepticSextics.lean",
        expected_thms=53,
    )
    _verify_archive_anchors(
        {
            "ZilberPinkConjecture.lean": [
                "structure Datum (n : ℕ) where",
                "def Pure (J : Fin n → ℝ) : Prop :=",
                "def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=",
                "def OptimalBound (C : ℕ → ℕ) : Prop :=",
            ],
            "ZilberPinkHeights.lean": [
                "def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=",
                "def HeightsAtMost (c : ℕ → ℕ) : Prop :=",
            ],
            "FourTermEquation.lean": [
                "def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 →",
            ],
        }
    )

    # 1. Why dim-3 Heisenberg, dim-6 sl_2 \ltimes H, and dim-4 graded Heisenberg fail
    c_heis3 = [
        sp.Matrix([[0, 0, 0], [0, 0, 0], [0, 1, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, 0], [-1, 0, 0]]),
        sp.zeros(3, 3),
    ]
    K_heis3 = _verify_lie_lattice(c_heis3)
    assert K_heis3 == sp.zeros(3, 3)
    w0, w1, w2 = sp.symbols("w0 w1 w2")
    assert _ad_mat(c_heis3, [w0, w1, w2]) * sp.Matrix([0, 0, 1]) == sp.zeros(3, 1)  # Never 2*Z!

    # Dim-6 ungraded Jacobi (H, E, F, X, Y, Z): Z (index 5) is central => [w, Z] = 0 for all w
    c_jac6 = [
        sp.Matrix([[0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 0, -2, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0]]),
        sp.Matrix([[0, 0, 1, 0, 0, 0], [-2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]),
        sp.Matrix([[0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 1, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0]]),
        sp.zeros(6, 6),
    ]
    _verify_lie_lattice(c_jac6)
    w_syms6 = list(sp.symbols("u0:6"))
    assert _ad_mat(c_jac6, w_syms6) * sp.Matrix([0, 0, 0, 0, 0, 1]) == sp.zeros(6, 1)  # Never 2*Z!

    # Dim-4 graded Heisenberg (W, X, Y, Z): Datum holds, but g_0 = R*W => 4*ad(a*W)^2(X) = 4*a^2*X != -X over R!
    c_heis4 = [
        sp.diag(0, 1, 1, 2),
        sp.Matrix([[0, 0, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1, 0]]),
        sp.Matrix([[0, 0, 0, 0], [0, 0, 0, 0], [-1, 0, 0, 0], [0, -1, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [-2, 0, 0, 0]]),
    ]
    K_heis4 = _verify_lie_lattice(c_heis4)
    assert K_heis4 == sp.diag(6, 0, 0, 0)
    a_real = sp.Symbol("a_real", real=True)
    # 4*ad(a*W)^2(X) + X = (4*a^2 + 1)*X; 4*a^2 + 1 > 0 for all real a!
    assert sp.solve(4 * a_real**2 + 1, a_real) == []

    # 2. Dim-5 Oscillator Datum (W, T, X, Y, Z)
    c_osc5 = [
        sp.diag(0, 0, 1, 1, 2),
        sp.Matrix([[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, -1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [-1, 0, 0, 0, 0], [0, -1, 0, 0, 0], [0, 0, 0, 1, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [-2, 0, 0, 0, 0]]),
    ]
    K_osc5 = _verify_lie_lattice(c_osc5)
    assert K_osc5 == sp.diag(6, -2, 0, 0, 0)
    ad_W5 = c_osc5[0]
    assert ad_W5 * (ad_W5 - sp.eye(5)) * (ad_W5 - 2 * sp.eye(5)) == sp.zeros(5, 5)
    ad_J5 = _ad_mat(c_osc5, [0, sp.Rational(1, 2), 0, 0, 0])
    assert K_osc5 * (sp.eye(5) + 2 * ad_J5**2) == sp.diag(6, -2, 0, 0, 0)
    assert (4 * ad_J5**2) * sp.Matrix([0, 0, 1, 0, 0]) == sp.Matrix([0, 0, -1, 0, 0])
    assert (4 * ad_J5**2) * sp.Matrix([0, 0, 0, 1, 0]) == sp.Matrix([0, 0, 0, -1, 0])
    vx_s, vy_s = sp.symbols("vx vy")
    v_w1 = [0, 0, vx_s, vy_s, 0]
    pol5 = _ad_mat(c_osc5, v_w1) * (ad_J5 * sp.Matrix(v_w1))
    assert pol5 == sp.Matrix([0, 0, 0, 0, (vx_s**2 + vy_s**2) / 2])

    # Frame B_0(z, t), period point mu(z, t), and Heisenberg A(a, b, c)
    z_s, t_s, a_s, b_s, c_s = sp.symbols("z t a b c")
    mu5 = [sp.Rational(-1, 2), -sp.I / 2, z_s / 2, sp.I * z_s / 2, t_s]
    B0_5 = sp.Matrix(
        [
            [sp.I * z_s, 2 * t_s + sp.I * z_s**2 / 2],
            [z_s, z_s**2 / 2],
            [sp.I, sp.I * z_s],
            [1, 0],
            [0, 1],
        ]
    )
    assert sp.simplify(_ad_mat(c_osc5, mu5).T * B0_5 + B0_5) == sp.zeros(5, 2)
    assert 5 - (_ad_mat(c_osc5, [sp.Rational(-1, 2), -sp.I / 2, 0, 0, 0]) + sp.eye(5)).rank() == 2

    N5 = _ad_mat(c_osc5, [0, 0, a_s, b_s, c_s])
    assert N5**3 == sp.zeros(5, 5)
    A5_heis = sp.expand(sp.eye(5) + N5 + sp.Rational(1, 2) * N5**2)
    assert A5_heis == sp.Matrix(
        [
            [1, 0, 0, 0, 0],
            [0, 1, 0, 0, 0],
            [-a_s, b_s, 1, 0, 0],
            [-b_s, -a_s, 0, 1, 0],
            [-2 * c_s, -(a_s**2 + b_s**2) / 2, -b_s, a_s, 1],
        ]
    )
    # Dimension sum 1 + sum_{r=1}^q 8r == 1 + 4*q*(q+1) and C(delta) = 1 + 4*delta >= 8*floor(delta/2)
    for delta_val in range(0, 20):
        q_val = delta_val // 2
        assert 1 + sum(8 * r for r in range(1, q_val + 1)) == 1 + 4 * q_val * (q_val + 1)
        assert 8 * q_val <= 4 * delta_val < 1 + 4 * delta_val

    # 3. Dim-7 Graded Jacobi Datum (W, H, E, F, X, Y, Z)
    c_jac7 = [
        sp.diag(0, 0, 0, 0, 1, 1, 2),
        sp.Matrix([[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0], [0, 0, 0, -2, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, -2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [-1, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0]]),
        sp.Matrix([[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0, 0, 0]]),
    ]
    K_jac7 = _verify_lie_lattice(c_jac7)
    assert K_jac7 == sp.Matrix(
        [
            [6, 0, 0, 0, 0, 0, 0],
            [0, 10, 0, 0, 0, 0, 0],
            [0, 0, 0, 5, 0, 0, 0],
            [0, 0, 5, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 0],
        ]
    )
    ad_J7 = _ad_mat(c_jac7, [0, 0, sp.Rational(-1, 2), sp.Rational(1, 2), 0, 0, 0])
    assert K_jac7 * (sp.eye(7) + 2 * ad_J7**2) == sp.diag(6, -10, -5, -5, 0, 0, 0)
    v_w1_7 = [0, 0, 0, 0, vx_s, vy_s, 0]
    assert _ad_mat(c_jac7, v_w1_7) * (ad_J7 * sp.Matrix(v_w1_7)) == sp.Matrix(
        [0, 0, 0, 0, 0, 0, (vx_s**2 + vy_s**2) / 2]
    )

    # Full Jacobi frame B(tau, z, T), period point mu, and SL_2(Z) S-generator weight 3k / index -2m
    tau_s, tau_b, T_big = sp.symbols("tau tau_b T_big")
    D_im = tau_s - tau_b

    def _B_jac(tt, zz, TT) -> sp.Matrix:
        return sp.Matrix(
            [
                [0, zz, 2 * TT],
                [2 * tt, zz, 0],
                [1, 0, 0],
                [-(tt**2), -tt * zz, -(zz**2) / 2],
                [0, 1, 0],
                [0, -tt, -zz],
                [0, 0, 1],
            ]
        )

    mu7 = [
        sp.Rational(-1, 2),
        (tau_s + tau_b) / (2 * D_im),
        -tau_s * tau_b / D_im,
        1 / D_im,
        -tau_b * z_s / D_im,
        -z_s / D_im,
        T_big - z_s**2 / (2 * D_im),
    ]
    B7 = _B_jac(tau_s, z_s, T_big)
    assert sp.simplify(_ad_mat(c_jac7, mu7).T * B7 + B7) == sp.zeros(7, 3)
    assert 7 - (_ad_mat(c_jac7, [sp.Rational(-1, 2), 0, sp.I / 2, -sp.I / 2, 0, 0, 0]) + sp.eye(7)).rank() == 3

    N_E7 = c_jac7[2]
    N_mF7 = -c_jac7[3]
    gamma_T7 = sp.eye(7) + N_E7 + sp.Rational(1, 2) * N_E7**2
    gamma_S7 = gamma_T7 * (sp.eye(7) + N_mF7 + sp.Rational(1, 2) * N_mF7**2) * gamma_T7
    assert gamma_S7.det() == 1
    SB7 = sp.simplify(gamma_S7.T * B7)
    g_S7 = SB7.extract([2, 4, 6], [0, 1, 2])
    assert sp.simplify(g_S7.det()) == tau_s**3  # Proves w_Jac = 3k!
    assert sp.simplify(SB7 * g_S7.inv() - _B_jac(-1 / tau_s, z_s / tau_s, T_big - z_s**2 / (2 * tau_s))) == sp.zeros(
        7, 3
    )  # Proves M = -2m!

    # Cusp discriminant check on psi = eta^18 * theta_1^2: 4n - r^2 = 3 + 4k + (m1 - m2)^2 >= 3
    # and on psi^4: 16n - r^2 >= 48 (attained at n=4, r=+-4)
    min_disc_psi = min(
        4 * (Fraction(3, 4) + k_idx + Fraction((2 * m1 + 1) ** 2 + (2 * m2 + 1) ** 2, 8)) - (m1 + m2 + 1) ** 2
        for k_idx in range(4)
        for m1 in range(-4, 5)
        for m2 in range(-4, 5)
    )
    assert min_disc_psi == 3
    assert 4 * (4 * int(min_disc_psi)) == 48

    # Exact CutOutOverIntegers finite count check at small (b, r):
    # b=0 -> 0 (AlgebraicOfSize 0 is empty since SizeAtMost 0 forces P=0);
    # b=1, r=0 (Option Empty has 1 variable => comb(2,1)=2 monomials => 3^2=9 polys => 1 * 9 * 2^9 = 4608)
    for b_val, r_val, exp_upper in [(0, 2, 0), (1, 0, 4608)]:
        cnt_upper = (
            b_val
            * ((2 * b_val + 1) ** (b_val + 1))
            * (2 ** ((2 * b_val + 1) ** math.comb(b_val + r_val + 1, r_val + 1)))
        )
        assert cnt_upper == exp_upper

    # 4. Septic X_7 Wronskian identity, genus budgets, 147-line incidence, & s_2 local negative control
    d_sym, g_sym, e_sym = sp.symbols("d g e")
    total_w_deg = 21 * d_sym + 3 * (2 * g_sym - 2)
    forced_w_deg = 20 * d_sym + 2 * e_sym
    r_raw = sp.simplify(total_w_deg - forced_w_deg)
    assert r_raw == d_sym + 6 * g_sym - 6 - 2 * e_sym

    # Rational sextics (d=6, g=0) -> e=0, R_raw=0
    sextic_sols = [(e_v, r_v) for e_v in range(10) for r_v in range(20) if 2 * e_v + r_v == 6 + 0 - 6]
    assert sextic_sols == [(0, 0)]
    # Elliptic quintics (d=5, g=1) -> (0,5), (1,3), (2,1)
    quintic_g1_sols = [(e_v, r_v) for e_v in range(10) for r_v in range(20) if 2 * e_v + r_v == 5 + 6 - 6]
    assert quintic_g1_sols == [(0, 5), (1, 3), (2, 1)]
    # Elliptic sextics (d=6, g=1) -> (0,6), (1,4), (2,2), (3,0)
    sextic_g1_sols = [(e_v, r_v) for e_v in range(10) for r_v in range(20) if 2 * e_v + r_v == 6 + 6 - 6]
    assert sextic_g1_sols == [(0, 6), (1, 4), (2, 2), (3, 0)]

    # Local negative control for s_2: F_0=1, F_1=-1+t, F_2=-1+t+t^2, F_3=1-2t-t^2
    F_loc = [sp.Integer(1), -1 + t_s, -1 + t_s + t_s**2, 1 - 2 * t_s - t_s**2]
    assert sp.expand(sum(F_loc)) == 0
    assert [int(fi.subs(t_s, 0)) for fi in F_loc] == [1, -1, -1, 1]
    assert sp.expand(F_loc[0] + F_loc[1]) == t_s and sp.expand(F_loc[0] + F_loc[2]) == t_s + t_s**2
    W_loc = sp.Matrix(
        [
            [F_loc[0], F_loc[1], F_loc[2]],
            [sp.diff(F_loc[0], t_s), sp.diff(F_loc[1], t_s), sp.diff(F_loc[2], t_s)],
            [sp.diff(F_loc[0], t_s, 2), sp.diff(F_loc[1], t_s, 2), sp.diff(F_loc[2], t_s, 2)],
        ]
    )
    assert sp.expand(W_loc.det()) == 2  # Constant nonzero Wronskian despite two simple pair-sum zeros!

    return {
        "hashes": {"prompt": h_prompt[:16], "response": h_resp[:16], "lean": h_lean[:16]},
        "lean_companion": lean_meta,
        "low_dim_obstructions_verified": ["dim3_heisenberg", "dim4_no_pure", "dim6_ungraded_jacobi"],
        "oscillator_dim5_optimal_bound": "1 + 4*delta",
        "jacobi_dim7_dictionary": {"w_Jac": "3*k", "M": "-2*m", "pencil_delta": 20, "min_cusp_disc_psi4": 48},
        "septic_x7_profiles": {
            "rational_sextic_d6_g0": sextic_sols,
            "elliptic_quintic_d5_g1": quintic_g1_sols,
            "elliptic_sextic_d6_g1": sextic_g1_sols,
            "local_s2_wronskian_det": 2,
        },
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
        choices=("w7_l1", "w7_01", "w7_02", "w7_03", "all"),
        default="all",
        help="Run a single checkpointable audit stage (w7_l1, w7_01, w7_02, w7_03) or all stages (default: all).",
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
        ("w7_l1", "stage_w7_l1", check_stage_w7_l1),
        ("w7_01", "stage_w7_01", check_stage_w7_01),
        ("w7_02", "stage_w7_02", check_stage_w7_02),
        ("w7_03", "stage_w7_03", check_stage_w7_03),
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
        f"PASS: webui_audit_w7_batch1_carbon_check.py | stage={args.stage} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
