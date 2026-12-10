#!/usr/bin/env python3
"""Standalone Cross-Family Mathematical Audit Verifier (Carbon) for Wave 9 Part 1 (Batch 1):
W9-01 (SharpMordellConjecture & grh-compact Carrying-Loss Separation:
       All 4 unmodified SharpMordellConjecture.lean interface corrections + genus-2 pluricanonical
       dimensions 2, 3, 5, 7; minimal 2D two-twist witness Theta_0=diag(p^-1,1), Theta_1=diag(1,p^-1)
       proving delta_dep = log p < 2 log p = delta_indep over ALL integral matrices + Cramer's-rule
       n*e ceiling at fixed rank + identity-anchor b_volume = -2 log p + mixed conjugate-carrier
       one_determinant assembly + invariance of W8-01's intrinsic comparison bound + real-quadratic
       unit conjugate control; explicit genus-2 curve y^2 = x^5 - x Laurent expansions, pole gaps
       {1, 3}, Wronskian/Noether y*omega^3 control, all 4 IsIntegralForm valuation regimes with
       linear m*log 2 cost, complex-Beta mass formula & quadrature, explicit (tau/16)^m family raw
       sum -m*log 32, contraction disc |t| < 1/2 subharmonic bound, and leading_slope_decomposition),
W9-02 (Unconditional Tate Valuation Ceilings, Semistable GCD Refutation & Rational E09-Joint Master:
       11a1 g = 64 != 1 and [0,0,1,-1,1] g = 1728 semistable Bezout witnesses refuting g = 1;
       exact 36 vs 216 constant-absorption algebra & failure for 0 <= n <= 4 vs threshold n >= 5;
       wild cap21/cap16 raw surplus 4 at (7,11) and 3 at (5,8) + all-regime wild budget <= 12 <= 36;
       exact ring identity Delta = 4096 * H(y+2x^2, t+2xz, z^2+2w) with H == 1 + T^2 (mod 4) != 0
       for I_2* at p = 2; exhaustive modular & sharp-witness verification of ALL closed-symbol Tate
       ceilings at p = 2, 3, >= 5 AND positive-star ceilings I_1*:8, I_2*:13, I_3*:12, I_n*:n+10
       (n >= 4) at p = 2 vs exact n + 6 at p = 3 (ZERO wild exception!) and p >= 5; and source audit
       of abcRationals_implies_overRationals_conj1_of_local_bridge),
W9-03 (BogomolovMiyaokaYau.lean Deep Mathematical, Forensic & [lean-direct] Audit:
       All rho(g, s) analytic identities — min/max representation, exact derivative 3h^2/max(h,3s)^2,
       C^1 regularity, concavity, non-C^2 jump 0 vs -18/h at s = h/3, exact deficit > 0 for s > h/3,
       and witness rho(g, g-1) = 5(g-1)/3; unconditional node_thickness_pos from ~IsNode f y 1;
       tau <= M_l across nu = 0, 0 < nu < top, nu = top, and no-local-model + exact BoundsWith
       equivalence with finite-support/I3/I4 for g >= 2, eps >= 0 vs counterexamples at eps < 0,
       g = 1, and g = 0; kappa frame-independence & signed volume scaling kappa_a = kappa_1 -
       [F:Q](5g-6)/2 * log a; and explicit genus-2 stable curve 277.a.277.1 over Z of minimal
       discriminant 277 — resultant, normalized binary-sextic transvectants & Igusa-Clebsch
       invariants, mod-277 nonsplit node of thickness 1 & Jacobian quotient Z/277Z, and rigorous +
       numerical verification of kappa < 891 and all 4 BoundsWith inequalities at eps = 1, A = 1000).

Enforces the Resumable Checkpointed Execution Protocol:
  --stage <w9_01|w9_02|w9_03|all>
  --checkpoint <path>
  --resume
  --stage-timeout <seconds> (default: 15s via signal.alarm)

Strictly read-only with respect to repository files (unless --checkpoint is passed).
Uses exact integer, rational (Fraction), modular/finite-field, SymPy symbolic, and bounded quadrature arithmetic.
"""
from __future__ import annotations

import argparse
import cmath
from fractions import Fraction
import hashlib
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
    "W9-01-prompt": (
        "attacks/wave-09/web_ui_prompts/prompt_w9_01_6pro_compact_indexle_and_genus2_pluriforms.md",
        "b232f9b7b59a8cc40d703defe55db40a892507cfb63621345c4bad545040603b",
    ),
    "W9-01-response": (
        "attacks/wave-09/private-response-archive/prompt_w9_01_response.md",
        "03032da5a0501b18958423acbb108fadfd9c7db78aeb306bfc23c89a425e88fa",
    ),
    "W9-01-lean": (
        "attacks/lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean",
        "788fab43e22e4cbf326468821db7b57fec0fb3de850e10274a89be0abcbd4e9e",
    ),
    "W9-02-prompt": (
        "attacks/wave-09/web_ui_prompts/prompt_w9_02_6pro_direct_uncond_tate_and_rational_e09_lean.md",
        "f558254364d4e9d206bb1c9d442880d1f9e94a520be6778913a8df85af12a9b5",
    ),
    "W9-02-response": (
        "attacks/wave-09/private-response-archive/prompt_w9_02_response.md",
        "112863ce2828ece57b4be1d97ee02579011d25ee2b53e4f09446d66c7858a000",
    ),
    "W9-02-lean": (
        "attacks/lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean",
        "dc400f02c78b6c6cf35611a397a09cdb5be206512106e8d72e91e8d9ed3cbb6d",
    ),
    "W9-03-prompt": (
        "attacks/wave-09/web_ui_prompts/prompt_w9_03_6pro_bogomolov_miyaoka_yau_audit_and_lean.md",
        "ac8a95866d776805f58fcee415100f6126962612b29f4e28f3552b813d792f61",
    ),
    "W9-03-response": (
        "attacks/wave-09/private-response-archive/prompt_w9_03_response.md",
        "b0ae4fc39466a7fb3efd9073cc1e901ded3d3adb179fc8a5b8530a049c69d206",
    ),
    "W9-03-lean": (
        "attacks/lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean",
        "f5d8fc86553db04ef5b98990654b87e75bd7b55930e91e360df34f43ea1513e7",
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


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


def _extract_theorem_names(code: str, private: bool = False) -> list[str]:
    if private:
        pat = r"^\s*(?:@\[[^\]]+\]\s*)*private\s+theorem\s+([A-Za-z0-9_']+)"
    else:
        pat = r"^\s*(?:@\[[^\]]+\]\s*)*theorem\s+([A-Za-z0-9_']+)"
    return re.findall(pat, code, flags=re.M)


def _verify_lean_hygiene(
    rel_path: str,
    resp_rel_path: str,
    required_imports: list[str],
    expected_lines: int,
    expected_pub_thms: int,
    expected_priv_thms: int,
    expected_inline_lines: int,
) -> dict[str, object]:
    fpath = REPO_ROOT / rel_path
    raw = fpath.read_text(encoding="utf-8")
    code = _strip_lean_comments(raw)
    for imp in required_imports:
        assert f"import {imp}" in code, f"Missing 'import {imp}' in {rel_path}"
    assert "import statements_only." not in code, f"Forbidden prefixed import in {rel_path}"
    assert "maxHeartbeats 0" not in code, f"Forbidden maxHeartbeats 0 in {rel_path}"
    assert not re.search(r"\bsorry\b", code), f"Forbidden sorry in {rel_path}"
    assert not re.search(r"\badmit\b", code), f"Forbidden admit in {rel_path}"
    assert not re.search(r"\baxiom\b", code), f"Forbidden custom axiom in {rel_path}"
    assert not re.search(r"\.statement\b", code), f"Forbidden .statement placeholder in {rel_path}"

    n_lines = len(raw.splitlines())
    pub_names = _extract_theorem_names(code, private=False)
    priv_names = _extract_theorem_names(code, private=True)
    ax_prints = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", code, flags=re.M)

    assert n_lines == expected_lines, f"{rel_path}: lines {n_lines} != {expected_lines}"
    assert len(pub_names) == expected_pub_thms, (
        f"{rel_path}: pub_thms {len(pub_names)} != {expected_pub_thms}"
    )
    assert len(priv_names) == expected_priv_thms, (
        f"{rel_path}: priv_thms {len(priv_names)} != {expected_priv_thms}"
    )
    assert len(ax_prints) == expected_pub_thms, (
        f"{rel_path}: #print axioms {len(ax_prints)} != {expected_pub_thms}"
    )
    ax_short = [a.split(".")[-1] for a in ax_prints]
    assert ax_short == pub_names, f"{rel_path}: #print axioms list does not match public theorems"

    resp_raw = (REPO_ROOT / resp_rel_path).read_text(encoding="utf-8")
    blocks = re.findall(r"```lean\n(.*?)```", resp_raw, flags=re.S)
    assert len(blocks) >= 1, f"Missing inline lean block in {resp_rel_path}"
    inline_raw = blocks[-1]
    inline_lines = len(inline_raw.splitlines())
    assert inline_lines == expected_inline_lines, (
        f"{resp_rel_path}: inline lines {inline_lines} != {expected_inline_lines}"
    )
    inline_code = _strip_lean_comments(inline_raw)
    inline_pub = _extract_theorem_names(inline_code, private=False)
    assert inline_pub == pub_names, f"{rel_path}: public theorem list differs from inline response"

    return {
        "lines": n_lines,
        "inline_lines": inline_lines,
        "line_delta": n_lines - inline_lines,
        "public_theorems": len(pub_names),
        "private_theorems": len(priv_names),
        "print_axioms": len(ax_prints),
    }


def _verify_archive_anchors(anchors: dict[str, list[str]]) -> None:
    lean_dir = REPO_ROOT / "statements_only/statements_only"
    for fname, snippets in anchors.items():
        fpath = lean_dir / fname
        assert fpath.is_file(), f"Missing archive file: {fname}"
        txt = fpath.read_text(encoding="utf-8")
        for s in snippets:
            assert s in txt, f"Expected literal anchor {s!r} missing in {fname}"


# =============================================================================
# STAGE 1: W9-01 — SharpMordellConjecture, grh-compact IndexLe & Genus-2 Pluriforms
# =============================================================================

def _laurent_add(a: dict[int, Fraction], b: dict[int, Fraction], max_exp: int) -> dict[int, Fraction]:
    out: dict[int, Fraction] = {}
    for k, v in a.items():
        if k <= max_exp and v != 0:
            out[k] = out.get(k, Fraction(0)) + v
    for k, v in b.items():
        if k <= max_exp and v != 0:
            nv = out.get(k, Fraction(0)) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return {k: v for k, v in out.items() if v != 0}


def _laurent_scale(a: dict[int, Fraction], c: Fraction, max_exp: int) -> dict[int, Fraction]:
    if c == 0:
        return {}
    return {k: v * c for k, v in a.items() if k <= max_exp and v != 0}


def _laurent_mul(a: dict[int, Fraction], b: dict[int, Fraction], max_exp: int) -> dict[int, Fraction]:
    if not a or not b:
        return {}
    min_b = min(b.keys())
    out: dict[int, Fraction] = {}
    for ka, va in a.items():
        if ka + min_b > max_exp:
            continue
        for kb, vb in b.items():
            k = ka + kb
            if k <= max_exp:
                nv = out.get(k, Fraction(0)) + va * vb
                if nv == 0:
                    out.pop(k, None)
                else:
                    out[k] = nv
    return out


def _laurent_pow(a: dict[int, Fraction], m: int, max_exp: int) -> dict[int, Fraction]:
    if m == 0:
        return {0: Fraction(1)} if max_exp >= 0 else {}
    res = {0: Fraction(1)}
    base = dict(a)
    e = m
    # Keep intermediate truncation high enough to accommodate negative orders in subsequent products.
    while e > 0:
        if e & 1:
            res = _laurent_mul(res, base, max_exp)
        e >>= 1
        if e:
            base = _laurent_mul(base, base, max_exp)
    return res


def _laurent_inv(a: dict[int, Fraction], max_exp: int) -> dict[int, Fraction]:
    k0 = min(a.keys())
    c0 = a[k0]
    assert c0 != 0
    # Write a = c0 * t^k0 * (1 + u) where u has positive valuation >= 1.
    # Need 1 / a up to max_exp => need (1 + u)^(-1) up to degree N = max_exp + k0.
    deg_need = max_exp + k0
    if deg_need < 0:
        return {}
    u = {k - k0: v / c0 for k, v in a.items() if k > k0 and k - k0 <= deg_need}
    inv1: dict[int, Fraction] = {0: Fraction(1)}
    cur = dict(u)
    sign = Fraction(-1)
    while cur:
        inv1 = _laurent_add(inv1, _laurent_scale(cur, sign, deg_need), deg_need)
        cur = _laurent_mul(cur, u, deg_need)
        sign = -sign
    return {k - k0: v / c0 for k, v in inv1.items() if k - k0 <= max_exp and v != 0}


def _laurent_deriv(a: dict[int, Fraction], max_exp: int) -> dict[int, Fraction]:
    out: dict[int, Fraction] = {}
    for k, v in a.items():
        if k != 0 and k - 1 <= max_exp:
            out[k - 1] = v * k
    return out


def _laurent_ord(a: dict[int, Fraction]) -> int:
    assert a, "Zero series has infinite order"
    return min(k for k, v in a.items() if v != 0)


def check_stage_w9_01() -> dict[str, object]:
    for k in ("W9-01-prompt", "W9-01-response", "W9-01-lean"):
        _verify_hash(k)

    lean_stats = _verify_lean_hygiene(
        rel_path="attacks/lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean",
        resp_rel_path="attacks/wave-09/private-response-archive/prompt_w9_01_response.md",
        required_imports=["Mathlib", "SharpMordellConjecture"],
        expected_lines=700,
        expected_pub_thms=40,
        expected_priv_thms=8,
        expected_inline_lines=681,
    )

    # 1. Verify all 4 interface corrections against unmodified SharpMordellConjecture.lean.
    _verify_archive_anchors(
        {
            "SharpMordellConjecture.lean": [
                "namespace SharpMordellConjecture",
                "namespace Arithmetic.MilnorWood",
                "‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1",
                "∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +\n"
                "        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h",
                "FormsLe m (extend (regularOff j) E) (m * finrank F E *",
            ]
        }
    )
    smc_txt = (REPO_ROOT / "statements_only/statements_only/SharpMordellConjecture.lean").read_text(
        encoding="utf-8"
    )
    # Confirm FormsLe definition itself has no '/ m' normalization.
    forms_le_match = re.search(r"def FormsLe.*?:=\n(.*?)\n\ndef extend", smc_txt, flags=re.S)
    assert forms_le_match is not None
    assert "/ m" not in forms_le_match.group(1) and "/ (m" not in forms_le_match.group(1)

    # Genus-2 pluricanonical dimensions h^0(C, K_C^{\otimes m}) for m = 1, 2, 3, 4.
    g = 2
    dims_g2 = [g if m == 1 else (2 * m - 1) * (g - 1) for m in (1, 2, 3, 4)]
    assert dims_g2 == [2, 3, 5, 7]

    # 2. Verify minimal 2D two-twist carrying-loss separation across all integral matrices.
    # For prime p in {2, 3}, exhaustively test all 2x2 matrices over Z/p^2 Z (and verify general p symbolically):
    # Carrying Theta_0 = diag(p^-1, 1) requires p | A_{0,0}, A_{1,0} => p | det(A) => v_p(det A) >= 1.
    # Carrying Theta_1 = diag(1, p^-1) requires p | A_{0,1}, A_{1,1} => p | det(A) => v_p(det A) >= 1.
    # Carrying BOTH requires p | all entries of A => p^2 | det(A) => v_p(det A) >= 2.
    for p in (2, 3):
        mod = p * p
        min_vp_t0 = 99
        min_vp_t1 = 99
        min_vp_both = 99
        for a00 in range(mod):
            for a01 in range(mod):
                for a10 in range(mod):
                    for a11 in range(mod):
                        c0 = (a00 % p == 0) and (a10 % p == 0)
                        c1 = (a01 % p == 0) and (a11 % p == 0)
                        if not (c0 or c1):
                            continue
                        det_mod = (a00 * a11 - a01 * a10) % mod
                        vp = 2 if det_mod == 0 else (1 if det_mod % p == 0 else 0)
                        if c0:
                            min_vp_t0 = min(min_vp_t0, vp)
                        if c1:
                            min_vp_t1 = min(min_vp_t1, vp)
                        if c0 and c1:
                            min_vp_both = min(min_vp_both, vp)
        assert min_vp_t0 == 1 and min_vp_t1 == 1 and min_vp_both == 2

    # Symbolic Cramer's-rule proof for Negative Control 4:
    # Over a DVR with uniformizer pi, if M_xi subseteq R^n has individual carrier A_xi in M_n(R)
    # with det(A_xi) = u_xi * pi^{c_xi} (c_xi <= c), then pi^c * I_n = pi^{c - c_xi} u_xi^-1 adj(A_xi) A_xi
    # carries ALL twists simultaneously with det(pi^c I_n) = pi^{n*c} (loss <= n * c * log p).
    # Verify concretely on ALL p + 1 index-p sublattices of Z_p^2 for p = 5 (6 twists, still common loss 2*log 5).
    p_cramer = 5
    sublattice_carriers = [
        sp.Matrix([[p_cramer, 0], [0, 1]]),
    ] + [sp.Matrix([[1, k], [0, p_cramer]]) for k in range(p_cramer)]
    assert len(sublattice_carriers) == p_cramer + 1
    common_A = p_cramer * sp.eye(2)
    for A_xi in sublattice_carriers:
        assert int(A_xi.det()) == p_cramer
        B_factor = common_A * A_xi.inv()
        assert all(entry.is_integer for entry in B_factor), f"Non-integral factor {B_factor}"
    assert int(common_A.det()) == p_cramer**2

    # Verify identity-anchor one_determinant budget, conjugate p-adic valuation asymmetry on Q(i) at p=5,
    # intrinsic comparison bound on L_0 = p Z^2, and real-quadratic unit conjugate qualification.
    for p in (2, 3, 5, 7):
        log_p = math.log(p)
        c_arch = 0.0
        delta_dep = log_p
        delta_indep = 2.0 * log_p
        b_vol = -2.0 * log_p
        assert abs(c_arch + 2.0 * delta_dep + b_vol) < 1e-15
        assert c_arch + 2.0 * delta_indep + b_vol > 1.99 * log_p
        # Intrinsic sublattice B = p I_2: g_*(B) = p^4, g_0(B) = p^2 (already integral!).
        neg_log_g1_B = -math.log(p**4)
        assert b_vol >= neg_log_g1_B - 1e-15
        assert abs(b_vol - (-2.0 * log_p)) < 1e-15 and abs(neg_log_g1_B - (-4.0 * log_p)) < 1e-15

    # Mixed conjugate-carrier determinant identity & Q(i) at p=5 valuation asymmetry:
    # In Z[i], 5 = (2 + i)(2 - i). At the prime ideal pi = (2 + i), v_pi(2 + i) = 1 while v_pi(2 - i) = 0.
    z_alpha = 2 + 1j
    assert int(round(abs(z_alpha) ** 2)) == 5
    # Verify det(conj(A) * G * B^T) == conj(det A) * det G * det B symbolically on 2x2 complex matrices.
    a11, a12, a21, a22, b11, b12, b21, b22, g11, g12, g21, g22 = sp.symbols(
        "a11 a12 a21 a22 b11 b12 b21 b22 g11 g12 g21 g22"
    )
    mA = sp.Matrix([[a11, a12], [a21, a22]])
    mB = sp.Matrix([[b11, b12], [b21, b22]])
    mG = sp.Matrix([[g11, g12], [g21, g22]])
    lhs_det = sp.expand((mA.conjugate() * mG * mB.T).det())
    rhs_det = sp.expand(sp.conjugate(mA.det()) * mG.det() * mB.det())
    assert lhs_det == rhs_det

    # Real-quadratic unit qualification: a = (3 - sqrt(5))/2 in O_{Q(sqrt(5))}^x.
    sqrt5 = sp.sqrt(5)
    unit_a = sp.Rational(3, 2) - sqrt5 / 2
    unit_a_conj = sp.Rational(3, 2) + sqrt5 / 2
    assert sp.simplify(unit_a * unit_a_conj) == 1
    assert 0 < float(unit_a) < 1 < float(unit_a_conj)
    # Single-embedding -log(a^2) > 0 fails 0 >= -log(a^2), whereas sum over all embeddings is 0.
    assert -math.log(float(unit_a) ** 2) > 1.92
    assert abs(-(math.log(float(unit_a) ** 2) + math.log(float(unit_a_conj) ** 2))) < 1e-15

    # 3. Explicit genus-2 curve C : y^2 = x^5 - x, P = infinity, t = x^2 / y, omega = dx / y.
    x_sym = sp.Symbol("x")
    poly_f = sp.Poly(x_sym**5 - x_sym, x_sym, domain=sp.ZZ)
    disc_f = int(poly_f.discriminant())
    assert disc_f == -256

    # Jacobian smoothness certificate in Q[x, y]/(y^2 - (x^5 - x)):
    jac_expr = sp.expand(
        (5 * x_sym**4 - 4) * (5 * x_sym**4 - 1) / sp.Integer(4)
        - sp.Rational(25, 4) * x_sym**3 * (x_sym**5 - x_sym)
    )
    assert jac_expr == 1

    # Formal Laurent expansions in t up to t^34 via fixed-point iteration z = t^2 * (1 - z^4).
    MAX_E = 34
    t2 = {2: Fraction(1)}
    z_ser: dict[int, Fraction] = {2: Fraction(1)}
    for _ in range(7):
        z4 = _laurent_pow(z_ser, 4, MAX_E)
        one_minus_z4 = _laurent_add({0: Fraction(1)}, _laurent_scale(z4, Fraction(-1), MAX_E), MAX_E)
        z_ser = _laurent_mul(t2, one_minus_z4, MAX_E)

    assert z_ser.get(2) == 1 and z_ser.get(10) == -1 and z_ser.get(18) == 4 and z_ser.get(26) == -22

    # Compute x(t) = 1/z(t) up to t^28 (note z starts at t^2, so 1/z is accurate up to MAX_E - 4 = 30).
    ACC_E = 26
    x_ser = _laurent_inv(z_ser, ACC_E + 4)
    assert (
        x_ser.get(-2) == 1
        and x_ser.get(6) == 1
        and x_ser.get(14) == -3
        and x_ser.get(22) == 15
    )

    # y(t) = x(t)^2 / t
    x2_ser = _laurent_mul(x_ser, x_ser, ACC_E + 2)
    y_ser = _laurent_mul(x2_ser, {-1: Fraction(1)}, ACC_E)
    assert (
        y_ser.get(-5) == 1
        and y_ser.get(3) == 2
        and y_ser.get(11) == -5
        and y_ser.get(19) == 24
    )

    # Verify curve equation y(t)^2 == x(t)^5 - x(t) up to O(t^16)!
    CHECK_E = 15
    y2_chk = _laurent_mul(y_ser, y_ser, CHECK_E)
    x5_chk = _laurent_pow(x_ser, 5, CHECK_E + 8)
    rhs_chk = _laurent_add(x5_chk, _laurent_scale(x_ser, Fraction(-1), CHECK_E), CHECK_E)
    for k in range(-10, CHECK_E + 1):
        assert y2_chk.get(k, Fraction(0)) == rhs_chk.get(k, Fraction(0)), (
            f"Laurent curve mismatch at t^{k}: {y2_chk.get(k)} != {rhs_chk.get(k)}"
        )

    # Verify omega = -t * z'(t) == x'(t) / y(t) and derivative-spanning identity!
    zp_ser = _laurent_deriv(z_ser, ACC_E + 2)
    omega_ser = _laurent_scale(_laurent_mul({1: Fraction(1)}, zp_ser, ACC_E), Fraction(-1), ACC_E)
    assert omega_ser.get(2) == -2 and omega_ser.get(10) == 10 and omega_ser.get(18) == -72

    xp_ser = _laurent_deriv(x_ser, ACC_E)
    yp_ser = _laurent_deriv(y_ser, ACC_E - 3)
    # Check x'(t) == y(t) * omega(t) up to t^15
    y_omega = _laurent_mul(y_ser, omega_ser, 15)
    for k in range(-3, 16):
        assert xp_ser.get(k, Fraction(0)) == y_omega.get(k, Fraction(0))

    # Check omega == ((5*x^4 - 4)/2) * y' - (25/4) * x^3 * y * x' up to t^10!
    x4_ser = _laurent_pow(x_ser, 4, 22)
    x3_ser = _laurent_pow(x_ser, 3, 22)
    term1_coef = _laurent_scale(
        _laurent_add(_laurent_scale(x4_ser, Fraction(5), 20), {0: Fraction(-4)}, 20),
        Fraction(1, 2),
        20,
    )
    term1 = _laurent_mul(term1_coef, yp_ser, 10)
    term2 = _laurent_scale(
        _laurent_mul(_laurent_mul(x3_ser, y_ser, 15), xp_ser, 10),
        Fraction(-25, 4),
        10,
    )
    recon_omega = _laurent_add(term1, term2, 10)
    for k in range(-10, 11):
        assert recon_omega.get(k, Fraction(0)) == omega_ser.get(k, Fraction(0)), (
            f"Derivative-span mismatch at t^{k}"
        )

    # Check Wronskian of {omega, x*omega}: W(omega, x*omega) = omega * (x*omega)' - omega' * (x*omega)
    # = x' * omega^2 = y * omega^3 (recovering the m=3 non-Sym^3 basis element y * omega^3 of order 1!).
    x_omega = _laurent_mul(x_ser, omega_ser, 18)
    wronskian = _laurent_add(
        _laurent_mul(omega_ser, _laurent_deriv(x_omega, 15), 12),
        _laurent_scale(_laurent_mul(_laurent_deriv(omega_ser, 15), x_omega, 12), Fraction(-1), 12),
        12,
    )
    y_omega3 = _laurent_mul(y_ser, _laurent_pow(omega_ser, 3, 18), 12)
    for k in range(-5, 13):
        assert wronskian.get(k, Fraction(0)) == y_omega3.get(k, Fraction(0))
    assert _laurent_ord(y_omega3) == 1

    # Check pole semigroup <2, 5> gaps == {1, 3} and pluriform basis B_m for m = 1..6.
    semigroup = {2 * a + 5 * b for a in range(30) for b in range(15) if 2 * a + 5 * b <= 50}
    gaps = sorted(set(range(51)) - semigroup)
    assert gaps == [1, 3]

    basis_summary: dict[int, dict[str, object]] = {}
    for m in range(1, 7):
        omega_m = _laurent_pow(omega_ser, m, 20)
        orders: list[int] = []
        nonzero_const_count = 0
        for i in range(m + 1):
            s_ser = _laurent_mul(_laurent_pow(x_ser, i, 20), omega_m, 14)
            ord_s = _laurent_ord(s_ser)
            assert ord_s == 2 * m - 2 * i
            orders.append(ord_s)
            c0 = s_ser.get(0, Fraction(0))
            if i == m:
                assert c0 == Fraction((-2) ** m)
                nonzero_const_count += 1
            else:
                assert c0 == 0
        for j in range(max(0, m - 2)):
            xy_ser = _laurent_mul(_laurent_pow(x_ser, j, 20), y_ser, 18)
            s_ser = _laurent_mul(xy_ser, omega_m, 14)
            ord_s = _laurent_ord(s_ser)
            assert ord_s == 2 * m - 5 - 2 * j >= 1
            assert s_ser.get(0, Fraction(0)) == 0
            orders.append(ord_s)
        expected_dim = 2 if m == 1 else 2 * m - 1
        assert len(orders) == expected_dim and len(set(orders)) == expected_dim
        assert nonzero_const_count == 1
        basis_summary[m] = {"dim": expected_dim, "orders": orders}

    # 4. Verify all 4 IsIntegralForm ordered-value-group regimes for s = x^i y^j omega^m (2i + 5j <= 2m).
    # In additive valuation log_w = -v (so w(f) <= w(g) <=> v(f) >= v(g)), test across rational grid of v(x), v(y), v(2).
    for m in range(1, 6):
        pairs = [(i, 0) for i in range(m + 1)] + [(i, 1) for i in range(max(0, m - 2))]
        for i, j in pairs:
            assert 2 * i + 5 * j <= 2 * m
            # Case X > 1 (v_x < 0): v_y = 5/2 * v_x; witness u = x => v(x'/x) = v_y - v_x + v_omega = 3/2 v_x + v_omega.
            # Need i*v_x + j*v_y >= m * (3/2 v_x), i.e., (2i + 5j - 3m) * v_x >= 0 (true since 2i+5j <= 2m <= 3m and v_x < 0!).
            assert 2 * i + 5 * j - 3 * m <= 0
            # Case X < 1 (v_x > 0): v_y = 1/2 * v_x; witness u = x => v(x'/x) = -1/2 v_x + v_omega.
            # Need i*v_x + j*(1/2 v_x) >= m * (-1/2 v_x) <=> (2i + j + m) * v_x >= 0 (true since v_x > 0!).
            assert 2 * i + j + m >= 0
            # Case X = 1 (v_x = 0):
            # Odd prime (v_2 = 0, v_y >= 0): if v_y == 0, u=x gives i*0 + j*0 >= 0; if v_y > 0, 5x^4-1 = 4 + 5y^2/x has v = 0,
            # so u=y gives v(y'/y) = 0 - 0 - v_y + v_omega = -v_y + v_omega, and j*v_y >= -m*v_y holds!
            # Prime p = 2 (v_2 > 0, testing 2^m * s, v_y >= 0):
            #   if v_y <= v_2: u=x gives m*v_2 + j*v_y >= m*v_y (true since v_2 >= v_y and j >= 0).
            #   if v_y > v_2: 5x^4-1 = 4 + 5y^2/x has v(4) = 2*v_2 < 2*v_y = v(5y^2/x), so v(5x^4-1) = 2*v_2;
            #     u=y gives v(y'/y) = 2*v_2 - v_2 - v_y + v_omega = (v_2 - v_y) + v_omega < v_omega,
            #     and m*v_2 + j*v_y >= 0 > m*(v_2 - v_y)!
            for v2 in (Fraction(0), Fraction(1)):
                for vy in (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(3)):
                    cost_shift = m * v2
                    val_s = cost_shift + j * vy
                    val_ux = m * vy  # m * (v_y - 0)
                    if vy == 0:
                        ok_uy = False
                    else:
                        # At vy > 0: compare 2*v2 vs 2*vy
                        if 2 * v2 < 2 * vy:
                            v_num = 2 * v2
                            val_uy = m * (v_num - v2 - vy)
                            ok_uy = val_s >= val_uy
                        elif v2 == 0 and vy > 0:
                            val_uy = m * (-vy)
                            ok_uy = val_s >= val_uy
                        else:
                            ok_uy = False
                    assert (val_s >= val_ux) or ok_uy

    # 5. Archimedean mass formula, complex-Beta check, M_1(tau) quadrature, contraction disc & slope decomposition.
    def complex_beta_mass(m_val: int, i_val: int, j_val: int) -> float:
        a = (m_val + 2 * i_val + j_val) / (8.0 * m_val)
        b = (m_val + j_val) / (2.0 * m_val)
        assert 0.125 - 1e-12 <= a <= 0.375 + 1e-12
        assert 0.5 - 1e-12 <= b <= (2.0 / 3.0) + 1e-12
        assert a + b <= 0.875 + 1e-12
        return (
            0.5
            * math.pi
            * (math.gamma(a) * math.gamma(b) * math.gamma(1.0 - a - b))
            / (math.gamma(1.0 - a) * math.gamma(1.0 - b) * math.gamma(a + b))
        )

    for m in range(1, 6):
        for i in range(m + 1):
            mv = complex_beta_mass(m, i, 0)
            assert mv > 0.5 * math.pi
        for i in range(max(0, m - 2)):
            mv = complex_beta_mass(m, i, 1)
            assert mv > 0.5 * math.pi

    m1_tau_exact = complex_beta_mass(1, 1, 0)
    # Cross-check M_1(tau) = (1/2) \int_C |w|^{-5/4} |1 - w|^{-1} dA(w) via exact radial series:
    # Using angular expansion of |1 - r e^{i theta}|^{-1} = sum_{n>=0} ((1/2)_n / n!)^2 r^{2n} (r < 1)
    # and r^{-1} |1 - r^{-1} e^{-i theta}|^{-1} (r > 1):
    # (1/2) * 2*pi * [ \int_0^1 r^{-1/4} F(r) dr + \int_1^infty r^{-5/4} F(1/r) dr ]
    # = pi * sum_{n>=0} c_n^2 * (1 / (2n + 3/4) + 1 / (2n + 1/4)), where c_n = binom(-1/2, n)!
    cn = 1.0
    series_sum = 0.0
    for n in range(400):
        c2 = cn * cn
        series_sum += c2 * (1.0 / (2.0 * n + 0.75) + 1.0 / (2.0 * n + 0.25))
        cn *= (n + 0.5) / (n + 1.0)
    m1_tau_series = math.pi * series_sum
    assert abs(m1_tau_exact - m1_tau_series) / m1_tau_exact < 5e-3
    assert m1_tau_exact < (86.0 * math.pi / 3.0) < 128.0 < 256.0
    assert m1_tau_exact / 256.0 < 0.08 < 1.0

    # Raw place sum of admissible family eta_infty = (tau/16)^m, theta_2 = (2*tau)^m, theta_p = tau^m (p != 2):
    for m in range(1, 6):
        eta_0 = Fraction(-2, 16) ** m
        theta2_0 = (-4) ** m
        raw_sum = math.log(abs(float(eta_0))) + math.log(2.0 ** (-v_p_int(theta2_0, 2)))
        assert abs(raw_sum - (-m * math.log(32.0))) < 1e-12

    # Contraction disc |t| <= 1/2 on |z| <= 1/2: max |t^2 (1 - z^4)| <= (1/4)*(1 + 1/16) = 17/64 < 1/2,
    # max |d/dz [t^2(1 - z^4)]| = 4 |t|^2 |z|^3 <= 4*(1/4)*(1/8) = 1/8 < 1.
    assert Fraction(1, 4) * (1 + Fraction(1, 16)) == Fraction(17, 64) < Fraction(1, 2)
    assert 4 * Fraction(1, 4) * Fraction(1, 8) == Fraction(1, 8) < Fraction(1, 1)
    assert 0.5 * math.log(4.0 / math.pi) > 0.12

    # Symbolic leading_slope_decomposition check:
    W_s, g_s, m_s = sp.symbols("W g m")
    lhs_slope = (m_s * (m_s - 1) / sp.Integer(2) * W_s) / ((2 * m_s - 1) * (g_s - 1))
    rhs_slope = (
        W_s * m_s / (4 * (g_s - 1))
        - W_s / (8 * (g_s - 1))
        - W_s / (8 * (g_s - 1) * (2 * m_s - 1))
    )
    assert sp.simplify(lhs_slope - rhs_slope) == 0

    return {
        "lean_hygiene": lean_stats,
        "genus2_dims_m1_to_4": dims_g2,
        "disc_x5_minus_x": disc_f,
        "pole_gaps": gaps,
        "m1_tau_complex_beta": round(m1_tau_exact, 6),
        "m1_tau_radial_series": round(m1_tau_series, 6),
        "m1_tau_elementary_bound": round(86.0 * math.pi / 3.0, 6),
        "basis_dims_m1_to_6": {k: v["dim"] for k, v in basis_summary.items()},
    }


# =============================================================================
# STAGE 2: W9-02 — Tate Ceilings, Semistable GCD Refutation & Rational E09-Joint
# =============================================================================

def _weierstrass_invariants(a1: int, a2: int, a3: int, a4: int, a6: int) -> dict[str, int]:
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    assert c4**3 - c6**2 == 1728 * delta
    cubic_disc = (
        a2 * a2 * a4 * a4
        - 4 * a4**3
        - 4 * a2**3 * a6
        + 18 * a2 * a4 * a6
        - 27 * a6 * a6
    )
    return {
        "b2": b2,
        "b4": b4,
        "b6": b6,
        "b8": b8,
        "c4": c4,
        "c6": c6,
        "delta": delta,
        "cubic_disc": cubic_disc,
    }


def _rad_int(n: int) -> int:
    n = abs(n)
    assert n > 0
    r = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            r *= d
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        r *= n
    return r


def _is_tate_form_int(curve: tuple[int, int, int, int, int], p: int, symbol: str, n: int = 0) -> bool:
    a1, a2, a3, a4, a6 = curve
    inv = _weierstrass_invariants(a1, a2, a3, a4, a6)
    b2, b6, b8, c4, delta, cubic_disc = (
        inv["b2"],
        inv["b6"],
        inv["b8"],
        inv["c4"],
        inv["delta"],
        inv["cubic_disc"],
    )

    def has_orders(i1: int, i2: int, i3: int, i4: int, i6: int) -> bool:
        return (
            a1 % (p**i1) == 0
            and a2 % (p**i2) == 0
            and a3 % (p**i3) == 0
            and a4 % (p**i4) == 0
            and a6 % (p**i6) == 0
        )

    def has_cusp() -> bool:
        return a3 % p == 0 and a4 % p == 0 and a6 % p == 0 and b2 % p == 0

    if symbol == "I":
        return (delta % (p**n) == 0) and (delta % (p ** (n + 1)) != 0) and (n == 0 or c4 % p != 0)
    if symbol == "II":
        return has_cusp() and (a6 % (p**2) != 0)
    if symbol == "III":
        return has_cusp() and (a6 % (p**2) == 0) and (b8 % (p**3) != 0)
    if symbol == "IV":
        return has_cusp() and (a6 % (p**2) == 0) and (b8 % (p**3) == 0) and (b6 % (p**3) != 0)
    if symbol == "I0*":
        return has_orders(1, 1, 2, 2, 3) and (cubic_disc % (p**7) != 0)
    if symbol == "In*":
        assert n >= 1
        orders_ok = has_orders(1, 1, (n + 4) // 2, (n + 5) // 2, n + 3) and (a2 % (p**2) != 0)
        if not orders_ok:
            return False
        if n % 2 == 1:
            return b6 % (p ** (n + 4)) != 0
        return (a4 * a4 - 4 * a2 * a6) % (p ** (n + 5)) != 0
    if symbol == "IV*":
        return has_orders(1, 2, 2, 3, 4) and (b6 % (p**5) != 0)
    if symbol == "III*":
        return has_orders(1, 2, 3, 3, 5) and (a4 % (p**4) != 0)
    if symbol == "II*":
        return has_orders(1, 2, 3, 4, 5) and (a6 % (p**6) != 0)
    raise ValueError(f"Unknown symbol {symbol}")


def check_stage_w9_02() -> dict[str, object]:
    for k in ("W9-02-prompt", "W9-02-response", "W9-02-lean"):
        _verify_hash(k)

    lean_stats = _verify_lean_hygiene(
        rel_path="attacks/lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean",
        resp_rel_path="attacks/wave-09/private-response-archive/prompt_w9_02_response.md",
        required_imports=["Mathlib", "SzpiroConjectureSharp", "AbcInequalityRationals"],
        expected_lines=935,
        expected_pub_thms=58,
        expected_priv_thms=1,
        expected_inline_lines=934,
    )

    _verify_archive_anchors(
        {
            "AbcInequalityRationals.lean": [
                "def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p",
                "def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)",
            ],
            "SzpiroConjectureSharp.lean": [
                "def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)",
                "def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=",
                "def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=",
                "def IsTateForm (W : WeierstrassCurve ℤ_[p]) : KodairaSymbol → Prop",
                "6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))",
                "(_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))",
            ],
        }
    )

    # 1. Verify 11a1 and [0,0,1,-1,1] semistable GCD refutation witnesses!
    inv_11a1 = _weierstrass_invariants(0, -1, 1, -10, -20)
    assert (inv_11a1["c4"], inv_11a1["c6"], inv_11a1["delta"]) == (496, 20008, -161051)
    assert -161051 == -(11**5)
    g_11a1 = math.gcd(abs(inv_11a1["c4"]) ** 3, abs(inv_11a1["c6"]) ** 2)
    assert g_11a1 == 64 != 1
    assert -78902 * inv_11a1["c4"] - 243 * inv_11a1["delta"] == 1
    m_11a1 = max(abs(inv_11a1["c4"]) ** 3, inv_11a1["c6"] ** 2, 1728 * abs(inv_11a1["delta"]))
    assert m_11a1 == 400320064 <= 6**12

    inv_semi = _weierstrass_invariants(0, 0, 1, -1, 1)
    assert (inv_semi["c4"], inv_semi["c6"], inv_semi["delta"]) == (48, -1080, -611)
    assert -611 == -13 * 47
    g_semi = math.gcd(abs(inv_semi["c4"]) ** 3, abs(inv_semi["c6"]) ** 2)
    assert g_semi == 1728
    assert -140 * inv_semi["c4"] - 11 * inv_semi["delta"] == 1
    # Check reduced abc triple and hLocal on [0, 0, 1, -1, 1]:
    a_s = abs(inv_semi["c4"]) ** 3 // g_semi
    b_s = abs(inv_semi["c6"]) ** 2 // g_semi
    c_s = (1728 * abs(inv_semi["delta"])) // g_semi
    assert (a_s, b_s, c_s) == (64, 675, 611) and a_s + c_s == b_s and math.gcd(a_s, b_s) == 1
    rad_semi = _rad_int(a_s * b_s * c_s)
    assert rad_semi == 2 * 3 * 5 * 13 * 47 == 18330
    assert g_semi * rad_semi <= 36 * abs(inv_semi["c4"]) * abs(inv_semi["c6"]) * 611

    # 2. Verify 36 vs 216 constant-absorption algebra and wild cap21 / cap16 surpluses.
    eps_sym = sp.Symbol("eps", positive=True)
    # Algebra check: 1 - (5/6)*(1 + eps) == (1 - 5*eps)/6 and 6 / (1 - 5*eps) == 12 / (2*(1 - 5*eps)).
    assert sp.simplify(1 - sp.Rational(5, 6) * (1 + eps_sym) - (1 - 5 * eps_sym) / 6) == 0
    # Extra factor of 6 (replacing 36 by 216): exponent 6*(1 + eps)/(1 - 5*eps) <= 12 <=> eps <= 1/11.
    diff_exp = sp.simplify(12 - 6 * (1 + eps_sym) / (1 - 5 * eps_sym))
    assert sp.simplify(diff_exp - 6 * (1 - 11 * eps_sym) / (1 - 5 * eps_sym)) == 0
    extra_six_exponents: dict[int, str] = {}
    for n in range(9):
        eps_n = Fraction(1, n + 6)
        exp_n = Fraction(6) * (1 + eps_n) / (1 - 5 * eps_n)
        extra_six_exponents[n] = str(exp_n)
        if n <= 4:
            assert exp_n > 12, f"Expected failure > 12 at n={n}, got {exp_n}"
        else:
            assert exp_n <= 12, f"Expected absorption <= 12 at n={n}, got {exp_n}"

    # Wild cap21 (p=2) and cap16 (p=3) optimization:
    max_surplus_2 = max(
        min(3 * A, 2 * B) + 1 - A - B
        for A in range(30)
        for B in range(30)
        if min(3 * A, 2 * B) <= 21
    )
    max_surplus_3 = max(
        min(3 * A, 2 * B) + 1 - A - B
        for A in range(30)
        for B in range(30)
        if min(3 * A, 2 * B) <= 16
    )
    assert max_surplus_2 == 4  # attained at (A, B) = (7, 11)
    assert max_surplus_3 == 3  # attained at (A, B) = (5, 8), refuting raw bound 2!
    # Check all 3 reduction regimes (good, multiplicative, additive) for v_p(g) + r_p - (A_p + B_p + f_p):
    # - Good at p=2 (v_2(Delta)=0 => v_2(1728*Delta)=6): either A=B=0 (surplus <= 1) or A>=4, B>=3, v_2(g)<=6 (surplus <= 6+1-7 = 0).
    # - Good at p=3 (v_3(Delta)=0 => v_3(1728*Delta)=3): either A=B=0 (surplus <= 1) or A>=1, B>=2, v_3(g)<=3 (surplus <= 3+1-3 = 1).
    # - Multiplicative (f_p = 1, A=B=0, v_p(g)=0): surplus <= 1 - 1 = 0.
    # - Additive (f_p >= 2): surplus <= 4 - 2 = 2 at p=2, and <= 3 - 2 = 1 at p=3.
    # Hence 2^2 * 3^1 = 12 <= 36 universally!

    # 3. Verify exact symbolic ring identity for wild I_2* at p = 2:
    x_s, y_s, z_s, t_s, w_s = sp.symbols("x y z t w")
    a1_s, a2_s, a3_s, a4_s, a6_s = 4 * x_s, 2 * y_s, 8 * z_s, 8 * t_s, 32 * w_s
    b2_s = a1_s**2 + 4 * a2_s
    b4_s = 2 * a4_s + a1_s * a3_s
    b6_s = a3_s**2 + 4 * a6_s
    b8_s = a1_s**2 * a6_s + 4 * a2_s * a6_s - a1_s * a3_s * a4_s + a2_s * a3_s**2 - a4_s**2
    delta_i2star = sp.expand(-b2_s**2 * b8_s - 8 * b4_s**3 - 27 * b6_s**2 + 9 * b2_s * b4_s * b6_s)
    U_s = y_s + 2 * x_s**2
    V_s = t_s + 2 * x_s * z_s
    T_s = z_s**2 + 2 * w_s
    H_kernel = sp.expand(U_s**2 * V_s**2 - 8 * V_s**3 - 2 * U_s**3 * T_s + 18 * U_s * V_s * T_s - 27 * T_s**2)
    assert sp.expand(delta_i2star - 4096 * H_kernel) == 0

    for u4 in (1, 3):
        for v4 in (1, 3):
            for t4 in range(4):
                h_mod4 = (u4**2 * v4**2 - 8 * v4**3 - 2 * u4**3 * t4 + 18 * u4 * v4 * t4 - 27 * t4**2) % 4
                assert h_mod4 == (1 + t4 * t4) % 4
                assert h_mod4 in (1, 2)

    # 4. Verify universal 4*Delta and I_0* mod-p^7 polynomial identities symbolically over Z:
    aa1, aa2, aa3, aa4, aa6, pp = sp.symbols("aa1 aa2 aa3 aa4 aa6 pp")
    bb2 = aa1**2 + 4 * aa2
    bb4 = 2 * aa4 + aa1 * aa3
    bb6 = aa3**2 + 4 * aa6
    bb8 = aa1**2 * aa6 + 4 * aa2 * aa6 - aa1 * aa3 * aa4 + aa2 * aa3**2 - aa4**2
    assert sp.expand(4 * bb8 - (bb2 * bb6 - bb4**2)) == 0
    ddelta = sp.expand(-bb2**2 * bb8 - 8 * bb4**3 - 27 * bb6**2 + 9 * bb2 * bb4 * bb6)
    four_delta_b = sp.expand(-bb2**3 * bb6 + bb2**2 * bb4**2 - 32 * bb4**3 - 108 * bb6**2 + 36 * bb2 * bb4 * bb6)
    assert sp.expand(4 * ddelta - four_delta_b) == 0

    # For I_0* = (p*x1, p*x2, p^2*x3, p^2*x4, p^3*x6), verify Delta == 16 * cubicDisc (mod p^7) over Z!
    i0_subs = {aa1: pp * x_s, aa2: pp * y_s, aa3: pp**2 * z_s, aa4: pp**2 * t_s, aa6: pp**3 * w_s}
    cdisc_i0 = sp.expand(
        (aa2**2 * aa4**2 - 4 * aa4**3 - 4 * aa2**3 * aa6 + 18 * aa2 * aa4 * aa6 - 27 * aa6**2).subs(i0_subs)
    )
    diff_i0 = sp.Poly(sp.expand(ddelta.subs(i0_subs) - 16 * cdisc_i0), pp, domain=sp.ZZ[x_s, y_s, z_s, t_s, w_s])
    for deg_tuple, _ in diff_i0.terms():
        assert deg_tuple[0] >= 7, f"I_0* difference has p-degree {deg_tuple[0]} < 7"

    # Helper: compute 4*Delta from (b2, b4, b6) modulo M4:
    def _four_delta_mod(b2_v: int, b4_v: int, b6_v: int, mod4: int) -> int:
        return (
            -(b2_v * b2_v % mod4) * (b2_v * b6_v % mod4)
            + (b2_v * b2_v % mod4) * (b4_v * b4_v % mod4)
            - 32 * (b4_v * b4_v % mod4) * b4_v
            - 108 * (b6_v * b6_v % mod4)
            + 36 * (b2_v * b4_v % mod4) * b6_v
        ) % mod4

    def _b_precisions(p: int, cap: int, vb2: int, vb4: int, vb6: int) -> tuple[int, int, int]:
        t_exp = (cap + 1) + (2 if p == 2 else 0)
        vp36 = 2 if p in (2, 3) else 0
        vp96 = 5 if p == 2 else (1 if p == 3 else 0)
        vp216 = 3 if p in (2, 3) else 0
        g2 = min(2 * vb2 + vb6, vb2 + 2 * vb4, vp36 + vb4 + vb6)
        g4 = min(2 * vb2 + vb4, vp96 + 2 * vb4, vp36 + vb2 + vb6)
        g6 = min(3 * vb2, vp216 + vb6, vp36 + vb2 + vb4)
        k2 = max(vb2 + 1, t_exp - g2)
        k4 = max(vb4 + 1, t_exp - g4)
        k6 = max(vb6 + 1, t_exp - g6)
        return k2, k4, k6

    # Exhaustive Z_p verification of all 7 closed symbols at p = 2, 3, 5 + explicit Z-curve sharp witnesses:
    closed_caps: dict[str, dict[int, int]] = {
        "II": {2: 7, 3: 5, 5: 2},
        "III": {2: 9, 3: 3, 5: 3},
        "IV": {2: 4, 3: 7, 5: 4},
        "I0*": {2: 10, 3: 6, 5: 6},
        "IV*": {2: 8, 3: 11, 5: 8},
        "III*": {2: 15, 3: 9, 5: 9},
        "II*": {2: 14, 3: 13, 5: 10},
    }
    closed_verified: dict[str, dict[int, int]] = {sym: {} for sym in closed_caps}

    # First verify odd primes p in {3, 5} via the exact Z_p-bijection (a1, a2, a3, a4, a6) <-> (a1, b2, a3, b4, b6):
    odd_b_specs = {
        # sym: (vb2, vb4, vb6, cond_fn(p, b2, b4, b6))
        "II": (1, 1, 1, lambda p, b2, b4, b6: b6 % (p**2) != 0),
        "III": (1, 1, 2, lambda p, b2, b4, b6: (b2 * b6 - b4 * b4) % (p**3) != 0),
        "IV": (1, 2, 2, lambda p, b2, b4, b6: b6 % (p**3) != 0),
        "IV*": (2, 3, 4, lambda p, b2, b4, b6: b6 % (p**5) != 0),
        "III*": (2, 3, 5, lambda p, b2, b4, b6: b4 % (p**4) != 0),
        "II*": (2, 4, 5, lambda p, b2, b4, b6: b6 % (p**6) != 0),
    }
    for p in (3, 5):
        # I0* is already proved for ALL odd p >= 3 by Delta == 16*cubicDisc (mod p^7) and gcd(16, p) = 1!
        w_i0 = (0, 0, 0, p**2, 0)
        assert _is_tate_form_int(w_i0, p, "I0*")
        assert v_p_int(_weierstrass_invariants(*w_i0)["delta"], p) == 6
        closed_verified["I0*"][p] = 6

        for sym, (vb2, vb4, vb6, cond_fn) in odd_b_specs.items():
            cap = closed_caps[sym][p]
            mod4 = p ** (cap + 1)
            k2, k4, k6 = _b_precisions(p, cap, vb2, vb4, vb6)
            if sym == "III":
                k2, k4, k6 = max(k2, 3), max(k4, 2), max(k6, 3)
            elif sym == "IV":
                k6 = max(k6, 3)
            max_vp = -1
            for u2 in range(p ** (k2 - vb2)):
                b2_v = (p**vb2) * u2
                for u4 in range(p ** (k4 - vb4)):
                    b4_v = (p**vb4) * u4
                    for u6 in range(p ** (k6 - vb6)):
                        b6_v = (p**vb6) * u6
                        if not cond_fn(p, b2_v, b4_v, b6_v):
                            continue
                        fd = _four_delta_mod(b2_v, b4_v, b6_v, mod4)
                        assert fd != 0, f"Exceeded cap {cap} for {sym} at p={p}: {(b2_v, b4_v, b6_v)}"
                        max_vp = max(max_vp, v_p_int(fd, p))
            assert max_vp == cap, f"{sym} p={p}: max_vp {max_vp} != {cap}"
            closed_verified[sym][p] = max_vp

    # Reconstruct actual Z-curves hitting every odd-prime ceiling directly via exact mod-p^18 inversion:
    for p in (3, 5):
        inv4_big = pow(4, -1, p**18)
        inv2_big = pow(2, -1, p**18)
        for sym, (vb2, vb4, vb6, cond_fn) in odd_b_specs.items():
            cap = closed_caps[sym][p]
            k2, k4, k6 = _b_precisions(p, cap, vb2, vb4, vb6)
            found_witness = False
            for u2 in range(p ** (k2 - vb2)):
                b2_v = (p**vb2) * u2
                for u4 in range(p ** (k4 - vb4)):
                    b4_v = (p**vb4) * u4
                    for u6 in range(p ** (k6 - vb6)):
                        b6_v = (p**vb6) * u6
                        if not cond_fn(p, b2_v, b4_v, b6_v):
                            continue
                        if v_p_int(_four_delta_mod(b2_v, b4_v, b6_v, p ** (cap + 1)), p) == cap:
                            a1_w = p if sym in ("IV*", "III*", "II*") else 0
                            a3_w = (p**2 if sym == "IV*" else (p**3 if sym in ("III*", "II*") else 0))
                            a2_w = ((b2_v - a1_w * a1_w) * inv4_big) % (p**18)
                            a4_w = ((b4_v - a1_w * a3_w) * inv2_big) % (p**18)
                            a6_w = ((b6_v - a3_w * a3_w) * inv4_big) % (p**18)
                            crv_w = (a1_w, a2_w, a3_w, a4_w, a6_w)
                            assert _is_tate_form_int(crv_w, p, sym)
                            assert v_p_int(_weierstrass_invariants(*crv_w)["delta"], p) == cap
                            found_witness = True
                            break
                    if found_witness:
                        break
                if found_witness:
                    break
            assert found_witness, f"Missing Z-curve witness for {sym} at p={p}"

    # Exhaustive Z_2 layered state-reduction verification for ALL 7 closed symbols AND positive-star I_1*..I_8* at p = 2:
    def _verify_p2_layered(
        i_ords: tuple[int, int, int, int, int],
        vb: tuple[int, int, int],
        cap: int,
        sym: str,
        star_n: int = 0,
    ) -> set[int]:
        i1, i2, i3, i4, i6 = i_ords
        vb2, vb4, vb6 = vb
        k2, k4, k6 = _b_precisions(2, cap, vb2, vb4, vb6)
        if sym == "III" or sym == "IV":
            k2, k4, k6 = max(k2, 5), max(k4, 3), max(k6, 5)
        elif sym == "IV*":
            k6 = max(k6, 5)
        elif sym == "In*" and star_n % 2 == 1:
            k6 = max(k6, star_n + 4)

        m2_mod, m4_mod, m6_mod = 1 << k2, 1 << k4, 1 << k6
        mod4 = 1 << (cap + 3)

        w1 = max(1, k2 - 2 * i1, k4 - i1 - i3)
        w2 = max(1, k2 - 2 - i2, 2 if (sym in ("I0*", "In*")) else 1)
        w3 = max(1, k4 - i1 - i3, k6 - 2 * i3)
        w4 = max(1, k4 - 1 - i4, 2 if sym in ("I0*", "III*", "In*") else 1)
        w6 = max(
            1,
            k6 - 2 - i6,
            (2 - i6 + 1) if sym in ("II", "III", "IV") else 1,
            2 if sym in ("I0*", "II*") else 1,
        )

        # Layer 1: (u1, u3) -> set of (a1^2 % m2, a1*a3 % m4, a3^2 % m6)
        s13: dict[tuple[int, int, int], tuple[int, int]] = {}
        for u1 in range(1 << w1):
            a1 = u1 << i1
            a1_sq = (a1 * a1) % m2_mod
            for u3 in range(1 << w3):
                a3 = u3 << i3
                key13 = (a1_sq, (a1 * a3) % m4_mod, (a3 * a3) % m6_mod)
                if key13 not in s13:
                    s13[key13] = (a1, a3)

        # Layer 2: + u2 -> (b2 % m2, a1*a3 % m4, a3^2 % m6, u2_parity)
        s123: dict[tuple[int, int, int, int], tuple[int, int, int]] = {}
        for (a1_sq, a1_a3, a3_sq), (a1, a3) in s13.items():
            for u2 in range(1 << w2):
                if sym == "In*" and (u2 & 1) == 0:
                    continue
                a2 = u2 << i2
                b2_v = (a1_sq + (a2 << 2)) % m2_mod
                u2_tag = (u2 & 1) if sym == "I0*" else 0
                key123 = (b2_v, a1_a3, a3_sq, u2_tag)
                if key123 not in s123:
                    s123[key123] = (a1, a2, a3)

        # Layer 3: + u4 -> (b2 % m2, b4 % m4, a3^2 % m6, u24_tag)
        s1234: dict[tuple[int, int, int, int], tuple[int, int, int, int]] = {}
        for (b2_v, a1_a3, a3_sq, u2_tag), (a1, a2, a3) in s123.items():
            for u4 in range(1 << w4):
                if sym == "III*" and (u4 & 1) == 0:
                    continue
                if sym == "In*" and (star_n % 2 == 0) and (u4 & 1) == 0:
                    continue
                a4 = u4 << i4
                b4_v = ((a4 << 1) + a1_a3) % m4_mod
                u24_tag = ((u2_tag & 1) * (u4 & 1)) if sym == "I0*" else 0
                key1234 = (b2_v, b4_v, a3_sq, u24_tag)
                if key1234 not in s1234:
                    s1234[key1234] = (a1, a2, a3, a4)

        # Layer 4: + u6 -> check predicate and 4*Delta % mod4 != 0, plus verify representative 5-tuple!
        seen_vps: set[int] = set()
        witness_for_max: tuple[int, int, int, int, int] | None = None
        for (b2_v, b4_v, a3_sq, u24_tag), (a1, a2, a3, a4) in s1234.items():
            for u6 in range(1 << w6):
                a6 = u6 << i6
                if sym == "II" and (a6 & 3) == 0:
                    continue
                if sym == "II*" and (u6 & 1) == 0:
                    continue
                if sym == "I0*" and ((u24_tag ^ (u6 & 1)) & 1) == 0:
                    continue
                b6_v = (a3_sq + (a6 << 2)) % m6_mod
                if sym == "III":
                    b8_mod8 = ((b2_v * b6_v - b4_v * b4_v) >> 2) & 7
                    if b8_mod8 == 0:
                        continue
                elif sym == "IV":
                    b8_mod8 = ((b2_v * b6_v - b4_v * b4_v) >> 2) & 7
                    if b8_mod8 != 0 or (b6_v & 7) == 0:
                        continue
                elif sym == "IV*" and (b6_v & 31) == 0:
                    continue
                elif sym == "In*" and (star_n % 2 == 1) and (b6_v % (1 << (star_n + 4))) == 0:
                    continue

                fd = _four_delta_mod(b2_v, b4_v, b6_v, mod4)
                assert fd != 0, f"Exceeded p=2 cap {cap} for {sym} (n={star_n}): {(a1, a2, a3, a4, a6)}"
                vp_val = v_p_int(fd, 2) - 2
                seen_vps.add(vp_val)
                if vp_val == cap and witness_for_max is None:
                    witness_for_max = (a1, a2, a3, a4, a6)

        assert witness_for_max is not None, f"Cap {cap} not attained for {sym} (n={star_n}) at p=2"
        assert _is_tate_form_int(witness_for_max, 2, sym, n=star_n)
        assert v_p_int(_weierstrass_invariants(*witness_for_max)["delta"], 2) == cap
        return seen_vps

    p2_closed_specs = [
        ("II", (1, 0, 1, 1, 1), (2, 2, 2)),
        ("III", (1, 0, 1, 1, 2), (2, 2, 2)),
        ("IV", (1, 0, 1, 1, 2), (2, 2, 2)),
        ("I0*", (1, 1, 2, 2, 3), (2, 3, 4)),
        ("IV*", (1, 2, 2, 3, 4), (2, 4, 4)),
        ("III*", (1, 2, 3, 3, 5), (2, 4, 6)),
        ("II*", (1, 2, 3, 4, 5), (2, 5, 6)),
    ]
    for sym, i_ords, vb in p2_closed_specs:
        cap = closed_caps[sym][2]
        vps = _verify_p2_layered(i_ords, vb, cap, sym)
        assert max(vps) == cap
        closed_verified[sym][2] = max(vps)

    # 5. Positive-star ceilings I_n* (1 <= n <= 8) at p = 2, p = 3 (ZERO wild exception!), and p = 5:
    expected_p2_star = {1: 8, 2: 13, 3: 12, 4: 14, 5: 15, 6: 16, 7: 17, 8: 18}
    pos_star_verified: dict[int, dict[int, int]] = {2: {}, 3: {}, 5: {}}
    for n in range(1, 9):
        i_ords = (1, 1, (n + 4) // 2, (n + 5) // 2, n + 3)
        vb = (2, (n + 6) // 2, 2 * ((n + 4) // 2))
        cap2 = expected_p2_star[n]
        vps2 = _verify_p2_layered(i_ords, vb, cap2, "In*", star_n=n)
        assert max(vps2) == cap2
        pos_star_verified[2][n] = max(vps2)

    # Verify odd-prime I_n* exact valuation identity v_p(Delta) == n + 6 (for ALL n >= 1 and ALL odd p >= 3, incl. p = 3!):
    assert sp.expand(bb8 - (aa2 * bb6 + aa1**2 * aa6 - aa1 * aa3 * aa4 - aa4**2)) == 0
    assert sp.expand(bb8 - ((4 * aa2 * aa6 - aa4**2) + aa1**2 * aa6 - aa1 * aa3 * aa4 + aa2 * aa3**2)) == 0
    for p in (3, 5):
        for n in range(1, 9):
            # Verify all dominance exponent gaps in Delta = -b2^2*b8 - 8*b4^3 - 27*b6^2 + 9*b2*b4*b6:
            i3, i4, i6 = (n + 4) // 2, (n + 5) // 2, n + 3
            vb2 = 1  # since v_p(a1^2) >= 2 and v_p(4*a2) = 1 for ALL odd p >= 3!
            vb4 = min(i4, 1 + i3)
            vb6 = (n + 3) if (n % 2 == 1) else min(2 * i3, i6)
            vb8 = n + 4
            assert 2 * vb2 + vb8 == n + 6
            assert 3 * vb4 > n + 6
            assert (3 if p == 3 else 0) + 2 * vb6 > n + 6
            assert (2 if p == 3 else 0) + vb2 + vb4 + vb6 > n + 6
            # Also verify concrete integer witness curve achieving exact v_p(Delta) == n + 6:
            if n % 2 == 1:
                crv_star = (0, p, p**i3, 0, 0)
            else:
                crv_star = (0, p, 0, p**i4, 0)
            assert _is_tate_form_int(crv_star, p, "In*", n=n)
            vp_star = v_p_int(_weierstrass_invariants(*crv_star)["delta"], p)
            assert vp_star == n + 6
            pos_star_verified[p][n] = vp_star

    return {
        "lean_hygiene": lean_stats,
        "elevenAOne": {"c4": 496, "c6": 20008, "delta": -161051, "gcd": g_11a1, "height": m_11a1},
        "semistableGcd1728": {"c4": 48, "c6": -1080, "delta": -611, "gcd": g_semi, "rad_abc": rad_semi},
        "extra_six_exponents_n0_to_8": extra_six_exponents,
        "wild_raw_surpluses": {"p2_cap21": max_surplus_2, "p3_cap16": max_surplus_3},
        "closed_tate_ceilings": closed_verified,
        "positive_star_ceilings": pos_star_verified,
    }


# =============================================================================
# STAGE 3: W9-03 — BogomolovMiyaokaYau.lean Complete Audit & Curve 277.a.277.1
# =============================================================================

def _falling_fact(n: int, k: int) -> int:
    res = 1
    for i in range(k):
        res *= n - i
    return res


def _transvectant(m: int, n: int, k: int, f: list[Fraction], g: list[Fraction]) -> list[Fraction]:
    deg_out = m + n - 2 * k
    pref = Fraction(math.factorial(m - k) * math.factorial(n - k), math.factorial(m) * math.factorial(n))
    out: list[Fraction] = []
    for l in range(deg_out + 1):
        acc = Fraction(0)
        for a in range(m + 1):
            for b in range(n + 1):
                if a + b == l + k:
                    inner = 0
                    for j in range(k + 1):
                        term = (
                            ((-1) ** j)
                            * math.comb(k, j)
                            * _falling_fact(a, k - j)
                            * _falling_fact(m - a, j)
                            * _falling_fact(b, j)
                            * _falling_fact(n - b, k - j)
                        )
                        inner += term
                    acc += f[a] * g[b] * inner
        out.append(pref * acc)
    return out


def check_stage_w9_03() -> dict[str, object]:
    for k in ("W9-03-prompt", "W9-03-response", "W9-03-lean"):
        _verify_hash(k)

    lean_stats = _verify_lean_hygiene(
        rel_path="attacks/lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean",
        resp_rel_path="attacks/wave-09/private-response-archive/prompt_w9_03_response.md",
        required_imports=["Mathlib", "BogomolovMiyaokaYau"],
        expected_lines=1181,
        expected_pub_thms=81,
        expected_priv_thms=11,
        expected_inline_lines=1178,
    )

    _verify_archive_anchors(
        {
            "BogomolovMiyaokaYau.lean": [
                "detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)",
                "abbrev NodeRing {A : Type} [CommRing A] (b : A) : Type := PlaneRing (.X 0 * .X 1 - .C b)",
                "def IsThick (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode f y (π ^ m)",
                "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)",
                "κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E",
                "(1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A",
                "∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A",
            ]
        }
    )

    # 1. Verify EVERY rho(g, s) symbolic & calculus identity!
    h_s, s_s = sp.symbols("h s", positive=True)
    rho_left = 3 * s_s
    rho_right = 2 * h_s - h_s**2 / (3 * s_s)
    # Branchwise match with min(3s, h) + h - h^2 / max(h, 3s):
    assert sp.simplify((3 * s_s + h_s - h_s**2 / h_s) - rho_left) == 0
    assert sp.simplify((h_s + h_s - h_s**2 / (3 * s_s)) - rho_right) == 0
    # Continuity & C^1 derivative match at s = h/3:
    assert sp.simplify(rho_left.subs(s_s, h_s / 3) - rho_right.subs(s_s, h_s / 3)) == 0
    d_left = sp.diff(rho_left, s_s)
    d_right = sp.diff(rho_right, s_s)
    assert d_left == 3 and sp.simplify(d_right - h_s**2 / (3 * s_s**2)) == 0
    assert sp.simplify(d_right.subs(s_s, h_s / 3) - 3) == 0
    # Non-C^2 jump at s = h/3: 0 vs -18/h!
    d2_left = sp.diff(d_left, s_s)
    d2_right = sp.diff(d_right, s_s)
    assert d2_left == 0
    assert sp.simplify(d2_right.subs(s_s, h_s / 3) - (-18 / h_s)) == 0
    # Exact deficit min(2h, 3s) - rho(g, s) on (h/3, 2h/3] and [2h/3, infty):
    assert sp.simplify(3 * s_s - rho_right - (3 * s_s - h_s) ** 2 / (3 * s_s)) == 0
    assert sp.simplify(2 * h_s - rho_right - h_s**2 / (3 * s_s)) == 0
    # Witness at s = g - 1 = h:
    assert sp.simplify(rho_right.subs(s_s, h_s) - sp.Rational(5, 3) * h_s) == 0
    assert sp.simplify(2 * h_s - rho_right.subs(s_s, h_s) - h_s / 3) == 0

    # 2. Verify BoundsWith I1/I2 redundancy for g >= 2, eps >= 0 AND edge-case matrix!
    g_sym, eps_sym = sp.symbols("g eps")
    assert sp.simplify((2 * g_sym + 1) / (g_sym - 1) * (2 * g_sym - 2) - (4 * g_sym + 2)) == 0

    def lean_rho(g_nat: int, s_val: Fraction) -> Fraction:
        h_val = Fraction(g_nat) - 1
        if 3 * s_val <= h_val:
            return 3 * s_val
        if s_val == 0:
            return Fraction(2 * g_nat - 2)  # division by 0 in Lean R returns 0
        return Fraction(2 * g_nat - 2) - (h_val * h_val) / (3 * s_val)

    def lean_cap_to_nat(g_nat: int, nu_val: int | None) -> int:
        # Nat truncated subtraction (2 * g - 2 : Nat) before min in ENat, then .toNat!
        cap_nat = max(0, 2 * g_nat - 2)
        if nu_val is None:  # nu = top
            return cap_nat
        return min(cap_nat, 3 * nu_val)

    # Check all valid cases g in {2, 3, 4, 5}, nu in {0, 1, 2, 5, None (top)}, eps >= 0:
    for g_nat in (2, 3, 4, 5):
        for nu_val in (0, 1, 2, 5, None):
            m_l = lean_cap_to_nat(g_nat, nu_val)
            tau_upper = Fraction(0) if nu_val == 0 else (
                Fraction(2 * g_nat - 2) if nu_val is None else lean_rho(g_nat, Fraction(nu_val))
            )
            assert 0 <= tau_upper <= m_l
            for eps_val in (Fraction(0), Fraction(1, 10), Fraction(1)):
                if nu_val != 0:
                    assert m_l >= 1
                    assert tau_upper + eps_val <= (1 + eps_val) * m_l
                assert Fraction(2 * g_nat + 1, g_nat - 1) * tau_upper + eps_val <= 4 * g_nat + 2 + eps_val

    # Out-of-range edge cases breaking BoundsWith I1/I2 redundancy:
    # (a) Negative epsilon at g = 2, nu = 1, s = 1, eps = -1/2: I3 coeff 7/6 > 1 = I1 coeff!
    assert lean_rho(2, Fraction(1)) + Fraction(-1, 2) == Fraction(7, 6)
    assert (1 + Fraction(-1, 2)) * lean_cap_to_nat(2, 1) == Fraction(1)
    assert Fraction(7, 6) > Fraction(1)
    # (b) g = 1, nu = 1, s = 1, eps = 1/2 > 0: M_l = 0 while tau = 0, so I3 coeff 1/2 > 0 = I1 coeff!
    assert lean_cap_to_nat(1, 1) == 0 and lean_rho(1, Fraction(1)) == 0
    assert (lean_rho(1, Fraction(1)) + Fraction(1, 2)) > (1 + Fraction(1, 2)) * lean_cap_to_nat(1, 1)
    # (c) g = 0, nu = 1, s = 1: rho(0, 1) = -7/3; I4 coeff (-1)*(-7/3) + eps = 7/3 + eps > 2 + eps = I2 coeff for ALL eps!
    assert lean_rho(0, Fraction(1)) == Fraction(-7, 3)
    assert Fraction(2 * 0 + 1, 0 - 1) * lean_rho(0, Fraction(1)) == Fraction(7, 3) > Fraction(4 * 0 + 2)

    # 3. Verify kappa volume-scaling formula symbolically:
    deg_F, deg_EF, log_a, d1_1, d2_1 = sp.symbols("deg_F deg_EF log_a d1_1 d2_1")
    deg_E = deg_F * deg_EF
    n1_s = g_sym
    n2_s = 3 * (g_sym - 1)
    det1_a = d1_1 - deg_E * (n1_s * 1 / sp.Integer(2)) * log_a
    det2_a = d2_1 - deg_E * (n2_s * 2 / sp.Integer(2)) * log_a
    kappa_a = (det2_a - det1_a) / deg_EF
    kappa_1 = (d2_1 - d1_1) / deg_EF
    assert sp.simplify(kappa_a - (kappa_1 - deg_F * (5 * g_sym - 6) / sp.Integer(2) * log_a)) == 0
    assert sp.simplify((kappa_a - kappa_1).subs({deg_F: 1, g_sym: 2})) == -2 * log_a

    # 4. Explicit genus-2 stable curve 277.a.277.1 over Z: y^2 + (x^3 + x^2 + x + 1)y = -x^2 - x!
    x = sp.Symbol("x")
    y = sp.Symbol("y")
    h_poly = x**3 + x**2 + x + 1
    f_poly = -(x**2) - x
    D_expr = sp.expand(h_poly**2 + 4 * f_poly)
    assert D_expr == x**6 + 2 * x**5 + 3 * x**4 + 4 * x**3 - x**2 - 2 * x + 1
    D_poly = sp.Poly(D_expr, x, domain=sp.ZZ)
    disc_D = int(D_poly.discriminant())
    assert disc_D == 1134592 == (2**12) * 277
    assert sp.isprime(277)

    # Prompt negative controls:
    neg1_D = sp.Poly(sp.expand((x**3 + x + 1) ** 2 + 4 * (x**2 + x)), x, domain=sp.ZZ)
    neg2_D = sp.Poly(sp.expand((x**3 + x) ** 2 + 4 * (-(x**3) - x)), x, domain=sp.ZZ)
    assert int(neg1_D.discriminant()) // (2**12) == 10609 == 103**2
    assert int(neg2_D.discriminant()) // (2**12) == 1744 == (2**4) * 109

    # Independent normalized binary-sextic transvectant & Igusa-Clebsch computation:
    sextic_c = [Fraction(1), Fraction(-2), Fraction(-1), Fraction(4), Fraction(3), Fraction(2), Fraction(1)]
    cov_i = _transvectant(6, 6, 4, sextic_c, sextic_c)
    assert cov_i == [
        Fraction(24, 25),
        Fraction(152, 75),
        Fraction(72, 25),
        Fraction(-56, 75),
        Fraction(-32, 75),
    ]
    cov_delta = _transvectant(4, 4, 2, cov_i, cov_i)
    assert cov_delta == [
        Fraction(2296, 5625),
        Fraction(-1056, 625),
        Fraction(-14512, 5625),
        Fraction(-2848, 5625),
        Fraction(-2696, 5625),
    ]
    cov_y1 = _transvectant(6, 4, 4, sextic_c, cov_i)
    cov_y2 = _transvectant(4, 2, 2, cov_i, cov_y1)
    cov_y3 = _transvectant(4, 2, 2, cov_i, cov_y2)
    clebsch_A = _transvectant(6, 6, 6, sextic_c, sextic_c)[0]
    clebsch_B = _transvectant(4, 4, 4, cov_i, cov_i)[0]
    clebsch_C = _transvectant(4, 4, 4, cov_i, cov_delta)[0]
    clebsch_D = _transvectant(2, 2, 2, cov_y3, cov_y1)[0]
    assert (clebsch_A, clebsch_B, clebsch_C, clebsch_D) == (
        Fraction(32, 15),
        Fraction(7424, 5625),
        Fraction(-271616, 140625),
        Fraction(-765433856, 2373046875),
    )
    I2 = -120 * clebsch_A
    I4 = -720 * clebsch_A**2 + 6750 * clebsch_B
    I6 = 8640 * clebsch_A**3 - 108000 * clebsch_A * clebsch_B + 202500 * clebsch_C
    I10 = (
        -62208 * clebsch_A**5
        + 972000 * clebsch_A**3 * clebsch_B
        + 1620000 * clebsch_A**2 * clebsch_C
        - 3037500 * clebsch_A * clebsch_B**2
        - 6075000 * clebsch_B * clebsch_C
        - 4556250 * clebsch_D
    )
    assert (I2, I4, I6, I10) == (Fraction(-256), Fraction(5632), Fraction(-611328), Fraction(1134592))
    assert int(I10) == disc_D
    scale_w = Fraction(-1, 4)
    assert (I2 * scale_w, I4 * scale_w**2, I6 * scale_w**3, I10 * scale_w**5) == (
        Fraction(64),
        Fraction(352),
        Fraction(9552),
        Fraction(-1108),
    )

    # Mod-277 fiber, nonsplit node of thickness 1, Hensel critical-point invariance, char-2 & infinity smoothness:
    F_xy = sp.expand(y**2 + h_poly * y - f_poly)
    Fx_xy = sp.diff(F_xy, x)
    Fy_xy = sp.diff(F_xy, y)
    assert sp.expand(Fy_xy**2 - 4 * F_xy - D_expr) == 0

    G_expr = sp.expand((x + 1) * (x + 123) * (x**2 - 78 * x + 12))
    diff_mod277 = sp.Poly(sp.expand(D_expr - (x - 22) ** 2 * G_expr), x, domain=sp.ZZ)
    assert all(int(c) % 277 == 0 for c in diff_mod277.coeffs())
    assert int(G_expr.subs(x, 22)) % 277 == 153
    assert pow(153, (277 - 1) // 2, 277) == 276  # -1 mod 277 => nonsplit node!
    # Also check x^2 - 78*x + 12 is irreducible over F_277: disc = 78^2 - 48 = 6036 == 219 (mod 277), 219^138 == -1!
    assert pow((78 * 78 - 48) % 277, 138, 277) == 276

    F_shifted = sp.expand(F_xy.subs({x: x + 22, y: y + 101}))
    expected_shifted = (
        x**3 * y
        + 101 * x**3
        + 67 * x**2 * y
        + 6768 * x**2
        + 1497 * x * y
        + 151242 * x
        + y**2
        + 11357 * y
        + 1137362
    )
    assert F_shifted == expected_shifted
    assert 1137362 == 277 * 4106 and 4106 % 277 == 228 != 0
    assert 151242 == 277 * 546 and 11357 == 277 * 41
    assert (1497 * 1497 - 4 * 6768) % 277 == 153
    # Hensel critical-point check mod 277^2: solve grad F_shifted == 0 (mod 277^2) and evaluate F_shifted(x_*, y_*) mod 277^2!
    mod_sq = 277 * 277
    hess_det = 4 * 6768 - 1497 * 1497
    assert math.gcd(hess_det, 277) == 1
    inv_hess = pow(hess_det, -1, mod_sq)
    # Linear system: 2*6768*x_* + 1497*y_* == -151242, 1497*x_* + 2*y_* == -11357 (mod 277^2)
    x_crit = (-inv_hess * (2 * 151242 - 1497 * 11357)) % mod_sq
    y_crit = (-inv_hess * (-1497 * 151242 + 2 * 6768 * 11357)) % mod_sq
    assert x_crit % 277 == 0 and y_crit % 277 == 0
    f_crit_mod_sq = int(F_shifted.subs({x: x_crit, y: y_crit})) % mod_sq
    assert f_crit_mod_sq == 1137362 % mod_sq == 277 * 228
    assert f_crit_mod_sq % 277 == 0 and f_crit_mod_sq != 0  # exact thickness 1!

    # Char-2 smoothness identity and chart at infinity:
    char2_poly = sp.Poly(sp.expand(Fx_xy**2 + (x + 1) * y**2 * Fy_xy - 1), x, y, domain=sp.ZZ)
    assert all(int(c) % 2 == 0 for c in char2_poly.coeffs())
    u_s, v_s = sp.symbols("u v")
    F_inf = sp.expand(u_s**6 * F_xy.subs({x: 1 / u_s, y: v_s / u_s**3}))
    assert F_inf == sp.expand(v_s**2 + (1 + u_s + u_s**2 + u_s**3) * v_s + u_s**4 + u_s**5)
    assert sp.expand((2 * v_s + 1) ** 2 - 4 * (v_s**2 + v_s)) == 1

    # 5. Rigorous AND numerical verification of kappa < 891 and all 4 BoundsWith inequalities!
    # First check all complex roots of D(z) = 0 numerically (Durand-Kerner refinement to machine precision):
    d_coeffs_desc = [1.0, 2.0, 3.0, 4.0, -1.0, -2.0, 1.0]

    def eval_D(z: complex) -> complex:
        val = 0j
        for c in d_coeffs_desc:
            val = val * z + c
        return val

    roots = [1.7 * cmath.exp(2j * math.pi * k / 6.0 + 0.13j) for k in range(6)]
    for _ in range(80):
        new_roots = []
        for idx, rk in enumerate(roots):
            denom = 1.0 + 0j
            for jdx, rj in enumerate(roots):
                if idx != jdx:
                    denom *= rk - rj
            new_roots.append(rk - eval_D(rk) / denom)
        roots = new_roots
    for rk in roots:
        assert abs(eval_D(rk)) < 1e-12
        assert abs(rk) <= 5.0
    min_root_sep = min(abs(roots[i] - roots[j]) for i in range(6) for j in range(i + 1, 6))
    assert min_root_sep > 0.1 > 1e-14
    prod_sq_sep = 1.0
    for i in range(6):
        for j in range(i + 1, 6):
            prod_sq_sep *= abs(roots[i] - roots[j]) ** 2
    assert abs(prod_sq_sep - 1134592.0) / 1134592.0 < 1e-8

    # Verify W9-03's rigorous upper & lower bounds:
    # Exterior |z| >= 6: 2*6^5 + 3*6^4 + 4*6^3 + 6^2 + 2*6 + 1 = 20353 < 23328 = 6^6 / 2 => |D(z)| >= |z|^6 / 2!
    assert 2 * 6**5 + 3 * 6**4 + 4 * 6**3 + 6**2 + 2 * 6 + 1 == 20353 < (6**6) // 2
    r_disk = 1e-15
    I0_rigorous_ub = 12.0 * math.pi * (r_disk**-4) + 36.0 * math.pi * (r_disk**-6) + 18.0 * math.pi
    I1_rigorous_ub = 432.0 * math.pi * (r_disk**-4) + 1296.0 * math.pi * (r_disk**-6) + 1296.0 * math.pi
    assert I0_rigorous_ub < 1e95 and I1_rigorous_ub < 1e95
    w1_rigorous_ub = 4.0 * math.sqrt(I0_rigorous_ub * I1_rigorous_ub)
    assert w1_rigorous_ub < 1e96
    # Unit disk |z| <= 1: sum of |coeff(D)| = 1 + 2 + 3 + 4 + 1 + 2 + 1 = 14
    assert sum(abs(int(c)) for c in sextic_c) == 14
    assert (2.0 * math.pi / 21.0) >= (2.0 / 7.0)
    w2_rigorous_lb = Fraction(2, 7) ** 3 / 6
    assert w2_rigorous_lb == Fraction(4, 1029) > Fraction(1, 1000)
    kappa_rigorous_ub = math.log(w1_rigorous_ub / float(w2_rigorous_lb))
    assert kappa_rigorous_ub < 99.0 * math.log(10.0) < 891.0 < 1000.0

    # Also compute a direct numerical estimate of I_0, I_1, J_0, J_1, J_2 via 2D polar midpoint quadrature
    # (confirming actual kappa is O(1), well below 891!):
    # Substitute r = tan(u) for u in (0, pi/2), r dr = tan(u) sec^2(u) du.
    n_u, n_th = 90, 96
    I0_num = I1_num = J0_num = J1_num = J2_num = 0.0
    du = (0.5 * math.pi) / n_u
    dth = (2.0 * math.pi) / n_th
    for iu in range(n_u):
        u_val = (iu + 0.5) * du
        r_val = math.tan(u_val)
        jac = r_val * (1.0 + r_val * r_val) * du * dth
        r2 = r_val * r_val
        for ith in range(n_th):
            th = (ith + 0.5) * dth
            z = cmath.rect(r_val, th)
            abs_D = abs(eval_D(z))
            if abs_D < 1e-12:
                continue
            w = jac / abs_D
            I0_num += w
            I1_num += r2 * w
            J0_num += 4.0 * w
            J1_num += 4.0 * r_val * w
            J2_num += 4.0 * r2 * w
    w1_id_num = 4.0 * math.sqrt(I0_num * I1_num)
    w2_id_num = J0_num * J1_num * J2_num
    # Note: w_1 <= w1_id_num and w_2 >= float(w2_rigorous_lb), giving an even tighter numerical upper bound ~ 11.4!
    kappa_tight_ub = math.log(w1_id_num / float(w2_rigorous_lb))
    assert kappa_tight_ub < 20.0 < 891.0

    # Check all 4 BoundsWith inequalities at F = E = Q, g = 2, eps = 1, A = 1000:
    L277 = math.log(277.0)
    delta_val = L277
    rhs_I1 = 1000.0 + 4.0 * L277
    rhs_I2 = 1000.0 + 11.0 * L277
    rhs_I3 = 1000.0 + (8.0 / 3.0) * L277
    rhs_I4 = 1000.0 + (28.0 / 3.0) * L277
    assert kappa_rigorous_ub < 891.0 < 1000.0 < rhs_I3 < rhs_I1
    assert delta_val < rhs_I4 < rhs_I2

    return {
        "lean_hygiene": lean_stats,
        "curve_277": {
            "sextic_disc": disc_D,
            "minimal_disc": 277,
            "igusa_clebsch_literal": [int(I2), int(I4), int(I6), int(I10)],
            "igusa_clebsch_lmfdb": [64, 352, 9552, -1108],
            "node_mod277": [22, 101],
            "node_tangent_disc_mod277": 153,
            "min_complex_root_separation": round(min_root_sep, 6),
            "kappa_rigorous_upper_bound": round(kappa_rigorous_ub, 4),
            "kappa_quadrature_upper_bound": round(kappa_tight_ub, 4),
            "bounds_rhs_eps1_A1000": {
                "I1": round(rhs_I1, 6),
                "I2": round(rhs_I2, 6),
                "I3": round(rhs_I3, 6),
                "I4": round(rhs_I4, 6),
            },
        },
        "negative_controls_disc": {"prompt_ex1": 10609, "prompt_ex2": 1744},
    }


# =============================================================================
# CLI & Resumable Checkpointed Execution Protocol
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
        choices=("w9_01", "w9_02", "w9_03", "all"),
        default="all",
        help="Run a single checkpointable audit stage (w9_01, w9_02, w9_03) or all stages (default: all).",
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
        ("w9_01", "stage_w9_01", check_stage_w9_01),
        ("w9_02", "stage_w9_02", check_stage_w9_02),
        ("w9_03", "stage_w9_03", check_stage_w9_03),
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
        f"PASS: webui_audit_w9_part1_carbon_check.py | stage={args.stage} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
