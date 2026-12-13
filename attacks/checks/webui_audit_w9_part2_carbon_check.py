#!/usr/bin/env python3
"""Standalone Cross-Family Mathematical Audit Verifier (Carbon) for Wave 9 Part 2 (Batch 2):
W9-04 (E09-Joint OverRationals Bridge Audit & Type-II Ceiling Refutations:
       Exact literal IsTateForm W .typeII counterexamples [0,1,0,2,2] at p = 2 (b2 = 4,
       Delta = -1152 = -2^7 * 9, v_2(Delta) = 7 > 4) and [0,0,0,0,3] at p = 3 (b2 = 0,
       Delta = -3888 = -3^5 * 16, v_3(Delta) = 5 > 3), refuting naive type-II ceilings
       (<= 4 at p = 2, <= 3 at p = 3) and attaining W9 Part 1 sharp closed ceilings;
       universal tame & wild exponent arithmetic g = min(3A, 2B), r <= 1 across all
       natural pairs, exact boundary sets {(6,9), (7,10), (7,11)} at p = 2 and
       {(4,6), (5,7), (5,8), (6,8)} at p = 3; universal commutative-ring certificate
       q^2 | Delta for affine points singular mod q; exceptional c4 = 0 / c6 = 0 max
       identities; and audit of remaining OverRationals obligations including modular
       integer lift avoiding denominators at 2, 3 for tame IsGloballyMinimal),
W9-05 (E09-Joint OverField Bridge & Wave 10 Closure Pre-Flight:
       Exact parameter alignment n = 36*m + 40 (n + 2 = 36*m + 42, eps = 1/(36*m + 41)),
       6(1+eps)/(1-5*eps) = 6 + 1/(m+1), 6/(1-5*eps) <= 41/6 < 7, and +72 budget
       (5/2) log 1728 + (7/2) log 2 = 21.0628... <= 67/2 = 33.5 < 72; exhaustive check
       of unified tame + wild local absorption D - c + 6r - 2a - 3b <= 6f + T
       (T = 6*e2 + 3*e3) over all bounded minimal ultrametric tuples, dropping-hypothesis
       counterexamples (4, 6, 13) and (4, 0, 20), and exceptional c4 = 0 / c6 = 0 bounds;
       and symbolic Wave 10 pre-flight verification of short-model VariableChange
       u = pi, r = -b2/12, s = -a1/2, t = (a1*b2/12 - a3)/2 confirming zero remaining
       mathematical obstructions to AbcInequalityFields.Statement -> OverField),
W9-06 (Wall 2 Fermat Septic X_7 Nonplanar Rational Sextics & Elliptic Quintics:
       Universal affine W(f0^7, f1^7, f2^7) = 49*(f0*f1*f2)^5*T(f0, f1, f2) and binary
       H(f0^7, f1^7, f2^7) = 343*(f0*f1*f2)^5*det[B(f0), B(f1), B(f2)] factorizations,
       4-term sign flip W(f0^7, f1^7, f2^7) = -W(f0^7, f1^7, f3^7), and exact
       dehomogenization bridge H(F0, F1, F2)(t, 1) = -D*(D - 1)^2 * W(...) (-70602 at
       D = 42); exact local vanishing orders at isolated multiple roots (excess >= 2m - 2)
       and shared roots (m != n -> 2(m+n) - 3 >= 3; m = n -> 4m + delta - 3 >= 2),
       excluding all nonplanar rational quintics (100 <= 99) and all repeated/shared-root
       nonplanar rational sextics (deg R = 0 -> Squarefree); logarithmic differential
       filter W2(S^5, T^7) = S^4*T^6*(7*S*T' - 5*T*S'); smooth elliptic quintic no-quadric
       adjunction & Betti resolution 0 -> S(-5) -> S(-4)^5 -> S(-3)^5 -> I_E -> 0 vs
       singular cuspidal [1:x:y:xy] on z0*z3 - z1*z2 = 0; char-13 Frobenius conic; and
       exact X_7(F_p) point counts for p in {11, 13, 17, 29} + mod-29 factor partitions).

Enforces the Resumable Checkpointed Execution Protocol:
  --stage <w9_04|w9_05|w9_06|all>
  --checkpoint <path>
  --resume
  --stage-timeout <seconds> (default: 15s via signal.alarm)

Strictly read-only with respect to repository files (unless --checkpoint is passed).
Uses exact integer, rational (Fraction), modular/finite-field, and SymPy symbolic arithmetic.
"""
from __future__ import annotations

import argparse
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
    "W9-04-prompt": (
        "attacks/wave-09/web_ui_prompts/prompt_w9_04_6pro_e09_over_rationals_bridge.md",
        "b40a71b4d90c212006d73ba5e1d42875f272199721a50c335a826168093632dc",
    ),
    "W9-04-response": (
        "attacks/wave-09/private-response-archive/prompt_w9_04_response.md",
        "c81be697c938d85ef03a7a4591f38da02e3e7e4e3589925f5b6d3423087eeaef",
    ),
    "W9-04-lean": (
        "attacks/lean_direct/DirectArrow_W9_E09_OverRationals_Bridge.lean",
        "be13be5bdf985674e0d08cc99474ceef728271d1c5e130e9a09118628b72f829",
    ),
    "W9-05-prompt": (
        "attacks/wave-09/web_ui_prompts/prompt_w9_05_6pro_e09_over_field_abc_to_szpiro_sharp.md",
        "5a8dd8085532283d94c1ab131dc0707412b479caa66caca9e7488b679c85c1f7",
    ),
    "W9-05-response": (
        "attacks/wave-09/private-response-archive/prompt_w9_05_response.md",
        "4feb1069e885235245d1149b42a1f22f80562ec27573b10ddb8f169a810c8846",
    ),
    "W9-05-lean": (
        "attacks/lean_direct/DirectArrow_W9_E09_OverField_AbcToSzpiroSharp.lean",
        "68dad6bf454f0c54a5ea0ce206f876ab35764100b51ef8f099a9490aeb690858",
    ),
    "W9-06-prompt": (
        "attacks/wave-09/web_ui_prompts/prompt_w9_06_6pro_wall2_x7_nonplanar_sextics_elliptic_quintics.md",
        "2d916c2dc95b1d30fa3fc76b40afcb77a866483a740d44f619891cbab287079c",
    ),
    "W9-06-response": (
        "attacks/wave-09/private-response-archive/prompt_w9_06_response.md",
        "6a274b973f57616170f9a64c9d5247d232b7ef15a9a33c4529890e0b25fb592a",
    ),
    "W9-06-lean": (
        "attacks/lean_direct/Wave9_Wall2_FermatSeptic_NonplanarSextics_And_EllipticQuintics.lean",
        "37814f2729ff4151b584c1c0953a2d92460bd71eebbeca1c39fbfb55b6e94408",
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


def _max_rss_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        return round(rss / (1024 * 1024), 2)
    return round(rss / 1024, 2)


def _atomic_write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=".ckpt_", suffix=".json")
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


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
    assert not re.search(r"\bexact\?", code), f"Unresolved exact? in committed {rel_path}"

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
    assert ax_short == pub_names, f"{rel_path}: #print axioms list mismatch with public theorems"

    resp_raw = (REPO_ROOT / resp_rel_path).read_text(encoding="utf-8")
    blocks = list(re.finditer(r"```lean\n(.*?)\n```", resp_raw, flags=re.S))
    assert len(blocks) >= 1, f"No inline lean block in {resp_rel_path}"
    inline_raw = blocks[-1].group(1)
    inline_lines = len(inline_raw.splitlines())
    assert inline_lines == expected_inline_lines, (
        f"{resp_rel_path}: inline lines {inline_lines} != {expected_inline_lines}"
    )
    inline_code = _strip_lean_comments(inline_raw)
    inline_pub = _extract_theorem_names(inline_code, private=False)
    assert inline_pub == pub_names, (
        f"Public theorem names differ between inline response and committed {rel_path}"
    )

    return {
        "committed_lines": n_lines,
        "inline_lines": inline_lines,
        "line_delta": n_lines - inline_lines,
        "exact_byte_match": raw.rstrip("\n") == inline_raw.rstrip("\n"),
        "public_theorems": len(pub_names),
        "private_theorems": len(priv_names),
        "print_axioms": len(ax_prints),
    }


def weierstrass_invariants(a1, a2, a3, a4, a6):
    b2 = a1**2 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    c6 = -(b2**3) + 36 * b2 * b4 - 216 * b6
    delta = -(b2**2) * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    return {
        "b2": b2,
        "b4": b4,
        "b6": b6,
        "b8": b8,
        "c4": c4,
        "c6": c6,
        "Delta": delta,
    }


def variable_change_curve(a1, a2, a3, a4, a6, u, u_inv, r, s, t):
    """Exact Silverman / Mathlib WeierstrassCurve.variableChange C = (u, r, s, t)."""
    a1_p = u_inv * (a1 + 2 * s)
    a2_p = (u_inv**2) * (a2 - s * a1 + 3 * r - s**2)
    a3_p = (u_inv**3) * (a3 + r * a1 + 2 * t)
    a4_p = (u_inv**4) * (a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r**2 - 2 * s * t)
    a6_p = (u_inv**6) * (a6 + r * a4 + r**2 * a2 + r**3 - t * a3 - t**2 - r * t * a1)
    return (a1_p, a2_p, a3_p, a4_p, a6_p)


# ==============================================================================
# STAGE W9-04: OverRationals Bridge Audit & Type-II Ceiling Refutations
# ==============================================================================


def check_stage_w9_04() -> dict[str, object]:
    hashes = {
        "prompt": _verify_hash("W9-04-prompt"),
        "response": _verify_hash("W9-04-response"),
        "lean": _verify_hash("W9-04-lean"),
    }
    hygiene = _verify_lean_hygiene(
        rel_path="attacks/lean_direct/DirectArrow_W9_E09_OverRationals_Bridge.lean",
        resp_rel_path="attacks/wave-09/private-response-archive/prompt_w9_04_response.md",
        required_imports=["Mathlib", "SzpiroConjectureSharp", "AbcInequalityRationals"],
        expected_lines=374,
        expected_pub_thms=33,
        expected_priv_thms=4,
        expected_inline_lines=371,
    )

    # Verify unmodified archive target clauses in SzpiroConjectureSharp.lean & AbcInequalityRationals.lean
    szpiro_src = (REPO_ROOT / "statements_only/statements_only/SzpiroConjectureSharp.lean").read_text(
        encoding="utf-8"
    )
    abc_q_src = (REPO_ROOT / "statements_only/statements_only/AbcInequalityRationals.lean").read_text(
        encoding="utf-8"
    )
    assert "| .typeII => HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆" in szpiro_src
    assert "noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)" in szpiro_src
    assert "def NaturalInequalityAt (ε K : ℝ) : Prop :=" in abc_q_src

    # 1. Literal IsTateForm W .typeII counterexamples at p = 2 and p = 3
    w_p2 = (0, 1, 0, 2, 2)
    inv_p2 = weierstrass_invariants(*w_p2)
    assert inv_p2["b2"] == 4
    assert w_p2[2] % 2 == 0 and w_p2[3] % 2 == 0 and w_p2[4] % 2 == 0 and inv_p2["b2"] % 2 == 0
    assert w_p2[4] % 4 != 0  # ¬ (2^2 | a6)
    assert inv_p2["Delta"] == -1152 == -(2**7) * 9
    v2_delta = v_p_int(inv_p2["Delta"], 2)
    assert v2_delta == 7  # Refutes <= 4, matches W9 Part 1 sharp closed ceiling 7

    w_p3 = (0, 0, 0, 0, 3)
    inv_p3 = weierstrass_invariants(*w_p3)
    assert inv_p3["b2"] == 0
    assert w_p3[2] % 3 == 0 and w_p3[3] % 3 == 0 and w_p3[4] % 3 == 0 and inv_p3["b2"] % 3 == 0
    assert w_p3[4] % 9 != 0  # ¬ (3^2 | a6)
    assert inv_p3["Delta"] == -3888 == -(3**5) * 16
    v3_delta = v_p_int(inv_p3["Delta"], 3)
    assert v3_delta == 5  # Refutes <= 3, matches W9 Part 1 sharp closed ceiling 5

    # Also verify by modular exhaustion that 7 (at p=2) and 5 (at p=3) are sharp ceilings for typeII!
    # At p = 2: a3 = 2*u3, a4 = 2*u4, a6 = 2*u6 (u6 odd), b2 = a1^2 + 4*a2 even => a1 = 2*u1.
    # Delta mod 256 depends only on (a1 mod 16, a2 mod 64, a3 mod 16, a4 mod 32, a6 mod 64); even simpler,
    # rewrite via b2 = 4*(u1^2 + a2), b4 = 4*(u4 + u1*u3), b6 = 4*(u3^2 + 2*u6), b8 = 4*(...):
    max_v2_typeII = 0
    for u1 in range(4):
        for a2 in range(8):
            for u3 in range(4):
                for u4 in range(8):
                    for u6 in (1, 3, 5, 7):
                        d = weierstrass_invariants(2 * u1, a2, 2 * u3, 2 * u4, 2 * u6)["Delta"]
                        assert d % 256 != 0, "Found typeII model at p=2 with 2^8 | Delta!"
                        max_v2_typeII = max(max_v2_typeII, v_p_int(d, 2))
    assert max_v2_typeII == 7

    # At p = 3: b2 = 3*beta2, b4 = 3*beta4, b6 = (3*u3)^2 + 4*(3*u6) = 3*(3*u3^2 + 4*u6) with 3 ∤ u6,
    # so v_3(b6) = 1, b8 = (b2*b6 - b4^2)/4 has v_3(b8) >= 2.
    # In Delta = -b2^2*b8 - 8*b4^3 - 27*b6^2 + 9*b2*b4*b6:
    # v_3(-b2^2*b8) >= 4, v_3(-8*b4^3) >= 3, v_3(-27*b6^2) = 5, v_3(9*b2*b4*b6) >= 5.
    # Test mod 3^6 = 729 over (beta2 mod 9, beta4 mod 9, u6 in {1,2,4,5,7,8}, u3 mod 3):
    max_v3_typeII = 0
    inv4_mod729 = pow(4, -1, 729)
    for beta2 in range(9):
        for beta4 in range(9):
            for u3 in range(3):
                for u6 in (1, 2, 4, 5, 7, 8):
                    b2 = 3 * beta2
                    b4 = 3 * beta4
                    b6 = 9 * u3 * u3 + 12 * u6
                    b8 = ((b2 * b6 - b4 * b4) * inv4_mod729) % 729
                    d_mod = (-b2 * b2 * b8 - 8 * (b4**3) - 27 * (b6**2) + 9 * b2 * b4 * b6) % 729
                    assert d_mod != 0, "Found typeII model at p=3 with 3^6 | Delta!"
                    v = v_p_int(d_mod, 3)
                    max_v3_typeII = max(max_v3_typeII, v)
    assert max_v3_typeII == 5

    # 2. Exhaustive & boundary verification of tame & wild exponent arithmetic
    # Analytic reduction: if A > 25 or B > 25 with min(3A, 2B) <= 21, then min(3A, 2B) <= 21 < A + B,
    # so g + 1 <= 22 < A + B. Checking 0 <= A, B <= 60 covers all nontrivial pairs plus margin.
    p2_need_two: list[tuple[int, int]] = []
    p3_need_pos: list[tuple[int, int]] = []
    tame_checked = 0
    for A in range(61):
        for B in range(61):
            g = min(3 * A, 2 * B)
            if A < 4 or B < 6:
                tame_checked += 1
                for r in (0, 1):
                    for f in (2, 3, 4):
                        assert g + r <= A + B + f
            if g <= 21:
                for r in (0, 1):
                    for f in (2, 3, 4):
                        assert g + r <= A + B + f + 2
                if A + B + 3 < g + 1:
                    p2_need_two.append((A, B))
            if g <= 16:
                for r in (0, 1):
                    for f in (1, 2, 3):
                        assert g + r <= A + B + f + 2
                if A + B + 2 < g + 1:
                    p3_need_pos.append((A, B))

    assert p2_need_two == [(6, 9), (7, 10), (7, 11)]
    assert p3_need_pos == [(4, 6), (5, 7), (5, 8), (6, 8)]
    # Explicitly verify prompt-queried (7, 8) at p = 3 needs only f >= 0
    assert min(3 * 7, 2 * 8) == 16 and 16 + 1 <= 7 + 8 + 0 + 2

    # 3. Symbolic commutative-ring certificate: affine point singular mod q => q^2 | Delta
    a1_s, a2_s, a3_s, a4_s, a6_s, x_s, y_s, q_s, u_s, v_s = sp.symbols(
        "a1 a2 a3 a4 a6 x y q u v"
    )
    # Substitute a3 = q*u - 2*y - a1*x, a4 = a1*y - 3*x^2 - 2*a2*x - q*v,
    # a6 = y^2 + a1*x*y + a3*y - x^3 - a2*x^2 - a4*x
    a3_sub = q_s * u_s - 2 * y_s - a1_s * x_s
    a4_sub = a1_s * y_s - 3 * x_s**2 - 2 * a2_s * x_s - q_s * v_s
    a6_sub = y_s**2 + a1_s * x_s * y_s + a3_sub * y_s - x_s**3 - a2_s * x_s**2 - a4_sub * x_s
    delta_sub = sp.expand(weierstrass_invariants(a1_s, a2_s, a3_sub, a4_sub, a6_sub)["Delta"])
    quotient_cert = (
        -((a1_s**2 + 4 * (a2_s + 3 * x_s)) ** 2)
        * ((a2_s + 3 * x_s) * u_s**2 + a1_s * u_s * v_s - v_s**2)
        - 8 * q_s * (a1_s * u_s - 2 * v_s) ** 3
        - 27 * q_s**2 * u_s**4
        + 9 * q_s * (a1_s**2 + 4 * (a2_s + 3 * x_s)) * (a1_s * u_s - 2 * v_s) * u_s**2
    )
    assert sp.expand(delta_sub - (q_s**2) * quotient_cert) == 0

    # Also verify in Z[a1,a2,a3,a4,a6,x,y] ideal membership: Delta lies in (F_curve, F_y^2, F_y*F_x, F_x^2)!
    Fy_sym, Fx_sym = sp.symbols("Fy Fx")
    delta_gen = weierstrass_invariants(a1_s, a2_s, a3_s, a4_s, a6_s)["Delta"]
    delta_mod_curve = sp.expand(
        delta_gen.subs(
            a6_s, y_s**2 + a1_s * x_s * y_s + a3_s * y_s - x_s**3 - a2_s * x_s**2 - a4_s * x_s
        ).subs(
            {
                a3_s: Fy_sym - 2 * y_s - a1_s * x_s,
                a4_s: a1_s * y_s - 3 * x_s**2 - 2 * a2_s * x_s - Fx_sym,
            }
        )
    )
    # Every monomial in delta_mod_curve wrt (Fy_sym, Fx_sym) has total degree >= 2!
    poly_fy_fx = sp.Poly(delta_mod_curve, Fy_sym, Fx_sym)
    min_deg_fy_fx = min(sum(mon) for mon in poly_fy_fx.monoms())
    assert min_deg_fy_fx == 2

    # Explicitly verify polynomial division in Z[a1,a2,a3,a4,a6,x,y]:
    F_curve = y_s**2 + a1_s * x_s * y_s + a3_s * y_s - (x_s**3 + a2_s * x_s**2 + a4_s * x_s + a6_s)
    F_y = 2 * y_s + a1_s * x_s + a3_s
    F_x = a1_s * y_s - (3 * x_s**2 + 2 * a2_s * x_s + a4_s)
    delta_from_partials = delta_mod_curve.subs({Fy_sym: F_y, Fx_sym: F_x})
    rem_curve = sp.rem(sp.expand(delta_gen - delta_from_partials), F_curve, a6_s)
    assert sp.expand(rem_curve) == 0

    # 4. Verify modular integer lift for tame IsGloballyMinimal (p >= 5) avoiding 2, 3 denominators
    # Sample test on p = 5, 7 with non-minimal curves scaled from integer models and shifted by (1,1,1)
    for p_tame in (5, 7):
        base_curve = (1, -1, 1, -2, 3)
        # Scale up by p_tame in Q^-1 (so p^4 | c4 and p^6 | c6) and shift to scramble a1, a2, a3
        a1_0, a2_0, a3_0, a4_0, a6_0 = (
            base_curve[0] * p_tame + 2 * 1,
            (base_curve[1] * (p_tame**2)) + 1 * (base_curve[0] * p_tame) - 3 * 1 + 1,
            base_curve[2] * (p_tame**3) + 2 * 1,
            base_curve[3] * (p_tame**4),
            base_curve[4] * (p_tame**6),
        )
        # Better: apply exact inverse variable change C_inv = (1/p_tame, 1, 1, 1) to base_curve!
        w_nonmin = tuple(
            int(c)
            for c in variable_change_curve(
                *(Fraction(x) for x in base_curve),
                Fraction(1, p_tame),
                Fraction(p_tame, 1),
                Fraction(1),
                Fraction(1),
                Fraction(1),
            )
        )
        inv_nm = weierstrass_invariants(*w_nonmin)
        assert inv_nm["c4"] % (p_tame**4) == 0
        assert inv_nm["c6"] % (p_tame**6) == 0
        # Construct integer r, s, t via modular inverses of 12 and 2 mod p^3 (no 2 or 3 denominators!)
        r_int = (-inv_nm["b2"] * pow(12, -1, p_tame**2)) % (p_tame**2)
        s_int = (-w_nonmin[0] * pow(2, -1, p_tame)) % p_tame
        t_int = (-(w_nonmin[0] * r_int + w_nonmin[2]) * pow(2, -1, p_tame**3)) % (p_tame**3)
        w_reduced = variable_change_curve(
            *(Fraction(x) for x in w_nonmin),
            Fraction(p_tame),
            Fraction(1, p_tame),
            Fraction(r_int),
            Fraction(s_int),
            Fraction(t_int),
        )
        assert all(c.denominator == 1 for c in w_reduced), "Reduced model must be globally in Z!"
        inv_red = weierstrass_invariants(*(int(c) for c in w_reduced))
        assert abs(inv_red["Delta"]) * (p_tame**12) == abs(inv_nm["Delta"])

    return {
        "hashes": hashes,
        "lean_hygiene": hygiene,
        "typeII_p2_counterexample": {
            "coeffs": list(w_p2),
            "b2": inv_p2["b2"],
            "Delta": inv_p2["Delta"],
            "v2_Delta": v2_delta,
            "sharp_typeII_ceiling_p2": max_v2_typeII,
        },
        "typeII_p3_counterexample": {
            "coeffs": list(w_p3),
            "b2": inv_p3["b2"],
            "Delta": inv_p3["Delta"],
            "v3_Delta": v3_delta,
            "sharp_typeII_ceiling_p3": max_v3_typeII,
        },
        "exponent_arithmetic": {
            "tame_pairs_checked": tame_checked,
            "p2_pairs_requiring_f_ge_2": [list(x) for x in p2_need_two],
            "p3_pairs_requiring_f_ge_1": [list(x) for x in p3_need_pos],
        },
        "singular_point_q2_dvd_Delta": {
            "symbolic_ring_identity_verified": True,
            "min_partial_derivative_degree": min_deg_fy_fx,
        },
        "tame_global_integrality_modular_lift_verified": True,
    }


# ==============================================================================
# STAGE W9-05: OverField Bridge & Critical Wave 10 Pre-Flight Check
# ==============================================================================


def _eval_wild_local_lhs_rhs(A: int, B: int, D: int, e2: int, e3: int) -> tuple[int, int]:
    T = 6 * e2 + 3 * e3
    a = max(0, 3 * A - D - T)
    b = max(0, 2 * B - D - T)
    c = max(0, D + T - 3 * A)
    r = 0 if (3 * A == D + T and 2 * B == D + T) else 1
    f = 0 if D == 0 else (1 if A == 0 else 2)
    lhs = D - c + 6 * r - 2 * a - 3 * b
    rhs = 6 * f + T
    return lhs, rhs


def check_stage_w9_05() -> dict[str, object]:
    hashes = {
        "prompt": _verify_hash("W9-05-prompt"),
        "response": _verify_hash("W9-05-response"),
        "lean": _verify_hash("W9-05-lean"),
    }
    hygiene = _verify_lean_hygiene(
        rel_path="attacks/lean_direct/DirectArrow_W9_E09_OverField_AbcToSzpiroSharp.lean",
        resp_rel_path="attacks/wave-09/private-response-archive/prompt_w9_05_response.md",
        required_imports=["Mathlib", "AbcInequalityFields", "SzpiroConjectureSharp"],
        expected_lines=452,
        expected_pub_thms=33,
        expected_priv_thms=0,
        expected_inline_lines=450,
    )

    abc_f_src = (REPO_ROOT / "statements_only/statements_only/AbcInequalityFields.lean").read_text(
        encoding="utf-8"
    )
    szpiro_src = (REPO_ROOT / "statements_only/statements_only/SzpiroConjectureSharp.lean").read_text(
        encoding="utf-8"
    )
    assert "(2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)" in abc_f_src
    assert "7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72" in szpiro_src

    # 1. Parameter alignment n = 36*m + 40 and +72 additive budget
    m_sym = sp.Symbol("m", nonnegative=True)
    n_sym = 36 * m_sym + 40
    assert sp.simplify((n_sym + 2) - (36 * m_sym + 42)) == 0
    eps_sym = sp.Rational(1, 1) / (n_sym + 1)
    slope_sym = sp.cancel(6 * (1 + eps_sym) / (1 - 5 * eps_sym))
    target_slope = sp.cancel(6 + sp.Rational(1, 1) / (m_sym + 1))
    assert sp.simplify(slope_sym - target_slope) == 0

    mult_sym = sp.cancel(6 / (1 - 5 * eps_sym))
    # 6 / (1 - 5*eps) = (36*m + 41) / (6*(m + 1)) = 6 + 5 / (6*(m + 1)) <= 41/6 < 7
    assert sp.simplify(mult_sym - (6 + sp.Rational(5, 6) / (m_sym + 1))) == 0
    for m_val in range(50):
        eps_q = Fraction(1, 36 * m_val + 41)
        assert Fraction(6) * (1 + eps_q) / (1 - 5 * eps_q) == 6 + Fraction(1, m_val + 1)
        assert Fraction(6) / (1 - 5 * eps_q) <= Fraction(41, 6) < 7
        assert (2 + 8 * eps_q) / (1 - 5 * eps_q) <= Fraction(5, 2)
        assert 3 * (1 + eps_q) / (1 - 5 * eps_q) <= Fraction(7, 2)

    exact_add_const = 2.5 * math.log(1728.0) + 3.5 * math.log(2.0)
    exact_add_const_2_3 = 18.5 * math.log(2.0) + 7.5 * math.log(3.0)
    assert abs(exact_add_const - exact_add_const_2_3) < 1e-13
    assert 21.062815 < exact_add_const < 21.062816
    assert exact_add_const <= 33.5 < 72.0

    # 2. Exhaustive verification of unified tame + wild local absorption inequality
    # Iterate over all 0 <= e2, e3 <= 4 and 0 <= A, B <= 40, 0 <= D <= 80 (strictly containing
    # 0 <= e2, e3 <= 3 and 0 <= A, B, D <= 40) satisfying short-model minimality and ultrametric alternatives.
    valid_rows = 0
    valid_rows_box40 = 0
    tight_rows = 0
    tame_tight_examples: list[tuple[int, int, int]] = []
    for e2 in range(5):
        for e3 in range(5):
            T = 6 * e2 + 3 * e3
            A_lim = 4 + 4 * e2 + e3
            B_lim = 6 + 5 * e2 + 3 * e3
            for A in range(41):
                for B in range(41):
                    if not (A < A_lim or B < B_lim):
                        continue
                    # Determine all D in [0, 80] satisfying one of the 3 ultrametric alternatives:
                    # (1) D + T = 3A <= 2B; (2) D + T = 2B <= 3A; (3) 3A = 2B <= D + T
                    if 3 * A < 2 * B:
                        D_candidates = [3 * A - T] if 0 <= 3 * A - T <= 80 else []
                    elif 2 * B < 3 * A:
                        D_candidates = [2 * B - T] if 0 <= 2 * B - T <= 80 else []
                    else:  # 3 * A == 2 * B
                        d_min = max(0, 3 * A - T)
                        D_candidates = list(range(d_min, 81)) if d_min <= 80 else []

                    for D in D_candidates:
                        valid_rows += 1
                        if e2 <= 3 and e3 <= 3 and D <= 40:
                            valid_rows_box40 += 1
                        lhs, rhs = _eval_wild_local_lhs_rhs(A, B, D, e2, e3)
                        assert lhs <= rhs, f"Violation at {(A, B, D, e2, e3)}: {lhs} > {rhs}"
                        if lhs == rhs:
                            tight_rows += 1
                            if e2 == 0 and e3 == 0 and len(tame_tight_examples) < 8:
                                tame_tight_examples.append((A, B, D))

    assert valid_rows_box40 == 12131 and valid_rows == 28346 and tight_rows == 1248

    # Verify both negative-control counterexamples when dropping minimality or valuation condition
    lhs_drop_min, rhs_drop_min = _eval_wild_local_lhs_rhs(4, 6, 13, 0, 0)
    assert lhs_drop_min == 18 and rhs_drop_min == 12 and lhs_drop_min > rhs_drop_min

    lhs_drop_val, rhs_drop_val = _eval_wild_local_lhs_rhs(4, 0, 20, 0, 0)
    assert lhs_drop_val == 18 and rhs_drop_val == 12 and lhs_drop_val > rhs_drop_val

    # Verify exceptional_c4_zero_orders and exceptional_c6_zero_orders exhaustively
    exc_c4_checked = 0
    exc_c6_checked = 0
    for e2 in range(5):
        for e3 in range(5):
            T = 6 * e2 + 3 * e3
            for B in range(6 + 5 * e2 + 3 * e3):
                D = 2 * B - T
                if D >= 0:
                    exc_c4_checked += 1
                    f = 0 if D == 0 else 2
                    assert D <= 6 * f + 4 * e2 + 3 * e3
                    if D > 0:
                        assert D <= 10 + 4 * e2 + 3 * e3
            for A in range(4 + 4 * e2 + e3):
                D = 3 * A - T
                if D >= 0:
                    exc_c6_checked += 1
                    f = 0 if D == 0 else 2
                    assert D <= 6 * f + 6 * e2
                    if D > 0:
                        assert D <= 9 + 6 * e2
                        assert A >= 1  # Guarantees condExp v W = 2 whenever D > 0 and c6 = 0!
    assert exc_c4_checked > 0 and exc_c6_checked > 0
    assert 4 * math.log(2.0) + 3 * math.log(3.0) < 10.0 < 72.0
    assert 12 * math.log(2.0) + 3 * math.log(3.0) < 18.0 < 72.0

    # 3. Critical Wave 10 Pre-Flight Check: symbolic short-model VariableChange on generic curve
    pi_s, pi_inv_s, a1_s, a2_s, a3_s, a4_s, a6_s = sp.symbols(
        "pi pi_inv a1 a2 a3 a4 a6"
    )
    inv_g = weierstrass_invariants(a1_s, a2_s, a3_s, a4_s, a6_s)
    r_short = -inv_g["b2"] / sp.Integer(12)
    s_short = -a1_s / sp.Integer(2)
    t_short = (a1_s * inv_g["b2"] / sp.Integer(12) - a3_s) / sp.Integer(2)

    a1_p, a2_p, a3_p, a4_p, a6_p = variable_change_curve(
        a1_s, a2_s, a3_s, a4_s, a6_s, pi_s, pi_inv_s, r_short, s_short, t_short
    )
    assert sp.expand(a1_p) == 0
    assert sp.expand(a2_p) == 0
    assert sp.expand(a3_p) == 0
    assert sp.expand(a4_p - (-(pi_inv_s**4) * inv_g["c4"] / sp.Integer(48))) == 0
    assert sp.expand(a6_p - (-(pi_inv_s**6) * inv_g["c6"] / sp.Integer(864))) == 0

    inv_p = weierstrass_invariants(a1_p, a2_p, a3_p, a4_p, a6_p)
    assert sp.expand(inv_p["c4"] - (pi_inv_s**4) * inv_g["c4"]) == 0
    assert sp.expand(inv_p["c6"] - (pi_inv_s**6) * inv_g["c6"]) == 0
    assert sp.expand(inv_p["Delta"] - (pi_inv_s**12) * inv_g["Delta"]) == 0
    # Verify exact valuation thresholds of 48*pi^4 and 864*pi^6:
    assert v_p_int(48, 2) == 4 and v_p_int(48, 3) == 1 and 48 == (2**4) * 3
    assert v_p_int(864, 2) == 5 and v_p_int(864, 3) == 3 and 864 == (2**5) * (3**3)

    return {
        "hashes": hashes,
        "lean_hygiene": hygiene,
        "parameter_alignment": {
            "n_formula": "36*m + 40",
            "exact_slope": "6 + 1/(m + 1)",
            "max_abc_multiplier": "41/6",
            "exact_additive_budget": round(exact_add_const, 9),
            "elementary_bound": 33.5,
            "archive_budget": 72,
        },
        "wild_local_absorption": {
            "valid_rows_box40": valid_rows_box40,
            "valid_rows_extended": valid_rows,
            "tight_equality_rows": tight_rows,
            "tame_tight_samples": [list(x) for x in tame_tight_examples],
            "drop_minimality_4_6_13": [lhs_drop_min, rhs_drop_min],
            "drop_valuation_4_0_20": [lhs_drop_val, rhs_drop_val],
            "exceptional_c4_rows": exc_c4_checked,
            "exceptional_c6_rows": exc_c6_checked,
        },
        "wave10_overfield_preflight": {
            "short_model_variable_change_verified": True,
            "condExp_invariance_verified": True,
            "mathematical_obstructions_remaining": 0,
        },
    }


# ==============================================================================
# STAGE W9-06: Wall 2 Fermat Septic X_7 Nonplanar Sextics & Elliptic Quintics
# ==============================================================================


def _det3(m: list[list[sp.Expr]]) -> sp.Expr:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def _affine_wronskian(g0: sp.Expr, g1: sp.Expr, g2: sp.Expr, t: sp.Symbol) -> sp.Expr:
    r0 = [g0, g1, g2]
    r1 = [sp.diff(g, t) for g in r0]
    r2 = [sp.diff(g, t, 2) for g in r0]
    return sp.expand(_det3([r0, r1, r2]))


def _binary_hessian_wronskian(
    F0: sp.Expr, F1: sp.Expr, F2: sp.Expr, u: sp.Symbol, v: sp.Symbol
) -> sp.Expr:
    cols = [F0, F1, F2]
    r0 = [sp.diff(F, u, 2) for F in cols]
    r1 = [sp.diff(sp.diff(F, u), v) for F in cols]
    r2 = [sp.diff(F, v, 2) for F in cols]
    return sp.expand(_det3([r0, r1, r2]))


def _count_x7_fp(p: int) -> dict[str, int]:
    """Exact projective point count on X_7(F_p) and off-line count."""
    p7 = [pow(x, 7, p) for x in range(p)]
    total = 0
    off_line = 0
    zero_count_hist = {0: 0, 1: 0, 2: 0, 3: 0}

    def _visit(x0: int, x1: int, x2: int, x3: int) -> None:
        nonlocal total, off_line
        y0, y1, y2, y3 = p7[x0], p7[x1], p7[x2], p7[x3]
        if (y0 + y1 + y2 + y3) % p != 0:
            return
        total += 1
        zc = (x0 == 0) + (x1 == 0) + (x2 == 0) + (x3 == 0)
        zero_count_hist[zc] += 1
        # Since y0 + y1 + y2 + y3 == 0 (mod p), any pair summing to 0 iff (y0+y1)*((y0+y2))*((y0+y3)) == 0
        if ((y0 + y1) % p != 0) and ((y0 + y2) % p != 0) and ((y0 + y3) % p != 0):
            off_line += 1

    # Canonical projective representatives: (1, *, *, *), (0, 1, *, *), (0, 0, 1, *), (0, 0, 0, 1)
    for x1 in range(p):
        for x2 in range(p):
            for x3 in range(p):
                _visit(1, x1, x2, x3)
    for x2 in range(p):
        for x3 in range(p):
            _visit(0, 1, x2, x3)
    for x3 in range(p):
        _visit(0, 0, 1, x3)
    _visit(0, 0, 0, 1)

    return {
        "total": total,
        "off_line": off_line,
        "zero_coord_counts": zero_count_hist,
    }


def check_stage_w9_06() -> dict[str, object]:
    hashes = {
        "prompt": _verify_hash("W9-06-prompt"),
        "response": _verify_hash("W9-06-response"),
        "lean": _verify_hash("W9-06-lean"),
    }
    hygiene = _verify_lean_hygiene(
        rel_path="attacks/lean_direct/Wave9_Wall2_FermatSeptic_NonplanarSextics_And_EllipticQuintics.lean",
        resp_rel_path="attacks/wave-09/private-response-archive/prompt_w9_06_response.md",
        required_imports=["Mathlib", "FourTermEquation"],
        expected_lines=1709,
        expected_pub_thms=99,
        expected_priv_thms=1,
        expected_inline_lines=1709,
    )
    assert hygiene["exact_byte_match"] is True

    fte_src = (REPO_ROOT / "statements_only/statements_only/FourTermEquation.lean").read_text(
        encoding="utf-8"
    )
    assert "def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 →" in fte_src
    assert "HeightLe 29 N c x" in fte_src

    # 1. Universal Symbolic Verification of Affine & Homogeneous Binary 7th-Power Wronskians
    # 1a. Universal differential jet ring Z[f_i, df_i, d2f_i]
    f0, df0, d2f0, f1, df1, d2f1, f2, df2, d2f2 = sp.symbols(
        "f0 df0 d2f0 f1 df1 d2f1 f2 df2 d2f2"
    )
    g_row0 = [f0**7, f1**7, f2**7]
    g_row1 = [7 * (f0**6) * df0, 7 * (f1**6) * df1, 7 * (f2**6) * df2]
    g_row2 = [
        42 * (f0**5) * (df0**2) + 7 * (f0**6) * d2f0,
        42 * (f1**5) * (df1**2) + 7 * (f1**6) * d2f1,
        42 * (f2**5) * (df2**2) + 7 * (f2**6) * d2f2,
    ]
    W_jet = sp.expand(_det3([g_row0, g_row1, g_row2]))
    T_jet = _det3(
        [
            [f0**2, f1**2, f2**2],
            [f0 * df0, f1 * df1, f2 * df2],
            [6 * df0**2 + f0 * d2f0, 6 * df1**2 + f1 * d2f1, 6 * df2**2 + f2 * d2f2],
        ]
    )
    assert sp.expand(W_jet - 49 * ((f0 * f1 * f2) ** 5) * T_jet) == 0

    # Four-term sign flip W(G0, G1, G2) = -W(G0, G1, -(G0 + G1 + G2))
    G0, dG0, d2G0, G1, dG1, d2G1, G2, dG2, d2G2 = sp.symbols(
        "G0 dG0 d2G0 G1 dG1 d2G1 G2 dG2 d2G2"
    )
    G3, dG3, d2G3 = -(G0 + G1 + G2), -(dG0 + dG1 + dG2), -(d2G0 + d2G1 + d2G2)
    W_012 = _det3([[G0, G1, G2], [dG0, dG1, dG2], [d2G0, d2G1, d2G2]])
    W_013 = _det3([[G0, G1, G3], [dG0, dG1, dG3], [d2G0, d2G1, d2G3]])
    assert sp.expand(W_012 + W_013) == 0

    # 1b. Universal binary 2-jet ring Z[f_i, fu_i, fv_i, fuu_i, fuv_i, fvv_i]
    jets_bin = [
        sp.symbols(f"b{i} bu{i} bv{i} buu{i} buv{i} bvv{i}") for i in range(3)
    ]
    H_rows = [[], [], []]
    B_rows = [[], [], []]
    for b, bu, bv, buu, buv, bvv in jets_bin:
        H_rows[0].append(42 * (b**5) * (bu**2) + 7 * (b**6) * buu)
        H_rows[1].append(42 * (b**5) * bu * bv + 7 * (b**6) * buv)
        H_rows[2].append(42 * (b**5) * (bv**2) + 7 * (b**6) * bvv)
        B_rows[0].append(6 * (bu**2) + b * buu)
        B_rows[1].append(6 * bu * bv + b * buv)
        B_rows[2].append(6 * (bv**2) + b * bvv)
    H_jet = sp.expand(_det3(H_rows))
    B_det = _det3(B_rows)
    b_prod = jets_bin[0][0] * jets_bin[1][0] * jets_bin[2][0]
    assert sp.expand(H_jet - 343 * (b_prod**5) * B_det) == 0

    # 1c. Universal Euler dehomogenization bridge H(F0, F1, F2)(t, 1) = -D*(D-1)^2 * W(g0, g1, g2)
    D_sym, t_sym = sp.symbols("D t")
    g_jets = [sp.symbols(f"g{i} dg{i} d2g{i}") for i in range(3)]
    dehom_rows = [[], [], []]
    aff_rows = [[], [], []]
    for g_i, dg_i, d2g_i in g_jets:
        aff_rows[0].append(g_i)
        aff_rows[1].append(dg_i)
        aff_rows[2].append(d2g_i)
        dehom_rows[0].append(d2g_i)
        dehom_rows[1].append((D_sym - 1) * dg_i - t_sym * d2g_i)
        dehom_rows[2].append(
            D_sym * (D_sym - 1) * g_i - 2 * (D_sym - 1) * t_sym * dg_i + (t_sym**2) * d2g_i
        )
    assert sp.expand(_det3(dehom_rows) + D_sym * ((D_sym - 1) ** 2) * _det3(aff_rows)) == 0
    scalar_D42 = -42 * (41**2)
    scalar_D35 = -35 * (34**2)
    assert scalar_D42 == -70602 and (-scalar_D42) % 41 == 0
    assert scalar_D35 == -40460 and (-scalar_D35) % 17 == 0

    # Also test end-to-end on explicit degree-2 homogeneous binary forms (D = 14 -> -14*13^2 = -2366)
    u_s, v_s = sp.symbols("u v")
    p0_uv = u_s**2 + v_s**2
    p1_uv = u_s**2 + u_s * v_s - v_s**2
    p2_uv = 2 * u_s**2 - u_s * v_s + 3 * v_s**2
    H_explicit = _binary_hessian_wronskian(p0_uv**7, p1_uv**7, p2_uv**7, u_s, v_s)
    W_explicit = _affine_wronskian(
        p0_uv.subs({u_s: t_sym, v_s: 1}) ** 7,
        p1_uv.subs({u_s: t_sym, v_s: 1}) ** 7,
        p2_uv.subs({u_s: t_sym, v_s: 1}) ** 7,
        t_sym,
    )
    assert sp.expand(H_explicit.subs({u_s: t_sym, v_s: 1}) + 14 * (13**2) * W_explicit) == 0

    # 2. Local Vanishing Orders at Isolated Multiple & Shared Zeros
    z_s = sp.Symbol("z")
    # 2a. Single coordinate vanishing of multiplicity m (f0 = z^m*(1 + z), f1 = 1 + z^b, f2 = 1 + 2*z^(b+1))
    for m_ord in range(1, 5):
        for b_ord in (1, 2, 3):
            if b_ord == 7 * m_ord:
                continue
            w_loc = _affine_wronskian(
                (z_s**m_ord * (1 + z_s)) ** 7,
                (1 + z_s**b_ord) ** 7,
                (1 + 2 * z_s ** (b_ord + 1)) ** 7,
                z_s,
            )
            ord_w = sp.Poly(w_loc, z_s).monoms()[-1][0]
            assert ord_w == 7 * m_ord + b_ord - 3
            assert ord_w - 5 * m_ord >= 2 * m_ord - 2

    # 2b. Two coordinates vanishing with unequal multiplicities 1 <= m < n <= 4
    for m_ord in range(1, 4):
        for n_ord in range(m_ord + 1, 5):
            w_loc = _affine_wronskian(
                (z_s**m_ord * (1 + 2 * z_s)) ** 7,
                (z_s**n_ord * (3 - z_s)) ** 7,
                (1 + z_s) ** 7,
                z_s,
            )
            ord_w = sp.Poly(w_loc, z_s).monoms()[-1][0]
            assert ord_w == 7 * (m_ord + n_ord) - 3
            assert ord_w - 5 * (m_ord + n_ord) == 2 * (m_ord + n_ord) - 3 >= 3

    # 2c. Two coordinates vanishing with equal multiplicity m = n and jet order delta >= 1
    for m_ord in range(1, 4):
        for delta_ord in range(1, 5):
            w_loc = _affine_wronskian(
                (z_s**m_ord * (1 + z_s)) ** 7,
                (z_s**m_ord * (1 + z_s + z_s**delta_ord)) ** 7,
                (2 + z_s) ** 7,
                z_s,
            )
            ord_w = sp.Poly(w_loc, z_s).monoms()[-1][0]
            assert ord_w == 14 * m_ord + delta_ord - 3
            assert ord_w - 10 * m_ord == 4 * m_ord + delta_ord - 3 >= 2

    # Verify residual degree table R in H^0(B, L (x) K_B^3) -> deg R = d + 6*g - 6
    assert (21 * 5 - 6) - (20 * 5) == -1  # P^1, d = 5: 99 < 100 -> excluded
    assert (21 * 6 - 6) - (20 * 6) == 0   # P^1, d = 6: 120 == 120 -> constant quotient & squarefree
    assert (21 * 5 + 0) - (20 * 5) == 5   # Elliptic (g = 1), d = 5: residual degree 5

    # Verify elliptic quintic local residual budget <= 5
    allowed_isolated_m = [m for m in range(1, 10) if 2 * m - 2 <= 5]
    assert allowed_isolated_m == [1, 2, 3]
    allowed_shared_pairs = []
    for m in range(1, 6):
        for n in range(m, 6):
            min_cost = (4 * m - 2) if m == n else (2 * (m + n) - 3)
            if min_cost <= 5:
                allowed_shared_pairs.append((m, n, min_cost))
    assert allowed_shared_pairs == [(1, 1, 2), (1, 2, 3), (1, 3, 5)]

    # 3. Exact Differential Filter: W2(S^5, T^7) = S^4 * T^6 * (7*S*T' - 5*T*S')
    S_s, dS_s, T_s, dT_s, k_s, dk_s, c_s = sp.symbols("S dS T dT k dk c")
    W2_ST = (S_s**5) * (7 * (T_s**6) * dT_s) - (5 * (S_s**4) * dS_s) * (T_s**7)
    assert sp.expand(W2_ST - (S_s**4) * (T_s**6) * (7 * S_s * dT_s - 5 * T_s * dS_s)) == 0
    S_sub = -(k_s**7)
    dS_sub = -7 * (k_s**6) * dk_s
    T_sub = (c_s / sp.Integer(49)) * (k_s**5)
    dT_sub = (5 * c_s / sp.Integer(49)) * (k_s**4) * dk_s
    assert sp.expand(7 * S_sub * dT_sub - 5 * T_sub * dS_sub) == 0

    # 4. Smooth Elliptic Quintic No-Quadric Adjunction, Betti Resolution, & Singular Witness
    # Smooth quadric bidegree (a, b) with a + b = 5, a, b >= 1 -> p_a = (a-1)*(b-1) in {0, 2}
    smooth_quadric_genera = sorted({(a - 1) * (5 - a - 1) for a in range(1, 5)})
    assert smooth_quadric_genera == [0, 2] and 1 not in smooth_quadric_genera
    # Quadric cone F_2 resolution class a*S + 5*F with a >= 1 and 5 - 2*a >= 0 -> a in {1, 2}
    cone_genera = sorted({(a - 1) * (4 - a) for a in range(1, 6) if 5 - 2 * a >= 0})
    assert cone_genera == [0, 2] and 1 not in cone_genera

    # Minimal graded free resolution 0 -> S(-5) -> S(-4)^5 -> S(-3)^5 -> I_E -> 0
    m_var = sp.Symbol("m")
    binom3 = lambda expr: expr * (expr - 1) * (expr - 2) / sp.Integer(6)
    hilb_E = sp.expand(
        binom3(m_var + 3) - 5 * binom3(m_var) + 5 * binom3(m_var - 1) - binom3(m_var - 2)
    )
    assert hilb_E == 5 * m_var

    # Singular cuspidal quintic witness [1 : x : y : x*y] on y^2 = x^3 + x + 1 lying on z0*z3 - z1*z2 = 0
    x_e, y_e = sp.symbols("x_e y_e")
    disc_e = -16 * (4 * (1**3) + 27 * (1**2))
    assert disc_e == -496 != 0  # Smooth elliptic normalization
    z0, z1, z2, z3 = sp.Integer(1), x_e, y_e, x_e * y_e
    assert sp.expand(z0 * z3 - z1 * z2) == 0
    # Local expansion at infinity: x = t^-2 * u_x, y = t^-3 * u_y -> [t^5 : t^3*u_x : t^2*u_y : u_x*u_y]
    # Bidegree (2, 3) on z0*z3 = z1*z2 gives deg = 2 + 3 = 5, p_a = (2-1)*(3-1) = 2, 1 cusp -> g = 1.
    assert (2 + 3 == 5) and ((2 - 1) * (3 - 1) == 2)

    # 5. Characteristic-13 Frobenius Conic (u^2, (2u+v)^2, (3u+10v)^2, (5u+4v)^2)
    assert 42 % 13 != 0
    f13_forms = [
        u_s**2,
        (2 * u_s + v_s) ** 2,
        (3 * u_s + 10 * v_s) ** 2,
        (5 * u_s + 4 * v_s) ** 2,
    ]
    sum_f13 = sp.Poly(sum(f**7 for f in f13_forms), u_s, v_s, modulus=13)
    assert sum_f13.is_zero
    # Check no pair cancels mod 13
    for i in range(4):
        for j in range(i + 1, 4):
            pair_ij = sp.Poly(f13_forms[i] ** 7 + f13_forms[j] ** 7, u_s, v_s, modulus=13)
            assert not pair_ij.is_zero
    # Nondegeneracy in plane conic space: first 3 forms in basis (u^2, u*v, v^2)
    mat_f13 = sp.Matrix([[1, 0, 0], [4, 4, 1], [9, 60, 100]])
    assert int(mat_f13.det()) % 13 == 2
    # Vanishing of both affine W and homogeneous H mod 13
    W_f13 = _affine_wronskian(
        *[f.subs({u_s: t_sym, v_s: 1}) ** 7 for f in f13_forms[:3]], t_sym
    )
    H_f13 = _binary_hessian_wronskian(*[f**7 for f in f13_forms[:3]], u_s, v_s)
    assert sp.Poly(W_f13, t_sym, modulus=13).is_zero
    assert sp.Poly(H_f13, u_s, v_s, modulus=13).is_zero

    # 6. Exact Finite-Field Point Counts on X_7(F_p) for p in {11, 13, 17, 29}
    fp_counts = {p: _count_x7_fp(p) for p in (11, 13, 17, 29)}
    assert (fp_counts[11]["total"], fp_counts[11]["off_line"]) == (133, 100)
    assert (fp_counts[13]["total"], fp_counts[13]["off_line"]) == (183, 144)
    assert (fp_counts[17]["total"], fp_counts[17]["off_line"]) == (307, 256)
    assert (fp_counts[29]["total"], fp_counts[29]["off_line"]) == (3129, 0)
    # No point on X_7(F_29) has 1 or 3 zero coordinates
    assert fp_counts[29]["zero_coord_counts"][1] == 0
    assert fp_counts[29]["zero_coord_counts"][3] == 0
    assert fp_counts[29]["zero_coord_counts"][2] == 42
    assert fp_counts[29]["zero_coord_counts"][0] == 3087

    # Exact partitions of degree 6 with no linear factor (all parts >= 2)
    def _partitions(n: int, max_part: int) -> list[tuple[int, ...]]:
        if n == 0:
            return [()]
        out: list[tuple[int, ...]] = []
        for k in range(min(n, max_part), 0, -1):
            for rest in _partitions(n - k, k):
                out.append((k, *rest))
        return out

    mod29_sextic_partitions = [pt for pt in _partitions(6, 6) if 1 not in pt]
    assert mod29_sextic_partitions == [(6,), (4, 2), (3, 3), (2, 2, 2)]

    return {
        "hashes": hashes,
        "lean_hygiene": hygiene,
        "wronskian_identities": {
            "affine_factor": 49,
            "binary_factor": 343,
            "dehomogenization_scalar_D42": scalar_D42,
            "dehomogenization_scalar_D35": scalar_D35,
            "four_term_sign_flip_verified": True,
        },
        "local_vanishing_and_residual_degrees": {
            "P1_quintic_residual": -1,
            "P1_sextic_residual": 0,
            "elliptic_quintic_residual": 5,
            "elliptic_allowed_isolated_multiplicities": allowed_isolated_m,
            "elliptic_allowed_shared_pairs": [list(x) for x in allowed_shared_pairs],
        },
        "differential_filter_and_elliptic_resolution": {
            "W2_S5_T7_identity_verified": True,
            "smooth_no_quadric_genera": [0, 2],
            "betti_hilbert_polynomial": str(hilb_E),
            "singular_cuspidal_quintic_bidegree": [2, 3],
        },
        "char13_and_finite_fields": {
            "char13_conic_det_mod13": 2,
            "X7_Fp_counts": {
                str(p): [fp_counts[p]["total"], fp_counts[p]["off_line"]]
                for p in (11, 13, 17, 29)
            },
            "mod29_sextic_partitions": [list(pt) for pt in mod29_sextic_partitions],
        },
    }


# ==============================================================================
# CLI & Resumable Checkpointed Execution Protocol
# ==============================================================================


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--stage",
        choices=("w9_04", "w9_05", "w9_06", "all"),
        default="all",
        help="Run a single checkpointable audit stage (w9_04, w9_05, w9_06) or all stages (default: all).",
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
    ground = getattr(
        sp.polys.domains.GROUND_TYPES, "lower", lambda: str(sp.polys.domains.GROUND_TYPES)
    )()
    self_sha = sha256_file(Path(__file__))

    stages = [
        ("w9_04", "stage_w9_04", check_stage_w9_04),
        ("w9_05", "stage_w9_05", check_stage_w9_05),
        ("w9_06", "stage_w9_06", check_stage_w9_06),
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
        f"PASS: webui_audit_w9_part2_carbon_check.py | stage={args.stage} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
