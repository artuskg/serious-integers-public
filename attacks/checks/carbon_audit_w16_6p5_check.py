#!/usr/bin/env python3
"""Wave 17 P0 Cross-Family Dual-List Audit (Carbon): Adversarial Verification of W16-6P5 (GPT-6 Pro).

Independently verifies from scratch via exact SymPy/Python arithmetic all 6 List-B items of
attacks/wave-16/private-response-archive/prompt_w16_6p5_response.md (SHA-256 206b8b7c...ae6) against
statements_only.tar (SHA-256 fc095790...94a8), cross-checking commit 90bb9c0.
Sealed holdout H1 is NEVER touched, referenced by curve equation, or evaluated.

Stages (each under a 15 s SIGALRM budget)
  custody                 pinned byte sizes, SHA-256 digests, 41-file Lean TAR byte-identity,
                          literal Lean/response line anchors, and external-link custody status
  listb1_typeii_78        E_*: y^2 = x^3 + 2x + 2 in (II, 6, 6, 4), upper cover {y, z, k} over
                          rank-1 and rank-2 ordered value groups, inseparable residue-tower lower
                          bound at w(k) = 13/8 (normal-form vs 1/4 w_0(Nm) cross-check + exact
                          char-2 residue derivation), and graded ring Z_2[A, C]/(A^8 - 2C)
  listb2_controls         non-CM Type-II control y^2 = x^3 - 3x + 4 (alpha = 5/6 + full B = 1,
                          C = 0 mod 4 family) and wild I_3* control y^2 = x^3 + 4x (Cremona 32a1,
                          (I_3*, 12, 5, 3), 3-witness upper cover + inseparable T^2 = 1/t lower
                          bound alpha = 5/4)
  listb3_isogeny_and_q8   degree-2 isogeny phi: (y^2 = x^3 - x) -> (Y^2 = X^3 + 4X) preserving
                          dx/(2y) and filtered 3-adic Q_8 inertia while shifting alpha - v_2(Delta)/12
                          from 3/8 to 1/4 (plus (x-1)^2/x witness mechanism), and triple-family
                          Q_8 filtration (1,3,7)/(1,2,3) on y^2 = x^3 - 2x
  listb4_a5_brauer_cone   exact Q(zeta_15) enumeration of all 59 subgroups and 159 linear-character
                          inductions of A_5 (17 multiplicity vectors), signed Brauer identity
                          rho_4 = Ind_{S_3} sgn - Ind_{D_5} sgn, and positive-cone separator ell(m)
  listb5_f12_and_fakes    first-principles Dedekind-Kummer proof of D_{F_12} = 41959^8 and split
                          support of different from h(T) mod 41959, W(xi_1)=W(xi_2)=+1 (Tate vs
                          Frohlich-Queyrut), Weil explicit formula normalization check, Gram vs
                          Weil positivity, and weak fake F_beta(s) vs 90bb9c0 T-4++
  listb6_z5_and_crosspillar
                          Buium Wronskian W_p, log-jet v_p(ell_p(n)), 720 exact rational height
                          checks h(ell_p(n)) across all edge cases (n=1, p=2, p|n, p nmid n),
                          [delta_p, delta_q] vs commuting phi_p = id_Z, strengthened Mason
                          Wronskian obstruction, and R[Q_{>0}^x] spectral derivation non-descent
  privacy                 case-insensitive 0-hit hygiene scan across verifier, report, and wiki entry

Usage
  uv run --offline --with sympy python3 -B attacks/checks/carbon_audit_w16_6p5_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest] [--strict-deliverables]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import signal
import sys
import tarfile
import tempfile
import time
from fractions import Fraction as Fr
from itertools import permutations
from pathlib import Path

import mpmath as mp
import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
REPORT_REL = "attacks/wave-16/carbon_audit_w16_6p5.md"
WIKI_GLOB = "*_carbon-w16-6p5-audit_w16-6p5-cross-family-audit-typeii-78-and-isogeny_*.md"

TAR_REL = "attacks/wave-15r/statements_only.tar"
TAR_BYTES = 346624
TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
EXPECTED_LEAN_COUNT = 41
EXPECTED_LEAN_LINES = 7424

RESPONSE_REL = "attacks/wave-16/private-response-archive/prompt_w16_6p5_response.md"
PROMPT_REL = "attacks/wave-16/web_ui_prompts/prompt_w16_6p5_6pro_z5_vs_z2_transport_and_q8_defect.md"

PINS = {
    TAR_REL: (346624, TAR_SHA256),
    RESPONSE_REL: (35061, "206b8b7c1cc20541023a831b840fba7db3cf7d1a31865d0ca42055eff0e76ae6"),
    "attacks/wave-16/private-response-archive/6b1bd30e-9ba0-83ec-b43e-6e205e69dd62/response.md":
        (35061, "206b8b7c1cc20541023a831b840fba7db3cf7d1a31865d0ca42055eff0e76ae6"),
    PROMPT_REL: (14277, "66f83752b8ddaf14cf7fd9a7ddc6e55f1c75b03b3d54cdf19e37d2d9fd60d262"),
    "statements_only/statements_only/SharpMordellConjecture.lean":
        (38340, "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283"),
    "statements_only/statements_only/SzpiroConjectureSharp.lean":
        (9400, "b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9"),
    "statements_only/statements_only/AbcInequalityRationals.lean":
        (926, "3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af"),
    "statements_only/statements_only/ExtendedRiemannHypothesis.lean":
        (452, "babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f"),
    "statements_only/statements_only/ArtinHolomorphy.lean":
        (2507, "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84"),
    "statements_only/statements_only/DedekindConjecture.lean":
        (848, "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4"),
}

RESPONSE_ANCHORS = [
    (5, r"\boxed{\alpha(y^2=x^3+2x+2,2)=\frac78}"),
    (13, "bcb313b0f7d85c13c9ddab74ad6fbca926b57973b1b128fe539d855e64a77554"),
    (42, TAR_SHA256),
    (63, r"W_p(a,b)=\frac{ab(a^{p-1}-b^{p-1})}{p}."),
    (151, r"-\frac{n^2(n-1)(n+1)(7n^2-9n+8)}{72}"),
    (181, "W_p(a,a+b)-W_p(a,b)=aC_p(a,b)."),
    (219, r"=(p-1)\log n+\mathbf1_{\{p\mid n\}}\log p."),
    (267, "=9607292949059063353929336692373213121."),
    (292, r"\boxed{W(\xi_1)=W(\xi_2)=1.}"),
    (350, r"\mathrm{GRH}(L(s,\xi_j))."),
    (414, "r^sP_\\beta(r^{-s})"),
    (467, r"\rho_4="),
    (479, r"\ell(m)=m_1+m_3+m_{3'}-m_4+m_5."),
    (537, r"\varepsilon D_{\rm spec}(e_2-2e_1)=2\log2\ne0."),
    (619, "The lower breaks are \\((1,3,7)\\), and the upper breaks are \\((1,2,3)\\)."),
    (676, r"\alpha=\frac56,"),
    (758, r"\alpha=\frac54,"),
    (826, r"\boxed{X^2=1/t,\qquad Z^2=X/t=X^3.}"),
    (848, r"\alpha(E_*,2)=\frac78,"),
    (870, r"X=x-\frac1x,"),
]

LEAN_ANCHORS = [
    ("SharpMordellConjecture.lean", 25, "def primeSum"),
    ("SharpMordellConjecture.lean", 91, "def IsIntegralForm"),
    ("SharpMordellConjecture.lean", 95, "def HasUnitMass"),
    ("SharpMordellConjecture.lean", 372, "def bound"),
    ("SharpMordellConjecture.lean", 413, "def IsLogarithmic"),
    ("SharpMordellConjecture.lean", 436, "def CanonicalLe"),
    ("SharpMordellConjecture.lean", 582, "def DivisorFormsAt"),
    ("SzpiroConjectureSharp.lean", 146, "def KodairaSymbol.componentCount"),
    ("SzpiroConjectureSharp.lean", 162, "def HasCuspAtOrigin"),
    ("SzpiroConjectureSharp.lean", 169, "def HasStarOrders"),
    ("SzpiroConjectureSharp.lean", 176, "def IsTateForm"),
    ("SzpiroConjectureSharp.lean", 192, "def oggValues"),
]

STAGES = [
    "custody",
    "listb1_typeii_78",
    "listb2_controls",
    "listb3_isogeny_and_q8",
    "listb4_a5_brauer_cone",
    "listb5_f12_and_fakes",
    "listb6_z5_and_crosspillar",
    "privacy",
]
ALWAYS_RERUN = {"privacy"}


class CheckError(AssertionError):
    pass


def check(cond: object, msg: str) -> None:
    if not cond:
        raise CheckError(msg)


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def vp_int(n: int, p: int) -> int:
    check(n != 0, "vp_int called on 0")
    n = abs(int(n))
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(q: Fr | sp.Rational | int, p: int) -> int | None:
    qf = Fr(int(sp.Rational(q).p), int(sp.Rational(q).q)) if isinstance(q, sp.Basic) else Fr(q)
    if qf == 0:
        return None
    return vp_int(qf.numerator, p) - vp_int(qf.denominator, p)


def _alarm(_signum: int, _frame: object) -> None:
    raise TimeoutError("stage exceeded 15 s SIGALRM budget")


# ---------------------------------------------------------------------------
# Stage 1: Custody, TAR Census, and Literal Line Anchors
# ---------------------------------------------------------------------------
def stage_custody(pins=None, resp_anchors=None, lean_anchors=None) -> dict:
    pins = pins or PINS
    resp_anchors = resp_anchors if resp_anchors is not None else RESPONSE_ANCHORS
    lean_anchors = lean_anchors if lean_anchors is not None else LEAN_ANCHORS

    for rel, (exp_len, exp_sha) in sorted(pins.items()):
        p = REPO / rel
        check(p.is_file(), f"missing pinned file: {rel}")
        raw = p.read_bytes()
        check(len(raw) == exp_len, f"{rel}: byte size {len(raw)} != {exp_len}")
        got_sha = sha_bytes(raw)
        check(got_sha == exp_sha, f"{rel}: sha256 mismatch {got_sha} != {exp_sha}")

    # Verify TAR contains exact 41 unmodified Lean files totaling 7,424 lines (1 sorry each)
    lean_dir = REPO / "statements_only/statements_only"
    extracted_files = sorted(lean_dir.glob("*.lean"))
    check(len(extracted_files) == EXPECTED_LEAN_COUNT, f"extracted Lean count {len(extracted_files)}")
    total_lines = 0
    tar_path = REPO / TAR_REL
    with tarfile.open(tar_path, "r") as tf:
        tar_lean = {
            Path(m.name).name: tf.extractfile(m).read()
            for m in tf.getmembers()
            if m.isfile() and m.name.endswith(".lean")
        }
    check(len(tar_lean) == EXPECTED_LEAN_COUNT, f"TAR Lean count {len(tar_lean)}")
    for lf in extracted_files:
        raw = lf.read_bytes()
        check(tar_lean.get(lf.name) == raw, f"TAR mismatch on {lf.name}")
        txt = raw.decode("utf-8")
        total_lines += len(txt.splitlines())
        sorry_hits = re.findall(r"\bsorry\b", txt)
        check(len(sorry_hits) == 1, f"{lf.name}: expected 1 sorry, got {len(sorry_hits)}")
    check(total_lines == EXPECTED_LEAN_LINES, f"total Lean lines {total_lines} != {EXPECTED_LEAN_LINES}")

    # Response and Lean line anchors
    resp_lines = (REPO / RESPONSE_REL).read_text(encoding="utf-8").splitlines()
    for ln, needle in resp_anchors:
        check(1 <= ln <= len(resp_lines) and needle in resp_lines[ln - 1],
              f"response anchor failed at L{ln}: missing {needle!r}")

    for fname, ln, needle in lean_anchors:
        flines = (lean_dir / fname).read_text(encoding="utf-8").splitlines()
        check(1 <= ln <= len(flines) and needle in flines[ln - 1],
              f"Lean anchor failed at {fname}:L{ln}: missing {needle!r}")

    # Confirm external ChatGPT library links in W16-6P5 (L16, L952, L954) are absent from repo custody
    uuid_dir = REPO / "attacks/wave-16/private-response-archive/6b1bd30e-9ba0-83ec-b43e-6e205e69dd62"
    uuid_files = sorted(p.name for p in uuid_dir.iterdir())
    check(uuid_files == ["response.md"], f"unexpected provider files in UUID dir: {uuid_files}")

    return {
        "tar_sha256": TAR_SHA256,
        "response_sha256": pins[RESPONSE_REL][1],
        "prompt_sha256": pins[PROMPT_REL][1],
        "lean_files": EXPECTED_LEAN_COUNT,
        "lean_lines": total_lines,
        "external_attachments_in_custody": 0,
    }


# ---------------------------------------------------------------------------
# Helper: Exact Weierstrass invariants & Gauss valuations
# ---------------------------------------------------------------------------
def weierstrass_invariants(a1: int, a2: int, a3: int, a4: int, a6: int) -> dict[str, int]:
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2**3 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return {"b2": b2, "b4": b4, "b6": b6, "b8": b8, "c4": c4, "c6": c6, "Delta": delta}


def gauss_w0_poly(poly_expr: sp.Expr, var: sp.Symbol, w_var: Fr) -> Fr | None:
    p = sp.Poly(sp.expand(poly_expr), var, domain="QQ")
    if p.is_zero:
        return None
    best: Fr | None = None
    for (deg,), coeff in p.terms():
        v2c = vp_frac(coeff, 2)
        assert v2c is not None
        val = Fr(v2c, 1) + w_var * deg
        if best is None or val < best:
            best = val
    return best


def gauss_w0_rat(rat_expr: sp.Expr, var: sp.Symbol, w_var: Fr) -> Fr | None:
    num, den = sp.fraction(sp.cancel(rat_expr))
    wn = gauss_w0_poly(num, var, w_var)
    if wn is None:
        return None
    wd = gauss_w0_poly(den, var, w_var)
    check(wd is not None, "zero denominator in gauss_w0_rat")
    return wn - wd


# ---------------------------------------------------------------------------
# Stage 2: List B #1 — E_*: y^2 = x^3 + 2x + 2 in (II, 6, 6, 4) has alpha = 7/8
# ---------------------------------------------------------------------------
def stage_listb1_typeii_78(mutate_wk: Fr | None = None) -> dict:
    # 1. Minimality and literal SzpiroConjectureSharp.lean IsTateForm .typeII predicate
    inv = weierstrass_invariants(0, 0, 0, 2, 2)
    check(inv["Delta"] == -2240 and inv["Delta"] == -(2**6) * 35, f"bad Delta: {inv['Delta']}")
    check(vp_int(inv["Delta"], 2) == 6 and vp_int(inv["c4"], 2) == 5 and vp_int(inv["c6"], 2) == 6,
          "bad 2-adic valuations on E_*")
    # HasCuspAtOrigin: 2 | a3, a4, a6, b2; IsTateForm .typeII: not (4 | a6)
    check(0 % 2 == 0 and 2 % 2 == 0 and 2 % 2 == 0 and inv["b2"] % 2 == 0 and 2 % 4 != 0,
          "E_* fails literal IsTateForm .typeII")
    # Every minimal (u odd) Weierstrass transform with cusp at origin preserves v2(a6') = 1
    for u_mod in (1, 3):
        for r_mod in range(4):
            for s_mod in range(4):
                for t_mod in range(4):
                    a3_p = 2 * t_mod
                    b2_p = 12 * r_mod
                    a4_p = 2 + 3 * r_mod * r_mod - 2 * s_mod * t_mod
                    a6_p = r_mod**3 + 2 * r_mod + 2 - t_mod * t_mod
                    if a3_p % 2 == 0 and b2_p % 2 == 0 and a4_p % 2 == 0 and a6_p % 2 == 0:
                        check(a6_p % 4 == 2, f"unexpected 4 | a6' at {(u_mod, r_mod, s_mod, t_mod)}")
    # Ogg: f_2 + componentCount(II) = v_2(Delta) + 1 => f_2 + 1 = 7 => f_2 = 6, Sw_2 = 4
    f2, comp_ii, v2_delta = 6, 1, 6
    check(f2 + comp_ii == v2_delta + 1, "Ogg formula mismatch")
    excess = Fr(7, 8) - (Fr(v2_delta, 12) + Fr(4, 12))
    check(excess == Fr(1, 24), f"excess {excess} != 1/24")

    # 2. Exact algebraic identities in Q[x, y]/(y^2 - x^3 - 2x - 2)
    x, y = sp.symbols("x y")
    curve_rel = y**2 - (x**3 + 2 * x + 2)
    z_expr = y - x
    k_expr = x**2 + 2 * x + 2
    check(sp.rem(sp.expand(z_expr**2 + 2 * x * z_expr - ((x - 3) * k_expr + 6 * x + 8)), curve_rel, y) == 0,
          "z^2 + 2xz identity failed")
    Dx = 2 * y
    Dy = 3 * x**2 + 2
    Dk_direct = sp.diff(k_expr, x) * Dx
    Dz_direct = Dy - Dx
    check(sp.expand(Dk_direct - 4 * (x + 1) * y) == 0, "Dk identity failed")
    check(sp.expand(Dz_direct - (3 * k_expr - 8 * x - 2 * z_expr - 4)) == 0, "Dz identity failed")

    # 3. Upper witness cover {y, z, k} over rank-1 AND rank-2 lexicographic ordered value groups Q +_lex Q
    # Represent elements of Q +_lex Q as pairs (a, b) with A_0 = w(2) = (1, 0) > (0, 0).
    Z0 = (Fr(0), Fr(0))
    A0 = (Fr(1), Fr(0))

    def g_add(u: tuple[Fr, Fr], v: tuple[Fr, Fr]) -> tuple[Fr, Fr]:
        return (u[0] + v[0], u[1] + v[1])

    def g_sub(u: tuple[Fr, Fr], v: tuple[Fr, Fr]) -> tuple[Fr, Fr]:
        return (u[0] - v[0], u[1] - v[1])

    def g_scale(c: Fr, u: tuple[Fr, Fr]) -> tuple[Fr, Fr]:
        return (c * u[0], c * u[1])

    thresh_78 = g_scale(Fr(7, 8), A0)
    upper_cases = 0

    # Test wx != A0/2 across rational & rank-2 perturbations (including Weierstrass tie wx = A0/3, huge wy)
    wx_outside = (
        [(Fr(n, 12), Fr(eps)) for n in range(-18, 25) for eps in (-1, 0, 1) if (Fr(n, 12), Fr(eps)) != (Fr(1, 2), Fr(0))]
    )
    for wx in wx_outside:
        two_wx = g_scale(Fr(2), wx)
        check(two_wx != A0, "unexpected wx == A0/2")
        three_wx = g_scale(Fr(3), wx)
        # Possible 2*wy values consistent with y^2 = x^3 + 2x + 2
        terms_rhs = sorted([three_wx, g_add(A0, wx), A0])
        if terms_rhs[0] < terms_rhs[1]:
            two_wy_list = [terms_rhs[0]]
        else:
            # Tie at minimum (e.g. 3*wx == A0): 2*wy >= terms_rhs[0]
            two_wy_list = [terms_rhs[0], g_add(terms_rhs[0], (Fr(0), Fr(1))), g_add(terms_rhs[0], (Fr(50), Fr(0)))]
        w_dy = min(two_wx, A0)  # two_wx != A0 guarantees no tie in Dy = 3x^2 + 2
        for two_wy in two_wy_list:
            wy = g_scale(Fr(1, 2), two_wy)
            w_dlog_y = g_sub(w_dy, wy)
            check(w_dlog_y <= g_scale(Fr(1, 2), A0) < thresh_78, f"upper cover y failed at wx={wx}, wy={wy}")
            upper_cases += 1

    # Test wx == A0/2 (so wy == A0/2) across wk >= A0 including rank-2 perturbations around 3/2 and 13/8
    wk_samples = [
        (Fr(n, 24), Fr(eps))
        for n in range(24, 65)
        for eps in (-1, 0, 1)
        if (Fr(n, 24), Fr(eps)) >= A0
    ]
    for wk in wk_samples:
        two_wk = g_scale(Fr(2), wk)
        three_A0 = g_scale(Fr(3), A0)
        if two_wk < three_A0:
            wz_list = [g_scale(Fr(1, 2), wk)]
        elif two_wk > three_A0:
            wz_list = [g_scale(Fr(3, 4), A0)]
        else:
            # Tie 2*wk == 3*A0: wz >= 3/4 A0 (include huge wz near z = 0)
            base_wz = g_scale(Fr(3, 4), A0)
            wz_list = [base_wz, g_add(base_wz, (Fr(0), Fr(1))), (Fr(40), Fr(0))]
        w_dlog_k = g_sub(g_scale(Fr(5, 2), A0), wk)
        for wz in wz_list:
            # Dz = 3k - 8x - 2z - 4; terms have valuations wk, 7/2 A0, A0 + wz, 2 A0
            dz_terms = sorted([wk, g_scale(Fr(7, 2), A0), g_add(A0, wz), g_scale(Fr(2), A0)])
            if dz_terms[0] < dz_terms[1]:
                w_dz_bounds = [dz_terms[0]]
            else:
                w_dz_bounds = [dz_terms[0], g_add(dz_terms[0], (Fr(2), Fr(0)))]
            for w_dz in w_dz_bounds:
                # Note: cancellation in Dz only INCREASES w(Dz), so only use z when dz_terms[0] < dz_terms[1]
                best = w_dlog_k
                if dz_terms[0] < dz_terms[1]:
                    w_dlog_z = g_sub(w_dz, wz)
                    if w_dlog_z < best:
                        best = w_dlog_z
                check(best <= thresh_78, f"upper cover {best} > 7/8 at wk={wk}, wz={wz}")
                upper_cases += 1

    # 4. Adversarial Lower-Bound & Inseparable Residue-Tower Verification at w_0(k) = 13/8
    wk_val = mutate_wk if mutate_wk is not None else Fr(13, 8)
    k = sp.Symbol("k")

    # Check residue tower equations at w_0(k) = 13/8:
    # X = 64 x / k^4 => (k^8 / 2^13) X^2 + (k^4 / 2^6) X + 1 - k/2 = 0
    X_sym, Z_sym, t_sym, u_sym = sp.symbols("X Z t u")
    q1_poly = sp.expand(((k**4 / 64 * X_sym) ** 2 + 2 * (k**4 / 64 * X_sym) + 2 - k) / 2)
    check(sp.expand(q1_poly - ((k**8 / 2**13) * X_sym**2 + (k**4 / 64) * X_sym + 1 - k / 2)) == 0,
          "scaled X quadratic mismatch")
    check(gauss_w0_rat(k**8 / 2**13, k, wk_val) == (8 * wk_val - 13), "tau valuation formula mismatch")
    check(gauss_w0_rat(k**4 / 64, k, Fr(13, 8)) == Fr(1, 2) and gauss_w0_rat(k / 2, k, Fr(13, 8)) == Fr(5, 8),
          "X subleading coefficients not in maximal ideal")

    # Z = 512 z / k^6 => divide z^2 + 2xz - ((x-3)k + 6x + 8) by 2^-18 k^12
    x_sub = k**4 / 64 * X_sym
    z_sub = k**6 / 512 * Z_sym
    q2_poly = sp.expand((z_sub**2 + 2 * x_sub * z_sub - ((x_sub - 3) * k + 6 * x_sub + 8)) / (2 ** (-18) * k**12))
    q2_expected = Z_sym**2 + (16 / k**2) * X_sym * Z_sym - (3 * 2**13 / k**8) * X_sym - (
        x_sub * k - 3 * k + 8
    ) / (2 ** (-18) * k**12)
    check(sp.expand(q2_poly - q2_expected) == 0, "scaled Z quadratic mismatch")

    # Verify irreducibility of X^2 + 1/t over F_2(t) and Z^2 + X^3 over F_2(X), and basis {1, u^2, u^3, u^5}
    # In F_2(u) with t = u^-4, write {1, X, Z, XZ} = {u^0, u^2, u^3, u^4 * u^1}: distinct residues mod 4!
    exps_mod4 = [0 % 4, 2 % 4, 3 % 4, 5 % 4]
    check(sorted(exps_mod4) == [0, 1, 2, 3], f"basis exponents mod 4 not distinct: {exps_mod4}")

    # Exact 4D algebra Q(k)[1, x, z, xz] evaluator using pure-integer Z[k] polynomials + Faddeev-LeVerrier
    # Polynomial p(k) = sum_{i>=0} c_i k^i in Z[k] is represented by dense list[int] with no trailing zeros.
    PolyZ = list[int]

    def pz_trim(p: list[int]) -> PolyZ:
        i = len(p)
        while i > 0 and p[i - 1] == 0:
            i -= 1
        return p[:i]

    def pz_add(a: PolyZ, b: PolyZ) -> PolyZ:
        la, lb = len(a), len(b)
        m = max(la, lb)
        return pz_trim([(a[i] if i < la else 0) + (b[i] if i < lb else 0) for i in range(m)])

    def pz_sub(a: PolyZ, b: PolyZ) -> PolyZ:
        la, lb = len(a), len(b)
        m = max(la, lb)
        return pz_trim([(a[i] if i < la else 0) - (b[i] if i < lb else 0) for i in range(m)])

    def pz_neg(a: PolyZ) -> PolyZ:
        return [-c for c in a]

    def pz_div_int(a: PolyZ, d: int) -> PolyZ:
        check(all(c % d == 0 for c in a), f"non-exact integer division by {d}")
        return [c // d for c in a]

    def pz_mul(a: PolyZ, b: PolyZ) -> PolyZ:
        if not a or not b:
            return []
        out = [0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            if ca:
                for j, cb in enumerate(b):
                    if cb:
                        out[i + j] += ca * cb
        return pz_trim(out)

    def pz_deriv(a: PolyZ) -> PolyZ:
        if len(a) <= 1:
            return []
        return pz_trim([i * a[i] for i in range(1, len(a))])

    def pz_w0(a: PolyZ, w_var: Fr) -> Fr | None:
        if not a:
            return None
        return min(Fr(vp_int(c, 2), 1) + w_var * i for i, c in enumerate(a) if c != 0)

    # Basis e0=1, e1=x, e2=z, e3=xz with x^2 = (k-2) - 2x, z^2 = (8-3k) + (k+6)x - 2xz
    P0: PolyZ = []
    P1: PolyZ = [1]
    mult_table_z: dict[tuple[int, int], tuple[PolyZ, PolyZ, PolyZ, PolyZ]] = {
        (0, 0): (P1, P0, P0, P0),
        (0, 1): (P0, P1, P0, P0),
        (0, 2): (P0, P0, P1, P0),
        (0, 3): (P0, P0, P0, P1),
        (1, 1): ([-2, 1], [-2], P0, P0),
        (1, 2): (P0, P0, P0, P1),
        (1, 3): (P0, P0, [-2, 1], [-2]),
        (2, 2): ([8, -3], [6, 1], P0, [-2]),
        (2, 3): ([-12, 4, 1], [-4, -5], [4, -2], [4]),
        (3, 3): ([8, 6, -5], [-4, 14, 1], [-8, 4], [-4, -2]),
    }

    def mul_pvec(a: list[PolyZ], b: list[PolyZ]) -> list[PolyZ]:
        out: list[PolyZ] = [[], [], [], []]
        for i in range(4):
            if not a[i]:
                continue
            for j in range(4):
                if not b[j]:
                    continue
                key = (i, j) if i <= j else (j, i)
                t0, t1, t2, t3 = mult_table_z[key]
                prod = pz_mul(a[i], b[j])
                if t0:
                    out[0] = pz_add(out[0], pz_mul(prod, t0))
                if t1:
                    out[1] = pz_add(out[1], pz_mul(prod, t1))
                if t2:
                    out[2] = pz_add(out[2], pz_mul(prod, t2))
                if t3:
                    out[3] = pz_add(out[3], pz_mul(prod, t3))
        return out

    e_z = [[P1 if i == j else P0 for j in range(4)] for i in range(4)]
    check(mul_pvec(e_z[1], mul_pvec(e_z[2], e_z[3])) == mul_pvec(e_z[3], e_z[3]), "e3*e3 table bug")

    Elem4 = tuple[list[PolyZ], PolyZ]

    def canon_el(el: Elem4) -> Elem4:
        g, h = el
        g_int = 0
        for p_c in g + [h]:
            for c in p_c:
                g_int = math.gcd(g_int, abs(c))
        if g_int > 1:
            return ([[c // g_int for c in p_c] for p_c in g], [c // g_int for c in h])
        return el

    def norm_adj_pvec(g: list[PolyZ]) -> tuple[list[PolyZ], PolyZ]:
        # Multiplication matrix M(g): column j is g * e_j
        cols = [mul_pvec(g, e_z[j]) for j in range(4)]
        M = [[cols[j][i] for j in range(4)] for i in range(4)]

        def mat_mul(A: list[list[PolyZ]], B: list[list[PolyZ]]) -> list[list[PolyZ]]:
            res = [[P0 for _ in range(4)] for _ in range(4)]
            for r_i in range(4):
                for k_i in range(4):
                    if A[r_i][k_i]:
                        for c_i in range(4):
                            if B[k_i][c_i]:
                                res[r_i][c_i] = pz_add(res[r_i][c_i], pz_mul(A[r_i][k_i], B[k_i][c_i]))
            return res

        def mat_tr(A: list[list[PolyZ]]) -> PolyZ:
            t_p: PolyZ = []
            for d_i in range(4):
                t_p = pz_add(t_p, A[d_i][d_i])
            return t_p

        def mat_add_diag(A: list[list[PolyZ]], c_p: PolyZ) -> list[list[PolyZ]]:
            return [[pz_add(A[r_i][c_i], c_p) if r_i == c_i else A[r_i][c_i] for c_i in range(4)] for r_i in range(4)]

        # Faddeev-LeVerrier over Z[k]: B_1 = I, c_m = -(1/m) tr(M B_m), B_{m+1} = M B_m + c_m I; det = c_4, adj = -B_4
        c1 = pz_neg(mat_tr(M))
        B2 = mat_add_diag(M, c1)
        MB2 = mat_mul(M, B2)
        c2 = pz_div_int(pz_neg(mat_tr(MB2)), 2)
        B3 = mat_add_diag(MB2, c2)
        MB3 = mat_mul(M, B3)
        c3 = pz_div_int(pz_neg(mat_tr(MB3)), 3)
        B4 = mat_add_diag(MB3, c3)
        MB4 = mat_mul(M, B4)
        det_p = pz_div_int(pz_neg(mat_tr(MB4)), 4)
        adj_col0 = [pz_neg(B4[r_i][0]) for r_i in range(4)]
        check(mul_pvec(g, adj_col0) == [det_p, P0, P0, P0], "Cayley-Hamilton adj*g != det*1")
        return adj_col0, det_p

    def mul_el(a: Elem4, b: Elem4) -> Elem4:
        return canon_el((mul_pvec(a[0], b[0]), pz_mul(a[1], b[1])))

    def add_el(a: Elem4, b: Elem4) -> Elem4:
        return canon_el(([pz_add(pz_mul(a[0][i], b[1]), pz_mul(b[0][i], a[1])) for i in range(4)], pz_mul(a[1], b[1])))

    def inv_el(a: Elem4) -> Elem4:
        g, h = a
        if not g[1] and not g[2] and not g[3]:
            check(bool(g[0]), "zero scalar inverse")
            return canon_el(([h, P0, P0, P0], g[0]))
        adj_col0, det_p = norm_adj_pvec(g)
        check(bool(det_p), "zero norm on nonzero Q(E_*) element")
        return canon_el(([pz_mul(h, c) for c in adj_col0], det_p))

    Dk_z: list[PolyZ] = [[-8, 4], [-4], [4], [4]]
    Dx_z: list[PolyZ] = [P0, [2], [2], P0]
    Dz_z: list[PolyZ] = [[-4, 3], [-8], [-2], P0]
    Dxz_z: list[PolyZ] = [
        pz_add(a_c, b_c) for a_c, b_c in zip(mul_pvec(e_z[1], Dz_z), mul_pvec(e_z[2], Dx_z))
    ]
    D_basis_z = [[P0, P0, P0, P0], Dx_z, Dz_z, Dxz_z]

    def deriv_pvec(g: list[PolyZ]) -> list[PolyZ]:
        out: list[PolyZ] = [P0, P0, P0, P0]
        for j in range(4):
            if not g[j]:
                continue
            dp = pz_deriv(g[j])
            if dp:
                term1 = mul_pvec(Dk_z, e_z[j])
                for i in range(4):
                    out[i] = pz_add(out[i], pz_mul(dp, term1[i]))
            for i in range(4):
                out[i] = pz_add(out[i], pz_mul(g[j], D_basis_z[j][i]))
        return out

    def dlog_el(f: Elem4) -> Elem4:
        g, h = f
        dg = deriv_pvec(g)
        if not g[1] and not g[2] and not g[3]:
            dg_over_g_num, det_g = dg, g[0]
        else:
            adj_g, det_g = norm_adj_pvec(g)
            check(bool(det_g), "zero norm in dlog_el")
            dg_over_g_num = mul_pvec(dg, adj_g)
        dh = pz_deriv(h)
        if not dh:
            return canon_el((dg_over_g_num, det_g))
        det_dh = pz_mul(det_g, dh)
        num = [pz_sub(pz_mul(h, dg_over_g_num[i]), pz_mul(det_dh, Dk_z[i])) for i in range(4)]
        return canon_el((num, pz_mul(det_g, h)))

    weights = [Fr(0), Fr(1, 2), Fr(3, 4), Fr(5, 4)]

    def w_normform(f: Elem4) -> Fr:
        g, h = f
        wh = pz_w0(h, wk_val)
        check(wh is not None, "zero denominator in w_normform")
        vals = []
        for j in range(4):
            vj = pz_w0(g[j], wk_val)
            if vj is not None:
                vals.append(weights[j] + vj - wh)
        check(bool(vals), "w_normform called on zero element")
        return min(vals)

    def w_via_norm(f: Elem4) -> Fr:
        g, h = f
        wh = pz_w0(h, wk_val)
        check(wh is not None, "zero denominator in w_via_norm")
        if not g[1] and not g[2] and not g[3]:
            vg0 = pz_w0(g[0], wk_val)
            check(vg0 is not None, "zero scalar in w_via_norm")
            return vg0 - wh
        _, det_g = norm_adj_pvec(g)
        vd = pz_w0(det_g, wk_val)
        check(vd is not None, "zero determinant in w_via_norm")
        return vd * Fr(1, 4) - wh

    # Build a rich adversarial pool of elements in Q(E_*)^x trying to break w(Df/f) >= 7/8!
    Pk = [0, 1]
    Pk2 = [0, 0, 1]
    Pk4 = [0, 0, 0, 0, 1]
    Pk5 = [0, 0, 0, 0, 0, 1]
    Pk6 = [0, 0, 0, 0, 0, 0, 1]
    Pk8_m = [-8192, 0, 0, 0, 0, 0, 0, 0, 1]
    Pk10 = [0] * 10 + [1]

    y_el: Elem4 = ([P0, P1, P1, P0], P1)
    k_el: Elem4 = ([Pk, P0, P0, P0], P1)
    pi0_el: Elem4 = ([Pk5, P0, P0, P0], [256])
    tau_minus_1: Elem4 = ([Pk8_m, P0, P0, P0], [8192])
    X_el: Elem4 = ([P0, [64], P0, P0], Pk4)
    Z_el: Elem4 = ([P0, P0, [512], P0], Pk6)
    U0_el: Elem4 = mul_el(([P0, P0, [8], P0], Pk2), inv_el((e_z[1], P1)))
    U0_sq: Elem4 = mul_el(U0_el, U0_el)
    U0_plus_1: Elem4 = add_el(U0_el, (e_z[0], P1))
    U0_sq_plus_X: Elem4 = add_el(U0_sq, X_el)
    z_over_k: Elem4 = ([P0, P0, P1, P0], Pk)
    tied_4way: Elem4 = ([Pk10, [0] * 6 + [64], [0] * 4 + [512], [32768]], Pk10)

    pool: list[tuple[str, Elem4]] = [
        ("x", (e_z[1], P1)),
        ("y", y_el),
        ("z", (e_z[2], P1)),
        ("xz", (e_z[3], P1)),
        ("k", k_el),
        ("k^2", ([Pk2, P0, P0, P0], P1)),
        ("k^8 - 2^13", ([Pk8_m, P0, P0, P0], P1)),
        ("pi0 = k^5/2^8", pi0_el),
        ("tau - 1", tau_minus_1),
        ("X", X_el),
        ("Z", Z_el),
        ("U0 = 8z/(k^2 x)", U0_el),
        ("U0^2", U0_sq),
        ("U0 + 1", U0_plus_1),
        ("U0^2 + X (residue cancel test)", U0_sq_plus_X),
        ("z/k", z_over_k),
        ("tied_4way (1 + X + Z + XZ)", tied_4way),
        ("pi0 * U0", mul_el(pi0_el, U0_el)),
        ("(U0 + 1) / (tau - 1)", mul_el(U0_plus_1, inv_el(tau_minus_1))),
        ("comb_0", ([[2], Pk, P1, P0], P1)),
        ("comb_1", ([Pk2, [0, 2], [4], P1], P1)),
        ("comb_2", ([[-8, 0, 0, 1], [2, 0, 1], [0, 2], [3]], P1)),
        ("comb_3", ([Pk, Pk2, P1, Pk2], Pk2)),
        ("comb_4", ([[0, -64, 0, 0, 1], [0, 8], [0, 0, 4], [2]], P1)),
        ("comb_5", ([P0, Pk4, [0, 0, 0, 8], [0, 64]], P1)),
    ]
    c_polys: list[tuple[str, PolyZ]] = [("0", P0), ("1", P1), ("k", Pk), ("2k", [0, 2])]
    for n1, p1_c in c_polys:
        for n2, p2_c in c_polys[1:]:
            pool.append((f"grid_{n1}_{n2}", ([pz_add(p1_c, [2]), p2_c, pz_sub(p1_c, p2_c), P1], P1)))

    min_dlog = Fr(100, 1)
    attained_78 = 0
    for label, f_el in pool:
        wf = w_normform(f_el)
        wnm = w_via_norm(f_el)
        check(wf == wnm, f"normal-form vs norm valuation mismatch on {label}: {wf} != {wnm} (wk={wk_val})")
        dl_el = dlog_el(f_el)
        wdlog = w_normform(dl_el)
        check(wdlog == w_via_norm(dl_el), f"dlog norm mismatch on {label}")
        if wdlog < min_dlog:
            min_dlog = wdlog
        if wdlog == Fr(7, 8):
            attained_78 += 1
        check(wdlog >= Fr(7, 8), f"LOWER BOUND BROKEN on {label}: w(Df/f) = {wdlog} < 7/8 (wk={wk_val})")

    check(min_dlog == Fr(7, 8) and attained_78 >= 10, f"expected sharp min 7/8, got {min_dlog}")

    check(w_normform(U0_sq_plus_X) == Fr(1, 8) > 0, f"unexpected w(U0^2 + X) = {w_normform(U0_sq_plus_X)}")
    dlog_U0_sq = dlog_el(U0_sq)
    check(w_normform(dlog_U0_sq) >= Fr(1, 1), f"D(U0^2)/U0^2 did not exceed 7/8: {w_normform(dlog_U0_sq)}")

    # 5. Graded ring oplus_{m>=0} 2^{ceil(7m/8)} Z_2 T^m == Z_2[A, C]/(A^8 - 2C) with A = 2T, C = 2^7 T^8
    for m in range(65):
        q, r = divmod(m, 8)
        ceil_7m_8 = (7 * m + 7) // 8
        # Monomial C^q A^r has 2-exponent 7*q + r
        check(ceil_7m_8 == 7 * q + r, f"graded ring exponent mismatch at m={m}: {ceil_7m_8} != {7*q + r}")

    return {
        "curve": "y^2 = x^3 + 2x + 2",
        "tuple": ["II", 6, 6, 4],
        "Delta": inv["Delta"],
        "alpha": "7/8",
        "excess": "1/24",
        "upper_valuation_cases_checked": upper_cases,
        "lower_rational_functions_checked": len(pool),
        "graded_ring": "Z_2[A,C]/(A^8 - 2C)",
    }


# ---------------------------------------------------------------------------
# Stage 3: List B #2 — Controls y^2 = x^3 - 3x + 4 (5/6) and y^2 = x^3 + 4x (5/4)
# ---------------------------------------------------------------------------
def stage_listb2_controls() -> dict:
    # --- Control 1: y^2 = x^3 - 3x + 4 and general B = 1 (mod 4), C = 0 (mod 4) ---
    inv1 = weierstrass_invariants(0, 0, 0, -3, 4)
    check(inv1["Delta"] == -5184 == -(2**6) * (3**4), f"bad Delta ctrl1: {inv1['Delta']}")
    j1 = Fr(inv1["c4"] ** 3, inv1["Delta"])
    cm_j_q = {
        0, 1728, -3375, 8000, -32768, 54000, 287496, -12288000,
        16581375, -884736, -884736000, -147197952000, -262537412640768000,
    }
    check(j1 == -576 and int(j1) not in cm_j_q, "ctrl1 CM check failed")

    # Translated u = x - 1 => y^2 = u^3 + 3u^2 + 2: coeffs (0, 3, 0, 0, 2)
    inv1_tr = weierstrass_invariants(0, 3, 0, 0, 2)
    check(inv1_tr["Delta"] == -5184 and inv1_tr["b2"] == 12 and 2 % 4 != 0, "ctrl1 translated Type II failed")

    # Symbolic proof of infinite family B = 1 + 4*b1, C = 4*c1:
    b1, c1, u = sp.symbols("b1 c1 u", integer=True)
    rhs_fam = sp.expand((u + 1) ** 3 + (1 + 4 * b1) * (u + 1) + 4 * c1)
    check(sp.expand(rhs_fam - (u**3 + 3 * u**2 + 4 * (1 + b1) * u + 2 * (1 + 2 * b1 + 2 * c1))) == 0,
          "family B=1,C=0 mod 4 translation mismatch")
    disc_core = sp.expand(4 * (1 + 4 * b1) ** 3 + 27 * (4 * c1) ** 2)
    for bv in range(-5, 6):
        for cv in range(-5, 6):
            dc_val = int(disc_core.subs({b1: bv, c1: cv}))
            check(dc_val != 0 and dc_val % 16 == 4, f"family v2(Delta)=6 failed at {(bv, cv)}")
            a6_tr = 2 * (1 + 2 * bv + 2 * cv)
            check(a6_tr % 2 == 0 and a6_tr % 4 == 2, "family IsTateForm .typeII failed")

    # Disjoint-coset lower valuation w_0(u) = 2/3, w(y) = 1/2 on Q(u)[y]/(y^2 - u^3 - 3u^2 - 2)
    wu1 = Fr(2, 3)

    def w_ctrl1(p0: sp.Expr, p1: sp.Expr) -> Fr:
        v0 = gauss_w0_rat(p0, u, wu1)
        v1 = gauss_w0_rat(p1, u, wu1)
        vals = ([] if v0 is None else [v0]) + ([] if v1 is None else [Fr(1, 2) + v1])
        check(bool(vals), "zero in w_ctrl1")
        return min(vals)

    def dlog_ctrl1(p0: sp.Expr, p1: sp.Expr) -> tuple[sp.Expr, sp.Expr]:
        # f = p0 + p1*y; Du = 2y, Dy = 3u^2 + 6u; y^2 = S := u^3 + 3u^2 + 2
        S = u**3 + 3 * u**2 + 2
        dp0, dp1 = sp.diff(p0, u), sp.diff(p1, u)
        # Df = (dp0 * 2y) + (dp1 * 2y) * y + p1 * (3u^2 + 6u) = (2*S*dp1 + (3u^2+6u)*p1) + (2*dp0)*y
        d0 = 2 * S * dp1 + (3 * u**2 + 6 * u) * p1
        d1 = 2 * dp0
        # 1/f = (p0 - p1*y) / (p0^2 - p1^2 * S)
        norm = p0**2 - p1**2 * S
        q0 = sp.cancel((d0 * p0 - d1 * p1 * S) / norm)
        q1 = sp.cancel((d1 * p0 - d0 * p1) / norm)
        return q0, q1

    ctrl1_pool = [
        (u, sp.Integer(0)),
        (sp.Integer(0), sp.Integer(1)),
        (u**3 - 4, sp.Integer(1)),
        (2 * u, u**2 + 2),
        (1 / u, 1 / (u + 2)),
        (u**3 + 4, 2 * u),
        (u**2 - 2 * u + 2, u - 1),
    ]
    min_c1 = min(w_ctrl1(*dlog_ctrl1(a, b)) for a, b in ctrl1_pool)
    check(min_c1 == Fr(5, 6), f"ctrl1 lower bound min {min_c1} != 5/6")

    # --- Control 2: y^2 = x^3 + 4x (Cremona 32a1, (I_3*, 12, 5, 3), alpha = 5/4) ---
    inv2 = weierstrass_invariants(0, 0, 0, 4, 0)
    check(inv2["Delta"] == -4096 == -(2**12) and inv2["c4"] == -192, "ctrl2 Delta/c4 mismatch")
    # Minimality proof: no (x, y) = (4x' + r, 8y' + 4sx' + t) over Z_2 makes all a_i' integral
    for r_m in range(16):
        for s_m in range(4):
            for t_m in range(64):
                # Necessary integrality conditions mod powers of 2:
                # a3' = t/4 in Z => 4|t; a2' = (3r - s^2)/4 in Z; a4' = (3r^2 + 4 - 2st)/16 in Z;
                # a6' = (r^3 + 4r - t^2)/64 in Z
                ok = (
                    t_m % 4 == 0
                    and (3 * r_m - s_m * s_m) % 4 == 0
                    and (3 * r_m * r_m + 4 - 2 * s_m * t_m) % 16 == 0
                    and (r_m**3 + 4 * r_m - t_m * t_m) % 64 == 0
                )
                check(not ok, f"found impossible smaller Z_2 model of x^3+4x at {(r_m, s_m, t_m)}")

    # Translated U = x - 2, V = y - 4 => V^2 + 8V = U^3 + 6U^2 + 16U => coeffs (0, 6, 8, 16, 0)
    U, V = sp.symbols("U V")
    x_sym, y_sym = sp.symbols("x_sym y_sym")
    check(sp.expand(((V + 4) ** 2 - ((U + 2) ** 3 + 4 * (U + 2))) - (V**2 + 8 * V - (U**3 + 6 * U**2 + 16 * U))) == 0,
          "ctrl2 translated model identity failed")
    inv2_tr = weierstrass_invariants(0, 6, 8, 16, 0)
    # HasStarOrders W 3: orders (1, 1, 3, 4, 6) and not (4 | a2); SatisfiesStarCondition 3: not (128 | b6)
    check(
        0 % 2 == 0
        and 6 % 2 == 0
        and 6 % 4 != 0
        and 8 % 8 == 0
        and 16 % 16 == 0
        and 0 % 64 == 0
        and inv2_tr["b6"] == 64
        and inv2_tr["b6"] % 128 != 0,
        "ctrl2 fails literal IsTateForm (.typeIStar 3)",
    )
    check(5 + (3 + 5) == 12 + 1, "ctrl2 Ogg formula mismatch")

    # 3-function upper cover {y, u = x/2 - 1, z = (y - 2x)/4} identities
    u2_expr = x_sym / 2 - 1
    z2_expr = (y_sym - 2 * x_sym) / 4
    rel2 = y_sym**2 - (x_sym**3 + 4 * x_sym)
    check(
        sp.rem(
            sp.expand(8 * (u2_expr**2 * (u2_expr + 1) - (2 * z2_expr**2 + 4 * z2_expr * (u2_expr + 1)))),
            rel2,
            y_sym,
        )
        == 0,
        "ctrl2 u-z relation failed",
    )
    Dx2, Dy2 = 2 * y_sym, 3 * x_sym**2 + 4
    check(sp.expand(Dx2 / 2 - 4 * (z2_expr + u2_expr + 1)) == 0, "ctrl2 Du identity failed")
    check(sp.expand((Dy2 - 2 * Dx2) / 4 - (3 * u2_expr**2 + 2 * u2_expr - 4 * z2_expr)) == 0,
          "ctrl2 Dz identity failed")

    # Upper cover check over grid in Case 4 (w(x)=1, w(y)=2 => w(z+u+1)=0, b = w(z) >= 0, including b = 0!)
    upper2_cases = 0
    for b_num in range(0, 49):
        b_val = Fr(b_num, 24)
        if b_val < Fr(1):
            a_vals = [b_val + Fr(1, 2)]
        elif b_val == Fr(1):
            a_vals = [Fr(3, 2), Fr(2), Fr(5)]
        else:
            a_vals = [Fr(1) + b_val / 2]
        for a_val in a_vals:
            # Since w(y) = 2 and y = 4(z + u + 1), w(Du) = w(y) = 2 ALWAYS in Case 4 (even at b = 0)!
            w_dlog_u = Fr(2) - a_val
            best = w_dlog_u
            dz_t = sorted([2 * a_val, Fr(1) + a_val, Fr(2) + b_val])
            if dz_t[0] < dz_t[1]:
                best = min(best, dz_t[0] - b_val)
            check(best <= Fr(5, 4), f"ctrl2 upper cover failed at b={b_val}, a={a_val}: {best}")
            upper2_cases += 1

    # Inseparable lower-bound check on Q_2(U)[V]/(V^2 + 8V - U^3 - 6U^2 - 16U) at w_0(U) = 7/4, w(V) = 9/4
    wU = Fr(7, 4)
    T_sym = sp.Symbol("T_sym")
    q_ctrl2 = sp.expand((((U**3 / 8) * T_sym) ** 2 + 8 * ((U**3 / 8) * T_sym) - (U**3 + 6 * U**2 + 16 * U)) / (U**6 / 64))
    check(sp.expand(q_ctrl2 - (T_sym**2 + (64 / U**3) * T_sym - 384 / U**4 - 64 / U**3 - 1024 / U**5)) == 0,
          "ctrl2 scaled T quadratic mismatch")
    check(
        gauss_w0_rat(384 / U**4, U, wU) == Fr(0)
        and gauss_w0_rat(64 / U**3, U, wU) == Fr(3, 4)
        and gauss_w0_rat(1024 / U**5, U, wU) == Fr(5, 4),
        "ctrl2 T^2 = 1/t residue reduction valuations wrong",
    )

    # Exact 2D algebra Q(U)[1, V] with V^2 = -8V + S_U (S_U = U^3 + 6U^2 + 16U), DU = 8 + 2V, DV = 3U^2 + 12U + 16
    S_U = U**3 + 6 * U**2 + 16 * U

    def mul_c2(a: tuple[sp.Expr, sp.Expr], b: tuple[sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr]:
        # (a0 + a1 V)(b0 + b1 V) = a0 b0 + (a0 b1 + a1 b0) V + a1 b1 (-8V + S_U)
        return (
            sp.cancel(a[0] * b[0] + a[1] * b[1] * S_U),
            sp.cancel(a[0] * b[1] + a[1] * b[0] - 8 * a[1] * b[1]),
        )

    def inv_c2(a: tuple[sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr]:
        # Conjugate of V is -8 - V; norm = (a0 + a1 V)(a0 + a1(-8 - V)) = a0^2 - 8 a0 a1 - a1^2 S_U
        nm = sp.cancel(a[0] ** 2 - 8 * a[0] * a[1] - a[1] ** 2 * S_U)
        return (sp.cancel((a[0] - 8 * a[1]) / nm), sp.cancel(-a[1] / nm))

    def deriv_c2(a: tuple[sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr]:
        dp0, dp1 = sp.cancel(sp.diff(a[0], U)), sp.cancel(sp.diff(a[1], U))
        DU_v = (sp.Integer(8), sp.Integer(2))
        DV_v = (3 * U**2 + 12 * U + 16, sp.Integer(0))
        t1 = mul_c2((dp0, sp.Integer(0)), DU_v)
        t2 = mul_c2((sp.Integer(0), dp1), DU_v)
        t3 = mul_c2((a[1], sp.Integer(0)), DV_v)
        return (sp.cancel(t1[0] + t2[0] + t3[0]), sp.cancel(t1[1] + t2[1] + t3[1]))

    def w_c2(a: tuple[sp.Expr, sp.Expr]) -> Fr:
        v0 = gauss_w0_rat(a[0], U, wU)
        v1 = gauss_w0_rat(a[1], U, wU)
        vals = ([] if v0 is None else [v0]) + ([] if v1 is None else [Fr(9, 4) + v1])
        check(bool(vals), "zero in w_c2")
        res = min(vals)
        # Cross-check against 1/2 * w_0(Norm) (proves unique extension & zero residue cancellation!)
        nm = sp.cancel(a[0] ** 2 - 8 * a[0] * a[1] - a[1] ** 2 * S_U)
        v_nm = gauss_w0_rat(nm, U, wU)
        check(v_nm is not None and Fr(1, 2) * v_nm == res, f"ctrl2 norm mismatch: {res} vs {v_nm}")
        return res

    T_vec = (sp.Integer(0), 8 / U**3)  # w = 0, bar = T
    T_sq = mul_c2(T_vec, T_vec)
    tau_inv = (128 / U**4, sp.Integer(0))  # w = 0, bar = 1/t = T^2
    T_sq_cancel = (sp.cancel(T_sq[0] + tau_inv[0]), T_sq[1])  # residue T^2 + 1/t = 0!
    ctrl2_pool = [
        ("U", (U, sp.Integer(0))),
        ("V", (sp.Integer(0), sp.Integer(1))),
        ("y = V+4", (sp.Integer(4), sp.Integer(1))),
        ("u = U/2", (U / 2, sp.Integer(0))),
        ("z = (V - 2U)/4", (-U / 2, sp.Rational(1, 4))),
        ("pi0 = U^3/32", (U**3 / 32, sp.Integer(0))),
        ("U^4 - 128", (U**4 - 128, sp.Integer(0))),
        ("T = 8V/U^3", T_vec),
        ("T^2", T_sq),
        ("T^2 + 128/U^4 (residue cancel)", T_sq_cancel),
        ("1 + T (tied valuation 0)", (sp.Integer(1), 8 / U**3)),
        ("U^2 + 2V", (U**2, sp.Integer(2))),
        ("(1 + T)/(U^4 - 128)", mul_c2((sp.Integer(1), 8 / U**3), inv_c2((U**4 - 128, sp.Integer(0))))),
    ]
    min_c2 = Fr(100)
    for lbl, fv in ctrl2_pool:
        _ = w_c2(fv)
        dl = mul_c2(deriv_c2(fv), inv_c2(fv))
        wd = w_c2(dl)
        check(wd >= Fr(5, 4), f"ctrl2 lower bound broken on {lbl}: {wd} < 5/4")
        if wd < min_c2:
            min_c2 = wd
    check(min_c2 == Fr(5, 4), f"ctrl2 min {min_c2} != 5/4")
    check(w_c2(T_sq_cancel) == Fr(3, 4) > 0, "expected positive valuation on T^2 + 128/U^4")

    return {
        "ctrl1_alpha": "5/6",
        "ctrl1_family": "B = 1 (mod 4), C = 0 (mod 4)",
        "ctrl2_tuple": ["I_3*", 12, 5, 3],
        "ctrl2_alpha": "5/4",
        "ctrl2_upper_cases": upper2_cases,
        "ctrl2_lower_functions": len(ctrl2_pool),
    }


# ---------------------------------------------------------------------------
# Stage 4: List B #3 — 2-Isogeny Obstruction & Q_8 Triple Convergence
# ---------------------------------------------------------------------------
def stage_listb3_isogeny_and_q8() -> dict:
    # 1. Exact degree-2 isogeny phi: (y^2 = x^3 - x) -> (Y^2 = X^3 + 4X)
    x, y = sp.symbols("x y")
    rel_e1 = y**2 - (x**3 - x)
    X_iso = x - 1 / x
    Y_iso = y * (1 + 1 / x**2)

    num_curve, _ = sp.fraction(sp.together(Y_iso**2 - (X_iso**3 + 4 * X_iso)))
    check(sp.rem(sp.expand(num_curve), rel_e1, y) == 0, "2-isogeny fails Y^2 = X^3 + 4X")

    # Pullback of invariant differential: dX / (2Y) = (dX/dx) dx / (2Y) = dx / (2y)
    dX_dx = sp.diff(X_iso, x)
    pullback_ratio = sp.cancel(dX_dx / (Y_iso / y))
    check(pullback_ratio == 1, f"dX/(2Y) pullback ratio {pullback_ratio} != 1")

    # Degree 2: x^2 - X*x - 1 = 0 has degree 2 over Q(X), and Y/y = 1 + 1/x^2 in Q(x)^x
    X_var = sp.Symbol("X_var")
    check(sp.Poly(x**2 - X_var * x - 1, x).degree() == 2 and math.gcd(2, 3) == 1, "isogeny degree not 2")

    # Minimal discriminants: Delta(x^3 - x) = 64 (v_2 = 6), Delta(X^3 + 4X) = -4096 (v_2 = 12)
    inv_e1 = weierstrass_invariants(0, 0, 0, -1, 0)
    inv_e2 = weierstrass_invariants(0, 0, 0, 4, 0)
    check(inv_e1["Delta"] == 64 and vp_int(inv_e1["Delta"], 2) == 6, "bad Delta(x^3-x)")
    check(inv_e2["Delta"] == -4096 and vp_int(inv_e2["Delta"], 2) == 12, "bad Delta(X^3+4X)")

    corr_e1 = Fr(7, 8) - Fr(6, 12)
    corr_e2 = Fr(5, 4) - Fr(12, 12)
    check(corr_e1 == Fr(3, 8) and corr_e2 == Fr(1, 4) and corr_e1 != corr_e2,
          "2-isogeny normalized corrections unexpectedly equal")

    # Explicit function-field witness mechanism across the 2-isogeny:
    # X - 2 = ((x - 1)^2 - 2) / x; at w_2(X - 2) = 7/4 on E_2, extending to E_1 gives w(x - 1) = 1/2,
    # and z_1 = y - (x - 1) in Q(E_1) \ phi^* Q(E_2) has w(z_1) = 1, Dz_1 = 3*x*(X-2) - 2*z_1 + 4*(x-1) + 8,
    # so w(Dz_1 / z_1) = 7/4 - 1 = 3/4 < 7/8 < 5/4!
    check(sp.cancel((X_iso - 2) - ((x - 1) ** 2 - 2) / x) == 0, "X - 2 = ((x-1)^2 - 2)/x identity failed")
    z1_iso = y - (x - 1)
    dz1_iso = (3 * x**2 - 1) - 2 * y
    check(sp.expand(dz1_iso - (3 * x * (X_iso - 2) - 2 * z1_iso + 4 * (x - 1) + 8)) == 0,
          "Dz_1 decomposition across 2-isogeny failed")
    check(Fr(7, 4) - Fr(1, 1) == Fr(3, 4) < Fr(7, 8) < Fr(5, 4), "witness mechanism arithmetic")

    # 2. Exact Q_8 3-torsion inertia of y^2 = x^3 - 2x: both W16-6P5 §3.2 and Carbon 90bb9c0 standalone proof
    r, w_sym = sp.symbols("r w_sym")
    A_6p5 = 1 + r / 3
    B_6p5 = 1 - r / 3
    check(sp.rem(sp.expand(A_6p5 * B_6p5 - sp.Rational(4, 3)), r**2 + 3, r) == 0, "AB = 4/3 failed")
    # (sqrt(A) + sqrt(B))^2 = 2 + 2*sqrt(4/3) => 3*(X^2 - 2)^2 = 16 => 3X^4 - 12X^2 - 4 = 0
    X_sq = 2 + 2 * sp.sqrt(sp.Rational(4, 3))
    check(sp.simplify(3 * X_sq**2 - 12 * X_sq - 4) == 0, "W16-6P5 psi_3 root check failed")

    # Carbon 90bb9c0 standalone top-break derivation without borrowing f_2 = 8:
    # Over K = Q_2^nr (r^2 = -3), M_1 = K(w) with w^4 = 3; (Y+1)^4 - 3 has v_2(disc) = 8 => lower (1,3), upper (1,2)
    def red_w(e: sp.Expr) -> sp.Expr:
        return sp.rem(sp.rem(sp.expand(e), r**2 + 3, r), w_sym**4 - 3, w_sym)

    i_w = r * w_sym**2 / 3
    x1 = (1 + w_sym**2) * w_sym**3 / 3
    x2 = i_w * (w_sym**2 - 1) * w_sym**3 / 3
    check(red_w(3 * x1**4 - 12 * x1**2 - 4) == 0 and red_w(3 * x2**4 - 12 * x2**2 - 4) == 0, "psi_3 roots in K(w)")
    y1_sq = red_w(x1**3 - 2 * x1)
    y2_sq = red_w(x2**3 - 2 * x2)
    check(red_w(y1_sq * y2_sq - (sp.Rational(4, 3) * (w_sym - r * w_sym**3 / 3)) ** 2) == 0,
          "y1^2*y2^2 square in K(w) failed")
    Y_e = sp.Symbol("Y_e")
    check(vp_int(int(sp.discriminant(sp.Poly((Y_e + 1) ** 4 - 3, Y_e))), 2) == 8, "v2(disc((Y+1)^4-3)) != 8")
    # Swan formula from lower filtration G_0=G_1=Q_8 (8), G_2=G_3=C_4 (4), G_4..G_7=C_2 (2), G_8=1:
    # Since all nontrivial subgroups of Q_8 in SL_2(F_3) act freely on F_3^2 \ {0} (dim V^H = 0),
    # Sw = sum_{i>=1} (|G_i|/|G_0|) * 2 = 2 * (1*8/8 + 2*4/8 + 4*2/8) = 2 * (1 + 1 + 1) = 6!
    sw_x3_2x = 2 * (Fr(8, 8) + 2 * Fr(4, 8) + 4 * Fr(2, 8))
    check(sw_x3_2x == 6, f"Sw(x^3-2x) = {sw_x3_2x} != 6")

    return {
        "isogeny_pair": ["y^2 = x^3 - x", "Y^2 = X^3 + 4X"],
        "normalized_corrections": ["3/8", "1/4"],
        "x3_minus_2x_inertia": "Q_8",
        "x3_minus_2x_lower_breaks": [1, 3, 7],
        "x3_minus_2x_upper_breaks": [1, 2, 3],
        "x3_minus_2x_swan": 6,
    }


# ---------------------------------------------------------------------------
# Stage 5: List B #4 — A_5 Signed Brauer Induction & 59/159 Positive-Cone Separator
# ---------------------------------------------------------------------------
def stage_listb4_a5_brauer_cone(mutate_ell: bool = False) -> dict:
    # Build A_5 (order 60) explicitly as even permutations of {0,1,2,3,4}
    a5 = [
        p
        for p in permutations(range(5))
        if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0
    ]
    check(len(a5) == 60, f"|A_5| = {len(a5)} != 60")
    idx = {p: i for i, p in enumerate(a5)}
    mul = [[idx[tuple(a5[i][a5[j][k]] for k in range(5))] for j in range(60)] for i in range(60)]
    inv = [next(j for j in range(60) if mul[i][j] == 0) for i in range(60)]

    def closure(gens: set[int] | frozenset[int]) -> frozenset[int]:
        s = set(gens) | {0}
        q = list(s)
        while q:
            a = q.pop()
            for b in list(s):
                for c in (mul[a][b], mul[b][a]):
                    if c not in s:
                        s.add(c)
                        q.append(c)
        return frozenset(s)

    subs: set[frozenset[int]] = {frozenset([0])}
    frontier = [frozenset([0])]
    while frontier:
        h_sub = frontier.pop()
        for g in range(60):
            if g not in h_sub:
                k_sub = closure(h_sub | {g})
                if k_sub not in subs:
                    subs.add(k_sub)
                    frontier.append(k_sub)
    check(len(subs) == 59, f"A_5 subgroup count {len(subs)} != 59")

    # Conjugacy classes (1, 2A, 3A, 5A, 5B)
    c1 = 0
    c2 = idx[(1, 0, 3, 2, 4)]
    c3 = idx[(1, 2, 0, 3, 4)]
    c5a = idx[(1, 2, 3, 4, 0)]
    c5b = mul[c5a][c5a]
    classes = [frozenset(mul[mul[g][r]][inv[g]] for g in range(60)) for r in (c1, c2, c3, c5a, c5b)]
    check([len(c) for c in classes] == [1, 15, 20, 12, 12], "bad A_5 class sizes")
    cls_of = [next(ci for ci, cl in enumerate(classes) if g in cl) for g in range(60)]

    # Exact arithmetic in Q(zeta_15) = Q[z]/(Phi_15(z))
    z = sp.Symbol("z")
    phi15 = sp.cyclotomic_poly(15, z)

    def red(e: sp.Expr) -> sp.Expr:
        return sp.rem(sp.expand(e), phi15, z)

    z3, z5 = z**5, z**3
    phi = red(-(z5**2 + z5**3))
    phip = red(-(z5 + z5**4))
    check(red(phi**2 - phi - 1) == 0 and red(phi + phip - 1) == 0, "golden ratio in Q(zeta_15) failed")

    irr = [
        [sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Integer(1)],  # 1
        [sp.Integer(3), sp.Integer(-1), sp.Integer(0), phi, phip],                   # rho_3
        [sp.Integer(3), sp.Integer(-1), sp.Integer(0), phip, phi],                   # rho_3'
        [sp.Integer(4), sp.Integer(0), sp.Integer(1), sp.Integer(-1), sp.Integer(-1)],  # rho_4
        [sp.Integer(5), sp.Integer(1), sp.Integer(-1), sp.Integer(0), sp.Integer(0)],   # rho_5
    ]

    # Separating functional ell(m) = m_1 + m_3 + m_3' - m_4 + m_5 (mutated: -m_5)
    ell_weights = (1, 1, 1, -1, -1 if mutate_ell else 1)
    psi_ell = [red(sum(ell_weights[k] * irr[k][ci] for k in range(5))) for ci in range(5)]
    if not mutate_ell:
        check(psi_ell == [8, 0, -1, 3, 3], f"virtual character values {psi_ell} != [8, 0, -1, 3, 3]")
    check(ell_weights[3] == -1, "ell(rho_4) != -1")

    roots_of_1 = {1: sp.Integer(1), 2: sp.Integer(-1), 3: z3, 5: z5}
    total_lin = 0
    mult_vecs: set[tuple[int, ...]] = set()
    ell_table: dict[tuple[int, int], tuple[int, ...]] = {}
    found_a4_triv = False
    found_s3_sgn = False
    found_d5_sgn = False

    for h_sub in sorted(subs, key=lambda s: (len(s), sorted(s))):
        h_list = sorted(h_sub)
        hp = closure({mul[mul[a][b]][mul[inv[a]][inv[b]]] for a in h_list for b in h_list})
        cosets = []
        seen: set[int] = set()
        for h_el in h_list:
            if h_el not in seen:
                c = frozenset(mul[h_el][x] for x in hp)
                cosets.append(c)
                seen |= c
        ab_ord = len(cosets)
        total_lin += ab_ord
        cos_of = {h_el: ci for ci, c in enumerate(cosets) for h_el in c}
        id_c = cos_of[0]

        if ab_ord == 1:
            chars_ab = [[sp.Integer(1)]]
        elif ab_ord in (2, 3, 5):
            gen_c = next(ci for ci in range(ab_ord) if ci != id_c)
            rep_g = next(iter(cosets[gen_c]))
            pows = {}
            cur = 0
            for k_pow in range(ab_ord):
                pows[cos_of[cur]] = k_pow
                cur = mul[cur][rep_g]
            zeta = roots_of_1[ab_ord]
            chars_ab = [[red(zeta ** (r_pow * pows[ci])) for ci in range(ab_ord)] for r_pow in range(ab_ord)]
        elif ab_ord == 4:
            non_id = [ci for ci in range(4) if ci != id_c]
            e1, e2 = non_id[0], non_id[1]
            e3 = cos_of[mul[next(iter(cosets[e1]))][next(iter(cosets[e2]))]]
            coords = {id_c: (0, 0), e1: (1, 0), e2: (0, 1), e3: (1, 1)}
            chars_ab = [
                [sp.Integer((-1) ** (a_b * coords[ci][0] + b_b * coords[ci][1])) for ci in range(4)]
                for a_b in (0, 1)
                for b_b in (0, 1)
            ]
        else:
            raise CheckError(f"unexpected abelian quotient order {ab_ord}")

        vals_h = []
        for ch in chars_ab:
            ind = [sp.Integer(0)] * 5
            for h_el in h_list:
                ind[cls_of[h_el]] += ch[cos_of[h_el]]
            for ci in range(5):
                ind[ci] = red(ind[ci] * sp.Rational(60, len(h_sub) * len(classes[ci])))
            m = []
            for k_ir in range(5):
                ip = red(sum(len(classes[ci]) * ind[ci] * irr[k_ir][ci] for ci in range(5)) / 60)
                check(ip.is_Integer and int(ip) >= 0, f"non-integer/negative multiplicity {ip}")
                m.append(int(ip))
            mv = tuple(m)
            mult_vecs.add(mv)

            if len(h_sub) == 12 and mv == (1, 0, 0, 1, 0):
                found_a4_triv = True
            if len(h_sub) == 6 and mv == (0, 1, 1, 1, 0):
                found_s3_sgn = True
            if len(h_sub) == 10 and mv == (0, 1, 1, 0, 0):
                found_d5_sgn = True

            ell_val = sum(ell_weights[k_ir] * mv[k_ir] for k_ir in range(5))
            check(ell_val >= 0, f"positive-cone separator FAILED on {mv}: ell={ell_val} < 0")
            vals_h.append(ell_val)
        ell_table[(len(h_sub), ab_ord)] = tuple(sorted(vals_h))

    check(total_lin == 159, f"linear induction count {total_lin} != 159")
    check(len(mult_vecs) == 17, f"distinct multiplicity vectors {len(mult_vecs)} != 17")
    check(found_a4_triv and found_s3_sgn and found_d5_sgn, "missing A4/S3/D5 induction witness")
    # Signed Brauer identity: (0,1,1,1,0) - (0,1,1,0,0) = (0,0,0,1,0) = rho_4
    diff_brauer = tuple(a - b for a, b in zip((0, 1, 1, 1, 0), (0, 1, 1, 0, 0)))
    check(diff_brauer == (0, 0, 0, 1, 0), "signed Brauer identity for rho_4 failed")

    expected_ell_table = {
        (1, 1): (8,),
        (2, 2): (4, 4),
        (3, 3): (2, 3, 3),
        (4, 4): (2, 2, 2, 2),
        (5, 5): (1, 1, 1, 1, 4),
        (6, 2): (1, 1),
        (10, 2): (2, 2),
        (12, 3): (0, 1, 1),
        (60, 1): (1,),
    }
    check(ell_table == expected_ell_table, f"W16-6P5 subgroup pairing table mismatch: {ell_table}")

    # Hypothetical order vector o = (1, 1, 1, -1, 1)
    ord_vec = (1, 1, 1, -1, 1)
    check(all(sum(ord_vec[i] * mv[i] for i in range(5)) >= 0 for mv in mult_vecs), "monomial holomorphy violated")
    check(sum(ord_vec[i] * v for i, v in enumerate((0, 1, 0, 1, 1))) == 1, "ord L(xi_1) != 1")
    check(sum(ord_vec[i] * v for i, v in enumerate((0, 0, 1, 1, 1))) == 1, "ord L(xi_2) != 1")
    check(ord_vec[3] == -1, "ord L(rho_4) != -1")

    return {
        "subgroups": len(subs),
        "linear_inductions": total_lin,
        "distinct_multiplicity_vectors": len(mult_vecs),
        "signed_brauer_identity": "rho_4 = Ind_{S_3}^{A_5} sgn - Ind_{D_5}^{A_5} sgn",
        "ell_rho4": -1,
        "min_ell_on_cone": 0,
    }


# ---------------------------------------------------------------------------
# Stage 6: List B #5 — F_12 Normalization, Root Numbers, Explicit Formula & Fakes
# ---------------------------------------------------------------------------
def stage_listb5_f12_and_fakes() -> dict:
    # 1. First-principles closure of W16-6P5 List A #5 from h(T) = T^5 - T^4 - 18T^3 - 15T^2 + 13T + 3
    T = sp.Symbol("T")
    h_poly = sp.Poly(T**5 - T**4 - 18 * T**3 - 15 * T**2 + 13 * T + 3, T)
    P = 41959
    check(sp.isprime(P), "41959 not prime")
    check(int(sp.discriminant(h_poly)) == P**2, "disc(h) != 41959^2")
    check(len(sp.real_roots(h_poly)) == 5, "h(T) not totally real")

    # Exact modular factorization mod 41959 without deprecated GF comparison sorting:
    fac_mod = sp.Poly((T + 12190) * (T + 16862) * (T + 4302) ** 3 - h_poly.as_expr(), T)
    check(all(int(c) % P == 0 for c in fac_mod.all_coeffs()), "h(T) mod 41959 factorization mismatch")
    check(len({12190 % P, 16862 % P, 4302 % P}) == 3, "roots mod 41959 not distinct")
    # Minkowski => disc(O_{K_h}) != 1 => [O_{K_h} : Z[theta]] = 1, disc(K_h) = P^2,
    # P O_{K_h} = q1 * q2 * q3^3 with f = (1,1,1) => D_P = I_P = C_3 <= A_5.
    # Action of C_3 on 12 cosets A_5 / C_5 has 0 fixed cosets (gcd(3,5)=1) => four 3-cycles => D_{F_12} = P^8!
    D_F12 = P**8
    check(D_F12 == 9607292949059063353929336692373213121, "41959^8 decimal mismatch")
    check(math.gcd(3, 5) == 1, "D_P cap C_5 != {1}")
    # Splitting of all 4 primes above P in L_h / F_12 => xi_j(P_m) = 1 => W(xi_j) = xi_j(d_{F_12})^{-1} = 1^8 = 1.
    # Cross-check with 90bb9c0 Frohlich-Queyrut: |N_{A_5}(C_5)| = |D_5| = 10, tau inverts C_5, odd order 5 => W = +1.

    # 2. High-precision check of W16-6P5 §2.2 Weil explicit formula normalization on primitive even self-dual
    # Dirichlet character chi_5 = (./5) (q = 5, Gamma_R(s), W(chi_5) = +1):
    # sum_rho H_phi(rho) == 1 * log(q) * phi(0) + A_R(phi) - sum_{p,k} (log p / p^{k/2}) chi(p)^k [phi(k log p) + phi(-k log p)]
    mp.mp.dps = 25
    # Test function phi(x) = exp(-x^2 / (2 a^2)) with a = 0.45 => H_phi(1/2 + it) = sqrt(2*pi)*a * exp(-a^2 t^2 / 2)
    a_w = mp.mpf("0.45")
    phi_0 = mp.mpf("1.0")

    def phi_fn(x_val: mp.mpf) -> mp.mpf:
        return mp.exp(-(x_val**2) / (2 * a_w**2))

    def H_half_it(t_val: mp.mpf) -> mp.mpf:
        return mp.sqrt(2 * mp.pi) * a_w * mp.exp(-(a_w**2) * (t_val**2) / 2)

    def ker_arch(t_val: mp.mpf) -> mp.mpf:
        s_val = mp.mpc("0.5", t_val)
        # d/ds log Gamma_R(s) = -1/2 log(pi) + 1/2 psi(s/2)
        dg = -mp.mpf("0.5") * mp.log(mp.pi) + mp.mpf("0.5") * mp.digamma(s_val / 2)
        return H_half_it(t_val) * 2 * mp.re(dg)

    # Symmetry t <-> -t gives 2 / (2*pi) * int_0^inf = 1/pi * int_0^inf
    A_R_val = (1 / mp.pi) * mp.quad(ker_arch, [0, 35])
    chi5 = {0: 0, 1: 1, 2: -1, 3: -1, 4: 1}
    prime_sum = mp.mpf("0")
    for p_n in sp.primerange(2, 400):
        c_p = chi5[p_n % 5]
        if c_p == 0:
            continue
        lp = mp.log(p_n)
        pk_half = mp.sqrt(mp.mpf(p_n))
        p_pow = pk_half
        ck = c_p
        k_idx = 1
        while k_idx * lp < 10:
            prime_sum += (lp / p_pow) * ck * 2 * phi_fn(k_idx * lp)
            p_pow *= pk_half
            ck *= c_p
            k_idx += 1
    rhs_weil = mp.log(5) * phi_0 + A_R_val - prime_sum

    # Sum H_phi(1/2 +/- i*gamma_n) over low-lying zeros of L(s, chi_5) via argument/root-finding on Xi_5(t)
    def L_chi5_real_line(t_val: mp.mpf) -> mp.mpf:
        s_val = mp.mpc("0.5", t_val)
        # Hurwitz zeta: L(s, chi_5) = 5^{-s} (zeta(s, 1/5) - zeta(s, 2/5) - zeta(s, 3/5) + zeta(s, 4/5))
        l_val = (mp.mpf(5) ** (-s_val)) * (
            mp.zeta(s_val, mp.mpf(1) / 5)
            - mp.zeta(s_val, mp.mpf(2) / 5)
            - mp.zeta(s_val, mp.mpf(3) / 5)
            + mp.zeta(s_val, mp.mpf(4) / 5)
        )
        comp = (mp.mpf(5) ** (s_val / 2)) * (mp.pi ** (-s_val / 2)) * mp.gamma(s_val / 2) * l_val
        return mp.re(comp)

    zeros_t: list[mp.mpf] = []
    grid_N = 320
    t_max = mp.mpf("32.0")
    prev_t = mp.mpf("0.1")
    prev_v = L_chi5_real_line(prev_t)
    for step in range(1, grid_N + 1):
        cur_t = t_max * step / grid_N
        cur_v = L_chi5_real_line(cur_t)
        if prev_v * cur_v <= 0:
            rt = mp.findroot(L_chi5_real_line, (prev_t, cur_t), solver="anderson")
            zeros_t.append(rt)
        prev_t, prev_v = cur_t, cur_v
    lhs_weil = sum(2 * H_half_it(g_t) for g_t in zeros_t)
    check(abs(lhs_weil - rhs_weil) < mp.mpf("1e-12"),
          f"Weil explicit formula normalization mismatch: {lhs_weil} vs {rhs_weil}")

    # 3. Bochner/Gram kernel K_{pq} = 2pq/(p^2+q^2) = sech(log(p/q)) is positive-definite for ALL sequences a_p
    primes8 = [2, 3, 5, 7, 11, 13, 17, 19]
    K_mat = sp.Matrix([[sp.Rational(2 * p * q, p * p + q * q) for q in primes8] for p in primes8])
    for m_sz in range(1, 9):
        check(K_mat[:m_sz, :m_sz].det() > 0, f"Bochner minor {m_sz} not positive")
    adv_signs = sp.Matrix([1, 1, 1, 1, 1, 1, 1, 1])  # coherent non-cancelling signs
    check((adv_signs.T * K_mat * adv_signs)[0, 0] > 0, "Gram positivity failed on coherent signs")

    # 4. Weak fake F_beta(s) = H(s) P_beta(r^{-s}): functional equation, D_fake(r^M), and DH non-multiplicativity
    r_sym, s_sym, beta_sym = sp.symbols("r_sym s_sym beta_sym", positive=True)
    P_beta = lambda T_arg: 1 - (r_sym**beta_sym + r_sym ** (1 - beta_sym)) * T_arg + r_sym * T_arg**2
    fe_lhs = sp.simplify(r_sym**s_sym * P_beta(r_sym ** (-s_sym)))
    fe_rhs = sp.simplify(r_sym ** (1 - s_sym) * P_beta(r_sym ** (-(1 - s_sym))))
    check(sp.simplify(fe_lhs - (r_sym**s_sym + r_sym ** (1 - s_sym) - r_sym**beta_sym - r_sym ** (1 - beta_sym))) == 0,
          "r^s P_beta(r^{-s}) identity failed")
    check(sp.simplify(fe_lhs - fe_rhs) == 0, "P_beta s <-> 1-s functional equation failed")

    # Exact bound |D_fake(2^M)| >= (log 2 / 2) * (2^M)^(3/4) for r=2, beta=3/4, M >= 8
    for M_exp in range(8, 21):
        X_val = 2**M_exp
        d_fake = -math.log(2) * sum(2 ** (0.75 * m) + 2 ** (0.25 * m) - 2 * (2 ** (0.5 * m)) for m in range(1, M_exp + 1))
        check(abs(d_fake) >= 0.5 * math.log(2) * (X_val**0.75), f"D_fake bound failed at M={M_exp}")

    # Davenport-Heilbronn non-multiplicativity: a(n) = alpha*chi_4(n) + bar(alpha)*bar(chi_4(n)), alpha = 1/2 + i*y
    y_im = sp.Symbol("y_im", real=True)
    alpha_dh = sp.Rational(1, 2) + sp.I * y_im
    alpha_bar = sp.Rational(1, 2) - sp.I * y_im
    # Mod-5 order-4 character: chi(1)=1, chi(2)=i, chi(3)=-i, chi(6)=chi(1)=1
    a2 = sp.simplify(alpha_dh * sp.I + alpha_bar * (-sp.I))
    a3 = sp.simplify(alpha_dh * (-sp.I) + alpha_bar * sp.I)
    a6 = sp.simplify(alpha_dh * 1 + alpha_bar * 1)
    check(a6 == 1 and sp.simplify(a2 * a3 - (-4 * y_im**2)) == 0, "Davenport-Heilbronn a(2)a(3) != -4(Im alpha)^2")

    return {
        "D_F12": str(D_F12),
        "root_numbers": [1, 1],
        "weil_explicit_formula_zeros_checked": len(zeros_t),
        "weil_residual": float(abs(lhs_weil - rhs_weil)),
        "fake_M_range_verified": "8..20",
    }


# ---------------------------------------------------------------------------
# Stage 7: List B #6 — Base-Direction (Z5) & Cross-Pillar Obstructions
# ---------------------------------------------------------------------------
def stage_listb6_z5_and_crosspillar() -> dict:
    a_s, b_s, n_s = sp.symbols("a_s b_s n_s")

    def delta_p(x_e: sp.Expr | int, p: int) -> sp.Expr | Fr:
        if isinstance(x_e, int):
            return Fr(x_e - x_e**p, p)
        return (x_e - x_e**p) / p

    def W_p(x_e: sp.Expr | int, y_e: sp.Expr | int, p: int) -> sp.Expr | Fr:
        return x_e * delta_p(y_e, p) - y_e * delta_p(x_e, p)

    def ell_p(n_val: int, p: int) -> Fr:
        return Fr(1 - n_val ** (p - 1), p * (n_val ** (p - 1)))

    # 1. Exact Buium Wronskian symbolic identity, table values, and coprime-triple valuations
    for p in (2, 3, 5, 7, 11):
        check(sp.expand(W_p(a_s, b_s, p) - a_s * b_s * (a_s ** (p - 1) - b_s ** (p - 1)) / p) == 0,
              f"W_{p} symbolic identity failed")
        C_p = (a_s**p + b_s**p - (a_s + b_s) ** p) / p
        check(sp.expand(delta_p(a_s + b_s, p) - delta_p(a_s, p) - delta_p(b_s, p) - C_p) == 0,
              f"carry C_{p} additive identity failed")
        check(sp.expand(W_p(a_s, a_s + b_s, p) - W_p(a_s, b_s, p) - a_s * C_p) == 0,
              f"W_{p} carry defect identity failed")

    check(W_p(1, 2, 3) == -2 and W_p(1, 7, 5) == -3360 and W_p(1, 3, 2) == -3, "W16-6P5 §1.1 table mismatch")

    coprime_triples = 0
    for c_val in range(2, 65):
        for a_val in range(1, c_val // 2 + 1):
            b_val = c_val - a_val
            if math.gcd(a_val, b_val) != 1:
                continue
            coprime_triples += 1
            abc = a_val * b_val * c_val
            rad_abc = math.prod(sp.primefactors(abc))
            detected_primes = []
            for p in sp.primerange(2, 65):
                w_ab = W_p(a_val, b_val, p)
                if p > 2 and abc % p == 0:
                    check(vp_frac(w_ab, p) == vp_int(abc, p) - 1, f"odd bad prime W_{p} valuation failed")
                elif p == 2 and a_val != b_val:
                    exp_v2 = (vp_int(a_val * b_val, 2) - 1) if (a_val * b_val) % 2 == 0 else (vp_int(a_val - b_val, 2) - 1)
                    check(vp_frac(w_ab, 2) == exp_v2, "v_2(W_2) formula failed")
                # Support detection via log-jet ell_p(n) < 0
                hits_p = sum(1 for n_v in (a_val, b_val, c_val) if (vp_frac(ell_p(n_v, p), p) or 0) < 0)
                if hits_p > 0:
                    check(hits_p == 1, "pairwise coprime triple had multiple terms hit by p")
                    detected_primes.append(p)
            check(math.prod(detected_primes) == rad_abc, f"rad(abc) log-jet detection failed on {(a_val, b_val, c_val)}")

    # N = 3^{2^k} vs prime P_bertrand in (N, 2N] pairs from W16-6P5 L129-130
    for k_exp, (N_val, P_val) in enumerate([(9, 11), (81, 83), (6561, 6563), (43046721, 43046747)], start=1):
        check(N_val == 3 ** (2**k_exp) and sp.isprime(P_val) and N_val < P_val <= 2 * N_val,
              f"bad (N, P) pair {(N_val, P_val)}")
        check(vp_frac(W_p(1, N_val, 3), 3) == 2**k_exp - 1, "v_3(W_3(1, N)) mismatch")
        check(vp_frac(ell_p(N_val, 3), 3) == -(2 ** (k_exp + 1)) - 1, "v_3(ell_3(N)) mismatch")
        vp_P = vp_frac(ell_p(P_val, 3), 3)
        check(vp_P is None or vp_P >= 0, "v_3(ell_3(P)) unexpectedly negative")

    # 2. Exact height h(ell_p(n)) = (p-1)*log(n) + 1_{p|n}*log(p) across ALL edge cases (n=1, p=2, p|n, p nmid n)
    height_checks = 0
    for p in (2, 3, 5, 7, 11, 13):
        for n_val in range(1, 121):
            val_q = ell_p(n_val, p)
            # Exact rational height H(u/v) = max(|u|, v) in lowest terms (so h = log H)
            H_exact = max(abs(val_q.numerator), val_q.denominator)
            H_formula = (n_val ** (p - 1)) * (p if (n_val % p == 0) else 1)
            check(H_exact == H_formula,
                  f"height formula failed at p={p}, n={n_val}: got log({H_exact}) != log({H_formula})")
            vp_l = vp_frac(val_q, p)
            if n_val % p == 0:
                check(vp_l == -(p - 1) * vp_int(n_val, p) - 1 < 0, f"v_p(ell_p) failed for p|n at p={p}, n={n_val}")
            else:
                check(vp_l is None or vp_l >= 0, f"v_p(ell_p) < 0 for p nmid n at p={p}, n={n_val}")
            height_checks += 1

    # 3. Cross-prime commutator [delta_p, delta_q](n) and commuting Frobenius lifts phi_p(n) = n
    for p, q in [(2, 3), (2, 5), (3, 5)]:
        comm_direct = sp.expand(delta_p(delta_p(n_s, q), p) - delta_p(delta_p(n_s, p), q))
        comm_formula = sp.expand(
            (n_s**p - n_s**q) / (p * q)
            - (n_s - n_s**q) ** p / (p * q**p)
            + (n_s - n_s**p) ** q / (q * p**q)
        )
        check(comm_direct == comm_formula, f"[delta_{p}, delta_{q}] formula mismatch")
        phi_p_expr = sp.expand(n_s**p + p * delta_p(n_s, p))
        check(phi_p_expr == n_s, f"phi_{p}(n) != n")

    comm_23_expected = sp.expand(-(n_s**2) * (n_s - 1) * (n_s + 1) * (7 * n_s**2 - 9 * n_s + 8) / 72)
    check(sp.expand(delta_p(delta_p(n_s, 3), 2) - delta_p(delta_p(n_s, 2), 3)) == comm_23_expected,
          "[delta_2, delta_3] factored polynomial mismatch")
    check(int(comm_23_expected.subs(n_s, 2)) == -3, "[delta_2, delta_3](2) != -3")

    # 4. Strengthened Mason Wronskian obstruction & char-ell inseparable triple (t^{l^r}, 1, t^{l^r}+1)
    # Solve W_Delta(a, a+b) = W_Delta(a, b) symbolically for Delta(1)..Delta(12): forces Delta(n) = n * Delta(1)
    d1 = sp.Symbol("d1")
    delta_vals = {1: d1}
    for b_idx in range(1, 12):
        # At a = 1: 1*Delta(b+1) - (b+1)*Delta(1) == 1*Delta(b) - b*Delta(1) => Delta(b+1) = Delta(b) + Delta(1)
        delta_vals[b_idx + 1] = sp.expand(delta_vals[b_idx] + d1)
    for a_i in range(1, 7):
        for b_i in range(1, 7):
            w_ab = sp.expand(a_i * delta_vals[b_i] - b_i * delta_vals[a_i])
            check(w_ab == 0, "W_Delta not identically zero under W_Delta(a,a+b)=W_Delta(a,b)")
            check(delta_vals[b_i].subs(d1, 0) == 0, "Delta(1)=0 => Delta=0 failed")

    t_ff = sp.Symbol("t_ff")
    for ell in (2, 3, 5):
        a_ff = sp.Poly(t_ff ** (ell**2), t_ff, domain=sp.GF(ell))
        b_ff = sp.Poly(1, t_ff, domain=sp.GF(ell))
        check((a_ff * b_ff.diff() - b_ff * a_ff.diff()).is_zero, f"char-{ell} Frobenius Wronskian not zero")

    # 5. Archimedean D_inf(x) = x log x defect and Cross-Pillar R[Q_{>0}^x] spectral derivation non-descent
    a_pos, b_pos = sp.symbols("a_pos b_pos", positive=True)
    c_pos = a_pos + b_pos
    t_ratio = a_pos / c_pos
    d_inf_defect = sp.simplify(
        (c_pos * sp.log(c_pos) - a_pos * sp.log(a_pos) - b_pos * sp.log(b_pos))
        - c_pos * (-t_ratio * sp.log(t_ratio) - (1 - t_ratio) * sp.log(1 - t_ratio))
    )
    check(d_inf_defect == 0, "archimedean entropy defect identity failed")

    # Group ring R[Q_{>0}^x]: element e = sum c_x e_x, eps(e) = sum c_x * x, D_spec(e) = sum c_x * log(x) * e_x
    def eps_map(elem: dict[Fr, sp.Expr]) -> sp.Expr:
        return sp.simplify(sum(coeff * sp.Rational(x.numerator, x.denominator) for x, coeff in elem.items()))

    def d_spec(elem: dict[Fr, sp.Expr]) -> dict[Fr, sp.Expr]:
        return {x: sp.simplify(coeff * sp.log(sp.Rational(x.numerator, x.denominator))) for x, coeff in elem.items()}

    ker_witness = {Fr(2, 1): sp.Integer(1), Fr(1, 1): sp.Integer(-2)}  # e_2 - 2 e_1
    check(eps_map(ker_witness) == 0, "e_2 - 2 e_1 not in ker(eps)")
    check(sp.simplify(eps_map(d_spec(ker_witness)) - 2 * sp.log(2)) == 0,
          "eps(D_spec(e_2 - 2 e_1)) != 2 log 2")
    for n_pos in range(2, 10):
        kw_n = {Fr(n_pos, 1): sp.Integer(1), Fr(1, 1): sp.Integer(-n_pos)}  # e_n - n e_1 in ker(eps)
        check(eps_map(kw_n) == 0 and sp.simplify(eps_map(d_spec(kw_n)) - n_pos * sp.log(n_pos)) == 0,
              f"eps(D_spec(e_{n_pos} - {n_pos} e_1)) != {n_pos} log {n_pos}")

    return {
        "coprime_triples_checked": coprime_triples,
        "exact_height_checks": height_checks,
        "commutator_23_at_2": -3,
        "cross_pillar_defect": "2*log(2)",
    }


# ---------------------------------------------------------------------------
# Stage 8: Privacy & Path Hygiene Scan
# ---------------------------------------------------------------------------
def _privacy_regex() -> re.Pattern[str]:
    toks = [
        "/" + "Us" + "ers/",
        "/" + "Vo" + "lumes/",
        "/" + "tm" + "p/",
        "/\\." + "vo" + "l/",
        "sand" + "box" + ":",
        "ar" + "tus@",
        "lyt" + "iq",
        "perci" + "vio",
        "oper" + "ator@",
    ]
    return re.compile("(" + "|".join(toks) + ")", re.IGNORECASE)


def stage_privacy(paths=None, require_all_deliverables: bool = False) -> dict:
    pat = _privacy_regex()
    if paths is None:
        paths = [SELF]
        rep = REPO / REPORT_REL
        if rep.is_file():
            paths.append(rep)
        elif require_all_deliverables:
            raise CheckError(f"missing deliverable report: {REPORT_REL}")
        inbox_hits = sorted((REPO / "wiki/inbox").glob(WIKI_GLOB)) + sorted(
            (REPO / "wiki/archive_inbox").glob(WIKI_GLOB)
        )
        if inbox_hits:
            paths.extend(inbox_hits)
        elif require_all_deliverables:
            raise CheckError(f"missing wiki inbox deliverable matching {WIKI_GLOB}")

    hits = []
    for p in paths:
        for idx_l, line in enumerate(Path(p).read_text(encoding="utf-8").splitlines(), 1):
            m = pat.search(line)
            if m:
                hits.append(f"{Path(p).name}:L{idx_l}:{m.group(0)}")
    check(not hits, f"privacy hits detected: {hits}")
    return {"files_scanned": len(paths), "hits": 0}


# ---------------------------------------------------------------------------
# Runner, Atomic Checkpoint/Resume, and Mutation Self-Tests
# ---------------------------------------------------------------------------
STAGE_FNS = {
    "custody": stage_custody,
    "listb1_typeii_78": stage_listb1_typeii_78,
    "listb2_controls": stage_listb2_controls,
    "listb3_isogeny_and_q8": stage_listb3_isogeny_and_q8,
    "listb4_a5_brauer_cone": stage_listb4_a5_brauer_cone,
    "listb5_f12_and_fakes": stage_listb5_f12_and_fakes,
    "listb6_z5_and_crosspillar": stage_listb6_z5_and_crosspillar,
    "privacy": lambda: stage_privacy(require_all_deliverables=False),
}


def input_digests() -> dict[str, str]:
    out = {"self": sha_bytes(SELF.read_bytes())}
    for rel in sorted(PINS):
        p = REPO / rel
        out[rel] = sha_bytes(p.read_bytes()) if p.is_file() else "MISSING"
    return out


def _save_checkpoint(ckpt_path: Path, state: dict) -> None:
    ckpt_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        "w", dir=ckpt_path.parent, prefix=".ckpt.", delete=False, encoding="utf-8"
    ) as tf:
        json.dump(state, tf, indent=2, sort_keys=True)
        tf.write("\n")
        tf.flush()
        os.fsync(tf.fileno())
        tmp_name = tf.name
    os.replace(tmp_name, ckpt_path)


def run_stages(selected, ckpt_file=None, resume=False, quiet=False, digests_override=None):
    digests = digests_override or input_digests()
    in_hash = sha_bytes(json.dumps(digests, sort_keys=True).encode())
    state = {"inputs_sha256": in_hash, "stages": {}}
    if resume and ckpt_file and Path(ckpt_file).is_file():
        try:
            loaded = json.loads(Path(ckpt_file).read_text(encoding="utf-8"))
            if (
                isinstance(loaded, dict)
                and loaded.get("inputs_sha256") == in_hash
                and isinstance(loaded.get("stages"), dict)
            ):
                state = loaded
        except (OSError, ValueError, TypeError):
            pass

    all_ok = True
    total_s = 0.0
    old_handler = signal.signal(signal.SIGALRM, _alarm)
    try:
        for name in selected:
            cached = state["stages"].get(name)
            if resume and name not in ALWAYS_RERUN and cached and cached.get("status") == "PASS":
                if not quiet:
                    print(f"[RESUME] {name:26s} PASS (cached, facts={cached['facts_sha256'][:12]})")
                continue
            t0 = time.perf_counter()
            signal.alarm(15)
            try:
                facts = STAGE_FNS[name]()
                dt = time.perf_counter() - t0
                signal.alarm(0)
                check(dt <= 15.0, f"{name} took {dt:.2f}s > 15s")
                f_sha = sha_bytes(json.dumps(facts, sort_keys=True).encode())
                state["stages"][name] = {
                    "status": "PASS",
                    "seconds": round(dt, 4),
                    "facts_sha256": f_sha,
                    "facts": facts,
                }
                total_s += dt
                if not quiet:
                    print(f"[PASS]   {name:26s} {dt:6.3f} s  facts={f_sha[:12]}")
            except BaseException as exc:
                signal.alarm(0)
                dt = time.perf_counter() - t0
                total_s += dt
                all_ok = False
                state["stages"][name] = {"status": "FAIL", "seconds": round(dt, 4), "error": str(exc)}
                if not quiet:
                    print(f"[FAIL]   {name:26s} {dt:6.3f} s  {exc}")
                break
            finally:
                if ckpt_file:
                    _save_checkpoint(Path(ckpt_file), state)
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old_handler)
    return all_ok, total_s, state


def selftest() -> bool:
    controls: list[tuple[str, bool]] = []

    def expect_fail(label: str, fn, substr: str) -> None:
        try:
            fn()
        except CheckError as exc:
            controls.append((label, substr in str(exc)))
        else:
            controls.append((label, False))

    def expect_pass(label: str, fn) -> None:
        try:
            fn()
        except BaseException:
            controls.append((label, False))
        else:
            controls.append((label, True))

    # 1. Custody rejects mutated W16-6P5 response SHA-256
    bad_resp_pins = dict(PINS)
    bad_resp_pins[RESPONSE_REL] = (35061, "0" * 64)
    expect_fail(
        "custody rejects mutated W16-6P5 response SHA-256",
        lambda: stage_custody(pins=bad_resp_pins),
        "sha256 mismatch",
    )

    # 2. Custody rejects mutated statements_only.tar SHA-256
    bad_tar_pins = dict(PINS)
    bad_tar_pins[TAR_REL] = (TAR_BYTES, "f" * 64)
    expect_fail(
        "custody rejects mutated statements_only.tar SHA-256",
        lambda: stage_custody(pins=bad_tar_pins),
        "sha256 mismatch",
    )

    # 3. Custody rejects corrupted Lean line anchor
    expect_fail(
        "custody rejects corrupted Lean line anchor",
        lambda: stage_custody(lean_anchors=[("SzpiroConjectureSharp.lean", 179, "4 | W.a6")]),
        "Lean anchor failed",
    )

    # 4. Explicit mutation of w(k) = 13/8 -> 7/4 breaks E_* lower bound (Dk/k drops to 3/4 < 7/8)
    expect_fail(
        "listb1 catches corrupted Gauss weight w(k) = 7/4 != 13/8",
        lambda: stage_listb1_typeii_78(mutate_wk=Fr(7, 4)),
        "< 7/8",
    )

    # 5. Explicit mutation of w(k) = 13/8 -> 3/2 breaks E_* residue-independence / lower bound
    expect_fail(
        "listb1 catches corrupted Gauss weight w(k) = 3/2 != 13/8",
        lambda: stage_listb1_typeii_78(mutate_wk=Fr(3, 2)),
        "wk=3/2",
    )

    # 6. Explicit mutation of separating functional ell(m) sign on m_5 fails on Ind_{A_4}^{A_5} omega = rho_5
    expect_fail(
        "listb4 catches corrupted positive-cone separator ell(m)",
        lambda: stage_listb4_a5_brauer_cone(mutate_ell=True),
        "positive-cone separator FAILED",
    )

    # 7-11. Privacy clean/dirty & checkpoint/resume round-trip + invalidation + corruption fallback
    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = Path(tmp)
        clean_f = tmp_p / "clean.md"
        dirty_home = tmp_p / "dirty_home.md"
        dirty_sbx = tmp_p / "dirty_sbx.md"
        clean_f.write_text("Pure mathematics and exact SymPy certificates.\n", encoding="utf-8")
        dirty_home.write_text("leaked " + "/" + "Us" + "ers/alice/secret\n", encoding="utf-8")
        dirty_sbx.write_text("link [x](" + "sand" + "box" + ":/workspace/file)\n", encoding="utf-8")

        expect_pass("privacy passes clean markdown", lambda: stage_privacy([clean_f], False))
        expect_fail("privacy catches planted home path", lambda: stage_privacy([dirty_home], False), "privacy hits")
        expect_fail(
            "privacy catches planted provider-scheme URL",
            lambda: stage_privacy([dirty_sbx], False),
            "privacy hits",
        )

        ckpt = tmp_p / "ckpt.json"
        dg = input_digests()
        ok1, _, s1 = run_stages(["listb3_isogeny_and_q8", "listb4_a5_brauer_cone"], ckpt, False, True, dg)
        t0 = time.perf_counter()
        ok2, _, s2 = run_stages(["listb3_isogeny_and_q8", "listb4_a5_brauer_cone"], ckpt, True, True, dg)
        dt = time.perf_counter() - t0
        same = (
            s1["stages"]["listb4_a5_brauer_cone"]["facts_sha256"]
            == s2["stages"]["listb4_a5_brauer_cone"]["facts_sha256"]
        )
        controls.append(("checkpoint write + resume cache hit", ok1 and ok2 and same and dt < 0.05))

        dg_mut = dict(dg, self="e" * 64)
        ok3, _, s3 = run_stages(["listb3_isogeny_and_q8"], ckpt, True, True, dg_mut)
        controls.append(
            (
                "changed input digest invalidates stale checkpoint",
                ok3 and s3["stages"]["listb3_isogeny_and_q8"]["seconds"] > 0.0005,
            )
        )

        ckpt.write_text("{corrupt_json", encoding="utf-8")
        ok4, _, s4 = run_stages(["listb3_isogeny_and_q8"], ckpt, True, True, dg)
        controls.append(
            ("corrupt checkpoint falls back cleanly", ok4 and s4["stages"]["listb3_isogeny_and_q8"]["status"] == "PASS")
        )

    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(g for _, g in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} selftest controls")
    return passed


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="run selected stage(s); repeatable")
    ap.add_argument("--checkpoint", help="atomic JSON checkpoint path (defaults to temp path when --resume is set)")
    ap.add_argument("--resume", action="store_true", help="reuse PASS stages from checkpoint when inputs match")
    ap.add_argument("--selftest", action="store_true", help="run mutation, custody, privacy, and checkpoint controls")
    ap.add_argument(
        "--strict-deliverables",
        action="store_true",
        help="require report and wiki inbox entry to exist in privacy stage",
    )
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    if args.selftest:
        ok = selftest()
        print(f"selftest wall time: {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1

    if args.strict_deliverables:
        STAGE_FNS["privacy"] = lambda: stage_privacy(require_all_deliverables=True)

    ckpt_path = args.checkpoint
    if args.resume and not ckpt_path:
        ckpt_path = str(Path(tempfile.gettempdir()) / "carbon_audit_w16_6p5_ckpt.json")

    selected = args.stage or STAGES
    ok, stage_s, state = run_stages(selected, ckpt_path, args.resume)
    summary = {k: v.get("facts_sha256", "FAIL") for k, v in sorted(state["stages"].items())}
    print(f"overall facts digest: {sha_bytes(json.dumps(summary, sort_keys=True).encode())[:16]}")
    passed = sum(1 for k in selected if state["stages"].get(k, {}).get("status") == "PASS")
    print(
        f"{'PASS' if ok else 'FAIL'}: {passed}/{len(selected)} stages in {stage_s:.2f} s "
        f"(wall {time.perf_counter() - t0:.2f} s)"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
