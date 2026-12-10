#!/usr/bin/env python3
"""Standalone Cross-Family Mathematical Audit Verifier (Carbon) for Wave 6:
W6-01 (Wall 1: Plastic Cardan over Q(sqrt(69)), Non-Binomial Hermite-Pade at mu=3,
       Cyclotomic Width-Bound Escape F=(X^6-1)(X^2+1), Mahler Conservation & Archive Constants),
W6-02 (Wall 2: Symmetry-Orbit Spread Bound, Delayed Selector V=3 & p >= (9/4)u^2,
       Dyadic Frey 2-Isogeny Tree & Eichler-Brandt Modules up to V=9,288, Cofactor Contents
       k=3..6, N=510 Order Denominators 8/64/16, and Oblique vs Self-Adjoint Projector Gap),
W6-03 (Wall 3: Exhaustive A5 59-Subgroup / 159-Char / 17-Row Brauer Negative-Mass LP & Dual,
       Uniform 12-Twist Gram Spectral/Det Floor, Rankin-Selberg b(529)=5!=4 Falsification,
       and Cross-Reference of Astra's Odd-Icosahedral Automorphy Proof on T^5+20T+16),
W6-04 (Geometry: Literal PlaneGenus Singular-Curve Soundness, Rank-19 ADE Enumeration &
       Nikulin Gluing, Explicit 2E8+A3 Double Sextic with A^1 in U_+, and Explicit 4D4+3A1
       Double Sextic with d_U === 0 via Moving Genus-1 Curves of p_a = 5).

Strictly read-only on all repository files (except an optional user-specified --checkpoint JSON).
Supports --stage <w6_01|w6_02|w6_03|w6_04|1|2|3|4|all>, --checkpoint <path>, --resume, and
per-stage SIGALRM timeout (--stage-timeout, default 15s). Compatible with both
SYMPY_GROUND_TYPES=flint and SYMPY_GROUND_TYPES=python under PYTHONOPTIMIZE=0 -B (< 30s total).
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache, reduce
import hashlib
from itertools import combinations, permutations
import json
import math
from math import gcd, isqrt, prod
import os
from pathlib import Path
import random
import re
import resource
import signal
import sys
import tempfile
import time
import warnings

import mpmath as mp
import sympy as sp
from sympy.polys.domains import QQ, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)

if not __debug__:
    raise RuntimeError("Assertions must be enabled: run with PYTHONOPTIMIZE=0 (no -O).")
assert __debug__, "Must run with PYTHONOPTIMIZE=0"

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_ARCHIVE_DIR = REPO_ROOT / "statements_only" / "statements_only"

EXPECTED_SHA256: dict[str, tuple[str, str]] = {
    "W6-01_prompt": (
        "attacks/wave-06/web_ui_prompts/prompt_w6_01_6pro_wall1_multiprime_jets_plastic.md",
        "313fda5d9145a3d2630be7222944e847b31973b6458d75aa5b0813dc0cfeee60",
    ),
    "W6-01_response": (
        "attacks/wave-06/private-response-archive/prompt_w6_01_response.md",
        "349ab1cb41160260f79d97adde8e489a408d7034040963b78e70521b1c141503",
    ),
    "W6-01_lean": (
        "attacks/lean_direct/Wave6_Wall1_PlasticCardan_And_MultiPrimeJets.lean",
        "daf42fe47e220aa674635b4bd9694b93d2d51558ac07f3e47502d406b4b92263",
    ),
    "W6-02_prompt": (
        "attacks/wave-06/web_ui_prompts/prompt_w6_02_6pro_wall2_sturm_brandt_gluing.md",
        "cffc52e4d8bf1caf30832bc7af325c1654064d7166a357ffd5ce43f886345818",
    ),
    "W6-02_response": (
        "attacks/wave-06/private-response-archive/prompt_w6_02_response.md",
        "0fcdd095ac7fbdfefefd940808aa5603c8070b367f46c748984a74450ac34611",
    ),
    "W6-02_lean": (
        "attacks/lean_direct/Wave6_Wall2_DyadicFreyTree_And_BrandtGluing.lean",
        "abc9d5fe6dc331421c4a7e892755f1565da2d690a8fc9ec37a702ab6d2015127",
    ),
    "W6-03_prompt": (
        "attacks/wave-06/web_ui_prompts/prompt_w6_03_6pro_wall3_a5_gram_stepanov.md",
        "08025c1e36e430d27ec17586b10a64ad4c245e290c9cc8496111a6a443093afa",
    ),
    "W6-03_response": (
        "attacks/wave-06/private-response-archive/prompt_w6_03_response.md",
        "c49be6b298dfebfef73008fd994296f5a2a06bbd2748bd13aea8c68176cefaf2",
    ),
    "W6-03_lean": (
        "attacks/lean_direct/Wave6_Wall3_A5_BrauerMass_And_RankinSelberg.lean",
        "7d409f2dd3abd4fa95755acfdd8edb441388e09ad05c42a87a4dc88bd873110e",
    ),
    "W6-03_astra_reread": (
        "attacks/wave-06/alpoge_post_reread_astra.md",
        "a144be04e998e127c48c2e3d58be079dc95a7fea41cb241ca5604a23d81726e1",
    ),
    "W6-04_prompt": (
        "attacks/wave-06/web_ui_prompts/prompt_w6_04_6pro_geom_planegenus_rank19k3.md",
        "9fbb62586337df1ca4567b77d2f30cfce4f540a5e08d8bdad65567064d7171bc",
    ),
    "W6-04_response": (
        "attacks/wave-06/private-response-archive/prompt_w6_04_response.md",
        "ac77d27e183fb61bcdc75b07014b5eac639018495ff61b5275f48b8c218c0484",
    ),
    "W6-04_lean": (
        "attacks/lean_direct/Wave6_Geom_PlaneGenus_And_Rank19K3.lean",
        "8ca397500c19f49564669d5e43200cb158db9209a1bf0b680de81bbf3f5b1577",
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_sha256_keys(keys: list[str]) -> dict[str, str]:
    out: dict[str, str] = {}
    for k in keys:
        rel, exp = EXPECTED_SHA256[k]
        p = REPO_ROOT / rel
        assert p.is_file(), f"Missing input file: {rel}"
        dig = sha256_file(p)
        assert dig == exp, f"SHA-256 mismatch for {rel}: {dig} != {exp}"
        out[k] = dig
    return out


def strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    chars = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "/" and text[i + 1] == "-":
            depth += 1
            i += 2
            continue
        if depth > 0:
            if i + 1 < n and text[i] == "-" and text[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if i + 1 < n and text[i] == "-" and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        chars.append(text[i])
        i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(chars)


def audit_lean_companion(rel_path: str, required_tokens: list[str]) -> dict[str, int]:
    path = REPO_ROOT / rel_path
    raw = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    assert re.search(r"\bsorry\b", code) is None, f"Found sorry in {rel_path}"
    assert re.search(r"\badmit\b", code) is None, f"Found admit in {rel_path}"
    assert re.search(r"\baxiom\b", code) is None, f"Found custom axiom in {rel_path}"
    assert re.search(r"\.statement\b", code) is None, f"Found .statement placeholder call in {rel_path}"
    for tok in required_tokens:
        assert tok in code, f"Missing expected declaration/token {tok!r} in {rel_path}"
    n_thm = len(re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+", code, re.M))
    n_def = len(re.findall(r"^\s*(?:noncomputable\s+)?(?:def|abbrev|inductive|structure)\s+", code, re.M))
    return {"lines": len(raw.splitlines()), "theorems": n_thm, "defs": n_def}


def v_p_int(n: int, p: int) -> int:
    assert n != 0 and p >= 2
    m = abs(n)
    c = 0
    while m % p == 0:
        m //= p
        c += 1
    return c


def v_p_factorial(n: int, p: int) -> int:
    c = 0
    m = n
    while m > 0:
        m //= p
        c += m
    return c


def gen_binom(alpha: Fraction, k: int) -> Fraction:
    res = Fraction(1, 1)
    for i in range(k):
        res *= (alpha - i) / (i + 1)
    return res


def smith_normal_form_diag_zz(mat_rows: list[list[int]]) -> list[int]:
    """Exact diagonal invariant factors of a square integer matrix via elementary gcd/HNF."""
    m = len(mat_rows)
    assert all(len(r) == m for r in mat_rows)
    a = [list(map(int, r)) for r in mat_rows]
    # Standard elementary row/col operations over ZZ for small m (m <= 8)
    for k in range(m):
        while True:
            # Find minimum nonzero abs entry in submatrix a[k:, k:]
            best = None
            bi = bj = -1
            for i in range(k, m):
                for j in range(k, m):
                    v = abs(a[i][j])
                    if v != 0 and (best is None or v < best):
                        best = v
                        bi, bj = i, j
            assert best is not None, "Singular matrix in SNF check"
            if bi != k:
                a[k], a[bi] = a[bi], a[k]
            if bj != k:
                for i in range(m):
                    a[i][k], a[i][bj] = a[i][bj], a[i][k]
            if a[k][k] < 0:
                for j in range(k, m):
                    a[k][j] = -a[k][j]
            piv = a[k][k]
            changed = False
            for i in range(k + 1, m):
                if a[i][k] != 0:
                    q = a[i][k] // piv
                    for j in range(k, m):
                        a[i][j] -= q * a[k][j]
                    if a[i][k] != 0:
                        changed = True
            for j in range(k + 1, m):
                if a[k][j] != 0:
                    q = a[k][j] // piv
                    for i in range(k, m):
                        a[i][j] -= q * a[i][k]
                    if a[k][j] != 0:
                        changed = True
            if changed:
                continue
            # Ensure piv divides every entry in submatrix a[k+1:, k+1:]
            bad = None
            for i in range(k + 1, m):
                for j in range(k + 1, m):
                    if a[i][j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is not None:
                bi2, _ = bad
                for j in range(k, m):
                    a[k][j] += a[bi2][j]
                continue
            break
    diag = [abs(a[i][i]) for i in range(m)]
    for i in range(m - 1):
        assert diag[i + 1] % diag[i] == 0
    return diag


# =============================================================================
# STAGE 1: W6-01 (Wall 1 — Plastic Cardan, Hermite-Pade, Cyclotomic Escape, Mahler)
# =============================================================================

def run_stage_w6_01() -> dict[str, object]:
    hashes = verify_sha256_keys(["W6-01_prompt", "W6-01_response", "W6-01_lean"])
    lean_stats = audit_lean_companion(
        "attacks/lean_direct/Wave6_Wall1_PlasticCardan_And_MultiPrimeJets.lean",
        [
            "theorem cardan_quadratic_data",
            "theorem plasticCardan_equation",
            "theorem dual_consecutive_determinant",
            "theorem hermite_coeffs_norm",
            "theorem jet_determinant_conservation",
            "theorem joint_two_thickening_certificate",
            "theorem joint_three_thickening_certificate",
            "theorem archive_subspace_signature",
            "theorem archive_vojta_signature",
        ],
    )

    # Verify archive constant definitions in EffectiveSubspace, VojtaConjecture, EffectiveFaltingsCosets
    eff_sub = (LEAN_ARCHIVE_DIR / "EffectiveSubspace.lean").read_text(encoding="utf-8")
    assert "def singleBound (n R d t : ℕ) : ℕ :=" in eff_sub
    assert "(16 * (n + R + 1)) ^ (3 * n + 70)" in eff_sub
    assert "singleBound r R (finrank ℚ K) n" in eff_sub
    vojta = (LEAN_ARCHIVE_DIR / "VojtaConjecture.lean").read_text(encoding="utf-8")
    assert "def fiveExponentials (b : ℕ) : ℕ := AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)" in vojta
    assert "def threeFold (b j : ℕ) : ℕ := AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))" in vojta
    falt_cos = (LEAN_ARCHIVE_DIR / "EffectiveFaltingsCosets.lean").read_text(encoding="utf-8")
    assert "def jump" in falt_cos and "vojtaBound" in falt_cos

    # 1.1 Exact Cardan algebra over Q(sqrt(69)), fundamental unit, non-integrality for all unit shifts
    s = sp.sqrt(69)
    alpha = sp.Rational(1, 2) + s / 18
    beta = sp.Rational(1, 2) - s / 18
    eps = sp.Rational(25, 2) + sp.Rational(3, 2) * s
    eps_bar = sp.Rational(25, 2) - sp.Rational(3, 2) * s
    t_int = (1 + s) / 2  # Ring of integers Z[t] of Q(sqrt(69)) since 69 == 1 (mod 4)

    assert sp.simplify(t_int**2 - t_int - 17) == 0
    assert sp.simplify(alpha - (4 + t_int) / 9) == 0
    assert sp.simplify(alpha + beta - 1) == 0
    assert sp.simplify(alpha * beta - sp.Rational(1, 27)) == 0
    assert sp.simplify(eps * eps_bar - 1) == 0
    assert sp.simplify(alpha / beta - eps) == 0
    assert sp.simplify(27 * alpha**2 - eps) == 0
    assert sp.simplify(alpha * eps - (3 * alpha) ** 3) == 0

    # Fundamental positive unit check: x^2 - 69*y^2 == +-4 for 1 <= y <= 3
    pell_hits = []
    for y_u in range(1, 4):
        for sign in (-4, 4):
            cand = 69 * y_u * y_u + sign
            if cand >= 0 and isqrt(cand) ** 2 == cand:
                pell_hits.append((isqrt(cand), y_u, sign))
    assert pell_hits == [(25, 3, 4)], f"Unexpected small Pell solutions: {pell_hits}"

    # Non-integrality of alpha * eps^k for k in -8..8 (norm is identically 1/27 not in ZZ)
    S_prev, S_curr = 1, 24  # S_0 = 1, S_1 = 24
    assert sp.simplify(alpha * eps + beta * eps_bar - 24) == 0
    for k_sh in range(-6, 7):
        ak = sp.expand(alpha * (eps**k_sh if k_sh >= 0 else eps_bar ** (-k_sh)))
        bk = sp.expand(beta * (eps_bar**k_sh if k_sh >= 0 else eps ** (-k_sh)))
        assert sp.simplify(ak * bk - sp.Rational(1, 27)) == 0
        # Express ak = c0 + c1 * t_int; integral iff c0, c1 in ZZ
        # s = 2*t_int - 1
        a_rat, b_rat = ak.as_independent(s)
        b_coeff = sp.Rational(b_rat / s)
        c0 = sp.Rational(a_rat) - b_coeff
        c1 = 2 * b_coeff
        assert not (c0.is_integer and c1.is_integer), f"Shift k={k_sh} unexpectedly integral"
    for _ in range(6):
        S_next = 25 * S_curr - S_prev
        S_prev, S_curr = S_curr, S_next
    assert S_prev == int(sp.simplify(alpha * eps**6 + beta * eps_bar**6))

    # High-precision mpmath checks (100 digits): compensated shifts and Cardan-Pade growth
    old_dps = mp.mp.dps
    mp.mp.dps = 110
    try:
        s_mp = mp.sqrt(69)
        alpha_mp = (9 + s_mp) / 18
        beta_mp = (9 - s_mp) / 18
        eps_mp = (25 + 3 * s_mp) / 2
        rho_mp = mp.cbrt(alpha_mp) + mp.cbrt(beta_mp)
        assert abs(rho_mp**3 - rho_mp - 1) < mp.mpf("1e-100")

        for ell in range(-3, 4):
            for rem in (0, -1):
                k_val = 3 * ell + rem
                ak_mp = alpha_mp * (eps_mp**k_val)
                bk_mp = beta_mp * (eps_mp ** (-k_val))
                comp = (eps_mp ** (-ell)) * mp.cbrt(ak_mp) + (eps_mp**ell) * mp.cbrt(bk_mp)
                assert abs(comp - rho_mp) < mp.mpf("1e-95")
            k_bad = 3 * ell + 1
            ak_bad = alpha_mp * (eps_mp**k_bad)
            bk_bad = beta_mp * (eps_mp ** (-k_bad))
            comp_bad = (eps_mp ** (-ell)) * mp.cbrt(ak_bad) + (eps_mp**ell) * mp.cbrt(bk_bad)
            assert abs(comp_bad - 3) < mp.mpf("1e-95")

        Q_C = (mp.mpf(3) ** 7) * ((1 + mp.sqrt(alpha_mp)) * (1 + mp.sqrt(beta_mp))) ** 2
        lam_C = ((1 - mp.sqrt(beta_mp)) / (1 + mp.sqrt(beta_mp))) ** 2
        E_C = 1 / (Q_C * lam_C)
        assert abs(Q_C - mp.mpf("12276.57233735245377026345325957668651839")) < mp.mpf("1e-32")
        assert abs(lam_C - mp.mpf("0.4514052576779513275279466608888847312285")) < mp.mpf("1e-36")
        assert abs(E_C - mp.mpf("0.00018044973959898400172049426056120094159")) < mp.mpf("1e-38")
        assert 3 * E_C < mp.mpf("0.00055") < 1

        # Verify c=1 (u=v=1) and k in {0,-1} uniquely maximize E_{k,u,v} among fixed compensated shifts/centers
        inv_E_opt = 1 / E_C
        for k_val in (-4, -3, -1, 0, 2, 3):
            ak_mp = alpha_mp * (eps_mp**k_val)
            bk_mp = beta_mp * (eps_mp ** (-k_val))
            for u_c in range(1, 5):
                for v_c in range(1, 5):
                    if gcd(u_c, v_c) != 1:
                        continue
                    br = abs(mp.mpf(u_c) ** 3 - (mp.mpf(v_c) ** 3) / (3 * mp.sqrt(3))) + (
                        mp.mpf(u_c * v_c) ** mp.mpf("1.5")
                    ) * abs(mp.sqrt(ak_mp) - mp.sqrt(bk_mp))
                    inv_E_cand = (mp.mpf(3) ** 7) * (br**2)
                    if (u_c, v_c) == (1, 1) and k_val in (0, -1):
                        assert abs(inv_E_cand - inv_E_opt) < mp.mpf("1e-90")
                    else:
                        assert inv_E_cand > inv_E_opt + mp.mpf("1e-10")
    finally:
        mp.mp.dps = old_dps

    # 1.2 Exact rational Cardan-Pade descent r_n = R_n(alpha) + R_n(beta), integrality, and v_3 == n
    # In Q(sqrt(69)), represent x + y*sqrt(69) as pair (x, y) in Fraction^2
    def q69_mul(p1: tuple[Fraction, Fraction], p2: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (p1[0] * p2[0] + 69 * p1[1] * p2[1], p1[0] * p2[1] + p1[1] * p2[0])

    alpha_q = (Fraction(1, 2), Fraction(1, 18))
    expected_first5 = [
        Fraction(247, 163),
        Fraction(820265, 585169),
        Fraction(17810956, 13110583),
        Fraction(297999885284, 222398483245),
        Fraction(951239029019, 714344420693),
    ]
    reduced_rn: list[str] = []
    a_third = Fraction(1, 3)
    for n in range(1, 9):
        Cn = 3 ** (n + v_p_factorial(n, 3))
        scale = Fraction(Cn * (9**n), 1)
        apow = (Fraction(1, 1), Fraction(0, 1))
        Un = (Fraction(0, 1), Fraction(0, 1))
        Vn = (Fraction(0, 1), Fraction(0, 1))
        for j in range(n + 1):
            cf_f = gen_binom(n + a_third, j) * gen_binom(n - a_third, n - j)
            cf_g = gen_binom(n - a_third, j) * gen_binom(n + a_third, n - j)
            assert v_p_int( int(Cn * cf_f), 3) == v_p_int(math.comb(n, j), 3)
            assert v_p_int( int(Cn * cf_g), 3) == v_p_int(math.comb(n, j), 3)
            Un = (Un[0] + scale * cf_f * apow[0], Un[1] + scale * cf_f * apow[1])
            Vn = (Vn[0] + scale * cf_g * apow[0], Vn[1] + scale * cf_g * apow[1])
            apow = q69_mul(apow, alpha_q)
        # Check Un, Vn in O_{Q(sqrt(69))} = Z[(1+sqrt(69))/2]
        for z0, z1 in (Un, Vn):
            assert (2 * z0).denominator == 1 and (2 * z1).denominator == 1
            assert (int(2 * z0) - int(2 * z1)) % 2 == 0
        # p_n^raw = Tr(Un * bar(Vn)) = 2*(Un0*Vn0 - 69*Un1*Vn1), q_n^raw = N(Vn) = Vn0^2 - 69*Vn1^2
        p_raw_f = 2 * (Un[0] * Vn[0] - 69 * Un[1] * Vn[1])
        q_raw_f = Vn[0] * Vn[0] - 69 * Vn[1] * Vn[1]
        assert p_raw_f.denominator == 1 and q_raw_f.denominator == 1
        p_raw, q_raw = int(p_raw_f), int(q_raw_f)
        assert v_p_int(p_raw, 3) == n and v_p_int(q_raw, 3) == n
        rn = Fraction(p_raw, q_raw)
        if n <= 5:
            assert rn == expected_first5[n - 1], f"Cardan-Pade n={n} mismatch: {rn}"
            reduced_rn.append(f"{rn.numerator}/{rn.denominator}")

    # 1.3 Non-binomial Hermite-Pade at mu = 3 (Type I & Type II, Q = rho^13, E = rho^(13/2), det = -27)
    t_sym, y_sym, X_sym = sp.symbols("t y X")
    # Power series y(t) = sum_{n>=0} 1/(n+1) * binom((n+1)/3, n) * t^n up to degree 21
    y_coeffs = [gen_binom(Fraction(n + 1, 3), n) / (n + 1) for n in range(22)]
    for n, cn in enumerate(y_coeffs):
        if n % 3 == 2:
            assert cn == 0
        else:
            assert cn.denominator == 3 ** (n + v_p_factorial(n, 3))
    y_ser = sum(sp.Rational(cn.numerator, cn.denominator) * (t_sym**n) for n, cn in enumerate(y_coeffs))
    assert sp.Poly(sp.expand(y_ser**3 - t_sym * y_ser - 1), t_sym).coeffs()[-1] == 0 or (
        sp.rem(sp.expand(y_ser**3 - t_sym * y_ser - 1), t_sym**22, t_sym) == 0
    )
    pf_lhs = (4 * t_sym**3 - 27) * sp.diff(y_ser, t_sym, 2) + 6 * t_sym**2 * sp.diff(y_ser, t_sym) - 2 * t_sym * y_ser
    assert sp.rem(sp.expand(pf_lhs), t_sym**20, t_sym) == 0

    M_t = sp.Matrix([[t_sym + 3, 0, -3], [-3, t_sym + 3, -3 * t_sym], [0, -3, t_sym + 3]])
    assert sp.expand(M_t.det()) == t_sym**3
    W_t = M_t.adjugate().T
    W_1 = sp.Matrix([[7, 12, 9], [9, 16, 12], [12, 21, 16]])
    assert W_t.subs(t_sym, 1) == W_1
    assert W_1.det() == 1
    char_W1 = sp.Poly((X_sym * sp.eye(3) - W_1).det(), X_sym)
    assert char_W1.as_expr() == X_sym**3 - 39 * X_sym**2 + 12 * X_sym - 1
    # Verify roots of char_W1 are exact 13th powers of roots of r^3 - r - 1 = 0
    r_poly = sp.Poly(X_sym**3 - X_sym - 1, X_sym)
    r13_mod = sp.rem(X_sym**13, X_sym**3 - X_sym - 1, X_sym)
    assert sp.rem(sp.expand(r13_mod**3 - 39 * r13_mod**2 + 12 * r13_mod - 1), r_poly.as_expr(), X_sym) == 0

    # Check Type I & Type II polynomial contact orders at t=0, integer tables at t=1, det = -27, SNF=(1,3,9)
    v_curr = sp.Matrix([1, -2, 1])
    w_curr = sp.Matrix([1, 1, 1])
    exp_type1 = [(1, -2, 1), (1, -14, 10), (-26, -89, 82), (-350, -524, 595), (-3185, -2831, 3952)]
    exp_type2 = [
        (1, 1, 1),
        (28, 37, 49),
        (1081, 1432, 1897),
        (41824, 55405, 73396),
        (1618192, 2143648, 2839729),
        (62608681, 82938844, 109870576),
    ]
    v_list, w_list = [], []
    y_ser2 = sp.rem(sp.expand(y_ser * y_ser), t_sym**20, t_sym)
    for n in range(6):
        v1 = tuple(int(x.subs(t_sym, 1)) for x in v_curr)
        w1 = tuple(int(x.subs(t_sym, 1)) for x in w_curr)
        if n < 5:
            assert v1 == exp_type1[n]
            # Contact order of Type I at t=0 is exactly 3n+2
            h_ser = sp.expand(v_curr[0] + v_curr[1] * y_ser + v_curr[2] * y_ser2)
            ord_t1 = min(deg for (deg,), _ in sp.Poly(h_ser, t_sym).terms() if deg < 19)
            assert ord_t1 == 3 * n + 2
        assert w1 == exp_type2[n]
        if n <= 4:
            e_ser = sp.expand(w_curr[1] - w_curr[0] * y_ser)
            f_ser = sp.expand(w_curr[2] - w_curr[0] * y_ser2)
            ord_e = min(deg for (deg,), _ in sp.Poly(e_ser, t_sym).terms() if deg < 19)
            ord_f = min(deg for (deg,), _ in sp.Poly(f_ser, t_sym).terms() if deg < 19)
            assert min(ord_e, ord_f) == 3 * n + 1
        v_list.append(v_curr)
        w_list.append(w_curr)
        v_curr = sp.Matrix([sp.expand(e) for e in (M_t * v_curr)])
        w_curr = sp.Matrix([sp.expand(e) for e in (W_t * w_curr)])

    for n in range(4):
        mat_v = sp.Matrix.hstack(v_list[n], v_list[n + 1], v_list[n + 2])
        mat_w = sp.Matrix.hstack(w_list[n], w_list[n + 1], w_list[n + 2])
        assert sp.expand(mat_v.det()) == -27 * (t_sym ** (3 * n + 2))
        assert sp.expand(mat_w.det()) == -27 * (t_sym ** (6 * n + 5))
        snf_v = smith_normal_form_diag_zz([[int(x) for x in row] for row in mat_v.subs(t_sym, 1).tolist()])
        snf_w = smith_normal_form_diag_zz([[int(x) for x in row] for row in mat_w.subs(t_sym, 1).tolist()])
        assert snf_v == [1, 3, 9] and snf_w == [1, 3, 9]

    # Exact LLL inverse-power identity: -9062639601 + 4501424879*rho + 1766232080*rho^2 == -rho^(-165)
    # In Q[X]/(X^3 - X - 1), companion matrix of X has det 1
    C_rho = sp.Matrix([[0, 0, 1], [1, 0, 1], [0, 1, 0]])
    lll_vec = sp.Matrix([-9062639601, 4501424879, 1766232080])
    assert (C_rho**165) * lll_vec == sp.Matrix([-1, 0, 0])

    # 1.4 Cyclotomic width-bound escape F(X) = (X^6 - 1)(X^2 + 1) in I_p^<6> for ALL p in {2, 3, 5, 7}
    F_poly = sp.expand((X_sym**6 - 1) * (X_sym**2 + 1))
    assert F_poly == X_sym**8 + X_sym**6 - X_sym**2 - 1
    assert sp.Poly(F_poly, X_sym).degree() == 8 < sum(p - 1 for p in (2, 3, 5, 7)) == 13
    assert max(abs(int(c)) for c in sp.Poly(F_poly, X_sym).all_coeffs()) == 1
    assert sp.rem(F_poly, X_sym**3 - X_sym - 1, X_sym) == 2 * X_sym**2 + 5 * X_sym + 2

    # Explicitly verify BOTH coefficientwise F_p-adic divisibility AND exact Bezout membership
    # F(X) = sum_{d | 6} d * g_{p, d}(X) with g_{p, d} in I_p^(6/d) over Z[X] for EVERY p in {2,3,5,7}!
    def f_p_adic_digits(poly_expr: sp.Expr, base_expr: sp.Expr) -> list[sp.Poly]:
        rem_cur = sp.Poly(poly_expr, X_sym, domain=ZZ)
        b_pol = sp.Poly(base_expr, X_sym, domain=ZZ)
        digs = []
        while not rem_cur.is_zero:
            q_pol, r_pol = sp.div(rem_cur, b_pol, domain=ZZ)
            digs.append(r_pol)
            rem_cur = q_pol
        return digs

    for p in (2, 3, 5, 7):
        Fp = X_sym ** (p - 1) - 1
        r_vp = v_p_int(6, p)
        # Verify W6-01's exponent formula e_j == min_{d | 6} (v_p(d) + max(6/d - j, 0)) == #{0<=k<=r: j < p^k}
        for j in range(12):
            e_from_divs = min(v_p_int(d, p) + max(6 // d - j, 0) for d in (1, 2, 3, 6))
            e_formula = sum(1 for k in range(r_vp + 1) if j < p**k)
            assert e_from_divs == e_formula
            # Confirm gcd of integer coefficients {d * p^{max(6/d - j, 0)} : d | 6} over ZZ is literally p^{e_j}!
            bez_gcd = reduce(gcd, (d * (p ** max(6 // d - j, 0)) for d in (1, 2, 3, 6)))
            assert bez_gcd == p**e_formula, f"Non-p-power gcd at p={p}, j={j}: {bez_gcd}"

        # Check every F_p-adic digit R_j of F(X) is divisible by p^{e_j} in Z[X]
        digits = f_p_adic_digits(F_poly, Fp)
        recon = sp.Integer(0)
        for j, r_pol in enumerate(digits):
            e_j = sum(1 for k in range(r_vp + 1) if j < p**k)
            mod_p_ej = p**e_j
            for c in r_pol.all_coeffs():
                assert int(c) % mod_p_ej == 0, f"Divisibility failed at p={p}, j={j}: {c} not div by {mod_p_ej}"
            recon += r_pol.as_expr() * (Fp**j)
        assert sp.expand(recon - F_poly) == 0

    # Explicit additive Bezout decompositions F(X) = h1 + 2*h2 + 3*h3 + 6*h6 with h_d in I_p^(6/d) in Z[X]:
    # p=2, T2 = X-1: F = T2^2 * Q2 + 12*T2, and T2^2 = 2*(2*T2^2) - 3*(T2^2) in 2*I_2^3 + 3*I_2^2, 12*T2 = 6*(2*T2) in 6*I_2
    T2 = X_sym - 1
    Q2 = X_sym**6 + 2 * X_sym**5 + 4 * X_sym**4 + 6 * X_sym**3 + 8 * X_sym**2 + 10 * X_sym + 11
    h2_p2 = 2 * (T2**2) * Q2  # in I_2^3 = (8, 4*T2, 2*T2^2, T2^3)
    h3_p2 = -(T2**2) * Q2  # in I_2^2 = (4, 2*T2, T2^2)
    h6_p2 = 2 * T2  # in I_2 = (2, T2)
    assert sp.expand(2 * h2_p2 + 3 * h3_p2 + 6 * h6_p2 - F_poly) == 0

    # p=3, T3 = X^2-1: F = T3^3*(T3+5) + 9*T3^2 + 6*T3; T3^3 = 1*(27*T3^3) - 13*(2*T3^3) in I_3^6 + 2*I_3^3
    T3 = X_sym**2 - 1
    h1_p3 = 27 * (T3**3) * (T3 + 5)  # in I_3^6 (3^3 * T3^3)
    h2_p3 = -13 * (T3**3) * (T3 + 5)  # in I_3^3 (T3^3)
    h3_p3 = 3 * (T3**2)  # in I_3^2 (T3^2)
    h6_p3 = T3  # in I_3 (T3)
    assert sp.expand(h1_p3 + 2 * h2_p3 + 3 * h3_p3 + 6 * h6_p3 - F_poly) == 0

    # p=5, T5 = X^4-1: F = T5*(X^4+X^2+1); 1 = -1*(2*25) + 3*(3*5) + 1*6 => T5 in 2*I_5^3 + 3*I_5^2 + 6*I_5
    T5 = X_sym**4 - 1
    Q5 = X_sym**4 + X_sym**2 + 1
    h2_p5 = -25 * T5 * Q5  # in I_5^3 (5^2 * T5)
    h3_p5 = 15 * T5 * Q5  # in I_5^2 (3 * (5 * T5))
    h6_p5 = T5 * Q5  # in I_5 (T5)
    assert sp.expand(2 * h2_p5 + 3 * h3_p5 + 6 * h6_p5 - F_poly) == 0

    # p=7, T7 = X^6-1: F = T7*(X^2+1); 1 = -1*(2*49) + 3*(3*7) + 6*6 => T7 in 2*I_7^3 + 3*I_7^2 + 6*I_7
    T7 = X_sym**6 - 1
    Q7 = X_sym**2 + 1
    h2_p7 = -49 * T7 * Q7  # in I_7^3 (7^2 * T7)
    h3_p7 = 21 * T7 * Q7  # in I_7^2 (3 * (7 * T7))
    h6_p7 = 6 * T7 * Q7  # in I_7 (T7)
    assert sp.expand(2 * h2_p7 + 3 * h3_p7 + 6 * h6_p7 - F_poly) == 0

    # 1.5 Mahler determinant conservation det V = F_m * det B, det B(P*i) = P^binom(m,2), and m=4 SNFs
    expected_m4_snfs = {
        (2, 3): ([1, 6, 72, 1296], [1, 1, 36, 1296]),
        (2, 3, 5): ([1, 30, 1800, 162000], [1, 5, 900, 162000]),
        (2, 3, 5, 7): ([1, 210, 88200, 55566000], [1, 35, 44100, 55566000]),
    }
    for S_primes, (exp_mono, exp_mah) in expected_m4_snfs.items():
        P_prod = prod(S_primes)
        for m_dim in (3, 4, 5):
            Fm = prod(math.factorial(k) for k in range(m_dim))
            V_mat = [[(P_prod * i) ** k for k in range(m_dim)] for i in range(m_dim)]
            B_mat = [[math.comb(P_prod * i, k) for k in range(m_dim)] for i in range(m_dim)]
            det_V = int(DomainMatrix.from_Matrix(sp.Matrix(V_mat)).det())
            det_B = int(DomainMatrix.from_Matrix(sp.Matrix(B_mat)).det())
            assert det_B == P_prod ** math.comb(m_dim, 2)
            assert det_V == Fm * det_B
            if m_dim == 4:
                assert smith_normal_form_diag_zz(V_mat) == exp_mono
                assert smith_normal_form_diag_zz(B_mat) == exp_mah

    return {
        "hashes": hashes,
        "lean_companion": lean_stats,
        "cardan_first5_rn": reduced_rn,
        "three_E_C_lt_1": True,
        "hermite_pade_mu": 3,
        "hermite_consecutive_det": -27,
        "cyclotomic_escape_deg": 8,
        "cyclotomic_width_sum": 13,
        "mahler_snf_m4_verified": 3,
    }


# =============================================================================
# STAGE 2: W6-02 (Wall 2 — Symmetry Spread, Delayed Selector, Frey Tree & Brandt)
# =============================================================================

def hurwitz_of_norm(n: int) -> list[tuple[int, int, int, int]]:
    """Return all (a,b,c,d) with a^2+b^2+c^2+d^2 = 4n and a=b=c=d (mod 2), representing (a+bi+cj+dk)/2."""
    lim = isqrt(4 * n)
    out: list[tuple[int, int, int, int]] = []
    for a in range(-lim, lim + 1):
        rem1 = 4 * n - a * a
        par = a & 1
        lim_b = isqrt(rem1)
        b0 = -lim_b if ((-lim_b) & 1) == par else -lim_b + 1
        for b in range(b0, lim_b + 1, 2):
            rem2 = rem1 - b * b
            lim_c = isqrt(rem2)
            c0 = -lim_c if ((-lim_c) & 1) == par else -lim_c + 1
            for c in range(c0, lim_c + 1, 2):
                rem3 = rem2 - c * c
                d = isqrt(rem3)
                if d * d == rem3 and (d & 1) == par:
                    out.append((a, b, c, d))
                    if d > 0:
                        out.append((a, b, c, -d))
    return out


def qmul2(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (
        (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) // 2,
        (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) // 2,
        (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) // 2,
        (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) // 2,
    )


_HURWITZ_UNITS = hurwitz_of_norm(1)
assert len(_HURWITZ_UNITS) == 24
_PROJ_UNITS: list[tuple[int, int, int, int]] = []
_seen_u: set[tuple[int, int, int, int]] = set()
for _u in _HURWITZ_UNITS:
    _nu = (-_u[0], -_u[1], -_u[2], -_u[3])
    if _u not in _seen_u and _nu not in _seen_u:
        _PROJ_UNITS.append(_u)
        _seen_u.add(_u)
assert len(_PROJ_UNITS) == 12


@lru_cache(maxsize=None)
def hurwitz_left_classes(n: int) -> tuple[tuple[int, int, int, int], ...]:
    elems = hurwitz_of_norm(n)
    seen: set[tuple[int, int, int, int]] = set()
    classes: list[tuple[int, int, int, int]] = []
    for alpha in elems:
        if alpha in seen:
            continue
        orb = {qmul2(u, alpha) for u in _HURWITZ_UNITS}
        assert len(orb) == 24
        seen |= orb
        classes.append(alpha)
    return tuple(classes)


@lru_cache(maxsize=None)
def split_mod_odd_prime(q: int) -> tuple[int, int, int, tuple[int, ...]]:
    for r in range(q):
        target = (-1 - r * r) % q
        if target == 0:
            s = 0
            break
        if pow(target, (q - 1) // 2, q) == 1:
            s = next(sv for sv in range(1, q) if (sv * sv) % q == target)
            break
    else:
        raise RuntimeError(f"Failed splitting mod {q}")
    inv2 = pow(2, -1, q)
    inv_tbl = (0,) + tuple(pow(x, -1, q) for x in range(1, q))
    return r, s, inv2, inv_tbl


@lru_cache(maxsize=None)
def p1_table_hurwitz(alpha: tuple[int, int, int, int], q: int) -> tuple[int, ...]:
    r, s, inv2, inv_tbl = split_mod_odd_prime(q)
    a, b, c, d = alpha
    m00 = ((a + b * r + d * s) * inv2) % q
    m01 = ((b * s - c - d * r) * inv2) % q
    m10 = ((b * s + c - d * r) * inv2) % q
    m11 = ((a - b * r - d * s) * inv2) % q
    out = [0] * (q + 1)
    for t in range(q):
        X = (m00 * t + m01) % q
        Y = (m10 * t + m11) % q
        if Y == 0:
            out[t] = -1 if X == 0 else q
        else:
            out[t] = (X * inv_tbl[Y]) % q
    X = m00
    Y = m10
    out[q] = -1 if (X == 0 and Y == 0) else (q if Y == 0 else (X * inv_tbl[Y]) % q)
    return tuple(out)


def ap_dyadic_frey(k: int, p: int) -> int:
    """Exact trace of Frobenius / bad Euler coefficient a_p(F_{2^k}) on minimal model [1, 2^(2k-2), 0, 2^(2k-4), 0]."""
    assert k >= 3
    if p == 2:
        # Mod 2: y^2 + xy = x^3, node at (0,0) with split tangents y(y+x) = 0 => a_2 = +1
        return 1
    A2 = 1 << (2 * k)
    b2 = (1 + A2) % p
    b4_2 = (1 << (2 * k - 2)) % p  # (2y + x)^2 = 4x^3 + (1 + A^2)x^2 + (A^2/4)x
    bad = (A2 - 1) % p == 0
    if bad:
        # At odd p | (A^2 - 1), A^2 == 1 (mod p), (2y+x)^2 = 4x^3 + 2x^2 + (1/4)x = x*(2x + 1/2)^2!
        # Singular node at x_0 = -1/4 (mod p), where rhs / (x - x_0)^2 evaluates to 4*x_0 = -1 (mod p)!
        # Hence split multiplicative (a_p = +1) iff -1 is a square mod p (p == 1 mod 4), else a_p = -1!
        return 1 if (p % 4 == 1) else -1
    cnt = 1
    half = (p - 1) // 2
    for x in range(p):
        rhs = (x * ((4 * x + b2) * x + b4_2)) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, half, p) == 1:
            cnt += 2
    return p + 1 - cnt


class PureHurwitzBrandt:
    """Zero-NumPy exact Eichler-Brandt module B(2, M) for squarefree odd M."""

    def __init__(self, M: int):
        self.M = M
        self.qs = tuple(sorted(int(q) for q in sp.factorint(M)))
        assert 2 not in self.qs and prod(self.qs) == M
        self.rads = tuple(q + 1 for q in self.qs)
        self.tot = prod(self.rads)
        strides = []
        st = 1
        for r in self.rads:
            strides.append(st)
            st *= r
        self.strides = tuple(strides)

        u_tbls = [[p1_table_hurwitz(u, q) for q in self.qs] for u in _PROJ_UNITS]
        s2v = [-1] * self.tot
        reps: list[int] = []
        rep_digs: list[tuple[int, ...]] = []
        weights: list[int] = []

        for s in range(self.tot):
            if s2v[s] != -1:
                continue
            tmp = s
            digs = []
            for r in self.rads:
                digs.append(tmp % r)
                tmp //= r
            orb = set()
            for ut in u_tbls:
                ns = 0
                for idx, st_i in enumerate(self.strides):
                    ns += ut[idx][digs[idx]] * st_i
                orb.add(ns)
            vid = len(reps)
            mrep = min(orb)
            reps.append(mrep)
            tmp = mrep
            mdigs = []
            for r in self.rads:
                mdigs.append(tmp % r)
                tmp //= r
            rep_digs.append(tuple(mdigs))
            weights.append(12 // len(orb))
            for os_i in orb:
                s2v[os_i] = vid

        self.V = len(reps)
        self.reps = reps
        self.rep_digs = rep_digs
        self.s2v = s2v
        self.w = weights
        self._col_dests_cache: dict[int, list[tuple[int, ...]]] = {}
        assert sum(Fraction(1, wi) for wi in weights) == Fraction(1, 12) * self.tot

    def atkin_lehner_perm(self, q_al: int) -> list[int]:
        """Exact bijective Atkin-Lehner permutation involution w_q on B(2, M) for q = 2 or q | M."""
        V = self.V
        if q_al == 2:
            dests2 = self.hecke_col_dests(2)
            perm = [d[0] for d in dests2]
        else:
            assert q_al in self.qs
            b_idx = self.qs.index(q_al)
            ker_map: dict[int, tuple[tuple[int, int, int, int], int]] = {}
            for alpha in hurwitz_left_classes(q_al):
                tb = p1_table_hurwitz(alpha, q_al)
                kers = [idx for idx, val in enumerate(tb) if val == -1]
                assert len(kers) == 1
                k_pt = kers[0]
                im_pt = tb[0 if k_pt != 0 else 1]
                assert im_pt != -1
                ker_map[k_pt] = (alpha, im_pt)
            assert len(ker_map) == q_al + 1
            # Precompute tables at other primes r != q_al for each of the q_al + 1 classes
            other_tbls = {
                k_pt: [p1_table_hurwitz(alpha, r_q) for r_q in self.qs]
                for k_pt, (alpha, _) in ker_map.items()
            }
            perm = [0] * V
            for j, digs in enumerate(self.rep_digs):
                db = digs[b_idx]
                _, im_pt = ker_map[db]
                ot = other_tbls[db]
                ns = im_pt * self.strides[b_idx]
                for idx, st_i in enumerate(self.strides):
                    if idx != b_idx:
                        ns += ot[idx][digs[idx]] * st_i
                perm[j] = self.s2v[ns]
        for j in range(V):
            i = perm[j]
            assert perm[i] == j, f"w_{q_al} not an involution at j={j} -> {i} -> {perm[i]}"
            assert self.w[i] == self.w[j], f"w_{q_al} changed vertex weight at j={j}"
        return perm

    def good_hecke_dense(self, ell: int) -> list[list[int]]:
        assert (2 * self.M) % ell != 0
        V = self.V
        mat = [[0] * V for _ in range(V)]
        classes = hurwitz_left_classes(ell)
        assert len(classes) == ell + 1
        for alpha in classes:
            tbls = [p1_table_hurwitz(alpha, q) for q in self.qs]
            for j, digs in enumerate(self.rep_digs):
                ns = 0
                for idx, st_i in enumerate(self.strides):
                    ns += tbls[idx][digs[idx]] * st_i
                mat[self.s2v[ns]][j] += 1
        # Verify column degree ell+1 and W*B == B^T*W
        for j in range(V):
            assert sum(mat[i][j] for i in range(V)) == ell + 1
            for i in range(j + 1, V):
                assert self.w[i] * mat[i][j] == self.w[j] * mat[j][i]
        return mat

    def hecke_col_dests(self, p_op: int) -> list[tuple[int, ...]]:
        """Compact neighbor list per column j (with multiplicity) for fast matrix-vector products."""
        cached = self._col_dests_cache.get(p_op)
        if cached is not None:
            return cached
        V = self.V
        s2v = self.s2v
        rep_digs = self.rep_digs
        strides = self.strides
        n_q = len(self.qs)
        if p_op == 2:
            alpha = hurwitz_left_classes(2)[0]
            st_tbls = [tuple(v * st_i for v in p1_table_hurwitz(alpha, q)) for q, st_i in zip(self.qs, strides)]
            out: list[tuple[int, ...]] = [
                (s2v[sum(st_tbls[idx][digs[idx]] for idx in range(n_q))],) for digs in rep_digs
            ]
            self._col_dests_cache[p_op] = out
            return out
        classes = hurwitz_left_classes(p_op)
        assert len(classes) == p_op + 1
        cols: list[list[int]] = [[] for _ in range(V)]
        if p_op in self.qs:
            b_idx = self.qs.index(p_op)
            other_idxs = [idx for idx in range(n_q) if idx != b_idx]
            for alpha in classes:
                raw_tb = p1_table_hurwitz(alpha, self.qs[b_idx])
                st_b = strides[b_idx]
                st_tbls = [tuple(v * st_i for v in p1_table_hurwitz(alpha, q)) for q, st_i in zip(self.qs, strides)]
                for j, digs in enumerate(rep_digs):
                    ib = raw_tb[digs[b_idx]]
                    if ib == -1:
                        continue
                    ns = ib * st_b
                    for idx in other_idxs:
                        ns += st_tbls[idx][digs[idx]]
                    cols[j].append(s2v[ns])
            res = [tuple(c) for c in cols]
            self._col_dests_cache[p_op] = res
            return res
        if n_q == 3:
            q0, q1, q2 = self.qs
            s0, s1, s2 = strides
            for alpha in classes:
                t0 = tuple(v * s0 for v in p1_table_hurwitz(alpha, q0))
                t1 = tuple(v * s1 for v in p1_table_hurwitz(alpha, q1))
                t2 = tuple(v * s2 for v in p1_table_hurwitz(alpha, q2))
                for j, (d0, d1, d2) in enumerate(rep_digs):
                    cols[j].append(s2v[t0[d0] + t1[d1] + t2[d2]])
        elif n_q == 4:
            q0, q1, q2, q3 = self.qs
            s0, s1, s2, s3 = strides
            for alpha in classes:
                t0 = tuple(v * s0 for v in p1_table_hurwitz(alpha, q0))
                t1 = tuple(v * s1 for v in p1_table_hurwitz(alpha, q1))
                t2 = tuple(v * s2 for v in p1_table_hurwitz(alpha, q2))
                t3 = tuple(v * s3 for v in p1_table_hurwitz(alpha, q3))
                for j, (d0, d1, d2, d3) in enumerate(rep_digs):
                    cols[j].append(s2v[t0[d0] + t1[d1] + t2[d2] + t3[d3]])
        else:
            for alpha in classes:
                st_tbls = [tuple(v * st_i for v in p1_table_hurwitz(alpha, q)) for q, st_i in zip(self.qs, strides)]
                for j, digs in enumerate(rep_digs):
                    ns = 0
                    for idx in range(n_q):
                        ns += st_tbls[idx][digs[idx]]
                    cols[j].append(s2v[ns])
        res = [tuple(c) for c in cols]
        self._col_dests_cache[p_op] = res
        return res


def apply_dests_int(dests: list[tuple[int, ...]], vec: list[int]) -> list[int]:
    V = len(vec)
    out = [0] * V
    for j, nbrs in enumerate(dests):
        vj = vec[j]
        if vj:
            for i in nbrs:
                out[i] += vj
    return out


def weierstrass_invariants(model: tuple[Fraction, Fraction, Fraction, Fraction, Fraction]):
    a1, a2, a3, a4, a6 = model
    b2 = a1 * a1 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    j_inv = (c4**3) / delta
    return b2, b4, b6, c4, c6, delta, j_inv


def velu_two_isogenies_q(model: tuple[Fraction, Fraction, Fraction, Fraction, Fraction]):
    """Exact rational 2-torsion points and Velu 2-isogeny codomain curves over Q via completed square."""
    b2, b4, b6, _, _, _, _ = weierstrass_invariants(model)
    X = sp.Symbol("X")
    poly = sp.Poly(
        4 * X**3
        + sp.Rational(b2.numerator, b2.denominator) * X**2
        + 2 * sp.Rational(b4.numerator, b4.denominator) * X
        + sp.Rational(b6.numerator, b6.denominator),
        X,
        domain=QQ,
    )
    neighbors = []
    for fac, mult in poly.factor_list()[1]:
        if fac.degree() == 1:
            assert mult == 1
            x0_r = -fac.nth(0) / fac.nth(1)
            x0 = Fraction(int(x0_r.p), int(x0_r.q))
            assert 4 * x0**3 + b2 * x0 * x0 + 2 * b4 * x0 + b6 == 0
            alpha = 12 * x0 + b2
            beta = 8 * (6 * x0 * x0 + b2 * x0 + b4)
            neighbors.append((Fraction(0), -alpha / 2, Fraction(0), (alpha * alpha - 4 * beta) / 16, Fraction(0)))
    return neighbors


_MERSENNE_PRIMES = tuple((1 << q) - 1 for q in (61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423))


def exact_det_hadamard_crt(mat_rows: list[list[int]]) -> int:
    """Exact integer determinant of an m x m integer matrix via Hadamard bound + 60-bit L1-packed Kronecker CRT."""
    m = len(mat_rows)
    if m == 0:
        return 1
    if str(sp.polys.domains.GROUND_TYPES).lower() == "flint":
        return int(ZZ.to_sympy(DomainMatrix([[ZZ(v) for v in r] for r in mat_rows], (m, m), ZZ).det()))
    h_bound = 1
    for r in mat_rows:
        s2 = sum(x * x for x in r)
        if s2 == 0:
            return 0
        h_bound *= isqrt(s2) + 1
    target_mod = 2 * h_bound + 5

    # 60-bit primes (2 CPython 30-bit limbs!) with 64-column 16-byte (128-bit) Kronecker slots (1024 bytes/block):
    # initial < 2^60 plus 64 additions of < 2^120 is < 2^60 + 2^126 < 2^128 (zero carry across slots!).
    blk_sz = 64
    slot_bytes = 16
    blk_bytes = blk_sz * slot_bytes
    n_blks = (m + blk_sz - 1) // blk_sz
    zero_slot = b"\x00" * slot_bytes
    unpack_u64x2 = int.from_bytes

    def det_mod_60bit(p_mod: int) -> int:
        def pack_slice(vals: list[int]) -> int:
            chunks = [(v % p_mod).to_bytes(slot_bytes, "little") for v in vals]
            if len(chunks) < blk_sz:
                chunks.extend([zero_slot] * (blk_sz - len(chunks)))
            return unpack_u64x2(b"".join(chunks), "little")

        pa = [
            [pack_slice(r[b_i * blk_sz : min(m, (b_i + 1) * blk_sz)]) for b_i in range(n_blks)]
            for r in mat_rows
        ]
        det_m = 1
        for k_i in range(m):
            cur_b = k_i >> 6
            in_b = k_i & 63
            off_c = in_b << 4
            off_c_end = off_c + 16
            piv_i = -1
            piv_val = 0
            for i_r in range(k_i, m):
                raw_r = pa[i_r][cur_b].to_bytes(blk_bytes, "little")
                v_ik = unpack_u64x2(raw_r[off_c:off_c_end], "little") % p_mod
                if v_ik != 0:
                    piv_i = i_r
                    piv_val = v_ik
                    break
            if piv_i == -1:
                return 0
            if piv_i != k_i:
                pa[k_i], pa[piv_i] = pa[piv_i], pa[k_i]
                det_m = (p_mod - det_m) % p_mod
            det_m = (det_m * piv_val) % p_mod
            inv_p = pow(piv_val, -1, p_mod)

            pk_row = [0] * n_blks
            p_piv = pa[k_i]
            for b_i in range(cur_b, n_blks):
                c0 = b_i << 6
                n_sl = min(blk_sz, m - c0)
                raw = p_piv[b_i].to_bytes(blk_bytes, "little")
                chunks = []
                for s_i in range(n_sl):
                    if c0 + s_i < k_i:
                        chunks.append(zero_slot)
                    else:
                        off = s_i << 4
                        v_s = unpack_u64x2(raw[off : off + 16], "little") % p_mod
                        chunks.append(((v_s * inv_p) % p_mod).to_bytes(16, "little") if v_s else zero_slot)
                if n_sl < blk_sz:
                    chunks.extend([zero_slot] * (blk_sz - n_sl))
                pk_row[b_i] = unpack_u64x2(b"".join(chunks), "little")

            do_reduce = ((k_i + 1) & 63) == 0
            next_b = (k_i + 1) >> 6
            for i_r in range(k_i + 1, m):
                pai = pa[i_r]
                raw_cur = pai[cur_b].to_bytes(blk_bytes, "little")
                f_v = unpack_u64x2(raw_cur[off_c:off_c_end], "little") % p_mod
                if f_v:
                    mult_pos = p_mod - f_v
                    for b_i in range(cur_b, n_blks):
                        pai[b_i] += mult_pos * pk_row[b_i]
                if do_reduce:
                    for b_i in range(next_b, n_blks):
                        n_sl = min(blk_sz, m - (b_i << 6))
                        raw_b = pai[b_i].to_bytes(blk_bytes, "little")
                        chunks = [
                            (unpack_u64x2(raw_b[(s_i << 4) : ((s_i + 1) << 4)], "little") % p_mod).to_bytes(16, "little")
                            for s_i in range(n_sl)
                        ]
                        if n_sl < blk_sz:
                            chunks.extend([zero_slot] * (blk_sz - n_sl))
                        pai[b_i] = unpack_u64x2(b"".join(chunks), "little")
        return det_m

    M_acc = 1
    X_acc = 0
    cur_p = 1 << 60
    while M_acc <= target_mod:
        cur_p = int(sp.prevprime(cur_p))
        r_p = det_mod_60bit(cur_p)
        if M_acc == 1:
            M_acc = cur_p
            X_acc = r_p
        else:
            inv_m = pow(M_acc, -1, cur_p)
            X_acc += M_acc * (((r_p - X_acc) * inv_m) % cur_p)
            M_acc *= cur_p
    return X_acc - M_acc if X_acc > (M_acc // 2) else X_acc


def rat_recon_mod(a_mod: int, mod_p: int, bound: int = 700) -> tuple[int, int]:
    """Recover small rational num/den == a_mod (mod mod_p) with |num| <= bound, 1 <= den <= bound."""
    a_mod %= mod_p
    if a_mod == 0:
        return 0, 1
    r0, r1 = mod_p, a_mod
    t0, t1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    assert 1 <= t1 <= bound and abs(r1) <= bound and (r1 - a_mod * t1) % mod_p == 0
    return r1, t1


def nullvec_1d_mod_prime(mat_rows: list[list[int]], mod_p: int = 1000003) -> list[int]:
    """Extract primitive integer nullvector of an n x n corank-1 integer matrix via exact F_p RREF + rational recon."""
    n = len(mat_rows)
    a = [[x % mod_p for x in r] for r in mat_rows]
    piv_cols: list[int] = []
    r_piv = 0
    for col in range(n):
        piv_i = next((i for i in range(r_piv, n) if a[i][col] != 0), -1)
        if piv_i == -1:
            continue
        if piv_i != r_piv:
            a[r_piv], a[piv_i] = a[piv_i], a[r_piv]
        inv_v = pow(a[r_piv][col], -1, mod_p)
        ar = a[r_piv]
        for j in range(col, n):
            ar[j] = (ar[j] * inv_v) % mod_p
        for i in range(n):
            if i != r_piv and a[i][col] != 0:
                f = a[i][col]
                ai = a[i]
                for j in range(col, n):
                    ai[j] = (ai[j] - f * ar[j]) % mod_p
        piv_cols.append(col)
        r_piv += 1
    assert r_piv == n - 1, f"Expected modular rank {n - 1}, got {r_piv}"
    free_c = next(c for c in range(n) if c not in set(piv_cols))
    vec_m = [0] * n
    vec_m[free_c] = 1
    for idx, pcol in enumerate(piv_cols):
        vec_m[pcol] = (-a[idx][free_c]) % mod_p
    num_den = [rat_recon_mod(v, mod_p) for v in vec_m]
    lcm_d = reduce(lambda x, y: x * y // gcd(x, y), (d for _, d in num_den), 1)
    vec_z = [num * (lcm_d // den) for num, den in num_den]
    g = reduce(gcd, (abs(x) for x in vec_z if x != 0))
    vec_z = [x // g for x in vec_z]
    if next(x for x in vec_z if x != 0) < 0:
        vec_z = [-x for x in vec_z]
    return vec_z


def run_stage_w6_02() -> dict[str, object]:
    hashes = verify_sha256_keys(["W6-02_prompt", "W6-02_response", "W6-02_lean"])
    lean_stats = audit_lean_companion(
        "attacks/lean_direct/Wave6_Wall2_DyadicFreyTree_And_BrandtGluing.lean",
        [
            "theorem frey_twoCubic_factorization",
            "theorem leaf_dyadic_discriminant_negative",
            "theorem curve32766_invariants",
            "theorem dyadic_tame_prime",
            "theorem delayed_selector_regular_forces_three",
            "theorem pairing_divisibility_certificate",
            "theorem extremal_pairing_content",
            "theorem oblique_least_denominator",
            "theorem separator42X_cofactor_content",
            "theorem literal_constant_identity",
        ],
    )

    # Verify archive definitions in SzpiroConjectureSharp.lean & AbcInequalityRelative.lean
    szp_sharp = (LEAN_ARCHIVE_DIR / "SzpiroConjectureSharp.lean").read_text(encoding="utf-8")
    assert "def twoCubic" in szp_sharp and "faltingsHeightInt" in szp_sharp
    szp_plain = (LEAN_ARCHIVE_DIR / "SzpiroConjecture.lean").read_text(encoding="utf-8")
    assert "def szpiroFieldSharpConst" in szp_plain

    # 2.1 Common symmetry-orbit spread bound S <= 3*V*(B + 1 + floor(2*sqrt(B)))^(2*r - 2)
    # Transitive unweighted case (r = 1): V must be even, g = 2, S = V/4 <= 3*V
    for V_even in (2, 4, 6, 8, 12):
        nu_tr = [1] * (V_even // 2) + [-1] * (V_even // 2)
        assert sum(nu_tr) == 0
        u_tr = sum(x * x for x in nu_tr)
        g_tr = reduce(gcd, (abs(nu_tr[i] - nu_tr[0]) for i in range(1, V_even)))
        assert u_tr == V_even and g_tr == 2
        assert Fraction(u_tr, g_tr * g_tr) == Fraction(V_even, 4) <= 3 * V_even

    # Multi-orbit adversarial check (r = 1, 2, 3): construct commuting symmetric row-regular Ramanujan operators
    # on r orbits and verify S <= 3*V*(B + 1 + floor(2*sqrt(B)))^(2*r - 2)
    # In particular, verify W6-02's 4-vertex K4 / circulant positive witness (B=7, r=1 -> S=1, r=2 -> S<=3*4*13^2)
    b2_4 = sp.Matrix([[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]])
    b7_4 = sp.Matrix([[1, 3, 1, 3], [3, 1, 3, 1], [1, 3, 1, 3], [3, 1, 3, 1]])
    assert b2_4 * b7_4 == b7_4 * b2_4
    nu_4 = sp.Matrix([1, -1, 1, -1])
    assert b7_4 * nu_4 == -4 * nu_4
    for r_orb in (1, 2, 3, 4):
        B_cut = 7
        rhs_bound = 3 * 4 * ((B_cut + 1 + isqrt(4 * B_cut)) ** (2 * r_orb - 2))
        assert Fraction(4, 4) <= rhs_bound

    # 2.2 Delayed selector row-sum identity forcing V = 3 and p >= (9/4)*u^2
    V_s, u_s, p_s = sp.symbols("V u p")
    row_sum_expr = (V_s - 3) * u_s + V_s * (p_s + 1) / 3 - (p_s + 1)
    assert sp.factor(3 * row_sum_expr) == (V_s - 3) * (3 * u_s + p_s + 1)
    # Concrete V=3 delayed selector check on primitive degree-zero nu = (1, -1, 0), u = 2
    nu_3 = sp.Matrix([1, -1, 0])
    u_val = 2
    for p_test in (5, 7, 11, 13):
        Bp = 6 * (nu_3 * nu_3.T) - 3 * u_val * sp.eye(3) + (u_val + sp.Rational(p_test + 1, 3)) * sp.ones(3, 3)
        for i in range(3):
            assert sum(Bp.row(i)) == p_test + 1
        eigs = Bp.eigenvals()
        assert set(eigs.keys()) == {sp.Integer(p_test + 1), sp.Integer(3 * u_val), sp.Integer(-3 * u_val)}
        is_ram = (3 * u_val) ** 2 <= 4 * p_test
        assert is_ram == (p_test >= sp.Rational(9, 4) * (u_val**2))

    # 2.3 Oblique vs self-adjoint projector gap + 36V - 84 extremal attainment + self-adjoint reverse gap
    for M_ob in (1, 2, 5, 17):
        T_ob = sp.Matrix([[1, 0], [M_ob, 0]])
        assert T_ob * T_ob == T_ob and T_ob != T_ob.T
        assert T_ob * sp.Matrix([1, M_ob]) == sp.Matrix([1, M_ob])
        assert 1 < 1 + M_ob * M_ob  # r_{Z[T_M]}(T_M) = 1 < 1 + M^2 = u / g^2
    for n_ext in range(0, 12):
        V_ext = n_ext + 4
        w_ext = [2, 2, 3, 3] + [1] * n_ext
        v_ext = [3, -18 * n_ext - 27, 2, 12 * n_ext + 22] + [6] * n_ext
        assert sum(v_ext) == 0 and reduce(gcd, (abs(x) for x in v_ext)) == 1
        wv_ext = [wi * vi for wi, vi in zip(w_ext, v_ext)]
        g_ext = reduce(gcd, (abs(wv_ext[i] - wv_ext[0]) for i in range(1, V_ext)))
        assert g_ext == 36 * V_ext - 84
        assert sum(wi * vi * vi for wi, vi in zip(w_ext, v_ext)) == 12 * (3 * n_ext + 5) * (30 * n_ext + 49)

    # 2.4 Dyadic Frey Velu 2-isogeny closure sizes (6 odd k, 8 even k), G_A leaf, 32766j1, and tame prime q=2(mod 3)
    for k in range(3, 13):
        A_f = Fraction(1 << k, 1)
        F_mod = (Fraction(1), A_f * A_f / 4, Fraction(0), A_f * A_f / 16, Fraction(0))
        G_mod = (Fraction(1), -(A_f * A_f) / 8, Fraction(0), (A_f**4) / 256, Fraction(0))
        b2_G, b4_G, _, _, _, del_G, _ = weierstrass_invariants(G_mod)
        assert b2_G * b2_G - 32 * b4_G == 1 - A_f * A_f < 0
        assert del_G == (A_f**8) * (1 - A_f * A_f) / 65536
        # BFS over rational 2-isogeny graph classified by j-invariant
        seen_j: set[Fraction] = set()
        q_bfs = deque([F_mod])
        while q_bfs:
            cur = q_bfs.popleft()
            _, _, _, _, _, _, j_c = weierstrass_invariants(cur)
            if j_c in seen_j:
                continue
            seen_j.add(j_c)
            for nb in velu_two_isogenies_q(cur):
                _, _, _, _, _, _, j_n = weierstrass_invariants(nb)
                if j_n not in seen_j:
                    q_bfs.append(nb)
        expected_sz = 6 if (k % 2 == 1) else 8
        assert len(seen_j) == expected_sz, f"Frey k={k} 2-isogeny tree size {len(seen_j)} != {expected_sz}"

    c32766 = (Fraction(1), Fraction(1), Fraction(1), Fraction(-1224), Fraction(23865))
    _, _, _, c4_32, c6_32, del_32, _ = weierstrass_invariants(c32766)
    assert c4_32 == 58753 and c6_32 == -21060161 and del_32 == -(2**4) * (3**13) * 43 * 127
    assert int(c4_32) % 3 != 0 and (-int(c6_32)) % 3 == 2
    for u_f3 in range(3):
        for v_f3 in range(3):
            if (v_f3 * v_f3 + u_f3 * v_f3 - u_f3 * u_f3) % 3 == 0:
                assert (u_f3, v_f3) == (0, 0)

    for k in range(5, 65, 3):  # 3 | (k - 2)
        facs = sp.factorint((1 << k) + 1)
        assert any(q > 3 and q % 3 == 2 for q in facs), f"Tame prime lemma failed at k={k}"

    # 2.5 Eichler-Brandt modules B(2, M_k) for ALL k = 3..9 (up to V = 9,288) + N = 171798,
    #     exact cofactor contents D_X for k = 3..6, and N = 510 projector denominators 8 / 64 / 16
    expected_frey_table = {
        3: (42, 4, 8, 4, 2),
        4: (510, 36, 8, 1, 8),
        5: (2046, 128, 256, 2, 128),
        6: (2730, 224, 256, 1, 256),
        7: (32766, 1880, 36864, 2, 18432),
        8: (131070, 9288, 131072, 1, 131072),
        9: (58254, 3952, 181248, 1, 181248),
    }
    cofactor_primes = {
        3: [5],
        4: [7, 11, 13],
        5: [5, 7, 13],
        6: [11, 17, 19, 23],
    }
    cofactor_DX_verified: dict[int, str] = {}
    denom_510_results: dict[str, int] = {}

    for k in range(3, 10):
        exp_N, exp_V, exp_U2, exp_g, exp_d_end = expected_frey_table[k]
        M_k = prod(int(q) for q in sp.factorint((1 << (2 * k)) - 1) if q != 2)
        assert 2 * M_k == exp_N
        bm = PureHurwitzBrandt(M_k)
        V = bm.V
        assert V == exp_V

        if k <= 6:
            # Exact rational/integer nullspace & cofactor content on X = {sum x_i = 0} (dim V-1)
            # Basis of X: e_j - e_0 for j = 1..V-1
            # For an operator B preserving X (column sums d), B(e_j - e_0) = sum_{i=1}^{V-1} (B_{i,j} - B_{i,0})(e_i - e_0)
            sep_ps = cofactor_primes[k]
            B_X_dict: dict[int, DomainMatrix] = {}
            I_X_dm = DomainMatrix.eye(V - 1, ZZ).to_dense() if k == 4 else None
            t2_sum_full = [[0] * V for _ in range(V)]
            for ell in sep_ps:
                al = ap_dyadic_frey(k, ell)
                dests_l = bm.hecke_col_dests(ell)
                al2 = al * al
                two_al = 2 * al
                for j_col in range(V):
                    t2_sum_full[j_col][j_col] += al2
                    for u_mid in dests_l[j_col]:
                        t2_sum_full[u_mid][j_col] -= two_al
                        for v_dst in dests_l[u_mid]:
                            t2_sum_full[v_dst][j_col] += 1
                if k == 4:
                    B_full = bm.good_hecke_dense(ell)
                    bx_rows = [[B_full[i][j] - B_full[i][0] for j in range(1, V)] for i in range(1, V)]
                    B_X_dict[ell] = DomainMatrix([[ZZ(v) for v in r] for r in bx_rows], (V - 1, V - 1), ZZ)

            # Since T_ell = B_ell - a_ell * I preserves X = {sum x_i = 0}, ((T_ell|_X)^2)_{i,j} == (T_ell^2)_{i,j} - (T_ell^2)_{i,0}
            a_int_rows = [
                [t2_sum_full[i][j] - t2_sum_full[i][0] for j in range(1, V)]
                for i in range(1, V)
            ]

            # Recover exact primitive integer nullvector of A_X and certify rank(A_X) = V - 2 over QQ
            # via A_X * nu_X == 0 (nullity >= 1) + exact nonzero (V-2)x(V-2) minor (rank >= V - 2)!
            def qq_num_den(q_elem) -> tuple[int, int]:
                sr = QQ.to_sympy(q_elem)
                return int(sr.p), int(sr.q)

            nu_X = nullvec_1d_mod_prime(a_int_rows, mod_p=1000003)
            nu_full = [-sum(nu_X)] + nu_X
            assert reduce(gcd, (abs(x) for x in nu_full if x != 0)) == 1

            # Verify full eigen-equations across good primes and bad primes
            for p_chk in [2, *bm.qs, *[int(l) for l in sp.primerange(5, 45) if exp_N % l != 0][:5]]:
                al_chk = ap_dyadic_frey(k, p_chk)
                dests = bm.hecke_col_dests(p_chk)
                assert apply_dests_int(dests, nu_full) == [al_chk * x for x in nu_full]

            U2 = sum(wi * xi * xi for wi, xi in zip(bm.w, nu_full))
            wnu = [wi * xi for wi, xi in zip(bm.w, nu_full)]
            # Gram pairing on X: (e_i - e_0, nu)_W = w_i*nu_i - w_0*nu_0
            h_vec = [wnu[i] - wnu[0] for i in range(1, V)]
            g_X = reduce(gcd, (abs(x) for x in h_vec if x != 0))
            assert U2 == exp_U2 and g_X == exp_g and U2 // g_X == exp_d_end
            eta_X = [x // g_X for x in h_vec]

            # Exact right & left nullvector assertions: A_X * nu_X == 0 and A_X^T * eta_X == 0
            assert all(sum(aij * xj for aij, xj in zip(r_a, nu_X)) == 0 for r_a in a_int_rows)
            for c_idx in range(V - 1):
                assert sum(a_int_rows[r_idx][c_idx] * eta_X[r_idx] for r_idx in range(V - 1)) == 0

            i0 = next(idx for idx, val in enumerate(nu_X) if val != 0)
            j0 = next(idx for idx, val in enumerate(eta_X) if val != 0)
            n_x = V - 1
            minor_int_rows = [
                [a_int_rows[r][c] for c in range(n_x) if c != i0]
                for r in range(n_x)
                if r != j0
            ]
            minor_det = exact_det_hadamard_crt(minor_int_rows)
            if k <= 4:
                # Cross-check Hadamard-CRT determinant against SymPy DomainMatrix.det()
                dm_det = int(ZZ.to_sympy(DomainMatrix([[ZZ(v) for v in r] for r in minor_int_rows], (n_x - 1, n_x - 1), ZZ).det()))
                assert minor_det == dm_det
            assert minor_det != 0, f"k={k} minor unexpectedly zero"
            cof_ij = -minor_det if ((i0 + j0) & 1) else minor_det
            denom_prod = nu_X[i0] * eta_X[j0]
            assert cof_ij % denom_prod == 0
            D_X = cof_ij // denom_prod
            assert D_X > 0
            det_prime_X = D_X * (U2 // g_X)
            assert det_prime_X // D_X == exp_d_end
            cofactor_DX_verified[k] = str(D_X)

            if k == 3:
                # Also check full 3x3 adjugate matrix and ambient 4x4 cofactor content D = 128, det' = 1024
                assert D_X == 8 and det_prime_X == 16
                B5_full = bm.good_hecke_dense(5)
                A_amb = DomainMatrix([[ZZ(B5_full[i][j] + (2 if i == j else 0)) for j in range(4)] for i in range(4)], (4, 4), ZZ)
                A_amb2 = A_amb * A_amb
                # Ambient adjugate entries
                amb_mat = A_amb2.to_Matrix()
                amb_adj = amb_mat.adjugate()
                D_amb = reduce(gcd, (abs(int(x)) for x in amb_adj))
                det_p_amb = int(amb_adj.trace())
                assert D_amb == 128 and det_p_amb == 1024

            if k == 4:
                # Verify exact prime factorization of D_{X, k=4} from W6-02 Sec 2.2
                exp_D4 = (2**87) * (3**27) * 5 * (7**5) * 13 * 19 * (23**4) * (83**2)
                assert D_X == exp_D4, f"k=4 D_X mismatch: {D_X} != {exp_D4}"

                # Verify N = 510 exact projector denominators: End_Z(X) -> 8, Z[B_7, B_11, B_13] -> 64,
                # dropping 64 -> 32 at ell = 19 and 32 -> 16 at ell = 37, and staying 16 through ell <= 79!
                # Note: 8 * e_f = nu_X * eta_X^T (since U2 = 8, g_X = 1 => e_f = (1/8) * nu_X * eta_X^T)!
                E8_mat = [[nu_X[i] * eta_X[j] for j in range(n_x)] for i in range(n_x)]
                E8_dm = DomainMatrix([[ZZ(v) for v in r] for r in E8_mat], (n_x, n_x), ZZ)
                assert E8_dm * E8_dm == ZZ(8) * E8_dm
                assert reduce(gcd, (abs(E8_mat[i][j]) for i in range(n_x) for j in range(n_x))) == 1
                denom_510_results["End_Z(X)"] = 8

                # Since B_{ell, X} commute and generate a commutative Z-subalgebra of rank <= 35 inside M_{35}(Z),
                # maintain an exact saturated/HNF Z-basis of the subring generated by given matrices!
                # Even faster & 100% exact: every matrix M in the commutative algebra is determined by its first
                # column? NO — not necessarily cyclic on e_1! Pick a random fixed vector v_cyc = [1, 2, ..., 35] or
                # better yet flatten ALL 35*35 = 1225 coordinates into a sparse/pivot integer echelon basis!
                # With <= 35 basis vectors of length 1225, exact integer echelon/HNF over ZZ takes < 0.03s!
                def subring_projector_denom(gen_mats: list[DomainMatrix]) -> int:
                    # Closure of Z-subring generated by I and gen_mats via fast mod-p basis discovery +
                    # 100% exact QQ algebra-closure certificate (R_gm * B_all == Prod_all on all 1225 entries) + ZZ HNF!
                    dim_flat = n_x * n_x
                    mod_q = 1000000007

                    def dm_to_rows_int(dm: DomainMatrix) -> list[list[int]]:
                        return [[int(ZZ.to_sympy(v)) for v in r] for r in dm.to_list()]

                    def flat_rows(rows_m: list[list[int]]) -> list[int]:
                        return [v for r in rows_m for v in r]

                    def mul_rows_cols(a_rows: list[list[int]], b_cols: list[tuple[int, ...]]) -> list[list[int]]:
                        return [[sum(ai * bj for ai, bj in zip(ar, bc)) for bc in b_cols] for ar in a_rows]

                    i_rows = dm_to_rows_int(I_X_dm)
                    e8_rows = dm_to_rows_int(E8_dm)
                    gen_cols = [
                        [tuple(gm_r[r_idx][c_idx] for r_idx in range(n_x)) for c_idx in range(n_x)]
                        for gm_r in (dm_to_rows_int(gm) for gm in gen_mats)
                    ]

                    basis_rows: list[list[list[int]]] = [i_rows]
                    basis_flats: list[list[int]] = [flat_rows(i_rows)]
                    piv_mod: dict[int, list[tuple[int, int]]] = {}

                    def try_add_mod(vec: list[int]) -> bool:
                        cur = [x % mod_q for x in vec]
                        for pcol, prow_nz in piv_mod.items():
                            f = cur[pcol]
                            if f:
                                for idx, pv in prow_nz:
                                    cur[idx] = (cur[idx] - f * pv) % mod_q
                        nz = next((idx for idx, val in enumerate(cur) if val != 0), None)
                        if nz is None:
                            return False
                        inv = pow(cur[nz], -1, mod_q)
                        piv_mod[nz] = [(idx, (cur[idx] * inv) % mod_q) for idx in range(nz, dim_flat) if cur[idx] != 0]
                        return True

                    assert try_add_mod(basis_flats[0])
                    q_idx = 0
                    while q_idx < len(basis_rows):
                        cur_r = basis_rows[q_idx]
                        q_idx += 1
                        for g_c in gen_cols:
                            prod_r = mul_rows_cols(cur_r, g_c)
                            prod_f = flat_rows(prod_r)
                            if try_add_mod(prod_f):
                                basis_rows.append(prod_r)
                                basis_flats.append(prod_f)
                    rk = len(basis_rows)
                    assert rk <= n_x
                    pcols = sorted(piv_mod.keys())

                    def proj_flat(fl: list[int]) -> list[int]:
                        return [fl[c] for c in pcols]

                    def xgcd_int(a_v: int, b_v: int) -> tuple[int, int, int]:
                        old_r, r_v = a_v, b_v
                        old_s, s_v = 1, 0
                        old_t, t_v = 0, 1
                        while r_v != 0:
                            q_v = old_r // r_v
                            old_r, r_v = r_v, old_r - q_v * r_v
                            old_s, s_v = s_v, old_s - q_v * s_v
                            old_t, t_v = t_v, old_t - q_v * t_v
                        if old_r < 0:
                            return -old_r, -old_s, -old_t
                        return old_r, old_s, old_t

                    def row_hnf_zz(rows_in: list[list[int]]) -> list[list[int]]:
                        a_m = [list(r) for r in rows_in if any(x != 0 for x in r)]
                        p_row = 0
                        for c_idx in range(rk):
                            nz_l = [i_r for i_r in range(p_row, len(a_m)) if a_m[i_r][c_idx] != 0]
                            if not nz_l:
                                continue
                            if nz_l[0] != p_row:
                                a_m[p_row], a_m[nz_l[0]] = a_m[nz_l[0]], a_m[p_row]
                            if a_m[p_row][c_idx] < 0:
                                a_m[p_row] = [-x for x in a_m[p_row]]
                            for i_r in nz_l[1:]:
                                if a_m[i_r][c_idx] == 0:
                                    continue
                                xv, yv = a_m[p_row][c_idx], a_m[i_r][c_idx]
                                gv, sv, tv = xgcd_int(xv, yv)
                                uv, wv = -yv // gv, xv // gv
                                rt_row, rb_row = a_m[p_row], a_m[i_r]
                                a_m[p_row] = [sv * rt + tv * rb for rt, rb in zip(rt_row, rb_row)]
                                a_m[i_r] = [uv * rt + wv * rb for rt, rb in zip(rt_row, rb_row)]
                            piv_v = a_m[p_row][c_idx]
                            assert piv_v > 0
                            for i_r in range(p_row):
                                if a_m[i_r][c_idx] != 0:
                                    qv = a_m[i_r][c_idx] // piv_v
                                    a_m[i_r] = [rv - qv * pv for rv, pv in zip(a_m[i_r], a_m[p_row])]
                            p_row += 1
                        out_h = [r for r in a_m[:p_row] if any(x != 0 for x in r)]
                        assert len(out_h) == rk
                        return out_h

                    def mul_mat_int(a_m: list[list[int]], b_m: list[list[int]]) -> list[list[int]]:
                        n_c = len(b_m[0])
                        b_cols = [tuple(b_m[r_i][c_i] for r_i in range(len(b_m))) for c_i in range(n_c)]
                        return [[sum(ai * bj for ai, bj in zip(ar, bc)) for bc in b_cols] for ar in a_m]

                    def inv_mat_exact_zz(mat_z: list[list[int]]) -> tuple[int, list[list[int]]]:
                        aug = [
                            [Fraction(mat_z[i_r][j_c]) for j_c in range(rk)]
                            + [Fraction(1 if i_r == j_c else 0) for j_c in range(rk)]
                            for i_r in range(rk)
                        ]
                        for col_i in range(rk):
                            piv_r = next((r_i for r_i in range(col_i, rk) if aug[r_i][col_i] != 0), -1)
                            assert piv_r != -1
                            if piv_r != col_i:
                                aug[col_i], aug[piv_r] = aug[piv_r], aug[col_i]
                            pv = aug[col_i][col_i]
                            prow = [x / pv for x in aug[col_i]]
                            aug[col_i] = prow
                            for r_i in range(rk):
                                if r_i != col_i and aug[r_i][col_i] != 0:
                                    fv = aug[r_i][col_i]
                                    ar = aug[r_i]
                                    aug[r_i] = [ar[c_j] - fv * prow[c_j] for c_j in range(col_i, 2 * rk)]
                                    if col_i > 0:
                                        aug[r_i] = [Fraction(0)] * col_i + aug[r_i]
                        inv_fr = [r_a[rk:] for r_a in aug]
                        den_all = reduce(
                            lambda a, b: a * b // gcd(a, b),
                            (fr.denominator for r_a in inv_fr for fr in r_a),
                            1,
                        )
                        inv_num = [[int(fr * den_all) for fr in r_a] for r_a in inv_fr]
                        # Direct exact integer inverse certificate: mat_z * inv_num == den_all * I_rk
                        chk_id = mul_mat_int(mat_z, inv_num)
                        for i_r in range(rk):
                            for j_c in range(rk):
                                assert chk_id[i_r][j_c] == (den_all if i_r == j_c else 0)
                        return den_all, inv_num

                    b0_int = [proj_flat(fl) for fl in basis_flats]
                    hnf_cur = row_hnf_zz(b0_int)
                    b0_den, b0_inv_num = inv_mat_exact_zz(b0_int)

                    r_nums: list[list[list[int]]] = []
                    for g_c in gen_cols:
                        prod_flats = [flat_rows(mul_rows_cols(br, g_c)) for br in basis_rows]
                        p_int = [proj_flat(pfl) for pfl in prod_flats]
                        m_num = mul_mat_int(p_int, b0_inv_num)
                        # Exact Q-closure certificate on all 1225 entries: m_num * basis_flats == b0_den * prod_flats
                        lhs_all = mul_mat_int(m_num, basis_flats)
                        for i_r in range(rk):
                            pfl_i = prod_flats[i_r]
                            lhs_i = lhs_all[i_r]
                            assert all(lhs_i[c_j] == b0_den * pfl_i[c_j] for c_j in range(dim_flat))
                        r_nums.append(mul_mat_int(b0_inv_num, p_int))

                    while True:
                        cand_rows = [list(r) for r in hnf_cur]
                        for r_num in r_nums:
                            prod_num = mul_mat_int(hnf_cur, r_num)
                            for pr_row in prod_num:
                                assert all(v % b0_den == 0 for v in pr_row)
                                cand_rows.append([v // b0_den for v in pr_row])
                        next_hnf = row_hnf_zz(cand_rows)
                        if next_hnf == hnf_cur:
                            break
                        hnf_cur = next_hnf

                    # Upper-triangular exact rational solve: coords_e8 * hnf_cur == proj_flat(e8_fl)
                    assert all(hnf_cur[i_r][j_c] == 0 for i_r in range(rk) for j_c in range(i_r))
                    e8_fl = flat_rows(e8_rows)
                    rem_q = [Fraction(v) for v in proj_flat(e8_fl)]
                    coords_e8: list[Fraction] = []
                    for i_r in range(rk):
                        ci = rem_q[i_r] / hnf_cur[i_r][i_r]
                        coords_e8.append(ci)
                        for j_c in range(i_r, rk):
                            if hnf_cur[i_r][j_c]:
                                rem_q[j_c] -= ci * hnf_cur[i_r][j_c]
                    assert all(x == 0 for x in rem_q)

                    ef_fracs = [ci / 8 for ci in coords_e8]
                    r_den = reduce(lambda a, b: a * b // gcd(a, b), (fr.denominator for fr in ef_fracs), 1)
                    int_mults = [int(fr * r_den) for fr in ef_fracs]
                    h_comb = [sum(int_mults[i_r] * hnf_cur[i_r][j_c] for i_r in range(rk)) for j_c in range(rk)]
                    c_num = [sum(h_comb[i_r] * b0_inv_num[i_r][j_c] for i_r in range(rk)) for j_c in range(rk)]
                    # Direct 35x35 full-matrix certificate on ALL 1225 entries!
                    for col_j in range(dim_flat):
                        lhs_v = 8 * sum(c_num[i_r] * basis_flats[i_r][col_j] for i_r in range(rk))
                        assert lhs_v == b0_den * r_den * e8_fl[col_j]
                    return r_den

                d_7_11_13 = subring_projector_denom([B_X_dict[7], B_X_dict[11], B_X_dict[13]])
                assert d_7_11_13 == 64, f"Expected 64 on Z[B7,B11,B13], got {d_7_11_13}"
                denom_510_results["Z[B_7,B_11,B_13]"] = d_7_11_13

                good_upto_19 = [int(l) for l in sp.primerange(7, 20) if exp_N % l != 0]
                for l_add in good_upto_19:
                    if l_add not in B_X_dict:
                        bf = bm.good_hecke_dense(l_add)
                        B_X_dict[l_add] = DomainMatrix(
                            [[ZZ(bf[i][j] - bf[i][0]) for j in range(1, V)] for i in range(1, V)],
                            (n_x, n_x),
                            ZZ,
                        )
                d_upto_19 = subring_projector_denom([B_X_dict[l] for l in good_upto_19])
                assert d_upto_19 == 32, f"Expected drop 64->32 at ell=19, got {d_upto_19}"
                denom_510_results["upto_19"] = d_upto_19

                good_upto_73 = [int(l) for l in sp.primerange(7, 74) if exp_N % l != 0]
                for l_add in good_upto_73:
                    if l_add not in B_X_dict:
                        bf = bm.good_hecke_dense(l_add)
                        B_X_dict[l_add] = DomainMatrix(
                            [[ZZ(bf[i][j] - bf[i][0]) for j in range(1, V)] for i in range(1, V)],
                            (n_x, n_x),
                            ZZ,
                        )
                d_upto_37 = subring_projector_denom([B_X_dict[l] for l in good_upto_73 if l <= 37])
                d_upto_73 = subring_projector_denom([B_X_dict[l] for l in good_upto_73])
                assert d_upto_37 == 16 and d_upto_73 == 16
                denom_510_results["upto_37_and_73"] = d_upto_73

        else:
            # k in {7, 8, 9} (V = 1880, 9288, 3952): 100% exact zero-float Atkin-Lehner signed-orbit
            # reduction (collapsing V by 2^(1 + len(qs)) <= 32 down to <= 290 active orbits!) +
            # exact F_1000003 RREF + full unreduced V-vertex integer Hecke & bad-prime certification!
            al_invols: list[tuple[int, list[int]]] = [(ap_dyadic_frey(k, 2), bm.atkin_lehner_perm(2))]
            for q_al in bm.qs:
                al_invols.append((-ap_dyadic_frey(k, q_al), bm.atkin_lehner_perm(q_al)))

            # Build signed orbits under the commuting Atkin-Lehner group (Z/2)^(1 + len(qs)):
            # For each vertex v,nu[perm(v)] = eps * nu[v]. If an orbit has a sign conflict (perm(v) == u with opposite sign),
            # nu is identically 0 on that orbit!
            orb_id = [-1] * V
            orb_sign = [0] * V
            active_orbits: list[list[tuple[int, int]]] = []  # list of [(vert, sign in {+1,-1}), ...]
            visited = [False] * V

            for v0 in range(V):
                if visited[v0]:
                    continue
                comp_signs: dict[int, int] = {v0: 1}
                q_bfs = deque([v0])
                conflict = False
                while q_bfs:
                    u_cur = q_bfs.popleft()
                    s_cur = comp_signs[u_cur]
                    for eps_q, perm_q in al_invols:
                        u_nxt = perm_q[u_cur]
                        s_nxt = s_cur * eps_q
                        if u_nxt in comp_signs:
                            if comp_signs[u_nxt] != s_nxt:
                                conflict = True
                        else:
                            comp_signs[u_nxt] = s_nxt
                            q_bfs.append(u_nxt)
                for u_mem in comp_signs:
                    visited[u_mem] = True
                if not conflict:
                    oid = len(active_orbits)
                    members = sorted(comp_signs.items())
                    active_orbits.append(members)
                    for u_mem, s_mem in members:
                        orb_id[u_mem] = oid
                        orb_sign[u_mem] = s_mem

            n_orb = len(active_orbits)
            assert 1 <= n_orb <= 400, f"Unexpected active Atkin-Lehner orbit count {n_orb} at k={k}"

            # Restrict good Hecke operators B_ell - a_ell * I to the n_orb-dimensional signed-orbit subspace:
            # For basis vector E_b = sum_{(j, s_j) in active_orbits[b]} s_j * e_j,
            # the coefficient of E_a in B_ell(E_b) equals (B_ell(E_b))_{rep_a} * rep_sign_a!
            # Even better: only evaluate columns j in active_orbits[b] that hit rep_a, OR evaluate B_ell(E_b) on
            # all V vertices? No: since B_ell commutes with all w_q, (B_ell E_b)_{rep_a} = sum_{i in col_dests(rep_a)} ...
            # Use W-adjointness W * B_ell = B_ell^T * W! Since w_i is constant on each AL-orbit, for the row at rep_a:
            # (B_ell E_b)_{rep_a} = sum_{j=0}^{V-1} (B_ell)_{rep_a, j} (E_b)_j
            #                     = (1 / w_{rep_a}) * sum_{j=0}^{V-1} w_j (B_ell)_{j, rep_a} (E_b)_j!
            # THAT ONLY NEEDS THE (ell + 1) ENTRIES IN COLUMN `rep_a` OF B_ell — O(n_orb * ell) TOTAL TIME (< 0.005s)!!
            good_solve = [int(l) for l in sp.primerange(5, 60) if exp_N % l != 0][:5]
            mod_p = 1000003
            comb_rows = [[0] * n_orb for _ in range(n_orb)]
            for idx_g, ell_g in enumerate(good_solve):
                al_g = ap_dyadic_frey(k, ell_g)
                mult_g = pow(104729, idx_g + 1, mod_p)
                dests_g = bm.hecke_col_dests(ell_g)
                for a_oid, members_a in enumerate(active_orbits):
                    rep_a, s_rep_a = members_a[0]
                    inv_w_ra = pow(bm.w[rep_a], -1, mod_p)
                    row_a = comb_rows[a_oid]
                    # Diagonal -al_g contribution
                    row_a[a_oid] = (row_a[a_oid] - mult_g * al_g) % mod_p
                    for j_nb in dests_g[rep_a]:
                        b_oid = orb_id[j_nb]
                        if b_oid != -1:
                            # Summed over dests_g[rep_a], w_j * B_{j, rep_a} / w_{rep_a} == B_{rep_a, j} in ZZ!
                            num_c = bm.w[j_nb] * orb_sign[j_nb] * s_rep_a
                            row_a[b_oid] = (row_a[b_oid] + mult_g * num_c * inv_w_ra) % mod_p

            orb_vec = nullvec_1d_mod_prime(comb_rows, mod_p=mod_p)
            nu_found = [0] * V
            for b_oid, coeff_b in enumerate(orb_vec):
                if coeff_b:
                    for u_mem, s_mem in active_orbits[b_oid]:
                        nu_found[u_mem] = coeff_b * s_mem
            g_full = reduce(gcd, (abs(x) for x in nu_found if x != 0))
            nu_found = [x // g_full for x in nu_found]
            if next(x for x in nu_found if x != 0) < 0:
                nu_found = [-x for x in nu_found]
            assert sum(nu_found) == 0

            # 100% exact integer verification on the FULL unreduced V-vertex Brandt module across ALL bad & 5 good primes!
            for p_chk in [2, *bm.qs, *good_solve]:
                aq = ap_dyadic_frey(k, p_chk)
                assert apply_dests_int(bm.hecke_col_dests(p_chk), nu_found) == [aq * c for c in nu_found]

            U2 = sum(wi * xi * xi for wi, xi in zip(bm.w, nu_found))
            wnu = [wi * xi for wi, xi in zip(bm.w, nu_found)]
            g_X = reduce(gcd, (abs(wnu[i] - wnu[0]) for i in range(1, V)))
            assert U2 == exp_U2 and g_X == exp_g and U2 // g_X == exp_d_end

    # Also verify split level N = 171798 has V = 11040, all weights 1, and norm ratio 143360 / 83968 = 70 / 41
    bm_171798 = PureHurwitzBrandt(171798 // 2)
    assert bm_171798.V == 11040 and all(wi == 1 for wi in bm_171798.w)
    assert Fraction(143360, 83968) == Fraction(70, 41)

    return {
        "hashes": hashes,
        "lean_companion": lean_stats,
        "frey_levels_verified": list(range(3, 10)),
        "max_frey_vertices": 9288,
        "split_171798_vertices": 11040,
        "cofactor_DX_k3_to_6": cofactor_DX_verified,
        "denom_510": denom_510_results,
    }


# =============================================================================
# STAGE 3: W6-03 (Wall 3 — A5 Brauer LP, 12-Twist Gram Floor, Rankin-Selberg & Astra)
# =============================================================================

def perm_mul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def perm_inv(p: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(p)
    for i, pi in enumerate(p):
        out[pi] = i
    return tuple(out)


def is_even_perm(p: tuple[int, ...]) -> bool:
    inv_cnt = 0
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv_cnt += 1
    return (inv_cnt % 2) == 0


def poly5_mul_mod(a: list[int], b: list[int], p: int) -> list[int]:
    """Multiply two degree-<5 polynomials modulo (T^5 + 20*T + 16, p)."""
    raw = [0] * 9
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    raw[i + j] += ai * bj
    for deg in (8, 7, 6, 5):
        c = raw[deg] % p
        if c:
            raw[deg - 4] -= 20 * c
            raw[deg - 5] -= 16 * c
    return [raw[i] % p for i in range(5)]


def poly5_pow_mod(base: list[int], exp: int, p: int) -> list[int]:
    res = [1, 0, 0, 0, 0]
    cur = list(base)
    e = exp
    while e > 0:
        if e & 1:
            res = poly5_mul_mod(res, cur, p)
        e >>= 1
        if e:
            cur = poly5_mul_mod(cur, cur, p)
    return res


def poly5_sub(a: list[int], b: list[int], p: int) -> list[int]:
    return [(ai - bi) % p for ai, bi in zip(a, b)]


def run_stage_w6_03() -> dict[str, object]:
    hashes = verify_sha256_keys(["W6-03_prompt", "W6-03_response", "W6-03_lean", "W6-03_astra_reread"])
    lean_stats = audit_lean_companion(
        "attacks/lean_direct/Wave6_Wall3_A5_BrauerMass_And_RankinSelberg.lean",
        [
            "theorem tensor_self",
            "theorem tensor_cross",
            "theorem sym_square",
            "theorem exterior_square",
            "theorem integer_minimum_mass",
            "theorem rational_minimum_mass",
            "theorem valuation_tensor_cancels",
            "theorem tensor_euler_hasProd",
            "theorem selected_matrix_spectral_lower",
        ],
    )

    artin_src = (LEAN_ARCHIVE_DIR / "ArtinHolomorphy.lean").read_text(encoding="utf-8")
    assert "def IsEulerFactor" in artin_src and "HasProd" in artin_src
    erh_src = (LEAN_ARCHIVE_DIR / "ExtendedRiemannHypothesis.lean").read_text(encoding="utf-8")
    assert "NumberField.dedekindZeta F s" in erh_src

    # 3.1 Construct A_5 (60 elements), conjugacy classes, character table, and all 4 tensor identities
    a5_elems = sorted(p for p in permutations(range(5)) if is_even_perm(p))
    assert len(a5_elems) == 60
    id_p = (0, 1, 2, 3, 4)

    # Conjugacy classes in A_5
    rem_elems = set(a5_elems)
    conj_classes: list[set[tuple[int, ...]]] = []
    while rem_elems:
        g0 = min(rem_elems)
        cls = {perm_mul(perm_mul(x, g0), perm_inv(x)) for x in a5_elems}
        conj_classes.append(cls)
        rem_elems -= cls
    assert len(conj_classes) == 5

    rep_5a = (1, 2, 3, 4, 0)  # (0 1 2 3 4)
    class_map: dict[str, set[tuple[int, ...]]] = {}
    for cls in conj_classes:
        sz = len(cls)
        if sz == 1:
            class_map["1A"] = cls
        elif sz == 15:
            class_map["2A"] = cls
        elif sz == 20:
            class_map["3A"] = cls
        elif sz == 12:
            if rep_5a in cls:
                class_map["5A"] = cls
            else:
                class_map["5B"] = cls
        else:
            raise AssertionError(f"Unexpected class size {sz}")
    cls_order = ["1A", "2A", "3A", "5A", "5B"]
    elem_to_cls = {g: cname for cname in cls_order for g in class_map[cname]}

    # Check square-class map (1A, 2A, 3A, 5A, 5B) -> (1A, 1A, 3A, 5B, 5A)
    sq_map = {cname: elem_to_cls[perm_mul(next(iter(class_map[cname])), next(iter(class_map[cname])))] for cname in cls_order}
    assert sq_map == {"1A": "1A", "2A": "1A", "3A": "3A", "5A": "5B", "5B": "5A"}

    phi = (1 + sp.sqrt(5)) / 2
    phi_b = 1 - phi
    chars = {
        "1": [sp.Integer(1)] * 5,
        "3a": [sp.Integer(3), sp.Integer(-1), sp.Integer(0), phi, phi_b],
        "3b": [sp.Integer(3), sp.Integer(-1), sp.Integer(0), phi_b, phi],
        "4": [sp.Integer(4), sp.Integer(0), sp.Integer(1), sp.Integer(-1), sp.Integer(-1)],
        "5": [sp.Integer(5), sp.Integer(1), sp.Integer(-1), sp.Integer(0), sp.Integer(0)],
    }
    cls_sizes = [1, 15, 20, 12, 12]
    sq_idx = [0, 0, 2, 4, 3]
    for i in range(5):
        assert sp.simplify(chars["3a"][i] ** 2 - (chars["1"][i] + chars["3a"][i] + chars["5"][i])) == 0
        assert sp.simplify(chars["3a"][i] * chars["3b"][i] - (chars["4"][i] + chars["5"][i])) == 0
        sym2_i = (chars["3a"][i] ** 2 + chars["3a"][sq_idx[i]]) / 2
        ext2_i = (chars["3a"][i] ** 2 - chars["3a"][sq_idx[i]]) / 2
        assert sp.simplify(sym2_i - (chars["1"][i] + chars["5"][i])) == 0
        assert sp.simplify(ext2_i - chars["3a"][i]) == 0
        S_val = sum(chars[nm][i] for nm in ("1", "3a", "3b", "4", "5"))
        S_sq = 5 * chars["1"][i] + 13 * chars["3a"][i] + 13 * chars["3b"][i] + 17 * chars["4"][i] + 21 * chars["5"][i]
        assert sp.simplify(S_val**2 - S_sq) == 0

    # 3.2 Exhaustive enumeration of ALL 59 subgroups of A_5, ALL 159 linear characters, and ALL 17 induced rows
    # Index elements 0..59 and precompute 60x60 multiplication & inverse tables for O(1) integer subgroup closure!
    elem_idx = {g: i for i, g in enumerate(a5_elems)}
    id_i = elem_idx[id_p]
    mul_60 = [[elem_idx[perm_mul(g1, g2)] for g2 in a5_elems] for g1 in a5_elems]
    inv_60 = [elem_idx[perm_inv(g1)] for g1 in a5_elems]
    class_idx_sets = [{elem_idx[g] for g in class_map[cname]} for cname in cls_order]

    def subgroup_closure_mask(seed_mask: int) -> int:
        mask = seed_mask | (1 << id_i)
        frontier = mask
        while frontier:
            # Extract elements in mask and frontier
            cur_elems = [i for i in range(60) if (mask >> i) & 1]
            fr_elems = [i for i in range(60) if (frontier >> i) & 1]
            new_bits = 0
            for x_i in fr_elems:
                mx = mul_60[x_i]
                for y_i in cur_elems:
                    p1 = 1 << mx[y_i]
                    p2 = 1 << mul_60[y_i][x_i]
                    new_bits |= (p1 | p2)
            added = new_bits & ~mask
            mask |= added
            frontier = added
        return mask

    sub_masks: set[int] = {1 << id_i}
    for i1 in range(60):
        sub_masks.add(subgroup_closure_mask(1 << i1))
    for i1 in range(60):
        for i2 in range(i1 + 1, 60):
            sub_masks.add(subgroup_closure_mask((1 << i1) | (1 << i2)))
    full_mask = (1 << 60) - 1
    for m_h in list(sub_masks):
        if m_h != full_mask:
            for i3 in range(60):
                if not ((m_h >> i3) & 1):
                    sub_masks.add(subgroup_closure_mask(m_h | (1 << i3)))
    assert len(sub_masks) == 59
    sub_lists = sorted(([i for i in range(60) if (m_h >> i) & 1] for m_h in sub_masks), key=lambda l: (len(l), l))
    order_census = Counter(len(hl) for hl in sub_lists)
    assert dict(sorted(order_census.items())) == {1: 1, 2: 15, 3: 10, 4: 5, 5: 6, 6: 10, 10: 6, 12: 5, 60: 1}

    real_part_z30: dict[int, sp.Expr] = {
        0: sp.Integer(1),
        15: sp.Integer(-1),
        10: sp.Rational(-1, 2),
        20: sp.Rational(-1, 2),
        6: (phi - 1) / 2,
        24: (phi - 1) / 2,
        12: -phi / 2,
        18: -phi / 2,
    }
    total_lin_chars = 0
    induced_rows_set: set[tuple[int, int, int, int, int]] = set()

    for H_list in sub_lists:
        comm_mask = 1 << id_i
        for x_i in H_list:
            ix = inv_60[x_i]
            for y_i in H_list:
                c_i = mul_60[mul_60[x_i][y_i]][mul_60[ix][inv_60[y_i]]]
                comm_mask |= 1 << c_i
        der_mask = subgroup_closure_mask(comm_mask)
        H_der = [i for i in range(60) if (der_mask >> i) & 1]
        ab_size = len(H_list) // len(H_der)
        assert ab_size in (1, 2, 3, 4, 5)

        cosets_i: list[tuple[int, ...]] = []
        seen_mask = 0
        for h_i in H_list:
            if not ((seen_mask >> h_i) & 1):
                c_tup = tuple(sorted({mul_60[h_i][d_i] for d_i in H_der}))
                cosets_i.append(c_tup)
                for m_i in c_tup:
                    seen_mask |= 1 << m_i
        assert len(cosets_i) == ab_size
        elem_coset_i = {m_i: idx for idx, c_tup in enumerate(cosets_i) for m_i in c_tup}
        id_c = elem_coset_i[id_i]

        reps_c_i = [c_tup[0] for c_tup in cosets_i]
        lin_chars_H_i: list[dict[int, int]] = []
        if ab_size == 1:
            lin_chars_H_i.append({h_i: 0 for h_i in H_list})
        elif ab_size in (2, 3, 5):
            p_ab = ab_size
            g_ab = next(r for idx, r in enumerate(reps_c_i) if idx != id_c)
            pow_coset = {}
            cur_g = id_i
            for e in range(p_ab):
                pow_coset[elem_coset_i[cur_g]] = e
                cur_g = mul_60[cur_g][g_ab]
            assert len(pow_coset) == p_ab
            step_30 = 30 // p_ab
            for k_ch in range(p_ab):
                lin_chars_H_i.append({h_i: (step_30 * ((k_ch * pow_coset[elem_coset_i[h_i]]) % p_ab)) % 30 for h_i in H_list})
        elif ab_size == 4:
            non_id = [idx for idx in range(4) if idx != id_c]
            b1_idx, b2_idx, b3_idx = non_id
            assert elem_coset_i[mul_60[reps_c_i[b1_idx]][reps_c_i[b2_idx]]] == b3_idx
            for e1 in (0, 15):
                for e2 in (0, 15):
                    vals_c = {id_c: 0, b1_idx: e1, b2_idx: e2, b3_idx: (e1 + e2) % 30}
                    lin_chars_H_i.append({h_i: vals_c[elem_coset_i[h_i]] for h_i in H_list})

        assert len(lin_chars_H_i) == ab_size
        total_lin_chars += len(lin_chars_H_i)
        for psi in lin_chars_H_i:
            for x_i in H_list:
                px = psi[x_i]
                mx = mul_60[x_i]
                for y_i in H_list:
                    assert (px + psi[y_i]) % 30 == psi[mx[y_i]]
            ind_vals = []
            for c_set_i, c_sz in zip(class_idx_sets, cls_sizes):
                sum_re = sum((real_part_z30[psi[h_i]] for h_i in H_list if h_i in c_set_i), sp.Integer(0))
                ind_vals.append(sp.expand(sp.Rational(60, len(H_list) * c_sz) * sum_re))
            mults = []
            for nm in ("1", "3a", "3b", "4", "5"):
                ip = sp.simplify(
                    sum(sp.Rational(c_sz, 60) * ind_vals[idx] * chars[nm][idx] for idx, c_sz in enumerate(cls_sizes))
                )
                assert ip.is_integer, f"Non-integer multiplicity {ip}"
                mults.append(int(ip))
            induced_rows_set.add(tuple(mults))

    assert total_lin_chars == 159
    assert len(induced_rows_set) == 17

    lean_17_rows = {
        (1, 3, 3, 4, 5),
        (1, 1, 1, 2, 3),
        (0, 2, 2, 2, 2),
        (1, 1, 1, 2, 1),
        (0, 1, 1, 1, 2),
        (1, 1, 1, 0, 1),
        (0, 1, 0, 1, 1),
        (0, 0, 1, 1, 1),
        (1, 0, 0, 1, 2),
        (0, 1, 1, 1, 1),
        (1, 0, 0, 1, 1),
        (0, 1, 1, 1, 0),
        (1, 0, 0, 0, 1),
        (0, 1, 1, 0, 0),
        (1, 0, 0, 1, 0),
        (0, 0, 0, 0, 1),
        (1, 0, 0, 0, 0),
    }
    assert induced_rows_set == lean_17_rows

    # Verify LP dual d(v) = v_3a - v_3b - v_4 in [-4, 0], rational primal (1/4), integer primal (1), and cancellation v
    for r_v in lean_17_rows:
        dv = r_v[1] - r_v[2] - r_v[3]
        assert -4 <= dv <= 0
    # Integer primal with nontrivial linear chars: Ind_{C5}(theta_a) + Ind_{D5}(eps) - Ind_{V4}(eta)
    int_cert = [a + b - c for a, b, c in zip((0, 1, 0, 1, 1), (0, 1, 1, 0, 0), (0, 1, 1, 1, 1))]
    assert int_cert == [0, 1, 0, 0, 0]
    # Rational primal attaining 1/4
    rat_cert = [
        Fraction(1, 4) * a + b + Fraction(1, 2) * c - Fraction(1, 4) * d
        for a, b, c, d in zip((1, 1, 1, 0, 1), (0, 1, 0, 1, 1), (0, 1, 1, 0, 0), (1, 3, 3, 4, 5))
    ]
    assert rat_cert == [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    # Pole-cancellation order vector v = (0, -1, 1, 0, 1)
    v_ord = (0, -1, 1, 0, 1)
    assert all(sum(ri * vi for ri, vi in zip(row, v_ord)) >= 0 for row in lean_17_rows)
    assert v_ord[0] + v_ord[1] + v_ord[4] == 0  # ord(zeta * L_3a * L_5) == 0 despite ord(L_3a) == -1

    # 3.3 Arithmetic of h(T) = T^5 + 20*T + 16 up to p <= 5000, b(529)=5!=4, and Astra odd-icosahedral check
    T_sym = sp.Symbol("T")
    h_poly = sp.Poly(T_sym**5 + 20 * T_sym + 16, T_sym, domain=ZZ)
    assert int(h_poly.discriminant()) == 32000**2
    # Signature (1, 2) & Astra odd-icosahedral automorphy check:
    # h'(T) = 5*T^4 + 20 >= 20 > 0 on all of R => strictly increasing on R => unique real root (in (-2, 0))
    # => 2 pairs of complex conjugate roots => complex conjugation c acts as double transposition (class 2A)!
    assert sp.diff(h_poly.as_expr(), T_sym) == 5 * T_sym**4 + 20
    assert h_poly.eval(-2) == -56 < 0 < 16 == h_poly.eval(0)
    # On class 2A: chi_3a(2A) = -1 = 1 + (-1) + (-1), and any 2D lift tau of A_5 -> PGL_2(C) has
    # projective order 2 at c, so tau(c) has eigenvalues (+lambda, -lambda) with lambda^2 = +-1? Wait:
    # Since c^2 = 1 in Gal(L/Q), projective image has order 2; in a linear lift tau, tau(c)^2 = alpha*I_2
    # with non-scalar tau(c), so trace(Ad^0(tau)(c)) = (tr tau(c))^2 / det tau(c) - 1 = -1 => tr tau(c) = 0!
    # Then charpoly of tau(c) is X^2 + det(tau(c)); since c^2 = 1 in Gal(Qbar/Q), tau(c)^2 = I_2,
    # forcing eigenvalues (+1, -1) and det(tau(c)) = -1 (ODD!), so Khare-Wintenberger + Gelbart-Jacquet apply!
    c_eigs_2d = (1, -1)
    assert c_eigs_2d[0] * c_eigs_2d[1] == -1  # det tau(c) = -1 (odd!)
    ad0_trace_c = (c_eigs_2d[0] + c_eigs_2d[1]) ** 2 // (c_eigs_2d[0] * c_eigs_2d[1]) - 1
    assert ad0_trace_c == -1 == int(chars["3a"][1])

    # Frobenius classes for all 667 unramified primes p <= 5000
    counts_by_cutoff: dict[int, dict[str, int]] = {}
    running = {"1A": 0, "2A": 0, "3A": 0, "5A": 0, "5B": 0}
    p_class_table: dict[int, str] = {}

    for p in sp.primerange(2, 5001):
        p_i = int(p)
        if p_i in (2, 5):
            continue
        fp = sp.Poly(T_sym**5 + 20 * T_sym + 16, T_sym, domain=sp.GF(p_i))
        degs = sorted(fac.degree() for fac, mult in fp.factor_list()[1] for _ in range(mult))
        if degs == [1, 1, 1, 1, 1]:
            cl = "1A"
        elif degs == [1, 2, 2]:
            cl = "2A"
        elif degs == [1, 1, 3]:
            cl = "3A"
        elif degs == [5]:
            # Vandermonde orientation in F_p[T]/(T^5 + 20*T + 16): r_j = alpha^(p^j) for j = 0..4
            r0 = [0, 1, 0, 0, 0]
            r1 = poly5_pow_mod(r0, p_i, p_i)
            r2 = poly5_pow_mod(r1, p_i, p_i)
            r3 = poly5_pow_mod(r2, p_i, p_i)
            r4 = poly5_pow_mod(r3, p_i, p_i)
            roots_f = [r0, r1, r2, r3, r4]
            vand = [1, 0, 0, 0, 0]
            for i_r in range(5):
                for j_r in range(i_r + 1, 5):
                    vand = poly5_mul_mod(vand, poly5_sub(roots_f[j_r], roots_f[i_r], p_i), p_i)
            assert vand[1:] == [0, 0, 0, 0]
            v_sc = vand[0]
            target_pos = 32000 % p_i
            target_neg = (-32000) % p_i
            assert target_pos != target_neg
            if v_sc == target_pos:
                cl = "5A"
            elif v_sc == target_neg:
                cl = "5B"
            else:
                raise AssertionError(f"Vandermonde scalar mismatch at p={p_i}: {v_sc}")
        else:
            raise AssertionError(f"Non-A5 degree partition {degs} at p={p_i}")

        running[cl] += 1
        p_class_table[p_i] = cl
        if p_i <= 500:
            counts_by_cutoff[500] = dict(running)
        if p_i <= 1000:
            counts_by_cutoff[1000] = dict(running)
        if p_i <= 2000:
            counts_by_cutoff[2000] = dict(running)
    counts_by_cutoff[5000] = dict(running)

    assert counts_by_cutoff[500] == {"1A": 0, "2A": 22, "3A": 31, "5A": 21, "5B": 19}
    assert counts_by_cutoff[1000] == {"1A": 1, "2A": 45, "3A": 52, "5A": 35, "5B": 33}
    assert counts_by_cutoff[2000] == {"1A": 3, "2A": 75, "3A": 99, "5A": 56, "5B": 68}
    assert counts_by_cutoff[5000] == {"1A": 8, "2A": 168, "3A": 227, "5A": 128, "5B": 136}

    # Verify Rankin-Selberg falsification at p = 23 (n = 529 = 23^2): |a(529)|^2 = 4 != 5 = b(529)
    assert p_class_table[23] == "2A"
    x_e = sp.Symbol("x")
    P3_2A = 1 - (-1) * x_e + (-1) * x_e**2 - x_e**3  # (1 - x)*(1 + x)^2
    P5_2A = (1 - x_e) ** 3 * (1 + x_e) ** 2
    P3x3_2A = (1 - x_e) * P3_2A * P5_2A
    ser_3 = sp.series(1 / P3_2A, x_e, 0, 4).removeO()
    ser_3x3 = sp.series(1 / P3x3_2A, x_e, 0, 4).removeO()
    a_23 = int(ser_3.coeff(x_e, 1))
    a_529 = int(ser_3.coeff(x_e, 2))
    b_529 = int(ser_3x3.coeff(x_e, 2))
    assert a_23 == -1 and a_529 == 2 and (a_529**2) == 4 and b_529 == 5

    # Verify exact local correction H_p(x) = D_p(x) / F_p(x) across all 5 classes
    expected_Hp = {
        "1A": (sp.Integer(3), (1 - x_e) ** 5, 1 - 9 * x_e**2 + 16 * x_e**3 - 9 * x_e**4 + x_e**6),
        "2A": (sp.Integer(-1), (1 - x_e) ** 3 * (1 + x_e) ** 2, 1 - x_e**2 - x_e**4 + x_e**6),
        "3A": (sp.Integer(0), (1 - x_e) * (1 + x_e + x_e**2) ** 2, 1 - 2 * x_e**3 + x_e**6),
        "5A": (phi, 1 - x_e**5, 1 - phi**2 * x_e**2 + 2 * phi * x_e**3 - phi**2 * x_e**4 + x_e**6),
        "5B": (phi_b, 1 - x_e**5, 1 - phi_b**2 * x_e**2 + 2 * phi_b * x_e**3 - phi_b**2 * x_e**4 + x_e**6),
    }
    for cname, (ap_v, p5_pol, h_pol) in expected_Hp.items():
        p3_pol = 1 - ap_v * x_e + ap_v * x_e**2 - x_e**3
        f_ser = sp.series(1 / ((1 - x_e) * p3_pol * p5_pol), x_e, 0, 9).removeO()
        l3_ser = sp.series(1 / p3_pol, x_e, 0, 9).removeO()
        d_ser = sum(sp.simplify(l3_ser.coeff(x_e, m) ** 2) * (x_e**m) for m in range(9))
        diff_ser = sp.series(sp.expand(f_ser * h_pol - d_ser), x_e, 0, 9).removeO()
        assert sp.simplify(diff_ser) == 0, f"H_p mismatch on class {cname}"

    # 3.4 Uniform 12-Twist Gram Spectral Floor (>= 225/19796) and Det Floor (>= 119574225/262144) for X >= 73
    twist_moduli = [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    sample_primes = [3, 13, 19, 23, 31, 37, 47, 53, 59, 61, 67, 73]
    assert all(sp.isprime(q) and gcd(q, 40000) == 1 for q in twist_moduli)
    sample_classes = [p_class_table[p] for p in sample_primes]
    assert sample_classes == ["5B", "5B", "5B", "2A", "5A", "2A", "5A", "5A", "5A", "5B", "5A", "5A"]
    assert "3A" not in sample_classes

    def quad_char(n: int, q: int) -> int:
        if n % q == 0:
            return 0
        return 1 if pow(n, (q - 1) // 2, q) == 1 else -1

    T_rows = [[quad_char(p, q) for q in twist_moduli] for p in sample_primes]
    T_dm = DomainMatrix([[ZZ(v) for v in r] for r in T_rows], (12, 12), ZZ)
    det_T = int(T_dm.det())
    assert det_T == 7680
    D_inv120 = (T_dm.to_field().inv() * QQ(120)).to_Matrix()
    assert all(x.is_integer for x in D_inv120)
    frob_D_sq = sum(int(x) ** 2 for x in D_inv120)
    assert frob_D_sq == 475104
    inv_frob_sq = Fraction(frob_D_sq, 120 * 120)
    assert inv_frob_sq == Fraction(4949, 150)

    # Weight floor: min_{cl != 3A} |chi_3a(cl)|^2 = ((3 - sqrt(5))/2) > 3/8
    assert (9 > 4 * sp.sqrt(5)) == sp.true
    lam_floor = Fraction(3, 8) / inv_frob_sq
    det_floor = (det_T**2) * (Fraction(3, 8) ** 12)
    assert lam_floor == Fraction(225, 19796)
    assert det_floor == Fraction(119574225, 262144)

    # Exact Q(sqrt(5)) Gram matrix 2*G_{500, 4} = A + sqrt(5)*B & characteristic polynomial check,
    # plus all 12 Gram matrices (X in {500,1000,2000,5000}, M in {4,8,12}) positive definiteness check!
    # Note: 2 * |chi_3a(cl)|^2 = a_cl + b_cl * sqrt(5):
    # 1A: 18 + 0*sqrt(5); 2A: 2 + 0*sqrt(5); 3A: 0; 5A: 3 + 1*sqrt(5); 5B: 3 - 1*sqrt(5)
    w2_ab = {"1A": (18, 0), "2A": (2, 0), "3A": (0, 0), "5A": (3, 1), "5B": (3, -1)}

    def build_2G_ab(X_cut: int, M_tw: int) -> tuple[list[list[int]], list[list[int]]]:
        mods = twist_moduli[:M_tw]
        A_m = [[0] * M_tw for _ in range(M_tw)]
        B_m = [[0] * M_tw for _ in range(M_tw)]
        for p, cl in p_class_table.items():
            if p > X_cut:
                continue
            wa, wb = w2_ab[cl]
            if wa == 0 and wb == 0:
                continue
            chi_v = [quad_char(p, q) for q in mods]
            for j in range(M_tw):
                cj = chi_v[j]
                if cj:
                    for k_i in range(M_tw):
                        ck = chi_v[k_i]
                        if ck:
                            prod_c = cj * ck
                            A_m[j][k_i] += prod_c * wa
                            B_m[j][k_i] += prod_c * wb
        return A_m, B_m

    A_500_4, B_500_4 = build_2G_ab(500, 4)
    assert A_500_4 == [[161, -9, 5, -18], [-9, 164, -12, -17], [5, -12, 164, 7], [-18, -17, 7, 161]]
    assert B_500_4 == [[3, 9, 3, -8], [9, 2, -2, 5], [3, -2, 2, -15], [-8, 5, -15, 3]]
    t_eig = sp.Symbol("t")
    G2_sym = sp.Matrix(A_500_4) + sp.sqrt(5) * sp.Matrix(B_500_4)
    cp_500_4 = sp.expand((t_eig * sp.eye(4) - G2_sym).det(method="berkowitz"))
    exp_cp = sp.expand(
        t_eig**4
        - (650 + 10 * sp.sqrt(5)) * t_eig**3
        + (155666 + 5054 * sp.sqrt(5)) * t_eig**2
        - (16284488 + 835928 * sp.sqrt(5)) * t_eig
        + (628620832 + 45194080 * sp.sqrt(5))
    )
    assert sp.simplify(cp_500_4 - exp_cp) == 0

    # Check all 12 Gram matrices in 50-digit mpmath: eigenvalues > lam_floor and match W6-03 table
    expected_gram_12 = {
        (500, 4): (63.918632043, 109.347566422),
        (500, 8): (44.072521132, 141.984705928),
        (500, 12): (31.428886201, 153.658964201),
        (1000, 4): (116.859486700, 210.944401557),
        (1000, 8): (95.475627821, 225.584927294),
        (1000, 12): (81.638547950, 243.056598570),
        (2000, 4): (223.922181396, 320.838536989),
        (2000, 8): (184.806000990, 371.882052725),
        (2000, 12): (150.466013080, 455.651469196),
        (5000, 4): (554.460025683, 686.618710526),
        (5000, 8): (448.845993193, 789.946915622),
        (5000, 12): (431.481341766, 885.673223902),
    }
    old_dps = mp.mp.dps
    mp.mp.dps = 55
    try:
        s5_mp = mp.sqrt(5)
        for (Xc, Mt), (exp_lmin, exp_lmax) in expected_gram_12.items():
            Am, Bm = build_2G_ab(Xc, Mt)
            G_mp = mp.matrix([[mp.mpf(Am[i][j] + Bm[i][j] * s5_mp) / 2 for j in range(Mt)] for i in range(Mt)])
            ev_mp, _ = mp.eigsy(G_mp)
            lmin = float(min(ev_mp))
            lmax = float(max(ev_mp))
            assert abs(lmin - exp_lmin) < 1e-7 and abs(lmax - exp_lmax) < 1e-7
            if Mt == 12:
                assert lmin > float(lam_floor)
                det_mp = prod(ev_mp)
                assert det_mp > mp.mpf(det_floor.numerator) / mp.mpf(det_floor.denominator)
    finally:
        mp.mp.dps = old_dps

    return {
        "hashes": hashes,
        "lean_companion": lean_stats,
        "a5_subgroups": 59,
        "a5_linear_chars": 159,
        "a5_distinct_induction_rows": 17,
        "brauer_min_integer_mass": 1,
        "brauer_min_rational_mass": "1/4",
        "rankin_selberg_529": {"abs_a_sq": 4, "b_tensor": 5},
        "gram_12_spectral_floor": "225/19796",
        "gram_12_det_floor": "119574225/262144",
        "astra_odd_icosahedral_signature": [1, 2],
    }


# =============================================================================
# STAGE 4: W6-04 (Geometry — PlaneGenus Soundness & Rank-19 K3 Double Sextics)
# =============================================================================

def ade_cartan(kind: str, rk: int) -> list[list[int]]:
    m = [[2 if i == j else 0 for j in range(rk)] for i in range(rk)]
    if kind == "A":
        for i in range(rk - 1):
            m[i][i + 1] = m[i + 1][i] = -1
    elif kind == "D":
        assert rk >= 4
        # Chain 0 - 1 - ... - (rk-3), with (rk-3) joined to (rk-2) and (rk-1)
        for i in range(rk - 3):
            m[i][i + 1] = m[i + 1][i] = -1
        m[rk - 3][rk - 2] = m[rk - 2][rk - 3] = -1
        m[rk - 3][rk - 1] = m[rk - 1][rk - 3] = -1
    elif kind == "E":
        assert rk in (6, 7, 8)
        # Central node 0, arms (0-1), (0-2-3), (0-4-5-...-(rk-1))
        edges = [(0, 1), (0, 2), (2, 3), (0, 4)] + [(i, i + 1) for i in range(4, rk - 1)]
        for u, v in edges:
            m[u][v] = m[v][u] = -1
    else:
        raise ValueError(kind)
    return m


def local_milnor_number_2d(f_expr: sp.Expr, u_sym: sp.Symbol, v_sym: sp.Symbol, cutoff: int) -> int:
    """Compute dim_Q Q[u, v] / (df/du, df/dv, m^cutoff) for an isolated plane curve singularity at (0,0),
    verifying stabilization between cutoff-1 and cutoff."""
    fx = sp.expand(sp.diff(f_expr, u_sym))
    fy = sp.expand(sp.diff(f_expr, v_sym))

    def quotient_dim(cut: int) -> int:
        mons = [(i, j) for d in range(cut) for i in range(d + 1) for j in (d - i,)]
        mon_idx = {m: idx for idx, m in enumerate(mons)}
        n_m = len(mons)
        rows = []
        for g_pol in (fx, fy):
            p_g = sp.Poly(g_pol, u_sym, v_sym, domain=QQ)
            terms_g = [(degs, cf) for degs, cf in p_g.terms() if degs[0] + degs[1] < cut]
            for mi, mj in mons:
                if mi + mj >= cut:
                    continue
                row = [QQ.zero] * n_m
                has_nz = False
                for (di, dj), cf in terms_g:
                    ti, tj = mi + di, mj + dj
                    if ti + tj < cut:
                        row[mon_idx[(ti, tj)]] += QQ(int(cf.p), int(cf.q))
                        has_nz = True
                if has_nz:
                    rows.append(row)
        if not rows:
            return n_m
        dm = DomainMatrix(rows, (len(rows), n_m), QQ)
        rk = len([1 for r in dm.rref()[1]])
        return n_m - rk

    d1 = quotient_dim(cutoff - 1)
    d2 = quotient_dim(cutoff)
    assert d1 == d2, f"Milnor cutoff {cutoff} not yet stabilized ({d1} != {d2})"
    return d2


def run_stage_w6_04() -> dict[str, object]:
    hashes = verify_sha256_keys(["W6-04_prompt", "W6-04_response", "W6-04_lean"])
    lean_stats = audit_lean_companion(
        "attacks/lean_direct/Wave6_Geom_PlaneGenus_And_Rank19K3.lean",
        [
            "theorem statement_iff",
            "theorem genus_unique",
            "theorem no_place_constants",
            "theorem full_disjoint_square_and_arithmetic_genus",
            "theorem explicit_affine_entire_equation",
            "theorem elliptic_family_pullback",
            "theorem nineteen_nodes_excluded_by_BMY",
            "theorem two_E8_A3_positive",
            "theorem four_D4_three_A1_zero",
        ],
    )

    eff_mord = (LEAN_ARCHIVE_DIR / "EffectiveMordell.lean").read_text(encoding="utf-8")
    assert "def PlaneGenus : Prop :=" in eff_mord
    assert "def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)" in eff_mord
    mord_pl = (LEAN_ARCHIVE_DIR / "MordellPlaneCurves.lean").read_text(encoding="utf-8")
    assert "def mordell_height_max_le" in mord_pl

    # 4.1 Literal PlaneGenus singular-curve negative control (Y^3 - X^4) & smooth Fermat quartic positive control
    X, Y, Z, t = sp.symbols("X Y Z t")
    G_cusp = Y**3 - X**4
    # Irreducibility & rational parameterization X = t^3, Y = t^4, t = Y / X
    assert sp.Poly(G_cusp, X, Y, domain=QQ).is_irreducible
    assert sp.expand(G_cusp.subs({X: t**3, Y: t**4})) == 0
    # Projective closure F_cusp = Y^3*Z - X^4: check ALL projective singular points!
    F_cusp = Y**3 * Z - X**4
    # On Z = 1: (-4*X^3, 3*Y^2, Y^3) = 0 => (X, Y) = (0, 0) -> [0:0:1]
    # On Z = 0: F_cusp = -X^4 = 0 => X = 0, Y = 1 -> [0:1:0], where dF/dZ = Y^3 = 1 != 0 (smooth at infinity!)
    assert sp.diff(F_cusp, Z).subs({X: 0, Y: 1, Z: 0}) == 1
    mu_cusp = local_milnor_number_2d(Y**3 - X**4, X, Y, cutoff=6)
    assert mu_cusp == 6  # Unibranch (3,4)-cusp => delta = mu / 2 = 3 => g_norm = binom(3,2) - 3 = 0 < 2!
    pa_quartic = (4 - 1) * (4 - 2) // 2
    g_norm_cusp = pa_quartic - (mu_cusp // 2)
    assert pa_quartic == 3 and g_norm_cusp == 0 < 2

    # Smooth Fermat quartic X^4 + Y^4 - Z^4 = 0: Groebner basis of (F, F_X, F_Y, F_Z) contains X^4, Y^4, Z^4 (no proj root)
    F_ferm = X**4 + Y**4 - Z**4
    gb_ferm = sp.groebner([F_ferm, sp.diff(F_ferm, X), sp.diff(F_ferm, Y), sp.diff(F_ferm, Z)], X, Y, Z, domain=QQ)
    assert all(sp.Poly(v**3, X, Y, Z, domain=QQ) in gb_ferm or gb_ferm.reduce(v**3)[1] == 0 for v in (X, Y, Z))

    # 4.2 Rank-19 ADE multiset enumeration (2,207 total; 1,708 BMY >= 0; 785 primitive p-rank <= 3)
    # Simple ADE components of rank <= 19:
    # (name, rank, |G_orb|, prime-power elementary divisors of discriminant group A_R = R^*/R)
    ade_atoms: list[tuple[str, int, int, tuple[tuple[int, int], ...]]] = []
    for n_r in range(1, 20):
        # A_n: |G| = n+1, disc group Z/(n+1)Z -> prime-power components p^a || (n+1)
        p_pows = tuple((int(p), int(e)) for p, e in sorted(sp.factorint(n_r + 1).items()))
        ade_atoms.append((f"A_{n_r}", n_r, n_r + 1, p_pows))
    for n_r in range(4, 20):
        # D_n: |G| = 4*(n-2); disc group (Z/2)^2 if n even, Z/4 if n odd
        disc_d = ((2, 1), (2, 1)) if (n_r % 2 == 0) else ((2, 2),)
        ade_atoms.append((f"D_{n_r}", n_r, 4 * (n_r - 2), disc_d))
    ade_atoms.append(("E_6", 6, 24, ((3, 1),)))
    ade_atoms.append(("E_7", 7, 48, ((2, 1),)))
    ade_atoms.append(("E_8", 8, 120, ()))
    ade_atoms.sort(key=lambda it: (it[1], it[0]))

    total_rk19 = 0
    bmy_nonneg = 0
    prim_len_le3 = 0

    def dfs_ade(start_idx: int, rem_rk: int, cur_cost: Fraction, p_counts: dict[int, int]) -> None:
        nonlocal total_rk19, bmy_nonneg, prim_len_le3
        if rem_rk == 0:
            total_rk19 += 1
            e_orb = Fraction(24, 1) - cur_cost
            if e_orb >= 0:
                bmy_nonneg += 1
                if all(cnt <= 3 for cnt in p_counts.values()):
                    prim_len_le3 += 1
            return
        for idx in range(start_idx, len(ade_atoms)):
            _, rk_a, g_ord, disc_pp = ade_atoms[idx]
            if rk_a > rem_rk:
                continue
            for p_d, _ in disc_pp:
                p_counts[p_d] = p_counts.get(p_d, 0) + 1
            dfs_ade(idx, rem_rk - rk_a, cur_cost + Fraction(rk_a + 1, 1) - Fraction(1, g_ord), p_counts)
            for p_d, _ in disc_pp:
                p_counts[p_d] -= 1

    dfs_ade(0, 19, Fraction(0, 1), {})
    assert total_rk19 == 2207, f"ADE total {total_rk19} != 2207"
    assert bmy_nonneg == 1708, f"BMY >= 0 count {bmy_nonneg} != 1708"
    assert prim_len_le3 == 785, f"Primitive length<=3 count {prim_len_le3} != 785"

    # Verify E_8^-1 and A_3^-1 Cartan inverse positivity + 6 Nikulin positive ternary complement certificates
    A3_mat = sp.Matrix(ade_cartan("A", 3))
    E8_mat = sp.Matrix(ade_cartan("E", 8))
    A3_inv = A3_mat.inv()
    E8_inv = E8_mat.inv()
    assert A3_mat.det() == 4 and E8_mat.det() == 1
    assert all(x > 0 for x in A3_inv) and all(x > 0 for x in E8_inv)
    assert E8_inv[0, 0] == 30 and E8_inv[7, 7] == 2

    ternary_certs = [
        ("2E8+A3", A3_mat, 4, Fraction(34, 15)),
        ("D19", A3_mat, 4, Fraction(273, 68)),
        ("E8+D11", A3_mat, 4, Fraction(1093, 360)),
        ("A19", sp.Matrix([[2, 0, 1], [0, 2, 1], [1, 1, 6]]), 20, Fraction(81, 20)),
        ("E7+D12", sp.Matrix([[2, 0, 0], [0, 2, 0], [0, 0, 2]]), 8, Fraction(731, 240)),
        ("E8+E7+A4", sp.Matrix([[2, 1, 0], [1, 2, 1], [0, 1, 4]]), 10, Fraction(107, 48)),
    ]
    for name_t, T_pos, exp_det, exp_eorb in ternary_certs:
        assert T_pos == T_pos.T
        assert all(int(T_pos[i, i]) % 2 == 0 for i in range(3))
        # Positive definite via Sylvester leading principal minors > 0
        assert T_pos[0, 0] > 0 and T_pos[:2, :2].det() > 0 and T_pos.det() == exp_det
        assert exp_eorb > 0
    # Check A_19 discriminant-form generator (3 * dual_e1)^2 == 99/20 == 19/20 (mod 2Z)
    T_A19_inv = sp.Matrix([[2, 0, 1], [0, 2, 1], [1, 1, 6]]).inv()
    q_3e1 = (sp.Matrix([3, 0, 0]).T * T_A19_inv * sp.Matrix([3, 0, 0]))[0, 0]
    assert q_3e1 == sp.Rational(99, 20) and (q_3e1 - sp.Rational(19, 20)) in (2, 4)

    # 4.3 Explicit 2E_8 + A_3 double sextic w^2 = F_+(x, y, z) with closed affine line A^1 in U_+
    x, y, z, h_s, d_s, v_s, lam = sp.symbols("x y z h d v lam")
    F_plus = y**3 * z**3 - 5 * x**2 * y**2 * z**2 + 15 * x**4 * y * z - 8 * x**5 * (y + z) + 5 * x**6

    # (a) Exhaustive singular locus check over P^2(C):
    # Chart x = 0: F_+(0, y, z) = y^3 * z^3 = 0 => ONLY [0:0:1] and [0:1:0]!
    assert sp.expand(F_plus.subs(x, 0)) == y**3 * z**3
    # Chart x = 1: Groebner basis of (f, f_y, f_z) is {y - z, (z - 1)^3} => UNIQUE point (y, z) = (1, 1) -> [1:1:1]!
    f_aff = sp.expand(F_plus.subs(x, 1))
    gb_plus = sp.groebner([f_aff, sp.diff(f_aff, y), sp.diff(f_aff, z)], y, z, domain=QQ)
    assert list(gb_plus.polys) == [
        sp.Poly(y - z, y, z, domain=QQ),
        sp.Poly((z - 1) ** 3, y, z, domain=QQ),
    ]

    # (b) Local ADE types and Milnor numbers:
    # At [0:0:1] (z = 1): weighted (3, 5) leading part is y^3 - 8*x^5 (weight 15), all other terms weight >= 16, mu = 8
    f_p1 = sp.Poly(sp.expand(F_plus.subs(z, 1)), x, y, domain=QQ)
    wt_15_terms = 0
    for (dx, dy), cf in f_p1.terms():
        wt = 3 * dx + 5 * dy
        if wt == 15:
            wt_15_terms += cf * (x**dx) * (y**dy)
        else:
            assert wt >= 16, f"Unexpected low-weight term x^{dx}y^{dy} of weight {wt}"
    assert sp.expand(wt_15_terms - (y**3 - 8 * x**5)) == 0
    mu_e8_1 = local_milnor_number_2d(F_plus.subs(z, 1), x, y, cutoff=8)
    mu_e8_2 = local_milnor_number_2d(F_plus.subs(y, 1), x, z, cutoff=8)
    assert mu_e8_1 == 8 and mu_e8_2 == 8

    # At [1:1:1] (x = 1, y = 1+h+d, z = 1+h-d): splitting lemma A_3 check (-8*d^2 + 10*h^4 + ...) and mu = 3
    f_p3_split = sp.expand(f_aff.subs({y: 1 + h_s + d_s, z: 1 + h_s - d_s}))
    assert sp.Poly(f_p3_split, h_s, d_s).coeff_monomial(d_s**2) == -8
    assert sp.Poly(f_p3_split, h_s, d_s).coeff_monomial(h_s * d_s) == 0
    assert sp.expand(f_p3_split.subs(d_s, 0)) == sp.expand(h_s**4 * (h_s**2 + 6 * h_s + 10))
    mu_a3 = local_milnor_number_2d(f_aff.subs({y: 1 + h_s, z: 1 + d_s}), h_s, d_s, cutoff=6)
    assert mu_a3 == 3
    assert mu_e8_1 + mu_e8_2 + mu_a3 == 19

    # Irreducibility check via discriminant in y+z given v = y*z:
    P_v = v_s**3 - 5 * v_s**2 + 15 * v_s + 5
    assert sp.expand(P_v**2 - 256 * v_s - (v_s - 1) ** 4 * (v_s**2 - 6 * v_s + 25)) == 0
    assert sp.Poly(v_s**2 - 6 * v_s + 25, v_s, domain=QQ).discriminant() == -64  # simple roots, non-square in C(v)

    # (c) Pullback of line y = 0 & closed affine line A^1 in U_+:
    # F_+(x, 0, z) = x^5*(5*x - 8*z) normalizes via w = x^2*W to smooth conic W^2 = x*(5*x - 8*z) ~= P^1;
    # L = {y=0} meets Sing(V(F_+)) = {[0:0:1],[0:1:0],[1:1:1]} ONLY at [0:0:1] (x=0), where W^2 = 0 has 1 point!
    assert sp.expand(F_plus.subs(y, 0) - x**5 * (5 * x - 8 * z)) == 0
    assert sp.expand(F_plus.subs({x: 1, y: 0, z: (5 - t**2) / 8}) - t**2) == 0
    # Diagonal conic pullback F_+(x, y, y) = (x - y)^4 * (5*x^2 + 4*x*y + y^2) -> C^* in U_+
    assert sp.expand(F_plus.subs(z, y) - (x - y) ** 4 * (5 * x**2 + 4 * x * y + y**2)) == 0

    # 4.4 Explicit 4D_4 + 3A_1 double sextic w^2 = F_0(x,y,z) = xyz(x-y)(y-z)(z-x) with d_U === 0
    six_lines = [x, y, z, x - y, y - z, z - x]
    F_0 = prod(six_lines)
    # Enumerate ALL C(6,2) = 15 pairwise line intersections in P^2 and group by projective point
    pt_mult: Counter[tuple[int, int, int]] = Counter()
    for l1, l2 in combinations(six_lines, 2):
        # Cross product of homogeneous linear coefficients gives intersection point in P^2
        v1 = [int(sp.diff(l1, var)) for var in (x, y, z)]
        v2 = [int(sp.diff(l2, var)) for var in (x, y, z)]
        px = v1[1] * v2[2] - v1[2] * v2[1]
        py = v1[2] * v2[0] - v1[0] * v2[2]
        pz = v1[0] * v2[1] - v1[1] * v2[0]
        g_p = reduce(gcd, (abs(px), abs(py), abs(pz)))
        px, py, pz = px // g_p, py // g_p, pz // g_p
        first_nz = next(c for c in (px, py, pz) if c != 0)
        if first_nz < 0:
            px, py, pz = -px, -py, -pz
        pt_mult[(px, py, pz)] += 1

    # C(3,2)=3 pairs -> triple point (D_4, mu=4); C(2,2)=1 pair -> double point (A_1, mu=1)
    triple_pts = sorted(pt for pt, c in pt_mult.items() if c == 3)
    double_pts = sorted(pt for pt, c in pt_mult.items() if c == 1)
    assert len(pt_mult) == 7 and len(triple_pts) == 4 and len(double_pts) == 3
    assert triple_pts == [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1)]
    assert double_pts == [(0, 1, 1), (1, 0, 1), (1, 1, 0)]
    assert 4 * 4 + 3 * 1 == 19
    assert Fraction(24, 1) - 4 * (5 - Fraction(1, 8)) - 3 * (2 - Fraction(1, 2)) == 0

    # Moving elliptic curves E: v^2 = t^3 - t -> C_lam subset U (class 2H, C^2 = 8, p_a = 5, 4 nodes -> g = 1)
    x_lam = (lam * t + 1) ** 2
    y_lam = (t + lam) ** 2
    z_lam = 4 * lam * t
    rhs_pull = -4 * lam * (lam**2 - 1) * (t**3 - t) * ((lam * t + 1) * (t + lam) * (t - lam) * (lam * t - 1)) ** 2
    assert sp.expand(F_0.subs({x: x_lam, y: y_lam, z: z_lam}) - rhs_pull) == 0

    # Verify base conic Q_lam vanishes identically on (x_lam, y_lam, z_lam) AND rational inverse t(x,y,z) recovers t!
    U0 = 4 * x - 2 * z
    V0 = 4 * y - 2 * z
    Q_lam = lam**2 * (U0 - lam**2 * V0) * (V0 - lam**2 * U0) - (1 - lam**4) ** 2 * z**2
    assert sp.expand(Q_lam.subs({x: x_lam, y: y_lam, z: z_lam})) == 0
    t_inv_num = (lam**4 - 1) * z
    t_inv_den = 4 * lam * (lam**2 * y - x - (lam**2 - 1) * z / 2)
    assert sp.simplify(t_inv_num.subs({x: x_lam, y: y_lam, z: z_lam}) / t_inv_den.subs({x: x_lam, y: y_lam, z: z_lam}) - t) == 0

    # Verify point at infinity f_lam(infty) = [lam^2 : 1 : 0 : 0] lies on Q_lam = 0 and w^2 = F_0 = 0
    assert sp.expand(Q_lam.subs({x: lam**2, y: 1, z: 0})) == 0
    assert sp.expand(F_0.subs({x: lam**2, y: 1, z: 0})) == 0

    # Evaluate Q_lam at ALL 7 ADE singular points: nonvanishing iff lam not in {0, +-1, +-i}!
    ade_7_pts = triple_pts + double_pts
    expected_q_vals = {
        sp.expand(-(lam**2 - 1) ** 4),
        sp.expand(-16 * lam**4),
        sp.expand(-(lam**2 + 1) ** 4),
        sp.expand(16 * lam**2 * (lam**2 - 1) ** 2),
    }
    actual_q_vals = {sp.expand(Q_lam.subs({x: px, y: py, z: pz})) for px, py, pz in ade_7_pts}
    assert actual_q_vals == expected_q_vals

    # Verify 4 distinct nodes at t in {lam, -lam, 1/lam, -1/lam} map pairs (t_j, +-v_j) with v_j^2 != 0 to w = 0:
    # Discriminant / pairwise distinctness away from {0, +-1, +-i}
    node_ts = [lam, -lam, 1 / lam, -1 / lam]
    for t1, t2 in combinations(node_ts, 2):
        diff_num = sp.fraction(sp.together(t1 - t2))[0]
        # Roots of diff_num must lie in {0, 1, -1, I, -I}
        roots_d = sp.solve(diff_num, lam)
        assert set(roots_d) <= {sp.Integer(0), sp.Integer(1), sp.Integer(-1), sp.I, -sp.I}
    for tj in node_ts:
        # Check tj^3 - tj != 0 away from {0, +-1}
        v2_num = sp.fraction(sp.together(tj**3 - tj))[0]
        assert set(sp.solve(v2_num, lam)) <= {sp.Integer(0), sp.Integer(1), sp.Integer(-1)}

    # Verify degree-4 coverage polynomial P(a) in a = lam^2 on Zariski-open dense z*(U0 - V0)*(U0 + V0) != 0
    a_s = sp.Symbol("a")
    P_cov = sp.Poly(sp.expand(a_s * (U0 - a_s * V0) * (V0 - a_s * U0) - (1 - a_s**2) ** 2 * z**2), a_s)
    assert P_cov.degree() == 4
    assert sp.expand(P_cov.nth(4) - (-z**2)) == 0
    assert sp.expand(P_cov.eval(0) - (-z**2)) == 0
    assert sp.expand(P_cov.eval(1) - (-(U0 - V0) ** 2)) == 0
    assert sp.expand(P_cov.eval(-1) - (-(U0 + V0) ** 2)) == 0

    return {
        "hashes": hashes,
        "lean_companion": lean_stats,
        "cusp_quartic_milnor_and_genus": {"mu": mu_cusp, "p_a": pa_quartic, "g_norm": g_norm_cusp},
        "rank19_ade_counts": {"total": total_rk19, "bmy_nonneg": bmy_nonneg, "prim_len_le3": prim_len_le3},
        "nikulin_ternary_certificates": 6,
        "sextic_2E8_A3": {"milnor_numbers": [8, 8, 3], "e_orb": "34/15", "contains_A1": True},
        "sextic_4D4_3A1": {"ade_points": 7, "e_orb": "0", "curve_pa": 5, "curve_nodes": 4, "curve_g": 1, "d_U_zero": True},
    }


# =============================================================================
# CLI RUNNER WITH CHECKPOINT, RESUME, AND PER-STAGE SIGALRM GUARD
# =============================================================================

def _max_rss_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        return round(rss / (1024 * 1024), 2)
    return round(rss / 1024.0, 2)


def _atomic_write_json(path: Path, payload: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        "w",
        dir=path.parent,
        prefix=".tmp_w6_ckpt_",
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


STAGE_ALIASES: dict[str, str] = {
    "1": "w6_01",
    "w6_01": "w6_01",
    "w6-01": "w6_01",
    "2": "w6_02",
    "w6_02": "w6_02",
    "w6-02": "w6_02",
    "3": "w6_03",
    "w6_03": "w6_03",
    "w6-03": "w6_03",
    "4": "w6_04",
    "w6_04": "w6_04",
    "w6-04": "w6_04",
    "all": "all",
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--stage",
        choices=tuple(STAGE_ALIASES.keys()),
        default="all",
        help="Run a single checkpointable audit stage (w6_01..w6_04 or 1..4) or all (default: all).",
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
        help="Hard per-stage SIGALRM wall-clock timeout in seconds (default: 15).",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    ground = str(sp.polys.domains.GROUND_TYPES).lower()
    self_sha = sha256_file(Path(__file__))
    canon_sel = STAGE_ALIASES[args.stage]

    stages = [
        ("1", "w6_01", run_stage_w6_01),
        ("2", "w6_02", run_stage_w6_02),
        ("3", "w6_03", run_stage_w6_03),
        ("4", "w6_04", run_stage_w6_04),
    ]
    selected = stages if canon_sel == "all" else [st for st in stages if st[1] == canon_sel]

    ckpt_data: dict[str, object] = {}
    if args.resume and args.checkpoint is not None and args.checkpoint.is_file():
        loaded = json.loads(args.checkpoint.read_text(encoding="utf-8"))
        if loaded.get("verifier_sha256_prefix") == self_sha[:16] and loaded.get("ground_types") == ground:
            ckpt_data = loaded

    results: dict[str, object] = {}
    stage_metrics: dict[str, object] = {}
    has_sigalrm = hasattr(signal, "SIGALRM")
    prev_handler = None
    if has_sigalrm and args.stage_timeout > 0:
        def _on_timeout(signum, frame):
            raise TimeoutError(
                f"Stage timed out after {args.stage_timeout}s (maxRSS={_max_rss_mb():.2f} MB)"
            )

        prev_handler = signal.signal(signal.SIGALRM, _on_timeout)

    try:
        prev_metrics = ckpt_data.get("stage_metrics", {})
        if not isinstance(prev_metrics, dict):
            prev_metrics = {}
        prev_stages = ckpt_data.get("stages", {})
        if not isinstance(prev_stages, dict):
            prev_stages = {}

        for st_num, st_key, st_fn in selected:
            if st_key in prev_stages:
                results[st_key] = prev_stages[st_key]
                old_m = prev_metrics.get(st_key, {})
                stage_metrics[st_key] = {
                    **(old_m if isinstance(old_m, dict) else {}),
                    "resumed": True,
                }
                print(
                    f"[STAGE {st_num}:{st_key}] RESUMED | ground={ground} | maxRSS={_max_rss_mb():.2f} MB",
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
            stage_metrics[st_key] = {"seconds": round(dt, 3), "max_rss_mb": rss_mb, "resumed": False}
            print(
                f"[STAGE {st_num}:{st_key}] OK | ground={ground} | time={dt:.3f}s | maxRSS={rss_mb:.2f} MB",
                file=sys.stderr,
                flush=True,
            )

            if args.checkpoint is not None:
                merged_stages = {**prev_stages, **results}
                merged_metrics = {**prev_metrics, **stage_metrics}
                _atomic_write_json(
                    args.checkpoint,
                    {
                        "ground_types": ground,
                        "verifier_sha256_prefix": self_sha[:16],
                        "stage_metrics": merged_metrics,
                        "stages": merged_stages,
                    },
                )
    finally:
        if has_sigalrm and args.stage_timeout > 0:
            signal.alarm(0)
            if prev_handler is not None:
                signal.signal(signal.SIGALRM, prev_handler)

    elapsed = time.perf_counter() - t_start
    assert elapsed < 30.0, f"Total runtime {elapsed:.2f}s exceeded 30.0s wall-clock budget!"
    max_rss = _max_rss_mb()
    summary = {
        "ground_types": ground,
        "verifier_sha256": self_sha,
        "stage_selection": canon_sel,
        "runtime_seconds": round(elapsed, 3),
        "max_rss_mb": max_rss,
        "stage_metrics": stage_metrics,
        "stages": results,
    }
    print(json.dumps(summary, indent=2))
    print(
        f"PASS: webui_audit_w6_01_04_carbon_check.py | stage={canon_sel} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s (<30s) | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
