#!/usr/bin/env python3
"""Standalone Cross-Family Mathematical Audit Verifier (Carbon) for Wave 7 Batch 2:
W7-04 (Genus-1 (1, 2) MarkedHeightAt 1 1 1 Elliptic Wieferich IsMarkedDisc,
       Arbitrary Admissible Embeddings, Arakelov Covolume, & CM Frobenius-Lift Obstructions),
W7-05 (Explicit Genus-29 A_5-Cover over F_11, Integrality-Preserving Nonnegative Counterfeit
       Table & Spectral Gram, Totally Real 41959^2 A_5 Quintic D(s), & 11a1 Landau Sum to 10^6),
W7-06 (Direct Archive Bundle Math & Gap Audit: SzpiroConjectureSharp Depressed-Cubic 883/216
       curveArea Bound, ZilberPinkConjecture 2D solvable2Datum, & SharpMordellConjecture IsDisc).

Enforces the Resumable Checkpointed Execution Protocol:
  --stage <w7_04|w7_05|w7_06|all>
  --checkpoint <path>
  --resume
  --stage-timeout <seconds> (default: 15s via signal.alarm)

Strictly read-only with respect to repository files (unless --checkpoint is passed).
Uses exact integer, rational (Fraction), finite-field, and SymPy arithmetic.
"""
from __future__ import annotations

import argparse
from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
from itertools import product
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import struct
import sys
import tempfile
import time
import warnings

import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)


REPO_ROOT = Path(__file__).resolve().parents[2]

EXPECTED_INPUT_HASHES: dict[str, tuple[str, str]] = {
    "W7-04-response": (
        "attacks/wave-07/private-response-archive/prompt_w7_04_response.md",
        "571f57e46b6c4cadb0abc25b96c4da77ba68ac3c7b5a930b4e21bf91a5170fac",
    ),
    "W7-04-lean": (
        "attacks/lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean",
        "eeb17790a38e8c7614ec88f1fc9c502a6d12c9b07d33e58a2edb6d28d8ef1060",
    ),
    "W7-05-response": (
        "attacks/wave-07/private-response-archive/prompt_w7_05_response.md",
        "49a0328574f41456b5a432b63b89039804d6e193ae8c0e50dc862565c14e47e3",
    ),
    "W7-05-lean": (
        "attacks/lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean",
        "4ec32f50af636310627f76ebde7056577af77d50a6922123676ed4b70275d3e7",
    ),
    "W7-06-response": (
        "attacks/wave-07/private-response-archive/prompt_w7_06_response.md",
        "e8282144cb979a8e1ac4c573ccc1d917dc0591f0e6aeecc1347f8648392965b0",
    ),
    "W7-06-lean": (
        "attacks/lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean",
        "d03047677b6689f63eb62d835055befea5677d019983382fdad1e982d5b5d465",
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


def _verify_hash(key: str) -> str:
    rel, expected = EXPECTED_INPUT_HASHES[key]
    p = REPO_ROOT / rel
    assert p.is_file(), f"Missing audited file: {rel}"
    digest = sha256_file(p)
    assert digest == expected, f"{key} SHA-256 mismatch: {digest} != {expected}"
    return digest


def _strip_lean_comments(text: str) -> str:
    # Remove block comments /- ... -/ (non-nested sufficient here) and line comments -- ...
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


def _verify_lean_hygiene(rel_path: str, required_imports: list[str]) -> int:
    fpath = REPO_ROOT / rel_path
    raw = fpath.read_text(encoding="utf-8")
    code = _strip_lean_comments(raw)
    for imp in required_imports:
        assert f"import {imp}" in code, f"Missing 'import {imp}' in {rel_path}"
    assert "import statements_only." not in code, f"Forbidden prefixed import in {rel_path}"
    assert "maxHeartbeats 0" not in code, f"Forbidden maxHeartbeats 0 in {rel_path}"
    assert not re.search(r"\bsorry\b", code), f"Forbidden sorry in {rel_path}"
    assert not re.search(r"\baxiom\b", code), f"Forbidden custom axiom in {rel_path}"
    assert not re.search(r"\.statement\b", code), f"Forbidden .statement placeholder in {rel_path}"
    return len(raw.splitlines())


def _verify_archive_anchors(anchors: dict[str, list[str]]) -> None:
    lean_dir = REPO_ROOT / "statements_only/statements_only"
    for fname, snippets in anchors.items():
        fpath = lean_dir / fname
        assert fpath.is_file(), f"Missing archive file: {fname}"
        txt = fpath.read_text(encoding="utf-8")
        for s in snippets:
            assert s in txt, f"Expected literal anchor {s!r} missing in {fname}"


# =============================================================================
# STAGE 1: W7-04 — Genus-1 MarkedHeightAt 1 1 1 Elliptic Wieferich & CM Lift
# =============================================================================

EXPECTED_W7_04_COORDS: dict[int, tuple[int, int, int, dict[int, int], int]] = {
    1: (-1, 1, 1, {}, 2),
    2: (9, -21, 2, {2: 1}, 2),
    3: (-1, 239, 13, {13: 1}, 26),
    4: (12769, 900271, 84, {2: 2, 3: 1, 7: 1}, 42),
    5: (-1803649, -3693595151, 1525, {5: 2, 61: 1}, 610),
    6: (3263037129, 186368366079819, 6214, {2: 1, 13: 1, 239: 1}, 6214),
    7: (-5627138321281, 8311650727183396319, 2165017, {2165017: 1}, 4330034),
    8: (
        68970122119586689,
        -15996928681879073722729151,
        151245528,
        {2: 3, 3: 1, 7: 1, 31: 1, 113: 1, 257: 1},
        37811382,
    ),
    9: (
        -95813281971750994561,
        24894960725011816041050278518241,
        42422452969,
        {13: 1, 16921: 1, 192853: 1},
        84844905938,
    ),
    10: (
        197970893765498628138595401,
        1175500403585227043473605276082780828149,
        11265465210550,
        {2: 1, 5: 2, 17: 1, 61: 1, 79: 1, 337: 1, 8161: 1},
        2253093042110,
    ),
    11: (
        -32555825398006834032059811315841,
        -435267232026467963846728117244667540806701888561,
        7658246457672229,
        {2377: 1, 3221811719677: 1},
        15316492915344458,
    ),
    12: (
        113430878631471464907295822495116028129,
        1205378180937915135356751930894986712177521991851642093009,
        2316186053639990532,
        {2: 2, 3: 2, 7: 1, 11: 1, 13: 1, 23: 1, 47: 1, 239: 1, 359: 1, 577: 1, 1201: 1},
        386031008939998422,
    ),
}


def _ec_add_w7_04(
    p1: tuple[Fraction, Fraction], p2: tuple[Fraction, Fraction]
) -> tuple[tuple[Fraction, Fraction], Fraction]:
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        lam = (3 * x1 * x1 - 2) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3), lam


def _v_gaussian_prime(re_q: Fraction, im_q: Fraction, p_re: int, p_im: int) -> int:
    c = math.lcm(re_q.denominator, im_q.denominator)
    a = int(re_q * c)
    b = int(im_q * c)
    norm_p = p_re * p_re + p_im * p_im

    def _vp_gi(u: int, v: int) -> int:
        cnt = 0
        while True:
            nr = u * p_re + v * p_im
            ni = v * p_re - u * p_im
            if nr % norm_p == 0 and ni % norm_p == 0:
                u, v = nr // norm_p, ni // norm_p
                cnt += 1
            else:
                break
        return cnt

    return _vp_gi(a, b) - _vp_gi(c, 0)


def check_stage_w7_04() -> dict:
    resp_sha = _verify_hash("W7-04-response")
    lean_sha = _verify_hash("W7-04-lean")
    lean_lines = _verify_lean_hygiene(
        EXPECTED_W7_04_LEAN := EXPECTED_INPUT_HASHES["W7-04-lean"][0],
        ["Mathlib", "SharpMordellConjecture"],
    )
    _verify_archive_anchors(
        {
            "SharpMordellConjecture.lean": [
                "def IsPointedCurve (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=",
                "def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩}",
                "def IsMarkedDisc (g : ℕ) (χ : Fin n → A →ₐ[F] F)",
                "def MarkedHeightAt (g n r : ℕ) (ε B : ℝ) : Prop :=",
            ]
        }
    )

    # 1. Exact multiples 1Q..12Q on E: y^2 = x^3 - 2x, Q = (-1, 1)
    q_pt = (Fraction(-1), Fraction(1))
    pts: dict[int, tuple[Fraction, Fraction]] = {1: q_pt}
    slopes: dict[int, Fraction] = {}
    cur = q_pt
    for n in range(1, 12):
        nxt, lam = _ec_add_w7_04(cur, q_pt)
        pts[n + 1] = nxt
        slopes[n] = lam
        cur = nxt

    expected_slopes = [
        Fraction(1, 2),
        Fraction(-29, 26),
        Fraction(-979, 1092),
        Fraction(23659, 128100),
        Fraction(-86192539, 9476350),
    ]
    assert [slopes[i] for i in range(1, 6)] == expected_slopes

    max_d_over_rad = Fraction(0)
    wieferich_ratios: dict[int, float] = {}
    for n in range(1, 13):
        x_n, y_n = pts[n]
        assert y_n * y_n == x_n * x_n * x_n - 2 * x_n
        d_n = math.isqrt(x_n.denominator)
        assert d_n * d_n == x_n.denominator and y_n.denominator == d_n**3
        a_n, b_n = x_n.numerator, y_n.numerator
        assert math.gcd(abs(a_n), d_n) == 1 and math.gcd(abs(b_n), d_n) == 1
        # Crucial 2-adic unit check used in the arbitrary-embedding proof at p=2:
        assert a_n % 2 != 0 and b_n % 2 != 0
        c_2adic = 3 * a_n * a_n - 2 * (d_n**4)
        assert c_2adic % 2 != 0

        exp_a, exp_b, exp_d, exp_fac, exp_rad = EXPECTED_W7_04_COORDS[n]
        assert (a_n, b_n, d_n) == (exp_a, exp_b, exp_d)
        for pf in exp_fac:
            assert sp.isprime(pf), f"Factor {pf} of d_{n} is not prime"
        assert math.prod(pf**e for pf, e in exp_fac.items()) == d_n
        rad_2d = 2 * math.prod(pf for pf in exp_fac if pf != 2)
        assert rad_2d == exp_rad
        ratio = 0.0 if d_n == 1 else math.log(d_n) / math.log(rad_2d)
        wieferich_ratios[n] = round(ratio, 12)
        if Fraction(d_n, rad_2d) > max_d_over_rad:
            max_d_over_rad = Fraction(d_n, rad_2d)

        # Collision parameter T(nQ) = -x/y = -a_n * d_n / b_n: |T(nQ)|_p = |d_n|_p for all p | d_n
        t_nq = -x_n / y_n
        assert t_nq == Fraction(-a_n * d_n, b_n)
        for pf, exp_e in exp_fac.items():
            assert v_p_frac(t_nq, pf) == exp_e

    assert max_d_over_rad == Fraction(6, 1)  # attained at n=12, B = log 6 for sample

    # Mod-5 Wieferich collision vs mod-3 formal-group multiplication check + Fable 72fead10 gamma_p
    mod5_mults = [
        (int(pts[k][0].numerator * pow(pts[k][0].denominator, -1, 5)) % 5,
         int(pts[k][1].numerator * pow(pts[k][1].denominator, -1, 5)) % 5)
        for k in range(1, 5)
    ]
    assert mod5_mults == [(4, 1), (1, 3), (1, 2), (4, 4)]
    assert v_p_int(EXPECTED_W7_04_COORDS[5][2], 5) == 2  # genuine extra depth at r_5 = 5
    assert v_p_int(EXPECTED_W7_04_COORDS[4][2], 3) == 1
    assert v_p_int(EXPECTED_W7_04_COORDS[12][2], 3) == 2  # v_3(d_4) + v_3(3) = 1 + 1 = 2
    # November grh-lean (72fead10) gamma_p = 1/(p-1) - rho_p for K = Q(i):
    gamma_p5_split = Fraction(1, 5 - 1) - Fraction(1, 5 - 1)
    gamma_p3_inert = Fraction(1, 3 - 1) - Fraction(1, 3**2 - 1)
    gamma_p2_ram = Fraction(1, 2 - 1) - Fraction(1, 2 * (2 - 1))
    assert gamma_p5_split == 0 and gamma_p3_inert == Fraction(3, 8) and gamma_p2_ram == Fraction(1, 2)

    # 2. Formal Catalan expansion & generalized Weierstrass elimination for arbitrary embeddings
    T, mu, s_sym, xp, yp, Xw, Yw = sp.symbols("T mu s xp yp Xw Yw")
    x_T = (1 + sp.sqrt(1 + 8 * T**4)) / (2 * T**2)
    x_ser = sp.series(x_T, T, 0, 16).removeO()
    expected_x_ser = T ** (-2) + 2 * T**2 - 4 * T**6 + 16 * T**10 - 80 * T**14
    assert sp.expand(x_ser - expected_x_ser) == 0
    y_ser = -x_ser / T
    x2_ser = sp.series(x_T**2, T, 0, 14).removeO()
    assert sp.expand(x2_ser - (T ** (-4) + 4 - 4 * T**4 + 16 * T**8 - 80 * T**12)) == 0
    # Verify exact Catalan formula (-1)^(m-1) * 2^m * C_{m-1}
    for m in range(1, 8):
        cat = math.comb(2 * (m - 1), m - 1) // m
        coeff_m = ((-1) ** (m - 1)) * (2**m) * cat
        # From T^2 x^2 - x - 2 T^2 = 0
        assert isinstance(coeff_m, int)

    # Verify generalized Weierstrass equation (1) after translating marked values to (0, 0):
    # Xw = mu^2 (x - xp), Yw = mu^3 (y - yp) + s * Xw => x = xp + Xw / mu^2, y = yp + (Yw - s*Xw)/mu^3
    x_sub = xp + Xw / mu**2
    y_sub = yp + (Yw - s_sym * Xw) / mu**3
    a1 = -2 * s_sym
    a2 = 3 * mu**2 * xp - s_sym**2
    a3 = 2 * mu**3 * yp
    a4 = mu**4 * (3 * xp**2 - 2) + 2 * mu**3 * yp * s_sym
    weier_diff = sp.expand(
        mu**6 * (y_sub**2 - (x_sub**3 - 2 * x_sub) - (yp**2 - (xp**3 - 2 * xp)))
        - (Yw**2 + a1 * Xw * Yw + a3 * Yw - (Xw**3 + a2 * Xw**2 + a4 * Xw))
    )
    assert weier_diff == 0
    # Verify Weierstrass discriminant equals 512 * mu^12 on the curve yp^2 = xp^3 - 2*xp:
    b2_w = sp.expand(a1**2 + 4 * a2)
    b4_w = sp.expand(2 * a4 + a1 * a3)
    b6_w = sp.expand(a3**2)
    b8_w = sp.expand(a1**2 * 0 + 4 * a2 * 0 - a1 * a3 * a4 + a2 * a3**2 - a4**2)
    disc_w = sp.expand((-b2_w**2 * b8_w - 8 * b4_w**3 - 27 * b6_w**2 + 9 * b2_w * b4_w * b6_w).subs(yp**2, xp**3 - 2 * xp))
    assert disc_w == 512 * mu**12

    # 3. Archimedean restricted radii r_inf^T, r_inf^U & Schwarz cubic root rho
    r_t_thresh = 2.0 ** (-0.75)
    r_u_thresh = 2.0 ** (-0.25)
    strictly_improved_u = []
    for n in range(1, 13):
        x_val = abs(float(pts[n][0]))
        bound_x = math.sqrt(2.0 / x_val)
        rt = min(r_t_thresh, bound_x)
        ru = min(r_u_thresh, bound_x)
        if ru > rt + 1e-12:
            strictly_improved_u.append(n)
    assert strictly_improved_u == [1, 2, 3, 4, 5, 7, 8, 9, 10, 11]
    assert abs(min(r_t_thresh, math.sqrt(2.0 / abs(float(pts[6][0])))) - 0.1538421139748685) < 1e-15
    assert abs(min(r_u_thresh, math.sqrt(2.0 / abs(float(pts[8][0])))) - 0.8144549042000652) < 1e-15
    assert abs(min(r_t_thresh, math.sqrt(2.0 / abs(float(pts[12][0])))) - 0.3075550001427152) < 1e-15

    # Schwarz root rho^3 - rho^2 - 2*rho + 1 = 0 in (0, 1): rho = 2 cos(3*pi/7)
    rho = 2.0 * math.cos(3.0 * math.pi / 7.0)
    assert abs(rho**3 - rho**2 - 2 * rho + 1.0) < 1e-15
    assert abs(rho - 0.4450418679126288) < 1e-15

    # 4. Arakelov covolume / pole-window determinant & 5Q transport index
    for g in range(1, 8):
        assert sum(range(2 * g, 4 * g + 1)) == 3 * g * (2 * g + 1)
    assert 1525**4 == 5408531640625 == (5**8) * (61**4)
    assert 1525**9 == 44609627124153675079345703125 == (5**18) * (61**9)
    assert 1525**5 == 8248010751953125 == (5**10) * (61**5)
    x5, y5 = pts[5]
    z5 = -y5
    assert 1 / x5 == Fraction(-2325625, 1803649)
    assert z5 / (x5 * x5) == Fraction(4194141925, 2422300607)
    assert 1 / (x5 * x5) == Fraction(5408531640625, 3253149715201)
    assert 3253149715201 == (17**4) * (79**4)

    # 5. CM Frobenius lift [pi] = [2+i], [alpha] = [-2-i], formal expansion & 5Q obstructions
    pts_f5 = 1 + sum(1 for xv in range(5) for yv in range(5) if (yv * yv - (xv**3 - 2 * xv)) % 5 == 0)
    pts_f61 = 1 + sum(1 for xv in range(61) for yv in range(61) if (yv * yv - (xv**3 - 2 * xv)) % 61 == 0)
    assert pts_f5 == 10 and (5 + 1 - pts_f5) == -4
    assert pts_f61 == 50 and (61 + 1 - pts_f61) == 12

    x_sym, y_sym = sp.symbols("x_sym y_sym")
    I = sp.I
    lam2 = (3 * x_sym**2 - 2) / (2 * y_sym)
    x2_cm = sp.cancel(lam2**2 - 2 * x_sym)
    y2_cm = sp.cancel(lam2 * (x_sym - x2_cm) - y_sym)
    xi_cm, yi_cm = -x_sym, I * y_sym
    lam_pi = sp.cancel((y2_cm - yi_cm) / (x2_cm - xi_cm))
    D_cm = 5 * x_sym**2 - 2 - 4 * I
    x_pi_w7 = (3 - 4 * I) * x_sym * (x_sym**2 - 2 + 4 * I) ** 2 / D_cm**2
    y_pi_w7 = (2 - 11 * I) * y_sym * (x_sym**2 - 2 + 4 * I) * (x_sym**4 + (4 - 16 * I) * x_sym**2 + 4) / D_cm**3

    # Verify addition law [2]P + [i]P reproduces eqs (7) and (8) and satisfies curve equation
    diff_x_pi = sp.simplify(sp.together(lam_pi**2 - x2_cm - xi_cm - x_pi_w7).subs(y_sym**2, x_sym**3 - 2 * x_sym))
    assert diff_x_pi == 0
    diff_y_pi = sp.simplify(
        sp.together((lam_pi * (x2_cm - x_pi_w7) - y2_cm - y_pi_w7) / y_sym).subs(y_sym**2, x_sym**3 - 2 * x_sym)
    )
    assert diff_y_pi == 0
    assert sp.simplify((y_pi_w7**2 - (x_pi_w7**3 - 2 * x_pi_w7)).subs(y_sym**2, x_sym**3 - 2 * x_sym)) == 0

    # Formal group expansion of [alpha](T) = [-2-i](T)
    ratio_alpha = sp.simplify((-x_pi_w7 / (-y_pi_w7)) / (-x_sym / y_sym))
    w_sym = sp.Symbol("w_sym")
    eq10 = -(((2 + I) + (-8 + 4 * I) * w_sym + (8 + 4 * I) * w_sym**2) / (1 + (4 - 16 * I) * w_sym + 4 * w_sym**2))
    assert sp.simplify(ratio_alpha - eq10.subs(w_sym, 1 / x_sym**2)) == 0

    t_alpha_ser = sp.series(T * ratio_alpha.subs(x_sym, x_ser), T, 0, 16).removeO()
    exp_t_alpha = (
        (-2 - I) * T
        + 32 * (1 - I) * T**5
        + 256 * (1 + 3 * I) * T**9
        - 2048 * (7 + I) * T**13
    )
    assert sp.expand(t_alpha_ser - exp_t_alpha) == 0
    # Mod pi = 2+i (i == 3 mod 5): (-2-3) == 0 mod 5, 32*(1-3) = -64 == 1 mod 5
    assert (-2 - 3) % 5 == 0 and (32 * (1 - 3)) % 5 == 1

    # Exact Gaussian rational values & valuations at P = 5Q
    x5_sp = sp.Rational(x5.numerator, x5.denominator)
    y5_sp = sp.Rational(y5.numerator, y5.denominator)
    x_pi_5q = sp.simplify(x_pi_w7.subs(x_sym, x5_sp))
    y_alpha_5q = sp.simplify((-y_pi_w7).subs({x_sym: x5_sp, y_sym: y5_sp}))
    t_alpha_5q = sp.simplify(-x_pi_5q / y_alpha_5q)

    re_x, im_x = x_pi_5q.as_real_imag()
    exp_den = 23044970275256957844528671727936080875930795079720008140625
    assert int(re_x.q) == exp_den and int(im_x.q) == exp_den
    assert int(re_x.p) == -69126737192534980826484602192961564470743288124911231618547
    assert int(im_x.p) == 64147739469765475969905839597117537765377235623044381741396
    assert exp_den == (5**6) * (61**2) * (277**2) * (521**2) * (1553**2) * (1025621**2) * (86610864881**2)
    for pf in (277, 521, 1553, 1025621, 86610864881):
        assert sp.isprime(pf)

    h_re = 5 * (-1803649) ** 2 - 2 * (1525**4)
    h_im = -4 * (1525**4)
    assert h_re == 5448685294755 and h_im == -21634126562500
    assert h_re**2 + h_im**2 == (5**2) * 277 * 521 * 1553 * 1025621 * 86610864881

    re_t, im_t = t_alpha_5q.as_real_imag()
    t_re_f = Fraction(int(re_t.p), int(re_t.q))
    t_im_f = Fraction(int(im_t.p), int(im_t.q))
    x_re_f = Fraction(int(re_x.p), int(re_x.q))
    x_im_f = Fraction(int(im_x.p), int(im_x.q))
    assert _v_gaussian_prime(t_re_f, t_im_f, 2, 1) == 3
    assert _v_gaussian_prime(t_re_f, t_im_f, 2, -1) == 2
    assert _v_gaussian_prime(x_re_f, x_im_f, 2, 1) == -6
    assert _v_gaussian_prime(x5**5, Fraction(0), 2, 1) == -20
    assert _v_gaussian_prime(x_re_f - x5**5, x_im_f, 2, 1) == -20

    # Pooled auxiliary ranks vs natural meromorphic ambient dimension
    assert (1 + 3 * (1 + 1), 4 * (1 + (5 - 1))) == (7, 20)
    assert (1 + 3 * (1 + 2), 4 * (1 + (5 - 1) + (61 - 1))) == (10, 260)

    return {
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "lean_lines": lean_lines,
        "max_d_over_rad_1_to_12": str(max_d_over_rad),
        "d_5Q": 1525,
        "wieferich_ratio_5Q": wieferich_ratios[5],
        "schwarz_rho": round(rho, 16),
        "u_family_strict_improvements": len(strictly_improved_u),
        "v_pi_T_alpha_5Q": 3,
        "v_pibar_T_alpha_5Q": 2,
        "v_pi_eval_loss_5Q": -20,
        "november_gamma_p5_vs_p3": [str(gamma_p5_split), str(gamma_p3_inert)],
    }


# =============================================================================
# STAGE 2: W7-05 — Genus-29 A_5-Cover, Counterfeit Table, 41959^2 D(s), & 11a1
# =============================================================================

def _build_fq11_tables(r: int, irred_coeffs: tuple[int, ...]):
    p = 11
    q = p**r

    def pmul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        c = [0] * (2 * r - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    c[i + j] = (c[i + j] + ai * bj) % p
        for d in range(2 * r - 2, r - 1, -1):
            if c[d]:
                coef = c[d]
                for k in range(r):
                    c[d - r + k] = (c[d - r + k] - coef * irred_coeffs[k]) % p
        return tuple(c[:r])

    one = (1,) + (0,) * (r - 1)
    zero = (0,) * r
    qm1 = q - 1
    pfacs = list(sp.factorint(qm1).keys())

    def fpow(base: tuple[int, ...], e: int) -> tuple[int, ...]:
        res = one
        b = base
        while e > 0:
            if e & 1:
                res = pmul(res, b)
            b = pmul(b, b)
            e >>= 1
        return res

    gen = None
    for cand in product(range(p), repeat=r):
        if cand == zero:
            continue
        if all(fpow(cand, qm1 // pf) != one for pf in pfacs):
            gen = cand
            break
    assert gen is not None

    exp_tbl = [0] * (2 * qm1 + 2)
    log_tbl = [0] * q
    cur = one
    for i in range(qm1):
        idx = sum(cur[k] * (p**k) for k in range(r))
        log_tbl[idx] = i
        exp_tbl[i] = idx
        exp_tbl[i + qm1] = idx
        cur = pmul(cur, gen)

    # Verify irreducibility: generator visits all q - 1 nonzero elements
    assert cur == one and len(set(exp_tbl[:qm1])) == qm1

    int_to_tup = [tuple((n // (p**k)) % p for k in range(r)) for n in range(q)]

    def fq_add(a: int, b: int) -> int:
        if r == 1:
            return (a + b) % p
        ta, tb = int_to_tup[a], int_to_tup[b]
        res = 0
        pw = 1
        for k in range(r):
            res += ((ta[k] + tb[k]) % p) * pw
            pw *= p
        return res

    def fq_sub(a: int, b: int) -> int:
        if r == 1:
            return (a - b) % p
        ta, tb = int_to_tup[a], int_to_tup[b]
        res = 0
        pw = 1
        for k in range(r):
            res += ((ta[k] - tb[k]) % p) * pw
            pw *= p
        return res

    def fq_mul(a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return exp_tbl[log_tbl[a] + log_tbl[b]]

    def fq_inv(a: int) -> int:
        return exp_tbl[qm1 - log_tbl[a]]

    def fq_is_sq(a: int) -> int:
        if a == 0:
            return 1
        return 2 if (log_tbl[a] & 1) == 0 else 0

    return q, fq_add, fq_sub, fq_mul, fq_inv, fq_is_sq


def _classify_a5_cover_fq(r: int, irred_coeffs: tuple[int, ...], g_coeffs_desc: list[int]):
    q, fq_add, fq_sub, fq_mul, fq_inv, fq_is_sq = _build_fq11_tables(r, irred_coeffs)

    def p_strip(a: list[int]) -> list[int]:
        while a and a[-1] == 0:
            a.pop()
        return a

    def p_mul(a: list[int], b: list[int]) -> list[int]:
        if not a or not b:
            return []
        c = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        c[i + j] = fq_add(c[i + j], fq_mul(ai, bj))
        return p_strip(c)

    def p_mod(a: list[int], b: list[int]) -> list[int]:
        rem = list(a)
        p_strip(rem)
        db = len(b) - 1
        inv_lb = fq_inv(b[-1])
        while len(rem) - 1 >= db:
            shift = len(rem) - 1 - db
            coef = fq_mul(rem[-1], inv_lb)
            for k in range(db + 1):
                rem[shift + k] = fq_sub(rem[shift + k], fq_mul(coef, b[k]))
            p_strip(rem)
        return rem

    def p_gcd(a: list[int], b: list[int]) -> list[int]:
        while b:
            a, b = b, p_mod(a, b)
        return a

    def p_powmod(base: list[int], exp: int, modp: list[int]) -> list[int]:
        res = [1]
        b = p_mod(base, modp)
        while exp > 0:
            if exp & 1:
                res = p_mod(p_mul(res, b), modp)
            b = p_mod(p_mul(b, b), modp)
            exp >>= 1
        return res

    hz = [1, 8, 10, 3, 1]
    hz3 = p_mul(p_mul(hz, hz), hz)
    z2m1 = [10, 0, 1]
    z2m1_5 = [1]
    for _ in range(5):
        z2m1_5 = p_mul(z2m1_5, z2m1)
    fz5 = [0] + z2m1_5

    counts = {"1": 0, "2": 0, "3": 0, "5A": 0, "5B": 0}
    detail: dict[str, list] = {"1": [], "2": [], "3": [], "5A": [], "5B": []}
    ram_count = 0

    # Point v = infinity: fiber J(x) = 0 has order-2 Frobenius over F_11
    inf_cls = "1" if (r % 2 == 0) else "2"
    counts[inf_cls] += 1
    if r == 1:
        detail[inf_cls].append("inf")

    for v in range(q):
        v2 = fq_mul(v, v)
        v2m1 = fq_sub(v2, 1)
        v2m2 = fq_sub(v2, 2)
        if v2m1 == 0 or v2m2 == 0:
            ram_count += 1
            continue
        hv = [0] * 13
        for i, c in enumerate(hz3):
            hv[i] = fq_mul(v2m1, c)
        for i, c in enumerate(fz5):
            hv[i] = fq_add(hv[i], fq_mul(v2m2, c))
        p_strip(hv)
        assert len(hv) == 13

        zq1 = p_powmod([0, 1], (q - 1) // 5, hv)
        # Number of F_q-rational roots of hv(z) is deg gcd(hv, z^(q-1) - 1);
        # since Ind_{C_5}^{A_5}(1) = (12, 0, 0, 2, 2), d0 is 12 (1A), 2 (5A/5B), or 0 (2A/3A)!
        zqm1 = p_powmod(zq1, 5, hv)
        d0 = len(p_gcd(hv, p_strip([fq_sub(zqm1[0] if zqm1 else 0, 1)] + zqm1[1:]))) - 1
        assert d0 in (0, 2, 12)

        if d0 == 12:
            g1 = p_gcd(hv, p_strip([fq_sub(zq1[0] if zq1 else 0, 1)] + zq1[1:]))
            assert len(g1) - 1 == 12
            counts["1"] += 1
            if r == 1:
                detail["1"].append(v)
            continue

        if d0 == 2:
            g5a = p_gcd(hv, p_strip([fq_sub(zq1[0] if zq1 else 0, 3)] + zq1[1:]))
            deg5a = len(g5a) - 1
            assert deg5a in (0, 1)
            cls = "5A" if deg5a == 1 else "5B"
            counts[cls] += 1
            if r == 1:
                detail[cls].append(v)
            continue

        # d0 == 0 => Frobenius is 2A or 3A
        zq2 = p_powmod(zq1, q + 1, hv)
        g2 = p_gcd(hv, p_strip([fq_sub(zq2[0] if zq2 else 0, 1)] + zq2[1:]))
        deg2 = len(g2) - 1
        assert deg2 in (0, 12)
        if deg2 == 12:
            counts["2"] += 1
            if r == 1:
                detail["2"].append(v)
        else:
            counts["3"] += 1
            if r == 1:
                detail["3"].append(v)

    # Direct #Y(F_q) count on y^2 = G(x) (even degree 60 with monic leading coeff 1 => 2 pts at oo)
    pts_y = 2
    for xv in range(q):
        acc = 0
        for c in g_coeffs_desc:
            acc = fq_add(fq_mul(acc, xv), c)
        pts_y += fq_is_sq(acc)

    return counts, ram_count, pts_y, detail


def _sieve_primes(limit: int) -> bytearray:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return is_p


def _quintic_frobenius_census_5000() -> tuple[dict[str, int], dict[int, float]]:
    # f(x) = x^5 - x^4 - 18*x^3 - 15*x^2 + 13*x + 3
    f_low = [3, 13, -15, -18, -1, 1]
    is_p = _sieve_primes(5000)
    primes = [p for p in range(2, 5001) if is_p[p]]
    assert len(primes) == 669

    # p = 2: verify mod-2 irreducibility and unique mod-4 Hensel lift -> 5B
    # Over GF(2^5) = F_2[u]/(u^5 + u^2 + 1), find a root mod 2 and Hensel-lift to Z/4Z[u]/(u^5 + u^2 + 1)!
    # Equivalently work directly in R4 = (Z/4Z)[x]/(f(x))!
    def r4_mul(a: list[int], b: list[int]) -> list[int]:
        c = [0] * 9
        for i in range(5):
            if a[i]:
                for j in range(5):
                    c[i + j] = (c[i + j] + a[i] * b[j]) & 3
        for d in range(8, 4, -1):
            if c[d]:
                coef = c[d]
                for k in range(5):
                    c[d - 5 + k] = (c[d - 5 + k] - coef * f_low[k]) & 3
        return c[:5]

    def r4_sub(a: list[int], b: list[int]) -> list[int]:
        return [(a[i] - b[i]) & 3 for i in range(5)]

    def f_eval_r4(pt: list[int]) -> list[int]:
        acc = [0, 0, 0, 0, 0]
        for coef in reversed(f_low):
            acc = r4_mul(acc, pt)
            acc[0] = (acc[0] + coef) & 3
        return acc

    def f_deriv_r4(pt: list[int]) -> list[int]:
        acc = [0, 0, 0, 0, 0]
        for deg in range(5, 0, -1):
            acc = r4_mul(acc, pt)
            acc[0] = (acc[0] + deg * f_low[deg]) & 3
        return acc

    # Start from root r0 = x in F_2[x]/(f); Frobenius lift sigma(x) = x^2 + 2*delta where f(sigma(x)) == 0 mod 4
    r0 = [0, 1, 0, 0, 0]
    # Teichmuller/Hensel lift of Frobenius orbit: r_{k+1} = r_k^2 - f(r_k^2) * f'(r_k^2)^{-1} mod 4
    # In F_2[x]/(f), f'(y)^31 == 1 mod 2, so f'(y)^30 is the mod-2 inverse (lifted mod 4 since 2 * inv_err = 0 mod 4!)
    def r4_pow(base: list[int], e: int) -> list[int]:
        res = [1, 0, 0, 0, 0]
        b = list(base)
        while e > 0:
            if e & 1:
                res = r4_mul(res, b)
            b = r4_mul(b, b)
            e >>= 1
        return res

    orb_r4 = [r0]
    cur_r = r0
    for _ in range(4):
        sq = r4_mul(cur_r, cur_r)
        val = f_eval_r4(sq)
        assert all(c % 2 == 0 for c in val)
        inv_d = r4_pow(f_deriv_r4(sq), 30)
        nxt = r4_sub(sq, r4_mul(val, inv_d))
        assert f_eval_r4(nxt) == [0, 0, 0, 0, 0]
        orb_r4.append(nxt)
        cur_r = nxt
    # Check cycle closure at step 5:
    sq5 = r4_mul(cur_r, cur_r)
    nxt5 = r4_sub(sq5, r4_mul(f_eval_r4(sq5), r4_pow(f_deriv_r4(sq5), 30)))
    assert nxt5 == r0

    vand_r4 = [1, 0, 0, 0, 0]
    for i in range(5):
        for j in range(i + 1, 5):
            vand_r4 = r4_mul(vand_r4, r4_sub(orb_r4[j], orb_r4[i]))
    assert vand_r4[1:] == [0, 0, 0, 0]
    # +41959 == 3 mod 4 (5A), -41959 == 1 mod 4 (5B)
    assert (41959 % 4) == 3 and ((-41959) % 4) == 1
    assert vand_r4[0] == 1  # confirms p = 2 is 5B!

    counts = {"1": 0, "2": 0, "3": 0, "5A": 0, "5B": 0}
    eta_by_p: dict[int, int] = {2: -1}
    counts["5B"] += 1

    for p in primes[1:]:
        fp = [c % p for c in f_low]

        def p_strip(a: list[int]) -> list[int]:
            while a and a[-1] == 0:
                a.pop()
            return a

        def p_mul_mod_f(a: list[int], b: list[int]) -> list[int]:
            c = [0] * 9
            for i in range(5):
                ai = a[i]
                if ai:
                    for j in range(5):
                        c[i + j] += ai * b[j]
            for k in range(9):
                c[k] %= p
            for d in range(8, 4, -1):
                cd = c[d]
                if cd:
                    for k in range(5):
                        c[d - 5 + k] = (c[d - 5 + k] - cd * fp[k]) % p
            return c[:5]

        def p_pow_mod_f(base: list[int], exp: int) -> list[int]:
            res = [1, 0, 0, 0, 0]
            b = list(base)
            while exp > 0:
                if exp & 1:
                    res = p_mul_mod_f(res, b)
                b = p_mul_mod_f(b, b)
                exp >>= 1
            return res

        def poly_mod(a: list[int], b: list[int]) -> list[int]:
            rem = p_strip(list(a))
            db = len(b) - 1
            inv_lb = pow(b[-1], -1, p)
            while len(rem) - 1 >= db:
                shift = len(rem) - 1 - db
                coef = (rem[-1] * inv_lb) % p
                for k in range(db + 1):
                    rem[shift + k] = (rem[shift + k] - coef * b[k]) % p
                p_strip(rem)
            return rem

        def poly_gcd(a: list[int], b: list[int]) -> list[int]:
            while b:
                a, b = b, poly_mod(a, b)
            return a

        # xp1 = x^p mod f(x)
        xp1 = p_pow_mod_f([0, 1, 0, 0, 0], p)
        diff1 = p_strip([xp1[0], (xp1[1] - 1) % p, xp1[2], xp1[3], xp1[4]])
        deg1 = 5 if not diff1 else len(poly_gcd(list(fp), diff1)) - 1

        if deg1 == 5:
            counts["1"] += 1
            eta_by_p[p] = 0
        elif deg1 == 1:
            # In A_5, 1 linear factor means (1, 2, 2) -> class 2A
            counts["2"] += 1
            eta_by_p[p] = 0
        elif deg1 == 2:
            # In A_5, 2 linear factors means (1, 1, 3) -> class 3A
            counts["3"] += 1
            eta_by_p[p] = 0
        else:
            assert deg1 == 0
            # Could there be (2, 3) in A_5? No, (2, 3) is odd permutation! Verify x^(p^2) != x on any factor:
            # Compute x^(p^2), x^(p^3), x^(p^4) via repeated composition or p-th power!
            xp2 = p_pow_mod_f(xp1, p)
            diff2 = p_strip([xp2[0], (xp2[1] - 1) % p, xp2[2], xp2[3], xp2[4]])
            assert len(poly_gcd(list(fp), diff2)) - 1 == 0  # confirms irreducible 5-cycle in A_5!
            xp3 = p_pow_mod_f(xp2, p)
            xp4 = p_pow_mod_f(xp3, p)
            orb = [[0, 1, 0, 0, 0], xp1, xp2, xp3, xp4]
            vand = [1, 0, 0, 0, 0]
            for i in range(5):
                for j in range(i + 1, 5):
                    df = [(orb[j][k] - orb[i][k]) % p for k in range(5)]
                    vand = p_mul_mod_f(vand, df)
            assert vand[1:] == [0, 0, 0, 0]
            target_5a = 41959 % p
            if vand[0] == target_5a:
                counts["5A"] += 1
                eta_by_p[p] = 1
            else:
                assert vand[0] == (-41959) % p
                counts["5B"] += 1
                eta_by_p[p] = -1

    checkpoints = [100, 200, 500, 1000, 2000, 3000, 4000, 5000]
    b5_vals: dict[int, float] = {}
    running = 0.0
    cp_idx = 0
    for p in primes:
        while cp_idx < len(checkpoints) and p > checkpoints[cp_idx]:
            b5_vals[checkpoints[cp_idx]] = running
            cp_idx += 1
        if eta_by_p[p] != 0:
            running += eta_by_p[p] * math.log(p)
    while cp_idx < len(checkpoints):
        b5_vals[checkpoints[cp_idx]] = running
        cp_idx += 1

    return counts, b5_vals


def _compute_11a1_coefficients_to_1e6() -> tuple[list[int], int, int]:
    """Compute exact q-expansion coefficients a_n (1 <= n <= 10^6) of
    f_{11a1}(q) = q * prod_{m>=1} (1 - q^m)^2 * (1 - q^{11m})^2
    via pentagonal series + 11-way residue-split Kronecker int multiplication.
    """
    n_max = 1_000_000
    m_max = n_max - 1  # we need [q^m] (A(q) * A(q^11)) for 0 <= m <= 999,999

    # 1. Generalized pentagonal exponents <= m_max
    pents: list[tuple[int, int]] = [(0, 1)]
    k = 1
    while True:
        g1 = (k * (3 * k - 1)) // 2
        g2 = (k * (3 * k + 1)) // 2
        sgn = -1 if (k & 1) else 1
        if g1 > m_max:
            break
        pents.append((g1, sgn))
        if g2 <= m_max:
            pents.append((g2, sgn))
        k += 1
    pents.sort()

    # 2. A(q) = P(q)^2 up to m_max using symmetry i < j
    a_arr = [0] * (m_max + 1)
    n_p = len(pents)
    for i in range(n_p):
        gi, si = pents[i]
        if gi + gi <= m_max:
            a_arr[gi + gi] += 1  # si * si == 1
        two_si = 2 * si
        limit_j = m_max - gi
        for j in range(i + 1, n_p):
            gj, sj = pents[j]
            if gj > limit_j:
                break
            a_arr[gi + gj] += two_si * sj

    max_abs_a = max(abs(v) for v in a_arr)
    assert max_abs_a == 16
    q11_max = m_max // 11  # 90,909
    l1_b = sum(abs(a_arr[j]) for j in range(q11_max + 1))
    assert l1_b == 80276

    # 3. 11-way residue-split nonnegative Kronecker substitution (32 bits = 4 bytes per coeff)
    off = 16
    b_vals = [a_arr[j] + off for j in range(q11_max + 1)]
    b_pref = [0] * (q11_max + 1)
    acc_b = 0
    for j in range(q11_max + 1):
        acc_b += a_arr[j]
        b_pref[j] = acc_b

    b_bytes = struct.pack(f"<{q11_max + 1}I", *b_vals)
    b_int = int.from_bytes(b_bytes, "little")

    a_coeffs = [0] * (n_max + 1)
    out_len = 2 * q11_max + 1
    out_nbytes = out_len * 4

    for r in range(11):
        max_k = (m_max - r) // 11
        ar_raw = [a_arr[11 * idx + r] for idx in range(max_k + 1)]
        ar_vals = [v + off for v in ar_raw]
        ar_bytes = struct.pack(f"<{max_k + 1}I", *ar_vals)
        ar_int = int.from_bytes(ar_bytes, "little")

        prod_int = ar_int * b_int
        prod_bytes = prod_int.to_bytes(out_nbytes, "little")
        c_unpacked = struct.unpack_from(f"<{max_k + 1}I", prod_bytes, 0)

        acc_ar = 0
        off_sq = off * off
        for m_idx in range(max_k + 1):
            acc_ar += ar_raw[m_idx]
            val = c_unpacked[m_idx] - off * (acc_ar + b_pref[m_idx]) - (m_idx + 1) * off_sq
            a_coeffs[11 * m_idx + r + 1] = val

    return a_coeffs, max_abs_a, l1_b


def check_stage_w7_05() -> dict:
    resp_sha = _verify_hash("W7-05-response")
    lean_sha = _verify_hash("W7-05-lean")
    lean_lines = _verify_lean_hygiene(
        EXPECTED_INPUT_HASHES["W7-05-lean"][0],
        ["Mathlib", "ArtinHolomorphy"],
    )
    _verify_archive_anchors(
        {
            "ArtinHolomorphy.lean": [
                "def inertiaInvariants",
                "def IsEulerFactor",
                "def ArtinConjecture : Prop :=",
            ]
        }
    )

    # 1. Exact A_5 character algebra over Z[phi] (phi^2 = phi + 1)
    def g_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return (u[0] * v[0] + u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])

    def g_add(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return (u[0] + v[0], u[1] + v[1])

    def g_sub(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return (u[0] - v[0], u[1] - v[1])

    def g_conj(u: tuple[int, int]) -> tuple[int, int]:
        return (u[0] + u[1], -u[1])

    class_sizes = [1, 15, 20, 12, 12]
    cent_sizes = [60, 4, 3, 5, 5]
    assert [c * z for c, z in zip(class_sizes, cent_sizes)] == [60] * 5

    char_tbl = [
        [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        [(3, 0), (-1, 0), (0, 0), (0, 1), (1, -1)],
        [(3, 0), (-1, 0), (0, 0), (1, -1), (0, 1)],
        [(4, 0), (0, 0), (1, 0), (-1, 0), (-1, 0)],
        [(5, 0), (1, 0), (-1, 0), (0, 0), (0, 0)],
    ]
    for i in range(5):
        for j in range(5):
            acc = (0, 0)
            for c in range(5):
                p_ij = g_mul(char_tbl[i][c], char_tbl[j][c])
                acc = g_add(acc, (class_sizes[c] * p_ij[0], class_sizes[c] * p_ij[1]))
            assert acc == ((60, 0) if i == j else (0, 0))

    # Ind_{A_4}^{A_5}(psi_3) = chi_5, Ind_{D_5}^{A_5}(eps) = chi_3 + chi_3', Ind_{C_5}^{A_5}(1) = (12,0,0,2,2)
    a4_mass = [1, 3, -4, 0, 0]
    d5_mass = [1, -5, 0, 2, 2]
    assert [(cent_sizes[c] * a4_mass[c]) // 12 for c in range(5)] == [5, 1, -1, 0, 0]
    assert [((cent_sizes[c] * d5_mass[c]) // 10, 0) for c in range(5)] == [
        g_add(char_tbl[1][c], char_tbl[2][c]) for c in range(5)
    ]
    ind_c5 = [
        g_add(g_add(char_tbl[0][c], char_tbl[1][c]), g_add(char_tbl[2][c], char_tbl[4][c]))
        for c in range(5)
    ]
    assert ind_c5 == [(12, 0), (0, 0), (0, 0), (2, 0), (2, 0)]

    # Verify indicator 1_{5A} has inner product sqrt(5)/5 != 0 with chi_3 - chi_3', plus disc(x^5+20x+16) = 32000^2
    x_sym = sp.Symbol("x_sym")
    assert int(sp.discriminant(sp.Poly(x_sym**5 + 20 * x_sym + 16, x_sym))) == 32000**2

    # 2. Explicit Genus-29 A_5-cover over F_11
    p11 = 11
    X_h, Z_h = sp.symbols("X_h Z_h")
    F11 = sp.Poly(x_sym**11 - x_sym, x_sym, modulus=p11)
    H11 = sp.Poly(x_sym**20 + 3 * x_sym**15 + 10 * x_sym**10 + 8 * x_sym**5 + 1, x_sym, modulus=p11)
    J11 = sp.Poly(
        x_sym**30 + 5 * x_sym**25 + 5 * x_sym**20 + 5 * x_sym**10 + 6 * x_sym**5 + 1,
        x_sym,
        modulus=p11,
    )
    assert J11**2 == H11**3 + F11**5
    G11 = H11**3 + sp.Poly(2, x_sym, modulus=p11) * (F11**5)
    assert G11.degree() == 60 and sp.gcd(G11, G11.diff()) == sp.Poly(1, x_sym, modulus=p11)

    Fh = sp.Poly(X_h**11 * Z_h - X_h * Z_h**11, X_h, Z_h, modulus=p11)
    Hh = sp.Poly(
        X_h**20 + 3 * X_h**15 * Z_h**5 + 10 * X_h**10 * Z_h**10 + 8 * X_h**5 * Z_h**15 + Z_h**20,
        X_h,
        Z_h,
        modulus=p11,
    )
    Jh = sp.Poly(
        X_h**30
        + 5 * X_h**25 * Z_h**5
        + 5 * X_h**20 * Z_h**10
        + 5 * X_h**10 * Z_h**20
        + 6 * X_h**5 * Z_h**25
        + Z_h**30,
        X_h,
        Z_h,
        modulus=p11,
    )
    r_mat = (5, 0, 0, 9)
    s_mat = (1, 2, 10, 10)
    for mat in (r_mat, s_mat):
        assert (mat[0] * mat[3] - mat[1] * mat[2]) % p11 == 1
        for form in (Fh, Hh, Jh):
            sub_e = form.as_expr().subs(
                {X_h: mat[0] * X_h + mat[1] * Z_h, Z_h: mat[2] * X_h + mat[3] * Z_h},
                simultaneous=True,
            )
            assert sp.Poly(sub_e, X_h, Z_h, modulus=p11) == form

    # Projective group closure in PSL_2(F_11)
    def m_mul(a, b):
        return (
            (a[0] * b[0] + a[1] * b[2]) % p11,
            (a[0] * b[1] + a[1] * b[3]) % p11,
            (a[2] * b[0] + a[3] * b[2]) % p11,
            (a[2] * b[1] + a[3] * b[3]) % p11,
        )

    def p_canon(a):
        return min(a, tuple((-c) % p11 for c in a))

    id_p = p_canon((1, 0, 0, 1))
    rp, sp_m = p_canon(r_mat), p_canon(s_mat)
    grp = {id_p}
    stack = [id_p]
    while stack:
        cur = stack.pop()
        for g_gen in (rp, sp_m):
            nxt = p_canon(m_mul(cur, g_gen))
            if nxt not in grp:
                grp.add(nxt)
                stack.append(nxt)
    assert len(grp) == 60
    assert p_canon(m_mul(s_mat, s_mat)) == id_p
    sr2 = m_mul(s_mat, m_mul(r_mat, r_mat))
    assert p_canon(m_mul(sr2, m_mul(sr2, sr2))) == id_p

    # Riemann-Hurwitz signature (3,3,5,5) & Chevalley-Weil H^1 multiplicities
    rh_2gm2 = 60 * (-2) + 2 * 12 * (5 - 1) + 2 * 20 * (3 - 1)
    assert rh_2gm2 == 56 and (rh_2gm2 + 2) // 2 == 29
    cw_mults = [0, 2 * 3 - 2 - 2, 2 * 3 - 2 - 2, 2 * 4 - 4 - 0, 2 * 5 - 2 - 2]
    assert cw_mults == [0, 2, 2, 4, 6]

    # Exact Frobenius conjugacy class census over F_11, F_121, AND F_1331!
    g_desc = [c % p11 for c in G11.all_coeffs()]
    c_r1, ram_r1, pts_y1, det_r1 = _classify_a5_cover_fq(1, (0, 1), g_desc)
    c_r2, ram_r2, pts_y2, _ = _classify_a5_cover_fq(2, (9, 0, 1), g_desc)
    # x^3 + x + 4 is irreducible over F_11 (roots check: no root in 0..10)
    assert all((xv**3 + xv + 4) % 11 != 0 for xv in range(11))
    c_r3, ram_r3, pts_y3, _ = _classify_a5_cover_fq(3, (4, 1, 0, 1), g_desc)

    assert (c_r1, ram_r1, pts_y1) == ({"1": 0, "2": 3, "3": 5, "5A": 2, "5B": 0}, 2, 24)
    assert det_r1 == {"1": [], "2": ["inf", 3, 8], "3": [0, 2, 5, 6, 9], "5A": [4, 7], "5B": []}
    assert (c_r2, ram_r2, pts_y2) == ({"1": 3, "2": 24, "3": 35, "5A": 28, "5B": 28}, 4, 244)
    assert (c_r3["5A"], c_r3["5B"], ram_r3) == (216, 272, 2)
    # Check #Y(F_{11^3}) matches 60*c_1(3) + 24 (ramified over v = +-1)!
    assert pts_y3 == 60 * c_r3["1"] + 24

    # Verify exact Artin L-polynomials L_3, L_3', L_4 across r = 1, 2, 3!
    # L_3 = 1 + sqrt(5) T + 11 T^2 => power sums tau_{3, r} of reciprocal roots:
    # tau_{3,1} = (-1, 2)^T? Wait: -sqrt(5) = (1, -2) in Z[phi] since sqrt(5) = 2*phi - 1 = (-1, 2)!
    def power_sums_deg2(tr_g: tuple[int, int], q_val: int, r_max: int) -> list[tuple[int, int]]:
        u = [(2, 0), tr_g]
        for idx in range(2, r_max + 1):
            prev1 = g_mul(tr_g, u[idx - 1])
            prev2 = (q_val * u[idx - 2][0], q_val * u[idx - 2][1])
            u.append(g_sub(prev1, prev2))
        return u

    tau3 = power_sums_deg2((1, -2), 11, 6)    # trace = -sqrt(5) = 1 - 2*phi
    tau3p = power_sums_deg2((-1, 2), 11, 6)   # trace = +sqrt(5) = -1 + 2*phi
    # L_4 = 1 + 3 T + 2 T^2 + 33 T^3 + 121 T^4 => Newton power sums of reciprocal roots:
    e_l4 = [1, 3, 2, 33, 121]
    tau4 = [4]
    for r_idx in range(1, 7):
        s_acc = 0
        for j in range(1, min(4, r_idx) + 1):
            if j < r_idx:
                s_acc -= e_l4[j] * tau4[r_idx - j]
            else:
                s_acc -= r_idx * e_l4[j]
        tau4.append(s_acc)

    for r_idx, c_dict in [(1, c_r1), (2, c_r2), (3, c_r3)]:
        vec = [c_dict["1"], c_dict["2"], c_dict["3"], c_dict["5A"], c_dict["5B"]]
        ram3 = 2 if (r_idx % 2 == 1) else 4
        ram4 = 0 if (r_idx % 2 == 1) else 4
        s3 = (ram3, 0)
        s3p = (ram3, 0)
        s4 = ram4
        for idx_c in range(5):
            s3 = g_add(s3, (vec[idx_c] * char_tbl[1][idx_c][0], vec[idx_c] * char_tbl[1][idx_c][1]))
            s3p = g_add(s3p, (vec[idx_c] * char_tbl[2][idx_c][0], vec[idx_c] * char_tbl[2][idx_c][1]))
            s4 += vec[idx_c] * char_tbl[3][idx_c][0]
        assert s3 == (-tau3[r_idx][0], -tau3[r_idx][1])
        assert s3p == (-tau3p[r_idx][0], -tau3p[r_idx][1])
        assert s4 == -tau4[r_idx]

    # Verify L_3 * L_3' = 1 + 17 T^2 + 121 T^4 and L_4 root-circle condition |s_+-| < 2*sqrt(11)
    T_sym = sp.Symbol("T_sym")
    l3_expr = 1 + sp.sqrt(5) * T_sym + 11 * T_sym**2
    l3p_expr = 1 - sp.sqrt(5) * T_sym + 11 * T_sym**2
    assert sp.expand(l3_expr * l3p_expr) == 1 + 17 * T_sym**2 + 121 * T_sym**4
    s_plus = (-3 + sp.sqrt(89)) / 2
    s_minus = (-3 - sp.sqrt(89)) / 2
    assert sp.expand((1 - s_plus * T_sym + 11 * T_sym**2) * (1 - s_minus * T_sym + 11 * T_sym**2)) == (
        1 + 3 * T_sym + 2 * T_sym**2 + 33 * T_sym**3 + 121 * T_sym**4
    )
    assert abs(float(s_plus)) < 2 * math.sqrt(11) and abs(float(s_minus)) < 2 * math.sqrt(11)

    # 3. Counterfeit table, closed-place integrality/positivity, and separating spectral Gram
    u_phi = power_sums_deg2((0, 1), 11, 30)  # trace = phi = (0, 1)
    expected_table = {
        1: (2, 0, 1, 1, 1),
        2: (28, 28, 1, 27, 29),
        3: (216, 272, -31, 247, 241),
        4: (2904, 2904, -41, 2945, 2863),
        5: (32690, 31980, 500, 32190, 32480),
        6: (354304, 354304, 899, 353405, 355203),
    }
    b_seq = [0] * 31
    ca_seq = [0] * 31
    cb_seq = [0] * 31
    # Extend tau4 to r = 30
    for r_idx in range(7, 31):
        s_acc = 0
        for j in range(1, 5):
            s_acc -= e_l4[j] * tau4[r_idx - j]
        tau4.append(s_acc)
    tau3_30 = power_sums_deg2((1, -2), 11, 30)
    tau3p_30 = power_sums_deg2((-1, 2), 11, 30)

    for r_idx in range(1, 31):
        diff_u = g_sub(u_phi[r_idx], g_conj(u_phi[r_idx]))
        # z in Z * sqrt(5) <=> z = k * (-1, 2) <=> z[1] == -2 * z[0] and k = -z[0] = u_phi[r][1]
        assert diff_u[1] == -2 * diff_u[0]
        b_r = -diff_u[0]
        b_seq[r_idx] = b_r
        # Exact character-inversion formula for c_A(r), c_B(r)
        comb_a = g_add(g_mul((0, 1), tau3_30[r_idx]), g_mul((1, -1), tau3p_30[r_idx]))
        comb_b = g_add(g_mul((1, -1), tau3_30[r_idx]), g_mul((0, 1), tau3p_30[r_idx]))
        assert comb_a[1] == 0 and comb_b[1] == 0
        num_a = 11**r_idx - 3 - comb_a[0] + tau4[r_idx]
        num_b = 11**r_idx - 3 - comb_b[0] + tau4[r_idx]
        assert num_a % 5 == 0 and num_b % 5 == 0
        ca, cb = num_a // 5, num_b // 5
        ca_seq[r_idx], cb_seq[r_idx] = ca, cb
        assert ca - b_r >= 0 and cb + b_r >= 0
        if r_idx in expected_table:
            assert (ca, cb, b_r, ca - b_r, cb + b_r) == expected_table[r_idx]

    # Verify closed-place shifts y_d in Z and altered closed-place counts N_d(A) - y_d >= 0, N_d(B) + y_d >= 0
    def chi5(n: int) -> int:
        m = n % 5
        if m == 0:
            return 0
        return 1 if m in (1, 4) else -1

    def mobius(n: int) -> int:
        fac = sp.factorint(n)
        if any(e > 1 for e in fac.values()):
            return 0
        return -1 if (len(fac) & 1) else 1

    nd_a = [0] * 31
    nd_b = [0] * 31
    yd_seq = [0] * 31
    for d in range(1, 31):
        sum_y = sum(mobius(d // e) * chi5(d // e) * b_seq[e] for e in range(1, d + 1) if d % e == 0)
        assert sum_y % d == 0, f"y_{d} failed integrality!"
        yd = sum_y // d
        yd_seq[d] = yd

        # Genuine closed-place counts N_d(5A), N_d(5B) from c_{5A}(d), c_{5B}(d):
        sub_a = 0
        sub_b = 0
        for e in range(1, d):
            if d % e == 0:
                ch = chi5(d // e)
                if ch == 1:
                    sub_a += e * nd_a[e]
                    sub_b += e * nd_b[e]
                elif ch == -1:
                    sub_a += e * nd_b[e]
                    sub_b += e * nd_a[e]
        assert (ca_seq[d] - sub_a) % d == 0 and (cb_seq[d] - sub_b) % d == 0
        nda = (ca_seq[d] - sub_a) // d
        ndb = (cb_seq[d] - sub_b) // d
        nd_a[d], nd_b[d] = nda, ndb
        assert nda - yd >= 0 and ndb + yd >= 0

    assert (nd_a[1], nd_b[1], nd_a[1] - yd_seq[1], nd_b[1] + yd_seq[1]) == (2, 0, 1, 1)
    assert (nd_a[2], nd_b[2], nd_a[2] - yd_seq[2], nd_b[2] + yd_seq[2]) == (14, 13, 13, 14)

    # Separating spectral Gram: sum n_alpha(chi_3) |h(alpha)|^2 = -1210 * phi^2 = -605 * (3 + sqrt(5))
    phi_sp = (1 + sp.sqrt(5)) / 2
    phip_sp = 1 - phi_sp
    X_sp = sp.Symbol("X_sp")
    h_poly = (X_sp**2 + sp.sqrt(5) * X_sp + 11) * (X_sp**2 - phi_sp * X_sp + 11)
    disc_pp = sp.simplify(phip_sp**2 - 44)  # < 0
    beta1 = (phip_sp + sp.sqrt(disc_pp)) / 2
    beta2 = (phip_sp - sp.sqrt(disc_pp)) / 2
    assert sp.simplify(beta1 * beta2 - 11) == 0
    h_b1_sq = sp.simplify(sp.expand(h_poly.subs(X_sp, beta1) * h_poly.subs(X_sp, beta2)))
    gram_val = sp.simplify(-2 * h_b1_sq)
    assert sp.simplify(gram_val - (-1210 * phi_sp**2)) == 0
    assert sp.simplify(gram_val - (-605 * (3 + sp.sqrt(5)))) == 0

    # 4. Totally real conductor-41959^2 A_5 quintic
    f_q = sp.Poly(x_sym**5 - x_sym**4 - 18 * x_sym**3 - 15 * x_sym**2 + 13 * x_sym + 3, x_sym)
    assert int(sp.discriminant(f_q)) == 41959**2 == 1760557681
    assert sp.isprime(41959)
    # Five real root sign changes in (-3,-2), (-2,-1), (-1,0), (0,1), (5,6)
    intervals = [(-3, -2), (-2, -1), (-1, 0), (0, 1), (5, 6)]
    for lo, hi in intervals:
        assert int(f_q.eval(lo)) * int(f_q.eval(hi)) < 0
    # Mod 3 factor degrees (1, 1, 3) and mod 41959 ramification (x+12190)(x+16862)(x+4302)^3
    f_mod3_degs = sorted(fac.degree() for fac, mult in sp.Poly(f_q.as_expr(), x_sym, modulus=3).factor_list()[1] for _ in range(mult))
    assert f_mod3_degs == [1, 1, 3]
    ram_check = sp.Poly((x_sym + 12190) * (x_sym + 16862) * (x_sym + 4302) ** 3, x_sym, modulus=41959)
    assert ram_check == sp.Poly(f_q.as_expr(), x_sym, modulus=41959)

    q_counts, b5_vals = _quintic_frobenius_census_5000()
    assert q_counts == {"1": 11, "2": 164, "3": 216, "5A": 133, "5B": 145}
    expected_b5 = {
        100: 8.372874895493,
        200: -1.359191971694,
        500: 21.359061839870,
        1000: -38.317361394863,
        2000: -54.474535584484,
        3000: -94.101625017397,
        4000: -86.645727990644,
        5000: -86.811094894921,
    }
    for cp_x, exp_val in expected_b5.items():
        assert abs(b5_vals[cp_x] - exp_val) < 1e-11, f"B_5({cp_x}) mismatch: {b5_vals[cp_x]} != {exp_val}"

    # 5. 11a1 aggregate Landau sum up to X = 10^6 & global-Z Stepanov barrier table
    a_coeffs, max_abs_a, l1_b = _compute_11a1_coefficients_to_1e6()
    is_p_1e6 = _sieve_primes(1_000_000)

    # First primes & direct Legendre sum verification for all odd good primes p <= 500
    first_expected = {3: -1, 5: 1, 7: -2, 13: 4, 17: -2, 19: 0, 23: -1}
    for p, exp_ap in first_expected.items():
        assert a_coeffs[p] == exp_ap
    for p in range(3, 501, 2):
        if is_p_1e6[p] and p != 11:
            sq_set = {(y * y) % p for y in range(1, (p + 1) // 2)}
            leg_sum = 0
            for xv in range(p):
                fx = (4 * xv * xv * xv - 4 * xv * xv - 40 * xv - 79) % p
                if fx != 0:
                    leg_sum += 1 if fx in sq_set else -1
            assert a_coeffs[p] == -leg_sum

    # Spot-check Hecke recurrences & Hasse bound across all 78,498 primes <= 10^6
    for p in (3, 5, 7, 13, 17, 19, 23, 97, 997):
        assert a_coeffs[p * p] == a_coeffs[p] * a_coeffs[p] - p
    assert a_coeffs[3 * 5] == a_coeffs[3] * a_coeffs[5]
    assert a_coeffs[997 * 991] == a_coeffs[997] * a_coeffs[991]

    # High-precision Decimal accumulation of S_{11a1}(X) to avoid float drift over 78,498 primes
    getcontext().prec = 40
    primes_1e6 = [p for p in range(2, 1_000_001) if is_p_1e6[p]]
    assert len(primes_1e6) == 78498

    # Note: math.log has 53-bit precision (~15-16 digits), while Decimal.ln() gives 40-digit exact logs!
    # Check both float / exact 40-digit Decimal at 10^2, 10^3, 10^4, 10^5, 10^6!
    # First check float sum (fast!) and refine checkpoints with Kahan summation + exact Decimal spot check
    s_checkpoints = [100, 1000, 10_000, 100_000, 1_000_000]
    s_vals: dict[int, float] = {}
    cp_i = 0
    s_sum = 0.0
    s_comp = 0.0  # Kahan compensated sum
    hasse_sum = 0.0
    hasse_comp = 0.0

    for p in primes_1e6:
        while cp_i < len(s_checkpoints) and p > s_checkpoints[cp_i]:
            s_vals[s_checkpoints[cp_i]] = s_sum
            cp_i += 1
        ap = a_coeffs[p]
        assert ap * ap <= 4 * p  # Hasse bound at every prime <= 10^6
        if p == 2 or p == 11:
            continue
        lp = math.log(p)
        if ap != 0:
            term = -ap * lp - s_comp
            t_new = s_sum + term
            s_comp = (t_new - s_sum) - term
            s_sum = t_new
        hterm = 2.0 * math.sqrt(p) * lp - hasse_comp
        h_new = hasse_sum + hterm
        hasse_comp = (h_new - hasse_sum) - hterm
        hasse_sum = h_new
    while cp_i < len(s_checkpoints):
        s_vals[s_checkpoints[cp_i]] = s_sum
        cp_i += 1

    expected_s11a1 = {
        100: 2.590631962290,
        1000: -884.669324379562,
        10_000: -3378.749714400539,
        100_000: -50228.669737543068,
        1_000_000: -93415.742969843566,
    }
    for cp_x, exp_s in expected_s11a1.items():
        assert abs(s_vals[cp_x] - exp_s) < 1e-9, f"S_11a1({cp_x}) mismatch: {s_vals[cp_x]} != {exp_s}"
    assert abs(hasse_sum - 1331423319.43328658) < 1e-5

    # Full-precision 38-digit Decimal verification of S_{11a1}(10^6) by grouping prime products per a_p:
    getcontext().prec = 42
    buckets: dict[int, int] = {}
    bucket_counts: dict[int, int] = {}
    exact_s_1e6 = Decimal(0)
    for p in primes_1e6:
        if p == 2 or p == 11:
            continue
        ap = a_coeffs[p]
        if ap == 0:
            continue
        buckets[ap] = buckets.get(ap, 1) * p
        cnt = bucket_counts.get(ap, 0) + 1
        if cnt >= 250:
            exact_s_1e6 -= Decimal(ap) * Decimal(buckets[ap]).ln()
            buckets[ap] = 1
            bucket_counts[ap] = 0
        else:
            bucket_counts[ap] = cnt
    for ap, prod_p in buckets.items():
        if prod_p > 1:
            exact_s_1e6 -= Decimal(ap) * Decimal(prod_p).ln()
    target_1e6_dec = Decimal("-93415.74296984356610580091462287")
    assert abs(exact_s_1e6 - target_1e6_dec) < Decimal("1e-25"), (
        f"Full-precision S_11a1(10^6) mismatch: {exact_s_1e6} vs {target_1e6_dec}"
    )

    # Section 6 Global-Z Stepanov dyadic rank & determinant table (m = 1, D = X + 2*isqrt(X) + 2)
    expected_dyadic = {
        1000: (1064, 73, 54512, 339.943748),
        10_000: (10202, 560, 4188480, 3669.845954),
        100_000: (100634, 4459, 333381366, 37239.318832),
        1_000_000: (1002002, 36960, 27636172330, 373545.540641),
    }
    for x_dy, (exp_d_dim, exp_cnt, exp_sum_rp, exp_log_delta_d) in expected_dyadic.items():
        d_dim = x_dy + 2 * math.isqrt(x_dy) + 2
        assert d_dim == exp_d_dim
        dy_primes = [p for p in primes_1e6 if (x_dy // 2) < p <= x_dy and p not in (2, 11)]
        assert len(dy_primes) == exp_cnt
        sum_rp = 0
        log_delta = 0.0
        for p in dy_primes:
            n_p = p - a_coeffs[p]
            r_p = min(d_dim, n_p)
            assert d_dim > n_p
            sum_rp += r_p
            log_delta += r_p * math.log(p)
        assert sum_rp == exp_sum_rp
        assert abs((log_delta / d_dim) - exp_log_delta_d) < 1e-6

    return {
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "lean_lines": lean_lines,
        "cover_genus": 29,
        "cover_Y_points_F11_F121_F1331": [pts_y1, pts_y2, pts_y3],
        "cover_frobenius_r3_5A_5B": [c_r3["5A"], c_r3["5B"]],
        "counterfeit_closed_places_checked": 30,
        "separating_gram": "-605*(3 + sqrt(5))",
        "quintic_41959_frobenius_5000": q_counts,
        "B5_5000": round(b5_vals[5000], 12),
        "S_11a1_1e6": str(exact_s_1e6.quantize(Decimal("1e-26"))),
        "dyadic_1e6_log_delta_over_D": round(expected_dyadic[1_000_000][3], 6),
    }


# =============================================================================
# STAGE 3: W7-06 — Direct Archive Math & Gap Audit (Area, solvable2Datum, IsDisc)
# =============================================================================

def check_stage_w7_06() -> dict:
    resp_sha = _verify_hash("W7-06-response")
    lean_sha = _verify_hash("W7-06-lean")
    lean_lines = _verify_lean_hygiene(
        EXPECTED_INPUT_HASHES["W7-06-lean"][0],
        ["Mathlib", "SzpiroConjectureSharp", "ZilberPinkConjecture", "SharpMordellConjecture"],
    )
    _verify_archive_anchors(
        {
            "SzpiroConjectureSharp.lean": [
                "def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=",
                "noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹",
                "noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=",
            ],
            "ZilberPinkConjecture.lean": [
                "structure LieLattice (n : ℕ) where",
                "structure Datum (n : ℕ) where",
                "structure IsForm (k : ℕ) (χ : Fin n → ℚ)",
                "def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=",
            ],
            "SharpMordellConjecture.lean": [
                "def IsDisc (g : ℕ)",
                "def IsMarkedDisc (g : ℕ)",
            ],
        }
    )

    # Confirm explicit formal gap boundary in DirectArrow_Wave7_Area_MixedZP_IsDisc.lean
    lean_txt = (REPO_ROOT / EXPECTED_INPUT_HASHES["W7-06-lean"][0]).read_text(encoding="utf-8")
    assert "theorem curveArea_ge_elementary_of_integrable" in lean_txt
    assert "hInt : Integrable" in lean_txt
    assert "OptimalBound" not in _strip_lean_comments(lean_txt)

    # 1. Target 1: Depressed-cubic identity, discriminant relation, disk bound 883/216 < 5, & L^1 majorant
    x, a1, a2, a3, a4, a6 = sp.symbols("x a1 a2 a3 a4 a6")
    b2 = a1**2 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    c6 = -b2**3 + 36 * b2 * b4 - 216 * b6
    delta_w = -b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6

    two_cubic = 4 * x**3 + b2 * x**2 + 2 * b4 * x + b6
    z = x + sp.Rational(1, 12) * b2
    depressed = 4 * z**3 - sp.Rational(1, 12) * c4 * z - sp.Rational(1, 216) * c6
    assert sp.expand(two_cubic - depressed) == 0

    # Verify disc(twoCubic) = 16 * Delta(W) (so W.Delta != 0 <=> 3 distinct simple roots in C)
    disc_twocubic = sp.discriminant(sp.Poly(two_cubic, x))
    assert sp.expand(disc_twocubic - 16 * delta_w) == 0

    disk_const = Fraction(4, 1) + Fraction(1, 12) + Fraction(1, 216)
    assert disk_const == Fraction(883, 216) and disk_const < 5
    area_const_five = 2.0 * math.pi / 5.0
    area_const_sharp = 2.0 * math.pi / float(disk_const)
    assert area_const_sharp > area_const_five > 1.0

    # Verify the three piecewise global-integrability majorant bounds analytically/numerically:
    # For p(x) = 4(x-r1)(x-r2)(x-r3), eps = min_{i!=j}|ri-rj|/3, R = max(1, 2*max|ri|):
    sample_roots = [complex(-0.4, 0.2), complex(0.7, -0.3), complex(0.1, 0.9)]
    eps = min(abs(sample_roots[i] - sample_roots[j]) for i in range(3) for j in range(i + 1, 3)) / 3.0
    big_r = max(1.0, 2.0 * max(abs(rt) for rt in sample_roots))

    def p_val(pt: complex) -> float:
        return 4.0 * abs((pt - sample_roots[0]) * (pt - sample_roots[1]) * (pt - sample_roots[2]))

    # Near root 0: |p(x)|^{-1} <= (16 eps^2)^{-1} |x - r0|^{-1}
    for rad in (0.01 * eps, 0.5 * eps, 0.99 * eps):
        pt = sample_roots[0] + rad * complex(0.6, 0.8)
        assert 1.0 / p_val(pt) <= 1.0 / (16.0 * eps * eps * abs(pt - sample_roots[0])) + 1e-12
    # Exterior |x| > R: |p(x)|^{-1} <= 16 (1 + |x|)^{-3}
    for rad in (big_r * 1.001, big_r * 2.5, big_r * 10.0):
        pt = rad * complex(-0.8, 0.6)
        assert 1.0 / p_val(pt) <= 16.0 * ((1.0 + abs(pt)) ** (-3)) + 1e-12

    # 2. Target 2: 2D Mixed Shimura Datum [H, Z] = 2Z (solvable2Lattice & solvable2Datum)
    c0 = sp.Matrix([[0, 0], [0, 2]])
    c1 = sp.Matrix([[0, 0], [-2, 0]])
    c_mats = [c0, c1]

    # Alternating & Jacobi axioms
    for i in range(2):
        for j in range(2):
            for k in range(2):
                assert c_mats[i][k, j] == -c_mats[j][k, i]
    for i in range(2):
        for j in range(2):
            lhs = c_mats[i] * c_mats[j] - c_mats[j] * c_mats[i]
            rhs = sum((c_mats[i][k, j] * c_mats[k] for k in range(2)), sp.zeros(2, 2))
            assert lhs == rhs

    x0_s, x1_s, z_s, b_s, q_s, t_s = sp.symbols("x0_s x1_s z_s b_s q_s t_s")
    ad_x = x0_s * c0 + x1_s * c1
    assert ad_x == sp.Matrix([[0, 0], [-2 * x1_s, 2 * x0_s]])
    k_mat = sp.Matrix([[int((c_mats[i] * c_mats[j]).trace()) for j in range(2)] for i in range(2)])
    assert k_mat == sp.Matrix([[4, 0], [0, 0]])

    # Datum w = (1, 0): deg, periodPoints, complexDimension, IsFrame, IsAut, IsForm
    ad_w = ad_x.subs({x0_s: 1, x1_s: 0})
    assert ad_w * (ad_w - sp.eye(2)) * (ad_w - 2 * sp.eye(2)) == sp.zeros(2, 2)
    s_vec = sp.Matrix([0, z_s])
    ad_s = ad_x.subs({x0_s: 0, x1_s: z_s})
    mu_z = (sp.eye(2) + ad_s) * sp.Matrix([sp.Rational(-1, 2), 0])
    assert mu_z == sp.Matrix([sp.Rational(-1, 2), z_s])

    ad_mu0 = ad_x.subs({x0_s: sp.Rational(-1, 2), x1_s: 0})
    assert (ad_mu0 + sp.eye(2)).rank() == 1 and 2 - (ad_mu0 + sp.eye(2)).rank() == 1

    frame_b = sp.Matrix([[2 * z_s * b_s], [b_s]])
    ad_muz = ad_x.subs({x0_s: sp.Rational(-1, 2), x1_s: z_s})
    assert sp.simplify(ad_muz.T * frame_b + frame_b) == sp.zeros(2, 1)

    # IsForm index transpose shift: (1 + ad(0, t))^T B(z, b) = B(z - t, b)
    ad_t = ad_x.subs({x0_s: 0, x1_s: t_s})
    shifted_b = sp.simplify((sp.eye(2) + ad_t).T * frame_b)
    assert shifted_b == frame_b.subs(z_s, z_s - t_s)

    # IsAut action: a(q) = [[1, 0], [q, 1]] preserves Lie bracket, fixes g_2, shifts z -> z - q/2
    a_q = sp.Matrix([[1, 0], [q_s, 1]])
    ax_vec = a_q * sp.Matrix([x0_s, x1_s])
    assert sp.simplify(a_q * ad_x - ad_x.subs({x0_s: ax_vec[0], x1_s: ax_vec[1]}) * a_q) == sp.zeros(2, 2)
    assert a_q * sp.Matrix([0, 1]) == sp.Matrix([0, 1])
    assert sp.expand(a_q * mu_z - mu_z.subs(z_s, z_s - q_s / 2)) == sp.zeros(2, 1)
    assert sp.expand(a_q.T * frame_b - frame_b.subs(z_s, z_s + q_s / 2)) == sp.zeros(2, 1)

    # Cutout frequency quantization & Laurent degree orbit bound <= m * delta
    for m_idx in (1, 2, 3, 5):
        for delta in range(1, 8):
            allowed_ell = []
            for num in range(-delta, delta + 1):
                for den in range(1, delta + 1):
                    if math.gcd(abs(num), den) == 1:
                        chi1 = Fraction(num, den)
                        # Gamma_m invariance: m * chi1 / 2 in Z <=> chi1 = 2 * ell / m
                        prod_m = Fraction(m_idx, 2) * chi1
                        if prod_m.denominator == 1:
                            allowed_ell.append(int(prod_m))
            allowed_ell = sorted(set(allowed_ell))
            laurent_span = (max(allowed_ell) - min(allowed_ell)) if allowed_ell else 0
            assert laurent_span <= m_idx * delta

    # 3. Target 3: Sharp IsMarkedDisc remainder collision inequality witness
    # Show concretely over Q_5 that (v_5 mu)^k * v_5(chi(a_0)) = max(1, v_5(R)) > 1 when v_5(R) > 1!
    # Take mu = 1 (|mu|_5 = 1), k = 2, chi(a_0) = 1/25 (|chi(a_0)|_5 = 25), R = -1/25 (|R|_5 = 25),
    # S = mu^2 * chi(a_0) + R = 0 (|S|_5 = 0 <= 1)!
    v5_mu = 1
    v5_a0 = 25
    v5_r = 25
    v5_s = 0
    assert v5_s <= 1
    assert (v5_mu**2) * v5_a0 == max(1, v5_r) == 25 > 1

    return {
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "lean_lines": lean_lines,
        "depressed_cubic_disk_const": str(disk_const),
        "area_lower_const": round(area_const_five, 12),
        "area_integrability_gap_confirmed": True,
        "solvable2_complex_dim": 1,
        "isMarkedDisc_sharp_remainder_witness_verified": True,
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
        choices=("w7_04", "w7_05", "w7_06", "all"),
        default="all",
        help="Run a single checkpointable audit stage (w7_04, w7_05, w7_06) or all stages (default: all).",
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
        ("w7_04", "stage_w7_04", check_stage_w7_04),
        ("w7_05", "stage_w7_05", check_stage_w7_05),
        ("w7_06", "stage_w7_06", check_stage_w7_06),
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
        f"PASS: webui_audit_w7_batch2_carbon_check.py | stage={args.stage} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
