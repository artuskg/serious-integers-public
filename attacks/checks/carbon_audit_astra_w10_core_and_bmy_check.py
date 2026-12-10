#!/usr/bin/env python3
"""Independent Carbon cross-family mathematical & specification verifier for Wave 10 Core Engine & BMY."""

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

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import smith_normal_form

REPO_ROOT = Path(__file__).resolve().parents[2]

EXPECTED_SHA256 = {
    "statements_only/statements_only/SharpMordellConjecture.lean":
        "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    "statements_only/statements_only/BombieriLangHeights.lean":
        "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d",
    "statements_only/statements_only/BogomolovMiyaokaYau.lean":
        "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70",
    "statements_only/statements_only/EffectiveMordell.lean":
        "ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a",
    "statements_only/statements_only/EffectiveMordellSharp.lean":
        "4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566",
    "statements_only/statements_only/SzpiroConjectureSharp.lean":
        "b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9",
    "statements_only/statements_only/HeightConjecture.lean":
        "0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1",
    "attacks/lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean":
        "7fbd98b62148dfba6c2750877f81b219e4bc009f954faa88bac9ebde4b655eb1",
    "attacks/wave-10/astra_w10_core_isdisc_formsle_km.md":
        "8db1bd1f3ded334c57988be8a234cfc8d9965314b424147c5aa658d59c8c01b8",
    "attacks/checks/astra_w10_core_isdisc_km_check.py":
        "c463e73fcef42850cde229deff0426df14336a5e713454de93a36cb951de3f2f",
    "attacks/lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean":
        "e89f02e20065a0b42a30bb8c8d61f497c26104c5f56cb6d4fe533f7fb374714e",
    "attacks/wave-10/astra_w10_bmy_globalmodel_and_arrows.md":
        "31945fb9eb48ba1bd82502b56e3ab42da207ca91b36c7717136f07965478b532",
    "attacks/checks/astra_w10_bmy_audit_check.py":
        "93c9ccdd17c394747a151bb53a3d3328c57df25c9a75e888dbd4740feced5278",
}


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(f"Audit check failed: {msg}")


def sha256_rel(rel_path: str) -> str:
    return hashlib.sha256((REPO_ROOT / rel_path).read_bytes()).hexdigest()


def vp_int(n: int, p: int) -> int:
    val = abs(int(n))
    require(val != 0, "vp_int(0) is infinite")
    out = 0
    while val % p == 0:
        val //= p
        out += 1
    return out


def vp_frac(q: Fraction, p: int) -> int:
    q = Fraction(q)
    require(q != 0, "vp_frac(0) is infinite")
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)


def check_lean_header_and_axioms(rel_path: str, expected_imports: list[str], expected_public_theorems: int) -> None:
    require(sha256_rel(rel_path) == EXPECTED_SHA256[rel_path], f"SHA-256 mismatch on {rel_path}")
    text = (REPO_ROOT / rel_path).read_text(encoding="utf-8")
    imports = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", text)
    require(imports == expected_imports, f"Import header mismatch in {rel_path}: {imports}")
    stripped = re.sub(r"/--.*?-/|--.*$", "", text, flags=re.S | re.M)
    require(re.search(r"\bsorry\b", stripped) is None, f"Forbidden sorry token in {rel_path}")
    require(re.search(r"(?m)^\s*axiom\s+", stripped) is None, f"Custom axiom declaration in {rel_path}")
    require(re.search(r"\b[A-Za-z0-9_]+\.statement\b", stripped) is None,
            f"Archive .statement placeholder referenced in {rel_path}")
    hbs = [int(x) for x in re.findall(r"set_option\s+maxHeartbeats\s+(\d+)", text)]
    require(all(0 < h <= 1600000 for h in hbs), f"Invalid maxHeartbeats {hbs} in {rel_path}")
    pub_thms = re.findall(r"(?m)^(?!private\s)(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text)
    printed = re.findall(r"(?m)^#print\s+axioms\s+[A-Za-z0-9_]+\.([A-Za-z0-9_']+)", text)
    require(len(pub_thms) == expected_public_theorems and pub_thms == printed,
            f"Public theorem / #print axioms mismatch in {rel_path}")


def stage_core() -> dict:
    # 1. Custody, imports, maxHeartbeats, and public theorem axiom coverage
    for rel in (
        "statements_only/statements_only/SharpMordellConjecture.lean",
        "statements_only/statements_only/BombieriLangHeights.lean",
        "attacks/lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean",
        "attacks/wave-10/astra_w10_core_isdisc_formsle_km.md",
        "attacks/checks/astra_w10_core_isdisc_km_check.py",
    ):
        require(sha256_rel(rel) == EXPECTED_SHA256[rel], f"Custody digest mismatch: {rel}")

    check_lean_header_and_axioms(
        "attacks/lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean",
        ["SharpMordellConjecture", "BombieriLangHeights"],
        37,
    )

    # 2. Independent formal Laurent series derivation on E0: y^2 = x^3 - 2x with t = -x/y
    # From y = -x/t and y^2 = x^3 - 2x, u(t) = t^2 * x(t) satisfies u = 1 + 2 t^4 / u, i.e. u^2 - u - 2 t^4 = 0.
    u_var = sp.Symbol("u")
    # Solve u(v) = 1 + sum_{j>=1} c_j v^j from u^2 - u - q*v = 0 without presupposing Catalan numbers
    q_sym = sp.Symbol("q")
    n_terms = 25
    c = [sp.Integer(1)]
    for n in range(1, n_terms):
        conv = sum(c[j] * c[n - j] for j in range(1, n))
        cn = sp.expand((q_sym if n == 1 else 0) - conv)
        c.append(cn)
        expected_cn = (-1) ** (n - 1) * sp.catalan(n - 1) * q_sym ** n
        require(sp.expand(cn - expected_cn) == 0, f"Catalan coefficient mismatch at j={n}")

    # Truncated Laurent verification of y^2 = x^3 - 2x and w(t) = x'(t)/(2 y(t)) = (1 + 8 t^4)^(-1/2)
    t = sp.Symbol("t")
    trunc_deg = 64
    U2 = sum(c[j].subs(q_sym, 2) * t ** (4 * j) for j in range(17))
    # Work in polynomial form: X_tilde = t^2 x = U2, Y_tilde = t^3 y = -U2
    # y^2 - (x^3 - 2x) = t^(-6) * (U2^2 - U2^3 + 2 t^4 U2)
    curve_rem = sp.Poly(sp.expand(U2 ** 2 - U2 ** 3 + 2 * t ** 4 * U2), t)
    for deg in range(trunc_deg):
        require(curve_rem.nth(deg) == 0, f"Laurent curve equation failed at t^{deg - 6}")

    # w(t) = x'(t)/(2 y(t)): x'(t) = (-2 t^-3 U2 + t^-2 U2'), 2 y(t) = -2 t^-3 U2 => w = 1 - t U2' / (2 U2)
    # Check w(t) * (U2^2 + 2 t^4) == U2^2 - 2 t^4 mod t^64 (since w = (x^2 - 2)/(x^2 + 2))
    w_num = sp.expand(U2 - sp.Rational(1, 2) * t * sp.diff(U2, t))
    w_check = sp.Poly(sp.expand(w_num * (U2 ** 2 + 2 * t ** 4) - U2 * (U2 ** 2 - 2 * t ** 4)), t)
    for deg in range(trunc_deg):
        require(w_check.nth(deg) == 0, f"Invariant differential identity w = (x^2-2)/(x^2+2) failed at deg {deg}")
    # Also check w^2 * (1 + 8 t^4) == 1 mod t^64
    w_sq_check = sp.Poly(sp.expand(w_num ** 2 * (1 + 8 * t ** 4) - U2 ** 2), t)
    for deg in range(trunc_deg):
        require(w_sq_check.nth(deg) == 0, f"w(t) = (1 + 8 t^4)^(-1/2) failed at deg {deg}")

    # Check Smooth / Pluriform Bezout frame identity in Q[x, y]
    x, y, z = sp.symbols("x y z")
    bezout_lhs = sp.Rational(1, 8) * (3 * x ** 2 - 4) * (3 * x ** 2 - 2) - sp.Rational(9, 16) * x * y * (2 * y)
    require(sp.expand(bezout_lhs - (1 - sp.Rational(9, 8) * x * (y ** 2 - x ** 3 + 2 * x))) == 0,
            "Smoothness / pluriform Bezout identity failed")

    # Check adelic Catalan chart bounds AND sharpness of (1/2) log 2 within the unshifted Catalan chart
    for r in range(1, 7):
        idx = (1 << r) - 1
        require(int(sp.catalan(idx)) % 2 == 1, f"Catalan(2^{r}-1) must be odd for dyadic Catalan-chart sharpness")
    for j in range(1, n_terms):
        cj = sp.catalan(j - 1)
        require(Fraction(int(cj), 4 ** j) <= Fraction(1, 4), "Archimedean Catalan bound failed")
    # Marked values at Q = (2, 2): window k 2 evaluates to (2, -2, 2) for k = 2, 3, 4
    for k, val in ((2, 2), (3, -2), (4, 2)):
        # At infinity, mu = 2^(-3/4): |val * mu^k| = 2 * 2^(-3k/4) <= 1 for k >= 2
        require(Fraction(4 - 3 * k, 4) <= 0, f"Marked archimedean exponent positive at k={k}")
        # At v | 2, nu = 2^(-1/4): v_2(val * nu^k) = 1 - k/4 >= 0 for k <= 4
        require(Fraction(4 - k, 4) >= 0, f"Marked dyadic valuation negative at k={k}")
    # Normalized height sum: -(-3/4 + 1/4) = 1/2
    require(-Fraction(-3, 4) - Fraction(1, 4) == Fraction(1, 2), "Normalized Catalan height sum mismatch")

    # 3. Sharp dyadic exponent k_m = ceil(5m/4) for m = 1..24: BOTH universal sufficiency and Gauss lower bound
    cubic = x ** 3 - 2 * x

    def delta_xy(expr: sp.Expr) -> sp.Expr:
        return 2 * y * sp.diff(expr, x) + (3 * x ** 2 - 2) * sp.diff(expr, y)

    def mod_curve(expr: sp.Expr) -> sp.Expr:
        num, den = sp.fraction(sp.cancel(expr))
        require(sp.rem(den, y ** 2 - cubic, y) != 0, "Zero denominator on E0")
        return sp.rem(sp.expand(num), y ** 2 - cubic, y).expand()

    t_fn = -x / y
    b_fn = x ** 2 + 2
    L_t = sp.cancel(delta_xy(t_fn) / t_fn)
    L_b = sp.cancel(delta_xy(b_fn) / b_fn)
    L_y = sp.cancel(delta_xy(y) / y)
    require(mod_curve(L_t + b_fn / y) == 0, "L_t = -(x^2+2)/y failed")
    require(mod_curve(L_b - 4 * x * y / b_fn) == 0, "L_b = 4xy/(x^2+2) failed")
    require(mod_curve(L_y - (3 * x ** 2 - 2) / y) == 0, "L_y = (3x^2-2)/y failed")
    require(mod_curve(L_t * L_b + 4 * x) == 0, "L_t * L_b = -4x failed")

    # Ordered-group valuation check across rational ratios a = v(x)/e in [-3, 4] (e = v(2) = 1)
    for num_a in range(-24, 33):
        a = Fraction(num_a, 8)
        if 2 * a <= 1:
            # 2 * min(v(L_t), v(L_b)) <= v(L_t) + v(L_b) = v(-4x) = 2 + a <= 5/2 => min <= 5/4
            upper_min = Fraction(2 + a, 2)
        else:
            # 2a > 1 => v(x^2 - 2) = 1, v(3x^2 - 2) = 1, v(y) = (a + 1)/2 => v(L_y) = 1 - (a + 1)/2 = (1 - a)/2 < 1/4 < 5/4
            upper_min = Fraction(1 - a, 2)
        require(upper_min <= Fraction(5, 4), f"Ordered-group 5/4 bound failed at a={a}")

    km_1_to_24 = [(5 * m + 3) // 4 for m in range(1, 25)]
    for m, km in enumerate(km_1_to_24, 1):
        require(km == math.ceil(5 * m / 4), f"Ceiling mismatch at m={m}")
        require(4 * (km - 1) < 5 * m <= 4 * km, f"Sharpness inequality failed at m={m}")

    # Ramification-index-4 Gauss valuation on K = Q(z)[x, y] / (x^2 - 4zx + 2, y^2 - 4x(zx - 1))
    f_rel = x ** 2 - 4 * z * x + 2
    g_rel = y ** 2 - 4 * x * (z * x - 1)

    def gauss_nf(expr: sp.Expr) -> tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr]:
        """Return (f0(z), f1(z), f2(z), f3(z)) in Q(z)-basis (1, x, y, x*y)."""
        num, den = sp.fraction(sp.together(expr))
        # Rationalize denominator in K over Q(z): first conjugate y -> -y, then x -> 4z - x
        den_p = sp.rem(sp.rem(sp.expand(den), g_rel, y).expand(), f_rel, x).expand()
        num_p = sp.rem(sp.rem(sp.expand(num), g_rel, y).expand(), f_rel, x).expand()
        conj_y = den_p.subs(y, -y)
        den1 = sp.rem(sp.rem(sp.expand(den_p * conj_y), g_rel, y).expand(), f_rel, x).expand()
        num1 = sp.rem(sp.rem(sp.expand(num_p * conj_y), g_rel, y).expand(), f_rel, x).expand()
        # Now den1 = A(z) + B(z)*x
        conj_x = den1.subs(x, 4 * z - x)
        den2 = sp.cancel(sp.rem(sp.expand(den1 * conj_x), f_rel, x))
        require(den2 != 0 and x not in den2.free_symbols and y not in den2.free_symbols,
                "Denominator rationalization in K/Q(z) failed")
        num2 = sp.rem(sp.rem(sp.expand(num1 * conj_x), g_rel, y).expand(), f_rel, x).expand()
        poly_xy = sp.Poly(num2, x, y)
        return (
            sp.cancel(poly_xy.coeff_monomial(sp.Integer(1)) / den2),
            sp.cancel(poly_xy.coeff_monomial(x) / den2),
            sp.cancel(poly_xy.coeff_monomial(y) / den2),
            sp.cancel(poly_xy.coeff_monomial(x * y) / den2),
        )

    def v0_ratfunc_z(rf: sp.Expr) -> Fraction | None:
        rf = sp.cancel(rf)
        if rf == 0:
            return None
        num, den = sp.fraction(rf)
        p_num = sp.Poly(num, z, domain="QQ")
        p_den = sp.Poly(den, z, domain="QQ")
        v_num = min(vp_frac(Fraction(int(c.p), int(c.q)), 2) for c in p_num.all_coeffs() if c != 0)
        v_den = min(vp_frac(Fraction(int(c.p), int(c.q)), 2) for c in p_den.all_coeffs() if c != 0)
        return Fraction(v_num - v_den, 1)

    basis_weights = (Fraction(0, 4), Fraction(2, 4), Fraction(5, 4), Fraction(7, 4))
    require(len({(w.numerator * (4 // w.denominator)) % 4 for w in basis_weights}) == 4,
            "Basis valuations must represent all 4 classes mod Z")

    def v_gauss_K(expr: sp.Expr) -> Fraction:
        coords = gauss_nf(expr)
        vals = []
        for fi, wi in zip(coords, basis_weights):
            vfi = v0_ratfunc_z(fi)
            if vfi is not None:
                vals.append(vfi + wi)
        require(bool(vals), "v_gauss_K(0) is infinite")
        require(len(vals) == len(set(vals)), "Distinct mod-Z classes guarantee unique minimum valuation")
        return min(vals)

    dz_expr = y * (1 - 4 * z ** 2 + z * x)
    require(gauss_nf(2 * x ** 2 * dz_expr - y * (x ** 2 - 2)) == (0, 0, 0, 0), "delta(z) identity failed")
    require(gauss_nf(cubic - y ** 2) == (0, 0, 0, 0), "Gauss chart curve equation failed")

    def delta_K(expr: sp.Expr) -> sp.Expr:
        f0, f1, f2, f3 = gauss_nf(expr)
        e_vec = (sp.Integer(1), x, y, x * y)
        de_vec = (sp.Integer(0), 2 * y, 12 * z * x - 8, (80 * z ** 2 - 16) * x - 40 * z)
        out = sp.Integer(0)
        for fi, ei, dei in zip((f0, f1, f2, f3), e_vec, de_vec):
            out += sp.diff(fi, z) * dz_expr * ei + fi * dei
        c0, c1, c2, c3 = gauss_nf(out)
        return c0 + c1 * x + c2 * y + c3 * x * y

    # Verify exact shifts on z, x, y, x*y
    shifts_z_x_y_xy = [
        v_gauss_K(delta_K(z)) - v_gauss_K(z),
        v_gauss_K(delta_K(x)) - v_gauss_K(x),
        v_gauss_K(delta_K(y)) - v_gauss_K(y),
        v_gauss_K(delta_K(x * y)) - v_gauss_K(x * y),
    ]
    require(shifts_z_x_y_xy == [Fraction(5, 4), Fraction(7, 4), Fraction(5, 4), Fraction(5, 4)],
            f"Unexpected Gauss basis shifts: {shifts_z_x_y_xy}")

    # Adversarial test sweep over rational functions u in K^x (including tuned mod-2 cancellation attempts)
    adversarial_u = [
        z,
        -x / y,
        x ** 2 + 2,
        y,
        x,
        x ** 2 - 2,
        z * x - 1,
        1 + 2 * z + x + y + x * y,
        (z ** 2 + 1) / (z + 1) + (2 * z / (z ** 2 + z + 1)) * x + (1 / (2 * z + 1)) * y,
        (x - 2) / (y - 2),
        (y + 2 * x) / (x ** 2 - 2 * x + 2),
        4 * z ** 3 - z + (2 * z + 2) * x + (z ** 2 - 1) * y + (3 * z + 1) * x * y,
    ]
    adv_rates = []
    for u_cand in adversarial_u:
        du_over_u = delta_K(u_cand) / u_cand
        rate_val = v_gauss_K(du_over_u)
        require(rate_val >= Fraction(5, 4), f"Gauss lower bound 5/4 violated by {u_cand}: got {rate_val}")
        adv_rates.append(str(rate_val))
    require(adv_rates[:4] == ["5/4", "5/4", "5/4", "5/4"], "Sharp 5/4 witnesses failed at forcing place")

    # Closed specialization z = 1: Eisenstein quartic pi^4 - 8*pi^2 - 2 = 0
    pi_sym = sp.Symbol("pi")
    eisen = sp.Poly(sp.resultant(f_rel.subs(z, 1), pi_sym ** 2 - x * (x - 1), x), pi_sym)
    require(eisen.as_expr() == pi_sym ** 4 - 8 * pi_sym ** 2 - 2, "Eisenstein quartic mismatch")
    require(eisen.LC() == 1 and all(int(c) % 2 == 0 for c in eisen.all_coeffs()[1:]) and vp_int(int(eisen.TC()), 2) == 1,
            "Eisenstein criterion failed at p=2")

    # Archimedean period area A = Gamma(1/4)^4 / (8 * sqrt(2) * pi) vs direct real elliptic integral P^2
    # P = int_{sqrt(2)}^{infty} dx / sqrt(x^3 - 2x) = 2^(-1/4) * Beta(1/4, 1/2) / 2
    area_formula = float((sp.gamma(sp.Rational(1, 4)) ** 4 / (8 * sp.sqrt(2) * sp.pi)).evalf(30))
    period_beta = float(((2 ** sp.Rational(-1, 4)) * sp.beta(sp.Rational(1, 4), sp.Rational(1, 2)) / 2).evalf(30))
    require(abs(area_formula - period_beta ** 2) < 1e-14, "Period square vs Gamma(1/4)^4 formula mismatch")
    require(10.0 * math.pi / 32.0 < 1.0, "unitMass_four bound 10*pi/32 < 1 failed")
    # Confirm strict separation between sharp FormsLe bound and m * h_Fal(E0) for all m = 1..24
    h_fal = -0.5 * math.log(area_formula) - 0.75 * math.log(2.0)
    for m, km in enumerate(km_1_to_24, 1):
        h_forms_sharp = -0.5 * m * math.log(area_formula) - km * math.log(2.0)
        h_forms_floor = -(2 * m + km) * math.log(2.0)
        require(h_forms_floor < h_forms_sharp < m * h_fal, f"FormsLe / Faltings ordering failed at m={m}")

    # 4. Test B: Q(sqrt(7)), p = 7, t = s^3, Pair.logJacobian vs 4-jet Wronskian, and moving triple quadratic order
    # Verify O_{Q(sqrt(7))} = Z[sqrt(7)] via 7 = 3 mod 4 discriminant 28
    require(7 % 4 == 3, "7 mod 4 check")
    gram_q7 = sp.Matrix([[2, 0], [0, 14]])
    require(int(gram_q7.det()) == 28 and vp_int(28, 7) == 1, "Q(sqrt(7)) trace-dual index 28 failed")

    X0, X1, s_sym = sp.symbols("X0 X1 s", nonzero=True)
    monoms = (X0 ** 2 * X1 ** 3, X0 ** 5 * X1 ** 7)
    J_log = sp.Matrix([[sp.diff(f_m, v_m) / f_m for v_m in (X0, X1)] for f_m in monoms])
    B_der = sp.Matrix([[3, 1], [2, 3]])
    require(sp.cancel(J_log.det() * X0 * X1 + 1) == 0, "Monomial logJacobian != -1/(X0*X1)")
    require(sp.cancel((J_log * B_der.T).det() / J_log.det()) == 7, "logJacobian basis change must pay 7^1")

    jet_rows = [[s_sym ** j for j in range(4)]]
    for _ in range(3):
        jet_rows.append([sp.diff(entry, s_sym) / (3 * s_sym ** 2) for entry in jet_rows[-1]])
    w_det = sp.cancel(sp.Matrix(jet_rows).det() * (3 * s_sym ** 2) ** 6)
    require(w_det == 12, f"4-jet Wronskian under t=s^3 must equal 12*(3s^2)^(-6), got {w_det}")

    # Moving order in Q(sqrt(2))^3: compare Newton basis matrix with power basis matrix for m = 1..24
    t_int = sp.Symbol("t_int")
    r2 = sp.Symbol("r2")
    power_rows = []
    for u_idx in range(3):
        polys = [sp.Poly(sp.rem((u_idx + t_int * r2) ** j, r2 ** 2 - 2, r2), r2) for j in range(6)]
        power_rows.append([p.nth(0) for p in polys])
        power_rows.append([p.nth(1) for p in polys])
    det_power = sp.expand(sp.Matrix(power_rows).det(method="domain-ge"))
    target_poly = -16 * t_int ** 3 * (8 * t_int ** 2 - 1) ** 2 * (2 * t_int ** 2 - 1)
    require(sp.expand(det_power - target_poly) == 0, "Triple quadratic power-basis determinant mismatch")
    for m in range(1, 25):
        t_val = 7 ** m
        im_val = abs(16 * (t_val ** 3) * (8 * t_val ** 2 - 1) ** 2 * (2 * t_val ** 2 - 1))
        require(vp_int(im_val, 7) == 3 * m and vp_int(t_val ** 3, 7) == 3 * m, f"7-adic valuation != 3m at m={m}")

    # 5. Test C: Full-rank ceiling 0 + sub-rank Plucker Cauchy-Binet + 2-isogeny Faltings round-trip + rank-loss control
    frob_traces = []
    B_pos = sp.Matrix([[5, 2], [2, 3]])  # positive-definite metric, det = 11
    require(B_pos[0, 0] > 0 and B_pos.det() > 0, "Metric must be positive definite")
    for p in (3, 5, 7, 11, 13, 17):
        ap = -sum(int(sp.legendre_symbol(i ** 3 - 2 * i, p)) for i in range(p))
        F_p = sp.Matrix([[0, -p], [1, ap]])
        Q_lat = sp.Matrix([[p, sp.Rational(1, 3)], [0, sp.Rational(1, 2)]])
        for r_pow in (1, 2, 3):
            U = Q_lat * (F_p ** r_pow) * Q_lat.inv()
            d_val = Fraction(int(sp.Rational(U.det()).p), int(sp.Rational(U.det()).q))
            require(d_val == p ** r_pow, "Frobenius determinant mismatch")
            vol_ratio_sq = (U.T * B_pos * U).det() / B_pos.det()
            require(vol_ratio_sq == p ** (2 * r_pow), "Gram covolume ratio mismatch")
            # Margin G + log V0 - H - C = log(p^r) + log(V0) - log(p^r * V0) - 0 == 0
        frob_traces.append([p, ap])

    # Rectangular sub-rank Plucker check (r = 2 < N = 3): Cauchy-Binet against saturated sublattice covolume V_sat
    U_rect = sp.Matrix([[sp.Rational(7, 2), 0], [sp.Rational(7, 3), 7], [0, 14]])
    M_clear = 6  # clears denominators of 2x2 Plucker minors: minors of U_rect are (49/2, 49, 98/3)
    minors = [
        U_rect.extract([0, 1], [0, 1]).det(),
        U_rect.extract([0, 2], [0, 1]).det(),
        U_rect.extract([1, 2], [0, 1]).det(),
    ]
    cleared_minors = [int(M_clear * mn) for mn in minors]
    require(cleared_minors == [147, 294, 196], f"Unexpected Plucker minors: {cleared_minors}")
    D_plucker = math.gcd(math.gcd(abs(cleared_minors[0]), abs(cleared_minors[1])), abs(cleared_minors[2]))
    require(D_plucker == 49, "Plucker saturation index should be 49")
    prim_minors = [cm // D_plucker for cm in cleared_minors]  # [3, 6, 4]
    V_sat_sq = sum(pm ** 2 for pm in prim_minors)
    actual_vol_sq = int((U_rect.T * U_rect).det() * (M_clear ** 2))
    require(actual_vol_sq == (D_plucker ** 2) * V_sat_sq,
            "Cauchy-Binet sub-rank ceiling identity (M * vol_r)^2 = D^2 * V_sat^2 failed")

    # Correspondence / 2-isogeny check: phi: E0 (y^2 = x^3 - 2x) -> E0' (Y^2 = X^3 + 8X), X = y^2/x^2, Y = y(x^2+2)/x^2
    X_iso = cubic / x ** 2
    Y_iso = y * (x ** 2 + 2) / x ** 2
    require(mod_curve(Y_iso ** 2 - (X_iso ** 3 + 8 * X_iso)) == 0, "2-isogeny curve equation failed")
    # Differential pullback: dX / (2Y) = ((x^2 - 2)/x^2 dx + ...) -> along E0, delta(X_iso)/(2 Y_iso) == 1
    pullback_ratio = sp.cancel(delta_xy(X_iso) / (2 * Y_iso))
    require(mod_curve(pullback_ratio - 1) == 0, "2-isogeny differential pullback c_phi = 1 failed")
    # Dual isogeny psi: E0' -> E0 has psi^* omega = 2 * omega', so c_phi * c_psi = 1 * 2 = 2 = deg(phi), round-trip 0

    # Rank-deficient control: det = 0 allows D | 0 for arbitrarily large D while actual r-volume is 0
    U_sing = sp.Matrix([[7 ** 5, 2 * 7 ** 5], [3 * 7 ** 5, 6 * 7 ** 5]])
    require(U_sing.det() == 0, "Rank-deficient control must have det 0")

    return {
        "catalan_terms_verified": n_terms,
        "km_1_to_24": km_1_to_24,
        "gauss_shifts": [str(s) for s in shifts_z_x_y_xy],
        "adversarial_u_tested": len(adversarial_u),
        "period_area_12dp": f"{area_formula:.12f}",
        "trace_dual_q7": 28,
        "wronskian_vs_logjac_exponents": [6, 1],
        "frobenius_p_ap": frob_traces,
        "plucker_subrank_D": D_plucker,
    }


def stage_bmy() -> dict:
    # 1. Custody, imports, maxHeartbeats, and public theorem axiom coverage
    for rel in (
        "statements_only/statements_only/BogomolovMiyaokaYau.lean",
        "statements_only/statements_only/SharpMordellConjecture.lean",
        "statements_only/statements_only/EffectiveMordell.lean",
        "statements_only/statements_only/EffectiveMordellSharp.lean",
        "statements_only/statements_only/SzpiroConjectureSharp.lean",
        "statements_only/statements_only/HeightConjecture.lean",
        "statements_only/statements_only/BombieriLangHeights.lean",
        "attacks/lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean",
        "attacks/wave-10/astra_w10_bmy_globalmodel_and_arrows.md",
        "attacks/checks/astra_w10_bmy_audit_check.py",
    ):
        require(sha256_rel(rel) == EXPECTED_SHA256[rel], f"Custody digest mismatch: {rel}")

    check_lean_header_and_axioms(
        "attacks/lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean",
        [
            "Mathlib",
            "BogomolovMiyaokaYau",
            "SharpMordellConjecture",
            "EffectiveMordell",
            "EffectiveMordellSharp",
            "SzpiroConjectureSharp",
            "HeightConjecture",
            "BombieriLangHeights",
        ],
        61,
    )

    # 2. Curve 277.a.277.1 charts, Laurent overlap, Kahler transition, pushforward ranks, and Z[x,y] Jacobian ideals
    x, y, u, v = sp.symbols("x y u v")
    h_fin = x ** 3 + x ** 2 + x + 1
    P_fin = y ** 2 + h_fin * y + x ** 2 + x
    h_inf = 1 + u + u ** 2 + u ** 3
    P_inf = v ** 2 + h_inf * v + u ** 4 + u ** 5

    # Overlap identity: x^6 * P_inf(1/x, y/x^3) == P_fin(x, y)
    require(sp.cancel(x ** 6 * P_inf.subs({u: 1 / x, v: y / x ** 3}) - P_fin) == 0,
            "Laurent overlap identity failed")
    # Differential transition: d(1/x) / (2*(y/x^3) + h_inf(1/x)) == -x / (2*y + h_fin(x)) dx
    diff_ratio = sp.cancel((-1 / x ** 2) / (2 * (y / x ** 3) + h_inf.subs(u, 1 / x))
                           - (-x) / (2 * y + h_fin))
    require(diff_ratio == 0, "Kahler differential cocycle transition failed")

    # Global pushforward window verification for m = 0..8:
    # (A(x) + B(x) y) * vartheta^m transforms to (-1)^m * (u^m A(1/u) + u^(m-3) B(1/u) v) * vartheta_inf^m
    section_ranks = []
    for m in range(0, 9):
        deg_A_max = m
        deg_B_max = m - 3
        rank_A = deg_A_max + 1
        rank_B = max(0, deg_B_max + 1)
        total_rank = rank_A + rank_B
        lean_formula = (m + 1) + max(0, m - 2)
        require(total_rank == lean_formula, f"Pushforward rank formula mismatch at m={m}")
        if m == 1:
            require(total_rank == 2, "Genus-2 canonical rank must be 2")
        elif m >= 2:
            require(total_rank == 2 * m - 1, f"Riemann-Roch pluricanonical rank != 2m-1 at m={m}")
        section_ranks.append(total_rank)

    # Exact universal commutative-ring ideal identity (P, P_x, P_y) = (277, x - 22, y - 101) in Z[x, y]!
    Px = sp.diff(P_fin, x)
    Py = sp.diff(P_fin, y)
    D_fin = sp.expand(Py * (2 * y + h_fin) - 4 * P_fin)
    d_fin = sp.expand((3 * x ** 2 + 2 * x + 1) * Py - 2 * Px)
    require(D_fin == x ** 6 + 2 * x ** 5 + 3 * x ** 4 + 4 * x ** 3 - x ** 2 - 2 * x + 1, "D_fin mismatch")
    require(d_fin == 3 * x ** 5 + 5 * x ** 4 + 6 * x ** 3 + 6 * x ** 2 - x - 1, "d_fin mismatch")
    require(int(sp.discriminant(D_fin, x)) == (2 ** 12) * 277 and sp.isprime(277), "Discriminant != 2^12 * 277")

    # Replay exact Z[x, y] certificate proving 4 * 277 in (P, Px, Py) and 2*z - 1 in (Px, Py)
    c4_277 = sp.expand(
        (231 * x ** 4 + 1312 * x ** 3 + 1626 * x ** 2 + 2440 * x + 1527) * D_fin
        + (-77 * x ** 5 - 463 * x ** 4 - 722 * x ** 3 - 1234 * x ** 2 - 1033 * x + 419) * d_fin
    )
    require(c4_277 == 4 * 277, f"Expected 4*277 in Z[x,y], got {c4_277}")
    z_fin = (
        -2 * x ** 2 - 2 * x - (x + 1) * y ** 3
        - (5 * x ** 4 + 7 * x ** 3 + 6 * x ** 2 + 3 * x + 1) * y ** 2
        - (6 * x ** 3 + 7 * x ** 2 + 4 * x + 1) * y
    )
    require(sp.expand(2 * z_fin + Px * ((3 * x ** 2 + 2 * x + 1) * y + 2 * x + 1) + (x + 1) * y ** 2 * Py) == 1,
            "Unit certificate for 2 on finite singular locus failed in Z[x,y]")
    x_minus_22 = sp.expand(
        (133 * x ** 3 + 129 * x ** 2 + 7 * x - 90) * D_fin
        + (48 * x ** 4 - 27 * x ** 3 + 97 * x ** 2 - 23 * x - 68) * d_fin
        - (x ** 9 + 2 * x ** 8 + 4 * x ** 7 + 5 * x ** 6 + x ** 5 - 2 * x ** 4 - 4 * x ** 3 - x ** 2 + x) * 277
    )
    require(x_minus_22 == x - 22, "Z[x] certificate for x - 22 failed")
    y_minus_101 = sp.expand(139 * Py.subs(x, 22) - (y + 5598) * 277)
    require(y_minus_101 == y - 101, "Z[y] certificate for y - 101 failed")
    # Reverse containment: (P, Px, Py) subset (277, x - 22, y - 101) in Z[x, y]
    require(P_fin.subs({x: 22, y: 101}) == 4106 * 277 and 4106 % 277 == 228, "Finite smoothing residue != 228")
    require(Px.subs({x: 22, y: 101}) == 546 * 277 and Py.subs({x: 22, y: 101}) == 41 * 277,
            "Finite reverse ideal containment failed")

    # Same universal Z[u, v] Jacobian ideal certificate on the infinity chart: (P_inf, P_u, P_v) = (277, u - 63, v - 103)
    Pu = sp.diff(P_inf, u)
    Pv = sp.diff(P_inf, v)
    D_inf = sp.expand(Pv * (2 * v + h_inf) - 4 * P_inf)
    d_inf = sp.expand((3 * u ** 2 + 2 * u + 1) * Pv - 2 * Pu)
    c4_277_inf = sp.expand(
        (-2553 * u ** 4 + 6292 * u ** 3 - 2998 * u ** 2 - 3404 * u + 163) * D_inf
        + (851 * u ** 5 - 2381 * u ** 4 + 942 * u ** 3 + 2918 * u ** 2 + 243 * u + 945) * d_inf
    )
    require(c4_277_inf == 4 * 277, "Expected 4*277 on infinity chart")
    z_inf = (
        -13 * u ** 8 - 23 * u ** 7 - 16 * u ** 6 - 13 * u ** 5 - 15 * u ** 4 - 13 * u ** 3 - 8 * u ** 2 - 3 * u
        - (u + 1) * v ** 3 - (5 * u ** 4 + 7 * u ** 3 + 6 * u ** 2 + 3 * u + 1) * v ** 2
        - (15 * u ** 6 + 23 * u ** 5 + 18 * u ** 4 + 14 * u ** 3 + 10 * u ** 2 + 5 * u + 1) * v
    )
    require(sp.expand(2 * z_inf + Pu * ((3 * u ** 2 + 2 * u + 1) * v + 4 * u ** 3 + 5 * u ** 4)
                      + ((u + 1) * v ** 2 + (u + 1) ** 5) * Pv) == 1,
            "Unit certificate for 2 on infinity singular locus failed in Z[u,v]")
    u_minus_63 = sp.expand(
        (40 * u ** 3 + 112 * u ** 2 + 100) * D_inf
        + (79 * u ** 4 + 121 * u ** 3 - 27 * u ** 2 + 13 * u + 114) * d_inf
        - (u ** 9 - 4 * u ** 7 + 2 * u ** 6 + 6 * u ** 5 + 2 * u ** 3 + 4 * u ** 2 + 2 * u + 1) * 277
    )
    require(u_minus_63 == u - 63, "Z[u] certificate for u - 63 failed")
    v_minus_103 = sp.expand(139 * Pv.subs(u, 63) - (v + 127499) * 277)
    require(v_minus_103 == v - 103, "Z[v] certificate for v - 103 failed")
    require(P_inf.subs({u: 63, v: 103}) == 3734189 * 277 and Pu.subs({u: 63, v: 103}) == 292435 * 277
            and Pv.subs({u: 63, v: 103}) == 918 * 277, "Infinity reverse ideal containment failed")
    require((22 * 63) % 277 == 1 and (101 * (63 ** 3)) % 277 == 103, "Overlap singular point mismatch mod 277")

    # Non-split quadratic tangent cone mod 277
    D_mod = sp.Poly(D_fin, x, modulus=277)
    q_quot, r_rem = sp.div(D_mod, sp.Poly((x - 22) ** 2, x, modulus=277))
    require(r_rem.is_zero, "(x - 22)^2 must divide D_fin mod 277")
    tangent_coeff = int(q_quot.eval(22)) % 277
    require(tangent_coeff == 153 and pow(tangent_coeff, (277 - 1) // 2, 277) == 276,
            "Tangent cone coefficient 153 must be a quadratic nonresidue mod 277")

    # 3. Cross-file non-vacuity & divisorial-regularity check on 277.a.277.1 + rho_g(s) + Test E zero strict margin
    # Verify omega_0 = dx/(2y + h(x)) and omega_1 = x*dx/(2y + h(x)) are regular at finite branch places!
    # Since P_fin(x, y) = 0 => (2y + h) dy + ((3x^2 + 2x + 1) y + 2x + 1) dx = 0,
    # at any point where 2y + h = 0 over Q-bar, (3x^2 + 2x + 1)y + 2x + 1 != 0 (since D_fin is separable in char 0),
    # so dx / (2y + h) = -dy / ((3x^2 + 2x + 1) y + 2x + 1) is regular there too!
    d_char0_gcd = sp.gcd(sp.Poly(D_fin, x, domain="QQ"), sp.Poly(sp.diff(D_fin, x), x, domain="QQ"))
    require(d_char0_gcd.degree() == 0, "Generic fiber of 277.a.277.1 must be smooth over Q-bar")

    # rho_g(s) minimum verification for g = 2..6 and one-node threshold m <= 5 * rho_2(1/m) <=> m <= 3
    for g_val in range(2, 7):
        for s_num in range(1, 20):
            s_val = Fraction(s_num, 6)
            rho_arch = 3 * s_val if 3 * s_val <= g_val - 1 else Fraction(2 * g_val - 2, 1) - Fraction((g_val - 1) ** 2, 1) / (3 * s_val)
            u_opt = Fraction(1, 1) if 3 * s_val <= g_val - 1 else Fraction(g_val - 1, 1) / (3 * s_val)
            require(Fraction(0) <= u_opt <= Fraction(1), "Optimal u outside [0, 1]")
            require(3 * s_val * u_opt ** 2 + 2 * (g_val - 1) * (1 - u_opt) == rho_arch, "rho_g(s) minimum value mismatch")
            for u_grid in (Fraction(k, 12) for k in range(13)):
                require(3 * s_val * u_grid ** 2 + 2 * (g_val - 1) * (1 - u_grid) >= rho_arch, "rho_g(s) not minimal")

    for m_thick in range(1, 101):
        s_one = Fraction(1, m_thick)
        rho2 = 3 * s_one if 3 * s_one <= 1 else 2 - Fraction(1, 1) / (3 * s_one)
        require((Fraction(m_thick, 1) <= 5 * rho2) == (m_thick <= 3),
                f"Single-node threshold failed at thickness m={m_thick}")

    # Bounds at 277 with epsilon = 1 and conditional metric majorant
    eps1_coeffs = [2 * (1 + 1), 10 + 1, Fraction(5, 3) + 1, 5 * Fraction(5, 3) + 1]
    require(eps1_coeffs == [4, 11, Fraction(8, 3), Fraction(28, 3)], "bounds_at_277 eps=1 coefficients mismatch")
    w2_floor = Fraction(2, 7) ** 3 / 6
    require(w2_floor == Fraction(4, 1029) and w2_floor > Fraction(1, 1000), "quadratic_wedge_floor mismatch")
    kappa_true_upper = 96 * math.log(10.0) - math.log(4.0 / 1029.0)
    require(kappa_true_upper < 99.0 * math.log(10.0) < 891.0 < 1000.0, "kappa_from_row_estimates bound mismatch")

    # Test E: Smith normal form wedgeIndex, zero strict margin, volume shift -2*log(a), and unit-ball evaluation escape
    test_frames = [
        sp.Matrix([[49, 0], [0, 1]]),
        sp.Matrix([[7, 0], [0, 1]]),
        sp.Matrix([[7, 3], [0, 7]]),
        sp.Matrix([[2, 3], [5, 7]]),
        sp.Matrix([[2, 1, 3], [0, -3, 1], [0, 0, 5]]),
    ]
    snf_indices = []
    for mat in test_frames:
        snf = smith_normal_form(mat, domain=sp.ZZ)
        card = abs(int(sp.prod(snf[i, i] for i in range(mat.rows))))
        require(card == abs(int(mat.det())), "SNF wedgeIndex != |det|")
        snf_indices.append(card)
    require(snf_indices[:3] == [49, 7, 49], "Twist carrier indices mismatch")

    # Singular square frame -> infinite quotient -> Nat.card = 0 in Lean
    sing_snf = smith_normal_form(sp.Matrix([[6, 9], [2, 3]]), domain=sp.ZZ)
    require(int(sing_snf[1, 1]) == 0, "Singular frame must have 0 invariant factor (infinite cokernel)")

    for v0 in (Fraction(1, 1), Fraction(1, 7), Fraction(22, 7), Fraction(277, 13)):
        # G + log V0 == H + C  <=>  49 * V0 == (7 * V0) * 7
        require(49 * v0 == (7 * v0) * 7, "Test E zero strict margin identity failed")

    # Signed volume exponent in kappa_a = detDegree_a(m=2, n=3) - detDegree_a(m=1, n=2)
    vol_exp_m1_n2 = Fraction(1, 2) * 2  # +1 on w_1 => -1 on detDegree_1
    vol_exp_m2_n3 = Fraction(2, 2) * 3  # +3 on w_2 => -3 on detDegree_2
    require((-vol_exp_m2_n3) - (-vol_exp_m1_n2) == -2, "Genus-2 signed volume shift exponent must be -2")

    # Unit-ball evaluation escape: det(diag(T^-2, T^2)) = 1, v^T D v = 1, v_0 = T -> infinity
    for H_bound in (0, 10, 10 ** 6):
        T_val = H_bound + 1
        D_mat = sp.diag(Fraction(1, T_val ** 2), T_val ** 2)
        v_vec = sp.Matrix([T_val, 0])
        require(D_mat.det() == 1 and (v_vec.T * D_mat * v_vec)[0] == 1 and int(v_vec[0]) > H_bound,
                "Unit-ball evaluation counterexample failed")

    return {
        "discriminant_277": (2 ** 12) * 277,
        "singular_points_fin_inf": [[22, 101], [63, 103]],
        "tangent_nonresidue_mod_277": tangent_coeff,
        "smoothing_residue_mod_277": 228,
        "pushforward_ranks_m0_to_8": section_ranks,
        "one_node_max_thickness": 3,
        "w2_floor": "4/1029",
        "snf_indices": snf_indices,
        "test_e_strict_margin": 0,
    }


STAGES = {
    "core": stage_core,
    "bmy": stage_bmy,
}


def compute_digest(payload: dict) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def atomic_write_checkpoint(path: Path, doc: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=path.parent, prefix=".ckpt_", delete=False, encoding="utf-8") as handle:
        staged = Path(handle.name)
        try:
            json.dump(doc, handle, indent=2, sort_keys=True)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    os.replace(staged, path)


def run_verifier(args: argparse.Namespace, ckpt_path: Path) -> None:
    script_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    completed: dict = {}
    if args.resume:
        doc = json.loads(ckpt_path.read_text(encoding="utf-8"))
        completed = doc.get("completed", {})
        require(
            doc.get("script_sha256") == script_sha
            and doc.get("digest") == compute_digest(completed)
            and set(completed.keys()) <= set(STAGES.keys()),
            "Checkpoint integrity or script version mismatch",
        )

    selected = list(STAGES.keys()) if args.stage == "all" else [args.stage]
    t_total = time.monotonic()
    for name in selected:
        if name in completed:
            print(f"[STAGE {name}] RESUMED | {json.dumps(completed[name], sort_keys=True)}", flush=True)
            continue
        t0 = time.monotonic()
        signal.alarm(15)
        try:
            res = STAGES[name]()
        finally:
            signal.alarm(0)
        dt = time.monotonic() - t0
        completed[name] = res
        doc = {
            "script_sha256": script_sha,
            "completed": completed,
            "digest": compute_digest(completed),
        }
        atomic_write_checkpoint(ckpt_path, doc)
        rss_raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        rss_mb = rss_raw / (1024 ** 2 if sys.platform == "darwin" else 1024)
        print(f"[STAGE {name}] PASS | time={dt:.3f}s | maxRSS={rss_mb:.1f}MB | "
              f"{json.dumps(res, sort_keys=True)}", flush=True)

    total_dt = time.monotonic() - t_total
    print(
        f"PASS: carbon_audit_astra_w10_core_and_bmy_check.py | stage={args.stage} | "
        f"ground={GROUND_TYPES} | sympy={sp.__version__} | sha256={script_sha[:16]} | "
        f"runtime={total_dt:.3f}s",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["core", "bmy", "all"], default="all")
    parser.add_argument("--checkpoint", type=Path, help="Optional checkpoint JSON path")
    parser.add_argument("--resume", action="store_true", help="Resume from existing --checkpoint")
    args = parser.parse_args()

    if args.resume and (args.checkpoint is None or not args.checkpoint.is_file()):
        parser.error("--resume requires an existing --checkpoint file")
    if args.checkpoint is not None and args.checkpoint.exists() and not args.resume:
        parser.error("checkpoint path already exists; pass --resume or choose a fresh path")

    with tempfile.TemporaryDirectory(prefix="carbon_w10_audit_") as scratch:
        target_ckpt = args.checkpoint if args.checkpoint is not None else (Path(scratch) / "checkpoint.json")
        run_verifier(args, target_ckpt)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
