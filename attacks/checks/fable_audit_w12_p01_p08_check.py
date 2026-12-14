#!/usr/bin/env python3
"""Fable cross-family audit verifier for the Wave 12 5.6 Pro swarm, batch A (W12-P01, P02, P03, P05, P07, P08).

Companion to attacks/wave-12/fable_audit_w12_p01_p08_swarm.md.
Standalone, exact where possible, resumable, well under 30 s in total.

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w12_p01_p08_check.py
    ... --stage p03 --checkpoint CKPT.json           (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume  (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory, then 14 source
                        mutations, each of which must be caught by its stage)
    ... --archive SOURCE_TAR                         (also check the archive digest)

Stages
  custody   SHA-256 and size of the six audited responses, SHA-256 of their prompts, literal
            anchors of the audited claims, literal archive fragments the grades rest on (the
            seven "+ 4 * s" receiving lines, DiscLe and conductor normalisation, rho, the four
            BoundsWith inequalities, tower, singleBound), each when the file is present
  p01       four benchmarks (discriminants, nodes, quotient curve), exact expansions at the
            pointed centres, the four certified mass bounds, the six maps of the three-point
            line, the disc-only abc calibration
  p02       Pair 3 constants (1/3, 2/3, 1/16, c = log(256/pi)/2 < 4), marked-point avoidance,
            the [F:Q] normalisation of DiscMordell and the Ackermann absorption, the
            genus-zero pencil estimate against the exact three-point constant
  p03       E0 at 2: witness upper bound on a grid and MacLane lower bound for every basis
            exponent (threshold 5m/4), good models of E0, E1, E2, tame Kodaira arithmetic, and
            the base thresholds of y^2 = x^3 + 1 at 3 and of two tame curves (equal to the
            stable ones)
  p05       dimension table, gamma and elliptic constants (three independent derivations),
            planar quadrature of the period integrals, the five numerical extrema at their
            printed extremisers with a local test (a convexity bracket for m = 2), finite radii
            from the Gauss criterion, the rank-two subspace reduction, the tower comparison
  p07       rho, the two pencil tables, the ramified tables, the (2,5) obstruction and the
            exact nef region on the generic pencils, slope and determinant identities
  p08       minimisation and regularity of rho, the integer-cover gap, crepant base change,
            B3 => B1 and B4 => B2 inside BoundsWith

Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
import cmath
import hashlib
import itertools
import json
import math
import os
import random
import resource
import signal
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp

SCRIPT_NAME = "fable_audit_w12_p01_p08_check.py"
CONFIG = {"archive": None}


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


# --------------------------------------------------------------------------
# Exact helpers: valuations, polynomials (lists of Fractions, low degree first), power series
# --------------------------------------------------------------------------
def vp(q, p):
    """p-adic valuation of a nonzero rational number."""
    q = Fraction(q)
    require(q != 0, "p-adic valuation of zero requested")
    num, den, val = abs(q.numerator), q.denominator, 0
    while num % p == 0:
        num //= p
        val += 1
    while den % p == 0:
        den //= p
        val -= 1
    return val


def ptrim(a):
    a = [Fraction(c) for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pscale(c, a):
    return ptrim([c * v for v in a])


def pmul(a, b):
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, w in enumerate(b):
                out[i + j] += u * w
    return ptrim(out)


def ppow(a, n):
    out = [Fraction(1)]
    for _ in range(n):
        out = pmul(out, a)
    return out


def pder(a):
    return ptrim([k * a[k] for k in range(1, len(a))])


def pdivmod_monic(a, d):
    a = [Fraction(c) for c in a]
    quo = [Fraction(0)] * max(len(a) - len(d) + 1, 0)
    for k in range(len(a) - len(d), -1, -1):
        c = a[k + len(d) - 1]
        if c:
            quo[k] = c
            for j, w in enumerate(d):
                a[k + j] -= c * w
    return ptrim(quo), ptrim(a[: len(d) - 1])


def peval(a, x):
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def pshift(a, c):
    """Coefficients of a(c + T)."""
    n = len(a)
    out = [Fraction(0)] * n
    for coeff in reversed(a):
        out = [out[i] * c + (out[i - 1] if i > 0 else 0) for i in range(n)]
        out[0] += coeff
    return ptrim(out)


def ps_mul(a, b, n):
    out = [Fraction(0)] * n
    for i, u in enumerate(a[:n]):
        if u:
            for j, w in enumerate(b[: n - i]):
                if w:
                    out[i + j] += u * w
    return out


def ps_inv(a, n):
    inv = [Fraction(0)] * n
    inv[0] = 1 / Fraction(a[0])
    for k in range(1, n):
        acc = sum(a[j] * inv[k - j] for j in range(1, min(k, len(a) - 1) + 1))
        inv[k] = -acc * inv[0]
    return inv


def weier_invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -(b2 ** 3) + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return c4, c6, disc


def fr(q):
    """JSON form of an exact rational."""
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


# --------------------------------------------------------------------------
# Stage custody
# --------------------------------------------------------------------------
ARCHIVE_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
OUT_DIR = "attacks/wave-12/private-response-archive"
PROMPT_DIR = "attacks/wave-12/private-prompt-archive"
LEAN_DIR = "statements_only/statements_only"
AUDITED = {
    "p01": ("prompt_w12_p01_response.md", 53209, "ca943bdbf34ba2c482e270c981758a3407a4c2058cbd90e0c9e7189c943520e9",
            "prompt_w12_p01_56pro_smoothcurve_anatomy_and_benchmarks.md", "e268193f624b7de2b88fa2772ae7e2ff672986427892dd9d51f22541d3f02f52"),
    "p02": ("prompt_w12_p02_response.md", 28840, "bc0cb2baf7c7c4685687b22f1c3a64864651e6d0c462c0d1f0f7e987fccbedde",
            "prompt_w12_p02_56pro_all7_disc_to_forms_4s_variants.md", "43b394866c9432f9f3ba08f82ebaf3507011137d5fcabbab5cbec29737765dee"),
    "p03": ("prompt_w12_p03_response.md", 33835, "e9025f78248ef3b1d713df83e0d8676ddd8ffec6af9b96a4fe0a5609100ca4ae",
            "prompt_w12_p03_56pro_isintegralform_vs_dualising_kodaira.md", "3369629b9ba49afe15e9820938fe291f5be048cc7aeeac2fb2d9ed19c57b8673"),
    "p05": ("prompt_w12_p05_response.md", 34077, "d6bc913dff85b3b6c3fe0e9df8320f423cf73af43fa5cc428f4ee5e4f9273992",
            "prompt_w12_p05_56pro_genus0_npunctured_divisorforms_abc.md", "0b89a9275d7c633ba35e8fcf091c26bec751f647cdd0511c00a9f80130b21791"),
    "p07": ("prompt_w12_p07_response.md", 37334, "d21da087158a1a7b20336d8d0596a4f17ac1269d4f0952f1248c10c47b34b478",
            "prompt_w12_p07_56pro_function_field_milnorwood_and_bmy.md", "095709aeee27982c4193dac35468202b4f0eab388828094ed1db8c70ef359a2b"),
    "p08": ("prompt_w12_p08_response.md", 37554, "4767a3570bd0be20c2091f935646c64e655d1b6a31cdb80d682cb8c297218f3e",
            "prompt_w12_p08_56pro_bmy_rho_log_orbifold_boundary_weight.md", "906427b4205d2a9f63080167d8dfcdf9ebf6dcb2693d1b95b3b1dc91e079d62d"),
}
# Literal anchors: each audited string below occurs verbatim in the response it is attributed to.
ANCHORS = {
    "p01": ["1{,}562{,}500{,}000{,}000", "(22,101)", "getO()", "99/100", "121\\sqrt{11}/6889", "10^{-37}", "9/500", "PsiFibre"],
    "p02": ["2.20022377931507", "\\frac{379}{3}", "16^{2g}\\frac{14}{15}", "d_FG(s)", "594,\\ 670,\\ 671,\\ 674,\\ 678",
            "\\frac1{\\varpi-X}", "sA_{19}(s)\\le N_{24}(s)"],
    "p03": ["\\lceil5m/4\\rceil", "3r^4-12r^2-4=0", "3r^4-6r^2-1=0", "c_6'=-96u^2", "\\Delta'=-16", "q^2=1+8t^4", "\\frac{4xy}{x^2+2}"],
    "p05": ["24.32588479218808392253890906116", "0.0001802409968499807", "96^{76}", "7.270694035862877761124986668501",
            "13.75037163604074565498019155962", "12.885256", "0.796746325", "2^{2^{14}96^{76}}"],
    "p07": ["\\frac{289}{3}", "\\frac{325}{108}", "\\(2807/6\\)", "\\(401/3\\)", "always admissible", "(4g+2)(H+r)", "\\frac{17}{18}",
            "\\frac{5g-6}{2}"],
    "p08": ["\\frac{11}{8}", "W10-05-report.md", "\\frac{(e-2)(5e-6)}{8e^2}", "-18/a", "\\frac{r^2}{M}", "u'_q=e_qu_p"],
}
# Literal archive fragments the grades rest on, with the 1-based line each one starts on.
LEAN_FRAGMENTS = {
    "SharpMordellConjecture.lean": [
        (12, "def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b"),
        (49, "∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),"),
        (72, "def nestedBound (n : ℕ) : ℕ → ℕ := VojtaInequality.EffectiveForm.jump^[n] fun b => ack (4 * b + 21) (b + 5)"),
        (593, "(2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (MilnorWood.nestedBound 24 s + 4 * s)) ∧"),
        (594, "∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (MilnorWood.nestedBound 23 s + 4 * s)"),
        (620, "(∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F"),
        (628, "def PsiFibre : Prop := ∃ h, IsPsiHeight 0 4 h"),
        (641, "diffHeight α ≤ finrank ℚ E * h) ∧"),
        (642, "∀ j I, 0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)"),
        (654, "P.C.genus + P.degree ≤ s → P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + G s)"),
        (668, "(∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →"),
        (669, "(g ≤ s → DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) ∧"),
        (670, "HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →"),
        (671, "PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)"),
        (674, "CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)"),
        (677, "(2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧"),
        (678, "∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)"),
        (768, "(Arithmetic.SmoothCurve.DiscMordell fun s => ack 19 (s + 5)) ∧"),
    ],
    "BogomolovMiyaokaYau.lean": [
        (209, "detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)"),
        (245, "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)"),
        (283, "κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E →"),
        (285, "κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧"),
        (286, "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧"),
        (287, "κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧"),
        (288, "δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A"),
    ],
    "AbcInequalityRationals.lean": [
        (30, "| h + 1, x => 2 ^ tower h x"),
        (40, "def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)"),
    ],
    "EffectiveSubspace.lean": [
        (51, "2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))"),
        (65, "(hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))"),
        (68, "∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)"),
    ],
}
FOUR_S_LINES = [593, 594, 670, 671, 674, 677, 678]


def stage_custody():
    root = Path(__file__).resolve().parents[2]
    res = {"responses": {}, "prompts": {}, "anchors": {}, "lean_fragments": {}}
    for key, (resp, size, resp_sha, prompt, prompt_sha) in AUDITED.items():
        path = root / OUT_DIR / resp
        if path.is_file():
            data = path.read_bytes()
            require(len(data) == size and hashlib.sha256(data).hexdigest() == resp_sha, f"response {key}: bytes differ from the audited ones")
            text = data.decode("utf-8")
            missing = [a for a in ANCHORS[key] if a not in text]
            require(not missing, f"response {key}: anchors not found: {missing}")
            res["responses"][key] = "match"
            res["anchors"][key] = len(ANCHORS[key])
        else:
            res["responses"][key] = "absent"
        path = root / PROMPT_DIR / prompt
        if path.is_file():
            require(hashlib.sha256(path.read_bytes()).hexdigest() == prompt_sha, f"prompt {key}: bytes differ from the audited ones")
            res["prompts"][key] = "match"
        else:
            res["prompts"][key] = "absent"
    for name, fragments in LEAN_FRAGMENTS.items():
        path = root / LEAN_DIR / name
        if path.is_file():
            lines = path.read_text(encoding="utf-8").split("\n")
            for lineno, frag in fragments:
                require(frag in lines[lineno - 1], f"{name}:{lineno} does not contain the fragment the audit read there")
            if name == "SharpMordellConjecture.lean":
                found = [i + 1 for i, line in enumerate(lines) if "+ 4 * s" in line]
                require(found == FOUR_S_LINES, f"the '+ 4 * s' receiving lines are {found}, not {FOUR_S_LINES}")
            res["lean_fragments"][name] = len(fragments)
        else:
            res["lean_fragments"][name] = "absent"
    arch = CONFIG.get("archive")
    if arch is not None:
        require(Path(arch).is_file(), "the archive given with --archive does not exist")
        digest = hashlib.sha256()
        with open(arch, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                digest.update(chunk)
        require(digest.hexdigest() == ARCHIVE_SHA256, "the archive digest differs")
        res["archive"] = "match"
    else:
        res["archive"] = "not supplied"
    return res


# --------------------------------------------------------------------------
# Stage p01: SmoothCurve anatomy and the four benchmarks
# --------------------------------------------------------------------------
def weier_infinity_series(a1, a2, a3, a4, a6, n):
    """omega / dz for omega = dx / (2y + a1 x + a3) in z = -x/y, and X = z^2 x, both through z^(n-1)."""
    big = n + 8
    w = [Fraction(0)] * big
    w[3] = Fraction(1)
    for _ in range(big):
        w2 = ps_mul(w, w, big)
        w3 = ps_mul(w2, w, big)
        new = [Fraction(0)] * big
        new[3] = Fraction(1)
        for coeff, shift, series in ((a1, 1, w), (a2, 2, w), (a3, 0, w2), (a4, 1, w2), (a6, 0, w3)):
            if coeff:
                for k in range(big - shift):
                    new[k + shift] += coeff * series[k]
        if new == w:
            break
        w = new
    xs = ps_inv(w[3:], n + 2)                      # x = z^-2 X, y = -z^-3 X
    num = [-2 * xs[k] + k * xs[k] for k in range(n)]             # z^3 dx/dz = -2X + z X'
    den = [-2 * xs[k] + (a1 * xs[k - 1] if k >= 1 else 0) + (a3 if k == 3 else 0) for k in range(n)]   # z^3 (2y + a1 x + a3)
    return ps_mul(num, ps_inv(den, n), n), xs[:n]


def binom_series(e, n):
    """Coefficients of (1 - u)^e through u^(n-1)."""
    out, c = [], Fraction(1)
    for k in range(n):
        out.append(c)
        c = c * (Fraction(k) - e) / (k + 1)
    return out


def mass_bound(coeffs, disc, q, pref):
    """The response's bound for pref * int_C |P|^-q dA (root discs, bounded region, tail); also sigma^2 exactly."""
    d = len(coeffs) - 1
    ad = abs(Fraction(coeffs[0]))
    r0 = 1 + max(abs(Fraction(c) / coeffs[0]) for c in coeffs[1:])
    npairs = d * (d - 1) // 2
    sigma2 = Fraction(abs(disc)) / (ad ** (2 * (d - 1)) * (2 * r0) ** (2 * (npairs - 1)))
    sigma = mp.sqrt(mp.mpf(sigma2.numerator) / sigma2.denominator)
    rho, big_r = sigma / 4, 2 * mp.mpf(r0.numerator) / r0.denominator
    q = mp.mpf(q.numerator) / q.denominator
    total = (2 * mp.pi * d / (2 - q) * rho ** (2 - q) * (3 * sigma / 4) ** (-q * (d - 1))
             + mp.pi * big_r ** 2 * rho ** (-d * q)
             + 2 * mp.pi * 2 ** (d * q) / (d * q - 2) * big_r ** (2 - d * q))
    return mp.mpf(pref.numerator) / pref.denominator * mp.mpf(ad.numerator) ** (-q) * total, sigma2


def stage_p01():
    mp.mp.dps = 30
    res = {}
    x, y, v = sp.symbols("x y v")

    # II. Benchmarks: invariants and bad-reduction data.
    curves = {"E0": (0, 0, 0, -2, 0), "11a1": (0, -1, 1, -10, -20), "quartic_quotient": (0, 0, 0, 4, 0)}
    inv = {name: weier_invariants(*a) for name, a in curves.items()}
    require(inv["E0"] == (96, 0, 2 ** 9), "E0 invariants")
    require(inv["11a1"][2] == -(11 ** 5), "11a1 discriminant")
    require(inv["quartic_quotient"][2] == -(2 ** 12), "discriminant of Y^2 = X^3 + 4X")
    f11 = lambda a, b: b * b + b - (a ** 3 - a * a - 10 * a - 20)
    require(f11(5, 5) == 0 and (2 * 5 + 1) % 11 == 0 and (3 * 25 - 2 * 5 - 10) % 11 == 0, "(5,5) is the node of 11a1 mod 11")
    cubic = 4 * x ** 3 - 4 * x ** 2 - 40 * x - 79
    require(sp.expand(4 * (x ** 3 - x ** 2 - 10 * x - 20) + 1 - cubic) == 0, "(2y+1)^2 = 4x^3 - 4x^2 - 40x - 79 on 11a1")
    require(sp.discriminant(cubic, x) == -2576816 == -16 * 11 ** 5, "discriminant of the 11a1 cubic")
    h = x ** 3 + x ** 2 + x + 1
    d277 = sp.expand(h ** 2 - 4 * (x ** 2 + x))
    require(sp.expand(d277 - (x ** 6 + 2 * x ** 5 + 3 * x ** 4 + 4 * x ** 3 - x ** 2 - 2 * x + 1)) == 0, "sextic of the 277 curve")
    require(sp.discriminant(d277, x) == 2 ** 12 * 277, "discriminant of the 277 sextic")
    f277 = y ** 2 + h * y + x ** 2 + x
    pt = {x: 22, y: 101}
    require([int(e.subs(pt)) % 277 for e in (f277, sp.diff(f277, x), sp.diff(f277, y))] == [0, 0, 0], "(22,101) is singular mod 277")
    hess = [int(sp.diff(f277, a, b).subs(pt)) % 277 for a, b in ((x, x), (x, y), (y, y))]
    half = pow(2, -1, 277)
    cone = [hess[0] * half % 277, hess[1], hess[2] * half % 277]
    require(cone == [120, 112, 1], "tangent cone 120 X^2 + 112 XY + Y^2")
    cone_disc = (cone[1] ** 2 - 4 * cone[0] * cone[2]) % 277
    require(cone_disc == 153 and pow(153, 138, 277) == 276, "the node mod 277 is nonsplit (153 is a non-residue)")
    require(int(f277.subs({x: 22, y: 100})) % 277 != 0, "negative control: (22,100) must not lie on the curve mod 277")
    # Elliptic quotient of the Fermat quartic: v^2 = 1 - x^4, u = (1+v)/x^2, X = 2u, Y = 2x(u^2+1).
    uu = (1 + v) / x ** 2
    numer = sp.numer(sp.together((2 * x * (uu ** 2 + 1)) ** 2 - (2 * uu) ** 3 - 4 * (2 * uu)))
    require(sp.rem(sp.expand(numer), v ** 2 - 1 + x ** 4, v) == 0, "Y_E^2 = X_E^3 + 4 X_E on the quotient")
    res["discriminants"] = {"E0": 2 ** 9, "11a1": -(11 ** 5), "277_sextic": 2 ** 12 * 277, "quartic_quotient": -(2 ** 12)}

    # III. Exact expansions at the pointed centres.
    om, xs = weier_infinity_series(0, 0, 0, -2, 0, 13)
    require(om[:9] == [1, 0, 0, 0, -4, 0, 0, 0, 24], "E0: omega = (1 - 4t^4 + 24t^8) dt")
    require(xs[:11] == [1, 0, 0, 0, 2, 0, 0, 0, -4, 0, 0] and xs[12] == 16, "E0: x = t^-2 + 2t^2 - 4t^6 + 16t^10")
    om, xs = weier_infinity_series(0, -1, 1, -10, -20, 9)
    require(om[:7] == [1, 0, -1, 2, -19, -6, 5], "11a1: omega expansion")
    require(xs[:9] == [1, 0, 1, -1, 10, 1, 9, 19, -127], "11a1: x expansion")
    # s = y^2 / (x^3 + 10x + y + 40) is omega/dt on 11a1: the denominator identity.
    yp = (3 * x ** 2 - 2 * x - 10) / (2 * y + 1)
    lhs = sp.together(-(y - x * yp) / y ** 2 * (2 * y + 1) - (x ** 3 + 10 * x + y + 40) / y ** 2)
    require(sp.rem(sp.expand(sp.numer(lhs)), y ** 2 + y - (x ** 3 - x ** 2 - 10 * x - 20), y) == 0, "11a1: omega = s dt with the stated s")
    # 277 curve, branch through (0,0): y = -(x^2 + x + y^2)/h.
    n = 8
    hinv = ps_inv([1, 1, 1, 1], n)
    ys = [Fraction(0)] * n
    for _ in range(n):
        rhs = [-c for c in ps_mul(ys, ys, n)]
        rhs[1] -= 1
        rhs[2] -= 1
        ys = ps_mul(rhs, hinv, n)
    require(ys[:7] == [0, -1, -1, 0, 1, 2, 3], "277: branch y = -x - x^2 + x^4 + 2x^5 + 3x^6")
    den = [2 * ys[k] + (1 if k <= 3 else 0) for k in range(n)]
    require(ps_inv(den, n)[:6] == [1, 1, 2, 2, 1, -5], "277: omega_0 expansion")
    # Fermat quartic at (1,0) in t = y, u = t^4.
    xq = binom_series(Fraction(1, 4), 4)
    eta_z = [c / 4 for c in binom_series(Fraction(-3, 4), 4)]
    eta_t = [(a - b) / 4 for a, b in zip(binom_series(Fraction(-1, 2), 4), binom_series(Fraction(-3, 4), 4))]
    require(xq == [1, Fraction(-1, 4), Fraction(-3, 32), Fraction(-7, 128)], "quartic: x(t)")
    require(eta_z == [Fraction(1, 4), Fraction(3, 16), Fraction(21, 128), Fraction(77, 512)], "quartic: eta_Z")
    require(eta_t == [0, Fraction(-1, 16), Fraction(-9, 128), Fraction(-37, 512)], "quartic: eta_T")
    # Vanishing orders 0 (eta_Z), 1 (eta_Y = t eta_Z), 4 (eta_T): gap sequence 1, 2, 5.
    orders = [0, 1, 4 * next(k for k, c in enumerate(eta_t) if c)]
    require([o + 1 for o in orders] == [1, 2, 5], "quartic: gap sequence at the hyperflex")
    res["quartic_gaps"] = [o + 1 for o in orders]
    # The printed SymPy block adds series(0, t, 0, 10).getO(); record what that term is here.
    try:
        o_term = sp.series(sp.Integer(0), sp.Symbol("t"), 0, 10).getO()
        res["printed_block_getO_of_zero_series"] = "None" if o_term is None else str(o_term)
    except Exception as exc:  # recorded, not required: this depends on the SymPy release
        res["printed_block_getO_of_zero_series"] = type(exc).__name__

    # V. Certified mass bounds (m = 1): mass(q omega) = q^2 mass(omega).
    cases = {
        "E0": ([1, 0, -2, 0], 32, Fraction(1), Fraction(1, 2), Fraction(1, 10 ** 3), Fraction(99, 100), Fraction(2, 81)),
        "11a1": ([4, -4, -40, -79], -2576816, Fraction(1), Fraction(2), Fraction(1, 10 ** 5), Fraction(9, 100), Fraction(121 ** 2 * 11, 6889 ** 2)),
        "277": ([1, 2, 3, 4, -1, -2, 1], 2 ** 12 * 277, Fraction(1), Fraction(2), Fraction(1, 10 ** 37), Fraction(9, 500), Fraction(277, 1562500000000 ** 2)),
        "quartic": ([1, 0, 0, 0, -1], -256, Fraction(3, 2), Fraction(1, 4), Fraction(1, 10 ** 8), Fraction(9, 25), Fraction(1, 64 ** 2)),
    }
    res["mass_bounds"] = {}
    for name, (coeffs, disc, q, pref, scale, cert, sigma2_claim) in cases.items():
        bound, sigma2 = mass_bound(coeffs, disc, q, pref)
        require(sigma2 == sigma2_claim, f"{name}: separation bound sigma")
        scaled = bound * mp.mpf(scale.numerator) ** 2 / mp.mpf(scale.denominator) ** 2
        require(scaled < mp.mpf(cert.numerator) / cert.denominator < 1, f"{name}: certified mass bound")
        require(100 * scaled > 1, f"{name}: negative control, a ten times larger scalar must not be certified by this bound")
        res["mass_bounds"][name] = float(scaled)
    # E0 with the stated rational inputs only (pi < 22/7, sqrt 2 < 3/2).
    e0_rational = Fraction(1, 2) * Fraction(1, 10 ** 6) * Fraction(22, 7) * (12 * Fraction(3, 2) + 419904 * Fraction(3, 2) + Fraction(8, 3))
    require(e0_rational < Fraction(99, 100), "E0: rational certificate")
    e0_closed = mp.pi * (12 * mp.sqrt(2) + 419904 * mp.sqrt(2) + mp.mpf(8) / 3) / 2 / 10 ** 6
    require(abs(e0_closed - res["mass_bounds"]["E0"]) < 1e-12, "E0: closed form of the three terms")
    res["E0_rational_certificate"] = fr(e0_rational)

    # VIII. The constant three-point family: exactly six automorphisms preserve {0, 1, infinity}.
    def mob(m, pt2):
        a, b = m[0][0] * pt2[0] + m[0][1] * pt2[1], m[1][0] * pt2[0] + m[1][1] * pt2[1]
        g = math.gcd(a, b) * (-1 if (b < 0 or (b == 0 and a < 0)) else 1)
        return (a // g, b // g)
    marks = {(0, 1), (1, 1), (1, 0)}
    group = []
    for entries in itertools.product(range(-1, 2), repeat=4):
        m = ((entries[0], entries[1]), (entries[2], entries[3]))
        if m[0][0] * m[1][1] - m[0][1] * m[1][0] != 0 and {mob(m, p) for p in marks} == marks:
            key = tuple(mob(m, p) for p in ((0, 1), (1, 1), (1, 0)))
            if key not in group:
                group.append(key)
    require(len(group) == 6, "six automorphisms of the three-point line")
    res["three_point_automorphisms"] = len(group)

    # IX. Disc-only calibration: diffHeight(0, a, c) = log c for coprime positive a, b = c - a.
    for a, b in ((3, 5), (1, 8), (5, 27), (1, 4374)):
        c = a + b
        diffs = [a, b, c]
        require(math.gcd(a, b) == 1 and math.gcd(*diffs) == 1 and max(diffs) == c, "primitive difference vector has maximum c")
    return res


# --------------------------------------------------------------------------
# Stage p02: the seven "+ 4 s" comparisons
# --------------------------------------------------------------------------
def ack_table(m, n):
    """Ackermann-Peter function by its closed forms (m <= 3) and by iteration (m = 4)."""
    if m == 0:
        return n + 1
    if m == 1:
        return n + 2
    if m == 2:
        return 2 * n + 3
    if m == 3:
        return 2 ** (n + 3) - 3
    require(m == 4, "ack_table covers m <= 4 only")
    val = 13
    for _ in range(n):
        val = 2 ** (val + 3) - 3
    return val


def ack_stack(m, n, limit=10 ** 6):
    """Ackermann-Peter function from the defining recursion (explicit stack)."""
    stack, steps = [m], 0
    while stack:
        steps += 1
        require(steps < limit, "ack_stack exceeded its step limit")
        m = stack.pop()
        if m == 0:
            n += 1
        elif n == 0:
            stack.append(m - 1)
            n = 1
        else:
            stack.append(m - 1)
            stack.append(m)
            n -= 1
    return n


def stage_p02():
    mp.mp.dps = 40
    res = {}
    # I. Pair 3: exact constants of the one-sheet estimate.
    outer, inner = Fraction(1, 8), Fraction(1, 16)
    ratio_error = 2 * outer / (1 - 2 * outer)                 # |T(z)/z - 1| on |z| <= 1/8
    require(ratio_error == Fraction(1, 3), "ratio error 1/3")
    ab = outer / (1 - outer)                                  # |A|, |B| <= R/(1-R)
    require((2 * ab) / (1 - ab) == ratio_error, "the ratio error from |A|, |B| <= 1/7")
    q_sup = outer * ratio_error                               # |T(z) - z| <= 1/24
    deriv = q_sup / (outer - inner)                           # Cauchy on the inner disc
    require(q_sup == Fraction(1, 24) and deriv == Fraction(2, 3) and 1 - deriv == Fraction(1, 3), "derivative error 2/3 and injectivity margin 1/3")
    require(outer * Fraction(1, 2) / (outer - inner) == 1, "negative control: a ratio error of 1/2 would leave no injectivity margin")
    c_iv = mp.iv.log(256 / mp.iv.pi) / 2
    lo, hi = mp.mpf("2.20022377931507"), mp.mpf("2.20022377931509")
    require(lo < c_iv.a and c_iv.b < hi < 4, "enclosure of c = log(256/pi)/2")
    require(sum(Fraction(8 ** k, math.factorial(k)) for k in range(4)) == Fraction(379, 3) > Fraction(256, 3), "e^8 > 379/3 > 256/3 > 256/pi")
    res["c_disc"] = float(mp.log(256 / mp.pi) / 2)
    res["area_factor"] = "pi/256"
    require(inner ** 2 == Fraction(1, 256), "area of the radius-1/16 disc is pi/256")

    # II. Marked points: the injected disc misses them.
    for g in range(1, 7):
        low = Fraction(16) ** (2 * g) * (1 - inner / (1 - inner))
        require(low == Fraction(16) ** (2 * g) * Fraction(14, 15) and low > 1, "|U| >= 16^(2g) * 14/15 > 1 on the disc")
    require(Fraction(1) ** 0 * (1 - inner / (1 - inner)) < 1, "negative control: for g = 0 the same lower bound is below 1")
    # Pole-order window of IsDisc and coprimality of two consecutive windows.
    for g in range(0, 7):
        window = list(range(2 * g, 4 * g + 1))
        require((len(window) >= 2) == (g >= 1), "the window [2g, 4g] has two orders exactly when g >= 1")
        if g >= 1:
            require(math.gcd(2 * g, 2 * g + 1) == 1, "pole orders 2g and 2g+1 are coprime")
    res["genus_zero_window"] = [0]

    # V. Normalisation: DiscLe is per [E:Q], the conductor per [F:Q]; DiscMordell G gives base [F:Q] G(s).
    #    Model check with exact rationals: dF = [F:Q], dEF = [E:F], P = sum of log norms + log |disc|.
    rng = random.Random(1202)
    for _ in range(200):
        d_f, d_ef = rng.randint(1, 6), rng.randint(1, 6)
        prime_sum, g_s, eps = Fraction(rng.randint(0, 50), 7), Fraction(rng.randint(1, 10 ** 6)), Fraction(1, rng.randint(2, 9))
        conductor = prime_sum / d_f
        h = (1 + eps) * conductor + g_s                                   # P.DiscLe h
        diff_height_max = d_f * d_ef * h                                  # diffHeight alpha <= [E:Q] h
        per_ef = diff_height_max / d_ef                                   # the quantity LineHeightWith bounds
        require(per_ef == (1 + eps) * prime_sum + d_f * g_s, "DiscMordell G gives the base [F:Q] G(s)")
        require((per_ef <= (1 + eps) * prime_sum + g_s) == (d_f == 1), "the base G(s) is reached only over Q")
    # Ackermann absorption on computable instances: ack(m+1, n) = f^(n+1)(1), f = ack(m, .).
    for m in range(0, 3):
        for n in range(0, 4):
            val = 1
            for _ in range(n + 1):
                val = ack_table(m, val)
            require(val == ack_table(m + 1, n) == ack_stack(m + 1, n), "ack(m+1, n) = f^(n+1)(1)")
    require(ack_table(4, 0) == 13 and ack_table(4, 1) == 65533 == ack_table(3, ack_table(3, 1)), "ack(4, n) = f^(n+1)(1) for f = ack(3, .)")
    f3 = lambda k: ack_table(3, k)
    for k in range(0, 40):
        require(f3(k) >= k * k and f3(k) > k, "ack(3, k) >= k^2")
    for n in (1, 2):
        chain = [ack_table(4, n), f3(f3(n)), f3(n) ** 2, n * f3(n)]
        require(all(chain[i] >= chain[i + 1] for i in range(3)), "f^(n+1)(1) >= f(f(n)) >= f(n)^2 >= n f(n)")
    res["ackermann_chain_checked_for"] = "f = ack(3, .), n = 1, 2"

    # IV. Genus zero.  n = 2 is empty, n = 3 starts at m = 3 (pole order <= m - 1 at each mark, degree -2m).
    for m in range(1, 9):
        require(2 * (m - 1) < 2 * m, "n = 2: no nonzero section")
        require((3 * (m - 1) >= 2 * m) == (m >= 3), "n = 3: sections exist exactly for m >= 3")
    # The Moebius normalisation: with delta the largest difference, every other mark has |q| >= 1.
    for _ in range(300):
        n = rng.randint(2, 6)
        alpha = rng.sample(range(-40, 41), n)
        for p in (None, 2, 3, 5, 7):
            size = (lambda t: abs(Fraction(t))) if p is None else (lambda t: Fraction(p) ** (-vp(t, p)))
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
            i0, j0 = max(pairs, key=lambda ij: size(alpha[ij[0]] - alpha[ij[1]]))
            big = size(alpha[i0] - alpha[j0])
            require(all(big / size(alpha[k] - alpha[j0]) >= 1 for k in range(n) if k != j0), "marks lie outside the open unit q-disc")
    # Against the exact three-point constant (m = 3, marks 0, 1, infinity, centre z):
    # extremal |a| = A3^(-3/2) / |z(1-z)|^2, the pencil estimate is M^3 pi^(-3/2), M = 1/min(|z||1-z|, |z|, |1-z|).
    a3 = mp.pi * mp.gamma(mp.mpf(1) / 3) ** 3 / mp.gamma(mp.mpf(2) / 3) ** 3

    def three_point_ratio(z, const):
        """(exact extremal coefficient at z) / (the estimate M^3 const^(-3/2)); the estimate holds at z iff this is <= 1."""
        p, q = abs(z), abs(1 - z)
        return (const / a3) ** 1.5 * min(p * q, p, q) ** 3 / (p * q) ** 2
    worst = mp.mpf(0)
    for re in range(-24, 37):
        for im in range(0, 31):
            z = mp.mpc(re, im) / 12
            if z == 0 or z == 1:
                continue
            worst = max(worst, three_point_ratio(z, mp.pi))
    z0 = mp.mpc(0.5, mp.sqrt(3) / 2)
    at_z0 = three_point_ratio(z0, mp.pi)
    require(worst <= at_z0 + mp.mpf(10) ** -30 and abs(at_z0 - (mp.pi / a3) ** 1.5) < mp.mpf(10) ** -30 and at_z0 < 1,
            "the exact three-point extremal obeys the genus-zero estimate")
    # The estimate has the shape M^3 c^(-3/2) with c = pi.  At z = exp(i pi/3) it would hold for a constant c
    # exactly when c <= A3, so pi is an upper bound and A3 is the sharp constant of that shape.
    require(three_point_ratio(z0, a3 * 99 / 100) < 1 < three_point_ratio(z0, a3 * 101 / 100) and mp.pi < a3,
            "negative control: a constant above A3 fails at z = exp(i pi/3)")
    res["three_point_ratio_sup"] = float(at_z0)
    # Product formula for the rescaling lambda and the difference height, over Q.
    for _ in range(100):
        alpha = rng.sample(range(-60, 61), 4)
        diffs = [alpha[i] - alpha[j] for i in range(4) for j in range(4) if i != j]
        g = 0
        for dval in diffs:
            g = math.gcd(g, dval)
        local = math.log(max(abs(dval) for dval in diffs))
        for p in sp.primefactors(g):
            local -= min(vp(dval, p) for dval in diffs) * math.log(p)
        require(abs(local - math.log(max(abs(dval) for dval in diffs) // g)) < 1e-9, "sum of local maxima is the projective difference height")

    # Optional comparison with the later unconditional Lean module for Pair 3, when it is present.
    lean = Path(__file__).resolve().parents[2] / "attacks/lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean"
    if lean.is_file():
        text = lean.read_text(encoding="utf-8")
        res["pair3_lean_module"] = "present" if ("heightAckermann_pair3" in text and "256" in text) else "present, names differ"
    else:
        res["pair3_lean_module"] = "absent"
    return res


# --------------------------------------------------------------------------
# Stage p03: IsIntegralForm against dualising lattices
# --------------------------------------------------------------------------
GRID = [Fraction(k, 8) for k in range(-16, 49)]


def twice(*vals):
    """Ultrametric rule: in a sum of terms equal to zero the least valuation occurs at least twice."""
    low = min(vals)
    return sum(1 for val in vals if val == low) >= 2


def e0_upper(witnesses):
    """sup over the grid box of min over witnesses of nu(delta u / u) on y^2 = x^3 - 2x, with nu(2) = 1."""
    best, where = None, []
    one, two, three = Fraction(1), Fraction(2), Fraction(3)
    for a in GRID:                                   # nu(x)
        for n in GRID:                               # nu(x^2 + 2)
            if not twice(n, 2 * a, one):
                continue
            for k in GRID:                           # nu(x^2 - 2)
                if not (twice(k, 2 * a, one) and twice(n, k, two)):
                    continue
                b = (a + k) / 2                      # nu(y)
                for h in GRID:                       # nu(3x^2 - 2)
                    if not (twice(h, k, two) and twice(h, n, three) and twice(h, 2 * a, one)):
                        continue
                    rates = {"t": n - b, "f": 2 + a + b - n, "y": h - b, "x": 1 + b - a}
                    val = min(rates[w] for w in witnesses)
                    if best is None or val > best:
                        best, where = val, [(a, n, k, h)]
                    elif val == best:
                        where.append((a, n, k, h))
    return best, where


def e2_upper():
    """Same for y^2 = x^3 + 1 with nu(3) = 1 and the witnesses x + 1 and y."""
    best, where = None, []
    zero, one = Fraction(0), Fraction(1)
    for ap in GRID:                                  # nu(x + 1)
        for e in GRID:                               # nu(x), x = (x + 1) - 1
            if not twice(e, ap, zero):
                continue
            for c in GRID:                           # nu(x^2 - x + 1) = nu((x+1)^2 - 3x)
                if not (twice(c, 2 * ap, one + e) and twice(c, 2 * e, e, zero)):
                    continue
                b = (ap + c) / 2
                val = min(b - ap, one + 2 * e - b)   # 2y/(x+1) and 3x^2/y
                if best is None or val > best:
                    best, where = val, [(ap, e, c)]
                elif val == best:
                    where.append((ap, e, c))
    return best, where


def tame_upper(k):
    """Same for y^2 = x^3 - c x with nu(c) = k, residue characteristic at least 5, witnesses x and y."""
    best, where = None, []
    k = Fraction(k)
    for a in GRID:                                   # nu(x)
        for e in GRID:                               # nu(x^2 - c)
            if not twice(e, 2 * a, k):
                continue
            b = (a + e) / 2
            for h in GRID:                           # nu(3x^2 - c) = nu(3(x^2 - c) + 2c)
                if not (twice(h, e, k) and twice(h, 2 * a, k)):
                    continue
                val = min(b - a, h - b)              # 2y/x and (3x^2 - c)/y
                if best is None or val > best:
                    best, where = val, [(a, e)]
                elif val == best and (a, e) not in where:
                    where.append((a, e))
    return best, where


class CurveValuation:
    """A valuation on Q(z)[y]/(y^2 - f): the Gauss valuation nu(z) = w over the p-adic one, optionally augmented at a
    monic quadratic key polynomial psi, extended by nu(y) = wy (which must lie outside the value group below)."""

    def __init__(self, p, f, w, wy, psi=None, wpsi=None):
        self.p, self.f, self.w, self.wy, self.psi, self.wpsi = p, ptrim(f), Fraction(w), Fraction(wy), psi, wpsi
        self.fp = pder(self.f)

    def nu0(self, poly):
        poly = ptrim(poly)
        if not poly:
            return None
        if self.psi is None:
            return min(vp(c, self.p) + i * self.w for i, c in enumerate(poly) if c)
        best, j, cur = None, 0, poly
        while cur:
            cur, rem = pdivmod_monic(cur, self.psi)
            for i, c in enumerate(rem):
                if c:
                    val = vp(c, self.p) + i * self.w + j * self.wpsi
                    best = val if best is None else min(best, val)
            j += 1
        return best

    def nu(self, a, b):
        va, vb = self.nu0(a), self.nu0(b)
        vals = [val for val in (va, None if vb is None else vb + self.wy) if val is not None]
        return min(vals) if vals else None

    def deriv(self, a, b):
        """delta(a + b y) for delta z = 2y, delta y = f'(z)."""
        return padd(pscale(2, pmul(self.f, pder(b))), pmul(self.fp, b)), pscale(2, pder(a))

    def rate(self, a, b):
        da, db = self.deriv(a, b)
        top = self.nu(da, db)
        return None if top is None else top - self.nu(a, b)


def lower_bound_check(model, target, basis, seed, label):
    """nu(delta u) >= nu(u) + target on a valuation basis and on random elements; the norm test for the extension."""
    rng = random.Random(seed)
    rates = []
    for a, b in basis:
        r = model.rate(a, b)
        if r is not None:
            require(r >= target, f"{label}: a basis element has rate {r} below {target}")
            rates.append(r)
    require(min(rates) == target, f"{label}: the bound {target} is not attained on the basis")
    p = model.p
    for _ in range(120):
        a = ptrim([rng.randint(-9, 9) * p ** rng.randint(0, 3) for _ in range(rng.randint(1, 7))])
        b = ptrim([rng.randint(-9, 9) * p ** rng.randint(0, 3) for _ in range(rng.randint(0, 6))])
        if not a and not b:
            continue
        norm = padd(pmul(a, a), pscale(-1, pmul(pmul(b, b), model.f)))
        require(model.nu0(norm) == 2 * model.nu(a, b), f"{label}: norm test for the valuation basis (1, y)")
        r = model.rate(a, b)
        if r is not None:
            require(r >= target, f"{label}: a random element has rate {r} below {target}")
            rates.append(r)
    for _ in range(60):
        a = ptrim([rng.randint(-9, 9) for _ in range(rng.randint(1, 5))])
        b = ptrim([rng.randint(-9, 9) for _ in range(rng.randint(1, 5))])
        if a and b:
            require(model.nu0(pmul(a, b)) == model.nu0(a) + model.nu0(b), f"{label}: the base valuation is multiplicative")
    return min(rates)


def newton_root_valuations(coeffs, p):
    """Valuations of the roots, from the Newton polygon; coeffs maps degree to a nonzero rational."""
    pts = sorted((deg, Fraction(vp(c, p))) for deg, c in coeffs.items())
    out, i = [], 0
    while i < len(pts) - 1:
        best = None
        for j in range(i + 1, len(pts)):
            slope = (pts[j][1] - pts[i][1]) / (pts[j][0] - pts[i][0])
            if best is None or slope <= best[0]:
                best = (slope, j)
        out += [-best[0]] * (pts[best[1]][0] - pts[i][0])
        i = best[1]
    return out


def stage_p03():
    res = {}
    x, y = sp.symbols("x y")

    # 10.2-10.3 Identities on E0: y^2 = x^3 - 2x, delta x = 2y, delta y = 3x^2 - 2.
    def delta(expr):
        return sp.diff(expr, x) * 2 * y + sp.diff(expr, y) * (3 * x ** 2 - 2)

    def on_e0(expr):
        return sp.rem(sp.expand(sp.numer(sp.together(expr))), y ** 2 - x ** 3 + 2 * x, y) == 0
    t = -x / y
    require(on_e0(delta(t) / t + (x ** 2 + 2) / y), "delta t / t = -(x^2+2)/y")
    require(on_e0(delta(x ** 2 + 2) / (x ** 2 + 2) - 4 * x * y / (x ** 2 + 2)), "delta f / f = 4xy/(x^2+2)")
    q = (x ** 2 + 2) / (x ** 2 - 2)
    require(on_e0(delta(t) - q) and on_e0(q ** 2 - 1 - 8 * t ** 4), "q = delta t and q^2 = 1 + 8 t^4")

    # Universal sufficiency: grid-exhaustive two-witness bound.
    best, where = e0_upper(("t", "f", "y"))
    require(best == Fraction(5, 4) and where == [(Fraction(1, 2), Fraction(5, 2), Fraction(2), Fraction(5, 2))],
            "E0: sup min rate is 5/4, at the single valuation type nu(x) = 1/2, nu(x^2+2) = 5/2, nu(x^2-2) = 2")
    without_f, _ = e0_upper(("t", "y"))
    require(without_f == Fraction(7, 4), "negative control: without the witness x^2 + 2 the bound rises to 7/4")
    res["E0_sup_min_rate"] = fr(best)

    # Sharp lower valuation in the x-presentation: Gauss nu(x) = 1/2, key polynomial x^2 + 2 of value 5/2, nu(y) = 5/4.
    psi = [Fraction(2), Fraction(0), Fraction(1)]
    e0 = CurveValuation(2, [0, -2, 0, 1], Fraction(1, 2), Fraction(5, 4), psi, Fraction(5, 2))
    require(e0.nu0([-2, 0, 1]) == 2 and e0.nu0([0, -2, 0, 1]) == Fraction(5, 2) == 2 * e0.wy, "E0: nu(x^2-2) = 2 and nu(y^2) = 5/2")
    basis = []
    for i in range(0, 11):
        for a_deg in (0, 1):
            elem = pmul([Fraction(0)] * a_deg + [Fraction(1)], ppow(psi, i))
            basis += [(elem, []), ([], elem)]
    e0_min = lower_bound_check(e0, Fraction(5, 4), basis, 31, "E0")
    require(e0.rate([], [Fraction(1)]) == Fraction(5, 4) and e0.rate(psi, []) == Fraction(5, 4), "E0: y and x^2 + 2 attain 5/4")
    # Every exponent at once.  Exact identities for the derivation on the valuation basis x^a psi^i y^j,
    # divided by psi^(i-1), with i symbolic; then the valuations of the coefficients for i < 400.
    ii = sp.symbols("i")
    ps, f0, f0p = x ** 2 + 2, x ** 3 - 2 * x, 3 * x ** 2 - 2
    for lhs_i, rhs_i in (
        (2 * (2 * ii * x), 4 * ii * x),                                                        # A = psi^i
        (2 * (ps + 2 * ii * x ** 2), (2 + 4 * ii) * ps - 8 * ii),                               # A = x psi^i
        (2 * f0 * (2 * ii * x) + f0p * ps, (4 * ii + 3) * ps ** 2 - (24 * ii + 8) * ps + 32 * ii),          # B = psi^i
        (2 * f0 * (ps + 2 * ii * x ** 2) + f0p * x * ps, x * ((5 + 4 * ii) * ps ** 2 - (16 + 24 * ii) * ps + 32 * ii)),   # B = x psi^i
    ):
        require(sp.expand(lhs_i - rhs_i) == 0, "E0: derivation identity on the valuation basis, symbolic exponent")

    def e0_basis_rates(i):
        half, w5, wy = Fraction(1, 2), Fraction(5, 2), Fraction(5, 4)
        v2 = lambda n: vp(n, 2)
        low = [v2(32 * i) + (i - 1) * w5] if i >= 1 else []
        out = [None if i == 0 else v2(4 * i) + half + (i - 1) * w5 + wy - i * w5]                                    # psi^i
        out.append(min([v2(2 + 4 * i) + i * w5] + ([v2(8 * i) + (i - 1) * w5] if i >= 1 else [])) + wy - half - i * w5)    # x psi^i
        out.append(min([v2(4 * i + 3) + (i + 1) * w5, v2(24 * i + 8) + i * w5] + low) - i * w5 - wy)                      # psi^i y
        out.append(min([v2(4 * i + 5) + (i + 1) * w5, v2(24 * i + 16) + i * w5] + low) - i * w5 - wy)                     # x psi^i y
        return out
    for i in range(0, 400):
        rates_i = e0_basis_rates(i)
        require(all(r is None or r >= Fraction(5, 4) for r in rates_i) and rates_i[2] == rates_i[3] == Fraction(5, 4),
                "E0: every basis element has rate at least 5/4, and psi^i y, x psi^i y have rate exactly 5/4")
        if i <= 10:
            pw = ppow(psi, i)
            direct = [e0.rate(pw, []), e0.rate(pmul([0, 1], pw), []), e0.rate([], pw), e0.rate([], pmul([0, 1], pw))]
            require(direct == rates_i, "E0: the closed-form rates agree with the direct computation")
    # In the response's normalisation nu_*(2) = 4: nu_*(t) = -3, nu_*(q) = 2, nu_*(1 + 8t^4) = 4.
    nu_t = e0.nu0([0, 1]) - e0.wy
    nu_q = e0.nu0(psi) - e0.nu0([-2, 0, 1])
    require((4 * nu_t, 4 * nu_q, 4 * 2 * nu_q) == (-3, 2, 4), "E0: the response's MacLane values")
    # Negative control: augmenting at x^2 - 2 instead (value 2) gives a valuation where y has rate 3/4.
    wrong = CurveValuation(2, [0, -2, 0, 1], Fraction(1, 2), Fraction(5, 4), [Fraction(-2), Fraction(0), Fraction(1)], Fraction(2))
    require(wrong.rate([], [Fraction(1)]) == Fraction(3, 4), "negative control: the neighbouring valuation is not extremal")
    res["E0_lower_bound"] = fr(e0_min)
    thresholds = {"base": [math.ceil(Fraction(5 * m, 4)) for m in range(1, 9)], "stable": [math.ceil(Fraction(3 * m, 4)) for m in range(1, 9)]}
    require(thresholds["base"][:4] == [2, 3, 4, 5] and thresholds["stable"][:4] == [1, 2, 3, 3], "E0 thresholds")
    table = [(k >= 0, k >= thresholds["stable"][0], k >= thresholds["base"][0]) for k in (0, 1, 2)]
    require(table == [(True, False, False), (True, True, False), (True, True, True)], "E0: the m = 1 lattice table")
    res["E0_thresholds_m1_to_8"] = thresholds

    # 10.4 and 11: good models through a 3-torsion point, y^2 = x^3 + A x.
    a, r, al, be, big_a, bx, by = sp.symbols("a r alpha beta A X Y")
    xx, yy = a ** 2 * bx + r, a ** 3 * by + al * a ** 2 * bx + be
    left = sp.expand(yy ** 2 - xx ** 3 - big_a * xx - a ** 6 * (by ** 2 - bx ** 3) - 2 * al * a ** 5 * bx * by - 2 * be * a ** 3 * by)
    rest = (al ** 2 - 3 * r) * a ** 4 * bx ** 2 + (2 * al * be - 3 * r ** 2 - big_a) * a ** 2 * bx + (be ** 2 - r ** 3 - big_a * r)
    require(sp.expand(left - rest) == 0, "the substitution leaves exactly the three stated relations")
    psi3 = 3 * r ** 4 + 6 * big_a * r ** 2 - big_a ** 2
    require(sp.expand((3 * r ** 2 + big_a) ** 2 - 12 * r * (r ** 3 + big_a * r) + psi3) == 0, "the relations force the 3-division polynomial")
    require(sp.expand(psi3.subs(big_a, -2) - (3 * (r ** 2 - 2) ** 2 - 16)) == 0, "E0: 3(r^2-2)^2 = 16")
    require(sp.expand(psi3.subs(big_a, -1) - (3 * (r ** 2 - 1) ** 2 - 4)) == 0, "E1: 3(r^2-1)^2 = 4")
    a1, a3 = sp.symbols("a1 a3")
    require(sp.expand(weier_invariants(a1, 0, a3, 0, 0)[2] - a3 ** 3 * (a1 ** 3 - 27 * a3)) == 0, "discriminant of Y^2 + a1 XY + a3 Y = X^3")
    good = {}
    for name, big, shift, v_scale, v_disc in (("E0", -2, 2, Fraction(3, 4), 9), ("E1", -1, 1, Fraction(1, 2), 6)):
        vr = newton_root_valuations({4: 3, 2: 6 * big, 0: -big * big}, 2)
        require(len(set(vr)) == 1, f"{name}: the four roots r have one valuation")
        v_r = vr[0]
        v_shift = Fraction(vp(Fraction(16 if big == -2 else 4, 3), 2), 2)     # nu(r^2 + A) from the squared identity
        v_beta = (v_r + v_shift) / 2
        v_alpha = (0 + v_r) / 2
        v_a1, v_a3 = 1 + v_alpha - v_scale, 1 + v_beta - 3 * v_scale
        require(v_a1 > 0 and v_a3 == 0, f"{name}: a1 is topologically nilpotent and a3 a unit, so the discriminant is a unit")
        require(v_disc - 12 * v_scale == 0, f"{name}: Delta' = Delta / u^12 is a unit")
        good[name] = {"v(r)": fr(v_r), "v(alpha)": fr(v_alpha), "v(beta)": fr(v_beta), "lambda": fr(v_scale)}
    require(good["E0"] == {"v(r)": "1/2", "v(alpha)": "1/4", "v(beta)": "5/4", "lambda": "3/4"}, "E0: stated valuations")
    require(good["E1"] == {"v(r)": "0", "v(alpha)": "0", "v(beta)": "1/2", "lambda": "1/2"}, "E1: stated valuations")
    require(weier_invariants(0, 0, 0, -1, 0) == (48, 0, 64) and weier_invariants(0, 0, 0, 0, 1) == (0, -864, -432), "E1 and E2 invariants")
    # E2: y^2 = x^3 + 1 with u^4 = 3, s^2 = -3.
    u, s = sp.symbols("u s")
    xx, yy = u ** 2 * bx - 1, u ** 3 * by + s * u ** 2 * bx
    left = sp.expand(yy ** 2 - xx ** 3 - 1 - u ** 6 * (by ** 2 - bx ** 3 - bx) - 2 * s * u ** 5 * bx * by)
    require(sp.expand(left - ((s ** 2 + 3) * u ** 4 * bx ** 2 + u ** 2 * (u ** 4 - 3) * bx)) == 0, "E2: Y^2 + (2s/u) XY = X^3 + X")
    b2 = -4 * u ** 2                                   # a1^2 = 4 s^2 / u^2 = -12 / u^2 = -4 u^2
    c4, c6, disc = b2 ** 2 - 48, -(b2 ** 3) + 72 * b2, b2 ** 2 - 64
    reduce_u = lambda e: sp.rem(sp.expand(e), u ** 4 - 3, u)
    require((reduce_u(c4), reduce_u(c6 + 96 * u ** 2), reduce_u(disc)) == (0, 0, -16), "E2: c4' = 0, c6' = -96 u^2, Delta' = -16")
    good["E2"] = {"lambda": "1/4"}
    res["good_models"] = good
    require([Fraction(d, 12) for d in (9, 6, 3)] == [Fraction(3, 4), Fraction(1, 2), Fraction(1, 4)], "lambda = v(Delta_min)/12")

    # New in this audit: the base threshold of E2 at 3 equals the stable one.
    best, where = e2_upper()
    require(best == Fraction(1, 4) and where == [(Fraction(1, 2), Fraction(0), Fraction(1))], "E2: sup min rate is 1/4, at the good-model valuation")
    e2 = CurveValuation(3, [0, 3, -3, 1], Fraction(1, 2), Fraction(3, 4))        # z = x + 1, f = z^3 - 3z^2 + 3z
    basis = []
    for i in range(0, 14):
        elem = [Fraction(0)] * i + [Fraction(1)]
        basis += [(elem, []), ([], elem)]
    e2_min = lower_bound_check(e2, Fraction(1, 4), basis, 32, "E2")
    zz = sp.symbols("z")
    fz = zz ** 3 - 3 * zz ** 2 + 3 * zz
    require(sp.expand(fz.subs(zz, x + 1) - (x ** 3 + 1)) == 0, "E2: f(z) = x^3 + 1 for z = x + 1")
    require(sp.expand(2 * fz * ii + sp.diff(fz, zz) * zz - zz * ((2 * ii + 3) * zz ** 2 - (6 * ii + 6) * zz + (6 * ii + 3))) == 0,
            "E2: delta(z^i y) = z^i ((2i+3) z^2 - (6i+6) z + (6i+3))")
    for i in range(0, 400):
        v3 = lambda n: vp(n, 3)
        rate_a = None if i == 0 else v3(2 * i) - Fraction(1, 2) + Fraction(3, 4)                # z^i
        rate_b = min(v3(2 * i + 3) + 1, v3(6 * i + 6) + Fraction(1, 2), v3(6 * i + 3)) - Fraction(3, 4)   # z^i y
        require((rate_a is None or rate_a >= Fraction(1, 4)) and rate_b == Fraction(1, 4), "E2: rates of z^i and z^i y for every i")
        if i <= 13:
            mono = [Fraction(0)] * i + [Fraction(1)]
            require([e2.rate(mono, []), e2.rate([], mono)] == [rate_a, rate_b], "E2: closed-form rates agree with the direct computation")
    res["E2_base_slope"] = fr(e2_min)
    res["E2_thresholds_m1_to_8"] = [math.ceil(Fraction(m, 4)) for m in range(1, 9)]
    # Two tame controls over Q_5: type III (y^2 = x^3 - 5x) and type I0* (y^2 = x^3 - 25x).
    res["tame_base_slopes"] = {}
    for name, k, f, w, wy in (("III", 1, [0, -5, 0, 1], Fraction(1, 2), Fraction(3, 4)), ("I0*", 2, [0, -25, 0, 1], Fraction(1), Fraction(3, 2))):
        best, where = tame_upper(k)
        require(best == Fraction(k, 4) and where == [(Fraction(k, 2), Fraction(k))], f"tame {name}: sup min rate is {k}/4")
        low = lower_bound_check(CurveValuation(5, f, w, wy), Fraction(k, 4), basis, 33 + k, f"tame {name}")
        require(low == Fraction(k, 4), f"tame {name}: lower bound")
        for i in range(0, 400):
            v5 = lambda n: vp(n, 5)
            rate_a = None if i == 0 else v5(2 * i) + Fraction(k, 4)                              # x^i
            rate_b = min(v5(2 * i + 3) + k, v5(2 * i + 1) + k) - Fraction(3 * k, 4)              # x^i y
            require((rate_a is None or rate_a >= Fraction(k, 4)) and rate_b == Fraction(k, 4), f"tame {name}: rates for every i")
        res["tame_base_slopes"][name] = fr(low)
    cc = sp.symbols("c")
    require(sp.expand(2 * (x ** 3 - cc * x) * ii + (3 * x ** 2 - cc) * x - x * ((2 * ii + 3) * x ** 2 - (2 * ii + 1) * cc)) == 0,
            "tame: delta(x^i y) = x^i ((2i+3) x^2 - (2i+1) c)")

    # 9. Tame Kodaira arithmetic: e d - 12 a = v_L(Delta_ss), lambda = a/e = d/12, Ogg f = d - (components) + 1 = 2.
    rows = {"II": (2, 6, 1, 1), "III": (3, 4, 1, 2), "IV": (4, 3, 1, 3), "I0*": (6, 2, 1, 5), "IV*": (8, 3, 2, 7), "III*": (9, 4, 3, 8), "II*": (10, 6, 5, 9)}
    mult = {"I0*": [2, 1, 1, 1, 1], "IV*": [3, 2, 2, 2, 1, 1, 1], "III*": [4, 3, 3, 2, 2, 2, 1, 1], "II*": [6, 5, 4, 4, 3, 3, 2, 2, 1]}
    for name, (d, e, a_exp, comps) in rows.items():
        require(e * d - 12 * a_exp == 0 and Fraction(a_exp, e) == Fraction(d, 12) and d - comps + 1 == 2, f"Kodaira row {name}")
        if name in mult:
            require(len(mult[name]) == comps, f"component count of {name}")
    for m_star in range(1, 8):
        require(2 * (m_star + 6) - 12 == 2 * m_star, "I_m^* becomes I_2m after a ramified quadratic extension")
    res["kodaira_rows"] = len(rows)
    # Conductor-shaped comparison (f2 + 2)/8 on the two dyadic curves, and the tame value it would predict.
    require(Fraction(8 + 2, 8) == Fraction(5, 4) and Fraction(5 + 2, 8) == Fraction(7, 8) and Fraction(2 + 2, 8) != Fraction(1, 4),
            "(f+2)/8 fits conductor exponents 8 and 5 and does not fit a tame type III fibre")
    require(Fraction(7, 8) > Fraction(1, 2) and math.ceil(Fraction(7 * 2, 8)) > math.ceil(Fraction(2, 2)), "pinned 7/8 on E1 exceeds the stable 1/2, first at m = 2")
    return res


# --------------------------------------------------------------------------
# Stage p05: genus-zero punctured lines and abc
# --------------------------------------------------------------------------
def gl01(n):
    """Gauss-Legendre nodes and weights on [0, 1]."""
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        dp = 1.0
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            step = p1 / dp
            x -= step
            if abs(step) < 1e-15:
                break
        xs.append(0.5 * (x + 1.0))
        ws.append(1.0 / ((1.0 - x * x) * dp * dp))
    return xs, ws


def planar_j(roots, m, rc, nth=48, ns=64, nsig=96):
    """int_C |R|^(2/m) / |Q|^(2(m-1)/m) d^2t for real simple roots of Q: Voronoi strips, polar coordinates at each root."""
    roots = sorted(float(r) for r in roots)
    p, e = 2.0 / m, 2.0 * (m - 1) / m
    rc = [complex(c) for c in rc][::-1]

    def integrand(t):
        acc = 0j
        for c in rc:
            acc = acc * t + c
        den = 1.0
        for r in roots:
            den *= abs(t - r)
        return abs(acc) ** p / den ** e
    ph, wph = gl01(nth)
    s, ws = gl01(ns)
    sg, wsg = gl01(nsig)
    sm = [v ** m for v in s]
    sw = [m * v ** (m - 1) * w for v, w in zip(s, ws)]
    total, inf = 0.0, math.inf
    for i, r in enumerate(roots):
        w_left = (r - roots[i - 1]) / 2 if i > 0 else inf
        w_right = (roots[i + 1] - r) / 2 if i + 1 < len(roots) else inf
        a0 = min(v for v in (w_left, w_right, 0.5) if v < inf)
        sig0 = a0 ** (-1.0 / m)
        for quad in range(4):
            lo, hi = quad * math.pi / 2, (quad + 1) * math.pi / 2
            end, sign = (hi, -1.0) if quad % 2 == 0 else (lo, 1.0)
            for phi, wphi in zip(ph, wph):
                th = end + sign * (math.pi / 2) * phi ** m
                wth = (math.pi / 2) * m * phi ** (m - 1) * wphi
                c = math.cos(th)
                width = w_right if c > 0 else w_left
                rmax = width / max(abs(c), 1e-300) if width < inf else inf
                a = min(rmax, a0)
                d = cmath.exp(1j * th)
                inner = 0.0
                for v, w in zip(sm, sw):
                    rho = a * v
                    inner += integrand(r + rho * d) * rho * a * w
                sigmin = min(rmax ** (-1.0 / m), sig0) if rmax < inf else 0.0
                span = sig0 - sigmin
                if span > 0:
                    for v, w in zip(sg, wsg):
                        sig = sigmin + span * v
                        rho = sig ** (-m)
                        inner += integrand(r + rho * d) * rho * m * sig ** (-m - 1) * span * w
                total += inner * wth
    return total


def lattice_need(c, k, roots, m, p):
    """m (sum_i min(k, nu(c - r_i)) - k): the Gauss-valuation requirement on the disc t = c + p^k u."""
    acc = 0
    for r in roots:
        acc += k if c == r else min(k, vp(Fraction(c) - r, p))
    return m * (acc - k)


def in_lattice(poly, roots, m, p, deg_max, centres):
    poly = ptrim(poly)
    if len(poly) - 1 > deg_max:
        return False
    for c in centres:
        shifted = pshift(poly, Fraction(c))
        for k in range(0, 5):
            val = min(vp(coef, p) + j * k for j, coef in enumerate(shifted) if coef)
            if val < lattice_need(c, k, roots, m, p):
                return False
    return True


def finite_radius_exponent(roots, m, p, z):
    """E with R_{p,m}(z) = p^E: upper bound from the discs through z, attained by an explicit lattice element."""
    z = Fraction(z)
    deg_max = (len(roots) + 1 - 2) * m                      # n = len(roots) + 1 punctures, the last at infinity
    centres = sorted(set(list(roots) + [r + p for r in roots] + [0]))
    if vp(z, p) < 0:
        low = deg_max * vp(z, p)                            # |P(z)| <= |z|^deg for integral P
    else:
        low = 0
        for c in centres:
            for k in range(0, 5):
                if vp(z - c, p) >= k if z != c else True:
                    low = max(low, lattice_need(c, k, roots, m, p))
    witness = None
    for expo in itertools.product(range(0, deg_max + 1), repeat=len(roots)):
        if sum(expo) > deg_max:
            continue
        base = [Fraction(1)]
        for r, e in zip(roots, expo):
            base = pmul(base, ppow([Fraction(-r), Fraction(1)], e))
        val_z = vp(peval(base, z), p) if peval(base, z) != 0 else None
        if val_z is None:
            continue
        j = low - val_z
        if 0 <= j <= m and in_lattice(pscale(Fraction(p) ** j, base), roots, m, p, deg_max, centres):
            witness = (expo, j)
            break
    require(witness is not None, "no lattice element attains the disc bound")
    qz = Fraction(1)
    for r in roots:
        qz *= z - r
    return -low + m * vp(qz, p), witness


def stage_p05():
    mp.mp.dps = 34
    res = {}
    # 1.2 Dimension table.
    dim = lambda n, m: max(0, n * (m - 1) - 2 * m + 1)
    require([[dim(n, m) for m in (1, 2, 3)] for n in (3, 4, 5)] == [[0, 0, 1], [0, 1, 3], [0, 2, 5]], "dimension table")

    # 3. Three punctures: A3 three ways (gamma, Schwarz-Christoffel triangle, polar series), then direct quadrature.
    third = mp.mpf(1) / 3
    a3 = mp.pi * mp.gamma(third) ** 3 / mp.gamma(2 * third) ** 3
    require(mp.mpf("24.32588479218808392253890906116") < a3 < mp.mpf("24.32588479218808392253890906117"), "enclosure of A3")
    require(abs(mp.sqrt(3) / 2 * mp.gamma(third) ** 4 / mp.gamma(2 * third) ** 2 - a3) < mp.mpf(10) ** -30, "triangle area form of A3")
    require(abs(1.5 * mp.log(a3) - mp.mpf("4.787311501785196013516041515")) < mp.mpf(10) ** -27, "(3/2) log A3")
    h3 = mp.log(120) - 1.5 * mp.log(a3)
    require(abs(h3 - mp.mpf("0.0001802409968499807")) < mp.mpf(10) ** -18 and h3 > 0, "H3(3/8)")
    require(math.gcd(3, 5) == 1 and 3 * 5 * 8 == 120 and sp.primefactors(120) == [2, 3, 5], "the triple 3 + 5 = 8")
    res["A3"] = float(a3)
    res["H3_at_3_over_8"] = float(h3)

    def beta_gamma(al, be):
        return mp.pi * mp.gamma(al) * mp.gamma(be) * mp.gamma(1 - al - be) / (mp.gamma(1 - al) * mp.gamma(1 - be) * mp.gamma(al + be))

    def beta_series(al, be):
        # polar coordinates: the angular mean of |1 - r e^(i theta)|^(2 be - 2) is 2F1(1-be, 1-be; 1; r^2)
        c = 1 - be
        g = 1 - al - be
        return mp.pi * (mp.hyp3f2(c, c, al, 1, al + 1, 1) / al + mp.hyp3f2(c, c, g, 1, g + 1, 1) / g)
    mp.mp.dps = 20
    require(abs(beta_series(third, third) - a3) < mp.mpf(10) ** -15, "A3 from the polar series, independent of the gamma formula")
    quarter, half = mp.mpf(1) / 4, mp.mpf(1) / 2
    require(abs(beta_series(quarter, half) - beta_gamma(quarter, half)) < mp.mpf(10) ** -15, "complex beta at (1/4, 1/2)")
    mp.mp.dps = 34
    # 4. All-m weights: the area constant and its specialisations.
    def area(al, be, ga):
        return mp.pi * mp.gamma(al) * mp.gamma(be) * mp.gamma(ga) / (mp.gamma(al + be) * mp.gamma(be + ga) * mp.gamma(ga + al))
    require(abs(area(third, third, third) - a3) < mp.mpf(10) ** -30, "A(1/3,1/3,1/3) = A3")
    for i, j, k in ((1, 1, 1), (2, 1, 1), (5, 2, 1), (7, 1, 1)):
        m = i + j + k
        al, be = mp.mpf(i) / m, mp.mpf(j) / m
        require(abs(area(al, be, 1 - al - be) - beta_gamma(al, be)) < mp.mpf(10) ** -28, "weighted monomial area is the complex beta value")
    delta = mp.mpf(1) / 8
    a_delta = mp.pi * mp.gamma(1 - 2 * delta) * mp.gamma(delta) ** 2 / (mp.gamma(2 * delta) * mp.gamma(1 - delta) ** 2)
    require(abs(a_delta - area(1 - 2 * delta, delta, delta)) < mp.mpf(10) ** -28, "A_delta")
    # 5.2 fixed m = 3 against the disc height on 1 + N = N + 1.
    gaps = []
    for big_n in (2, 17, 128, 10 ** 6):
        gap = mp.log(big_n + 1) - (mp.log(big_n) + mp.log(big_n + 1)) / 3 + mp.log(a3) / 2
        require(abs(gap - (2 * mp.log(big_n + 1) / 3 - mp.log(big_n) / 3 + mp.log(a3) / 2)) < mp.mpf(10) ** -28, "gap identity")
        gaps.append(gap)
    require(all(gaps[i] < gaps[i + 1] for i in range(3)) and gaps[3] - mp.log(10 ** 6) / 3 < 2, "the gap grows like (1/3) log N")
    # 5.3 slope bookkeeping, eta <= eps/4 and delta <= eps/8.
    for num in range(1, 41):
        eps = Fraction(num, 40)
        require((1 + eps / 4) / (1 - eps / 4) <= 1 + eps, "(1 + eps/4)/(1 - eps/4) <= 1 + eps on (0, 1]")
    require((1 + Fraction(5, 2) / 4) / (1 - Fraction(5, 2) / 4) > 1 + Fraction(5, 2), "negative control: the same step fails at eps = 5/2")
    # 6. Submean estimate: H_m/m <= log max(a,b) + log 2 - (1/2) log pi <= log c + log(2/sqrt(pi)); exact H3 respects it.
    for a, b in ((3, 5), (1, 8), (5, 27), (1, 1), (1, 80)):
        c = a + b
        exact = (mp.log(a * b * c) - 1.5 * mp.log(a3)) / 3
        sub = mp.log(a) + mp.log(b) - mp.log(c) + mp.log(mp.mpf(2 * c) / min(a, b)) - mp.log(mp.pi) / 2
        require(abs(sub - (mp.log(max(a, b)) + mp.log(2) - mp.log(mp.pi) / 2)) < mp.mpf(10) ** -28, "submean bookkeeping")
        require(exact <= mp.log(c) - mp.log(mp.pi) / 2 <= sub + mp.log(2) and sub <= mp.log(c) + mp.log(2 / mp.sqrt(mp.pi)), "submean bound")

    # 8. Explicit examples: finite radii from the Gauss criterion.
    radii = {}
    for label, roots in (("n=4", [0, 1, -1]), ("n=5", [0, 1, -1, 2])):
        for z, expect in ((Fraction(1, 2), {2: -1, 3: 1}), (Fraction(3), {2: 2, 3: 1})):
            for m in (1, 2, 3):
                for p in (2, 3):
                    expo, _ = finite_radius_exponent(roots, m, p, z)
                    require(expo == expect[p] * m, f"finite radius {label}, z = {z}, m = {m}, p = {p}")
            radii[f"{label},z={fr(z)}"] = {"R2": f"2^({expect[2]}m)", "R3": f"3^({expect[3]}m)"}
        for z in (Fraction(1, 2), Fraction(3)):
            qz = Fraction(1)
            for r in roots:
                qz *= z - r
            require(set(sp.primefactors(qz.numerator * qz.denominator)) <= {2, 3} and set(sp.primefactors(z.numerator * z.denominator)) <= {2, 3},
                    "only 2 and 3 are bad")
    res["finite_radii"] = radii
    # Negative control for the lattice test: t^(2m) is not in the n = 4 lattice at 2 (cluster -1, 1).
    require(not in_lattice(ppow([0, 1], 2), [0, 1, -1], 1, 2, 2, [0, 1, -1]) and in_lattice([-1, 0, 1], [0, 1, -1], 1, 2, 2, [0, 1, -1]),
            "t^2 fails and t^2 - 1 passes the Gauss criterion at 2")

    # 8.2-8.3 Closed forms: complex beta after s = t^2, and the elliptic-period area 8 K K' / (e1 - e3).
    j42 = mp.gamma(quarter) ** 4 / (4 * mp.pi)
    require(mp.mpf("13.75037163604074565498019155962") < j42 < mp.mpf("13.75037163604074565498019155963"), "enclosure of J_{4,2}")
    require(abs(beta_gamma(quarter, half) / 2 - j42) < mp.mpf(10) ** -30, "J_{4,2} from the complex beta formula")
    require(abs(8 * mp.ellipk(half) ** 2 / 2 - j42) < mp.mpf(10) ** -30, "J_{4,2} from the periods of y^2 = t^3 - t")
    j52 = mp.mpf(16) / 9 * mp.ellipk(mp.mpf(1) / 9) * mp.ellipk(mp.mpf(8) / 9)
    require(mp.mpf("7.270694035862877761124986668501") < j52 < mp.mpf("7.270694035862877761124986668502"), "enclosure of J_{5,2,1/2}")
    require(abs(8 * mp.ellipk(mp.mpf(1) / 9) * mp.ellipk(mp.mpf(8) / 9) / (mp.mpf(9) / 4) / 2 - j52) < mp.mpf(10) ** -30,
            "J_{5,2,1/2}: e1 - e3 = 9/4, k^2 = 1/9, halved by s = u^2")
    h42, h52 = mp.log(6 / j42), mp.log(4 / j52)
    require(abs(h42 - mp.mpf("-0.8293063825949640356920728082")) < mp.mpf(10) ** -27, "H_{4,2}")
    require(abs(h52 - mp.mpf("-0.5975573915997692359007892322")) < mp.mpf(10) ** -27, "H_{5,2,1/2}")
    q4 = lambda z: z * (z - 1) * (z + 1)
    q5 = lambda z: z * (z - 1) * (z + 1) * (z - 2)
    require(Fraction(3, 2) ** 2 / abs(q4(Fraction(1, 2))) == 6 == Fraction(12) ** 2 / abs(q4(Fraction(3))), "e^H = 6/J for both z, n = 4, m = 2")
    require(Fraction(3, 2) ** 2 / abs(q5(Fraction(1, 2))) == 4, "e^H = 4/J for n = 5, m = 2, z = 1/2")
    res["J42"], res["J52"] = float(j42), float(j52)

    # Direct planar quadrature, independent of every closed form above.
    quad = {"A3": planar_j([0, 1], 3, [1.0]), "J42": planar_j([-1, 0, 1], 2, [1.0]), "J52": planar_j([-1, 0, 1, 2], 2, [1.0])}
    require(abs(quad["A3"] - float(a3)) < 1e-9 and abs(quad["J42"] - float(j42)) < 1e-9 and abs(quad["J52"] - float(j52)) < 1e-9,
            "planar quadrature reproduces A3, J_{4,2}, J_{5,2,1/2}")
    require(abs(planar_j([-1, 0, 1], 2, [1.0, 0.1]) - float(j42)) > 1e-3, "negative control: a different numerator changes the integral")
    # 8.4 Table: the response's J_min, this audit's independent minima (recorded from a separate
    # multi-start search), and the value at the response's printed minimiser recomputed here.
    table = [
        ("n=4,m=3,z=1/2", [-1, 0, 1], 3, Fraction(1, 2), Fraction(3, 2), 12.885256, 0.02162024, -0.2186906, 12.885247897, [0.656020, 0.677021, 0.0218774]),
        ("n=4,m=3,z=3", [-1, 0, 1], 3, Fraction(3), Fraction(12), 3.22131219, 0.1729620, -0.2186904, 3.221311903, [0.0000539, 0.0791824, 0.0847110]),
        ("n=5,m=2,z=3", [-1, 0, 1, 2], 2, Fraction(3), Fraction(12), 3.116712, 0.3208510, 0.3274904, 3.116712825, [0.0334423, 0.3221859]),
        ("n=5,m=3,z=1/2", [-1, 0, 1, 2], 3, Fraction(1, 2), Fraction(3, 2), 7.0418430, 0.05351438, -0.1868938, 7.041842951, [0.889547, 0.441812, -0.441812]),
        ("n=5,m=3,z=3", [-1, 0, 1, 2], 3, Fraction(3), Fraction(12), 0.796746325, 1.406112, 0.4798136, 0.796746360, [0.0, -0.00396654, -0.0113986, 0.00474247, 0.0121783]),
    ]
    res["table_8_4"] = {}
    for name, roots, m, z, fin, j_claim, jpow_claim, hm_claim, j_audit, printed in table:
        qz = 1.0
        for r in roots:
            qz *= float(z) - r
        require(abs(j_claim ** (-m / 2) / jpow_claim - 1) < 2e-6, f"{name}: J^(-m/2) column")
        hm = math.log(float(fin)) - (m - 1) / m * math.log(abs(qz)) - 0.5 * math.log(j_claim)
        require(abs(hm - hm_claim) < 2e-7, f"{name}: H/m column")
        require(abs(j_audit / j_claim - 1) < 1e-6, f"{name}: independent minimum agrees to one part in a million")
        deg_r = (len(roots) + 1) * (m - 1) - 2 * m
        rz = sum(c * float(z) ** k for k, c in enumerate(printed))
        base = [c / rz for c in printed] + [0.0] * (deg_r + 1 - len(printed))
        j_here = planar_j(roots, m, base)
        require(abs(j_here / j_claim - 1) < 1e-6 and j_here >= j_audit * (1 - 1e-6), f"{name}: value at the printed minimiser")
        # Local test at the printed extremiser: each move R -> R +- h (t - z) t^k keeps R(z) = 1 and must raise J.
        step = 2e-5 if m == 2 else 3e-3
        rises = []
        for k in range(deg_r):
            for sign in (1.0, -1.0):
                moved = list(base)
                moved[k] -= float(z) * sign * step
                moved[k + 1] += sign * step
                rises.append(planar_j(roots, m, moved) - j_here)
        entry = {"J_claim": j_claim, "J_independent": j_audit, "J_at_printed_R": j_here, "H_over_m": hm}
        if m == 2:
            # |R| is convex in R and the quadrature weights are positive, so the discrete functional is convex on the
            # line R(z) = 1 (one real parameter; conjugation symmetry and convexity make real coefficients enough).
            # A convex f with f(c - h) > f(c) < f(c + h) has its minimum in [f(c) - max rise, f(c)].
            require(min(rises) > 0 and max(rises) < 1e-7 * j_here, f"{name}: convexity bracket for the global minimum")
            entry["global_minimum_bracket_width"] = max(rises)
        else:
            require(min(rises) > 1e-6 * j_here, f"{name}: every coordinate move raises J")
        res["table_8_4"][name] = entry
    # Moebius t -> (1+t)/(1-t): J_min(1/2) = 4 J_min(3) exactly for n = 4, m = 3, so the two heights agree.
    ratio_cubed = (Fraction(8) ** 3 * (abs(q4(Fraction(1, 2))) / abs(q4(Fraction(3)))) ** 2) ** (-2)
    require(ratio_cubed == 4 ** 3, "J_min(1/2) / J_min(3) = 4")
    require(abs(12.885247897 / 3.221311903 - 4) < 1e-7 and abs(12.885256 / 3.22131219 - 4) < 5e-6, "the ratio 4 in both sets of numbers")
    hm_half = math.log(1.5) - 2 / 3 * math.log(3 / 8) - 0.5 * math.log(12.885247897)
    hm_three = math.log(12.0) - 2 / 3 * math.log(24.0) - 0.5 * math.log(3.221311903)
    require(abs(hm_half - hm_three) < 1e-7, "equal global heights at z = 1/2 and z = 3")

    # 9. DiscMordell gives abc with K = e^(G(s)); the literal constant is tower 3 (12n+90) = 2^2^2^(12n+90).
    tower = lambda hgt, top: top if hgt == 0 else 2 ** tower(hgt - 1, top)
    require(tower(3, 0) == 2 ** 2 and tower(3, 1) == 2 ** 2 ** 2 and tower(2, 3) == 2 ** 2 ** 3, "tower")
    require(ack_table(4, 0) == 13 and ack_table(4, 1) == 2 ** 2 ** 2 ** 2 - 3 and ack_table(4, 2) == 2 ** 65536 - 3, "ack(4, n) = 2^^(n+3) - 3")
    # log2 log2 log2 of ack(4, n+5) + 3 is 2^^(n+5) >= 2^65536, against 12 n + 90 for the tower.
    for n in range(0, 2000):
        require(2 ** 65536 + n > 12 * n + 90, "2^^(n+5) > 12 n + 90")
    res["literal_abc_constant"] = "e^(ack 19 (s+5)) >= ack 4 (n+5) > tower 3 (12n+90) for every n"

    # 11. Rank-two reduction of the effective subspace statement.
    for a, b in ((3, 5), (1, 8), (5, 27), (32, 49), (1, 4374)):
        c = a + b
        u, v = Fraction(a, c), Fraction(b, c)
        places = [None] + sp.primefactors(a * b * c)
        lhs, norm_prod = Fraction(1), Fraction(1)
        for p in places:
            size = (lambda t: abs(t)) if p is None else (lambda t: Fraction(p) ** (-vp(t, p)))
            vals = sorted([size(u), size(v), size(u + v)])
            nrm = max(size(u), size(v))
            lhs *= vals[0] * vals[1] / nrm ** 2
            norm_prod *= nrm
        require(norm_prod == max(a, b) and lhs == Fraction(1, c * max(a, b) ** 2) <= Fraction(1, max(a, b) ** 3), "leftHandSide <= exp(-3 h)")
    require(4 ** 2 * (2 + 1) ** 2 == 144, "the normal has height at most 144")
    expo = lambda d: (16 * (2 + 3 + 1)) ** (3 * 2 + 70) * ((d + 1) ** 7 * 1 ** 6 * ((d + 1).bit_length() - 1 + 1) ** 7)
    require(expo(1) == 96 ** 76 * 2 ** 14 and expo(3) == 96 ** 76 * 4 ** 7 * 3 ** 7, "exponent of singleBound 2 3 d 0")
    res["singleBound_exponent_d1"] = "96^76 * 2^14"
    return res


# --------------------------------------------------------------------------
# Stage p07: function-field Milnor-Wood and BMY
# --------------------------------------------------------------------------
def rho(g, s):
    s = Fraction(s)
    if 3 * s <= g - 1:
        return 3 * s
    return Fraction(2 * g - 2) - Fraction((g - 1) ** 2) / (3 * s)


def big_j(g, s, u):
    return (2 * g - 2) * (1 - Fraction(u)) + 3 * Fraction(s) * Fraction(u) ** 2


def stage_p07():
    res = {}
    # 8. rho is the minimum of J over 0 < u <= 1.
    for g in range(2, 8):
        for num in range(1, 60):
            s = Fraction(num, 12)
            star = min(Fraction(1), Fraction(g - 1) / (3 * s))
            require(big_j(g, s, star) == rho(g, s), "rho = J at the constrained minimiser")
            require(all(big_j(g, s, Fraction(k, 40)) >= rho(g, s) for k in range(1, 41)), "J >= rho on (0, 1]")
            require(rho(g, s) <= min(2 * g - 2, 3 * s), "rho <= min(2g-2, 3s)")

    # 12. Generic (2, g+1) pencils: classes H1, H2, E_i on the blow-up of P^1 x P^1.
    def pencil(g):
        nb = 4 * (g + 1)                                           # base points
        # intersection form: H1.H2 = 1, E_i^2 = -1; vectors (h1, h2, e) with all E_i given the same coefficient e
        dot = lambda a, b: a[0] * b[1] + a[1] * b[0] - nb * a[2] * b[2]
        fib = (2, g + 1, -1)
        kx = (-2, -2, 1)
        omega = tuple(k + 2 * f for k, f in zip(kx, fib))          # K_X - f^* K_B
        require(dot(fib, fib) == 0 and dot(kx, kx) == 8 - nb, "F^2 = 0 and K_X^2")
        require(omega == tuple(f + h for f, h in zip(fib, (0, g - 1, 0))), "omega = F + pi^* O(0, g-1)")
        w2 = dot(omega, omega)
        nodes = (4 + nb) - 2 * (2 - 2 * g)
        require(w2 == 4 * (g - 1) == dot(kx, kx) + 8 * (g - 1) and nodes == 8 * g + 4 and 12 * g == w2 + nodes, "omega^2, node count, Noether")
        require(Fraction(4 * (g - 1), g) * g == w2, "the pencils attain the slope inequality")
        return nodes, w2, dot, fib, omega
    cap_a = lambda g: 2 * g - 2
    cap_h = -2
    table = {}
    for g, expect in ((2, (20, 4, Fraction(1, 3), Fraction(5, 3), Fraction(88, 3), Fraction(76, 3), 180, 160, Fraction(440, 3), Fraction(380, 3), 36)),
                      (3, (28, 8, Fraction(2, 3), Fraction(8, 3), Fraction(200, 3), Fraction(176, 3), 364, 336, Fraction(700, 3), Fraction(616, 3), 76))):
        nodes, w2, _, _, _ = pencil(g)
        u_star = min(Fraction(1), Fraction(g - 1, 3))
        r_rho = cap_a(g) * cap_h + nodes * rho(g, 1)
        coarse = (4 * g + 2) * (cap_h + nodes)
        refined = (4 * g + 2) * cap_h + nodes * Fraction(2 * g + 1, g - 1) * rho(g, 1)
        crude = cap_a(g) * cap_h + nodes * min(cap_a(g), 3)
        got = (nodes, w2, u_star, rho(g, 1), r_rho, r_rho - w2, coarse, coarse - nodes, refined, refined - nodes, crude)
        require(got == expect, f"pencil table g = {g}")
        require(nodes * (1 - u_star) == {2: Fraction(40, 3), 3: Fraction(28, 3)}[g], "nef boundary sums")
        require(refined == Fraction(2 * g + 1, g - 1) * r_rho, "the refined bound is (2g+1)/(g-1) times R_rho")
        table[g] = {"N": nodes, "omega2": w2, "R_rho": fr(r_rho), "coarse": coarse, "refined": fr(refined)}
    res["pencils"] = table
    # Marked slacks.
    for g, nodes in ((2, 20), (3, 28)):
        require((cap_h + nodes, cap_h + nodes - 1) == {2: (18, 17), 3: (26, 25)}[g], "exceptional section")
        require((cap_h + nodes + 2, nodes - 1, cap_h + nodes + 1) == {2: (20, 19, 19), 3: (28, 27, 27)}[g], "degree-two multisection")

    # 13. Ramified double cover branched at two nodal values.
    ram = {}
    for g, expect in ((2, (36, 2, 38, 40, 37, 8, Fraction(176, 3), Fraction(152, 3), 360, 320, Fraction(880, 3), Fraction(760, 3))),
                      (3, (52, 2, 54, 56, 53, 16, Fraction(401, 3), Fraction(353, 3), 728, 672, Fraction(2807, 6), Fraction(2471, 6)))):
        nodes, w2, _, _, _ = pencil(g)
        ordinary, thick = 2 * (nodes - 2), 2
        r_new, delta_new = ordinary + thick, ordinary + 2 * thick
        sum_s = ordinary + Fraction(thick, 2)
        rhs = cap_a(g) * cap_h + ordinary * rho(g, 1) + thick * rho(g, Fraction(1, 2))
        coarse = (4 * g + 2) * (cap_h + r_new)
        refined = Fraction(2 * g + 1, g - 1) * rhs
        got = (ordinary, thick, r_new, delta_new, sum_s, 2 * w2, rhs, rhs - 2 * w2, coarse, coarse - delta_new, refined, refined - delta_new)
        require(got == expect, f"ramified table g = {g}")
        require(delta_new == 2 * nodes and sum_s == 2 * nodes - 3, "delta doubles while the reciprocal sum is 2N - 3")
        u1, u2 = min(Fraction(1), Fraction(g - 1, 3)), min(Fraction(1), Fraction(2 * (g - 1), 3))
        require(ordinary * (1 - u1) + thick * (1 - u2) == {2: Fraction(74, 3), 3: Fraction(52, 3)}[g], "ramified nef sums")
        ram[g] = {"rhs": fr(rhs), "refined": fr(refined)}
    res["ramified"] = ram

    # 8. The (2,5) pencil: g = 4, 36 nodal fibres with s = 1, u* = 1.
    g = 4
    nodes, w2, dot, fib, omega = pencil(g)
    require(nodes == 36 and w2 == 12 and min(Fraction(1), Fraction(g - 1, 3)) == 1, "(2,5) pencil: 36 nodes, omega^2 = 12, u* = 1")
    k_plus = lambda sigma: tuple(o + (Fraction(sigma) - 2) * f for o, f in zip(omega, fib))   # K_X + D_u, sigma = sum (1 - u_i)
    h2 = (0, 1, 0)
    for sigma in (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(7, 2)):
        kd = k_plus(sigma)
        require(dot(kd, h2) == 2 * (sigma - 1), "(K_X + D_u) . (moving ruling) = 2 (sigma - 1)")
        require(dot(kd, kd) == 4 * (g - 1) * (sigma - 1) == w2 + 2 * cap_a(g) * cap_h + 2 * cap_a(g) * sigma, "(K_X + D_u)^2")
        require(kd == tuple((sigma - 1) * f + hh for f, hh in zip(fib, (0, g - 1, 0))), "K_X + D_u = (sigma - 1) F + pi^* O(0, g-1)")
    require(dot(k_plus(0), h2) < 0 and dot(k_plus(Fraction(1, 2)), h2) < 0 and dot(k_plus(1), h2) == 0, "nef exactly from sigma = 1 on")
    require(Fraction(dot(fib, (0, 0, 1)), 4 * (g + 1)) == 1, "each exceptional curve meets the fibre once")

    def symmetric_bound(g, nodes, sigma):
        u = 1 - Fraction(sigma) / nodes
        return cap_a(g) * cap_h + nodes * big_j(g, 1, u), u, big_j(g, 1, u)
    claimed = symmetric_bound(4, 36, 2)
    require(claimed == (Fraction(289, 3), Fraction(17, 18), Fraction(325, 108)), "the response's coupled optimum 289/3 at u = 17/18")
    exact = symmetric_bound(4, 36, 1)
    require(exact == (Fraction(1153, 12), Fraction(35, 36), Fraction(1297, 432)), "exact admissible region: 1153/12 at u = 35/36")
    rho_sum = cap_a(4) * cap_h + 36 * rho(4, 1)
    require(rho_sum == 96 and w2 < rho_sum < exact[0] < claimed[0], "12 < 96 < 1153/12 < 289/3")
    # On every generic (2, g+1) pencil with g >= 4 the independent minimisers are inadmissible and the
    # exact-region bound exceeds the rho-sum by 2g - 8 + 3/N.
    for gg in range(4, 12):
        n_g = 8 * gg + 4
        require(min(Fraction(1), Fraction(gg - 1, 3)) == 1, "u* = 1 for g >= 4")
        diff = symmetric_bound(gg, n_g, 1)[0] - (cap_a(gg) * cap_h + n_g * rho(gg, 1))
        require(diff == 2 * gg - 8 + Fraction(3, n_g) > 0, "exact-region bound minus the rho-sum")
    for gg in (2, 3):
        n_g = 8 * gg + 4
        require(n_g * (1 - min(Fraction(1), Fraction(gg - 1, 3))) >= 1, "for g = 2, 3 the independent minimisers are admissible")
    res["pencil_2_5"] = {"rho_sum": 96, "exact_region_bound": "1153/12", "response_bound": "289/3", "omega2": 12}

    # 9-10. Slope, Noether, Mumford, scale shift.
    gs = sp.symbols("g", positive=True)
    require(sp.simplify(12 * gs / (4 * (gs - 1)) - 1 - (2 * gs + 1) / (gs - 1)) == 0, "delta <= (2g+1)/(g-1) omega^2")
    require(sp.simplify((2 * gs + 1) / (gs - 1) * (2 * gs - 2) - (4 * gs + 2)) == 0, "(2g+1)/(g-1) (2g-2) = 4g+2")
    lam1, dl = sp.symbols("lambda1 delta")
    require(sp.expand((13 * lam1 - dl) - lam1 - (12 * lam1 - dl)) == 0, "lambda_2 - lambda_1 = omega^2 from Mumford and Noether")
    for gg in range(2, 9):
        n1, n2 = gg, 3 * gg - 3
        require(Fraction(n2 * 2, 2) - Fraction(n1 * 1, 2) == Fraction(5 * gg - 6, 2), "scale shift (5g-6)/2")
        require(n2 == (2 * 2 - 1) * (gg - 1), "rank of the m = 2 sections")
    # 11. C x C: the diagonal has self-intersection 2 - 2h, so its psi-degree equals H = 2h - 2.
    for hh in range(2, 7):
        require(-(2 - 2 * hh) == 2 * hh - 2, "diagonal section of C x C")
    # 9. delta against the reciprocal sum: one node of thickness N.
    for thick in (1, 2, 5, 40):
        require(Fraction(thick) / Fraction(1, thick) == thick ** 2, "delta / s = N^2 for a single thick node")
    return res


# --------------------------------------------------------------------------
# Stage p08: the log-orbifold source of rho
# --------------------------------------------------------------------------
def stage_p08():
    res = {}
    rng = random.Random(808)
    # 6. Minimisation, regularity.
    s, a = sp.symbols("s a", positive=True)
    second = 2 * a - a ** 2 / (3 * s)
    require(sp.simplify(second.subs(s, a / 3) - a) == 0 and sp.simplify((3 * s).subs(s, a / 3) - a) == 0, "rho is continuous at s = a/3")
    require(sp.simplify(sp.diff(second, s).subs(s, a / 3) - 3) == 0, "rho is C^1 at the breakpoint")
    require(sp.simplify(sp.diff(second, s, 2).subs(s, a / 3) + 18 / a) == 0, "the second derivative jumps from 0 to -18/a")
    require(sp.simplify(sp.diff(second, s) - a ** 2 / (3 * s ** 2)) == 0 and sp.simplify(sp.diff(second, s, 2) + 2 * a ** 2 / (3 * s ** 3)) == 0,
            "rho is increasing and concave on the second branch")
    for g in range(2, 7):
        for num in range(0, 50):
            sv = Fraction(num, 9)
            vals = [big_j(g, sv, Fraction(k, 60)) for k in range(0, 61)]
            require(min(vals) >= rho(g, sv) if sv > 0 else min(vals) == 0 == rho(g, sv), "rho is the minimum over 0 <= u <= 1")
            require(0 <= rho(g, sv) < 2 * g - 2, "0 <= rho < 2g - 2")
    # 7. Integer covers.
    for g in range(2, 6):
        for num in range(1, 40):
            sv = Fraction(num, 7)
            if 3 * sv > g - 1:
                for e in range(1, 12):
                    gap = big_j(g, sv, Fraction(1, e)) - rho(g, sv)
                    require(gap == 3 * sv * (Fraction(1, e) - Fraction(g - 1) / (3 * sv)) ** 2, "integer-cover gap formula")
                    require((gap == 0) == ((3 * sv / (g - 1)) == e), "the gap vanishes only when 3s/(g-1) is that integer")
    half = Fraction(1, 2)
    require(rho(2, half) == Fraction(4, 3) == big_j(2, half, Fraction(2, 3)), "rho_2(1/2) = 4/3 at u = 2/3")
    require([big_j(2, half, Fraction(1, e)) for e in (1, 2, 3)] == [Fraction(3, 2), Fraction(11, 8), Fraction(3, 2)], "J_e = 3/2, 11/8, 3/2")
    require(Fraction(4, 3) < Fraction(11, 8) < Fraction(3, 2), "4/3 < 11/8 < 3/2")
    for e in range(2, 60):
        require(big_j(2, half, Fraction(1, e)) - Fraction(11, 8) == Fraction((e - 2) * (5 * e - 6), 8 * e * e) >= 0, "e = 2 is the integer optimum")
    require(big_j(2, 1, Fraction(1, 3)) == Fraction(5, 3) == rho(2, 1), "second control J(2, 1, 1/3) = 5/3")
    res["integer_cover"] = {"rho": "4/3", "best_integer": "11/8"}
    # 8. Crepant base change.
    for _ in range(200):
        e, b = rng.randint(1, 9), rng.randint(1, 9)
        u = Fraction(rng.randint(1, 20), 20 * e)                      # e u <= 1
        d_down = 1 - u
        d_up = e * d_down - (e - 1)
        require(d_up == 1 - e * u and 0 <= d_up < 1, "upstairs coefficient 1 - e u")
        require(Fraction(1, e) * (e * u) ** 2 / (e * b) == u ** 2 / b, "the normalised local term is invariant")
        require(Fraction(1, e) * Fraction(1) / (e * b) == Fraction(1, e * e * b), "unmarked upstairs node: 1/(e^2 b)")
    # Hirzebruch-Hoefer on a cyclic quotient of order b: b^2 commuting pairs, each with fixed locus of Euler number 1.
    for b in range(1, 12):
        require(Fraction(b * b, b) == b and (Fraction(1, b) == b) == (b == 1), "the stringy number is b, the orbifold number 1/b")
    # 9. A chain of thicknesses m_1 + ... + m_r = M has reciprocal sum at least r^2/M >= 1/M.
    for big_m in range(1, 9):
        for r in range(1, big_m + 1):
            for comp in itertools.combinations(range(1, big_m), r - 1):
                parts = [b - a_ for a_, b in zip((0,) + comp, comp + (big_m,))]
                require(sum(Fraction(1, part) for part in parts) >= Fraction(r * r, big_m) >= Fraction(1, big_m), "chain replacement")
    # 12. tau <= min(2g-2, 3 nu); then B3 => B1 and B4 => B2 at the same (eps, A) for g >= 2, eps >= 0.
    for g in range(2, 7):
        for num in range(1, 80):
            sv = Fraction(num, 11)
            if 3 * sv > g - 1:
                require(3 * sv - rho(g, sv) == (3 * sv - (g - 1)) ** 2 / (3 * sv), "3s - rho on the second branch")
            require(rho(g, sv) <= min(2 * g - 2, 3 * sv), "rho <= min(2g-2, 3s)")
        require(Fraction(2 * g + 1, g - 1) * (2 * g - 2) == 4 * g + 2 and Fraction(12 * g, 4 * (g - 1)) - 1 == Fraction(2 * g + 1, g - 1), "slope coefficient")
    violations = {"B1": 0, "B2": 0}
    for _ in range(600):
        g = rng.randint(2, 6)
        eps = Fraction(rng.randint(0, 12), 8)
        big_delta = Fraction(rng.randint(0, 40), 3)
        big_a = Fraction(rng.randint(-5, 50))
        primes = []
        for _ in range(rng.randint(0, 5)):
            nu = rng.choice([0, 1, 2, 3, 5, None])                    # None stands for the value top
            cap = 2 * g - 2 if nu is None else min(2 * g - 2, 3 * nu)
            tau = Fraction(0) if cap == 0 else Fraction(rng.randint(0, 24), 24) * cap     # 0 <= tau <= min(2g-2, 3 nu)
            primes.append((nu, cap, tau, Fraction(rng.randint(1, 30), 4)))
        support = [pr for pr in primes if pr[0] != 0]
        b1 = (2 * g - 2 + eps) * big_delta + (1 + eps) * sum(cap * nl for _, cap, _, nl in primes) + big_a
        b2 = (4 * g + 2 + eps) * (big_delta + sum(nl for _, _, _, nl in support)) + big_a
        b3 = (2 * g - 2 + eps) * big_delta + sum((tau + eps) * nl for _, _, tau, nl in support) + big_a
        b4 = (4 * g + 2 + eps) * big_delta + sum((Fraction(2 * g + 1, g - 1) * tau + eps) * nl for _, _, tau, nl in support) + big_a
        violations["B1"] += b3 > b1
        violations["B2"] += b4 > b2
    require(violations == {"B1": 0, "B2": 0}, "B3 implies B1 and B4 implies B2 termwise")
    # Negative controls: a negative epsilon breaks B3 => B1, and tau above 2g - 2 breaks B4 => B2.
    g, eps, nl = 3, Fraction(-1, 2), Fraction(1)
    cap = min(2 * g - 2, 3 * 2)
    require((cap + eps) * nl > (1 + eps) * cap * nl, "negative control: eps < 0")
    require((Fraction(2 * g + 1, g - 1) * (2 * g - 1) + 1) * nl > (4 * g + 2 + 1) * nl, "negative control: tau > 2g - 2")
    res["B3_implies_B1_and_B4_implies_B2"] = "600 random instances, no violation"
    # 10. Scale shift for a = 2 and the discriminant transfer identity are bookkeeping; the shift is checked in p07.
    return res


# --------------------------------------------------------------------------
# Mutation table for --selftest: each edit of the stage code above must make the named stage fail
# --------------------------------------------------------------------------
MUTATIONS = [
    ("custody", "FOUR_S_LINES = [593, 594, 670, 671, 674, 677, 678]", "FOUR_S_LINES = [593, 594, 670, 671, 674, 677]"),
    ("custody", r'"\\frac{379}{3}"', r'"\\frac{380}{3}"'),
    ("p01", "cone == [120, 112, 1]", "cone == [120, 113, 1]"),
    ("p01", "Fraction(277, 1562500000000 ** 2)", "Fraction(277, 1562500000001 ** 2)"),
    ("p02", "deriv == Fraction(2, 3)", "deriv == Fraction(1, 2)"),
    ("p02", "Fraction(379, 3) > Fraction(256, 3)", "Fraction(380, 3) > Fraction(256, 3)"),
    ("p03", "Fraction(5, 4), psi, Fraction(5, 2))", "Fraction(5, 4), psi, Fraction(3))"),
    ("p03", "e2 = CurveValuation(3, [0, 3, -3, 1], Fraction(1, 2), Fraction(3, 4))", "e2 = CurveValuation(3, [0, 3, -3, 1], Fraction(1, 4), Fraction(3, 8))"),
    ("p05", "[[0, 0, 1], [0, 1, 3], [0, 2, 5]]", "[[0, 0, 1], [0, 1, 3], [0, 2, 6]]"),
    ("p05", 'mp.mpf("24.32588479218808392253890906116") < a3', 'mp.mpf("24.32588479218808392253890906117") < a3'),
    ("p07", "Fraction(1153, 12), Fraction(35, 36)", "Fraction(1154, 12), Fraction(35, 36)"),
    ("p07", "dot(kd, h2) == 2 * (sigma - 1)", "dot(kd, h2) == 2 * (sigma - 2)"),
    ("p08", "[Fraction(3, 2), Fraction(11, 8), Fraction(3, 2)]", "[Fraction(3, 2), Fraction(12, 8), Fraction(3, 2)]"),
    ("p08", "Fraction(rng.randint(0, 24), 24) * cap ", "Fraction(rng.randint(0, 24), 24) * cap * 3 "),
]


def mutation_selftest():
    """Apply each edit to a copy of the stage code in memory; the stage must then stop on a failed check."""
    source = Path(__file__).read_text(encoding="utf-8")
    cut = source.index("\nMUTATIONS = [")
    head, tail = source[:cut], source[cut:]
    signal.signal(signal.SIGALRM, _alarm)
    killed = 0
    for stage, old, new in MUTATIONS:
        require(head.count(old) == 1, f"mutation pattern for {stage} must occur exactly once: {old}")
        space = {"__name__": "mutant", "__file__": __file__}
        exec(compile(head.replace(old, new) + tail, __file__, "exec"), space)
        signal.alarm(15)
        try:
            dict(space["STAGES"])[stage]()
        except Exception as exc:
            require(type(exc).__name__ == "CheckFailure", f"mutation of {stage} raised {type(exc).__name__}, not a failed check")
            killed += 1
        finally:
            signal.alarm(0)
    require(killed == len(MUTATIONS), f"only {killed} of {len(MUTATIONS)} mutations were detected")
    return killed


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("custody", stage_custody),
    ("p01", stage_p01),
    ("p02", stage_p02),
    ("p03", stage_p03),
    ("p05", stage_p05),
    ("p07", stage_p07),
    ("p08", stage_p08),
]


def max_rss_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024 * 1024) if sys.platform == "darwin" else rss / 1024


def atomic_write_json(path, payload):
    path = Path(path)
    with tempfile.NamedTemporaryFile("w", dir=str(path.parent), prefix=".ckpt_", suffix=".json", delete=False) as fh:
        json.dump(payload, fh, indent=1, sort_keys=True)
        tmp = fh.name
    os.replace(tmp, path)


def stable(obj):
    """Round floats to ten significant digits so that the result digest does not depend on the last bits."""
    if isinstance(obj, float):
        return float(f"{obj:.10g}")
    if isinstance(obj, list):
        return [stable(v) for v in obj]
    if isinstance(obj, dict):
        return {k: stable(v) for k, v in obj.items()}
    return obj


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--archive", type=Path, default=None, help="source TAR; its SHA-256 is checked in stage custody")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()

    t_start = time.perf_counter()
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    ground = str(sp.polys.domains.GROUND_TYPES)
    CONFIG["archive"] = args.archive
    saved = {}
    if args.resume and args.checkpoint and args.checkpoint.exists():
        data = json.loads(args.checkpoint.read_text())
        if data.get("sha256_prefix") == sha[:16] and data.get("ground_types") == ground:
            saved = data.get("stages", {})
    selected = [s for s in STAGES if args.stage in ("all", s[0])]
    done, resumed = dict(saved), []
    signal.signal(signal.SIGALRM, _alarm)
    for name, fn in selected:
        if name in saved:
            resumed.append(name)
            if emit:
                print(f"[STAGE {name}] RESUMED | saved_time={saved[name]['time']:.3f}s", file=sys.stderr)
            continue
        t0 = time.perf_counter()
        signal.alarm(args.stage_timeout)
        try:
            result = fn()
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": stable(json.loads(json.dumps(result))), "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "ground_types": ground, "stages": done})
    runtime = time.perf_counter() - t_start
    results = {name: done[name]["result"] for name, _ in selected}
    digest = hashlib.sha256(json.dumps(results, sort_keys=True).encode()).hexdigest()
    summary = {
        "script": SCRIPT_NAME,
        "stage": args.stage,
        "ground_types": ground,
        "sha256": sha,
        "resumed": resumed,
        "results": results,
        "results_sha256": digest,
    }
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True))
        print(
            f"PASS: {SCRIPT_NAME} | stage={args.stage} | ground={ground} | sha256={sha[:16]} | "
            f"results={digest[:16]} | runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB"
        )
    return 0, summary


def selftest():
    names = [name for name, _ in STAGES]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "p07", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["p07"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"], "resumed results differ from computed results")
        # A checkpoint written by a different script version must be ignored.
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "p07", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s4["resumed"] == [], "a foreign checkpoint must not be reused")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    print(f"MUTATIONS_DETECTED {mutation_selftest()}/{len(MUTATIONS)}")
    return 0, {}


if __name__ == "__main__":
    try:
        code, _ = run()
    except CheckFailure as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    except TimeoutError as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    sys.exit(code)
