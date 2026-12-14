#!/usr/bin/env python3
"""Fable cross-family audit verifier for the Wave 13 5.6 Pro swarm, batch A (W13-P01 .. W13-P06).

Companion to attacks/wave-13/fable_audit_w13_p01_p06_swarm.md.
Standalone, exact where possible, resumable, well under 30 s in total.

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w13_p01_p06_check.py
    ... --stage p04 --checkpoint CKPT.json           (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume  (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory, then source
                        mutations, each of which must be caught by its stage)
    ... --archive SOURCE_TAR                         (also check the archive digest)

Stages
  custody   SHA-256 and size of the six audited responses, SHA-256 of their prompts, literal
            anchors of the audited claims, literal archive fragments the grades rest on, each
            when the file is present
  p01       ring-side R: the distortion constant 15/49 and its closed form 4r(1-r)/(1-2r)^2, the
            radius (2 - sqrt 2)/4 at which it reaches 1, c = log(256/pi)/2, the three-gap test
            algebra, the 2-adic coefficients of sqrt(1+z)
  p02       Tate's algorithm on labelled curves and on every model of both tables, exact MacLane
            lower valuations and sampled upper bounds for each exact family of the response, the
            fifteen potentially good strata at 3 against (d + Sw)/12, general I_n^* fibres at 3
            against 1/2 with the translated witnesses, the two imported dyadic cells, the rival
            conductor laws
  p03       11a1: Weierstrass recurrence, the scalar witnesses and the endpoint (378/2501)^(1/6);
            277.a at (0,0): the integer series of G to order 1100, the Schur-Cohn root exclusion,
            the contour bound, the jet identities, the injectivity radius, a planar quadrature
            of the mass
  p04       the chart at M = 54191/20000: exact low orders and free constants, a fixed-point
            head through order 280 at two precisions, the contour |s| = 41/40 with second-order
            enclosures and the mean Cauchy tail, the ceiling identity 165/32 and the 4-jet point,
            the period values
  p05       the sign class function, Hermite determinants, signed-jet surjectivity, Smith
            exponents of a packet, the determinant D_m, the numbers at X = 10^4
  p06       the Chebyshev section, a_p of 11a1 from the eta product and from point counts, the
            sums S_E, the oriented A5 readout for p <= 2000 with the 2-adic sign at p = 2, the
            factorisation at 41959

Evidence classes: exact (integer and rational arithmetic, symbolic identities), numerical (floating
point or fixed point with stated margins), derived (a consequence drawn in the report from checked
facts).  The lower valuation certificates of p02 are exact on a valuation basis; the upper bounds
are proved by hand in the report and only sampled here.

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

SCRIPT_NAME = "fable_audit_w13_p01_p06_check.py"
CONFIG = {"archive": None}


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


# --------------------------------------------------------------------------
# Exact helpers: valuations and polynomials (lists of Fractions, low degree first)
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


def fr(q):
    """JSON form of an exact rational."""
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def int_det(rows):
    """Determinant of a square integer matrix by fraction-free elimination."""
    m = [list(r) for r in rows]
    n, sign, prev = len(m), 1, 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if m[i][k] != 0), None)
            if swap is None:
                return 0
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


# --------------------------------------------------------------------------
# Stage custody
# --------------------------------------------------------------------------
ARCHIVE_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
OUT_DIR = "attacks/wave-13/private-response-archive"
PROMPT_DIR = "attacks/wave-13/private-prompt-archive"
LEAN_DIR = "statements_only/statements_only"
AUDITED = {
    "p01": ("prompt_w13_p01_response.md", 26546, 761, "acf06a4243cc633e801c6fb9c0b1922bb3455fc70e7e571081c1f4ba1d455e4d",
            "prompt_w13_p01_56pro_ring_side_r_and_seven_transfers.md", "2931b78ddc96b5119ee11ab0cf4585b616161ec09decaa35a2946c7fa2b5bc37"),
    "p02": ("prompt_w13_p02_response.md", 27504, 1131, "f81c664af190c4286c61c78b0345fe7adc3c9f02a1628ddc7b752268024eae62",
            "prompt_w13_p02_56pro_wild_kodaira_slope_and_valuation_certificates.md", "117a70c7a16ec2f4bcc0a6acc90a5db736ea465f22e7c3b8a8143e234893e9a5"),
    "p03": ("prompt_w13_p03_response.md", 20813, 835, "3f7ff3f6bb6735b2a5ee7045c8de84a26349d78e00dee8dbc728f0319bfd639f",
            "prompt_w13_p03_56pro_uniformising_11a1_and_pointed_genus_two.md", "21bc373175f842bfc68ee5b29a0ed5864aa012aa6db5faf09cab927a17a37051"),
    "p04": ("prompt_w13_p04_response.md", 18078, 821, "1917af58ca4d49427a66abdc9e6bab18652d33ac601cd792df9b9624e253d347",
            "prompt_w13_p04_56pro_lemniscatic_extremal_complex_disc.md", "f94f2449947a66a3a8d4e6ba9f557cee5fb980ff5b7cf267fe5c803d702f80aa"),
    "p05": ("prompt_w13_p05_response.md", 19600, 789, "5e986bf57c57245a0cc30a02fb9e81fc31aeb6aeac1a45fb2c6ff0176d5899b0",
            "prompt_w13_p05_56pro_symmetric_evaluation_two_prime_colength.md", "3b8e833fd3ade4b055667d564961085faf639ef1b86140fb3b6da68d475aad66"),
    "p06": ("prompt_w13_p06_response.md", 27939, 990, "0d1e57c155768577e7ad9f3e69829fd209b0653b3dc3fd58009a9a14612bc5fb",
            "prompt_w13_p06_56pro_capacitary_psi_degree_one_stepanov.md", "3d2502dd29c2002d513ff2f884539d56c9d5ad2aa37bc7ee3f6521e8be7998e5"),
}
# Literal anchors: each audited string below occurs verbatim in the response it is attributed to.
ANCHORS = {
    "p01": ["\\frac{15}{49}<1", "gaps = [1, 2, 3]", "min_derivative_pole = 5", "c = 2.200223779315081",
            "There is no remaining mathematical `OPEN` item", "F[t^{-4},t^{-5},t^{-6},t^{-7}]", "N_{24}+4s", "\\sqrt{1+z}"],
    "p02": ["\\alpha_3(E_1)=\\frac23", "\\alpha_3(E_2)=\\frac13", "\\frac{r+3}{6}", "w(\\Phi)=13/3", "\\frac{d+\\operatorname{Sw}}{12}",
            "W12-P04-report.md", "Ramification and residue degree do not alter the normalized slope", "\\(6,1,4\\)",
            "\\alpha_2(y^2=x^3+2u)=\\frac56"],
    "p03": ["\\frac{4372893949789}{500000000000}", "8\\alpha^3-14\\alpha^2+9\\alpha-1=0", "12.03446710836776", "\\frac{3318}{23375}",
            "(j\\ge532)", "0.908747151212", "q_5=\\frac{3\\mu^5}{4}", "0.729843399409409"],
    "p04": ["\\frac{54191}{20000}", "(  22295, -105802)", "\\frac{49998503029}{50000000000}", "\\frac{81646849}{100000000}",
            "\\frac{73+14\\sqrt3}{24}", "2.659769607383677", "b0952bf3b9c28b146c161dcf840864cc5483c3993349d652c3757fb8ba961568",
            "\\frac{12525261}{20000000}"],
    "p05": ["\\boxed{(2,1,2)}", "\\pm 2^{m^2}", "2^m m!\\,35^{\\binom m2}", "17598.972904", "355.534806",
            "\\left(\\frac32+o(1)\\right)m\\log m", "P_A(z)-P_B(z)=\\sqrt5\\,(z^2-z)"],
    "p06": ["-0.3857540496", "74.1488899005", "-53.7813884039", "(x+12190)(x+16862)(x+4302)^3", "0.7229926278581", "e^{-\\pi}",
            "2^{-1+1/k}", "x^5-x^4-18x^3-15x^2+13x+3"],
}
# Literal archive fragments the grades rest on, with the 1-based line each one starts on.
LEAN_FRAGMENTS = {
    "SharpMordellConjecture.lean": [
        (45, "Algebra.Smooth F A ∧ (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g"),
        (49, "∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),"),
        (60, "-(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h"),
        (88, "def IsPluriform (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧"),
        (92, "∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) → ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),"),
        (93, "O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m"),
        (97, "∫⁻ T : ℂ, ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ ∧ x φ = T}, ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1"),
        (101, "(∀ v, IsPluriform m A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (η v) σ) →"),
        (593, "(2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (MilnorWood.nestedBound 24 s + 4 * s)) ∧"),
        (594, "∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (MilnorWood.nestedBound 23 s + 4 * s)"),
        (638, "def Pair.DiscLe {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :="),
        (642, "∀ j I, 0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)"),
        (670, "HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →"),
        (671, "PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)"),
        (674, "CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)"),
        (677, "(2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧"),
        (678, "∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)"),
        (727, "def discHeight : PairFunction := fun _ _ _ P => sInf {h | P.DiscLe h}"),
        (729, "def DiscIsPsi : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsHeightOfPsi γ n discHeight"),
    ],
    "SzpiroConjecture.lean": [
        (52, "noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :="),
        (144, "| .typeIVStar => HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆"),
        (153, "f + κ.componentCount = W.Δ.valuation + 1}"),
    ],
    "ArtinHolomorphy.lean": [
        (40, "∀ z : ℂ, P z = LinearMap.det (1 - z • A)"),
    ],
    "ExtendedRiemannHypothesis.lean": [
        (12, "(∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)"),
    ],
}
FOUR_S_LINES = [593, 594, 670, 671, 674, 677, 678]


def stage_custody():
    root = Path(__file__).resolve().parents[2]
    res = {"responses": {}, "prompts": {}, "anchors": {}, "lean_fragments": {}}
    for key, (resp, size, nlines, resp_sha, prompt, prompt_sha) in AUDITED.items():
        path = root / OUT_DIR / resp
        if path.is_file():
            data = path.read_bytes()
            require(len(data) == size and hashlib.sha256(data).hexdigest() == resp_sha, f"response {key}: bytes differ from the audited ones")
            text = data.decode("utf-8")
            require(len(text.splitlines()) == nlines, f"response {key}: line count differs from the audited one")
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
# Stage p01: ring-side R and the seven "+ 4 s" rows
# --------------------------------------------------------------------------
def distortion(r):
    """P01's bound for sup |q' - 1| on |z| <= r, q = z (1 + a)/(1 + b), all coefficients of a, b of modulus <= 1."""
    r = Fraction(r)
    tail = r / (1 - r)                               # sup |a|, sup |b|
    dtail = 1 / (1 - r) ** 2 - 1                     # sup |(z (1 + a))' - 1|
    first = (dtail + tail) / (1 - tail)
    second = tail * (1 / (1 - r) ** 2) / (1 - tail) ** 2
    return tail, dtail, first, second, first + second


def stage_p01():
    res = {}
    # 1. The injectivity constant of section 6.1, term by term.
    tail, dtail, first, second, total = distortion(Fraction(1, 16))
    require(tail == Fraction(1, 15) and dtail == Fraction(31, 225), "tail and derivative tail at r = 1/16")
    require(first == Fraction(23, 105) and second == Fraction(64, 735), "the two summands of the distortion")
    require(total == Fraction(15, 49) and total < 1, "distortion 15/49 at r = 1/16")
    require(second == Fraction(1, 16) / (Fraction(15, 16) ** 3 * Fraction(14, 15) ** 2), "the printed form of the second summand")
    # Closed form found by the audit: the bound is 4 r (1 - r)/(1 - 2 r)^2, so it stays <= 1 up to (2 - sqrt 2)/4.
    for k in range(1, 40):
        r = Fraction(k, 100)
        require(distortion(r)[4] == 4 * r * (1 - r) / (1 - 2 * r) ** 2, "closed form of the distortion bound")
    rs = sp.Symbol("r", positive=True)
    closed = 4 * rs * (1 - rs) / (1 - 2 * rs) ** 2
    require(sp.simplify(closed.subs(rs, (2 - sp.sqrt(2)) / 4) - 1) == 0, "the bound equals 1 at (2 - sqrt 2)/4")
    r_star = (2 - math.sqrt(2)) / 4
    require(Fraction(1, 16) < Fraction(1464, 10000) < r_star < Fraction(1465, 10000), "location of (2 - sqrt 2)/4")
    require(distortion(Fraction(1464, 10000))[4] < 1 < distortion(Fraction(1465, 10000))[4], "the bound crosses 1 between 0.1464 and 0.1465")
    # P03's coarser bound 2r/(1-2r) + 2r/((1-r)(1-2r)^2) dominates it and reaches 1 at the root of 8r^3 - 14r^2 + 9r - 1.
    for k in range(1, 40):
        r = Fraction(k, 100)
        coarse = 2 * r / (1 - 2 * r) + 2 * r / ((1 - r) * (1 - 2 * r) ** 2)
        require(coarse > distortion(r)[4], "P03's bound is coarser than P01's")
    # A direct numerical test of the inequality on random coefficient sequences.
    rng = random.Random(1301)
    worst = 0.0
    for _ in range(300):
        a = [cmath.exp(2j * math.pi * rng.random()) for _ in range(40)]
        b = [cmath.exp(2j * math.pi * rng.random()) for _ in range(40)]
        z = (1 / 16) * cmath.exp(2j * math.pi * rng.random())
        av = sum(c * z ** (n + 1) for n, c in enumerate(a))
        bv = sum(c * z ** (n + 1) for n, c in enumerate(b))
        ad = sum((n + 1) * c * z ** n for n, c in enumerate(a))
        bd = sum((n + 1) * c * z ** n for n, c in enumerate(b))
        qd = (1 + av) / (1 + bv) + z * (ad * (1 + bv) - (1 + av) * bd) / (1 + bv) ** 2
        worst = max(worst, abs(qd - 1))
    require(worst <= 15 / 49, "sampled |q' - 1| stays below 15/49")
    # The extremal choice a_n = 1, b_n = -1 at z = r attains the bound exactly.
    r = Fraction(1, 16)
    a_val, b_val = r / (1 - r), -r / (1 - r)
    a_der, b_der = 1 / (1 - r) ** 2, -1 / (1 - r) ** 2
    q_der = (1 + a_val) / (1 + b_val) + r * (a_der * (1 + b_val) - (1 + a_val) * b_der) / (1 + b_val) ** 2
    require(q_der - 1 == Fraction(15, 49), "the bound 15/49 is attained by a = z/(1-z), b = -z/(1-z) at z = 1/16")
    res["distortion"] = {"tail": fr(tail), "derivative_tail": fr(dtail), "total": fr(total), "sampled_max": worst,
                         "closed_form": "4r(1-r)/(1-2r)^2", "radius_where_bound_is_1": r_star}
    # 2. The constant c and its consequences.
    c = 0.5 * math.log(256 / math.pi)
    require(abs(c - 2.200223779315081) < 1e-14 and c < 4, "c = log(256/pi)/2 = 2.2002... < 4")
    c_alpha = -math.log(0.1386429114243880 * math.sqrt(math.pi))
    c_star = -math.log(r_star * math.sqrt(math.pi))
    require(abs(c_star - 0.5 * math.log(8 * (3 + 2 * math.sqrt(2)) / math.pi)) < 1e-13, "closed form of the constant at (2 - sqrt 2)/4")
    require(c_star < c_alpha < c and abs(c_star - 1.348729) < 1e-6 and abs(c_alpha - 1.403489) < 1e-6, "constants at the three radii")
    res["constants"] = {"c_radius_1_16": c, "c_radius_alpha_P03": c_alpha, "c_radius_2_minus_sqrt2_over_4": c_star}
    # 3. The test algebra F[t^-4, ..., t^-7].
    reach = {0}
    for _ in range(12):
        reach |= {a + g for a in reach for g in (4, 5, 6, 7) if a + g <= 60}
    gaps = [k for k in range(1, 40) if k not in reach]
    require(gaps == [1, 2, 3], "pole-order gaps of the test algebra")
    require(all(k in reach for k in range(4, 9)), "the window 2g..4g = 4..8 for g = 2 is present")
    require(1 not in reach and 4 in reach, "t^-1 is integral over A and not in A")
    min_derivative_pole = min(h + 1 for h in reach if h > 0)
    require(min_derivative_pole == 5, "every nonzero derivative has a pole of order at least 5")
    for m in range(1, 9):
        # a product of m derivatives times an element of A has all its exponents <= -5m < 0
        require(-(m * min_derivative_pole) - min(reach) < 0, "no degree-zero coefficient in a pluriform of the test algebra")
    res["test_algebra"] = {"gaps": gaps, "min_derivative_pole": min_derivative_pole, "forms_test": "vacuous for every m > 0"}
    # 4. sqrt(1 + z) over Q_2: integral over Z_2[[z]], coefficients unbounded.
    coeffs = [Fraction(1)]
    for n in range(1, 260):
        coeffs.append(coeffs[-1] * (Fraction(1, 2) - (n - 1)) / n)
    for n in range(1, 260):
        s2 = bin(n).count("1")
        fact_val = n - s2                              # v_2(n!)
        require(vp(coeffs[n], 2) == -n - fact_val == -2 * n + s2, "v_2 of binom(1/2, n)")
    square = [sum(coeffs[i] * coeffs[n - i] for i in range(n + 1)) for n in range(40)]
    require(square[:2] == [1, 1] and not any(square[2:]), "the series squares to 1 + z")
    res["sqrt_1_plus_z"] = {"v2_at_n_255": vp(coeffs[255], 2)}
    # 5. Allowances: c d_F <= 4 s once d_F <= s, and why the direct route to line 593 fails.
    for s in range(1, 60):
        for d_f in range(1, s + 1):
            require(c * d_f <= 4 * s, "the loss c [F:Q] fits in 4 s")
    require(all((d_f - 1) * (4 * s + 22) > 4 * s for d_f in range(2, 6) for s in range(1, 60)),
            "(d_F - 1) N(s) <= 4 s fails for d_F >= 2 already for N(s) >= 4 s + 22")
    res["rows"] = {"R_alone": [670], "divisor_disc_extension": [671], "need_scheme_bridges": [593, 594, 674, 677, 678]}
    return res


# --------------------------------------------------------------------------
# Stage p05: the quadratic jet-colength wall
# --------------------------------------------------------------------------
def binom(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def minors_gcd(mat, k):
    rows, cols = len(mat), len(mat[0])
    g = 0
    for rs in itertools.combinations(range(rows), k):
        for cs in itertools.combinations(range(cols), k):
            g = math.gcd(g, int_det([[mat[i][j] for j in cs] for i in rs]))
    return g


def stage_p05():
    res = {}
    # 1. The sign class function inside the determinant.
    z = sp.Symbol("z")
    c_a, c_b = (sp.sqrt(5) - 1) / 2, -(sp.sqrt(5) + 1) / 2
    p_a, p_b = (1 - z) * (1 - c_a * z + z ** 2), (1 - z) * (1 - c_b * z + z ** 2)
    require(sp.expand(p_a - p_b - sp.sqrt(5) * (z ** 2 - z)) == 0, "P_A - P_B = sqrt5 (z^2 - z)")
    zeta = sp.exp(2 * sp.pi * sp.I / 5)
    require(abs(sp.N(zeta + 1 / zeta - c_a)) < 1e-12 and abs(sp.N(zeta ** 2 + zeta ** -2 - c_b)) < 1e-12, "traces of the two five-cycle classes")
    # squaring exchanges the classes, the fifth power is trivial
    require(abs(sp.N(zeta ** 2 + zeta ** -2 - c_b)) < 1e-12 and abs(sp.N(zeta ** 4 + zeta ** -4 - c_a)) < 1e-12, "g -> g^2 exchanges 5A and 5B")
    res["sign"] = "P_A - P_B = sqrt5 (z^2 - z)"
    # 2. The scalar lattice: index 35^m, and a short section.
    for m in range(1, 6):
        n_deg = 7
        basis = []
        for k in range(n_deg + 1):
            row = [0] * (n_deg + 1)
            if k == 1:
                row[1] = 35 ** m
            elif k % 2 == 0:
                row[k] = 1
            else:
                row[k], row[1] = 1, -1
            basis.append(row)
        require(abs(int_det(basis)) == 35 ** m, "index of M_5 cap M_7")
        for row in basis:
            delta = sum(c for k, c in enumerate(row) if k % 2 == 1)
            require(delta % 35 ** m == 0, "every basis vector satisfies both congruences")
    require(sum(c for k, c in enumerate([0, -1, 0, 1]) if k % 2 == 1) == 0, "delta(T^3 - T) = 0")
    # 3. Norm locus: not additive.
    for p in (5, 7):
        for m in range(1, 6):
            require((1 * p ** m) % p ** m == 0 and ((1 + p ** m) ** 2) % p == 1, "N(v) = N(w) = p^m and N(v + w) is a unit")
    # 4. Two-point Hermite determinant and surjectivity of the signed jets.
    hermite = {}
    for m in range(1, 7):
        rows = []
        for pt in (1, -1):
            for j in range(m):
                rows.append([binom(k, j) * pt ** (k - j) if k >= j else 0 for k in range(2 * m)])
        det = int_det(rows)
        require(abs(det) == 2 ** (m * m), "two-point Hermite determinant is +-2^(m^2)")
        hermite[m] = det
    for m in range(1, 5):
        signed = [[binom(k, j) * (1 - (-1) ** (k - j)) if k >= j else 0 for k in range(2 * m)] for j in range(m)]
        g = minors_gcd(signed, m)
        require(g != 0 and g & (g - 1) == 0, "the m x m minors of the signed-jet map have a power of 2 as gcd")
    res["hermite_det"] = {str(m): d for m, d in hermite.items()}
    # 5. Counts.
    for m in range(1, 200):
        big_j = sum(m - j for j in range(m))
        require(big_j == binom(m + 1, 2) and big_j - m == binom(m, 2) and m * m - binom(m, 2) == big_j, "J(m) = C(m+1,2) = m + C(m,2)")
        require(Fraction(m, big_j) == Fraction(2, m + 1), "share of one scalar")
        for lam in (1, 2, 3, 5):
            cost = sum(m - lam * j for j in range((m - 1) // lam + 1))
            require(all(m - lam * j > 0 for j in range((m - 1) // lam + 1)), "only positive conditions are counted")
            require(abs(cost - m * m / (2 * lam)) <= m, "C_lambda(m) = m^2/(2 lambda) + O(m)")
            if lam == 1:
                require(cost == binom(m + 1, 2), "the unit Gauss point costs C(m+1,2)")
        for alpha_num in (1, 2, 3):
            r = (alpha_num * m) // 4
            require(sum(m - j for j in range(r)) == r * m - r * (r - 1) // 2, "cost of the first r signed jets")
    # 6. Smith exponents of the packet (u_i^j pi^j).
    smith = {}
    for p in (5, 7):
        for m in range(2, 5):
            mat = [[(i ** j) * p ** j for j in range(m)] for i in range(m)]
            divisors = [vp(minors_gcd(mat, k), p) for k in range(1, m + 1)]
            exps = [divisors[0]] + [divisors[k] - divisors[k - 1] for k in range(1, m)]
            require(exps == list(range(m)), "Smith exponents 0, 1, ..., m-1")
            require(divisors[-1] == binom(m, 2), "v(det A) = C(m,2)")
            smith[f"{p},{m}"] = exps
    res["smith_exponents"] = smith
    # 7. The determinant D_m on the same sections at 5 and 7.
    dm = {}
    for m in range(1, 9):
        mat = [[(1 + 35 * i) ** k - (-1 + 35 * i) ** k for k in range(1, m + 1)] for i in range(m)]
        det = int_det(mat)
        formula = 2 ** m * math.factorial(m) * 35 ** binom(m, 2) * math.prod(math.factorial(j) for j in range(1, m))
        require(det == formula, "D_m = 2^m m! 35^C(m,2) prod_{j<m} j!")
        for p in (5, 7):
            val = binom(m, 2) + vp(math.factorial(m), p) + sum(vp(math.factorial(j), p) for j in range(1, m))
            require(vp(det, p) == val >= binom(m, 2), "v_p(D_m)")
        require(math.log(abs(det)) - vp(det, 5) * math.log(5) - vp(det, 7) * math.log(7) >= -1e-9, "the local gain is paid by the height")
        swapped = [[-(entry) for entry in row] for row in mat]
        require(int_det(swapped) == (-1) ** m * det, "swapping the paired points changes D_m by (-1)^m")
        dm[m] = str(det)
    res["D_m"] = {"m=4": dm[4], "m=8_digits": len(dm[8])}
    # 8. The numbers at X = 10^4.
    m = math.isqrt(10000)
    big_j, big_c = binom(m + 1, 2), binom(m, 2)
    require((m, big_j, big_c) == (100, 5050, 4950), "m, J, C at X = 10^4")
    require(abs(big_c * math.log(35) - 17598.972904) < 1e-5 and abs(m * math.log(35) - 355.534806) < 1e-5, "C log 35 and m log 35")
    # 9. Roots of unity: |Vandermonde| = m^(m/2), and the remaining gap.
    for m in (6, 11, 12):
        pts = [cmath.exp(2j * math.pi * k / m) for k in range(m)]
        vander = math.prod(abs(pts[j] - pts[i]) for i in range(m) for j in range(i + 1, m))
        require(abs(vander - m ** (m / 2)) < 1e-6 * m ** (m / 2), "|prod (u_j - u_i)| = m^(m/2)")
    ratios = []
    for m in (10 ** 3 + 1, 10 ** 4 + 1, 10 ** 5 + 1, 10 ** 6 + 1):
        legendre = lambda n, p: sum(n // p ** k for k in range(1, 40))
        gap = m * math.log(2) + math.lgamma(m + 1) + 0.5 * m * math.log(m) - legendre(m, 5) * math.log(5) - legendre(m, 7) * math.log(7)
        require(gap > 0, "the gap has the wrong sign for forcing a zero")
        ratios.append(gap / (m * math.log(m)))
    require(all(ratios[i] < ratios[i + 1] < 1.5 for i in range(3)) and ratios[-1] > 1.42, "gap / (m log m) increases towards 3/2")
    res["gap_ratio"] = ratios
    res["score"] = "(2,1,2): no sub-quadratic escape"
    return res


def transcoord(a, r, s, t):
    """Weierstrass coefficients after x = x' + r, y = y' + s x' + t."""
    a1, a2, a3, a4, a6 = a
    return (a1 + 2 * s,
            a2 - s * a1 + 3 * r - s * s,
            a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
            a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1)


def b_invariants(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4, c6 = b2 * b2 - 24 * b4, -(b2 ** 3) + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, disc


def exact_div(num, den):
    require(num % den == 0, "Tate's algorithm: a division that must be exact is not")
    return num // den


def tate(model, p):
    """Tate's algorithm over Z at p: (Kodaira symbol, v(minimal discriminant), components M, conductor exponent f, v(c4))."""
    a = tuple(int(c) for c in model)
    while True:
        b2, b4, b6, b8, c4, c6, disc = b_invariants(a)
        require(disc != 0, "Tate's algorithm: singular cubic")
        n = vp(disc, p)
        vc4 = vp(c4, p) if c4 else 10 ** 6
        if n == 0:
            return "I0", 0, 1, 0, vc4
        a1, a2, a3, a4, a6 = a
        if p == 2:
            if b2 % 2 == 0:
                r = a4 % 2
                t = (r * (1 + a2 + a4) + a6) % 2
            else:
                r = a3 % 2
                t = (r + a4) % 2
        elif p == 3:
            r = (-b6) % 3 if b2 % 3 == 0 else (-b2 * b4) % 3
            t = (a1 * r + a3) % 3
        else:
            r = (-pow(12, -1, p) * b2) % p if c4 % p == 0 else (-pow(12 * c4, -1, p) * (c6 + b2 * c4)) % p
            t = (-pow(2, -1, p) * (a1 * r + a3)) % p
        a = transcoord(a, r, 0, t)
        a1, a2, a3, a4, a6 = a
        b2, b4, b6, b8, c4, c6, disc = b_invariants(a)
        require(a3 % p == 0 and a4 % p == 0 and a6 % p == 0, "Tate's algorithm: the singular point is not at the origin")
        if c4 % p != 0:
            return f"I{n}", n, n, 1, 0
        if a6 % p ** 2 != 0:
            return "II", n, 1, n, vc4
        if b8 % p ** 3 != 0:
            return "III", n, 2, n - 1, vc4
        if b6 % p ** 3 != 0:
            return "IV", n, 3, n - 2, vc4
        if p == 2:
            s, t = a2 % 2, 2 * ((a6 // 4) % 2)
        else:
            half = pow(2, -1, p)
            s, t = (-a1 * half) % p, -a3 * half
        a = transcoord(a, 0, s, t)
        a1, a2, a3, a4, a6 = a
        b, c, d = exact_div(a2, p), exact_div(a4, p ** 2), exact_div(a6, p ** 3)
        require(a1 % p == 0 and a3 % p ** 2 == 0, "Tate's algorithm: divisibility before the auxiliary cubic")
        w = 27 * d * d - b * b * c * c + 4 * b ** 3 * d - 18 * b * c * d + 4 * c ** 3
        x = 3 * c - b * b
        if w % p != 0:
            return "I0*", n, 5, n - 4, vc4
        if x % p != 0:
            r = p * ((c if p == 2 else b * c if p == 3 else (b * c - 9 * d) * pow(2 * x, -1, p)) % p)
            a = transcoord(a, r, 0, 0)
            m, mx, my = 1, p * p, p * p
            while True:
                a1, a2, a3, a4, a6 = a
                xa3, xa6 = exact_div(a3, my), exact_div(a6, mx * my)
                if (xa3 * xa3 + 4 * xa6) % p != 0:
                    break
                t = my * (xa6 % 2) if p == 2 else my * ((-xa3 * pow(2, -1, p)) % p)
                a = transcoord(a, 0, 0, t)
                my *= p
                m += 1
                a1, a2, a3, a4, a6 = a
                xa2, xa4, xa6 = exact_div(a2, p), exact_div(a4, p * mx), exact_div(a6, mx * my)
                if (xa4 * xa4 - 4 * xa2 * xa6) % p != 0:
                    break
                r = mx * ((xa6 * xa2) % 2) if p == 2 else mx * ((-xa4 * pow(2 * xa2, -1, p)) % p)
                a = transcoord(a, r, 0, 0)
                mx *= p
                m += 1
            return f"I{m}*", n, m + 5, n - m - 4, vc4
        rp = (-d) % p if p == 3 else (-b * pow(3, -1, p)) % p
        a = transcoord(a, p * rp, 0, 0)
        a1, a2, a3, a4, a6 = a
        x3, x6 = exact_div(a3, p ** 2), exact_div(a6, p ** 4)
        if (x3 * x3 + 4 * x6) % p != 0:
            return "IV*", n, 7, n - 6, vc4
        t = x6 if p == 2 else x3 * pow(2, -1, p)
        a = transcoord(a, 0, 0, -p * p * (t % p))
        a1, a2, a3, a4, a6 = a
        if a4 % p ** 4 != 0:
            return "III*", n, 8, n - 7, vc4
        if a6 % p ** 6 != 0:
            return "II*", n, 9, n - 8, vc4
        a = (exact_div(a1, p), exact_div(a2, p ** 2), exact_div(a3, p ** 3), exact_div(a4, p ** 4), exact_div(a6, p ** 6))


def pshift(a, c):
    """Coefficients of a(c + T)."""
    n = len(a)
    out = [Fraction(0)] * n
    for coeff in reversed(a):
        out = [out[i] * c + (out[i - 1] if i > 0 else 0) for i in range(n)]
        out[0] += coeff
    return ptrim(out)


class CubicModel:
    """Valuations on Q(x)[y]/(y^2 - F) for a monic cubic F, with the derivation delta x = 2y, delta y = F'(x).

    The base valuation on Q(x) is the Gauss valuation with nu(x - centre) = wx over the p-adic one, optionally
    augmented at a monic key polynomial with nu(key) = wkey.  nu(y) = nu(F)/2 holds for every extension to the curve;
    the formula nu(a + b y) = min(nu(a), nu(b) + nu(y)) is the extension used for lower certificates."""

    def __init__(self, p, f, wx, key=None, wkey=None, centre=0):
        self.p, self.f, self.wx, self.centre = p, ptrim(f), Fraction(wx), Fraction(centre)
        self.key, self.wkey = (ptrim(key), Fraction(wkey)) if key is not None else (None, None)
        self.fp = pder(self.f)
        self.wy = self.nu0(self.f) / 2

    def gauss(self, poly):
        poly = pshift(ptrim(poly), self.centre) if self.centre else ptrim(poly)
        return min(vp(c, self.p) + i * self.wx for i, c in enumerate(poly) if c)

    def nu0(self, poly):
        poly = ptrim(poly)
        if not poly:
            return None
        if self.key is None:
            return self.gauss(poly)
        best, j, cur = None, 0, poly
        while cur:
            cur, rem = pdivmod_monic(cur, self.key)
            if rem:
                val = self.gauss(rem) + j * self.wkey
                best = val if best is None else min(best, val)
            j += 1
        return best

    def nu(self, a, b):
        va, vb = self.nu0(a), self.nu0(b)
        vals = [val for val in (va, None if vb is None else vb + self.wy) if val is not None]
        return min(vals) if vals else None

    def rate(self, a, b):
        """nu(delta u) - nu(u) for u = a + b y; None when delta u = 0."""
        da = padd(pscale(2, pmul(self.f, pder(b))), pmul(self.fp, b))
        db = pscale(2, pder(a))
        top = self.nu(da, db)
        return None if top is None else top - self.nu(a, b)

    def witness_x(self, shift=0):
        """nu(delta u / u) for u = x + shift: valid for every extension of the base valuation."""
        return vp(2, self.p) + self.wy - self.nu0([shift, 1])

    def witness_y(self):
        return self.nu0(self.fp) - self.wy

    def witness_poly(self, poly):
        """nu(delta q / q) for a polynomial q(x): q'(x) 2y / q."""
        return self.nu0(pder(poly)) + vp(2, self.p) + self.wy - self.nu0(poly)


def lower_certificate(model, target, seed, label):
    """nu(delta u) >= nu(u) + target on the valuation basis and on random elements, with the norm test for (1, y)."""
    rng = random.Random(seed)
    rates = []
    deg = len(model.key) - 1 if model.key is not None else 1
    for k in range(7 if model.key is not None else 1):
        block = ppow(model.key, k) if model.key is not None else [Fraction(1)]
        for i in range(deg if model.key is not None else 24):
            mono = pmul(block, [Fraction(0)] * i + [Fraction(1)])
            for a, b in ((mono, []), ([], mono)):
                r = model.rate(a, b)
                if r is not None:
                    require(r >= target, f"{label}: a basis element has rate {r} below {target}")
                    rates.append(r)
    require(min(rates) == target, f"{label}: the bound {target} is not attained on the basis")
    p = model.p
    for _ in range(40):
        a = ptrim([rng.randint(-9, 9) * p ** rng.randint(0, 3) for _ in range(rng.randint(1, 8))])
        b = ptrim([rng.randint(-9, 9) * p ** rng.randint(0, 3) for _ in range(rng.randint(0, 7))])
        if not a and not b:
            continue
        norm = padd(pmul(a, a), pscale(-1, pmul(pmul(b, b), model.f)))
        require(model.nu0(norm) == 2 * model.nu(a, b), f"{label}: norm test for the valuation basis (1, y)")
        r = model.rate(a, b)
        if r is not None:
            require(r >= target, f"{label}: a random element has rate {r} below {target}")
    for _ in range(20):
        a = ptrim([rng.randint(-9, 9) for _ in range(rng.randint(1, 6))])
        b = ptrim([rng.randint(-9, 9) for _ in range(rng.randint(1, 6))])
        if a and b:
            require(model.nu0(pmul(a, b)) == model.nu0(a) + model.nu0(b), f"{label}: the base valuation is multiplicative")
    return min(rates)


def upper_samples(p, f, target, crit, keys, extra=(), centres=(0, 1, -1, 2, -2, 3, -3, Fraction(-3, 2))):
    """max over sampled base valuations of the least witness rate; witnesses x, y and the listed extra ones.

    Sampled: Gauss valuations at several centres and radii, and augmentations of the critical one at each key."""
    best, count = None, 0

    def visit(model):
        nonlocal best, count
        vals = [model.witness_x(), model.witness_y()]
        for kind, data in extra:
            vals.append(model.witness_x(data) if kind == "shift" else model.witness_poly(data))
        low = min(vals)
        require(low <= target, f"a sampled valuation has every witness above {target}")
        best = low if best is None else max(best, low)
        count += 1

    for centre in centres:
        for k in range(-24, 61):
            visit(CubicModel(p, f, Fraction(k, 12), centre=centre))
    for key in keys:
        base = CubicModel(p, f, crit).nu0(key)
        for k in range(1, 49):
            visit(CubicModel(p, f, crit, key=key, wkey=base + Fraction(k, 12)))
    return best, count


class LineCubic:
    """Q(Y)[x]/(x^3 - k2 x^2 - k1 x - k0) with the Gauss valuation nu(Y) = wy extended by nu(x) = wx (outside the value
    group below, so the extension is unique), and a derivation given by delta Y and delta x."""

    def __init__(self, p, rel, wy, wx, dy, dx):
        self.p, self.rel, self.wy, self.wx, self.dy, self.dx = p, [ptrim(c) for c in rel], Fraction(wy), Fraction(wx), dy, dx

    def mul(self, u, v):
        raw = [[] for _ in range(5)]
        for i in range(3):
            for j in range(3):
                raw[i + j] = padd(raw[i + j], pmul(u[i], v[j]))
        for top in (4, 3):
            if raw[top]:
                for j in range(3):
                    raw[top - 3 + j] = padd(raw[top - 3 + j], pmul(raw[top], self.rel[j]))
                raw[top] = []
        return raw[:3]

    def add(self, u, v):
        return [padd(u[j], v[j]) for j in range(3)]

    def nu(self, u):
        vals = [min(vp(c, self.p) + i * self.wy for i, c in enumerate(u[j]) if c) + j * self.wx for j in range(3) if u[j]]
        return min(vals) if vals else None

    def delta(self, u):
        one = [[Fraction(1)], [], []]
        xpow = [one, [[], [Fraction(1)], []], [[], [], [Fraction(1)]]]
        out = [[], [], []]
        for j in range(3):
            if u[j]:
                out = self.add(out, self.mul(self.mul([pder(u[j]), [], []], self.dy), xpow[j]))
                if j:
                    out = self.add(out, self.mul(self.mul([pscale(j, u[j]), [], []], xpow[j - 1]), self.dx))
        return out

    def rate(self, u):
        top = self.nu(self.delta(u))
        return None if top is None else top - self.nu(u)


def line_cubic_certificate(model, target, seed, label):
    rng = random.Random(seed)
    rates = []
    for i in range(12):
        for j in range(3):
            u = [[], [], []]
            u[j] = [Fraction(0)] * i + [Fraction(1)]
            r = model.rate(u)
            if r is not None:
                require(r >= target, f"{label}: a basis element has rate {r} below {target}")
                rates.append(r)
    require(min(rates) == target, f"{label}: the bound {target} is not attained on the basis")
    p = model.p
    elems = []
    for _ in range(30):
        u = [ptrim([rng.randint(-5, 5) * p ** rng.randint(0, 2) for _ in range(rng.randint(0, 4))]) for _ in range(3)]
        if any(u):
            elems.append(u)
            r = model.rate(u)
            if r is not None:
                require(r >= target, f"{label}: a random element has rate {r} below {target}")
    for u, v in zip(elems, elems[1:]):
        require(model.nu(model.mul(u, v)) == model.nu(u) + model.nu(v), f"{label}: the valuation is multiplicative")
    return min(rates)


# Labelled curves used to validate the implementation of Tate's algorithm: conductor = prod p^f.
LABELLED = {
    "11a1": ((0, -1, 1, -10, -20), 11), "14a1": ((1, 0, 1, 4, -6), 14), "15a1": ((1, 1, 1, -10, -10), 15),
    "17a1": ((1, -1, 1, -1, -14), 17), "20a1": ((0, 1, 0, 4, 4), 20), "24a1": ((0, -1, 0, -4, 4), 24),
    "27a1": ((0, 0, 1, 0, -7), 27), "27a3": ((0, 0, 1, 0, 0), 27), "32a1": ((0, 0, 0, 4, 0), 32),
    "32a2": ((0, 0, 0, -1, 0), 32), "36a1": ((0, 0, 0, 0, 1), 36), "37a1": ((0, 0, 1, -1, 0), 37),
    "49a1": ((1, -1, 0, -2, -1), 49), "64a1": ((0, 0, 0, -4, 0), 64), "256 (x^3-2x)": ((0, 0, 0, -2, 0), 256),
    "1728 (x^3+2)": ((0, 0, 0, 0, 2), 1728),
}
# The response's dyadic table: model, symbol, (d, M, Sw).
TABLE_2 = [
    ((0, 0, 1, -1, 0), "I0", (0, 1, 0)), ((0, 0, 0, 0, 2), "II", (6, 1, 4)), ((0, 0, 0, 0, 6), "II", (6, 1, 4)),
    ((0, 0, 0, 0, -2), "II", (6, 1, 4)), ((0, 0, 0, 0, 10), "II", (6, 1, 4)),
    ((0, 0, 0, -1, 0), "III", (6, 2, 3)), ((0, 0, 0, -2, 0), "III", (9, 2, 6)), ((0, 0, 0, 0, 1), "IV", (4, 3, 0)),
    ((-2, -2, 0, -4, 0), "I0*", (8, 5, 2)), ((0, -1, 0, -4, 4), "I1*", (8, 6, 1)), ((0, 0, 0, -4, 0), "I2*", (12, 7, 4)),
    ((0, 0, 0, 4, 0), "I3*", (12, 8, 3)), ((0, 1, 0, 4, 4), "IV*", (8, 7, 0)), ((-2, 0, 0, -8, 0), "III*", (10, 8, 1)),
    ((-2, 0, 0, 0, -32), "II*", (11, 9, 1)),
]
# The response's triadic table (fixed models; the I_n^* families are generated in the stage).
TABLE_3 = [
    ((0, 0, 1, -1, 0), "I0", (0, 1, 0)), ((0, 0, 0, 3, 3), "II", (3, 1, 1)), ((0, 0, 0, 0, 3), "II", (5, 1, 3)),
    ((0, 0, 0, 9, 3), "II", (5, 1, 3)), ((0, 0, 0, 3, 0), "III", (3, 2, 0)), ((0, 0, 0, -3, 0), "III", (3, 2, 0)),
    ((0, 0, 0, 0, 9), "IV", (7, 3, 3)), ((0, 0, 0, 0, -9), "IV", (7, 3, 3)), ((0, 0, 0, 9, 0), "I0*", (6, 5, 0)),
    ((0, 0, 0, 0, 81), "IV*", (11, 7, 3)), ((0, 0, 1, 0, -7), "IV*", (9, 7, 1)), ((0, 0, 0, 27, 0), "III*", (9, 8, 0)),
    ((0, 0, 0, 0, 243), "II*", (13, 9, 3)),
]
# Fifteen strata of additive potentially good reduction at 3 in the form y^2 = x^3 + a2 x^2 + a4 x + a6:
# (symbol, d, models); the first five letters of the classification are decided by the valuations of a2, a4, a6.
STRATA_3 = [
    ("II", 3, [(3, 3, 3), (0, 3, 3), (9, 6, -3)]), ("II", 4, [(3, 0, 3), (-3, 9, 6)]), ("II", 5, [(0, 0, 3), (9, 9, 3), (0, 9, -3)]),
    ("IV", 5, [(3, 0, 9), (-3, 9, 18)]), ("IV", 6, [(0, 9, 9), (9, 18, 9)]), ("IV", 7, [(0, 0, 9), (9, 27, 18), (0, 27, 18)]),
    ("IV*", 9, [(0, 27, 81), (9, 27, 81)]), ("IV*", 10, [(9, 0, 81), (-9, 81, 162)]), ("IV*", 11, [(0, 0, 81), (27, 81, 81)]),
    ("II*", 11, [(9, 0, 243), (-9, 81, 243)]), ("II*", 12, [(0, 81, 243), (27, 81, 243)]), ("II*", 13, [(0, 0, 243), (27, 243, 486)]),
    ("III", 3, [(0, 3, 0), (3, 3, 9), (3, -3, 18)]), ("I0*", 6, [(0, 9, 0), (3, -9, 0), (3, 9, 27)]), ("III*", 9, [(0, 27, 0), (9, 27, 243)]),
]
# I_n^* fibres at 3 outside the response's two families, as (a2, a4, a6); on the last four x and y alone do not suffice.
INSTAR_3 = [(3, 27, 81), (-3, 27, 162), (3, 81, 243), (12, 27, 81), (3, -54, 6804), (3, -54, 59292), (6, -108, 39852), (3, 54, 243)]
A6_ORDER = {"II": 1, "IV": 2, "IV*": 4, "II*": 5}
TAME_RADIUS = {"III": Fraction(1, 2), "I0*": Fraction(1), "III*": Fraction(3, 2)}


def stage_p02():
    res = {}
    # 1. Tate's algorithm against sixteen labelled curves: the conductor is the product of p^f over the bad primes.
    for label, (model, conductor) in LABELLED.items():
        disc = b_invariants(model)[6]
        prod = 1
        for p in sp.factorint(abs(disc)):
            prod *= p ** tate(model, p)[3]
        require(prod == conductor, f"Tate's algorithm: conductor of {label}")
    fixed = {("27a1", 3): ("IV*", 9, 7, 3), ("32a1", 2): ("I3*", 12, 8, 5), ("64a1", 2): ("I2*", 12, 7, 6), ("24a1", 2): ("I1*", 8, 6, 3),
             ("20a1", 2): ("IV*", 8, 7, 2), ("36a1", 2): ("IV", 4, 3, 2), ("36a1", 3): ("III", 3, 2, 2), ("11a1", 11): ("I5", 5, 5, 1),
             ("32a2", 2): ("III", 6, 2, 5), ("256 (x^3-2x)", 2): ("III", 9, 2, 8)}
    for (label, p), want in fixed.items():
        require(tate(LABELLED[label][0], p)[:4] == want, f"Tate's algorithm: local data of {label} at {p}")
    # a non-minimal model is reduced first
    require(tate((0, 0, 0, -16, 0), 2)[:4] == ("III", 6, 2, 5) and tate((0, 0, 0, 0, 729 * 3), 3)[:4] == ("II", 5, 1, 5), "non-minimal inputs")
    res["tate_labelled"] = len(LABELLED)
    # 2. Ogg bookkeeping of section 2 and both tables.
    comp = {"II": 1, "III": 2, "IV": 3, "I0*": 5, "IV*": 7, "III*": 8, "II*": 9}
    for sym, mcount in comp.items():
        for d in range(mcount + 1, mcount + 12):
            f = d + 1 - mcount
            require(f - 2 == d - 1 - mcount, "Swan term of an additive fibre")
    rows = {2: [], 3: []}
    for p, table in ((2, TABLE_2), (3, TABLE_3)):
        for model, sym, (d, mcount, sw) in table:
            got = tate(model, p)
            eps = 0 if got[0] == "I0" else 1 if got[0][-1] != "*" and got[0][0] == "I" and got[0] not in ("II", "III", "IV") else 2
            require(got[0] == sym and got[1] == d and got[2] == mcount and got[3] - eps == sw, f"table at {p}: {model} is {got}, printed {sym} {d, mcount, sw}")
            rows[p].append([sym, d, mcount, got[3], sw])
    for r in range(0, 5):                                  # I_n^*, n = 2r + 1 and n = 2r
        got = tate((0, 3, 3 ** (r + 2), 0, 0), 3)
        require(got[:4] == (f"I{2 * r + 1}*", 2 * r + 7, 2 * r + 6, 2), "odd I_n^* family at 3")
        if r:
            got = tate((0, 3, 0, 3 ** (r + 2), 0), 3)
            require(got[:4] == (f"I{2 * r}*", 2 * r + 6, 2 * r + 5, 2), "even I_n^* family at 3")
    res["tables"] = {"dyadic_rows": len(TABLE_2), "triadic_rows": len(TABLE_3), "I_n_star_members": 9}
    # 3. Discriminants and invariants quoted in the text.
    require(b_invariants((0, 0, 0, 0, 3))[6] == -(2 ** 4) * 3 ** 5 and b_invariants((0, 0, 0, 3, 3))[6] == -(2 ** 4) * 3 ** 3 * 13, "discriminants of E_1, E_2")
    c4, _, disc = b_invariants((0, 0, 0, 3, 3))[4:7]
    require(Fraction(c4 ** 3, disc) == Fraction(6912, 13), "j(E_2) = 6912/13")
    require(b_invariants((0, 0, 0, 0, 2))[6] == -(2 ** 6) * 3 ** 3 and b_invariants((-2, -2, 0, -4, 0))[6] == 2 ** 8 * 17, "dyadic discriminants")
    require(b_invariants((0, 1, 0, 4, 4))[6] == -(2 ** 8) * 5 ** 2 and b_invariants((-2, 0, 0, -8, 0))[6] == 2 ** 10 * 3 * 11, "dyadic discriminants")
    require(b_invariants((-2, 0, 0, 0, -32))[6] == -(2 ** 11) * 5 * 43, "dyadic discriminant of the II* row")
    # 4. The exact families of the response at 3, with its printed weights.
    half = Fraction(1, 2)
    slopes = {}
    e1 = CubicModel(3, [3, 0, 0, 1], Fraction(1, 3), key=[3, 0, 0, 1], wkey=2)
    require((e1.wx, e1.wkey, e1.wy) == (Fraction(1, 3), 2, 1), "weights (3.2)")
    require(e1.witness_x() == e1.witness_y() == e1.witness_poly([3, 0, 0, 1]) == Fraction(2, 3), "shifts (3.3)")
    slopes["x^3+3"] = lower_certificate(e1, Fraction(2, 3), 11, "E_1")
    e1b = CubicModel(3, [3, 9, 0, 1], Fraction(1, 3), key=[3, 0, 0, 1], wkey=2)             # v(A) = 2, key x^3 + B
    require(lower_certificate(e1b, Fraction(2, 3), 12, "deep stratum, A = 9") == Fraction(2, 3), "deep stratum with A = 9")
    e2 = CubicModel(3, [3, 3, 0, 1], Fraction(1, 3), key=[3, 3, 0, 1], wkey=Fraction(4, 3))
    require((e2.wx, e2.wkey, e2.wy) == (Fraction(1, 3), Fraction(4, 3), Fraction(2, 3)), "weights (3.6)")
    require(e2.witness_x() == e2.witness_y() == e2.witness_poly([3, 3, 0, 1]) == Fraction(1, 3), "shifts of E_2")
    slopes["x^3+3x+3"] = lower_certificate(e2, Fraction(1, 3), 13, "E_2")
    for f, target in (([3, 0, 0, 1], Fraction(2, 3)), ([3, 9, 0, 1], Fraction(2, 3)), ([3, 3, 0, 1], Fraction(1, 3)), ([-3, 6, 0, 1], Fraction(1, 3))):
        best, _ = upper_samples(3, f, target, Fraction(1, 3), [f, [f[0], 0, 0, 1]])
        require(best == target, "type II at 3: the sampled upper bound is attained")
    for r, unit in ((1, 1), (2, 1), (4, 1), (5, 1), (1, -1), (2, 2), (4, -2), (5, 5)):          # j = 0
        f = [unit * 3 ** r, 0, 0, 1]
        target = Fraction(r + 3, 6)
        model = CubicModel(3, f, Fraction(r, 3), key=f, wkey=r + 1)
        require(model.wy == Fraction(r + 1, 2) and model.witness_x() == model.witness_y() == model.witness_poly(f) == target, "j = 0: weights and shifts")
        require(lower_certificate(model, target, 20 + r, f"j = 0, r = {r}") == target, "j = 0 lower certificate")
        require(upper_samples(3, f, target, Fraction(r, 3), [f])[0] == target, "j = 0 upper samples")
        slopes[f"x^3+{unit}*3^{r}"] = target
    require(not any(CubicModel(3, [27, 0, 0, 1], 1).nu0([27, 0, 0, 1]) != 3 for _ in range(1)), "r = 3 is the non-minimal case")
    for s, unit in ((1, 1), (2, 1), (3, 1), (1, -1), (2, 2), (3, -2)):                          # j = 1728
        f = [0, unit * 3 ** s, 0, 1]
        target = Fraction(s, 4)
        model = CubicModel(3, f, Fraction(s, 2))
        require(model.wy == Fraction(3 * s, 4) and model.witness_x() == model.witness_y() == target, "j = 1728: weights and shifts")
        require(lower_certificate(model, target, 30 + s, f"j = 1728, s = {s}") == target, "j = 1728 lower certificate")
        require(upper_samples(3, f, target, Fraction(s, 2), [])[0] == target, "j = 1728 upper samples")
        slopes[f"x^3+{unit}*3^{s}x"] = target
    # I_n^*: odd n after completing the square (V = 2y), even n as printed.
    for r in range(0, 4):
        f = [Fraction(3 ** (2 * r + 4), 4), 0, 3, 1]
        model = CubicModel(3, f, 1)
        require(model.wy == Fraction(3, 2) and model.witness_x() == model.witness_y() == half, "odd I_n^*: weights and shifts")
        require(lower_certificate(model, half, 40 + r, f"I_{2 * r + 1}^*") == half, "odd I_n^* lower certificate")
        require(upper_samples(3, f, half, 1, [], extra=(("shift", 2),))[0] == half, "odd I_n^* upper samples with x, x + 2, V")
        if r:
            f = [0, 3 ** (r + 2), 3, 1]
            q = [3 ** (r + 2), 3, 1]
            require(pmul([0, 1], q) == ptrim(f) and padd(pscale(4, q), pscale(-1, pmul([3, 2], [3, 2]))) == [9 * (4 * 3 ** r - 1)], "V^2 = 4xQ and 4Q = (2x+3)^2 + 9(4 3^r - 1)")
            model = CubicModel(3, f, 1)
            require(model.wy == Fraction(3, 2) and model.witness_x() == model.witness_y() == half, "even I_n^*: weights and shifts")
            require(lower_certificate(model, half, 50 + r, f"I_{2 * r}^*") == half, "even I_n^* lower certificate")
            require(upper_samples(3, f, half, 1, [], extra=(("poly", q),))[0] == half, "even I_n^* upper samples with x, Q")
    slopes["I_n^* family at 3"] = half
    # 27a1: y^2 + y = x^3 - 7 is (V/2)^2 = S^3 + 9 S^2 + 27 S + 81/4 with S = x - 3, V = 2y + 1.
    f27 = [Fraction(81, 4), 27, 9, 1]
    require(pshift([Fraction(-27, 4), 0, 0, 1], 3) == f27, "27a1 in the variable S = x - 3")
    m27 = CubicModel(3, f27, Fraction(4, 3), key=f27, wkey=Fraction(13, 3))
    require((m27.wx, m27.wkey, m27.wy) == (Fraction(4, 3), Fraction(13, 3), Fraction(13, 6)), "27a1: weights 4/3, 13/3, 13/6")
    require(lower_certificate(m27, Fraction(5, 6), 61, "27a1") == Fraction(5, 6), "27a1 lower certificate")
    require(upper_samples(3, f27, Fraction(5, 6), Fraction(4, 3), [f27])[0] == Fraction(5, 6), "27a1 upper samples")
    slopes["27a1"] = Fraction(5, 6)
    # 27a1 has j = 0 (the response's table calls it "non-j=0"): two type IV* fibres with j = 0 and different slopes.
    require(b_invariants((0, 0, 1, 0, -7))[4] == 0 == b_invariants((0, 0, 0, 0, 81))[4], "27a1 and y^2 = x^3 + 81 both have c4 = 0")
    require(tate((0, 0, 1, 0, -7), 3)[:2] == ("IV*", 9) and tate((0, 0, 0, 0, 81), 3)[:2] == ("IV*", 11), "both are of type IV* at 3")
    require(slopes["27a1"] != slopes["x^3+1*3^4"] == Fraction(7, 6), "symbol and j-invariant together do not determine the slope")
    # 5. The dyadic type II family and the two imported dyadic cells.
    for unit in (1, 3, -1, 5):
        f = [2 * unit, 0, 0, 1]
        model = CubicModel(2, f, Fraction(2, 3))
        require(model.wy == half and model.witness_x() == model.witness_y() == Fraction(5, 6), "dyadic II: weights and shifts")
        require(lower_certificate(model, Fraction(5, 6), 70 + unit, "dyadic II") == Fraction(5, 6), "dyadic II lower certificate")
        best, _ = upper_samples(2, f, Fraction(5, 6), Fraction(2, 3), [], centres=(0, 1, -1, 2, -2, 4))
        require(best == Fraction(5, 6), "dyadic II upper samples")
    slopes["x^3+2u at 2"] = Fraction(5, 6)
    iv = LineCubic(2, [[0, 2, 1], [], []], 1, Fraction(2, 3), dy=[[], [], [Fraction(3)]], dx=[[Fraction(2), Fraction(2)], [], []])
    require(line_cubic_certificate(iv, Fraction(1, 3), 81, "IV at 2") == Fraction(1, 3), "y^2 = x^3 + 1 at 2: lower certificate")
    ivs = LineCubic(2, [[0, 4, 1], [-8, -2], []], 2, Fraction(4, 3), dy=[[Fraction(8), Fraction(2)], [], [Fraction(3)]],
                    dx=[[Fraction(4), Fraction(2)], [Fraction(-2)], []])
    require(line_cubic_certificate(ivs, Fraction(2, 3), 82, "IV* at 2") == Fraction(2, 3), "20a1 at 2: lower certificate")
    # upper samples for y^2 = x^3 + 1 at 2 on Gauss valuations of Q(Y), Y = y - 1: witnesses Y, Y + 2, x
    best = None
    for centre in (0, -2, -1, 1, 2, -4):
        for k in range(-24, 61):
            e = Fraction(k, 12)
            val = lambda poly: min(vp(c, 2) + i * e for i, c in enumerate(pshift(ptrim(poly), centre)) if c)
            ey, ey2, ey1 = val([0, 1]), val([2, 1]), val([1, 1])
            a = (ey + ey2) / 3
            low = min(2 * a - ey, 2 * a - ey2, 1 + ey1 - a)
            require(low <= Fraction(1, 3), "y^2 = x^3 + 1 at 2: a sampled valuation has every witness above 1/3")
            best = low if best is None else max(best, low)
    require(best == Fraction(1, 3), "y^2 = x^3 + 1 at 2: the sampled upper bound is attained")
    slopes["x^3+1 at 2"], slopes["20a1 at 2"] = Fraction(1, 3), Fraction(2, 3)
    # 6. Audit extension: every additive potentially good fibre at 3 has slope (d + Sw)/12.
    strata, governed = [], {}
    for sym, d, models in STRATA_3:
        for a2, a4, a6 in models:
            got = tate((0, a2, 0, a4, a6), 3)
            require(got[0] == sym and got[1] == d, f"stratum {sym}, d = {d}: {(a2, a4, a6)} is {got}")
            sw = got[3] - 2
            target = Fraction(d + sw, 12)
            require(target == Fraction(2 * d - 1 - got[2], 12), "(d + Sw)/12 = (2d - 1 - M)/12")
            c4 = b_invariants((0, a2, 0, a4, a6))[4]
            require(not c4 or 3 * vp(c4, 3) >= d, "potentially good: 3 v(c4) >= d, so the stable slope is d/12")
            f = [a6, a4, a2, 1]
            if sym in A6_ORDER:
                r = A6_ORDER[sym]
                require(vp(a6, 3) == r, "order of a6")
                require((not a2 or 3 * vp(a2, 3) > r) and (not a4 or 3 * vp(a4, 3) > 2 * r), "normal form: v(a2) > r/3 and v(a4) > 2r/3")
                pure = {"a6": 3 + 2 * r, "a2": 3 * vp(a2, 3) + r if a2 else None, "a4": 3 * vp(a4, 3) if a4 else None}
                lead = [name for name, val in pure.items() if val == d]
                require(len(lead) == 1 and all(val is None or val >= d for val in pure.values()), "one pure term of the discriminant has valuation d")
                require(1 <= sw <= 3 and d == 2 * r + sw and got[2] == 2 * r - 1, "M = 2r - 1 and d = 2r + Sw with Sw in {1, 2, 3}")
                governed.setdefault(lead[0], set()).add((sym, d))
                gauss = CubicModel(3, f, Fraction(r, 3))
                wfp = gauss.nu0(pder(f))
                require(3 * wfp == d and Fraction(3 * wfp - r, 6) == target, "3 w(F') = d and (3 w(F') - r)/6 = (d + Sw)/12")
                model = CubicModel(3, f, Fraction(r, 3), key=f, wkey=wfp + Fraction(r, 3))
                crit, keys = Fraction(r, 3), [f]
            else:
                crit, keys = TAME_RADIUS[sym], []
                model = CubicModel(3, f, crit)
                require(sw == 0 and target == Fraction(d, 12), "tame types have slope d/12")
            require(model.witness_x() == model.witness_y() == target, f"stratum {sym}, d = {d}: the two witnesses balance at the slope")
            require(lower_certificate(model, target, 100 + d, f"stratum {sym}, d = {d}") == target, "stratum lower certificate")
            require(upper_samples(3, f, target, crit, keys)[0] == target, f"stratum {sym}, d = {d}: upper samples")
        strata.append([sym, d, sw, fr(target)])
    require(len(strata) == 15 and len({(s[0], s[1]) for s in strata}) == 15, "fifteen strata")
    # Which coefficient carries the discriminant: a6 gives Sw = 3; the four strata carried by a2 have no model x^3 + A x + B
    # with its singular point at the origin.  The response reaches the a6 column, (II, 3), and (IV*, 9) through 27a1 only.
    require(governed == {"a6": {("II", 5), ("IV", 7), ("IV*", 11), ("II*", 13)}, "a4": {("II", 3), ("IV", 6), ("IV*", 9), ("II*", 12)},
                         "a2": {("II", 4), ("IV", 5), ("IV*", 10), ("II*", 11)}}, "the coefficient that carries the discriminant")
    res["strata_at_3"] = strata
    # A triadic curve named in a prompt written after the pin, y^2 = x^3 + 27x + 18: it lies on the stratum (IV, 7) above,
    # with Sw = 3, the weights (w(x), w(y)) = (2/3, 3/2) and slope 5/6.
    hold = CubicModel(3, [18, 27, 0, 1], Fraction(2, 3), key=[18, 27, 0, 1], wkey=3)
    require(tate((0, 0, 0, 27, 18), 3)[:4] == ("IV", 7, 3, 5) and b_invariants((0, 0, 0, 27, 18))[4] != 0, "x^3 + 27x + 18 at 3: type IV, d = 7, f = 5, j != 0")
    require((hold.wx, hold.wy) == (Fraction(2, 3), Fraction(3, 2)) and hold.witness_x() == hold.witness_y() == Fraction(5, 6), "x^3 + 27x + 18 at 3: weights and slope")
    res["x^3+27x+18_at_3"] = ["IV", 7, 3, "5/6"]
    # Audit extension: every I_n^* fibre at 3, n > 0, has slope 1/2 = v(c4)/4.  Lower certificate on the Gauss valuation
    # nu(x) = 1; the upper bound uses x, y and x - c for the Newton iterates c of the critical point of F near 0.
    instar, needs_translate = [], 0
    for a2, a4, a6 in INSTAR_3:
        got = tate((0, a2, 0, a4, a6), 3)
        require(got[0][0] == "I" and got[0][-1] == "*" and got[0] != "I0*" and got[3] == 2 and got[4] == 2, f"{(a2, a4, a6)} is {got}, not I_n^*")
        require(vp(a2, 3) == 1 and vp(a4, 3) >= 3 and vp(a6, 3) >= 4, "I_n^* normal form: v(a2) = 1, v(a4) >= 3, v(a6) >= 4")
        c4 = b_invariants((0, a2, 0, a4, a6))[4]
        require(vp(c4, 3) == 2 and got[1] > 6 and min(Fraction(got[1], 12), Fraction(vp(c4, 3), 4)) + Fraction(got[3] - 2, 12) == half,
                "I_n^*: min(d/12, v(c4)/4) + Sw/12 = 1/2")
        f = [a6, a4, a2, 1]
        model = CubicModel(3, f, 1)
        require(model.wy == Fraction(3, 2) and model.witness_x() == model.witness_y() == half, "I_n^*: weights and shifts")
        require(lower_certificate(model, half, 200 + got[1], f"I_n^* {(a2, a4, a6)}") == half, "I_n^* lower certificate")
        fp, iterates, c = pder(f), [], Fraction(0)
        for _ in range(3):
            c = c - Fraction(peval(fp, c)) / Fraction(peval(pder(fp), c))
            require(vp(c, 3) >= 2 and (not iterates or vp(c - iterates[-1], 3) > vp(iterates[-1], 3)), "Newton iterates converge 3-adically")
            iterates.append(c)
        centres = (0, 1, -1, 3, -3, *iterates)
        best, _ = upper_samples(3, f, half, 1, [], extra=tuple(("shift", -c) for c in iterates), centres=centres)
        require(best == half, f"I_n^* {(a2, a4, a6)}: sampled upper bound with the translated witnesses")
        try:
            upper_samples(3, f, half, 1, [], centres=centres)
        except CheckFailure:
            needs_translate += 1
        instar.append([got[0], got[1], fr(half)])
    require(needs_translate == 4, "on four of the models x and y alone leave a sampled valuation above 1/2")
    require(all(Fraction(d + 0, 12) != half for _, d, _ in instar), "(d + Sw)/12 is not the slope of an I_n^* fibre")
    res["I_n_star_at_3"] = {"models": instar, "need_translated_witness": needs_translate}
    # 7. Rival laws.
    law = lambda d, sw: Fraction(d + sw, 12)
    cond = lambda f: Fraction(f + 2, 8)
    require(cond(5) == Fraction(7, 8) and cond(8) == Fraction(5, 4), "(f+2)/8 on the two dyadic type III controls")
    require(cond(6) == 1 != Fraction(5, 6) and cond(5) != Fraction(2, 3) and cond(3) == Fraction(5, 8) != Fraction(1, 3) and cond(2) == half, "(f+2)/8 fails on wild type II")
    require([law(5, 3), law(7, 3), law(11, 3), law(13, 3)] == [Fraction(2, 3), Fraction(5, 6), Fraction(7, 6), Fraction(4, 3)], "same (f, Sw) = (5, 3), four slopes")
    require(law(3, 1) == Fraction(1, 3) and law(9, 1) == Fraction(5, 6), "same (f, Sw) = (3, 1), two slopes")
    require(law(6, 3) == Fraction(3, 4) != Fraction(7, 8) and law(9, 6) == Fraction(5, 4) and law(6, 4) == Fraction(5, 6), "(d+Sw)/12 at 2: fails on x^3 - x only")
    require(law(4, 0) == Fraction(1, 3) and law(8, 0) == Fraction(2, 3), "(d+Sw)/12 on the two tame dyadic cells")
    require(all(law(n + 6, 0) != half for n in range(1, 30)), "(d+Sw)/12 fails on every I_n^*, n > 0")
    # stable lower endpoints of the open dyadic rows: d/12 when v(j) >= 0
    stable_rows = {}
    for model, sym, (d, _, _) in TABLE_2:
        if sym in ("I0*", "I1*", "I2*", "I3*", "III*", "II*"):
            got = tate(model, 2)
            require(3 * got[4] - d >= 0, "the open dyadic rows have potentially good reduction")
            stable_rows[sym] = fr(Fraction(d, 12))
    require(stable_rows == {"I0*": "2/3", "I1*": "2/3", "I2*": "1", "I3*": "1", "III*": "5/6", "II*": "11/12"}, "stable lower endpoints")
    # thresholds k_m = ceil(m alpha) for m = 1..8
    ceil = lambda q: -((-q.numerator) // q.denominator)
    require([ceil(Fraction(2 * m, 3)) for m in range(1, 9)] == [1, 2, 2, 3, 4, 4, 5, 6], "k_m for E_1")
    require([ceil(Fraction(m, 3)) for m in range(1, 9)] == [1, 1, 1, 2, 2, 2, 3, 3], "k_m for E_2")
    for m in range(1, 200):
        for al in (Fraction(2, 3), Fraction(1, 3), Fraction(5, 6), Fraction(7, 8)):
            require(ceil(m * al) <= (m * al).numerator // (m * al).denominator + 1, "(1.6)")
    # ramified base change: once good reduction is acquired the slope in the original differential is d/12 < base slope
    require(Fraction(5, 12) < Fraction(2, 3) and Fraction(6, 12) < Fraction(7, 8) and Fraction(9, 12) < Fraction(5, 4), "stable slopes are smaller on wild fibres")
    res["slopes"] = {k: fr(v) for k, v in slopes.items()}
    return res


def tanh_sinh_nodes(h, tmax=3.4):
    """Double-exponential nodes for integrals over [0, 1]: triples (u, 1 - u, weight)."""
    out = []
    n = int(tmax / h)
    for k in range(-n, n + 1):
        t = k * h
        s = math.pi / 2 * math.sinh(t)
        if s >= 0:
            e = math.exp(-2 * s)
            u, v = 1 / (1 + e), e / (1 + e)
        else:
            e = math.exp(2 * s)
            u, v = e / (1 + e), 1 / (1 + e)
        out.append((u, v, h * (math.pi / 2) * math.cosh(t) * 2 * u * v))
    return out


def sextic_mass(roots, nodes, box=4.0):
    """2 * integral over C of dA / prod |x - root| for a conjugation-stable root set (floats).

    The upper half of [-box, box]^2 is cut along the real and imaginary parts of the roots, so every singularity sits at
    a corner of a rectangle, where the double-exponential rule converges; offsets from a corner are formed without
    cancellation.  The exterior of the square is integrated in polar coordinates with r = R(theta) / t."""
    xcuts = sorted(set([-box, box] + [a.real for a in roots]))
    ycuts = sorted(set([0.0, box] + [a.imag for a in roots if a.imag > 0]))
    n = len(nodes)
    total = 0.0
    for x0, x1 in zip(xcuts, xcuts[1:]):
        for y0, y1 in zip(ycuts, ycuts[1:]):
            wx, wy = x1 - x0, y1 - y0
            tables = []
            for a in roots:
                if a.real == x0:
                    col = [wx * u for u, _, _ in nodes]
                elif a.real == x1:
                    col = [-wx * v for _, v, _ in nodes]
                else:
                    col = [(x0 + wx * u if u < 0.5 else x1 - wx * v) - a.real for u, v, _ in nodes]
                if a.imag == y0:
                    row = [wy * u for u, _, _ in nodes]
                elif a.imag == y1:
                    row = [-wy * v for _, v, _ in nodes]
                else:
                    row = [(y0 + wy * u if u < 0.5 else y1 - wy * v) - a.imag for u, v, _ in nodes]
                tables.append((col, row))
            acc = 0.0
            for i in range(n):
                inner = 0.0
                for j in range(n):
                    prod = 1.0
                    for col, row in tables:
                        prod *= math.hypot(col[i], row[j])
                    inner += nodes[j][2] / prod
                acc += nodes[i][2] * inner
            total += acc * wx * wy
    outer = 0.0
    coarse = nodes[::2] if len(nodes) > 60 else nodes
    scale = 2.0 if coarse is not nodes else 1.0
    for a, b in ((0, math.pi / 4), (math.pi / 4, math.pi / 2), (math.pi / 2, 3 * math.pi / 4), (3 * math.pi / 4, math.pi)):
        for u, _, w in coarse:
            th = a + (b - a) * u
            rad = box / max(abs(math.cos(th)), abs(math.sin(th)))
            direction = cmath.exp(1j * th)
            inner = 0.0
            for t, _, wt in coarse:
                if t < 1e-3:
                    continue                               # the integrand is O(t^3) there
                z = rad / t * direction
                prod = 1.0
                for root in roots:
                    prod *= abs(z - root)
                inner += wt * rad * rad / t ** 3 / prod
            outer += w * (b - a) * inner * scale * scale
    return 2 * (2 * total + 2 * outer), 4 * total, 4 * outer


def schur_cohn_outside(coeffs):
    """True when every zero of the real polynomial (constant term first) lies outside the closed unit disc."""
    p = [Fraction(c) for c in coeffs]
    while len(p) > 1:
        gamma = p[0] * p[0] - p[-1] * p[-1]
        if gamma <= 0:
            return False
        p = [p[0] * p[k] - p[-1] * p[len(p) - 1 - k] for k in range(len(p) - 1)]
    return p[0] != 0


def series_mul(a, b, order):
    out = [0] * order
    for i, x in enumerate(a[:order]):
        if x == 0:
            continue
        for j, y in enumerate(b[:order - i]):
            out[i + j] += x * y
    return out


W_HEAD = [1, 0, -1, 1, -9, -3, 11]                     # w(t) = -1/y on 11a1 from t^3 to t^9


def stage_p03():
    res = {}
    # ---- 11a1 ----
    model = (0, -1, 1, -10, -20)
    _, _, _, _, c4, c6, disc = b_invariants(model)
    require((c4, c6, disc) == (496, 20008, -(11 ** 5)) and math.gcd(math.gcd(c4, c6), disc) == 1, "11a1: c4, c6, Delta and their gcd")
    g2, g3 = Fraction(c4, 12), Fraction(c6, 216)
    require((g2, g3) == (Fraction(124, 3), Fraction(2501, 27)), "g2 = 124/3 and g3 = 2501/27")
    top = 64
    coeff = [None, g2 / 20, g3 / 28]
    for n in range(3, top + 1):
        coeff.append(Fraction(3, (2 * n + 3) * (n - 2)) * sum(coeff[i] * coeff[n - 1 - i] for i in range(1, n - 1)))
    require((coeff[1], coeff[2], coeff[3]) == (Fraction(31, 15), Fraction(2501, 756), Fraction(961, 675)), "A_1, A_2, A_3")
    order = 24                                             # the differential equation in u = z^2, cleared of poles
    pser = [Fraction(1), Fraction(0)] + [coeff[n] for n in range(1, order - 1)]         # u p = 1 + sum A_n u^(n+1)
    qser = [Fraction(-1), Fraction(0)] + [n * coeff[n] for n in range(1, order - 1)]    # u^2 dp/du
    lhs = [4 * c for c in series_mul(qser, qser, order)]
    cube = series_mul(series_mul(pser, pser, order), pser, order)
    rhs = [4 * cube[k] - (g2 * pser[k - 2] if k >= 2 else 0) - (g3 if k == 3 else 0) for k in range(order)]
    require(lhs == rhs, "the recurrence solves (p')^2 = 4 p^3 - g2 p - g3")
    ratio = Fraction(378, 2501)                            # r_1^6
    require(coeff[2] * ratio == Fraction(1, 2), "p_2 = 1/2")
    require((coeff[1] ** 3) * ratio ** 2 < Fraction(3, 5) ** 3, "p_1 < 3/5")
    pcube = [None] + [coeff[n] ** 3 * ratio ** (n + 1) for n in range(1, top + 1)]      # p_n^3
    require(all(coeff[n] > 0 and n ** 3 * pcube[n] <= 1 for n in range(1, top + 1)), "n p_n <= 1 for n <= 64")
    require(max(range(1, top + 1), key=lambda n: n ** 3 * pcube[n]) == 2 and 8 * pcube[2] == 1, "the largest n p_n is 2 p_2 = 1")
    harmonic = Fraction(0)
    for n in range(3, 600):
        harmonic += Fraction(1, n - 2)                     # H_{n-2}
        bound = Fraction(6 * n, (2 * n + 3) * (n - 2) * (n - 1)) * harmonic
        require(harmonic <= n - 2 and bound <= Fraction(6 * n, (2 * n + 3) * (n - 1)) <= 1, "the induction step for n p_n <= 1")
    require(all((2 * n + 1) * (n - 3) >= 0 for n in range(3, 600)), "6n <= (2n+3)(n-1) is (2n+1)(n-3) >= 0")
    qbounds = [1, Fraction(3, 5), Fraction(42, 55), Fraction(591, 1300), Fraction(6, 25), Fraction(3318, 23375)]
    qcube = lambda m: Fraction((m + 1) * (2 * m + 1), 3) ** 3 * pcube[m + 1]
    for m, bound in enumerate(qbounds, start=1):
        require(qcube(m) <= Fraction(bound) ** 3, f"q_{m} <= {bound}")
    require(qcube(1) == 1, "q_1 = 2 p_2 = 1 exactly")
    require(all(qcube(m) <= 1 for m in range(1, top)), "q_m <= 1 for m < 64")
    for m in range(2, 12):                                 # q_m = 2 p_{m+1} + sum p_i p_{m-i} in terms of the A_n
        direct = 2 * coeff[m + 1] + sum(coeff[i] * coeff[m - i] for i in range(1, m))
        require(direct == Fraction((m + 1) * (2 * m + 1), 3) * coeff[m + 1], "q_m = (m+1)(2m+1) p_{m+1} / 3")
    harmonic = sum(Fraction(1, k) for k in range(1, 6))
    for m in range(7, 600):
        harmonic += Fraction(1, m - 1)                     # H_{m-1}
        require(harmonic <= Fraction(m * (m - 1), 2 * (m + 1)), "H_{m-1} <= m(m-1)/(2(m+1)) for m >= 7")
        require(Fraction(2, m + 1) + 2 * harmonic / m <= 1, "tail bound for q_m, m >= 7")
    require(Fraction(729, 1000) ** 6 < ratio < Fraction(73, 100) ** 6, "729/1000 < r_1 < 73/100")
    require(2 * coeff[2] == 1 / ratio, "the s^3 coefficient of the order-three witness is -(2501/378) mu^6")
    r1 = float(ratio) ** (1 / 6)
    h_up, h_lo = math.log(2501 / 378) / 6, math.log(496 / 495) / 4
    require(abs(r1 - 0.729843399409409) < 1e-14 and abs(h_up - 0.314925289209672) < 1e-14, "r_1 and the scalar height")
    require(abs((495 / 496) ** 0.25 - 0.999495586220367) < 1e-14 and abs(h_lo - 0.000504541039059) < 1e-14, "ceiling and lower end on 11a1")
    require(h_up < math.log(1000 / 729) and abs(math.log(1000 / 729) - 0.3160815470) < 1e-9, "the endpoint moves from log(1000/729)")
    # integral witnesses x, -y, x^2 in t = -x/y: w = -1/y solves w = t^3 + a1 t w + a2 t^2 w + a3 w^2 + a4 t w^2 + a6 w^3
    a1, a2, a3, a4, a6 = model
    order = 40
    w = [0] * order
    for _ in range(order):
        w2 = series_mul(w, w, order)
        w3 = series_mul(w2, w, order)
        new = [0] * order
        for k in range(order):
            new[k] = ((1 if k == 3 else 0) + (a1 * w[k - 1] if k >= 1 else 0) + (a2 * w[k - 2] if k >= 2 else 0) + a3 * w2[k]
                      + (a4 * w2[k - 1] if k >= 1 else 0) + a6 * w3[k])
        if new == w:
            break
        w = new
    require(w[:3] == [0, 0, 0] and w[3] == 1 and all(isinstance(c, int) for c in w), "w(t) = t^3 + ... has integer coefficients")
    require(w[3:10] == W_HEAD, "first coefficients of w(t)")
    # ---- 277.a at (0, 0) ----
    hpoly = [1, 1, 1, 1]
    dpoly = [int(c) for c in padd(pmul(hpoly, hpoly), [0, -4, -4])]
    require(dpoly == [1, -2, -1, 4, 3, 2, 1], "D = H^2 - 4x^2 - 4x")
    require([int(c) for c in pmul([1, 1], [1, -3, 2, 2, 1, 1])] == dpoly, "D = (x + 1)(x^5 + x^4 + 2x^3 + 2x^2 - 3x + 1)")
    xs = sp.symbols("x")
    require(sp.discriminant(sum(c * xs ** k for k, c in enumerate(dpoly)), xs) == 2 ** 12 * 277, "Disc(D) = 2^12 * 277")
    top = 1100
    sq = [1] + [0] * top                                   # sqrt(D) from 2 D S' = D' S
    for n in range(top):
        acc = sum(dpoly[k] * (3 * k - 2 * n - 2) * sq[n + 1 - k] for k in range(1, 7) if n + 1 - k >= 0)
        require(acc % (2 * (n + 1)) == 0, "sqrt(D) has integer coefficients")
        sq[n + 1] = acc // (2 * (n + 1))
    require([sum(sq[i] * sq[k - i] for i in range(k + 1)) for k in range(40)] == dpoly + [0] * 33, "S^2 = D")
    lin = [1, -1, -1, 1]
    require(all((sq[k] + (lin[k] if k < 4 else 0)) % 2 == 0 for k in range(top + 1)), "G = (1 - x - x^2 + x^3 + S)/2 is integral")
    gs = [(sq[k] + (lin[k] if k < 4 else 0)) // 2 for k in range(top + 1)]
    require(gs[:6] == [1, -1, -1, 1, 1, 2], "G = 1 - x - x^2 + x^3 + x^4 + 2x^5 + ...")
    g2s = [gs[k] - (gs[k - 1] if k >= 1 else 0) - (gs[k - 2] if k >= 2 else 0) + (gs[k - 3] if k >= 3 else 0) + (1 if k in (4, 5) else 0)
           for k in range(top + 1)]
    require(g2s[:60] == [sum(gs[i] * gs[k - i] for i in range(k + 1)) for k in range(60)], "G^2 = (1 - x - x^2 + x^3) G + x^4 (1 + x)")
    y = [gs[k] - (1 if k == 0 else 0) - (1 if k == 3 else 0) for k in range(60)]
    eq = [sum(y[i] * y[k - i] for i in range(k + 1)) + sum(hpoly[i] * y[k - i] for i in range(min(k, 3) + 1)) + (1 if k in (1, 2) else 0)
          for k in range(60)]
    require(eq == [0] * 60 and y[0] == 0, "y = G - 1 - x^3 is the branch through (0, 0)")
    num, den = 19, 40                                      # mu
    def normalised_max(series, upto):
        best, where = Fraction(0), 0
        for j in range(1, upto + 1):
            val = Fraction(abs(series[j]) * num ** j, den ** j)
            if val > best:
                best, where = val, j
        return best, where
    gs4 = gs[:4] + [gs[4] + 1] + gs[5:]
    require(normalised_max(gs, 531) == (Fraction(19, 40), 1), "max |G_j| mu^j = 19/40 below the Cauchy threshold")
    require(normalised_max(gs4, 531) == (Fraction(19, 40), 1), "max |(G + x^4)_j| mu^j = 19/40 below the Cauchy threshold")
    require(normalised_max(g2s, 1063) == (Fraction(19, 20), 1), "max |(G^2)_j| mu^j = 19/20 below the Cauchy threshold")
    rho = Fraction(951, 2000)
    require(Fraction(num, den) / rho == Fraction(950, 951), "mu / rho = 950/951")
    require(schur_cohn_outside([c * rho ** k for k, c in enumerate(dpoly)]), "every root of D has modulus above 951/2000")
    require(not schur_cohn_outside([c * Fraction(476, 1000) ** k for k, c in enumerate(dpoly)]), "control: a root of D lies inside 0.476")
    s_lin = sum(rho ** k for k in range(4))
    s_d = sum(abs(c) * rho ** k for k, c in enumerate(dpoly))
    require(Fraction(7, 2) - s_lin > 0 and s_d < (Fraction(7, 2) - s_lin) ** 2, "|G| < 7/4 on |x| = 951/2000")
    q = Fraction(950, 951)
    require(Fraction(7, 4) * q ** 532 <= 1 < Fraction(7, 4) * q ** 531, "the Cauchy threshold for G is exactly 532")
    require(Fraction(49, 16) * q ** 1064 <= 1 < Fraction(49, 16) * q ** 1063, "the Cauchy threshold for G^2 is exactly 1064")
    require(abs(math.log(40 / 19) - 0.744440474947496) < 1e-14 and math.log(40 / 19) < math.log(8), "log(40/19) improves log 8")
    mp.mp.dps = 30
    roots = [complex(r) for r in mp.polyroots(list(reversed(dpoly)), maxsteps=200, extraprec=200)]
    roots = [complex(r.real, 0.0) if abs(r.imag) < 1e-12 else r for r in roots]
    rho0 = min(abs(r) for r in roots)
    require(float(rho) < rho0 < 0.476 and abs(rho0 - 0.4755140342) < 1e-9, "the nearest branch point has modulus 0.47551403")
    # A scalar chart x = mu s needs mu <= rho0 at every infinite place: G(mu s)(1 + L s) keeps the branch point of sqrt(D),
    # so its coefficients are unbounded for mu > rho0.  The scalar class is therefore settled to within 0.0011.
    require(math.log(1000 / 476) < -math.log(rho0) < math.log(40 / 19) and math.log(40 / 19) + math.log(rho0) < 1.1e-3,
            "scalar class on 277.a: -log(rho0) <= h <= log(40/19)")
    # scalar chart: S, T, U from the Laurent coefficients of G
    mu, big_s, big_l, big_k, sv = sp.symbols("mu S L K s")
    qv = sp.symbols("q1:6")
    def witness(xser):
        """Coefficients of s^-4 .. s^1 of mu^4 G(x)/x^4 + L mu^3 G(x)/x^3 + K for x = mu s (1 + xser)."""
        order = 6
        unit = [sp.Integer(1)] + list(xser)[:order - 1]    # x / (mu s)
        def mul(a, b):
            return [sp.expand(sum(a[i] * b[k - i] for i in range(k + 1))) for k in range(order)]
        inv = [sp.Integer(1)] + [sp.Integer(0)] * (order - 1)
        for k in range(1, order):
            inv[k] = sp.expand(-sum(unit[i] * inv[k - i] for i in range(1, k + 1)))
        powers = [[sp.Integer(1)] + [sp.Integer(0)] * (order - 1)]
        for _ in range(5):
            powers.append(mul(powers[-1], unit))
        gx = [sp.Integer(0)] * order                       # G(x(s)) in powers of s
        for j in range(order):
            for k in range(order - j):
                gx[j + k] += gs[j] * mu ** j * powers[j][k]
        inv3 = mul(mul(inv, inv), inv)
        inv4 = mul(inv3, inv)
        four = mul(gx, inv4)                               # s^4 mu^4 G / x^4
        three = mul(gx, inv3)                              # s^3 mu^3 G / x^3
        out = [sp.expand(four[k] + (big_l * three[k - 1] if k >= 1 else 0)) for k in range(order)]
        out[4] += big_k
        return out                                         # out[k] is the coefficient of s^(k-4)
    plain = witness([0] * 5)
    lsol = sp.solve(sp.Eq(plain[1], big_s), big_l)[0]
    require(sp.expand(plain[2].subs(big_l, lsol) + big_s * mu + 2 * mu ** 2) == 0, "scalar chart: 2 mu^2 + S mu + T = 0")
    require(sp.expand(plain[5].subs(big_l, lsol) - 3 * mu ** 5 - big_s * mu ** 4) == 0, "scalar chart: 3 mu^5 + S mu^4 - U = 0")
    general = witness(qv)
    lsol = sp.solve(sp.Eq(general[1], big_s), big_l)[0]
    tcoef = sp.expand(general[2].subs(big_l, lsol))
    vcoef = sp.expand(general[3].subs(big_l, lsol))
    ucoef = sp.expand(general[5].subs(big_l, lsol))
    q1, q2, q3, q4, q5 = qv
    require(sp.expand(tcoef - (-big_s * mu - 3 * big_s * q1 - 2 * mu ** 2 - 4 * mu * q1 - 2 * q1 ** 2 - 4 * q2)) == 0, "the formula for T under a nonlinear chart")
    require(sp.diff(ucoef, q5) == -4 and sp.expand(ucoef.subs({q1: 0, q2: 0, q3: 0, q4: 0, q5: 0}) - 3 * mu ** 5 - big_s * mu ** 4) == 0, "the shape of U")
    choice = {big_s: 0, q1: 0, q3: 0, q4: 0, q2: -mu ** 2 / 2, q5: 3 * mu ** 5 / 4}
    require([sp.expand(e.subs(choice)) for e in (tcoef, vcoef, ucoef)] == [0, 0, 0], "S = T = V = U = 0 for every mu")
    # the mass of theta = dx / (2y + H)
    b0 = Fraction(4372893949789, 500000000000)
    pieces = [Fraction(908747151212, 10 ** 12), Fraction(7786704698029, 10 ** 12), Fraction(50336050337, 10 ** 12)]
    require(sum(pieces) == b0 and fr(b0) == "4372893949789/500000000000", "the three pieces add up to B_0 exactly")
    mass, inside, outside = sextic_mass(roots, tanh_sinh_nodes(1 / 12))
    coarse = sextic_mass(roots, tanh_sinh_nodes(1 / 8))[0]
    require(abs(mass - coarse) < 5e-7 and abs(mass - 7.0814226) < 2e-6, "numerical mass, two step sizes")
    require(mass < float(b0) and inside < float(pieces[0] + pieces[1]) and outside < float(pieces[2]), "the mass is below B_0, piece by piece")
    # injectivity radius and the lower endpoint
    alpha = sp.nsolve(8 * xs ** 3 - 14 * xs ** 2 + 9 * xs - 1, xs, 0.14)
    alpha = float(alpha)
    bound = lambda r: 2 * r / (1 - 2 * r) + 2 * r / ((1 - r) * (1 - 2 * r) ** 2)
    require(abs(alpha - 0.1386429114243880) < 1e-15 and abs(bound(alpha) - 1) < 1e-12, "alpha is the root of 8a^3 - 14a^2 + 9a - 1")
    rpoly = sp.Poly(8 * xs ** 3 - 14 * xs ** 2 + 9 * xs - 1, xs)
    require(sp.Poly(sp.expand(2 * xs * (1 - xs) * (1 - 2 * xs) + 2 * xs - (1 - xs) * (1 - 2 * xs) ** 2), xs) == rpoly, "the cubic is the bound set equal to one")
    require(rpoly.count_roots(0, sp.Rational(1, 2)) == 1, "one root in (0, 1/2)")
    radius = math.sqrt(float(b0)) / (alpha * math.sqrt(math.pi))
    low = math.log(alpha * math.sqrt(math.pi / float(b0)))
    require(abs(radius - 12.03446710836776) < 1e-12 and abs(low + 2.487774791764291) < 1e-13, "R_(2,infinity) and the lower endpoint")
    star = (2 - math.sqrt(2)) / 4                          # where 4r(1-r)/(1-2r)^2 = 1
    for r in (Fraction(1, 16), Fraction(1, 8), Fraction(139, 1000), Fraction(146, 1000)):
        require(distortion(r)[4] == 4 * r * (1 - r) / (1 - 2 * r) ** 2 and distortion(r)[4] < bound(float(r)), "the sharp distortion is below the response's bound")
    require(alpha < star and distortion(Fraction(146, 1000))[4] < 1 < distortion(Fraction(147, 1000))[4], "the sharp injectivity radius exceeds alpha")
    low_star = math.log(star * math.sqrt(math.pi / float(b0)))
    low_lean = math.log(math.sqrt(math.pi / float(b0)) / 16)
    low_mass = math.log(star * math.sqrt(math.pi / mass))
    require(low_lean < low < low_star < low_mass < 0 < math.log(40 / 19), "ordering of the lower endpoints")
    require(abs(low_star + 2.433015516) < 1e-9 and abs(low_lean + 3.284509880) < 1e-9 and abs(low_mass + 2.3274668) < 1e-6, "values of the lower endpoints")
    require(abs(low_lean + math.log(256 / math.pi) / 2 + math.log(float(b0)) / 2) < 1e-12, "the radius 1/16 is the constant of the ring statement")
    # Wave 11 certified 1572859/250000 <= ||theta||^2 <= 2099977/250000 for the same form: its upper end is below B_0.
    w11_lo, w11_hi = Fraction(1572859, 250000), Fraction(2099977, 250000)
    require(float(w11_lo) < mass < float(w11_hi) and w11_hi < b0, "the numerical mass lies in the Wave 11 interval, whose upper end is below B_0")
    low_w11 = math.log(star * math.sqrt(math.pi / float(w11_hi)))
    require(low_star < low_w11 < low_mass and abs(low_w11 + 2.412839792) < 1e-8, "lower endpoint with the Wave 11 mass bound")
    res["11a1"] = {"r1": round(r1, 15), "bracket": [round(h_lo, 15), round(h_up, 15)], "A_checked": 64}
    res["277a"] = {"upper": round(math.log(40 / 19), 15), "lower_response": round(low, 12), "lower_sharp_radius": round(low_star, 6),
                   "lower_lean_radius": round(low_lean, 6), "lower_sharp_radius_numeric_mass": round(low_mass, 5),
                   "lower_sharp_radius_w11_mass": round(low_w11, 6),
                   "mass_numeric": round(mass, 6), "mass_box": round(inside, 6), "mass_exterior": round(outside, 6), "B0": fr(b0),
                   "nearest_branch_point": round(rho0, 10), "series_order": top,
                   "scalar_bracket": [round(-math.log(rho0), 6), round(math.log(40 / 19), 6)]}
    return res


# The chart of W13-P04: U = 1 + 10^-6 sum (A_n + i B_n) s^n, the three witness parameters and the free constants.
T1_PAIRS = [(22295, -105802), (-102791, -115901), (-91490, 12677), (-40062, -5267), (33774, -1630), (43336, 29407),
            (-159348, 42200), (9774, 48464), (-8869, 13081), (-26149, 29077), (32094, 1385), (551, 11901), (49523, 3793),
            (18921, 3555), (-29360, -15500), (9749, 1766), (-9887, -42604), (-12293, -12739), (4436, 30845), (-3259, -5575)]
T1_ALPHA, T1_BETA, T1_GAMMA = (-1039477, 84952), (835464, 667533), (-789710, 785535)
T1_M = Fraction(54191, 20000)
T1_C2 = (Fraction(216278996179, 10 ** 12), Fraction(11825985559, 50000000000))
T1_C3 = (Fraction(58811732937377711, 500000000000000000), Fraction(-31628993227582691, 100000000000000000))
T1_C4 = (Fraction(-1982960259419893545221967, 10 ** 24), Fraction(-111321064201750247629007, 10 ** 24))


def t1_head(bits, top):
    """Constrained numerator coefficients of the three witnesses through s^top, in fixed point with `bits` fractional bits.

    X = mu^2 s^2 p(z), Y = -mu^3 s^3 p'(z)/2 for z = mu s / U(s) on y^2 = x^3 - 2x satisfy s X' = 2X - 2 D Y with
    D = (s/U)' and Y^2 = X^3 - 2 M s^4 X, which give (n+1) X_n = a_n - c_n and 2 Y_n = a_n - (n-2) X_n.
    Returns three dictionaries n -> (re, im): [s^n] X, [s^n](Y + alpha s X), [s^n](X^2 + beta s Y + gamma s^2 X)."""
    one = 1 << bits
    fix = lambda num, den=10 ** 6: (num << bits) // den
    u = [(one, 0)] + [(fix(a), fix(b)) for a, b in T1_PAIRS]
    al, be, ga = [(fix(a), fix(b)) for a, b in (T1_ALPHA, T1_BETA, T1_GAMMA)]
    mfix = fix(T1_M.numerator, T1_M.denominator)
    vr, vi = [one], [0]                                    # V = 1/U
    for n in range(1, top + 1):
        ar = ai = 0
        for i in range(1, min(n, 20) + 1):
            ur, ui = u[i]
            ar += ur * vr[n - i] - ui * vi[n - i]
            ai += ur * vi[n - i] + ui * vr[n - i]
        vr.append(-(ar >> bits))
        vi.append(-(ai >> bits))
    dr = [(n + 1) * vr[n] for n in range(top + 1)]         # D = (s V)'
    di = [(n + 1) * vi[n] for n in range(top + 1)]
    xr, xi, yr, yi, qr, qi = [one], [0], [one], [0], [one], [0]     # Q = X^2
    for n in range(1, top + 1):
        ar = ai = 0
        for i in range(1, n + 1):
            ar += dr[i] * yr[n - i] - di[i] * yi[n - i]
            ai += dr[i] * yi[n - i] + di[i] * yr[n - i]
        ar, ai = -2 * (ar >> bits), -2 * (ai >> bits)
        sr = si = tr = ti = wr = wi = 0
        for i in range(1, n):
            a, b, c, d = xr[i], xi[i], xr[n - i], xi[n - i]
            sr += a * c - b * d
            si += a * d + b * c
            a, b = qr[i], qi[i]
            tr += a * c - b * d
            ti += a * d + b * c
            a, b, c, d = yr[i], yi[i], yr[n - i], yi[n - i]
            wr += a * c - b * d
            wi += a * d + b * c
        sr, si, tr, ti, wr, wi = sr >> bits, si >> bits, tr >> bits, ti >> bits, wr >> bits, wi >> bits
        cr, ci = sr + tr - wr, si + ti - wi
        if n >= 4:
            cr -= 2 * ((mfix * xr[n - 4]) >> bits)
            ci -= 2 * ((mfix * xi[n - 4]) >> bits)
        xr.append((ar - cr) // (n + 1))
        xi.append((ai - ci) // (n + 1))
        yr.append((ar - (n - 2) * xr[n]) >> 1)
        yi.append((ai - (n - 2) * xi[n]) >> 1)
        qr.append(2 * xr[n] + sr)
        qi.append(2 * xi[n] + si)
    mul = lambda p, q: ((p[0] * q[0] - p[1] * q[1]) >> bits, (p[0] * q[1] + p[1] * q[0]) >> bits)
    two, three, four = {}, {}, {}
    for n in range(1, top + 1):
        two[n] = (xr[n], xi[n])
        t = mul(al, (xr[n - 1], xi[n - 1]))
        three[n] = (yr[n] + t[0], yi[n] + t[1])
        t = mul(be, (yr[n - 1], yi[n - 1]))
        s = mul(ga, (xr[n - 2], xi[n - 2])) if n >= 2 else (0, 0)
        four[n] = (qr[n] + t[0] + s[0], qi[n] + t[1] + s[1])
    return two, three, four


def stage_p04():
    res = {}
    # 1. Transfer between y^2 = x^3 - x and y^2 = x^3 - 2x.
    for a4, c4 in ((-1, 48), (-2, 96)):
        require(b_invariants((0, 0, 0, a4, 0))[4] == c4, "c4(E_a) = 48a")
    old, new, ceiling = Fraction(6751, 2500), T1_M, Fraction(495, 96)
    require(ceiling == Fraction(165, 32) and new - old == Fraction(183, 20000) and old < new < ceiling, "the lower endpoint moves by 183/20000")
    require(96 * new == Fraction(162573, 625) == 48 * (2 * new) and 96 * old == Fraction(162024, 625), "scale-invariant products")
    require([2 * v for v in (Fraction(251, 100), old, new, ceiling)] == [Fraction(251, 50), Fraction(6751, 1250), Fraction(54191, 10000), Fraction(495, 48)], "transfer table")
    roots4 = [float(v) ** 0.25 for v in (new, ceiling, 2 * new, 2 * ceiling)]
    printed = [1.282993016300066, 1.506896733546502, 1.525744423482841, 1.792012317107860]
    require(all(abs(a - b) < 1e-14 for a, b in zip(roots4, printed)), "fourth roots")
    # 2. Weierstrass coefficients of y^2 = x^3 - 2x (g2 = 8, g3 = 0) and their majorant.
    e = [None, Fraction(2, 5)]
    for j in range(2, 121):
        e.append(Fraction(3, (4 * j + 1) * (2 * j - 3)) * sum(e[l] * e[j - l] for l in range(1, j)))
    require(e[1] == Fraction(8, 20) and e[2] == Fraction(4, 75) == Fraction(8 ** 2, 1200), "e_1 = g2/20 and e_2 = g2^2/1200")
    require(all(0 < e[j] <= Fraction(39, 10) * (4 * j - 1) / Fraction(22) ** j for j in range(1, 121)), "0 < e_j <= (39/10)(4j-1) 22^-j")
    for j in range(2, 200):
        require(3 * sum((4 * l - 1) * (4 * j - 4 * l - 1) for l in range(1, j)) == (j - 1) * (8 * j * j - 4 * j + 3), "the sum identity of the induction")
        lhs = 39 * (j - 1) * (8 * j * j - 4 * j + 3)
        rhs = 10 * (4 * j - 1) * (4 * j + 1) * (2 * j - 3)
        require(rhs - lhs == 8 * j ** 3 - 12 * j * j - 293 * j + 147 and (j < 7 or rhs >= lhs), "the induction step reduces to the cubic")
    require(8 * 343 - 12 * 49 - 293 * 7 + 147 == 252 and all(24 * j * j - 24 * j - 293 > 0 for j in range(7, 200)), "the cubic is positive and increasing from j = 7")
    # 3. Exact Gaussian-rational low orders: the free constants and the largest constrained coefficient.
    gz = lambda p: (Fraction(p[0], 10 ** 6), Fraction(p[1], 10 ** 6))
    gmul = lambda p, q: (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
    gadd = lambda p, q: (p[0] + q[0], p[1] + q[1])
    zero, onec = (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))
    def smul(a, b):
        out = [zero] * 5
        for i in range(5):
            for k in range(5 - i):
                out[i + k] = gadd(out[i + k], gmul(a[i], b[k]))
        return out
    useries = [onec] + [gz(p) for p in T1_PAIRS[:4]]
    al, be, ga = gz(T1_ALPHA), gz(T1_BETA), gz(T1_GAMMA)
    xs_ = smul(useries, useries)
    ys_ = smul(xs_, useries)
    xs_[4] = gadd(xs_[4], (e[1] * T1_M, Fraction(0)))        # X = U^2 + e_1 M s^4 + O(s^8)
    ys_[4] = gadd(ys_[4], (-e[1] * T1_M, Fraction(0)))       # Y = U^3 - e_1 M s^4 + O(s^8)
    x2s = smul(xs_, xs_)
    get = lambda series, k: series[k] if k >= 0 else zero
    three = [gadd(ys_[n], gmul(al, get(xs_, n - 1))) for n in range(5)]
    four = [gadd(gadd(x2s[n], gmul(be, get(ys_, n - 1))), gmul(ga, get(xs_, n - 2))) for n in range(5)]
    neg = lambda p: (-p[0], -p[1])
    require(neg(xs_[2]) == T1_C2 and neg(three[3]) == T1_C3 and neg(four[4]) == T1_C4, "c_2, c_3, c_4 cancel the free coefficients exactly")
    norm = lambda p: p[0] * p[0] + p[1] * p[1]
    require(norm(three[1]) == Fraction(49998503029, 50000000000) and three[1] == (Fraction(-972592, 10 ** 6), Fraction(-232454, 10 ** 6)), "|3 u_1 + alpha|^2")
    require(useries[1] != zero, "u_1 is not zero: the chart is not equivariant under [-1]")
    # 4. The head through s^280 at two fixed-point precisions.
    top, lo_bits, hi_bits = 280, 320, 448
    low, high = t1_head(lo_bits, top), t1_head(hi_bits, top)
    shift = hi_bits - lo_bits
    drift = max(max(abs((a[n][0] << shift) - b[n][0]), abs((a[n][1] << shift) - b[n][1])) for a, b in zip(low, high) for n in range(1, top + 1))
    require(drift.bit_length() <= hi_bits - 200, "the two precisions agree to 2^-200")
    unit = Fraction(1, 1 << hi_bits)
    exact = {0: xs_, 1: three, 2: four}
    for k in range(3):
        for n in range(1, 5):
            got = high[k][n]
            require(abs(got[0] * unit - exact[k][n][0]) < Fraction(1, 2 ** 300) and abs(got[1] * unit - exact[k][n][1]) < Fraction(1, 2 ** 300),
                    "the recurrence reproduces the exact low orders")
    scale2 = 1 << (2 * hi_bits)
    sizes = []
    for k in range(3):
        for n in range(1, top + 1):
            if n != k + 2:                                     # the coefficient cancelled by the free constant
                sizes.append((Fraction(high[k][n][0] ** 2 + high[k][n][1] ** 2, scale2), k + 2, n))
    sizes.sort(reverse=True)
    require(sizes[0][1:] == (3, 1) and abs(sizes[0][0] - Fraction(49998503029, 50000000000)) < Fraction(1, 2 ** 300), "the largest squared modulus is 49998503029/50000000000")
    require(sizes[1][0] < sizes[0][0] < 1 and len(sizes) == 3 * top - 3, "every constrained coefficient through s^280 is below one")
    late = max(v for v, _, n in sizes if n > 200)
    require(late < Fraction(1, 10 ** 6), "coefficients beyond s^200 are below 10^-3")
    res["head"] = {"orders": top, "constrained": len(sizes), "largest_sq": round(float(sizes[0][0]), 11), "second_sq": round(float(sizes[1][0]), 11),
                   "second_at": list(sizes[1][1:]), "above_0.9": sum(1 for v, _, _ in sizes if v > Fraction(81, 100)),
                   "precision_agreement_bits": hi_bits - drift.bit_length()}
    # 5. Contour |s| = 41/40: zero-freeness, the majorant and the mean Cauchy bound for the tail.
    r = 41 / 40
    uc = [1 + 0j] + [complex(a, b) / 1e6 for a, b in T1_PAIRS]
    g1 = sum(n * abs(uc[n]) * r ** n for n in range(1, 21))
    g2 = sum(n * n * abs(uc[n]) * r ** n for n in range(1, 21))
    arcs = 16384
    dth = 2 * math.pi / arcs
    vals = []
    for k in range(arcs):
        s = r * cmath.exp(1j * dth * k)
        acc = 0j
        for c in reversed(uc):
            acc = acc * s + c
        vals.append(acc)
    vals.append(vals[0])
    umax = max(abs(v) for v in vals) + g1 * dth                 # sup of |U| on the contour, not only at the nodes
    slack = 1e-12
    e_re = g2 * dth * dth / 8 + slack                         # a function with |g''| <= G stays above min(ends) - G h^2 / 8
    e_ab = (2 * umax * g2 + 2 * g1 * g1) * dth * dth / 8 + slack
    re_min = min(v.real for v in vals) - e_re
    lo_all = math.sqrt(min(abs(v) ** 2 for v in vals) - e_ab)
    hi_all = math.sqrt(max(abs(v) ** 2 for v in vals) + e_ab)
    require(re_min >= 12525261 / 20000000 and lo_all >= 31633087 / 50000000 and hi_all <= 157058169 / 100000000, "the printed enclosures of U hold on the contour")
    require(re_min > 0.6377 and lo_all > 0.6441 and hi_all < 1.5592, "sharper enclosures of U")
    radius = Fraction(41, 40)
    q_printed = T1_M * radius ** 4 / (22 * Fraction(31633087, 50000000) ** 4)
    require(q_printed <= Fraction(84856217, 100000000) < 1 and Fraction(84856217, 100000000) - q_printed < Fraction(1, 10 ** 8), "q <= 0.84856217 from the printed lower bound")
    s1 = lambda q: q * (3 + q) / (1 - q) ** 2                 # sum (4j-1) q^j
    s2 = lambda q: 8 * q * (1 + q) / (1 - q) ** 3 - 6 * q / (1 - q) ** 2 + q / (1 - q)      # sum (2j-1)(4j-1) q^j
    for q in (Fraction(1, 5), Fraction(3, 4)):
        require(abs(sum((4 * j - 1) * q ** j for j in range(1, 400)) - s1(q)) < Fraction(1, 10 ** 20), "closed form of sum (4j-1) q^j")
        require(abs(sum((2 * j - 1) * (4 * j - 1) * q ** j for j in range(1, 400)) - s2(q)) < Fraction(1, 10 ** 20), "closed form of sum (2j-1)(4j-1) q^j")
    mval = float(T1_M)
    mods = [abs(complex(*map(float, c))) for c in (T1_C2, T1_C3, T1_C4)]
    amod, bmod, gmod = [abs(complex(*p)) / 1e6 for p in (T1_ALPHA, T1_BETA, T1_GAMMA)]
    totals, qmax = [0.0, 0.0, 0.0], 0.0
    for k in range(arcs):
        a2, b2 = abs(vals[k]) ** 2, abs(vals[k + 1]) ** 2
        lo, hi = math.sqrt(min(a2, b2) - e_ab), math.sqrt(max(a2, b2) + e_ab)
        q = mval * r ** 4 / (22 * lo ** 4)
        qmax = max(qmax, q)
        xb = hi ** 2 + lo ** 2 * 3.9 * s1(q)
        yb = hi ** 3 + lo ** 3 * 3.9 * s2(q)
        totals[0] += xb + mods[0] * r ** 2
        totals[1] += yb + amod * r * xb + mods[1] * r ** 3
        totals[2] += xb * xb + bmod * r * yb + gmod * r * r * xb + mods[2] * r ** 4
    tails = [t / arcs / r ** 281 * (1 + 1e-9) for t in totals]
    require(qmax < 0.79 < 84856217 / 100000000 and 22 * qmax < 22, "the Weierstrass expansion converges on the closed disc")
    require(max(tails) < 0.32 < 81646849 / 100000000 < 1, "the mean Cauchy bound beyond s^280 is below the printed 0.81646849")
    res["contour"] = {"arcs": arcs, "re_U_min": round(re_min, 6), "abs_U": [round(lo_all, 6), round(hi_all, 6)], "q_max": round(qmax, 6),
                      "tail_bounds": [round(t, 6) for t in tails]}
    # 6. The ceiling identity through s^4 and the 4-jet point.
    u1, u2, u3, u4, als, bes, gas, ms, sv = sp.symbols("u1 u2 u3 u4 alpha beta gamma M s")
    upoly = 1 + u1 * sv + u2 * sv ** 2 + u3 * sv ** 3 + u4 * sv ** 4
    trunc = lambda expr: [sp.expand(expr).coeff(sv, k) for k in range(5)]
    xc = trunc(upoly ** 2 + sp.Rational(2, 5) * ms * sv ** 4)
    yc = trunc(upoly ** 3 - sp.Rational(2, 5) * ms * sv ** 4)
    x2c = trunc(sum(xc[k] * sv ** k for k in range(5)) ** 2)
    eps = [None] + [sp.expand(yc[n] + als * xc[n - 1]) for n in range(1, 5)]
    dlt = [None] + [sp.expand(x2c[n] + bes * yc[n - 1] + (gas * xc[n - 2] if n >= 2 else 0)) for n in range(1, 4)]
    a_, x3, x4 = xc[1], xc[3], xc[4]
    b_ = eps[2] - a_ * eps[1]
    w_ = 4 * b_ + 3 * a_ ** 2
    tau = 2 * eps[1] - sp.Rational(3, 2) * a_
    theta = dlt[3] - dlt[1] * b_ - a_ * dlt[2]
    ident = 3 * x4 - 2 * eps[4] + (w_ * (4 * eps[2] + a_ ** 2) - 4 * eps[2] * a_ ** 2) / 48 + sp.Rational(5, 6) * x3 * tau + tau * theta / 12
    require(sp.expand(ident - 2 * ms) == 0, "the identity for 2M in the low coefficients")
    require(sp.expand(theta - (2 * x3 - a_ * (2 * b_ + a_ ** 2))) == 0, "the compatibility relation theta = 2 x_3 - a (2b + a^2)")
    require(Fraction(3) + 2 + Fraction(11 * 5 + 4, 48) + Fraction(5, 6) * Fraction(7, 2) + Fraction(1, 12) * Fraction(7, 2) * 4 == Fraction(165, 16), "the bound 165/16")
    r3 = sp.sqrt(3)
    pa, pe1, pe2, px3, px4, pe4, pd1, pd2, pd3 = 1 - r3, 1, -1, 1, 1, -1, 1, 1, 1
    pb = pe2 - pa * pe1
    pw = 4 * pb + 3 * pa ** 2
    ptau = 2 * pe1 - sp.Rational(3, 2) * pa
    ptheta = pd3 - pd1 * pb - pa * pd2
    m4 = sp.simplify((3 * px4 - 2 * pe4 + (pw * (4 * pe2 + pa ** 2) - 4 * pe2 * pa ** 2) / 48 + sp.Rational(5, 6) * px3 * ptau + ptau * ptheta / 12) / 2)
    require(sp.simplify(m4 - (73 + 14 * r3) / 24) == 0 and abs(float(m4) - 4.052029637748512) < 1e-14, "the 4-jet point has M = (73 + 14 sqrt 3)/24")
    require(sp.simplify(2 * pb + pa ** 2) == 0 and sp.simplify(ptheta - 2 * px3) == 0 and abs(float(pa)) < 1, "the 4-jet point satisfies the compatibility relation")
    require(float(new) < math.e < float(ceiling) and float(new) < float(m4) < float(ceiling), "e and the 4-jet value lie inside the bracket")
    # 7. Lemniscatic periods.
    mp.mp.dps = 30
    gam = mp.gamma(mp.mpf(1) / 4)
    omega = gam ** 2 / (2 ** mp.mpf("1.75") * mp.sqrt(mp.pi))
    direct = mp.quad(lambda t: 2 / mp.sqrt(t ** 4 + 3 * mp.sqrt(2) * t * t + 4), [0, 1, mp.inf])      # x = sqrt 2 + t^2 in int dx / sqrt(x^3 - 2x)
    require(abs(omega - direct) < mp.mpf("1e-20") and abs(omega - mp.mpf("2.2048787979931655")) < mp.mpf("1e-15"), "the real period of y^2 = x^3 - 2x")
    require(abs(omega ** 4 - gam ** 8 / (128 * mp.pi ** 2)) < mp.mpf("1e-25") and abs(omega ** 4 - mp.mpf("23.63409001615423")) < mp.mpf("1e-13"), "Omega^4")
    require(abs(omega ** 2 - mp.mpf("4.861490513839787")) < mp.mpf("1e-14"), "the lattice area")
    per = omega ** 4 / (2 * mp.pi * mp.sqrt(2))
    require(abs(per - mp.mpf("2.659769607383677")) < mp.mpf("1e-14") and per < mp.mpf(6751) / 2500 < mp.mpf(54191) / 20000, "the period formula is below both certificates")
    require(abs(omega ** 2 / mp.sqrt(mp.pi) - mp.mpf("2.742802308424637")) < mp.mpf("1e-14"), "area over sqrt pi")
    res["periods"] = {"Omega_2": float(omega), "period_formula": float(per)}
    res["endpoints"] = {"M2": [fr(new), fr(ceiling)], "M1": [fr(2 * new), fr(2 * ceiling)], "gain": fr(new - old)}
    return res


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


def eta_product_11(limit):
    """Coefficients c[n], n <= limit, of q prod (1 - q^n)^2 (1 - q^(11n))^2, by Euler's pentagonal series."""
    def pentagonal(step):
        terms, k = [(0, 1)], 1
        while step * k * (3 * k - 1) // 2 <= limit:
            sign = -1 if k % 2 else 1
            terms.append((step * k * (3 * k - 1) // 2, sign))
            if step * k * (3 * k + 1) // 2 <= limit:
                terms.append((step * k * (3 * k + 1) // 2, sign))
            k += 1
        return terms

    series = [0] * limit
    series[0] = 1
    for step in (1, 1, 11, 11):
        new = [0] * limit
        for e, sign in pentagonal(step):
            if sign == 1:
                for i in range(limit - e):
                    new[i + e] += series[i]
            else:
                for i in range(limit - e):
                    new[i + e] -= series[i]
        series = new
    return [0] + series                                    # the factor q


QUINTIC = [3, 13, -15, -18, -1, 1]                         # x^5 - x^4 - 18x^3 - 15x^2 + 13x + 3, constant term first


def quintic_mulmod(u, v, p):
    """Product in F_p[x]/(h), elements as length-5 coefficient lists."""
    raw = [0] * 9
    for i, ui in enumerate(u):
        if ui:
            for j, vj in enumerate(v):
                raw[i + j] += ui * vj
    for top in range(8, 4, -1):
        c = raw[top] % p
        if c:
            for j in range(5):
                raw[top - 5 + j] -= c * QUINTIC[j]
        raw[top] = 0
    return [c % p for c in raw[:5]]


def quintic_powmod(u, e, p):
    out = [1, 0, 0, 0, 0]
    while e:
        if e & 1:
            out = quintic_mulmod(out, u, p)
        u = quintic_mulmod(u, u, p)
        e >>= 1
    return out


def quintic_eval(poly, u, mod):
    """poly(u) in (Z/mod)[x]/(h) for a coefficient list poly (constant term first)."""
    out = [0] * 5
    for c in reversed(poly):
        out = quintic_mulmod(out, u, mod)
        out[0] = (out[0] + c) % mod
    return out


def polygcd_degree(a, b, p):
    """Degree of gcd over F_p (coefficient lists, constant term first)."""
    def trim(c):
        c = [x % p for x in c]
        while c and c[-1] == 0:
            c.pop()
        return c

    a, b = trim(a), trim(b)
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            factor = a[-1] * inv % p
            shift = len(a) - len(b)
            for i, c in enumerate(b):
                a[i + shift] = (a[i + shift] - factor * c) % p
            a = trim(a)
            if not a:
                break
        a, b = b, a
    return len(a) - 1


def quintic_frobenius(p):
    """(sorted factor degrees of h mod p, epsilon, epsilon of the square) for p not dividing 41959."""
    x = [0, 1, 0, 0, 0]
    conj = [x]
    for _ in range(4):
        conj.append(quintic_powmod(conj[-1], p, p))
    full = [c % p for c in QUINTIC]
    n1 = polygcd_degree(full, [(a - b) % p for a, b in zip(conj[1], x)] + [0], p)
    n2 = polygcd_degree(full, [(a - b) % p for a, b in zip(conj[2], x)] + [0], p)
    n3 = polygcd_degree(full, [(a - b) % p for a, b in zip(conj[3], x)] + [0], p)
    lin, quad, cub = n1, (n2 - n1) // 2, (n3 - n1) // 3
    rest = 5 - lin - 2 * quad - 3 * cub
    degrees = [1] * lin + [2] * quad + [3] * cub + ([rest] if rest else [])
    require(sum(degrees) == 5 and rest in (0, 4, 5), "factor degrees of the quintic")
    if degrees != [5]:
        return degrees, 0, 0
    require(quintic_powmod(conj[-1], p, p) == x, "x^(p^5) = x in F_p[x]/(h) for an irreducible reduction")
    mod = p
    if p == 2:
        # -1 = 1 in F_2, so the reduction cannot see the sign.  It is read 2-adically on the Frobenius lift: the root g
        # of h in (Z/2^16)[x]/(h) with g = x^2 modulo 2, whose iterates are the Frobenius conjugates of x.
        mod = 2 ** 16
        hval = lambda u: quintic_eval(QUINTIC, u, mod)
        dval = lambda u: quintic_eval([c * i for i, c in enumerate(QUINTIC)][1:], u, mod)
        g = quintic_mulmod(x, x, mod)
        for _ in range(6):
            du = dval(g)
            inv = quintic_powmod([c % 2 for c in du], 30, 2)   # inverse in F_32
            for _ in range(5):
                inv = quintic_mulmod(inv, [(2 - c) % mod if i == 0 else (-c) % mod for i, c in enumerate(quintic_mulmod(du, inv, mod))], mod)
            require(quintic_mulmod(du, inv, mod) == [1, 0, 0, 0, 0], "h'(g) is a unit")
            g = [(a - b) % mod for a, b in zip(g, quintic_mulmod(hval(g), inv, mod))]
        require(hval(g) == [0] * 5 and [c % 2 for c in g] == [0, 0, 1, 0, 0], "the Frobenius lift is a root of h congruent to x^2")
        conj = [x]
        for _ in range(4):
            conj.append(quintic_eval(g, conj[-1], mod))
        require(quintic_eval(g, conj[-1], mod) == x and all(hval(c) == [0] * 5 for c in conj), "the lifted Frobenius has order five on the roots")
    signs = []
    for order in ([0, 1, 2, 3, 4], [0, 2, 4, 1, 3]):          # Frobenius and its square
        delta = [1, 0, 0, 0, 0]
        for i in range(5):
            for j in range(i + 1, 5):
                delta = quintic_mulmod(delta, [(a - b) % mod for a, b in zip(conj[order[i]], conj[order[j]])], mod)
        require(delta[1:] == [0, 0, 0, 0] and delta[0] in (41959 % mod, -41959 % mod), "delta_p is a scalar equal to +41959 or -41959")
        signs.append(1 if delta[0] == 41959 % mod else -1)
    return degrees, signs[0], signs[1]


def stage_p06():
    res = {}
    # 1. The filtered section s_N on P^1: jet order N, first jet binom(2N, N), Legendre and the height bound.
    primes = primes_upto(10000)
    for n in range(1, 301):
        central = math.comb(2 * n, n)
        section = [0] * n + [math.comb(2 * n, j) for j in range(n, 2 * n + 1)]
        require(next(i for i, c in enumerate(section) if c) == n and section[n] == central, "s_N has jet order N and first jet binom(2N, N)")
        require(central <= 4 ** n, "log binom(2N, N) <= 2N log 2")
        for p in primes:
            if p > 2 * n:
                break
            if p > n:
                require(vp(central, p) == 1, "v_p binom(2N, N) = 1 for N < p <= 2N")
    theta, worst, idx = 0.0, 0.0, 0
    for x in range(2, 10001):
        if idx < len(primes) and primes[idx] == x:
            theta += math.log(x)
            idx += 1
        worst = max(worst, theta / x)
    require(worst < 2 * math.log(2) and abs(theta - 9895.991379) < 1e-5, "theta(X) < 2 X log 2 for X <= 10^4")
    res["chebyshev"] = {"N_checked": 300, "theta_10000": round(theta, 6), "max_theta_over_X": round(worst, 6)}
    # 2. Capacity of [-1, 1] against the finite monic Chebyshev minimum.
    t_prev, t_cur = [Fraction(1)], [Fraction(0), Fraction(1)]
    u_prev, u_cur = [], [Fraction(1)]                      # U_{k-1}
    for k in range(1, 13):
        require(t_cur[-1] == 2 ** (k - 1), "leading coefficient of T_k")
        lhs = padd(pmul(t_cur, t_cur), [Fraction(-1)])
        require(lhs == pmul([Fraction(-1), 0, Fraction(1)], pmul(u_cur, u_cur)), "T_k^2 - 1 = (x^2 - 1) U_{k-1}^2, hence |T_k| <= 1 on the interval")
        require(abs(peval(t_cur, Fraction(1))) == 1, "the bound is attained at 1")
        require(Fraction(1, 2 ** (k - 1)) ** 1 > Fraction(1, 2 ** k), "(2^(1-k))^(1/k) > 1/2")
        t_prev, t_cur = t_cur, padd(pmul([Fraction(0), Fraction(2)], t_cur), pscale(-1, t_prev))
        u_prev, u_cur = u_cur, padd(pmul([Fraction(0), Fraction(2)], u_cur), pscale(-1, u_prev))
    require(abs(mp.exp(-mp.pi) - mp.mpf("0.0432139182637723")) < mp.mpf("1e-15"), "e^(-pi)")
    # 3. 11a1: a_p from the eta product, cross-checked by point counts.
    coeff = eta_product_11(10000)
    require(coeff[1:12] == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1], "q-expansion of eta(z)^2 eta(11z)^2")
    for m, n in ((2, 3), (3, 5), (4, 7), (9, 11), (16, 25), (7, 13), (5, 101)):
        require(coeff[m * n] == coeff[m] * coeff[n], "the form is a Hecke eigenform (multiplicativity)")
    for p in (2, 3, 5, 7, 13):
        require(coeff[p * p] == coeff[p] ** 2 - p, "Hecke relation at p^2")
    require(coeff[121] == 1 and coeff[11] == 1, "a_11 = 1 and a_121 = 1 (split multiplicative)")
    for p in primes:
        if p > 400:
            break
        if p == 2:
            count = 1 + sum(1 for x in range(2) for y in range(2) if (y * y + y - x ** 3 + x * x + 10 * x + 20) % 2 == 0)
            require(p + 1 - count == coeff[p], "a_2 by point count")
            continue
        total = 0
        for x in range(p):
            v = (4 * x ** 3 - 4 * x * x - 40 * x - 79) % p
            total += 0 if v == 0 else (1 if pow(v, (p - 1) // 2, p) == 1 else -1)
        if p != 11:
            require(-total == coeff[p], f"a_{p} by point count")
        else:
            require(-total == 1, "a_11 = 1 by direct counting")
    require([coeff[p] for p in (5, 7, 13, 17)] == [1, -2, 4, -2], "a_5, a_7, a_13, a_17")
    require([coeff[p] ** 2 - 2 * p for p in (5, 7, 13, 17)] == [-9, -10, -10, -30], "a_p^2 - 2p")
    require(all(coeff[p] ** 2 <= 4 * p for p in primes if p != 11), "Hasse bound for every good prime below 10^4")
    require(abs(math.log(11) / math.sqrt(11) - 0.7229926278581) < 5e-14, "log 11 / sqrt 11")
    printed_e = {100: -0.3857540496, 1000: 37.7120885672, 5000: 99.7522659718, 10000: 74.1488899005}
    s_e, terms = {}, []
    for p in primes:
        if p != 11:
            terms.append(coeff[p] * math.log(p) / math.sqrt(p))
        for x in printed_e:
            if p <= x and (p == primes[-1] or primes[primes.index(p) + 1] > x) and x not in s_e:
                s_e[x] = math.fsum(terms)
    for x, val in printed_e.items():
        require(abs(s_e[x] - val) < 6e-11, f"S_E({x})")
    require(max(abs(v) for v in s_e.values()) < 100 and all(abs(s_e[x]) < 2 * 1.02 * x for x in s_e), "the finite values are far below the trivial bound")
    res["S_E"] = {str(x): round(v, 10) for x, v in s_e.items()}
    res["S_E_over_sqrtX"] = {str(x): round(v / math.sqrt(x), 4) for x, v in s_e.items()}
    # 4. The A5 quintic.
    xs = sp.symbols("x")
    hpoly = sp.Poly(xs ** 5 - xs ** 4 - 18 * xs ** 3 - 15 * xs ** 2 + 13 * xs + 3, xs)
    require(hpoly.discriminant() == 41959 ** 2 and sp.isprime(41959), "disc(h) = 41959^2 with 41959 prime")
    table = {5: ([5], -1, 1), 7: ([5], 1, -1), 13: ([1, 1, 3], 0, 0), 17: ([1, 2, 2], 0, 0)}
    printed_a = {100: (9.0660220761, 6, 4), 500: (22.0522090204, 21, 17), 1000: (-37.6242142143, 30, 35), 2000: (-53.7813884039, 54, 61)}
    acc, plus, minus, shapes, s_a = [], 0, 0, {}, {}
    small = [p for p in primes if p <= 5000]
    eps_two = None
    five_a, five_b, split = [], [], []
    for i, p in enumerate(small):
        degrees, eps, eps2 = quintic_frobenius(p)
        if p in table:
            require((degrees, eps, eps2) == table[p], f"orientation table at {p}")
        if p == 2:
            eps_two = eps
        require(eps2 == -eps, "squaring a five-cycle changes the class")
        shapes[tuple(degrees)] = shapes.get(tuple(degrees), 0) + 1
        require(tuple(degrees) in ((5,), (1, 1, 3), (1, 2, 2), (1, 1, 1, 1, 1)), "only even cycle types occur")
        if p <= 200:
            (five_a if eps == 1 else five_b if eps == -1 else split if len(degrees) == 5 else []).append(p)
        if eps:
            acc.append(eps * math.log(p))
            plus, minus = plus + (eps == 1), minus + (eps == -1)
        nxt = small[i + 1] if i + 1 < len(small) else 10 ** 9
        for x in printed_a:
            if p <= x < nxt:
                s_a[x] = (math.fsum(acc), plus, minus)
    # The printed table is the sum over odd primes: 2 is unramified with an irreducible reduction and epsilon_2 = -1,
    # so each printed value exceeds the defined sum by log 2 and each printed 5B count is one short.
    require(eps_two == -1, "Frobenius at 2 is a five-cycle of the class with epsilon = -1")
    corrected = {100: (8.3728748955, 6, 5), 500: (21.3590618399, 21, 18), 1000: (-38.3173613949, 30, 36), 2000: (-54.4745355845, 54, 62)}
    for x, (val, a, b) in printed_a.items():
        full, na, nb = s_a[x]
        require(abs(full + math.log(2) - val) < 6e-11 and (na, nb - 1) == (a, b), f"printed S_A5({x}) is the sum over odd primes")
        require(abs(full - val) > 0.69 and abs(full - corrected[x][0]) < 6e-11 and (na, nb) == corrected[x][1:], f"S_A5({x}) with the prime 2")
    # The same sum was tabulated in Wave 7 with twelve decimals; the defined values agree with that table.
    wave7 = {100: 8.372874895493, 500: 21.359061839870, 1000: -38.317361394863, 2000: -54.474535584484}
    require(all(abs(s_a[x][0] - wave7[x]) < 1e-10 for x in wave7), "the defined sums agree with the Wave 7 table")
    require({(5,), (1, 1, 3), (1, 2, 2)} <= set(shapes), "elements of orders 5, 3 and 2: the group has order divisible by 30, so it is A5")
    # Two censuses recorded before this audit agree: the lifted orientation of all 46 primes through 200, with 2 in the
    # class 5B, and the counts and signed sum over the 669 unramified primes below 5000.
    require(five_a == [7, 29, 41, 43, 59, 71, 151, 179] and five_b == [2, 5, 11, 47, 67, 109, 127, 167, 197] and split == [101, 137],
            "classes of the primes through 200")
    census = (shapes[(1, 1, 1, 1, 1)], shapes[(1, 2, 2)], shapes[(1, 1, 3)], plus, minus)
    require(len(small) == 669 and census == (11, 164, 216, 133, 145), "census of the unramified primes below 5000")
    require(abs(math.fsum(acc) + 86.811094894920749) < 1e-9, "signed sum over the primes below 5000")
    res["S_A5"] = {str(x): [round(v[0], 10), v[1], v[2]] for x, v in s_a.items()}
    res["S_A5_printed_minus_defined"] = round(math.log(2), 10)
    res["census_below_5000"] = {"classes_1_2_3_5A_5B": list(census), "signed_sum": round(math.fsum(acc), 9)}
    q = 41959
    cube = pmul(pmul([4302, 1], [4302, 1]), [4302, 1])
    prod = pmul(pmul([12190, 1], [16862, 1]), cube)
    require([int(c) % q for c in prod] == [c % q for c in QUINTIC], "h = (x+12190)(x+16862)(x+4302)^3 mod 41959")
    require(len({(-12190) % q, (-16862) % q, (-4302) % q}) == 3, "three distinct roots modulo 41959")
    # 5. Characters of A5: classes 1A, 2A, 3A, 5A, 5B of sizes 1, 15, 20, 12, 12.
    s5 = sp.sqrt(5)
    phi, phic = (1 + s5) / 2, (1 - s5) / 2
    sizes = [1, 15, 20, 12, 12]
    chi_p, chi_m = [3, -1, 0, phi, phic], [3, -1, 0, phic, phi]
    inner = lambda a, b: sp.simplify(sum(s * x * y for s, x, y in zip(sizes, a, b)) / 60)
    require(inner(chi_p, chi_p) == 1 and inner(chi_m, chi_m) == 1 and inner(chi_p, chi_m) == 0, "orthogonality of the two cubic characters")
    eps_fn = [sp.simplify((a - b) / s5) for a, b in zip(chi_p, chi_m)]
    require(eps_fn == [0, 0, 0, 1, -1], "epsilon = (chi_+ - chi_-)/sqrt 5")
    require(inner(eps_fn, eps_fn) == sp.Rational(2, 5), "norm of epsilon")
    perm_chars = [[1, 1, 1, 1, 1], [5, 1, 2, 0, 0], [6, 2, 0, 1, 1], [10, 2, 1, 0, 0], [12, 0, 0, 2, 2], [60, 0, 0, 0, 0]]
    require(all(inner(eps_fn, c) == 0 for c in perm_chars), "epsilon is orthogonal to permutation characters")
    require(sp.Rational(3 + 0 + 0, 3) == 1, "dim V^I = 1 for inertia generated by a three-cycle")
    return res


# --------------------------------------------------------------------------
# Mutation table for --selftest: each edit of the stage code above must make the named stage fail
# --------------------------------------------------------------------------
MUTATIONS = [
    ("custody", "FOUR_S_LINES = [593, 594, 670, 671, 674, 677, 678]", "FOUR_S_LINES = [593, 594, 670, 671, 674, 677]"),
    ("custody", "acf06a4243cc633e801c6fb9c0b1922bb3455fc70e7e571081c1f4ba1d455e4d", "acf06a4243cc633e801c6fb9c0b1922bb3455fc70e7e571081c1f4ba1d455e4e"),
    ("p01", "total == Fraction(15, 49) and total < 1", "total == Fraction(16, 49) and total < 1"),
    ("p01", "for g in (4, 5, 6, 7) if a + g <= 60", "for g in (4, 5, 6) if a + g <= 60"),
    ("p02", '((0, 0, 0, 0, 3), "II", (5, 1, 3)),', '((0, 0, 0, 0, 3), "II", (5, 1, 2)),'),
    ("p02", 'lower_certificate(e1, Fraction(2, 3), 11, "E_1")', 'lower_certificate(e1, Fraction(3, 4), 11, "E_1")'),
    ("p02", "            target = Fraction(d + sw, 12)\n", "            target = Fraction(d + sw + 1, 12)\n"),
    ("p02", "hold = CubicModel(3, [18, 27, 0, 1], Fraction(2, 3), key=[18, 27, 0, 1], wkey=3)", "hold = CubicModel(3, [18, 27, 0, 1], Fraction(2, 3), key=[18, 27, 0, 1], wkey=4)"),
    ("p02", 'extra=tuple(("shift", -c) for c in iterates), centres=centres)', "extra=(), centres=centres)"),
    ("p02", '"a2": {("II", 4), ("IV", 5), ("IV*", 10), ("II*", 11)}}', '"a2": {("II", 3), ("IV", 5), ("IV*", 10), ("II*", 11)}}'),
    ("p03", "ratio = Fraction(378, 2501)", "ratio = Fraction(379, 2501)"),
    ("p03", "num, den = 19, 40 ", "num, den = 20, 40 "),
    ("p03", "rho = Fraction(951, 2000)", "rho = Fraction(952, 2000)"),
    ("p04", "T1_PAIRS = [(22295, -105802)", "T1_PAIRS = [(22296, -105802)"),
    ("p04", "T1_ALPHA, T1_BETA, T1_GAMMA = (-1039477, 84952)", "T1_ALPHA, T1_BETA, T1_GAMMA = (-1039477, 84953)"),
    ("p04", "(-159348, 42200), (9774, 48464)", "(-150348, 42200), (9774, 48464)"),
    ("p05", "abs(det) == 2 ** (m * m)", "abs(det) == 2 ** (m * m + 1)"),
    ("p05", "formula = 2 ** m * math.factorial(m) * 35 ** binom(m, 2)", "formula = 2 ** m * math.factorial(m) * 35 ** binom(m + 1, 2)"),
    ("p06", "printed_e = {100: -0.3857540496", "printed_e = {100: -0.3857540596"),
    ("p06", "corrected = {100: (8.3728748955, 6, 5)", "corrected = {100: (8.3728748955, 6, 4)"),
    ("p06", "wave7 = {100: 8.372874895493,", "wave7 = {100: 8.372874905493,"),
    ("p06", "QUINTIC = [3, 13, -15, -18, -1, 1]", "QUINTIC = [3, 13, -15, -18, 1, 1]"),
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
    ("p04", stage_p04),
    ("p05", stage_p05),
    ("p06", stage_p06),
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
        _, s1 = run(["--stage", "p05", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["p05"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"], "resumed results differ from computed results")
        # A checkpoint written by a different script version must be ignored.
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "p05", "--checkpoint", ckpt, "--resume"], emit=False)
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
