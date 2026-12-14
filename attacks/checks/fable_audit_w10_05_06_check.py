#!/usr/bin/env python3
"""Fable cross-family audit verifier for Wave 10 Batch 2B rollouts W10-05 and W10-06.

Companion to attacks/wave-10/fable_audit_w10_05_06.md.  Standalone, resumable,
exact wherever the audited claim is exact, and well under 20 s in total.

    uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w10_05_06_check.py
    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w10_05_06_check.py --stage all
    ... --stage w10_05 --checkpoint CKPT.json          (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume    (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory)
    ... --tar FILE     (optional: TAR SHA-256 and byte identity of the archive files read)

Stages
  w10_05  constant ladder, abc exponents, single-different tables, rho/tau profile,
          the curve 277.a.277.1 (model, node, frames) and an exact-integer two-chart
          enclosure of w1, w2, kappa that is independent of the audited certificate
  w10_06  A5 character identities, the oriented 5A/5B census of every prime up to 10^6
          for the quintic of discriminant 41959^2, tensor/counterfeit multiplicities,
          and the 11a1 formal differential: (n, k) table, growth certificate, costs

Every assertion goes through require(); nothing depends on `assert`.  Printed values of the
audited responses are compared with the recomputed ones and, when the response file is
present, looked up verbatim in its text.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import itertools
import json
import math
import os
import resource
import signal
import sys
import tarfile
import tempfile
import time
from fractions import Fraction
from math import isqrt
from operator import mul
from pathlib import Path

import mpmath
import sympy as sp

SCRIPT_NAME = "fable_audit_w10_05_06_check.py"
ROOT = Path(__file__).resolve().parents[2]
ARCHIVE_DIR = "statements_only/statements_only"
TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
ARCHIVE_SHA256 = {
    "FueterPolyaConjecture.lean": "6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92",
    "EffectiveFaltingsCosets.lean": "51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb",
    "EffectiveSubspace.lean": "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7",
    "AbcInequalityRelative.lean": "1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185",
    "AbcInequalityFields.lean": "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
    "BogomolovMiyaokaYau.lean": "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70",
    "ArtinHolomorphy.lean": "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84",
    "ExtendedRiemannHypothesis.lean": "babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f",
}
RESPONSES = {
    "w10_05": ("attacks/wave-10/private-response-archive/prompt_w10_05_response.md", 28889,
               "2bfd1554db8ef1bc4b77aa4f31994b84bd8729f7af3eb2175f29d68d94644b4b"),
    "w10_06": ("attacks/wave-10/private-response-archive/prompt_w10_06_response.md", 31741,
               "181b49675879aff7476fab49abb7284c8dd743d827a7eedf694a374b256d7501"),
}
PROMPTS = {
    "w10_05": ("attacks/wave-10/private-prompt-archive/prompt_w10_05_6pro_constants_different_bmy_forensics.md",
               "725c51f095a082cc4cbc07083615f4075c01e6d7404f39b8252e9c43388ba9e2"),
    "w10_06": ("attacks/wave-10/private-prompt-archive/prompt_w10_06_6pro_wall3_a5_nonabelian_sign_and_11a1_ap.md",
               "a0ada61f6a34f84b40d630933e5fec40ebd0901629d54bce789a06e45bdf4ab4"),
}
IV = mpmath.iv
MP = mpmath.mp


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def sha256_hex(data):
    return hashlib.sha256(data).hexdigest()


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(2, n + 1) if sieve[i]]


def vp(n, p):
    k = 0
    while n and n % p == 0:
        n //= p
        k += 1
    return k


def read_archive(name):
    data = (ROOT / ARCHIVE_DIR / name).read_bytes()
    require(sha256_hex(data) == ARCHIVE_SHA256[name], f"archive file {name}: SHA-256 differs from the pinned TAR member")
    return data.decode("utf-8")


def require_lines(text, lines, label):
    for line in lines:
        require(line in text, f"{label}: archive text not found: {line!r}")
    return len(lines)


def receipts(tag):
    rel, size, sha = RESPONSES[tag]
    out, text = {}, None
    path = ROOT / rel
    if path.exists():
        data = path.read_bytes()
        require(len(data) == size and sha256_hex(data) == sha, f"{rel}: size or SHA-256 differs from the audited response")
        text = data.decode("utf-8")
        out["response"] = "sha256_match"
    else:
        out["response"] = "absent"
    prel, psha = PROMPTS[tag]
    ppath = ROOT / prel
    if ppath.exists():
        got = sha256_hex(ppath.read_bytes())
        out["prompt"] = "dispatched_sha256_match" if got == psha else "differs_" + got[:16]
    else:
        out["prompt"] = "absent"
    return out, text


def confirm_literals(text, literals, label):
    """Tie the claimed values used below to the verbatim text of the audited response."""
    if text is None:
        return "response_absent"
    for lit in literals:
        require(lit in text, f"{label}: literal not found in the audited response: {lit!r}")
    return len(literals)


# ---- interval helpers (mpmath.iv, outward rounded) ----------------------------------------
def iv_int(n):
    lo = mpmath.mpf(n, prec=IV.prec, rounding="f")
    hi = mpmath.mpf(n, prec=IV.prec, rounding="c")
    return IV.mpf([lo, hi])


def iv_frac(q):
    q = Fraction(q)
    return iv_int(q.numerator) / iv_int(q.denominator)


def iv_ends(x):
    """Exact rational end points of an interval."""
    out = []
    for sign, man, exp, _bc in x._mpi_:                     # raw mpf tuples: (-1)^sign * man * 2^exp
        val = Fraction(int(man)) * Fraction(2) ** int(exp)
        out.append(-val if sign else val)
    require(out[0] <= out[1], "interval end points out of order")
    return out[0], out[1]


def det_frac(rows):
    """Exact determinant of a small square matrix of Fractions."""
    m = [list(r) for r in rows]
    n = len(m)
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            det = -det
        det *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            if f:
                m[r] = [a - f * b for a, b in zip(m[r], m[c])]
    return det


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


# ==========================================================================================
# W10-05
# ==========================================================================================
LADDER_BLOCK = "\n".join([
    "def comparisonConstant (b n k : ℕ) : ℕ :=",
    "  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)",
    "  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)",
    "  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)",
    "  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2",
    "  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100",
])
LADDER_LINES = [
    "def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)",
    LADDER_BLOCK,
    "def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k",
    "def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)",
    "def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))",
    "def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k",
    "def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2",
    "def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))",
    "def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant",
]
COSETS_LINES = [
    "def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5",
    "def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)",
    "  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)",
    "def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)",
    "def vojtaConst : ℕ → ℕ := vojtaBound BoundConstants.constantZero blockSize",
]
SUBSPACE_LINES = [
    "def singleBound (n R d t : ℕ) : ℕ :=",
    "  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))",
]
ABC_REL_LINES = [
    "def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],",
    "  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →",
    "    absoluteLogHeight x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +",
    "      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)",
    "  RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))",
]
ABC_FIELDS_LINES = [
    "  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →",
    "    absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C",
    "  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)",
    "def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)",
]
BMY_LINES = [
    "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)",
    "    HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)",
    "  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)",
    "  Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal",
    "      detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)",
    "  finrank (𝓞 E) (GlobalSections C' f i 1) = C.genus ∧ ∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)",
    "  κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E →",
    "    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧",
    "    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧",
    "    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧",
    "    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A",
    "  2 ≤ C.genus ∧ IsStable C f i",
]
W05_LITERALS = [
    r"13.81177247<w_1<15.26912116",
    r"424.27725808<w_2<3257.36434522",
    r"-5.46315236<\kappa<-3.32455458",
    r"A=-18.32193460=-\frac{91609673}{5000000}",
    r"-20.46053238<A_*<-18.32193460",
    r"(-18.321934605,\,-18.321934604)",
    r"E(1,1,1)=4000200,\qquad A_b(1,1,1)=48002428",
    r"**2050 binary digits**",
    r"Seventy-five zero-coordinate checks",
    r"\deg_k C=32bn^2(b+2)+20b+8",
    r"| 1 | 2049.289506586066 | 2049.289506586067 |",
    r"| 2 | 75518.333394625715 | 75518.333394625716 |",
    r"| 3 | 1078946.711701322943 | 1078946.711701322944 |",
    r"| 4 | 8839876.055850069404 | 8839876.055850069405 |",
    r"| 5 | 49347728.942975925252 | 49347728.942975925253 |",
    r"\log_2D(x)=32x^8\log_2x+16x^8+O(x^6\log x)",
    r"<8+3x+141x^3+2794x^9",
    r"\le2946x^9<4096x^9",
    r"T_6(1000k^8+4)",
    r"T_6(1000k^8+5)",
    r"735.594000115384",
    r"735.594000115385",
    r"\boxed{d_{e,p}=e-1+e\,v_p(e).}",
    r"165=55+110",
    r"N\,v_L(e)=15\cdot8=120",
    r"all **144 cases**",
    r"J_2=\frac{11}{4},\qquad",
    r"J_2-\rho=\frac1{12}",
    r"\rho''_+=-\frac{18}{g-1}",
    r"(x,y)\equiv(54868,30571)\pmod{277^2}",
    r"F\equiv63156=228\cdot277\pmod{277^2}",
    r"13536&1497",
    r"\det H\equiv124\pmod{277}",
    r"The tangent discriminant is \(153\), a nonsquare.",
    r"\boxed{\theta=-u\eta,\qquad x\theta=-\eta.}",
    r"\deg a\le m,\qquad \deg b\le m-3",
    r"| \(277\) | \(1\) | \(1\) | \(5/3\) |",
    r"A\ge\kappa-\frac83\ell",
    r"A\ge-\frac{25}{3}\ell",
    r"**1,046,528 dyadic rectangles**",
]


def comparison_parts(b, n, k):
    """Literal transcription of the archive definition (natural-number arithmetic, 0 ^ 0 = 1)."""
    E = 100 * (b + 1) * k * (10 ** 4 * b ** 2 * (2 * b) ** b * k + 1)
    Ab = 4 * n * (5 + (b + 2) * E + 2 * b)
    H = (3 ** (25 + b) * E ** (b + 2)) ** (8 * n ** 2)
    Y = 7 * n * H * b * E ** 3 * Ab ** 2
    return E, Ab, H, Y, 100 * b * n * E ** 3 * Ab * Y ** (2 * b) + 100


def factorised_minus_100(b, n, E, Ab):
    return (100 * 7 ** (2 * b) * b ** (2 * b + 1) * n ** (2 * b + 1) * 3 ** (16 * b * n * n * (25 + b))
            * E ** (16 * b * n * n * (b + 2) + 6 * b + 3) * Ab ** (4 * b + 1))


def w05_archive():
    res = {}
    fp = read_archive("FueterPolyaConjecture.lean")
    co = read_archive("EffectiveFaltingsCosets.lean")
    su = read_archive("EffectiveSubspace.lean")
    rel = read_archive("AbcInequalityRelative.lean")
    fld = read_archive("AbcInequalityFields.lean")
    bmy = read_archive("BogomolovMiyaokaYau.lean")
    res["ladder_lines_fueter"] = require_lines(fp, LADDER_LINES, "FueterPolyaConjecture.lean")
    res["ladder_lines_cosets"] = require_lines(co, LADDER_LINES, "EffectiveFaltingsCosets.lean")
    res["cosets_lines"] = require_lines(co, COSETS_LINES, "EffectiveFaltingsCosets.lean")
    # response correction: cRel does not depend on the ladder; the two branches meet in baseBound/vojtaConst
    crel = COSETS_LINES[0]
    require("onstant" not in crel.split(":=")[1], "cRel must be a closed formula in d, k")
    require("constantZero" in COSETS_LINES[4] and "blockSize" in COSETS_LINES[4], "vojtaConst joins the two branches")
    res["subspace_lines"] = require_lines(su, SUBSPACE_LINES, "EffectiveSubspace.lean")
    require("comparisonConstant" not in su and "comparisonConstant" not in rel, "no ladder in Subspace / Relative abc")
    res["abc_relative_lines"] = require_lines(rel, ABC_REL_LINES, "AbcInequalityRelative.lean")
    res["abc_fields_lines"] = require_lines(fld, ABC_FIELDS_LINES, "AbcInequalityFields.lean")
    res["bmy_lines"] = require_lines(bmy, BMY_LINES, "BogomolovMiyaokaYau.lean")
    require("1000" not in bmy, "BogomolovMiyaokaYau.lean must contain no literal 1000")
    require("detDegree C' 2 ξ₂" in bmy and "detDegree C' 2 ξ₁" in bmy, "volume scale 2 in BoundsWith")
    return res


def w05_ladder():
    res = {}
    # A1: factorised identity on the 64 triples 1 <= b, n, k <= 4
    for b, n, k in itertools.product(range(1, 5), repeat=3):
        E, Ab, _H, _Y, C = comparison_parts(b, n, k)
        require(C - 100 == factorised_minus_100(b, n, E, Ab), f"factorised identity fails at {(b, n, k)}")
    res["identity_triples"] = 64
    zero_pts = [t for t in itertools.product(range(5), repeat=3) if 0 in t]
    require(all(comparison_parts(*t)[4] == 100 for t in zero_pts), "zero faces must give 100")
    res["zero_face_points_distinct"] = len(zero_pts)
    res["zero_face_points_with_multiplicity"] = 3 * 25
    E, Ab, _H, _Y, C = comparison_parts(1, 1, 1)
    require((E, Ab, C.bit_length()) == (4000200, 48002428, 2050), "values at (1,1,1)")
    res["at_111"] = {"E": E, "Ab": Ab, "C_bits": C.bit_length()}
    # k-degrees: every quantity is a polynomial in k with non-negative coefficients, so
    # P(10k)/P(k) lies in (10^deg / 2, 10^deg] for k = 10^40
    degs = {}
    for b, n in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 1)):
        lo = comparison_parts(b, n, 10 ** 40)
        hi = comparison_parts(b, n, 10 ** 41)
        got = [len(str(2 * h // l)) - 1 for h, l in zip(hi, lo)]
        want = [2, 2, 16 * n * n * (b + 2), 16 * n * n * (b + 2) + 10, 32 * b * n * n * (b + 2) + 20 * b + 8]
        require(got == want, f"k-degrees at (b, n) = {(b, n)}: {got} != {want}")
        degs[f"{b},{n}"] = got
    res["k_degrees_E_Ab_H_Y_C"] = degs
    return res


def log2_diag(x):
    """Enclosures of log2 E, log2 Ab, log2 H, log2 Y and log2 D on the diagonal (b, n, k) = (x^2, x, x)."""
    b = x * x
    E = 100 * (b + 1) * x * (10 ** 4 * b ** 2 * (2 * b) ** b * x + 1)
    Ab = 4 * x * (5 + (b + 2) * E + 2 * b)
    ln2 = IV.log(2)
    l2 = lambda v: IV.log(iv_int(v)) / ln2
    lE, lAb = l2(E), l2(Ab)
    lH = 8 * b * ((25 + b) * l2(3) + (b + 2) * lE)
    lY = l2(7 * x * b) + lH + 3 * lE + 2 * lAb
    direct = l2(100 * b * x) + 3 * lE + lAb + 2 * b * lY
    fact = (l2(100) + 2 * b * l2(7) + (2 * b + 1) * (l2(b) + l2(x)) + 16 * b * b * (25 + b) * l2(3)
            + (16 * b * b * (b + 2) + 6 * b + 3) * lE + (4 * b + 1) * lAb)
    # D = (D - 100) + 100 and 0 < log2(1 + 100 / (D - 100)) < 2^-1000 because D - 100 > 2^2000
    tail = IV.mpf([0, mpmath.mpf(2) ** -1000])
    return lE, lAb, lH, lY, direct + tail, fact + tail


def w05_diagonal(text):
    res = {}
    table = {1: ("2049.289506586066", "2049.289506586067"), 2: ("75518.333394625715", "75518.333394625716"),
             3: ("1078946.711701322943", "1078946.711701322944"), 4: ("8839876.055850069404", "8839876.055850069405"),
             5: ("49347728.942975925252", "49347728.942975925253")}
    rows = {}
    for x, (lo_s, hi_s) in table.items():
        _lE, _lAb, _lH, _lY, direct, fact = log2_diag(x)
        a, b = iv_ends(fact)
        da, db = iv_ends(direct)
        require(a > 2000, "tail estimate needs D - 100 > 2^2000")
        require(max(b, db) - min(a, da) < Fraction(1, 10 ** 30), f"log2 D({x}): enclosure too wide")
        require(da <= b and a <= db, f"log2 D({x}): direct and factorised enclosures are disjoint")
        require(Fraction(lo_s) < a and b < Fraction(hi_s), f"log2 D({x}) is not inside the response's enclosure")
        rows[str(x)] = mpmath.nstr(MP.mpf(a.numerator) / a.denominator, 26)
        if x <= 3:
            D = comparison_parts(x * x, x, x)[4]
            require(D.bit_length() - 1 == a.numerator // a.denominator == b.numerator // b.denominator, f"bit length of D({x})")
    res["log2_D"] = rows
    # leading asymptotics: (log2 D - 32 x^8 log2 x - 16 x^8) / (x^6 log2 x) -> 192
    ratios = []
    for x in (8, 16, 32, 64, 128):
        mid = sum(iv_ends(log2_diag(x)[5])) / 2
        l2x = Fraction(x.bit_length() - 1)
        r = (mid - 32 * x ** 8 * l2x - 16 * x ** 8) / (x ** 6 * l2x)
        ratios.append(float(r))
    require(all(192 < r < 400 for r in ratios) and ratios == sorted(ratios, reverse=True), f"O(x^6 log x) remainder: {ratios}")
    res["remainder_over_x6_log2x"] = [round(r, 6) for r in ratios]
    res["literals"] = confirm_literals(text, [f"| {x} | {lo} | {hi} |" for x, (lo, hi) in table.items()], "A2 table")
    return res


def w05_tower():
    res = {}
    # elementary bounds of A3 on a test range (the report gives the general argument)
    for x in range(1, 25):
        lE, lAb, lH, lY, lD, lDf = log2_diag(x)
        ends = [iv_ends(v) for v in (lE, lAb, lH, lY, lD, lDf)]
        require(ends[0][1] < 33 * x ** 3, f"log2 E < 33 x^3 fails at {x}")
        require(ends[1][1] < 42 * x ** 3, f"log2 Ab < 42 x^3 fails at {x}")
        require(ends[2][1] < 1208 * x ** 7, f"log2 H < 1208 x^7 fails at {x}")
        require(ends[3][1] < 1397 * x ** 7, f"log2 Y < 1397 x^7 fails at {x}")
        poly = 8 + 3 * x + 141 * x ** 3 + 2794 * x ** 9
        require(ends[4][1] < poly <= 2946 * x ** 9 < 4096 * x ** 9, f"log2 D upper chain fails at {x}")
        require(2 * x * x * ends[2][0] > x, f"H^(2x^2) > 2^x fails at {x}")
        require(ends[4][0] <= ends[5][1] and ends[5][0] <= ends[4][1], f"direct and factorised forms disagree at {x}")
    res["bounds_checked_x"] = [1, 24]
    # constants used in the chain
    require(4096 * 20 ** 9 < 2 ** 51, "4096 * 20^9 < 2^51")
    require(64 * 64 - 36 * 64 - 53 > 0 and 2 * 64 - 35 > 0, "51 + 36 U < U^2 - 2 for U >= 64")
    require(300000 < 2 ** 19, "log2 300000 < 19")
    require(19 + 64 < 2 ** (64 * 64 - 2), "19 + U < S_plus / 4 at U = 64")
    # plumbing of the ladder: constantZero k = (10 v (C + 1))^2 with the stages of A3
    def ladder(size_c):
        const_m = lambda D, P: (lambda k: P(2 * k * D(20 * k ** 4)))
        const_c = lambda F: (lambda k: (F(size_c(k)) + 1) * size_c(k))
        const_h = lambda F: (lambda k: (10 ** 4 * k ** 8 * (F(1000 * k ** 8) + 1)) ** 2)
        return lambda D, P: const_h(const_c(const_m(D, P)))
    toys = 0
    for size_c, D, P in ((lambda k: k + 4, lambda x: x * x + 3, lambda m: 100000 * m + 100000),
                         (lambda k: 2 * k + 1, lambda x: x ** 3 + x + 1, lambda m: 7 * m + 2)):
        zero = ladder(size_c)(D, P)
        for k in range(0, 4):
            v = 1000 * k ** 8
            S = size_c(v)
            q = 20 * S ** 4
            m = 2 * S * D(q)
            M = P(m)
            C = (M + 1) * S
            require(zero(k) == (10 * v * (C + 1)) ** 2, "ladder plumbing identity")
            toys += 1
        require(zero(0) == 0, "constantZero 0 = 0")
    res["plumbing_checks"] = toys
    require(all(100000 * m + 100000 == 100000 * (m + 1) for m in range(5)), "auxiliary exponent")
    return res


def w05_abc():
    res = {}
    cases = 0
    for d in range(7):
        for n in range(5):
            Q = math.factorial(d + 3) ** 80 * (n + 2)
            require(math.factorial(d + 3) ** 160 * (n + 2) ** 2 == Q ** 2, "Q^2 identity")
            require(math.factorial(d + 3) ** (80 * (d + 1)) * (n + 2) ** (d + 1) == Q ** (d + 1), "Q^(d+1) identity")
            require((Q ** 2 == Q ** (d + 1)) == (d == 1), "seeds coincide exactly at d = 1")
            # T_2(Q^2) < T_3(Q^(d+1))  <=>  Q^2 < 2^(Q^(d+1)), implied by bit_length(Q^2) <= Q^(d+1)
            require((Q ** 2).bit_length() <= Q ** (d + 1), "tower comparison")
            cases += 1
    res["power_identity_cases"] = cases
    val = IV.log(iv_int(24 ** 160 * 4)) / IV.log(2)
    a, b = iv_ends(val)
    require(Fraction("735.594000115384") < a and b < Fraction("735.594000115385"), "log2(24^160 * 4)")
    res["log2_24_160_times_4"] = mpmath.nstr(MP.mpf(a.numerator) / a.denominator, 22)
    return res


def w05_different(text):
    res = {}
    # ---- B1: Z[m sqrt 2] inside Z[sqrt 2]; elements a + b sqrt 2 as pairs
    mulq = lambda u, v: (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])
    tr = lambda u: 2 * u[0]
    one, rt2 = (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))
    gram = lambda basis: [[tr(mulq(u, v)) for v in basis] for u in basis]
    require(gram([one, rt2]) == [[2, 0], [0, 4]], "trace Gram of the maximal order")
    for m in range(1, 51):
        g = gram([one, (Fraction(0), Fraction(m))])
        require(g == [[2, 0], [0, 4 * m * m]], f"trace Gram of Z[{m} sqrt 2]")
        disc = det_frac(g)
        require(disc == 8 * m * m == -4 * (-2 * m * m), "disc Z[m sqrt 2] = 8 m^2 = disc(T^2 - 2 m^2)")
        require(disc / 8 == m * m, "index squared")
        require(disc * Fraction(1, m) ** 2 == 8, "saturation by diag(1, 1/m) removes exactly m^2")
    dual = [(Fraction(1, 2), Fraction(0)), (Fraction(0), Fraction(1, 4))]
    require([[tr(mulq(u, v)) for v in dual] for u in (one, rt2)] == [[1, 0], [0, 1]], "trace-dual basis (1/2, sqrt2/4)")
    gen = (Fraction(0), Fraction(2))                       # 2 sqrt 2
    require(sorted(mulq(gen, d) for d in dual) == sorted([one, rt2]), "inverse different = (2 sqrt 2)^-1 O_K")
    require(gen[0] ** 2 - 2 * gen[1] ** 2 == -8, "N(2 sqrt 2) = -8")
    res["m_sqrt2_cases"] = 50
    # ---- B2 / B3: divided jets and logarithmic jets of 1, x, ..., x^(n-1) in t = x^e
    def gbinom(y, i):
        out = Fraction(1)
        for s in range(i):
            out *= (y - s) / (s + 1)
        return out
    wr = 0
    for e in range(1, 7):
        for n in range(1, 7):
            N = n * (n - 1) // 2
            ys = [Fraction(j, e) for j in range(n)]
            ordinary = det_frac([[gbinom(y, i) for y in ys] for i in range(n)])
            require(ordinary == Fraction(1, e ** N), f"W_t numeric factor at (e, n) = {(e, n)}")
            # t-exponent sum_j j/e - sum_i i equals that of d^-N with d = e t^((e-1)/e)
            require(sum(ys) - N == -N * Fraction(e - 1, e), "t-exponent of W_t")
            logarithmic = det_frac([[y ** i / math.factorial(i) for y in ys] for i in range(n)])
            require(logarithmic == Fraction(1, e ** N), f"W_log numeric factor at (e, n) = {(e, n)}")
            require(N == (n - 1) + (n - 1) * (n - 2) // 2, "N = (n-1) + (n-1)(n-2)/2")
            wr += 1
    res["wronskian_cases"] = wr
    # ---- Eisenstein table and the 144 cases
    X, t = sp.symbols("X t")
    rows, cases = [], 0
    for e in range(1, 7):
        disc_t = sp.discriminant(X ** e - t, X)
        sign = (-1) ** ((e - 1) * (e + 2) // 2)
        require(sp.expand(disc_t - sign * e ** e * t ** (e - 1)) == 0, f"disc(X^{e} - t)")
        trace_matrix = sp.Matrix(e, e, lambda i, j: e if i + j == 0 else (e * t if i + j == e else 0))
        require(sp.expand(trace_matrix.det() - disc_t) == 0, f"trace determinant for e = {e}")
        row = [e - 1]
        for p in (2, 3, 5):
            d = e - 1 + e * vp(e, p)
            require(vp(int(sign * e ** e * p ** (e - 1)), p) == d, "d_{e,p} equals the discriminant exponent")
            row.append(d)
        rows.append([e] + row)
        for d in row:
            for n in range(1, 7):
                N = n * (n - 1) // 2
                require(N * d == (n - 1) * d + ((n - 1) * (n - 2) // 2) * d, "pole = rescaled pole + index")
                cases += 1
    require(rows == [[1, 0, 0, 0, 0], [2, 1, 3, 1, 1], [3, 2, 2, 5, 2], [4, 3, 11, 3, 3], [5, 4, 4, 4, 9], [6, 5, 11, 11, 5]],
            "Eisenstein table")
    require(cases == 144, "144 cases")
    require((15 * 11, 5 * 11, 10 * 11, 15 * (4 * vp(4, 2))) == (165, 55, 110, 120), "example e = 4, p = 2, n = 6")
    res["eisenstein_rows"] = rows
    res["tame_wild_cases"] = cases
    res["literals"] = confirm_literals(text, ["| " + " | ".join(str(v) for v in r) + " |" for r in rows], "B3 table")
    return res


def rho(g, s):
    """Archive definition (BogomolovMiyaokaYau.lean)."""
    s = Fraction(s)
    return 3 * s if 3 * s <= g - 1 else 2 * g - 2 - Fraction((g - 1) ** 2) / (3 * s)


def w05_rho():
    res = {}
    grid = [Fraction(i, 12) for i in range(0, 97)]
    us = [Fraction(i, 60) for i in range(1, 61)]
    pts = 0
    for g in range(2, 9):
        a = g - 1
        for s in grid:
            J = lambda u: 2 * a * (1 - u) + 3 * s * u * u
            ustar = Fraction(1) if 3 * s <= a else Fraction(a) / (3 * s)
            require(J(ustar) == rho(g, s), f"variational identity at {(g, s)}")
            require(all(J(u) >= rho(g, s) for u in us), f"minimum property at {(g, s)}")
            if 3 * s > a:
                require(all(J(u) == 2 * a - Fraction(a * a) / (3 * s) + 3 * s * (u - Fraction(a) / (3 * s)) ** 2 for u in us), "square")
                for e in range(1, 9):
                    require(J(Fraction(1, e)) - rho(g, s) == 3 * s * (Fraction(1, e) - Fraction(a) / (3 * s)) ** 2, "J_e - rho")
            pts += 1
        require(rho(g, a) == Fraction(5 * a, 3), "rho(g, g-1)")
        require(all(rho(g, s1) <= rho(g, s2) for s1, s2 in zip(grid, grid[1:])), "rho is increasing in s")
        require(Fraction(12 * g, 4 * (g - 1)) - 1 == Fraction(2 * g + 1, g - 1), "(2g+1)/(g-1)")
        require(Fraction(2 * g + 1, g - 1) * (2 * g - 2) == 4 * g + 2, "4g+2")
        require(2 * (3 * g - 3) - g == 5 * g - 6, "2 n_2 - n_1")
    res["grid_points"] = pts
    require(rho(2, 1) == Fraction(5, 3) == 2 * 1 * (1 - Fraction(1, 3)) + 3 * Fraction(1, 9), "(2,1) at e = 3")
    J3 = [2 * 2 * (1 - Fraction(1, e)) + 3 * Fraction(1, e * e) for e in range(1, 40)]
    require(min(J3) == J3[1] == Fraction(11, 4) and rho(3, 1) == Fraction(8, 3) and min(J3) - rho(3, 1) == Fraction(1, 12), "(3,1) gap")
    s, a, c, u = sp.symbols("s a c u", positive=True)
    branch = 2 * a - a ** 2 / (3 * s)
    require(sp.simplify(sp.diff(branch, s).subs(s, a / 3) - 3) == 0, "one-sided slope 3 at the breakpoint")
    require(sp.simplify(sp.diff(branch, s, 2).subs(s, a / 3) + 18 / a) == 0, "second derivative -18/(g-1)")
    require(sp.limit(branch, s, sp.oo) == 2 * a, "saturation 2g-2")
    Jc = 2 * a * (1 - u) + c * s * u ** 2
    ustar = sp.solve(sp.diff(Jc, u), u)[0]
    require(sp.simplify(ustar - a / (c * s)) == 0 and sp.simplify(Jc.subs(u, ustar) - (2 * a - a ** 2 / (c * s))) == 0,
            "general coefficient c: breakpoint c s = a, branch 2a - a^2/(c s)")
    # kappa(a) - kappa(1) = -(n_2 * 2/2 - n_1 * 1/2) log a = -((5g-6)/2) log a
    require(all(Fraction(3 * g - 3) - Fraction(g, 2) == Fraction(5 * g - 6, 2) for g in range(2, 30)), "kappa scaling")
    res["kappa_shift_genus2"] = "kappa(2) = kappa(1) - 2 log 2"
    return res


def w05_curve():
    res = {}
    x, y, u, v = sp.symbols("x y u v")
    h = x ** 3 + x ** 2 + x + 1
    F = y ** 2 + h * y + x ** 2 + x
    G = v ** 2 + (1 + u + u ** 2 + u ** 3) * v + u ** 4 + u ** 5
    Dp = sp.expand(h ** 2 - 4 * (x ** 2 + x))
    require(Dp == sp.expand(x ** 6 + 2 * x ** 5 + 3 * x ** 4 + 4 * x ** 3 - x ** 2 - 2 * x + 1), "D = h^2 + 4f")
    require(sp.discriminant(Dp, x) == 2 ** 12 * 277 == 1134592, "disc D = 2^12 * 277")
    require(sp.simplify(G - u ** 6 * F.subs({x: 1 / u, y: v / u ** 3})) == 0, "G(u,v) = u^6 F(1/u, v/u^3)")
    Fx, Fy = sp.diff(F, x), sp.diff(F, y)
    ident = sp.Poly(sp.expand(Fx ** 2 + (x + 1) * y ** 2 * Fy - 1), x, y)
    require(all(c % 2 == 0 for c in ident.coeffs()), "F_x^2 + (x+1) y^2 F_y = 1 (mod 2)")
    require(all(c % 2 == 0 for c in sp.Poly(sp.expand(Fy - (x + 1) ** 3), x, y).coeffs()), "F_y = (x+1)^3 (mod 2)")
    require(all(c % 2 == 0 for c in sp.Poly(sp.expand(Fx - (x + 1) ** 2 * y - 1), x, y).coeffs()), "F_x (mod 2)")
    # points at infinity (u = 0): G(0, v) = v (v + 1) and G_v(0, v) = 2 v + 1 = +-1 there
    Gv = sp.diff(G, v)
    require(sp.factor(G.subs(u, 0)) == v * (v + 1) and {Gv.subs({u: 0, v: 0}), Gv.subs({u: 0, v: -1})} == {1, -1}, "u = 0")
    # theta = dx / (2y + h) and eta = du / (2v + 1 + u + u^2 + u^3) on the overlap
    dx_du = sp.diff(1 / u, u)
    ratio = sp.simplify(dx_du / (2 * v / u ** 3 + h.subs(x, 1 / u)) * (2 * v + 1 + u + u ** 2 + u ** 3))
    require(sp.simplify(ratio + u) == 0, "theta = -u eta")
    # D5: (a(x) + b(x) y) theta^m is regular at infinity iff deg a <= m and deg b <= m - 3
    ranks = {}
    for m in range(1, 6):
        good = 0
        for j in range(0, m + 4):
            for with_y in (0, 1):
                coeff = sp.together(((1 / u) ** j * (v / u ** 3) ** with_y) * (-u) ** m)
                is_poly = sp.denom(sp.cancel(coeff)).is_number
                require(is_poly == (j <= m - 3 * with_y), f"regularity of x^{j} y^{with_y} theta^{m}")
                good += is_poly
        ranks[str(m)] = good
    require(ranks["1"] == 2 and all(ranks[str(m)] == 2 * m - 1 for m in range(2, 6)), "ranks g and (2m-1)(g-1)")
    res["section_ranks"] = ranks
    # ---- the fibre over 277
    p = 277
    f_ = lambda a, b: (b * b + (a ** 3 + a * a + a + 1) * b + a * a + a)
    fx_ = lambda a, b: ((3 * a * a + 2 * a + 1) * b + 2 * a + 1)
    fy_ = lambda a, b: (2 * b + a ** 3 + a * a + a + 1)
    sing = [(a, b) for a in range(p) for b in range(p) if f_(a, b) % p == 0 and fx_(a, b) % p == 0 and fy_(a, b) % p == 0]
    require(sing == [(22, 101)], f"singular points mod 277: {sing}")
    require(f_(22, 101) == 1137362 == 277 * 4106, "F(22,101)")
    hess = [[(6 * 22 + 2) * 101 + 2, 3 * 22 * 22 + 2 * 22 + 1], [3 * 22 * 22 + 2 * 22 + 1, 2]]
    require(hess == [[13536, 1497], [1497, 2]], "Hessian at (22,101)")
    det_h = (hess[0][0] * hess[1][1] - hess[0][1] ** 2) % p
    require(det_h == 124 and (-det_h) % p == 153 and pow(153, (p - 1) // 2, p) == p - 1, "det H = 124, tangent disc 153 non-residue")
    # one Newton step for the critical point modulo 277^2
    q = p * p
    inv_det = pow(hess[0][0] * hess[1][1] - hess[0][1] ** 2, -1, q)
    gx, gy = fx_(22, 101), fy_(22, 101)
    cx = (22 - (hess[1][1] * gx - hess[0][1] * gy) * inv_det) % q
    cy = (101 - (-hess[0][1] * gx + hess[0][0] * gy) * inv_det) % q
    require((cx, cy) == (54868, 30571) and fx_(cx, cy) % q == 0 and fy_(cx, cy) % q == 0, "critical point mod 277^2")
    require(f_(cx, cy) % q == 63156 == 228 * 277 and 228 % p != 0, "critical value 228 * 277 mod 277^2: thickness 1")
    # the same point in the chart at infinity
    uu = pow(22, -1, p)
    vv = 101 * uu ** 3 % p
    require((uu, vv) == (63, 103), "point (u, v) = (63, 103) in the infinity chart")
    res["node_277"] = {"affine": [22, 101], "infinity_chart": [uu, vv], "hessian_det": det_h, "tangent_disc": 153,
                       "critical_point_mod_277_2": [cx, cy], "critical_value_over_277": 228}
    # D4: a chain of thicknesses m_1 + ... + m_r = M has reciprocal sum >= r^2 / M >= 1 / M
    comps = 0
    for M in range(1, 13):
        for r in range(1, M + 1):
            for cuts in itertools.combinations(range(1, M), r - 1):
                parts = [b - a for a, b in zip((0,) + cuts, cuts + (M,))]
                require(sum(Fraction(1, m) for m in parts) >= Fraction(r * r, M) >= Fraction(1, M), "chain inequality")
                comps += 1
    res["chain_compositions"] = comps
    require(min(Fraction(2), rho(2, 1)) == Fraction(5, 3), "tau_277 = 5/3")
    res["tau_277"] = "5/3"
    return res


# ---- exact two-chart enclosure of the measure 4 dA / |D| ----------------------------------
D_ASC = [1, -2, -1, 4, 3, 2, 1]          # D(z)
DT_ASC = [1, 2, 3, 4, -1, -2, 1]         # zeta^6 D(1/zeta)
ENC_T = 24                               # fixed-point bits of modulus bounds
ENC_R2N = 1518500250                     # ENC_R2N / 2^30 > sqrt 2
ENC_RS = 60                              # fixed-point bits of the root approximations


def float_roots_of_D():
    out = []
    for z in (complex(-1.54, 0.0), complex(-1.0, 0.0), complex(0.42, 0.21), complex(-0.15, 1.69)):
        for _ in range(80):
            pv, dv = 0j, 0j
            for c in reversed(D_ASC):
                dv = dv * z + pv
                pv = pv * z + c
            z = z - pv / dv
        out.append(z)
    return out


def exact_enclosure(tol_n=1, tol_d=10, smax=14, RB=11, bsplit=8, rho_n=3, rho_d=1, K=440):
    """Exact rational bounds for the Gram matrix G, the matrix L and the norms N(1), N(z), N(z^2).

    dmu = 4 dA / |D|.  The plane is covered by the disc |z| <= rho (chart z) and the disc
    |zeta| <= 1/rho (chart zeta = 1/z, where dmu = 4 |zeta|^2 dA / |Dt|).  Each chart is cut into
    dyadic squares of half-side a = 2^-e centred at a (m + i n); by conjugation symmetry only the
    upper half-plane is visited, with weight 2.  On a square the chart polynomial is
    H(U) = 2^(6e) P(a (w + U)) with Gaussian-integer Taylor coefficients, |U|_inf <= 1, and with
    S = |H_0 + H_1 U + H_2 U^2|^2, tail bound V3 and p <= |H| <= P:
        1/|H| >= (3 tau^2 - S - ep) / (2 tau^3)              (tangent of t -> t^(-1/2), any tau > 0)
        1/|H| <= 1/p - (S - em - p^2) / (p P (P + p))        (chord of t -> t^(-1/2) on [p^2, P^2])
    Both bounds are polynomials in U, Ubar whose moments over the square are exact rationals
    with denominator 315.  All sums are exact integers scaled by 315 * 2^K.
    Squares inside a root disc of radius 2^-RB are left to the bound  mass <= 8 pi R / M.
    """
    require(ENC_R2N * ENC_R2N > 2 << 60, "rational bound for sqrt 2")
    T, RS = ENC_T, ENC_RS
    R2M = (1 << 30) - 1
    roots = []
    for z in float_roots_of_D():
        roots.append((round(z.real * (1 << RS)), 0 if abs(z.imag) < 1e-9 else round(z.imag * (1 << RS))))
    allr = []
    for (rx, ry) in roots:
        allr.append((rx, ry))
        if ry:
            allr.append((rx, -ry))
    require(len(allr) == 6, "six root approximations")
    # each disc B(root~, 2^-40) contains exactly one root:  min_j |x - rho_j| <= 6 |D(x)| / |D'(x)|
    EPSB = 40
    for (rx, ry) in allr:
        zr, zi = Fraction(rx, 1 << RS), Fraction(ry, 1 << RS)
        pr = pi_ = dr = di = Fraction(0)
        for c in reversed(D_ASC):
            dr, di = dr * zr - di * zi + pr, dr * zi + di * zr + pi_
            pr, pi_ = pr * zr - pi_ * zi + c, pr * zi + pi_ * zr
        require(36 * (pr * pr + pi_ * pi_) * (1 << (2 * EPSB)) <= dr * dr + di * di, "root enclosure radius")
    for i in range(6):
        for j in range(i):
            dx, dy = allr[i][0] - allr[j][0], allr[i][1] - allr[j][1]
            require(dx * dx + dy * dy > 1 << (2 * (RS - EPSB + 1)), "root discs are disjoint")
    Rfr, eps = Fraction(1, 1 << RB), Fraction(1, 1 << EPSB)
    sing_mass = Fraction(0)
    for (rx, ry) in roots:
        prod = Fraction(1)
        for (sx, sy) in allr:
            if (sx, sy) != (rx, ry):
                mij = Fraction(isqrt((rx - sx) ** 2 + (ry - sy) ** 2), 1 << RS) - Rfr - eps
                require(mij > 0, "root separation")
                prod *= mij
        require(ry == 0 or Fraction(ry, 1 << RS) > Rfr, "complex root discs lie in the open upper half-plane")
        require(Fraction(rx * rx + ry * ry, 1 << (2 * RS)) <= (2 - Rfr) ** 2, "root discs lie in |z| <= 2")
        sing_mass += (2 if ry else 1) * 8 * Fraction(355, 113) * Rfr / prod      # pi < 355/113
    R2s = 1 << (2 * (RS - RB))
    stats = {"leaves": 0, "cells_visited": 0, "singular_cells": 0, "constant_fallbacks": 0, "max_depth": 0}
    G_lo, G_up, NZ = [0, 0, 0], [0, 0, 0], 0
    L = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    GQ = 40
    for chart in (0, 1):
        P = D_ASC if chart == 0 else DT_ASC
        if chart == 0:
            ln, ld = rho_n, rho_d
            stack = [(0, m, n) for m in (-3, -1, 1, 3) for n in (1, 3)]
        else:
            ln, ld = rho_d, rho_n
            stack = [(2, m, 1) for m in (-1, 1)]
        qcache = {}
        ld2, ln2 = ld * ld, ln * ln
        while stack:
            e, m, n = stack.pop()
            stats["cells_visited"] += 1
            am = abs(m)
            lim2 = ln2 << (2 * e)
            if ((am - 1) ** 2 + (n - 1) ** 2) * ld2 >= lim2:
                continue                                   # square outside the open chart disc
            inside = ((am + 1) ** 2 + (n + 1) ** 2) * ld2 <= lim2
            if chart == 0 and e > RB:
                s = RS - e
                one = 1 << s
                hit = False
                for (xi, yi) in roots:
                    dx = abs((m << s) - xi) + one
                    dy = abs((n << s) - yi) + one
                    if dx * dx + dy * dy <= R2s:
                        hit = True
                        break
                if hit:
                    stats["singular_cells"] += 1
                    continue
            q = qcache.get(e)
            if q is None:
                q = qcache[e] = [P[j] << ((6 - j) * e) for j in range(7)]
            cr, ci = list(q), [0] * 7
            for i in range(6):                             # Taylor shift by w = m + i n
                for j in range(5, i - 1, -1):
                    ar, ai = cr[j + 1], ci[j + 1]
                    cr[j] += m * ar - n * ai
                    ci[j] += m * ai + n * ar
            A0 = isqrt((cr[0] * cr[0] + ci[0] * ci[0]) << (2 * T)) + 1
            A1 = isqrt((cr[1] * cr[1] + ci[1] * ci[1]) << (2 * T)) + 1
            A2 = isqrt((cr[2] * cr[2] + ci[2] * ci[2]) << (2 * T)) + 1
            A3 = isqrt((cr[3] * cr[3] + ci[3] * ci[3]) << (2 * T)) + 1
            A4 = isqrt((cr[4] * cr[4] + ci[4] * ci[4]) << (2 * T)) + 1
            A5 = isqrt((cr[5] * cr[5] + ci[5] * ci[5]) << (2 * T)) + 1
            A6 = isqrt((cr[6] * cr[6] + ci[6] * ci[6]) << (2 * T)) + 1
            c0lo = A0 - 1
            V3n = 4 * A4 + 8 * A6 + (((2 * A3 + 4 * A5) * ENC_R2N + R2M) >> 30)
            Vn = 2 * A2 + ((A1 * ENC_R2N + R2M) >> 30) + V3n
            if tol_d * Vn > tol_n * c0lo or ((not inside) and e < bsplit):
                if e < smax:
                    e1, m2, n2 = e + 1, 2 * m, 2 * n
                    stack.append((e1, m2 - 1, n2 - 1))
                    stack.append((e1, m2 - 1, n2 + 1))
                    stack.append((e1, m2 + 1, n2 - 1))
                    stack.append((e1, m2 + 1, n2 + 1))
                    continue
                require(5 * Vn < 4 * c0lo, f"uncovered cell {(chart, e, m, n)}")
            stats["leaves"] += 1
            if e > stats["max_depth"]:
                stats["max_depth"] = e
            T2n = A0 + 2 * A2 + ((A1 * ENC_R2N + R2M) >> 30)
            h0r, h0i, h1r, h1i, h2r, h2i = cr[0], ci[0], cr[1], ci[1], cr[2], ci[2]
            n0 = h0r * h0r + h0i * h0i
            n1 = h1r * h1r + h1i * h1i
            n2_ = h2r * h2r + h2i * h2i
            ES = 315 * n0 + 210 * n1 + 196 * n2_                     # 315 E[S]
            a01r, a01i = h0r * h1r + h0i * h1i, h0i * h1r - h0r * h1i   # H0 conj(H1)
            a12r, a12i = h1r * h2r + h1i * h2i, h1i * h2r - h1r * h2i   # H1 conj(H2)
            a02r, a02i = h0r * h2r + h0i * h2i, h0i * h2r - h0r * h2i   # H0 conj(H2)
            EUr, EUi = 210 * a01r + 196 * a12r, 210 * a01i + 196 * a12i   # 315 E[U S]
            EU2r, EU2i = 112 * a02r, 280 * a02i                           # 315 E[U^2 S] = 196 H0 conj(H2) - 84 H2 conj(H0)
            EaS = 210 * n0 + 196 * n1 + 216 * n2_                          # 315 E[|U|^2 S]
            ww = m * m + n * n
            # ---------------- upper bound (chord)
            pn, Pn = c0lo - Vn, A0 + Vn
            den = pn * Pn * (Pn + pn)
            Nn = Pn * Pn + Pn * pn + pn * pn + 2 * V3n * T2n
            sb = den.bit_length() - 3 * T + 48
            sa = max(den.bit_length() - Nn.bit_length() - T + 48, 0)
            if sb < sa:
                sb = sa
            bn = (1 << (3 * T + sb)) // den                 # beta rounded down
            an_ = -((-(Nn << (T + sa))) // den)             # alpha rounded up
            aS = an_ << (sb - sa)
            M0 = 315 * aS - bn * ES
            M1r, M1i = -bn * EUr, -bn * EUi
            Ma = 210 * aS - bn * EaS
            X01 = m * M0 + M1r
            X11 = ww * M0 + 2 * (m * M1r + n * M1i) + Ma
            base = K + 5 - sb
            s0, s1, s2 = base + 4 * e, base + 3 * e, base + 2 * e
            require(s2 >= 30 and s1 >= 30, "accumulator scale K too small")
            if chart == 0:
                G_up[0] += M0 << s0
                G_up[1] += X01 << s1
                G_up[2] += X11 << s2
            else:
                G_up[2] += M0 << s0
                G_up[1] += X01 << s1
                G_up[0] += X11 << s2
            Tn = isqrt(ww << 20)                            # |w| ~ Tn / 2^10;  |w+U| <= (|w+U|^2 + t^2) / (2 t)
            g1 = -((-(1 << 40)) // (2 * Tn))
            NZ += ((g1 * X11) << (s1 - 30)) + ((Tn * M0) << (s1 - 11))
            if not inside:
                continue
            # ---------------- lower bound (tangent); only squares inside the chart disc
            epn = 2 * V3n * T2n + V3n * V3n
            tn = isqrt(((ES << (2 * T)) // 315) + epn)
            num = 3 * tn * tn - epn
            t3 = 2 * tn * tn * tn
            sb = t3.bit_length() - 3 * T + 48
            sa = max(t3.bit_length() - max(num, 1).bit_length() - T + 48, 0)
            if sb < sa:
                sb = sa
            ok = num > 0
            if ok:
                bn = -((-(1 << (3 * T + sb))) // t3)        # beta rounded up
                an_ = (num << (T + sa)) // t3               # alpha rounded down
                aS = an_ << (sb - sa)
                ok = (aS << (2 * T)) >= bn * T2n * T2n      # the bound is non-negative on the square
            if not ok:
                stats["constant_fallbacks"] += 1
                bn = 0
                an_ = (1 << (T + sa)) // Pn
                aS = an_ << (sb - sa)
            M0 = 315 * aS - bn * ES
            M1r, M1i = -bn * EUr, -bn * EUi
            M2r, M2i = -bn * EU2r, -bn * EU2i
            Ma = 210 * aS - bn * EaS
            X01 = m * M0 + M1r
            X11 = ww * M0 + 2 * (m * M1r + n * M1i) + Ma
            base = K + 5 - sb
            s0, s1, s2 = base + 4 * e, base + 3 * e, base + 2 * e
            if chart == 0:
                G_lo[0] += M0 << s0
                G_lo[1] += X01 << s1
                G_lo[2] += X11 << s2
            else:
                G_lo[2] += M0 << s0
                G_lo[1] += X01 << s1
                G_lo[0] += X11 << s2
            w2r, w2i = m * m - n * n, 2 * m * n
            m1r, m1i = m * M0 + M1r, n * M0 + M1i
            m2r = w2r * M0 + 2 * (m * M1r - n * M1i) + M2r
            m2i = w2i * M0 + 2 * (m * M1i + n * M1r) + M2i
            Nu = (1 << (4 * e)) + (ww << (2 * e)) + ww * ww
            qn = isqrt((1 << (2 * GQ + 4 * e)) // Nu)       # q <= 1 / |(1, z_c, z_c^2)|
            bq = base - GQ
            require(bq >= 0, "accumulator scale K too small")
            mom = ((M0, 0), (m1r, m1i), (m2r, m2i))
            wpow = ((1, 0), (m, n), (w2r, w2i))
            for i in range(3):
                ur, ui = wpow[i]
                for j in range(3):
                    vr, vi = mom[j]
                    val = ((ur * vr + ui * vi) * qn) << (bq + (4 - i - j) * e)
                    if chart == 0:
                        L[i][j] += val
                    else:
                        L[2 - i][2 - j] += val
    scale = 315 << K
    Glo = [Fraction(v, scale) for v in G_lo]
    Gup = [Fraction(v, scale) for v in G_up]
    Lm = [[Fraction(v, scale) for v in row] for row in L]
    lam = 5 * sing_mass                                      # (1, z)^*(1, z) <= (1 + |z|^2) I <= 5 I on |z| <= 2
    out = {
        "stats": stats, "G_lo": Glo, "G_up": Gup, "L": Lm, "sing_mass": sing_mass,
        "det_lo": Glo[0] * Glo[2] - Glo[1] ** 2,
        "det_up": (Gup[0] + lam) * (Gup[2] + lam) - Gup[1] ** 2,
        "det_L": det3(Lm),
        "N_up": [Gup[0] + sing_mass, Fraction(NZ, scale) + 2 * sing_mass, Gup[2] + 4 * sing_mass],
    }
    require(Glo[0] > 0 and out["det_lo"] > 0, "lower Gram matrix must be positive definite")
    return out


def gauss_legendre(n):
    nodes, weights = [], []
    for k in range(1, n + 1):
        x = math.cos(math.pi * (k - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        p0, p1 = 1.0, x
        for j in range(2, n + 1):
            p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
        dp = n * (x * p1 - p0) / (x * x - 1.0)
        nodes.append(x)
        weights.append(2.0 / ((1.0 - x * x) * dp * dp))
    return nodes, weights


def voronoi_polar(nth, nr, rho0=1.5):
    """Double-precision values of the frame integrals: polar coordinates centred at each root of D
    (and at 0, where |z| has its cone point) inside the Voronoi cell of that centre."""
    r4 = float_roots_of_D()
    roots = [r4[0], r4[1], r4[2], r4[2].conjugate(), r4[3], r4[3].conjugate()]
    sites = roots + [0j]

    def radius(i, th):
        ex, ey = math.cos(th), math.sin(th)
        best, arg = math.inf, -1
        sx, sy = sites[i].real, sites[i].imag
        for j, sj in enumerate(sites):
            if j != i:
                dx, dy = sj.real - sx, sj.imag - sy
                den = 2.0 * (dx * ex + dy * ey)
                if den > 1e-300:
                    val = (dx * dx + dy * dy) / den
                    if val < best:
                        best, arg = val, j
        return best, arg

    gx_t, gw_t = gauss_legendre(nth)
    gx_r, gw_r = gauss_legendre(nr)
    tot = [0.0] * 10
    two_pi, off, nscan = 2 * math.pi, 0.1234567, 1440
    for i, centre in enumerate(sites):
        others = [r for j, r in enumerate(roots) if j != i]
        cone = i == 6
        bps, prev = [], radius(i, off)[1]
        for k in range(1, nscan + 1):
            th = off + two_pi * k / nscan
            cur = radius(i, th)[1]
            if cur != prev:
                lo, hi = off + two_pi * (k - 1) / nscan, th
                for _ in range(48):
                    mid = 0.5 * (lo + hi)
                    if radius(i, mid)[1] == prev:
                        lo = mid
                    else:
                        hi = mid
                bps.append(0.5 * (lo + hi))
                prev = cur
        panels = [(bps[k], bps[k + 1]) for k in range(len(bps) - 1)] + [(bps[-1], bps[0] + two_pi)]
        for (ta, tb) in panels:
            nsub = max(1, int(math.ceil((tb - ta) / 0.6)))
            for s in range(nsub):
                a = ta + (tb - ta) * s / nsub
                b = ta + (tb - ta) * (s + 1) / nsub
                hc, hm = 0.5 * (b - a), 0.5 * (a + b)
                for xt, wt in zip(gx_t, gw_t):
                    th = hm + hc * xt
                    e = complex(math.cos(th), math.sin(th))
                    R = radius(i, th)[0]
                    r1 = min(R, rho0)
                    pieces = [(0.5 * r1 * (xr + 1.0), 0.5 * r1 * wr) for xr, wr in zip(gx_r, gw_r)]
                    if R > rho0:
                        s0 = rho0 / R if R < math.inf else 0.0
                        for xr, wr in zip(gx_r, gw_r):
                            sv = s0 + 0.5 * (1.0 - s0) * (xr + 1.0)
                            pieces.append((rho0 / sv, 0.5 * (1.0 - s0) * wr * rho0 / (sv * sv)))
                    acc = [0.0] * 10
                    for rad, wgt in pieces:
                        z = centre + rad * e
                        den = 1.0
                        for o in others:
                            den *= abs(z - o)
                        g = wgt / den * (rad if cone else 1.0)
                        xr_, a2 = z.real, z.real * z.real + z.imag * z.imag
                        unit = 1.0 / math.sqrt(1.0 + a2 + a2 * a2)
                        acc[0] += g
                        acc[1] += g * xr_
                        acc[2] += g * a2
                        acc[3] += g * math.sqrt(a2)
                        acc[4] += g * unit
                        acc[5] += g * unit * xr_
                        acc[6] += g * unit * (z.real * z.real - z.imag * z.imag)
                        acc[7] += g * unit * a2
                        acc[8] += g * unit * a2 * xr_
                        acc[9] += g * unit * a2 * a2
                    for k in range(10):
                        tot[k] += hc * wt * acc[k]
    return [4.0 * v for v in tot]


def w05_kappa():
    res = {}
    enc = exact_enclosure()
    res["enclosure_stats"] = enc["stats"]
    det_lo, det_up, det_l = enc["det_lo"], enc["det_up"], abs(enc["det_L"])
    n_prod = enc["N_up"][0] * enc["N_up"][1] * enc["N_up"][2]
    # ---- the response's four end points follow from the independent exact bounds
    require(Fraction("13.81177247") ** 2 < det_lo, "claimed lower bound of w1")
    require(det_up < Fraction("15.26912116") ** 2, "claimed upper bound of w1")
    require(Fraction("424.27725808") < det_l, "claimed lower bound of w2")
    require(n_prod < Fraction("3257.36434522"), "claimed upper bound of w2")
    w1_lo, w1_up = math.sqrt(det_lo) * (1 - 1e-12), math.sqrt(det_up) * (1 + 1e-12)
    res["w1_enclosure"] = [round(w1_lo, 6), round(w1_up, 6)]
    res["w2_enclosure"] = [round(float(det_l) * (1 - 1e-12), 4), round(float(n_prod) * (1 + 1e-12), 4)]
    kap_lo = IV.log(iv_frac(det_lo)) / 2 - IV.log(iv_frac(n_prod))
    kap_up = IV.log(iv_frac(det_up)) / 2 - IV.log(iv_frac(det_l))
    k_lo, k_up = iv_ends(kap_lo)[0], iv_ends(kap_up)[1]
    require(Fraction("-5.46315236") < k_lo and k_up < Fraction("-3.32455458"), "claimed kappa enclosure")
    res["kappa_enclosure"] = [float(k_lo), float(k_up)]
    # ---- the four specialised inequalities of BoundsWith at g = 2, eps = 1, Delta = 0, F = E = Q
    ell = IV.log(iv_int(277))
    g, eps = 2, 1
    coeff = [Fraction((1 + eps) * min(2 * g - 2, 3 * 1)), Fraction(4 * g + 2 + eps) - 1,
             Fraction(5, 3) + eps, Fraction(2 * g + 1, g - 1) * Fraction(5, 3) + eps - 1]
    require(coeff == [4, 10, Fraction(8, 3), Fraction(25, 3)], "A >= kappa - 4l, -10l, kappa - (8/3)l, -(25/3)l")
    a_lo = iv_ends(kap_lo - 8 * ell / 3)[0]
    a_up = iv_ends(kap_up - 8 * ell / 3)[1]
    require(Fraction("-20.46053238") < a_lo and a_up < Fraction("-18.32193460"), "claimed enclosure of A_*")
    require(Fraction(-91609673, 5000000) == Fraction("-18.32193460") and a_up < Fraction(-91609673, 5000000) < 0,
            "A = -91609673/5000000 and A = 0 are admissible")
    # the third inequality dominates: kappa - (8/3) l exceeds kappa - 4 l, -10 l and -(25/3) l
    ell_lo, ell_up = iv_ends(ell)
    require(k_lo - Fraction(8, 3) * ell_up > -Fraction(25, 3) * ell_lo, "third inequality dominates")
    res["A_star_enclosure"] = [float(a_lo), float(a_up)]
    rhs = [1000 + float(c * ell_lo) if i in (0, 2) else 1000 + float((c + 1) * ell_lo) for i, c in enumerate(coeff)]
    require([round(v, 4) for v in rhs] == [1022.4961, 1061.8642, 1014.9974, 1052.4908], "right-hand sides at A = 1000")
    # internal consistency of the response's displayed end points
    disp_up = IV.log(iv_frac(Fraction("15.26912116") / Fraction("424.27725808")))
    disp_lo = IV.log(iv_frac(Fraction("13.81177247") / Fraction("3257.36434522")))
    require(abs(iv_ends(disp_up)[1] - Fraction("-3.32455458")) < Fraction(1, 10 ** 8), "displayed upper end of kappa")
    require(abs(iv_ends(disp_lo)[0] - Fraction("-5.46315236")) < Fraction(1, 10 ** 8), "displayed lower end of kappa")
    thr = iv_ends(disp_up - 8 * ell / 3)
    require(Fraction("-18.3219347") < thr[0] and thr[1] < Fraction("-18.3219345"), "displayed threshold for A")
    res["displayed_threshold_A"] = round(float(thr[1]), 9)
    require(Fraction("424.27725808") / Fraction(4, 1029) > 10 ** 5, "claimed lower bound exceeds 4/1029 by five orders of magnitude")
    # ---- double-precision point values (two discretisations)
    q1, q2 = voronoi_polar(16, 24), voronoi_polar(24, 32)
    require(all(abs(a - b) < 2e-8 * max(1.0, abs(b)) for a, b in zip(q1, q2)), "quadrature discretisations disagree")
    g00, g01, g11, nz = q2[0], q2[1], q2[2], q2[3]
    lmat = [[q2[4], q2[5], q2[6]], [q2[5], q2[7], q2[8]], [q2[6], q2[8], q2[9]]]
    w1 = math.sqrt(g00 * g11 - g01 * g01)
    dl = det3(lmat)
    for got, want, tol in ((g00, 14.16284526, 2e-8), (g01, -3.93443389, 2e-8), (g11, 15.86532846, 2e-8),
                           (w1, 14.4643846, 1e-7), (nz, 12.6491559, 1e-7), (math.log(g00 * nz * g11), 7.9523486, 1e-7)):
        require(abs(got - want) < tol, f"pre-flight value {want} not reproduced: {got}")
    require(float(enc["G_lo"][0]) < g00 < float(enc["G_up"][0]) and float(enc["G_lo"][2]) < g11 < float(enc["G_up"][2]), "G")
    require(float(det_lo) < w1 * w1 < float(det_up), "numerical w1 lies outside the exact enclosure")
    require(float(det_l) < dl and g00 * nz * g11 < float(n_prod), "numerical w2 bounds lie outside the exact enclosure")
    res["numerical"] = {"G00": round(g00, 8), "G01": round(g01, 8), "G11": round(g11, 8), "w1": round(w1, 7),
                        "N_z": round(nz, 7), "N_product": round(g00 * nz * g11, 4), "det_L": round(dl, 5),
                        "kappa_identity_frame": round(math.log(w1 / (g00 * nz * g11)), 5),
                        "kappa_upper_from_det_L": round(math.log(w1 / dl), 5)}
    return res


def stage_w10_05():
    MP.prec = 240
    IV.prec = 240
    custody, text = receipts("w10_05")
    res = {"custody": custody}
    res["archive"] = w05_archive()
    res["A1_ladder"] = w05_ladder()
    res["A2_diagonal"] = w05_diagonal(text)
    res["A3_tower"] = w05_tower()
    res["A4_abc"] = w05_abc()
    res["A5_single_different"] = w05_different(text)
    res["B1_rho"] = w05_rho()
    res["B2_B3_curve_277"] = w05_curve()
    res["B4_kappa"] = w05_kappa()
    res["response_literals"] = confirm_literals(text, W05_LITERALS, "W10-05")
    return res


# ==========================================================================================
# W10-06
# ==========================================================================================
F_ASC = [3, 13, -15, -18, -1, 1]         # f = x^5 - x^4 - 18 x^3 - 15 x^2 + 13 x + 3
SQRT_DISC = 41959
PROMPT_5A = [7, 29, 41, 43, 59, 71, 151, 179, 241, 251, 257, 263, 269, 277, 313, 349, 373, 397]
PROMPT_5B = [2, 5, 11, 47, 67, 109, 127, 167, 197, 223, 229, 281, 307, 359]
W06_LITERALS = [
    r"x\longmapsto 2+2x+x^2",
    r"(1264,19790,25967,15874,15602)",
    r"3662.83756057872532581203830678169726057424",
    r"3662.83756057872532581203830678169726057425",
    r"**291496** and **286212**",
    r"=(1-11T)^2(1+17T+121T^2)",
    r"=(1+11T)^2(1-17T+121T^2)",
    r"P_m=\{\zeta_{20m}^r:r\equiv\pm1\pmod{10}\}",
    r"N_m=\{\zeta_{20m}^r:r\equiv\pm3\pmod{10}\}",
    r"**Pole order \(2+8m\)**",
    r"**Zero order \(8m\)**",
    r"O\!\left(\sqrt x\log^2(41959^8x^{12})\right)",
    r"| 3 | 8 | 7 | 2 | \(3\bmod9\) |",
    r"| 5 | 6 | 1 | \(-4\) | \(5\bmod25\) |",
    r"| 7 | 5 | 32 | 5 | \(14\bmod49\) |",
    r"2\bmod9,\qquad21\bmod25,\qquad26\bmod49",
    r"(0.371740,0.371742)",
    r"(0.386969,0.386971)",
    r"(0.606452,0.606454)",
    r"|w_i|\le\frac{31}{25}",
    r"<40000",
    r">29\,000\,000",
    r"=\log(1/R)=0.98955\ldots",
    r"P=(5,5),\quad 2P=(16,-61),\quad4P=(5,-6)=-P",
    r"=\sum_{p\in O(X)}p+68",
    r"| Ordinary primes | 21 |",
    r"| Independent order sum | 1067 |",
    r"| Shared order | 97 |",
    r"| Independent modular-prefix bits | 6821 |",
    r"| Shared integral-prefix maximum magnitude bits | 132 |",
    r"| Shared integral-prefix total magnitude bits | 6233 |",
    r"| Independent integral-prefix total magnitude bits | 43144 |",
    r"| Selected-equation index | \(19970684393192495842194004740953175\) |",
    r"| Full-ASD index bit length at \(N=97\) | 348 |",
    r"c_{361}\equiv342=-19\pmod{361}",
    r"c_{841}\equiv812=-29\pmod{841}",
    r"1+N(N+1)+11h(h+1)",
    r"127^{(p-1)/2}",
]


def reduction_rows():
    """x^5, ..., x^8 modulo f over the integers."""
    rows, cur = [], [-c for c in F_ASC[:5]]
    rows.append(tuple(cur))
    for _ in range(3):
        top = cur[4]
        cur = [(cur[i - 1] if i else 0) - top * F_ASC[i] for i in range(5)]
        rows.append(tuple(cur))
    return rows


RED = reduction_rows()
X_ELT = (0, 1, 0, 0, 0)


def mulmod(a, b, m):
    """Product in (Z/m)[x]/(f)."""
    a0, a1, a2, a3, a4 = a
    b0, b1, b2, b3, b4 = b
    c5 = a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
    c6 = a2 * b4 + a3 * b3 + a4 * b2
    c7 = a3 * b4 + a4 * b3
    c8 = a4 * b4
    r5, r6, r7, r8 = RED
    return ((a0 * b0 + r5[0] * c5 + r6[0] * c6 + r7[0] * c7 + r8[0] * c8) % m,
            (a0 * b1 + a1 * b0 + r5[1] * c5 + r6[1] * c6 + r7[1] * c7 + r8[1] * c8) % m,
            (a0 * b2 + a1 * b1 + a2 * b0 + r5[2] * c5 + r6[2] * c6 + r7[2] * c7 + r8[2] * c8) % m,
            (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + r5[3] * c5 + r6[3] * c6 + r7[3] * c7 + r8[3] * c8) % m,
            (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + r5[4] * c5 + r6[4] * c6 + r7[4] * c7 + r8[4] * c8) % m)


def polyval_mod(coeffs, yv, m):
    """sum_j coeffs[j] y^j in (Z/m)[x]/(f)."""
    acc = (coeffs[-1] % m, 0, 0, 0, 0)
    for c in reversed(coeffs[:-1]):
        acc = mulmod(acc, yv, m)
        acc = ((acc[0] + c) % m,) + acc[1:]
    return acc


def vandermonde_orbit(th, m):
    acc = None
    for i in range(5):
        ti = th[i]
        for j in range(i + 1, 5):
            tj = th[j]
            d = (ti[0] - tj[0], ti[1] - tj[1], ti[2] - tj[2], ti[3] - tj[3], ti[4] - tj[4])
            acc = d if acc is None else mulmod(acc, d, m)
    return acc


def classify_prime(p):
    """Class index 0..4 = (1, 2, 3, 5A, 5B) of Frobenius at an odd prime p not dividing 41959.

    x^p in F_p[x]/(f) by binary powering; the Frobenius map is F_p-linear, so theta^(p^(i+1)) is
    obtained from theta^(p^i) by substituting x -> x^p.  The order of Frobenius decides the classes
    1, 2, 3; for order five the oriented Vandermonde prod_{i<j} (theta^(p^i) - theta^(p^j)) = +-41959
    separates 5A (+) from 5B (-)."""
    (r50, r51, r52, r53, r54), (r60, r61, r62, r63, r64), (r70, r71, r72, r73, r74), (r80, r81, r82, r83, r84) = RED
    bits = bin(p)[2:]
    if len(bits) >= 3:
        top = int(bits[:3], 2)                    # start from x^4 .. x^7
        if top == 4:
            a0, a1, a2, a3, a4 = 0, 0, 0, 0, 1
        else:
            a0, a1, a2, a3, a4 = (c % p for c in RED[top - 5])
        rest = bits[3:]
    else:
        a0, a1, a2, a3, a4 = 0, 1, 0, 0, 0
        rest = bits[1:]
    for bit in rest:
        c5 = 2 * (a1 * a4 + a2 * a3)
        c6 = 2 * a2 * a4 + a3 * a3
        c7 = 2 * a3 * a4
        c8 = a4 * a4
        b0 = a0 * a0 + r50 * c5 + r60 * c6 + r70 * c7 + r80 * c8
        b1 = 2 * a0 * a1 + r51 * c5 + r61 * c6 + r71 * c7 + r81 * c8
        b2 = 2 * a0 * a2 + a1 * a1 + r52 * c5 + r62 * c6 + r72 * c7 + r82 * c8
        b3 = 2 * (a0 * a3 + a1 * a2) + r53 * c5 + r63 * c6 + r73 * c7 + r83 * c8
        b4 = 2 * (a0 * a4 + a1 * a3) + a2 * a2 + r54 * c5 + r64 * c6 + r74 * c7 + r84 * c8
        if bit == "1":
            a0 = (r50 * b4) % p
            a1 = (b0 + r51 * b4) % p
            a2 = (b1 + r52 * b4) % p
            a3 = (b2 + r53 * b4) % p
            a4 = (b3 + r54 * b4) % p
        else:
            a0 = b0 % p
            a1 = b1 % p
            a2 = b2 % p
            a3 = b3 % p
            a4 = b4 % p
    g = (a0, a1, a2, a3, a4)
    if g == X_ELT:
        return 0
    g2 = mulmod(g, g, p)
    g3 = mulmod(g2, g, p)
    g4 = mulmod(g2, g2, p)

    def frob(t):
        t0, t1, t2, t3, t4 = t
        return ((t0 + t1 * g[0] + t2 * g2[0] + t3 * g3[0] + t4 * g4[0]) % p,
                (t1 * g[1] + t2 * g2[1] + t3 * g3[1] + t4 * g4[1]) % p,
                (t1 * g[2] + t2 * g2[2] + t3 * g3[2] + t4 * g4[2]) % p,
                (t1 * g[3] + t2 * g2[3] + t3 * g3[3] + t4 * g4[3]) % p,
                (t1 * g[4] + t2 * g2[4] + t3 * g3[4] + t4 * g4[4]) % p)

    th2 = frob(g)
    if th2 == X_ELT:
        return 1
    th3 = frob(th2)
    if th3 == X_ELT:
        return 2
    th4 = frob(th3)
    v = vandermonde_orbit((X_ELT, g, th2, th3, th4), p)
    require(v[1:] == (0, 0, 0, 0), f"oriented Vandermonde at {p} is not a scalar")
    if v[0] == SQRT_DISC % p:
        return 3
    require(v[0] == (-SQRT_DISC) % p, f"oriented Vandermonde at {p} is not +-41959")
    return 4


def two_adic_class():
    """p = 2: both signs of 41959 agree modulo 2, so the orientation is read modulo 4."""
    claimed = (2, 2, 1, 0, 0)                               # x -> 2 + 2x + x^2
    require(polyval_mod(F_ASC, claimed, 4) == (0, 0, 0, 0, 0), "f(2 + 2x + x^2) = 0 in (Z/4)[x]/(f)")
    y0 = (0, 0, 1, 0, 0)
    fy0 = polyval_mod(F_ASC, y0, 4)
    require(all(c % 2 == 0 for c in fy0), "x^2 is a root of f modulo 2")
    gcorr = tuple((c // 2) % 2 for c in fy0)
    dval = polyval_mod([F_ASC[j] * j for j in range(1, 6)], y0, 2)
    inv = (1, 0, 0, 0, 0)
    for _ in range(30):
        inv = mulmod(inv, dval, 2)                           # d^30 = d^-1 in F_32
    require(mulmod(inv, dval, 2) == (1, 0, 0, 0, 0), "f'(x^2) is a unit: f is irreducible modulo 2")
    hcorr = mulmod(gcorr, inv, 2)
    lifted = tuple((y0[i] + 2 * hcorr[i]) % 4 for i in range(5))
    require(lifted == claimed, "Hensel lift of Frobenius modulo 4")
    th = [X_ELT, claimed]
    for _ in range(3):
        th.append(polyval_mod(list(th[-1]), claimed, 4))
    require(polyval_mod(list(th[4]), claimed, 4) == X_ELT, "the lifted Frobenius has order five")
    require(len({tuple(c % 2 for c in t) for t in th}) == 5, "five distinct conjugates modulo 2")
    v = vandermonde_orbit(th, 4)
    require(v[1:] == (0, 0, 0, 0) and v[0] in (1, 3), "2-adic Vandermonde modulo 4")
    require(SQRT_DISC % 4 == 3, "41959 = 3 mod 4")
    return 3 if v[0] == 3 else 4, v[0]


def oriented_sign_mod_p2(p):
    """Five-cycle prime p: Hensel lift of Frobenius to (Z/p^2)[x]/(f) and the sign of its Vandermonde."""
    q = p * p
    y0 = (1, 0, 0, 0, 0)
    for _ in range(p):
        y0 = mulmod(y0, X_ELT, p)                           # x^p modulo p, coefficients in [0, p)
    fy0 = polyval_mod(F_ASC, y0, q)
    require(all(c % p == 0 for c in fy0), "x^p is a root of f modulo p")
    dval = polyval_mod([F_ASC[j] * j for j in range(1, 6)], y0, p)
    inv, base, e = (1, 0, 0, 0, 0), dval, p ** 5 - 2         # F_p[x]/(f) is the field with p^5 elements
    while e:
        if e & 1:
            inv = mulmod(inv, base, p)
        base = mulmod(base, base, p)
        e >>= 1
    require(mulmod(inv, dval, p) == (1, 0, 0, 0, 0), "f'(x^p) is invertible")
    corr = mulmod(tuple(c // p for c in fy0), inv, p)
    phi = tuple((y0[i] - p * corr[i]) % q for i in range(5))
    require(polyval_mod(F_ASC, phi, q) == (0, 0, 0, 0, 0), "Frobenius lift modulo p^2")
    th = [X_ELT, phi]
    for _ in range(3):
        th.append(polyval_mod(list(th[-1]), phi, q))
    require(polyval_mod(list(th[4]), phi, q) == X_ELT, "the lifted Frobenius has order five")
    v = vandermonde_orbit(th, q)
    require(v[1:] == (0, 0, 0, 0) and v[0] in (SQRT_DISC % q, (-SQRT_DISC) % q), "Vandermonde modulo p^2 is +-41959")
    return (1 if v[0] == SQRT_DISC % q else -1), phi


def a5_characters():
    res = {}
    perms = [p for p in itertools.permutations(range(5))
             if sum(1 for i in range(5) for j in range(i) if p[j] > p[i]) % 2 == 0]
    require(len(perms) == 60, "|A5| = 60")
    comp = lambda a, b: tuple(a[b[i]] for i in range(5))
    inv = lambda a: tuple(sorted(range(5), key=lambda i: a[i]))
    ident = tuple(range(5))

    def order(a):
        k, cur = 1, a
        while cur != ident:
            cur = comp(cur, a)
            k += 1
        return k

    cyc = (1, 2, 3, 4, 0)
    class_a = {comp(comp(x, cyc), inv(x)) for x in perms}
    require(len(class_a) == 12 and comp(cyc, cyc) not in class_a, "two classes of elements of order five")

    def cls(a):
        o = order(a)
        return {1: 0, 2: 1, 3: 2}[o] if o != 5 else (3 if a in class_a else 4)

    sizes = [sum(1 for a in perms if cls(a) == c) for c in range(5)]
    require(sizes == [1, 15, 20, 12, 12], "class sizes")
    # values in Q(sqrt 5) as pairs (a, b) = a + b sqrt 5
    Q5 = lambda a, b=0: (Fraction(a), Fraction(b))
    phi, phic = Q5(Fraction(1, 2), Fraction(1, 2)), Q5(Fraction(1, 2), Fraction(-1, 2))
    add5 = lambda u, v: (u[0] + v[0], u[1] + v[1])
    mul5 = lambda u, v: (u[0] * v[0] + 5 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])
    chars = {
        "1": [Q5(1)] * 5,
        "3": [Q5(3), Q5(-1), Q5(0), phi, phic],
        "3'": [Q5(3), Q5(-1), Q5(0), phic, phi],
        "4": [Q5(4), Q5(0), Q5(1), Q5(-1), Q5(-1)],
        "5": [Q5(5), Q5(1), Q5(-1), Q5(0), Q5(0)],
    }

    def inner(u, v):
        tot = Q5(0)
        for c in range(5):
            tot = add5(tot, mul5(Q5(sizes[c]), mul5(u[c], v[c])))
        return (tot[0] / 60, tot[1] / 60)

    names = list(chars)
    for a in names:
        for b in names:
            require(inner(chars[a], chars[b]) == Q5(1 if a == b else 0), f"orthogonality <{a},{b}>")
    cadd = lambda *cs: [tuple(sum(c[i][k] for c in cs) for k in (0, 1)) for i in range(5)]
    cmul = lambda u, v: [mul5(u[i], v[i]) for i in range(5)]
    delta = [Q5(0), Q5(0), Q5(0), Q5(1), Q5(-1)]
    diff = [(chars["3"][i][0] - chars["3'"][i][0], chars["3"][i][1] - chars["3'"][i][1]) for i in range(5)]
    require(diff == [mul5(Q5(0, 1), d) for d in delta], "chi_3 - chi_3' = sqrt5 (1_5A - 1_5B)")
    require(cmul(chars["3"], chars["3"]) == cadd(chars["1"], chars["3"], chars["5"]), "chi_3 x chi_3")
    require(cmul(chars["3'"], chars["3'"]) == cadd(chars["1"], chars["3'"], chars["5"]), "chi_3' x chi_3'")
    require(cmul(chars["3"], chars["3'"]) == cadd(chars["4"], chars["5"]), "chi_3 x chi_3'")
    require(cadd(chars["1"], *[chars["3"]] * 3, *[chars["3'"]] * 3, *[chars["4"]] * 4, *[chars["5"]] * 5)
            == [Q5(60), Q5(0), Q5(0), Q5(0), Q5(0)], "regular character")
    reps = [next(a for a in perms if cls(a) == c) for c in range(5)]

    def generated(gens):
        grp, frontier = {ident}, [ident]
        while frontier:
            nxt = []
            for a in frontier:
                for g in gens:
                    b = comp(a, g)
                    if b not in grp:
                        grp.add(b)
                        nxt.append(b)
            frontier = nxt
        return grp

    refl = (0, 4, 3, 2, 1)
    subgroups = {
        "C1": generated([]), "C2": generated([(1, 0, 3, 2, 4)]), "C3": generated([(1, 2, 0, 3, 4)]),
        "V4": generated([(1, 0, 3, 2, 4), (2, 3, 0, 1, 4)]), "C5": generated([cyc]),
        "S3": generated([(1, 2, 0, 3, 4), (1, 0, 2, 4, 3)]), "D5": generated([cyc, refl]),
        "A4": generated([(1, 2, 0, 3, 4), (1, 0, 3, 2, 4)]), "A5": set(perms),
    }
    require([len(subgroups[k]) for k in ("C1", "C2", "C3", "V4", "C5", "S3", "D5", "A4", "A5")] == [1, 2, 3, 4, 5, 6, 10, 12, 60],
            "subgroup orders")

    def induce(sub, value):
        out = []
        for rep in reps:
            tot = 0
            for x in perms:
                y = comp(comp(inv(x), rep), x)
                if y in sub:
                    tot += value(y)
            out.append(tot / len(sub))
        return out

    blind = 0
    for name, sub in subgroups.items():
        pi = induce(sub, lambda y: 1)
        require(pi[3] == pi[4], f"permutation character of A5/{name} separates 5A from 5B")
        require(abs(sum(sizes[c] * pi[c] * (diff[c][1]) for c in range(5))) < 1e-12, "<pi, chi_3 - chi_3'> = 0")
        blind += 1
    res["blind_permutation_characters"] = blind
    val = lambda name: [float(v[0]) + float(v[1]) * math.sqrt(5.0) for v in chars[name]]
    close = lambda u, v: all(abs(a - b) < 1e-9 for a, b in zip(u, v))
    vsum = lambda *names_: [sum(col) for col in zip(*[val(nm) for nm in names_])]
    c5 = subgroups["C5"]
    expo = {}
    cur = ident
    for k in range(5):
        expo[cur] = k
        cur = comp(cur, cyc)
    zeta = complex(math.cos(2 * math.pi / 5), math.sin(2 * math.pi / 5))
    ind = {j: [complex(v) for v in induce(c5, lambda y, j=j: zeta ** (j * expo[y]))] for j in range(5)}
    require(all(abs(v.imag) < 1e-9 for j in ind for v in ind[j]), "induced characters are real")
    real = {j: [v.real for v in ind[j]] for j in ind}
    a_lab = close(real[1], vsum("3", "4", "5"))
    require(a_lab or close(real[1], vsum("3'", "4", "5")), "Ind psi is chi_3 + chi_4 + chi_5 up to the labelling of psi")
    lab = ("3", "3'") if a_lab else ("3'", "3")
    require(close(real[2], vsum(lab[1], "4", "5")) and close(real[1], real[4]) and close(real[2], real[3]), "Ind psi^2, H1 = H4, H2 = H3")
    require(close(real[0], vsum("1", "3", "3'", "5")), "Ind_{C5} 1 = 1 + chi_3 + chi_3' + chi_5")
    d5 = subgroups["D5"]
    require(close(induce(d5, lambda y: 1), vsum("1", "5")), "Ind_{D5} 1")
    require(close(induce(d5, lambda y: 1 if y in c5 else -1), vsum("3", "3'")), "Ind_{D5} sgn")
    a4, v4 = subgroups["A4"], subgroups["V4"]
    require(close(induce(a4, lambda y: 1), vsum("1", "4")), "Ind_{A4} 1")
    t3 = (1, 2, 0, 3, 4)
    coset = {}
    for k in range(3):
        for y in v4:
            coset[comp(y, tuple(itertools.accumulate([ident] + [t3] * k, comp))[-1])] = k
    om = complex(-0.5, math.sqrt(3) / 2)
    ind_om = induce(a4, lambda y: om ** coset[y])
    require(close([v.real for v in ind_om], val("5")) and all(abs(v.imag) < 1e-9 for v in ind_om), "Ind_{A4} omega = chi_5")
    # delta(g^k) = chi_5(k) delta(g);  #{g : g^2 in 5A} = #{g : g^2 in 5B} = 12
    leg = [0, 1, -1, -1, 1]
    dval = lambda a: {3: 1, 4: -1}.get(cls(a), 0)
    for a in perms:
        cur = ident
        for k in range(1, 11):
            cur = comp(cur, a)
            require(dval(cur) == leg[k % 5] * dval(a), "delta(g^k) = chi_5(k) delta(g)")
    sq = [cls(comp(a, a)) for a in perms]
    require(sq.count(3) == 12 and sq.count(4) == 12, "squares in 5A and 5B")
    # tame inertia C3 at 41959: a(chi) = chi(1) - dim chi^(C3); zeta_K = zeta L3 L3' L5 for K = L^(C5)
    cond = {nm: chars[nm][0][0] - (chars[nm][0][0] + 2 * chars[nm][2][0]) / 3 for nm in names}
    require([cond[nm] for nm in names] == [0, 2, 2, 2, 4], "Artin conductor exponents (2, 2, 2, 4)")
    require(sum(chars[nm][0][0] * cond[nm] for nm in names) == 40, "d_L = 41959^40")
    require(cond["1"] + cond["3"] + cond["3'"] + cond["5"] == 8 and 5 * 8 == 40, "d_K = 41959^8, and L/K is unramified")
    res["conductor_exponents"] = [int(cond[nm]) for nm in names]
    res["class_sizes"] = sizes
    return res


def w06_census(text):
    res = {}
    xs = sp.symbols("x")
    fpoly = sum(c * xs ** i for i, c in enumerate(F_ASC))
    require(sp.discriminant(fpoly, xs) == SQRT_DISC ** 2 and sp.isprime(SQRT_DISC), "disc f = 41959^2, 41959 prime")
    require(RED == [(-3, -13, 15, 18, 1), (-3, -16, 2, 33, 19), (-57, -250, 269, 344, 52), (-156, -733, 530, 1205, 396)],
            "reduction rows")
    fac = sp.Poly(fpoly, xs, modulus=SQRT_DISC).factor_list()[1]
    require(sorted((int(g.degree()), int(e)) for g, e in fac) == [(1, 1), (1, 1), (1, 3)], "f mod 41959 = cube * linear * linear")
    primes = primes_upto(10 ** 6)
    require(len(primes) == 78498, "pi(10^6)")
    cls2, v2 = two_adic_class()
    require(cls2 == 4 and v2 == 1, "p = 2 is 5B (Vandermonde 1 = -41959 mod 4)")
    classes = {2: cls2}
    for p in primes[1:]:
        if p != SQRT_DISC:
            classes[p] = classify_prime(p)
    # independent slow method for p < 2000: number of roots of f in F_p
    root_class = {5: (0,), 1: (1,), 2: (2,), 0: (3, 4)}
    for p in primes:
        if p >= 2000:
            break
        f0, f1, f2, f3, f4 = F_ASC[:5]
        nroots = sum(1 for a in range(p) if ((((a + f4) * a + f3) * a + f2) * a + f1) * a % p == (-f0) % p)
        require(classes[p] in root_class[nroots], f"root count and Frobenius order disagree at {p}")
    require([p for p in primes if p <= 400 and classes.get(p) == 3] == PROMPT_5A, "5A list through 400")
    require([p for p in primes if p <= 400 and classes.get(p) == 4] == PROMPT_5B, "5B list through 400")
    # committed finding R4 (attacks/wave-10/fable_meet_the_integers_core_definition.md): census to 20000,
    # the Frobenius lifts modulo 9 and 25, and the signs -, +, - of the oriented product at 5, 7, 11
    cnt = [sum(1 for p in primes if p <= 20000 and classes.get(p) == c) for c in range(5)]
    b20k = math.fsum((1 if classes[p] == 3 else -1) * math.log(p) for p in primes if p <= 20000 and classes[p] >= 3)
    require(cnt == [35, 584, 724, 462, 457] and sum(cnt) == 2262, f"census to 20000: {cnt}")
    require(abs(b20k - 67.2642) < 5e-5 and abs(b20k / math.sqrt(20000) - 0.4756) < 5e-5, f"oriented sum to 20000: {b20k}")
    signs = {p: oriented_sign_mod_p2(p) for p in (5, 7, 11)}
    require([signs[p][0] for p in (5, 7, 11)] == [-1, 1, -1] == [1 if classes[p] == 3 else -1 for p in (5, 7, 11)],
            "signs modulo p^2 at 5, 7, 11")
    require(signs[5][1] == (7, 2, 10, 18, 11), "Frobenius lift modulo 25")
    phi3, x3 = (6, 3, 3, 1, 3), mulmod(mulmod(X_ELT, X_ELT, 3), X_ELT, 3)
    require(tuple(c % 3 for c in phi3) == x3 and polyval_mod(F_ASC, phi3, 9) == (0, 0, 0, 0, 0), "Frobenius lift modulo 9")
    res["committed_R4_cross_check"] = {"census_20000": cnt, "oriented_sum_20000": round(b20k, 4), "signs_5_7_11": [-1, 1, -1]}
    claimed = {
        5000: (669, [11, 164, 216, 133, 145], "-86.811094894920749", "-1.227694277648547"),
        10 ** 4: (1229, [21, 316, 385, 257, 250], "82.633805317075005", "0.826338053170750"),
        10 ** 5: (9591, [161, 2488, 3147, 1903, 1892], "167.795430733017696", "0.530615742085353"),
        10 ** 6: (78497, [1264, 19790, 25967, 15874, 15602], "3662.837560578725326", "3.662837560578725"),
    }
    rows, counts, pa, pb, idx = {}, [0] * 5, 1, 1, 0
    for X in sorted(claimed):
        while idx < len(primes) and primes[idx] <= X:
            p = primes[idx]
            idx += 1
            if p == SQRT_DISC:
                continue
            c = classes[p]
            counts[c] += 1
            if c == 3:
                pa *= p
            elif c == 4:
                pb *= p
        total, census, b5_s, ratio_s = claimed[X]
        require(sum(counts) == total and counts == census, f"census at {X}: {counts}")
        b5 = MP.log(MP.mpf(pa)) - MP.log(MP.mpf(pb))
        require(abs(b5 - MP.mpf(b5_s)) < MP.mpf(10) ** -15, f"B5({X}) = {b5}")
        require(abs(b5 / MP.sqrt(X) - MP.mpf(ratio_s)) < MP.mpf(10) ** -15, f"B5({X}) / sqrt X")
        rows[str(X)] = {"unramified_primes": total, "census": list(counts), "B5": mpmath.nstr(b5, 22)}
    res["rows"] = rows
    require((pa.bit_length(), pb.bit_length()) == (291496, 286212), "bit lengths of P_A and P_B")
    res["PA_PB_bits"] = [pa.bit_length(), pb.bit_length()]
    q = (pa << 400) // pb                                    # P_A / P_B in [q, q + 1] / 2^400
    enc = IV.log(IV.mpf([mpmath.mpf(q, prec=IV.prec, rounding="f"), mpmath.mpf(q + 1, prec=IV.prec, rounding="c")])) - 400 * IV.log(2)
    lo, hi = iv_ends(enc)
    require(Fraction("3662.83756057872532581203830678169726057424") < lo and hi < Fraction("3662.83756057872532581203830678169726057425"),
            "40-digit enclosure of B5(10^6)")
    res["B5_1e6_enclosure_width"] = float(hi - lo)
    # Moebius inversion  B5(x) = sum_k mu(k) chi_5(k) Psi_delta(x^(1/k))  on the census data (x = 10^6)
    x = 10 ** 6
    delta = {p: (1 if c == 3 else -1) for p, c in classes.items() if c >= 3}
    logs = {p: math.log(p) for p in delta}
    leg = [0, 1, -1, -1, 1]
    b_at = lambda nroot: math.fsum(d * logs[p] for p, d in delta.items() if p ** nroot <= x)
    bvals = {n: b_at(n) for n in range(1, 21)}
    psi = lambda j: math.fsum(leg[k % 5] * bvals[j * k] for k in range(1, 20 // j + 1))
    mobius = lambda k: int(sp.mobius(k))
    back = math.fsum(mobius(j) * leg[j % 5] * psi(j) for j in range(1, 21))
    require(abs(back - bvals[1]) < 1e-9, "Moebius inversion on the census data")
    require(abs((psi(1) - bvals[1]) + bvals[2]) < 60.0, "prime-square part of Psi_delta is -B5(sqrt x) up to higher powers")
    res["psi_delta_1e6"] = round(psi(1), 6)
    lits = [f"| \\({'5000' if X == 5000 else '10^' + str(len(str(X)) - 1)}\\) | {'**' if X == 10 ** 6 else ''}{claimed[X][0]}{'**' if X == 10 ** 6 else ''} |"
            for X in claimed]
    lits += [f"\\(({','.join(str(v) for v in claimed[X][1])})\\)" for X in claimed]
    lits += [f"\\({claimed[X][2]}\\)" for X in claimed] + [f"\\({claimed[X][3]}\\)" for X in claimed]
    res["literals"] = confirm_literals(text, lits, "A4 table")
    return res


def w06_analytic():
    res = {}
    b = lambda s: 2 ** (-s) * MP.log(2) + 2 ** (1 - s) * (MP.log(2) / (s - 1) + 1 / (s - 1) ** 2)
    for s in (2, 3, MP.mpf("3.5"), 6, 12, 102):
        require(-MP.zeta(s, derivative=1) / MP.zeta(s) <= b(s), f"-zeta'/zeta <= b at {s}")
    require(all(MP.digamma(u) <= MP.log(u) for u in (MP.mpf("0.1"), 1, MP.mpf("3.5"), 50, 5000)), "digamma(u) <= log u")
    bounds = {}
    for T in (10, 100, 1000):
        sig, a = T + 2, MP.mpf(2 * T + 3) / 2
        F = (a * a + T * T) / a
        val = F / MP.sqrt(5) * (2 * MP.log(41959) + 3 * MP.log(sig / (2 * MP.pi)) + 6 * b(sig))
        bounds[str(T)] = round(float(val), 4)
    res["residue_bound"] = bounds
    return res


def w06_tensor():
    res = {}
    T = sp.symbols("T")
    r5 = sp.sqrt(5)
    comp_mat = lambda e1, e2: sp.Matrix([[0, -e2], [1, e1]])       # characteristic polynomial X^2 - e1 X + e2
    A, B = comp_mat(-r5, 11), comp_mat(r5, 11)
    require(sp.expand((sp.eye(2) - T * A).det() - (1 + r5 * T + 11 * T ** 2)) == 0, "V has reciprocal polynomial L_3")
    kron = lambda M, N: sp.Matrix(4, 4, lambda i, j: M[i // 2, j // 2] * N[i % 2, j % 2])
    self_t = sp.expand((sp.eye(4) - T * kron(A, A)).det())
    mixed_t = sp.expand((sp.eye(4) - T * kron(A, B)).det())
    require(sp.expand(self_t - (1 - 11 * T) ** 2 * (1 + 17 * T + 121 * T ** 2)) == 0, "det(1 - T F | V x V)")
    require(sp.expand(mixed_t - (1 + 11 * T) ** 2 * (1 - 17 * T + 121 * T ** 2)) == 0, "det(1 - T F | V x V')")
    require(sp.Rational(mixed_t.subs(T, sp.Rational(1, 11))) == sp.Rational(20, 11), "mixed determinant at T = 1/11")
    require(sp.expand((sp.eye(2) - T * A * A).det() - (1 + 17 * T + 121 * T ** 2)) == 0
            and sp.expand((sp.eye(2) - T * B * B).det() - (1 + 17 * T + 121 * T ** 2)) == 0, "quadratic constant-field extension is blind")
    phi, phic = (1 + r5) / 2, (1 - r5) / 2
    for m in (1, 2, 3):
        U = 11 ** m * T ** (2 * m)
        Qm, Qmc = 1 - phi * U + U ** 2, 1 - phic * U + U ** 2
        require(sp.expand(Qm * Qmc - (1 - U + U ** 2 - U ** 3 + U ** 4)) == 0, "Q_m Q_m' = Phi_10(11^m T^(2m))")
        require(sp.expand(Qm - Qmc + r5 * U) == 0, "first changed coefficient -11^m sqrt5 in degree 2m")
    # zeta_10^r + zeta_10^-r equals phi exactly for r = +-1 and phi' exactly for r = +-3 (mod 10)
    for r in range(10):
        cval = 2 * math.cos(2 * math.pi * r / 10)
        require((abs(cval - (1 + math.sqrt(5)) / 2) < 1e-12) == (r in (1, 9)), "spectrum of Q_m")
        require((abs(cval - (1 - math.sqrt(5)) / 2) < 1e-12) == (r in (3, 7)), "spectrum of Q_m'")
    for m in range(1, 201):
        M = 20 * m
        P = {r for r in range(M) if r % 10 in (1, 9)}
        N = {r for r in range(M) if r % 10 in (3, 7)}
        require(len(P) == len(N) == 4 * m and not (P & N), "sizes and disjointness")
        require(all((-r) % M in P for r in P) and all((-r) % M in N for r in N), "inverse-closed")
        require(all((r + 10 * m) % M in P for r in P) and all((r + 10 * m) % M in N for r in N), "closed under u -> -u")
        nmult = {r: 1 for r in P}
        nmult.update({r: -1 for r in N})                     # counterfeit V:  + P_m - N_m
        self_mult = 2 + sum(nmult[r] * nmult[(-r) % M] for r in nmult)
        mixed_mult = sum(nmult[r] * (-nmult[(-r) % M]) for r in nmult)   # counterfeit V': - P_m + N_m
        require(self_mult == 2 + 8 * m and mixed_mult == -8 * m, f"tensor multiplicities at m = {m}")
    res["counterfeit_m_checked"] = 200
    # slopes: sqrt 5 = +-4 is a unit of Z_11, so L_3 has slopes 0, 1 and unit roots 7, 4; Q_m roots have slope 1/2
    require(4 * 4 % 11 == 5 and {(-4) % 11, 4 % 11} == {7, 4}, "unit roots 7 and 4")
    # geometric quadratic cover with prescribed characters at v = 1, 2, 3 over F_11
    v = sp.symbols("v")
    want = {1: 1, 2: -1, 3: 1}
    resid = {1: 3, 2: 2, 3: 4}                               # 3, 4 squares and 2 a non-square modulo 11
    require(all(pow(resid[a], 5, 11) == (1 if want[a] == 1 else 10) for a in want), "prescribed residues")
    h0 = sp.Poly(sp.interpolate([(a, resid[a]) for a in sorted(want)], v), v)
    h_mod = [int(co) % 11 for co in sp.Poly(sp.expand((v - 1) * (v - 2) * (v - 3) * v ** 2), v).all_coeffs()[::-1]]
    for i, co in enumerate(h0.all_coeffs()[::-1]):           # h = h_0 + M v^N with M = (v-1)(v-2)(v-3), N = 2
        h_mod[i] = (h_mod[i] + int(co.p) * pow(int(co.q), -1, 11)) % 11
    require(len(h_mod) - 1 == 5 and h_mod[-1] != 0, "odd degree: infinity ramifies")
    h_at = lambda a: sum(co * pow(a, i, 11) for i, co in enumerate(h_mod)) % 11
    require(all(h_at(a) == resid[a] and pow(h_at(a), 5, 11) == (1 if want[a] == 1 else 10) for a in want), "prescribed quadratic weights")
    res["quadratic_cover_h_mod_11"] = h_mod
    return res


# ---- 11a1 ---------------------------------------------------------------------------------
PROMPT_AP = {2: -2, 3: -1, 5: 1, 7: -2, 11: 1, 13: 4, 17: -2, 19: 0, 23: -1, 29: 0, 31: 7, 37: 3, 41: -8, 43: -6, 47: 8,
             53: -6, 59: 5, 61: 12, 67: -7, 71: -3, 73: 4, 79: -10, 83: -6, 89: 15, 97: -7}
PROMPT_C15 = [1, 0, -1, 2, -19, -6, 5, -108, 691, 200, 89, 6490, -26139, -6482, -8891]


def formal_differential(N):
    """c_1..c_N with omega = dT / F_w(T, w(T)) = sum c_n T^(n-1) dT, F = 20w^3 + (10T-1)w^2 + (1+T^2)w - T^3."""
    w, sq, cu = [0] * N, [0] * N, [0] * N
    for n in range(3, N):
        if n >= 6:
            a = w[3:n - 2]
            sq[n] = sum(map(mul, a, a[::-1]))
        if n >= 9:
            cu[n] = sum(map(mul, w[3:n - 5], sq[6:n - 2][::-1]))
        w[n] = (1 if n == 3 else 0) - w[n - 2] + sq[n] - 10 * sq[n - 1] - 20 * cu[n]
    fw = [(1 if k in (0, 2) else 0) - 2 * w[k] + (20 * w[k - 1] if k else 0) + 60 * sq[k] for k in range(N)]
    inv = [0] * N
    inv[0] = 1
    for n in range(1, N):
        inv[n] = -sum(map(mul, fw[1:n + 1], inv[0:n][::-1]))
    return [None] + inv, w, sq, cu


def eta_newform(N):
    """a_1..a_N of q prod (1 - q^n)^2 (1 - q^(11n))^2 by the pentagonal number theorem and packed products."""
    SH = 64                                                  # every coefficient involved is below 2^62 in modulus
    mask = (1 << (SH * N)) - 1

    def pentagonal(step):
        acc, k = 0, 0
        while True:
            e1 = step * (k * (3 * k - 1) // 2)
            if e1 >= N:
                break
            sign = -1 if k & 1 else 1
            acc += sign << (SH * e1)
            e2 = step * (k * (3 * k + 1) // 2)
            if k and e2 < N:
                acc += sign << (SH * e2)
            k += 1
        return acc

    p1, p11 = pentagonal(1), pentagonal(11)
    prod = (p1 * p1) & mask
    prod = (prod * p11) & mask
    prod = (prod * p11) & mask
    step = SH // 8
    half = 1 << (SH - 2)
    off = int.from_bytes(half.to_bytes(step, "little") * N, "little")     # 2^(SH-2) in every slot
    raw = ((prod + off) & mask).to_bytes(step * N, "little")
    out = [0] + [int.from_bytes(raw[i * step:(i + 1) * step], "little") - half for i in range(N)]
    require(max(abs(t) for t in out) < 1 << 40, "packed coefficients must stay far from the slot boundary")
    return out


def w06_e11(text):
    res = {}
    NC, NA = 1000, 20000
    c, w, sq, cu = formal_differential(NC)
    a = eta_newform(NA)
    primes = primes_upto(NA)
    require(c[1:16] == PROMPT_C15 and c[25] == 1720374151 and c[49] == 20554567301256440491, "c_1..c_15, c_25, c_49")
    # w really solves the cubic to the computed order
    for n in range(NC):
        lhs = 20 * cu[n] + 10 * (sq[n - 1] if n else 0) - sq[n] + w[n] + (w[n - 2] if n >= 2 else 0) - (1 if n == 3 else 0)
        require(lhs == 0, "F(T, w(T)) = 0")
    require(all(a[p] == v for p, v in PROMPT_AP.items()), "a_p for p <= 97")
    for p in (q for q in primes if q < 100 and q != 11):
        sqc = {}
        for yv in range(p):
            sqc[(yv * yv + yv) % p] = sqc.get((yv * yv + yv) % p, 0) + 1
        npts = 1 + sum(sqc.get((xv ** 3 - xv * xv - 10 * xv - 20) % p, 0) for xv in range(p))
        require(p + 1 - npts == a[p], f"point count at {p}")
    # Hecke multiplicativity of the eta product, Hasse and divisor bounds
    for p in (q for q in primes if q < 60 and q != 11):
        for n in range(1, NA // p + 1):
            require(a[p * n] == a[p] * a[n] - (p * a[n // p] if n % p == 0 else 0), "T_p eigen-relation")
    ndiv = [0] * (NA + 1)
    for dv in range(1, NA + 1):
        for mult in range(dv, NA + 1, dv):
            ndiv[mult] += 1
    require(all(a[n] * a[n] <= ndiv[n] * ndiv[n] * n and ndiv[n] * ndiv[n] * n <= 4 * n * n for n in range(1, NA + 1)), "|a_n| <= d(n) sqrt n <= 2n")
    good = [p for p in primes if p != 11]
    require(all(a[p] * a[p] <= 4 * p for p in good), "Hasse bound")
    # ---- Atkin-Swinnerton-Dyer congruences
    asd = 0
    for p in (q for q in good if q < NC):
        for n in range(1, NC // p + 1):
            val = c[n * p] - a[p] * c[n] + (p * c[n // p] if n % p == 0 else 0)
            require(val % p ** (1 + vp(n, p)) == 0, f"ASD congruence at (p, n) = {(p, n)}")
            asd += 1
    res["asd_congruences"] = asd
    require((c[5] - a[5] * c[1], c[9] - a[3] * c[3] + 3 * c[1]) == (-20, 693), "exact Honda equality fails")
    # ---- B1: least order and precision in the ASD decoder
    ordinary = [p for p in good if p < 100 and a[p] % p != 0]
    require(len(ordinary) == 21 and [p for p in good if p < 1000 and a[p] % p == 0] == [2, 19, 29, 199, 569, 809], "ordinary / supersingular")

    def candidates(p, n, k):
        out = []
        for cand in range(-isqrt(4 * p), isqrt(4 * p) + 1):
            if all((c[r * p] - cand * c[r] + (p * c[r // p] if r % p == 0 else 0)) % p ** min(k, 1 + vp(r, p)) == 0
                   for r in range(1, n // p + 1)):
                out.append(cand)
        return out

    table, lits = [], []
    for p in ordinary:
        best = None
        for n in range(1, p * p + 1):
            if n % p:
                continue                                   # no new congruence unless p divides n
            for k in (1, 2, 3):
                if len(candidates(p, n, k)) == 1:
                    best = (n, k)
                    break
            if best:
                break
        require(len(candidates(p, p - 1, 3)) > 1, "below order p nothing is decided")
        after = candidates(p, p, 1)
        want = (p * p, 2) if p in (3, 5, 7) else (p, 1)
        require(best == want and a[p] in after and candidates(p, best[0], best[1]) == [a[p]], f"least (n, k) at {p}: {best}")
        if p in (3, 5, 7):
            require(len(candidates(p, p * p - 1, 9)) == 2 and len(candidates(p, p * p, 1)) == 2, "order p^2 and precision p^2 are both needed")
        table.append([p, a[p], c[p] % p, after, best[0], p ** best[1]])
        fmt = lambda t: f"\\({t}\\)" if t < 0 else str(t)
        lits.append(f"| {p} | {fmt(a[p])} | {c[p] % p} | \\(\\{{{','.join(str(t) for t in after)}\\}}\\) | {best[0]} | {p ** best[1]} |")
    res["decoder_table"] = table
    # committed finding R3: c_p = a_p (mod p) at every prime through 359, and Hasse decoding at the 66 primes 17..359
    require(all((c[p] - a[p]) % p == 0 for p in primes if p <= 359), "c_p = a_p mod p for every prime p <= 359")
    hasse = [p for p in primes if 17 <= p <= 359]
    require(len(hasse) == 66 and all(candidates(p, p, 1) == [a[p]] for p in hasse), "Hasse decoding at the 66 primes from 17 to 359")
    res["committed_R3_cross_check"] = {"primes_17_to_359": len(hasse)}
    second = []
    for p in (3, 5, 7):
        q = p * p
        cp, cpp = c[p] % q, c[q] % q
        ratio = cpp * pow(cp, -1, q) % q
        wrong = [t for t in candidates(p, p, 1) if t != a[p]][0]
        fail = (c[q] - wrong * c[p] + p) % q
        require((ratio + p * pow(ratio, -1, q) - a[p]) % q == 0, "alpha + p/alpha = a_p modulo p^2")
        require((c[q] - a[p] * c[p] + p) % q == 0 and fail != 0, "order p^2 separates the two candidates")
        second.append([p, cp, cpp, wrong, fail, ratio])
    require(second == [[3, 8, 7, 2, 3, 2], [5, 6, 1, -4, 5, 21], [7, 5, 32, 5, 14, 26]], f"second-order data: {second}")
    require([c[q] - a[p] * c[p] + p for p, q in ((3, 9), (5, 25), (7, 49))] == [693, 1720374175, 20554567301256440508], "prompt values")
    res["second_order"] = second
    # ---- B2: Cartier scalar from the cubic and the finite eta product
    for p in (q for q in good if 2 < q < 100):
        poly = [1]
        base = [-79 % p, -40 % p, -4 % p, 4]
        for _ in range((p - 1) // 2):
            nxt = [0] * (len(poly) + 3)
            for i, u in enumerate(poly):
                if u:
                    for j, t in enumerate(base):
                        nxt[i + j] = (nxt[i + j] + u * t) % p
            poly = nxt
        require(len(poly) - 1 == 3 * (p - 1) // 2 and (poly[p - 1] - a[p]) % p == 0, f"Cartier coefficient at {p}")
    require(4 + 4 + 40 + 79 == 127, "coefficient sum of the cubic")
    for p in (5, 7, 13):
        N = p - 1
        hh = N // 11
        poly = [0, 1]
        for n in list(range(1, N + 1)) * 2 + [11 * n for n in range(1, hh + 1)] * 2:
            nxt = poly + [0] * n
            for i, u in enumerate(poly):
                nxt[i + n] -= u
            poly = nxt
        require(len(poly) - 1 == 1 + N * (N + 1) + 11 * hh * (hh + 1), "degree of the finite eta product")
        require(sum(abs(t) for t in poly) <= 4 ** (N + hh) and poly[1:p + 1] == a[1:p + 1], "finite product through q^p")
    # ---- B5: supersingular primes
    require((a[19], a[29], c[19] % 19, c[29] % 29, c[361] % 361, c[841] % 841) == (0, 0, 0, 0, 342, 812), "supersingular data")
    res["supersingular"] = {"c361_mod_361": c[361] % 361, "c841_mod_841": c[841] % 841}
    # ---- growth certificate
    Ts, ws = sp.symbols("T w")
    Fc = 20 * ws ** 3 + (10 * Ts - 1) * ws ** 2 + (1 + Ts ** 2) * ws - Ts ** 3
    sextic = [79, 20, 138, -316, 3519, 860, 10380]
    require(sp.expand(sp.discriminant(Fc, ws) + sum(co * Ts ** i for i, co in enumerate(sextic))) == 0, "disc_w F = -(branch sextic)")
    require(sp.diff(Fc, ws).subs({Ts: 0, ws: 0}) == 1, "F_w(0,0) = 1")
    approx = mpmath.polyroots(sextic[::-1], maxsteps=200, extraprec=200)
    encl = []
    for z in approx:
        zr, zi = Fraction(float(z.real)), Fraction(float(z.imag))
        pr = pi_ = dr = di = Fraction(0)
        for co in reversed(sextic):
            dr, di = dr * zr - di * zi + pr, dr * zi + di * zr + pi_
            pr, pi_ = pr * zr - pi_ * zi + co, pr * zi + pi_ * zr
        rad2 = 36 * (pr * pr + pi_ * pi_) / (dr * dr + di * di)      # a root lies within 6 |B| / |B'|
        require(rad2 < Fraction(1, 10 ** 20), "root enclosure of the branch sextic")
        encl.append((zr, zi))
    require(all((p1[0] - p2[0]) ** 2 + (p1[1] - p2[1]) ** 2 > Fraction(1, 10 ** 6) for p1, p2 in itertools.combinations(encl, 2)),
            "six disjoint root discs")
    mods2 = sorted(zr * zr + zi * zi for zr, zi in encl)
    pad = Fraction(1, 10 ** 9)
    for k, (lo_s, hi_s) in enumerate((("0.371740", "0.371742"), ("0.386969", "0.386971"), ("0.606452", "0.606454"))):
        for m2 in mods2[2 * k:2 * k + 2]:
            require((Fraction(lo_s) + pad) ** 2 < m2 < (Fraction(hi_s) - pad) ** 2, f"branch modulus interval {k}")
    rr = Fraction(19, 50)
    require(Fraction("0.371742") < rr < Fraction("0.386969"), "the circle |T| = 19/50 separates the first two moduli")
    require(1 + max(10 * rr + 1, 1 + rr * rr, rr ** 3) / 20 == Fraction(31, 25), "cubic root bound 31/25")
    gaps = (rr - Fraction("0.371742")) * (Fraction("0.386969") - rr) * (Fraction("0.606452") - rr)
    require((20 * 2 * Fraction(31, 25)) ** 2 < 40000 ** 2 * 10380 * gaps ** 2, "1/|F_w| < 40000 on |T| = 19/50")
    lhs = Fraction(abs(c[1000])) * rr ** 999
    require(lhs > 29000000 > 40000, "|c_1000| (19/50)^999 > 29,000,000 contradicts the Cauchy bound")
    res["c1000_times_r999"] = int(lhs)
    r_min = math.sqrt(float(mods2[0]))                       # the nearest branch point, known to 1e-10
    rate_lo, rate_hi = -math.log(r_min + 1e-9), -math.log(r_min - 1e-9)
    require(0.98955 < rate_lo and rate_hi < 0.98956, "log(1/R) = 0.98955...")
    res["log_1_over_R"] = round(rate_lo, 8)
    require([len(str(abs(c[n]))) for n in (49, 97, 121)] == [20, 40, 50], "digits of c_49, c_97, c_121")
    require([round(math.log(abs(c[n])) / n, 4) for n in (49, 97, 121)] == [0.9075, 0.9423, 0.9475], "log|c_n| / n")
    drift = []
    for N in (50, 100, 200, 400, 800, 1000):
        top = max(math.log(abs(c[j])) for j in range(1, N + 1) if c[j])
        drift.append(round(top - N * rate_lo + 0.5 * math.log(N), 3))
    require(max(drift) - min(drift) < 2.0, f"prefix height N log(1/R) - (1/2) log N + O(1): {drift}")
    res["prefix_height_O1_term"] = drift
    # ---- B3: costs at X = 100
    n_p = {p: (p * p if p in (3, 5, 7) else p) for p in ordinary}
    k_p = {p: (2 if p in (3, 5, 7) else 1) for p in ordinary}
    bits = lambda t: abs(t).bit_length()
    costs = {
        "ordinary_primes": len(ordinary),
        "independent_order_sum": sum(n_p.values()),
        "shared_order": max(n_p.values()),
        "independent_modular_prefix_bits": sum(n_p[p] * (p ** k_p[p] - 1).bit_length() for p in ordinary),
        "shared_integral_prefix_max_bits": max(bits(c[j]) for j in range(1, 98)),
        "shared_integral_prefix_total_bits": sum(bits(c[j]) for j in range(1, 98)),
        "independent_integral_prefix_total_bits": sum(bits(c[j]) for p in ordinary for j in range(1, n_p[p] + 1)),
        "selected_equation_index": str(math.prod(p ** k_p[p] for p in ordinary)),
        "full_asd_index_bits": math.prod(p ** sum(97 // p ** t for t in range(1, 8)) for p in ordinary).bit_length(),
    }
    require(costs == {"ordinary_primes": 21, "independent_order_sum": 1067, "shared_order": 97,
                      "independent_modular_prefix_bits": 6821, "shared_integral_prefix_max_bits": 132,
                      "shared_integral_prefix_total_bits": 6233, "independent_integral_prefix_total_bits": 43144,
                      "selected_equation_index": "19970684393192495842194004740953175", "full_asd_index_bits": 348}, f"costs: {costs}")
    require(sum(n_p.values()) == sum(ordinary) + 68 and all(math.ceil(math.log2(p ** k_p[p])) == (p ** k_p[p] - 1).bit_length() for p in ordinary),
            "S(X) = sum p + 68")
    res["costs_X100"] = costs
    # index of all ASD equations: brute force for N = 9 and p = 3 (variables c_1, c_2, c_3, c_6, c_9 modulo 9)
    sols = sum(1 for c1, c2, c3, c6, c9 in itertools.product(range(9), repeat=5)
               if (c3 - a[3] * c1) % 3 == 0 and (c6 - a[3] * c2) % 3 == 0 and (c9 - a[3] * c3 + 3 * c1) % 9 == 0)
    require(9 ** 5 // sols == 3 ** sum(9 // 3 ** t for t in (1, 2)) == 81 and 9 ** 5 % sols == 0, "I_all(9, {3}) = 3^(v_3(9!))")
    # torsion point of order five and its consequences
    def ec_double(P):
        px, py = P
        lam = Fraction(3 * px * px - 2 * px - 10, 2 * py + 1)
        nx = lam * lam + 1 - 2 * px
        return nx, -lam * nx - (py - lam * px) - 1
    P = (Fraction(5), Fraction(5))
    require(P[1] ** 2 + P[1] == P[0] ** 3 - P[0] ** 2 - 10 * P[0] - 20, "P lies on the curve")
    P2 = ec_double(P)
    P4 = ec_double(P2)
    require(P2 == (16, -61) and P4 == (5, -6) and P4 == (P[0], -P[1] - 1), "2P = (16,-61), 4P = (5,-6) = -P")
    require(all((a[p] - p - 1) % 5 == 0 for p in good if p != 5), "a_p = p + 1 mod 5 at good p != 5")
    ss = [p for p in good if p >= 5 and a[p] == 0]
    require(all(p % 5 == 4 for p in ss) and all(a[p] % p != 0 for p in good if p >= 5 and a[p] != 0), "supersingular primes are 4 mod 5")
    res["supersingular_primes_upto_20000"] = len(ss) + 1
    growth = {}
    for X in (100, 1000, 10000):
        ords = [p for p in good if p <= X and a[p] % p != 0]
        S = sum(ords) + 68
        growth[str(X)] = [max(ords), S, round(S * math.log(X) / X ** 2, 4)]
        require(0.25 < S * math.log(X) / X ** 2 < 0.75, "S(X) log X / X^2")
    res["N_S_ratio"] = growth
    # ---- theta_E, the square term, Abel summation, L(E, 1) > 0
    theta = lambda X: math.fsum(a[p] / math.sqrt(p) * math.log(p) for p in good if p <= X)
    for X, want in ((50, 0.9616), (100, -0.3858), (200, -0.6349), (1000, 37.7121), (10000, 74.1489)):
        require(abs(theta(X) - want) < 6e-5, f"theta_E({X}) = {theta(X)}")
    sq_term = math.fsum((a[p] * a[p] / p - 2) * math.log(p) for p in good if p <= 1000)
    require(abs(sq_term + 1029.6881) < 6e-5, f"square term at 1000: {sq_term}")
    X = 10000
    ps = [p for p in good if p <= X]
    raw = math.fsum(a[p] * math.log(p) for p in ps)
    run, integral = 0.0, 0.0
    for i, p in enumerate(ps):
        run += a[p] / math.sqrt(p) * math.log(p)
        nxt = ps[i + 1] if i + 1 < len(ps) else X
        integral += run * (math.sqrt(nxt) - math.sqrt(p))    # (1/2) int theta_E(t) t^(-1/2) dt on [p, next)
    require(abs(raw - (math.sqrt(X) * theta(X) - integral)) < 1e-7 * max(1.0, abs(raw)), "Abel summation for the raw sum")
    res["raw_sum_1e4"] = round(raw, 4)
    l1 = 2 * MP.nsum(lambda n: a[int(n)] / n * MP.exp(-2 * MP.pi * n / MP.sqrt(11)), [1, 80])
    require(abs(l1 - MP.mpf("0.2538418608559107")) < MP.mpf(10) ** -14 and l1 > 0, f"L(E,1) = {l1}")
    res["L_E_1"] = mpmath.nstr(l1, 16)
    eta = lambda tt: MP.exp(-MP.pi * tt / 12) * MP.nprod(lambda n: 1 - MP.exp(-2 * MP.pi * n * tt), [1, MP.inf])
    fpos = lambda tt: eta(tt) ** 2 * eta(11 * tt) ** 2
    for tt in (MP.mpf("0.2"), MP.mpf("0.5"), MP.mpf("1.3")):
        lhs_, rhs_ = fpos(1 / (11 * tt)), 11 * tt * tt * fpos(tt)
        require(lhs_ > 0 and abs(lhs_ - rhs_) < MP.mpf(10) ** -25 * abs(rhs_), "f(i/(11t)) = 11 t^2 f(it) > 0")
    res["literals"] = confirm_literals(text, lits, "B1 table")
    return res


def stage_w10_06():
    MP.prec = 300
    IV.prec = 300
    custody, text = receipts("w10_06")
    res = {"custody": custody}
    artin = read_archive("ArtinHolomorphy.lean")
    erh = read_archive("ExtendedRiemannHypothesis.lean")
    require("Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →" in artin and "IsEulerFactor ρ v (P v)" in artin, "ArtinConjecture: entire continuation of the Euler product")
    require(all(word not in artin for word in ("Gamma", "conductor", "functional")), "no completed L-function in ArtinHolomorphy.lean")
    require("(∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧" in erh
            and "(∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)" in erh, "ExtendedRiemannHypothesis.Statement")
    res["archive"] = "ArtinHolomorphy.lean and ExtendedRiemannHypothesis.lean match the pinned TAR members"
    res["A1_A2_characters"] = a5_characters()
    res["A3_A4_census"] = w06_census(text)
    res["A3_residue_bound"] = w06_analytic()
    res["A5_tensor"] = w06_tensor()
    res["B_e11"] = w06_e11(text)
    res["response_literals"] = confirm_literals(text, W06_LITERALS, "W10-06")
    return res


# ==========================================================================================
# Driver
# ==========================================================================================
STAGES = [
    ("w10_05", stage_w10_05),
    ("w10_06", stage_w10_06),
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


def tar_check(path):
    """Optional custody check: TAR hash, 41 Lean members, byte identity of the eight files read here."""
    data = Path(path).read_bytes()
    require(sha256_hex(data) == TAR_SHA256, "TAR SHA-256 mismatch")
    with tarfile.open(fileobj=io.BytesIO(data)) as tf:
        members = [m for m in tf.getmembers() if m.isfile() and m.name.endswith(".lean")]
        require(len(members) == 41, "the TAR must contain 41 Lean files")
        same = 0
        for name, sha in ARCHIVE_SHA256.items():
            hits = [m for m in members if m.name.rsplit("/", 1)[-1] == name]
            require(len(hits) == 1, f"TAR member {name}")
            blob = tf.extractfile(hits[0]).read()
            require(sha256_hex(blob) == sha and blob == (ROOT / ARCHIVE_DIR / name).read_bytes(), f"{name} differs from its TAR member")
            same += 1
    return {"tar_sha256": "match", "lean_members": 41, "byte_identical_files_read": same}


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--tar", type=Path, default=None)
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()

    t_start = time.perf_counter()
    sha = sha256_hex(Path(__file__).read_bytes())
    ground = str(sp.polys.domains.GROUND_TYPES)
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
            result = json.loads(json.dumps(fn()))
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": result, "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "ground_types": ground, "stages": done})
    summary = {
        "script": SCRIPT_NAME,
        "stage": args.stage,
        "ground_types": ground,
        "sha256": sha,
        "resumed": resumed,
        "results": {name: done[name]["result"] for name, _ in selected},
    }
    if args.tar is not None:
        summary["tar"] = tar_check(args.tar)
    runtime = time.perf_counter() - t_start
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True))
        print(
            f"PASS: {SCRIPT_NAME} | stage={args.stage} | ground={ground} | sha256={sha[:16]} | "
            f"runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB"
        )
    return 0, summary


def selftest():
    names = [name for name, _ in STAGES]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "w10_05", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["w10_05"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s1["results"]["w10_05"] == s3["results"]["w10_05"] and s2["results"] == s3["results"],
                "resumed results differ from computed results")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    return 0, {}


if __name__ == "__main__":
    try:
        code, _ = run()
    except CheckFailure as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    sys.exit(code)
