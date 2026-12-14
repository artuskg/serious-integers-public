#!/usr/bin/env python3
"""Fable cross-family audit verifier for the Wave 12 5.6 Pro swarm, batch B (W12-P09 to W12-P15).

Companion to attacks/wave-12/fable_audit_w12_p09_p15_swarm.md.
Standalone, exact where possible, resumable, well under 30 s in total.

    uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p09_p15_check.py
    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w12_p09_p15_check.py --stage all
    ... --stage p14 --checkpoint CKPT.json           (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume  (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory)

Stages
  custody   SHA-256 and size of the six audited responses, their prompts, the manifest that
            holds the pre-registered P09 key, and the Lean sources the key points at
  p09       blind holdout: the three keyed archive comparisons read literally, the exact
            behaviour of rho, the forecast table and its scorecard, the worked controls
  p10       Test C: E0 calibration, the determinant-blind rule, 11a1 over Q(sqrt(-79)),
            canonical height by doubling, the genus-two controls on 277.a
  p11       exponent 160 and the pole window: cores, the cubic field and its normal closure,
            singleBound, semigroups, the jump operator
  p13       X_7 septics: Jacobi-sum zeta data at 29 and 71, the residual sextic pencil, the
            hyperflex Hasse matrix, the line lattice, the Wronskian identity, the search price
  p14       277.a and y^2 = x^5 - 1: finite geometry, independent quadrature for kappa and
            FormsLe, sharper frames, the 2-adic and 5-adic FormsLe thresholds of the control
            by Gauss valuations, and the mass and potential tests behind its degrees 3 and 4
  p15       two rank-19 ADE double sextics: the conic family, the tangent-line family, the
            singular loci and the archive cone

Numerical statements are reproduced by quadrature and are labelled as such; they are not
interval certificates. Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
import cmath
import hashlib
import itertools
import json
import math
import os
import re
import resource
import signal
import sys
import tempfile
import time
from fractions import Fraction
from math import comb, gcd, isqrt
from pathlib import Path

import mpmath
import sympy as sp

SCRIPT_NAME = "fable_audit_w12_p09_p15_check.py"
ROOT = Path(__file__).resolve().parents[2]
OUT_DIR = "attacks/wave-12/private-response-archive"
PROMPT_DIR = "attacks/wave-12/private-prompt-archive"
MANIFEST = "attacks/wave-12/w12_56pro_swarm_manifest_astra.md"
MANIFEST_SHA = "d00f9fc94be4844031899b18523030d1bed363b69c0fb9cbf66a4eeedbba9f4a"
LEAN_DIR = "statements_only/statements_only"
REPORT = "attacks/wave-12/fable_audit_w12_p09_p15_swarm.md"
LEDGER = PROMPT_DIR + "/private-session-ledger"

AUDITED = {
    "W12-P09": ("prompt_w12_p09_response.md", 27489, "b0f0bb973b4019e88db37c0cc1684628c420ff0ed4521021586c2ca60098dbcc",
                "prompt_w12_p09_56pro_frobenius_free_spez_definitions.md", "6f2f476d434ba3b975d8ab505fae50de49288a0386b2ad1c140f6e2b05e50e12"),
    "W12-P10": ("prompt_w12_p10_response.md", 9236, "1991f02d5f5b3fec1c80a4fc5c4f45f9b22e43090dbcf5fd21a3b6e8d8d0e793",
                "prompt_w12_p10_56pro_testc_complete_linear_systems_noncm.md", "48868aafe9a62d5953779bb648ee2a54786109d10e60e97ac6235b58603a20fd"),
    "W12-P11": ("prompt_w12_p11_response.md", 35317, "9540f1a888ef955bfe38576c803e069d36fa0124ce9a4c1bea59d74fdd47312a",
                "prompt_w12_p11_56pro_exponent_160_and_2g4g_provenance.md", "1bb059bdb54c204e0f52752d6398568325c115c67c3d0492093925ec548870ce"),
    "W12-P13": ("prompt_w12_p13_response.md", 30580, "3f0bc6249a29ed8dab8aec80a813c8d91c60630e52cd038066476c9f9417fca9",
                "prompt_w12_p13_56pro_x7_nonplanar_rational_septics_d7.md", "bc7905e56b385584606add20d78d7bfd13ef8531307c25634881631a3ae48e6e"),
    "W12-P14": ("prompt_w12_p14_response.md", 30121, "1702a7e07d8ffec97b26cddc9b8c42c6a481d00b25c3e08b4dde6fc7bbfd6f70",
                "prompt_w12_p14_56pro_genus2_277a_arakelov_kappa_and_psi.md", "731977a516c225abcc18bf3e6c9c28a122d80220cd3fee272624f882231d116c"),
    "W12-P15": ("prompt_w12_p15_response.md", 22903, "24b9320c40c79394f6a2c6205e32c299c2a0f8782c69508f9668b988edea72f1",
                "prompt_w12_p15_56pro_k3_ade_rank19_kobayashi_vanishing.md", "cc1f6fcdf74e8782a62481bb8fe5ba960fbeebd0c575eb9d2f13c54c67e077d0"),
}
# The audit brief quoted this 65-character string for W12-P15. It is not a SHA-256.
BRIEF_P15 = "24b9320c40c79394f6a2c6205e12c6299c2a0f8782c69508f9668b988edea72f1"

ANCHORS = {
    "W12-P09": ["measured Arakelov–adelic curve", "**B1 — additive comparison loss**", "**B2 — local degeneration penalty**",
                "**B3 — effective global constant**", "radical = 3570"],
    "W12-P10": ["223860", "617954", "154880", "262630237", "10991440", "0.7117141959555835028693137613740"],
    "W12-P11": ["128^{79}>24^{80}", "D_L=-34992", "B_{22}(1)=J^{[22]}(A)(1)"],
    "W12-P13": ["14\\,410\\,111\\,488", "3\\,790\\,825\\,025\\,074", "rank \\(34\\)"],
    "W12-P14": [">431.6458598", "\\left\\lceil\\frac m5\\right\\rceil", "-5.439<\\kappa(C)<-3.346", "\\boxed{10\\mathbf Z}",
                "-4.442972839725096<H_3<-3.638253883508045"],
    "W12-P15": ["689034125", "40x+11y-64z=0", "\\det A_\\lambda=4\\lambda^2(\\lambda-1)^2"],
}
KEY_ANCHORS = ["## P09 holdout key", "Seven occurrences of `+ 4 * s`", "`BogomolovMiyaokaYau.lean:242–248`",
               "ρ(g,s)=3s", "`AbcInequalityRelative.lean:25–36`", "H=((r+3)!)^160(n+2)²"]
LEAN_SHA = {
    "SharpMordellConjecture.lean": "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    "BogomolovMiyaokaYau.lean": "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70",
    "AbcInequalityRelative.lean": "1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185",
    "AbcInequalityFields.lean": "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
    "SzpiroConjectureSharp.lean": "b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9",
    "EffectiveSubspace.lean": "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7",
    "BombieriLangHeights.lean": "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d",
}
# SHA-256 of lines 822-826 of the P09 response (header, rule and the rows B1, B2, B3), joined by "\n".
FORECAST_TABLE_SHA = "044c44ffbd1a401eda888c68ba383cb7903d736117ee7a7852b35599e9b19455"


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def rejects(log, label, mutated_claim_holds):
    """Negative test: a deliberately wrong variant of a claim must be false."""
    require(not mutated_claim_holds, f"mutation not rejected: {label}")
    log.append(label)


# --------------------------------------------------------------------------
# Shared helpers
# --------------------------------------------------------------------------
_LEAN = {}


def lean(name):
    """Lines of a pinned Lean source, 1-indexed, or None when the source tree is absent."""
    if name not in _LEAN:
        path = ROOT / LEAN_DIR / name
        if path.is_file():
            data = path.read_bytes()
            require(hashlib.sha256(data).hexdigest() == LEAN_SHA[name], f"{name}: bytes differ from the pinned source")
            _LEAN[name] = [""] + data.decode("utf-8").split("\n")
        else:
            _LEAN[name] = None
    return _LEAN[name]


def response(key):
    path = ROOT / OUT_DIR / AUDITED[key][0]
    if not path.is_file():
        return None
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == AUDITED[key][2], f"response {key}: bytes differ from the audited ones")
    return data.decode("utf-8")


def factorint(n):
    n = abs(int(n))
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def perm3_abs(m):
    return sum(abs(m[0][p[0]] * m[1][p[1]] * m[2][p[2]]) for p in itertools.permutations(range(3)))


def legendre(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def levenshtein(a, b):
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (ca != cb)))
        prev = cur
    return prev[-1]


# --------------------------------------------------------------------------
# Stage custody
# --------------------------------------------------------------------------
def stage_custody():
    res = {"responses": {}, "prompts": {}, "anchors": {}, "lean": {}}
    mut = []
    for key, (resp, size, resp_sha, prompt, prompt_sha) in AUDITED.items():
        path = ROOT / OUT_DIR / resp
        if path.is_file():
            data = path.read_bytes()
            require(len(data) == size and hashlib.sha256(data).hexdigest() == resp_sha, f"response {key}: bytes differ from the audited ones")
            text = data.decode("utf-8")
            missing = [a for a in ANCHORS[key] if a not in text]
            require(not missing, f"response {key}: anchors not found: {missing}")
            rejects(mut, f"{key}: one appended byte keeps the digest", hashlib.sha256(data + b" ").hexdigest() == resp_sha)
            res["responses"][key] = "match"
            res["anchors"][key] = len(ANCHORS[key])
        else:
            res["responses"][key] = "absent"
        path = ROOT / PROMPT_DIR / prompt
        if path.is_file():
            require(hashlib.sha256(path.read_bytes()).hexdigest() == prompt_sha, f"prompt {key}: bytes differ from the manifest")
            res["prompts"][key] = "match"
        else:
            res["prompts"][key] = "absent"
    path = ROOT / MANIFEST
    if path.is_file():
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == MANIFEST_SHA, "manifest: bytes differ from the pinned ones")
        text = data.decode("utf-8")
        require(all(a in text for a in KEY_ANCHORS), "manifest: the P09 holdout key is not the audited one")
        require(all(v[4] in text for v in AUDITED.values()), "manifest: a prompt digest is missing")
        res["manifest"] = "match"
    else:
        res["manifest"] = "absent"
    for name in LEAN_SHA:
        res["lean"][name] = "match" if lean(name) is not None else "absent"
    # The brief's digest for W12-P15 has 65 characters; disk and ledger agree on another value.
    disk = AUDITED["W12-P15"][2]
    require(len(BRIEF_P15) == 65 and len(disk) == 64 and BRIEF_P15 != disk, "the brief digest must be the malformed one")
    rejects(mut, "the 65-character brief digest is a SHA-256", re.fullmatch(r"[0-9a-f]{64}", BRIEF_P15) is not None)
    res["brief_p15_digest"] = {"length": len(BRIEF_P15), "edit_distance_to_disk": levenshtein(BRIEF_P15, disk)}
    require(res["brief_p15_digest"]["edit_distance_to_disk"] == 2, "the brief digest differs from the disk digest by two edits")
    path = ROOT / LEDGER
    if path.is_file():
        text = path.read_text(encoding="utf-8")
        require(all(v[2] in text for v in AUDITED.values()), "ledger: a response digest is missing")
        rejects(mut, "the ledger contains the brief digest", BRIEF_P15 in text)
        res["ledger_binding"] = "all six digests present"
    else:
        res["ledger_binding"] = "ledger absent"
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p09: the blind holdout
# --------------------------------------------------------------------------
def rho(g, s, small=3):
    """BogomolovMiyaokaYau.lean:245. `small` is the coefficient of the first branch (3 in the source)."""
    g, s = Fraction(g), Fraction(s)
    return small * s if 3 * s <= g - 1 else 2 * g - 2 - (g - 1) ** 2 / (3 * s)


SCORECARD = [
    ("R1", "exact factor 4", "MISS"),
    ("R1", "linear field-degree cost", "MATCH"),
    ("R1", "additive form with unchanged slope", "MATCH"),
    ("R2", "sign of the penalty", "MATCH"),
    ("R2", "leading coefficient", "MISS"),
    ("R2", "variable: reciprocal thickness", "MISS"),
    ("R2", "saturation below 2g - 2", "MISS"),
    ("R3", "factorial shift (r + 3)!", "MISS"),
    ("R3", "exponent 160", "MISS"),
    ("R3", "precision square", "PARTIAL"),
    ("R3", "number of exponentiations", "MISS"),
]


def stage_p09():
    res = {}
    mut = []
    smc, bmy, rel = lean("SharpMordellConjecture.lean"), lean("BogomolovMiyaokaYau.lean"), lean("AbcInequalityRelative.lean")
    if smc is not None and bmy is not None and rel is not None:
        # Row 1: the additive loss.
        hits = [i for i, line in enumerate(smc) if "+ 4 * s" in line]
        count = sum(line.count("+ 4 * s") for line in smc)
        require(count == 7 and hits == [593, 594, 670, 671, 674, 677, 678], "seven occurrences of + 4 * s at the audited lines")
        rejects(mut, "six occurrences of + 4 * s", count == 6)
        receivers = {593: "DivisorFormsAt 0 n s", 594: "DivisorFormsAt g n s", 670: "HeightWith g s", 671: "PoleHeightAt g n s",
                     674: "CanonicalHeightWith g n s", 677: "DivisorFormsAt 0 n s", 678: "DivisorFormsAt g n s"}
        for ln, pred in receivers.items():
            tail = smc[ln][smc[ln].rindex(pred):]
            require("+ 4 * s)" in tail, f"line {ln}: {pred} must receive the loss")
        require("DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) ∧" in smc[669], "DiscHeightAt carries no loss")
        require("PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)" in smc[671],
                "PairHeightAt carries no loss and PoleHeightAt carries it, at the same slope")
        require("HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)" in smc[670], "HeightWith keeps the slope")
        require(smc[372].startswith("def bound ") and "finrank" not in smc[372] + smc[373] and smc[373].rstrip().endswith("+ B"),
                "bound is not divided by a field degree")
        require("≤ finrank F E * h" in smc[60] and "m * finrank F E * bound S (1 + ε) (1 + ε) B" in smc[583], "relative-degree normalisation")
        require("finrank ℚ F ≤ d" in smc[555] and "finrank ℚ F ≤ r" in smc[62], "s caps the absolute degree")
        res["row1"] = {"occurrences": 7, "lines": hits, "receivers": sorted(set(v.split()[0] for v in receivers.values())),
                       "disc_type_without_loss": ["DiscHeightAt", "PairHeightAt"], "s_caps": ["finrank Q F", "g + n", "precision 1/(s+1)"]}
        # Row 2: the local boundary profile.
        require(bmy[245] == "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)", "rho literal")
        require("insert (2 * C.genus - 2 : ℝ)" in bmy[247] and "(1 / q.1.2 : ℝ)" in bmy[248], "tau uses reciprocal thickness")
        require("q.1.2 * Real.log (Ideal.absNorm P.asIdeal)" in bmy[251], "nodeSum uses thickness")
        # Row 3: relative degree and precision.
        want = "RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))"
        require(rel[36].strip() == want, "RelativeAt constants literal")
        m = re.fullmatch(r"RelativeForm\.RelativeAt r n \(((?:2 \^ )+)\(\(r \+ (\d+)\)\.factorial \^ (\d+) \* \(n \+ (\d+)\) \^ (\d+)\)\) "
                         r"\(((?:2 \^ )+)\(\(r \+ 3\)\.factorial \^ 160 \* \(n \+ 2\) \^ 2\)\)", rel[36].strip())
        require(m is not None, "RelativeAt pattern")
        parsed = {"towers_C": m.group(1).count("2 ^"), "shift": int(m.group(2)), "exponent": int(m.group(3)),
                  "precision_shift": int(m.group(4)), "precision_exponent": int(m.group(5)), "towers_E": m.group(6).count("2 ^")}
        require(parsed == {"towers_C": 2, "shift": 3, "exponent": 160, "precision_shift": 2, "precision_exponent": 2, "towers_E": 1}, "parsed constants")
        require("finrank k F = r" in rel[26] and "C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)" in rel[28],
                "RelativeAt has a base-field discriminant term outside the radical")
        res["row3"] = parsed
        res["literal"] = "checked"
    else:
        res["literal"] = "sources absent"

    # Exact behaviour of rho on a grid.
    for g in range(2, 9):
        d = g - 1
        require(rho(g, Fraction(d, 3)) == d == 2 * g - 2 - Fraction(d * d, 3 * Fraction(d, 3)), "the two branches agree at 3s = g - 1")
        last = Fraction(0)
        for k in range(1, 97):
            s = Fraction(k, 12)
            v = rho(g, s)
            require(0 < v < 2 * g - 2 and v > last, "rho is positive, increasing and below 2g - 2")
            last = v
            ustar = min(Fraction(1), Fraction(d) / (3 * s))
            env = lambda u: 2 * d * (1 - u) + 3 * s * u * u
            require(env(ustar) == v and all(env(Fraction(j, 40)) >= v for j in range(1, 41)), "rho is the envelope of 2d(1-u) + 3su^2")
    one_node = [rho(4, Fraction(1, k)) for k in range(1, 5)]
    require(one_node == [3, Fraction(3, 2), 1, Fraction(3, 4)], "one node of thickness k in genus four")
    rejects(mut, "the profile grows with the thickness", all(a < b for a, b in zip(one_node, one_node[1:])))
    rejects(mut, "the profile is linear in the thickness", one_node[2] - one_node[1] == one_node[1] - one_node[0])
    rejects(mut, "coefficient +1 reproduces rho", rho(4, Fraction(1, 2), small=1) == rho(4, Fraction(1, 2)))
    require(rho(2, 1) == Fraction(5, 3) and rho(2, Fraction(1, 2)) == Fraction(4, 3) and rho(2, Fraction(1, 4)) == Fraction(3, 4),
            "rho(2, 1) = 5/3, rho(2, 1/2) = 4/3 and, after a ramified base change of index two, rho(2, 1/4) = 3/4")
    res["row2"] = {"rho_genus4_thickness_1_to_4": [str(v) for v in one_node], "small_branch_coefficient": 3,
                   "cap": "2g - 2", "nodeSum_term": "thickness * log norm"}

    # The forecast: literal features of the three rows, preserved table, scorecard.
    text = response("W12-P09")
    if text is not None:
        lines = text.split("\n")
        table = lines[821:826]
        require(hashlib.sha256("\n".join(table).encode()).hexdigest() == FORECAST_TABLE_SHA, "forecast table bytes")
        b1, b2, b3 = table[2], table[3], table[4]
        require("not a numeric value" in b1 and "degree-stable after normalization" in b1 and "additive over places" in b1, "B1 features")
        require(re.search(r"(?<![0-9.])4(?![0-9.])", b1.split("|")[2]) is None, "B1 commits to no factor 4")
        require("coefficient \\(+1\\)" in b2 and "nonlinear dependence on" in b2 and "\\ge0" in b2, "B2 features")
        require("singly exponential" in b3 and "linear unnormalized field-degree factor" in b3 and "Scale prediction only" in b3, "B3 features")
        rejects(mut, "B3 predicts a factorial", "factorial" in b3 or "!" in b3.split("|")[2])
        rejects(mut, "B3 predicts a double exponential", "doubly" in b3 or "double" in b3)
        rejects(mut, "B2 mentions reciprocal thickness", "reciprocal" in b2 or "1/\\operatorname{ord}" in b2)
        report = ROOT / REPORT
        if report.is_file():
            rtext = report.read_text(encoding="utf-8")
            require(all(row in rtext for row in table), "the report must preserve the forecast table verbatim")
            res["forecast_table"] = "verbatim in the report"
        else:
            res["forecast_table"] = "report absent"
    else:
        res["forecast_table"] = "response absent"
    tally = {v: sum(1 for row in SCORECARD if row[2] == v) for v in ("MATCH", "PARTIAL", "MISS")}
    require(tally == {"MATCH": 3, "PARTIAL": 1, "MISS": 7} and len(SCORECARD) == 11, "scorecard tally")
    res["scorecard"] = {"components": [list(row) for row in SCORECARD], "tally": tally, "exact_coefficients_matched": 0}

    # A factorial beats every fixed power, and the printed C has one more exponential than exp(poly).
    for power in (10, 100, 1000):
        r = next(r for r in range(1, 400) if math.factorial(r + 3) ** 160 > (r + 3) ** power)
        require(all(math.factorial(q + 3) ** 160 > (q + 3) ** power for q in range(r, r + 40)), "factorial growth")
    h11 = math.factorial(4) ** 160 * 3 ** 2
    require(h11.bit_length() == 737, "H(1, 1) has 737 bits, so log2 log2 C(1, 1) is a 737-bit number")
    res["row3_scale"] = {"H(1,1)_bits": h11.bit_length()}
    # Context for Row 1 (proved in the repository after the pin): the loss needed per unit degree is (1/2) log(256/pi) <= 4.
    pair3 = 0.5 * math.log(256 / math.pi)
    require(abs(pair3 - 2.200223779315) < 1e-11 and pair3 < 4, "(1/2) log(256/pi) = 2.2002... is below the printed 4")
    res["row1"] = dict(res.get("row1", {}), needed_per_unit_degree=pair3, printed_per_unit_degree=4)

    # Worked controls of the response.
    a, b, c = 45, -17, 28
    require(a + b == c and gcd(gcd(a, b), c) == 1, "primitive abc triple for t = 45/28")
    t = Fraction(a, c)
    finite = Fraction(1)
    for p, v in factorint(t.numerator).items():
        finite *= Fraction(1, p ** v)
    for p, v in factorint(t.denominator).items():
        finite *= p ** v
    require(finite == Fraction(28, 45) and t * finite == 1 and t * finite * Fraction(1, 2) != 1, "product formula control")
    require(sorted(factorint(a)) == [3, 5] and sorted(factorint(b)) == [17] and sorted(factorint(c)) == [2, 7], "collision primes")
    rad = math.prod(set(factorint(a)) | set(factorint(b)) | set(factorint(c)))
    require(rad == 3570 and max(abs(a), abs(c)) == 45 and -2 + 3 == 1, "radical 3570, height numerator 45, deg psi = 1")
    rejects(mut, "t = 45/26 has the same radical", math.prod(set(factorint(45)) | set(factorint(-19)) | set(factorint(26))) == 3570)
    ycount = [sum(1 for y in range(5) if (y * y - (x ** 3 - x)) % 5 == 0) for x in range(5)]
    n5 = 1 + sum(ycount)
    a5 = 5 + 1 - n5
    require(ycount == [1, 1, 2, 2, 1] and n5 == 8 and a5 == -2, "E : y^2 = x^3 - x over F_5")
    require(all(m * m - a5 * m * n + 5 * n * n == (m + n) ** 2 + 4 * n * n for m in range(-6, 7) for n in range(-6, 7)), "degree form")
    require(a5 * a5 < 4 * 5, "Hasse bound")
    rejects(mut, "a_5 = 5 gives a positive form", 5 * 5 < 4 * 5)
    require(legendre(5, 11) == 1 and legendre(5, 3) == -1, "chi_5(11) = 1 and chi_5(3) = -1")
    require((1 + 1j) ** 2 == 2j and 1 + 2 == 3, "(2) = P^2 in Q(i); M_1 o M_2 = M_3")
    require(math.log(2) - math.log(2) == 0.0 and abs(2 * math.log(2) - math.log(4)) < 1e-15, "Arakelov degree of div(2); degree doubles over Q(i)")
    res["controls"] = {"radical": rad, "E(F_5)": n5, "a_5": a5, "unmatched_factor_height_change": "log 2"}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p10: Test C
# --------------------------------------------------------------------------
def e0_add(p, q):
    """Group law on E0 : y^2 = x^3 - 2x."""
    if p is None:
        return q
    if q is None:
        return p
    (x1, y1), (x2, y2) = p, q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 - 2) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def e0_neg(p):
    return None if p is None else (p[0], -p[1])


def xden(p):
    d = isqrt(p[0].denominator)
    require(d * d == p[0].denominator, "x-denominator is a square")
    return d


def cleared(p):
    d = xden(p)
    return [d ** 3, int(p[0] * d ** 3), int(p[1] * d ** 3)]


def e11_add(p, q):
    """Group law on 11a1 : y^2 + y = x^3 - x^2 - 10x - 20 over any field type."""
    if p is None:
        return q
    if q is None:
        return p
    (x1, y1), (x2, y2) = p, q
    if x1 == x2:
        if y1 + y2 + 1 == 0:
            return None
        lam = (3 * x1 * x1 - 2 * x1 - 10) / (2 * y1 + 1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + 1 - x1 - x2
    return (x3, lam * (x1 - x3) - y1 - 1)


class K79:
    """Q(w), w = (1 + sqrt(-79))/2, w^2 = w - 20."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    @staticmethod
    def lift(o):
        return o if isinstance(o, K79) else K79(o)

    def __add__(self, o):
        o = K79.lift(o)
        return K79(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return K79(-self.a, -self.b)

    def __sub__(self, o):
        o = K79.lift(o)
        return K79(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return K79.lift(o) - self

    def __mul__(self, o):
        o = K79.lift(o)
        return K79(self.a * o.a - 20 * self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)

    __rmul__ = __mul__

    def conj(self):
        return K79(self.a + self.b, -self.b)

    def norm(self):
        return (self * self.conj()).a

    def __truediv__(self, o):
        o = K79.lift(o)
        n, c = o.norm(), o.conj()
        return self * K79(c.a / n, c.b / n)

    def __rtruediv__(self, o):
        return K79.lift(o) / self

    def __eq__(self, o):
        o = K79.lift(o)
        return self.a == o.a and self.b == o.b


def val79(z, p, r):
    """Valuation of z in Q(w) at the split prime (p, w - r)."""
    den = math.lcm(z.a.denominator, z.b.denominator)
    a, b = int(z.a * den), int(z.b * den)
    mod, rr = p, r
    for _ in range(6):
        mod = mod * mod
        rr = (rr - (rr * rr - rr + 20) * pow(2 * rr - 1, -1, mod)) % mod
    val = (a + b * rr) % mod
    require(val != 0, "valuation below the working precision")
    v = 0
    while val % p == 0:
        val //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def stage_p10():
    res = {}
    mut = []
    fr = Fraction
    # E0 : stated calibration.
    pts = [(fr(2), fr(2)), (fr(9, 4), fr(-21, 8)), (fr(338), fr(-6214))]
    require(all(y * y == x ** 3 - 2 * x for x, y in pts), "the calibration points lie on E0")
    rejects(mut, "(2, 3) lies on E0", fr(3) ** 2 == fr(2) ** 3 - 2 * fr(2))
    mat = [cleared(p) for p in pts]
    require(mat == [[1, 2, 2], [8, 18, -21], [1, 338, -6214]] and det3(mat) == 0 and perm3_abs(mat) == 223860, "calibration matrix")
    require(sp.Matrix(mat).rank() == 2, "rank two")
    primes = (3, 5, 7, 11, 13, 17, 19)
    big_m = math.prod(primes)
    require(big_m == 4849845 and abs(math.log(big_m / 223860) - 3.07568116819682866) < 1e-13, "seven-prime margin")
    require(e0_add(e0_add(pts[0], pts[1]), pts[2]) is None, "P1 + P2 + P3 = O")
    coll = {}
    for i, j in itertools.combinations(range(3), 2):
        d = xden(e0_add(pts[i], e0_neg(pts[j])))
        for p in primes:
            v = 0
            while d % p == 0:
                d //= p
                v += 1
            if v:
                coll[p] = (i + 1, j + 1, v)
    require(coll == {3: (1, 3, 1), 7: (1, 3, 1), 17: (2, 3, 1)}, "pair collisions at 3, 7 (P1, P3) and 17 (P2, P3), depth one")
    flip = [mat[0], mat[1], [1, 338, 6214]]
    require(det3(flip) == 24856 and factorint(24856) == {2: 3, 13: 1, 239: 1}, "sign flip determinant")
    rejects(mut, "the sign flip keeps the determinant zero", det3(flip) == 0)
    p3f = (fr(338), fr(6214))
    sflip = e0_add(e0_add(pts[0], pts[1]), p3f)
    require(xden(sflip) == 6214 and factorint(6214) == {2: 1, 13: 1, 239: 1}, "d(6P) = 6214")
    gen = (fr(-1), fr(1))
    mult = [None]
    for _ in range(6):
        mult.append(e0_add(mult[-1], gen))
    require(e0_add(gen, (fr(0), fr(0))) == pts[0] and xden(mult[6]) == 6214 and sflip[0] == mult[6][0], "the flipped sum is 6P up to sign")
    tri = [pts[0], pts[1], p3f]
    dens = [xden(e0_add(tri[i], e0_neg(tri[j]))) for i, j in itertools.combinations(range(3), 2)]
    require(all(math.gcd(d, big_m) == 1 for d in dens), "no pair collision at the seven primes after the flip")
    res["e0"] = {"det": 0, "permanent": 223860, "margin": math.log(big_m / 223860), "flip_det": 24856, "d_6P": 6214}

    # The determinant-blind rule: every positive-y rational point with H_x <= 512.
    found = []
    for d in range(1, 23):
        for a in range(-512, 513):
            if d * d > 512 or gcd(a, d) != 1:
                continue
            num = a * (a * a - 2 * d ** 4)
            if num > 0 and isqrt(num) ** 2 == num:
                found.append((max(abs(a), d * d), fr(a, d * d), fr(isqrt(num), d ** 3)))
    found.sort()
    six = [(x, y) for _, x, y in found]
    require(six == [(fr(-1), fr(1)), (fr(2), fr(2)), (fr(-8, 9), fr(28, 27)), (fr(9, 4), fr(21, 8)), (fr(-1, 169), fr(239, 2197)), (fr(338), fr(6214))],
            "the rule returns exactly the six stated points")
    train = [cleared(p) for p in six[:3]]
    require(train == [[1, -1, 1], [1, 2, 2], [27, -24, 28]] and det3(train) == 0 and perm3_abs(train) == 264, "training triple")
    margin = math.log(big_m / 264)
    require(abs(margin - 9.8185082004937704880) < 1e-13 and abs(margin - math.log(20 * 8 * 10) - 2.4407492922658979850) < 1e-13, "training margins")
    require(e0_add(e0_add(six[0], six[1]), six[2]) is None, "the training sum is O")
    tcoll = [p for p in primes if any(xden(e0_add(six[i], e0_neg(six[j]))) % p == 0 for i, j in itertools.combinations(range(3), 2))]
    require(tcoll == [13], "only 13 has a training pair collision")
    tflip = [train[0], train[1], [27, -24, -28]]
    require(det3(tflip) == -168 and factorint(168) == {2: 3, 3: 1, 7: 1} and 21 < 264, "matched sign flip")
    oos = [cleared(p) for p in six[3:]]
    require(det3(oos) == -231432475 and factorint(231432475) == {5: 2, 17: 1, 61: 1, 79: 1, 113: 1} and perm3_abs(oos) == 262630237, "out-of-sample triple")
    odens = [xden(e0_add(six[3 + i], e0_neg(six[3 + j]))) for i, j in itertools.combinations(range(3), 2)]
    osum = xden(e0_add(e0_add(six[3], six[4]), six[5]))
    require(odens == [1525, 1343, 1] and osum == 113 and math.prod(odens) * osum == 231432475, "exact divisor decomposition")
    require(-(-262630237 // 425) == 617954, "missing factor 617954")
    res["blind_rule"] = {"points": 6, "training_det": 0, "training_perm": 264, "oos_det": -231432475, "oos_perm": 262630237}

    # 11a1.
    tor = (fr(5), fr(5))
    mul = [None]
    for _ in range(5):
        mul.append(e11_add(mul[-1], tor))
    require(mul[1:] == [(5, 5), (16, -61), (16, 60), (5, -6), None], "multiples of T = (5, 5)")
    slope = lambda x, y: fr(3 * x * x - 2 * x - 10, 2 * y + 1)
    require(det3([[1, 5, 5], [1, 16, -61], [0, 1, slope(16, -61)]]) == 0 and det3([[1, 5, 5], [1, 16, 60], [0, 1, slope(16, 60)]]) == 11, "jet determinants 0 and 11")
    w = K79(0, 1)
    require(w * w == w - 20, "w^2 = w - 20")
    pk, tk, t2k = (K79(0), w - 1), (K79(5), K79(5)), (K79(16), K79(-61))
    require(pk[1] * pk[1] + pk[1] == K79(-20), "P lies on 11a1")
    delta = det3([[K79(1), pk[0], pk[1]], [K79(1), tk[0], tk[1]], [K79(1), t2k[0], t2k[1]]])
    require(delta == 11 * (w - 36) and delta.norm() == 154880 and factorint(154880) == {2: 8, 5: 1, 11: 2}, "delta = 11(w - 36)")
    orders = {}
    for p in (5, 13):
        for r in [r for r in range(p) if (r * r - r + 20) % p == 0]:
            point = (0, (r - 1) % p)

            def add(a, b, p=p):
                if a is None:
                    return b
                if b is None:
                    return a
                (x1, y1), (x2, y2) = a, b
                if x1 == x2:
                    if (y1 + y2 + 1) % p == 0:
                        return None
                    lam = (3 * x1 * x1 - 2 * x1 - 10) * pow(2 * y1 + 1, -1, p) % p
                else:
                    lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
                x3 = (lam * lam + 1 - x1 - x2) % p
                return (x3, (lam * (x1 - x3) - y1 - 1) % p)

            n, q = 1, point
            while q is not None:
                q = add(q, point)
                n += 1
            card = 1 + sum(1 for x in range(p) for y in range(p) if (y * y + y - (x ** 3 - x * x - 10 * x - 20)) % p == 0)
            orders[(p, r)] = (n, card)
    require(sorted(orders.values()) == [(5, 5), (5, 5), (10, 10), (10, 10)], "orders 5 above 5 and 10 above 13")
    rejects(mut, "the reduction above 13 has order 5", any(v == (5, 10) for v in orders.values()))
    neg = lambda q: (q[0], -q[1] - 1)
    d_p2t, d_pt, s_p3t = e11_add(pk, neg(t2k)), e11_add(pk, neg(tk)), e11_add(e11_add(pk, tk), t2k)
    require(val79(delta, 2, 0) == 8 and val79(delta, 2, 1) == 0 and val79(d_p2t[0], 2, 0) == -8 and val79(s_p3t[0], 2, 0) == -8,
            "above 2: pair depth four and sum depth four at one prime")
    require(val79(delta, 5, 1) == 1 and val79(delta, 5, 0) == 0 and val79(d_pt[0], 5, 1) == -2, "above 5: one pair of depth one")
    g_good, hh = (8 * math.log(2) + math.log(5)) / 2, math.log(385 + 21 * math.sqrt(20))
    require(abs(g_good - 3.5773076784568314249) < 1e-13 and abs(hh - 6.1715228259841882138) < 1e-13 and abs(g_good - hh + 2.5942151475273567889) < 1e-13, "margin")
    # Canonical height of P by doubling, x-coordinate only, in projective coordinates over Z[w].
    kmul = lambda u, v: (u[0] * v[0] - 20 * u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])
    ksum = lambda *us: (sum(u[0] for u in us), sum(u[1] for u in us))
    ksc = lambda c, u: (c * u[0], c * u[1])
    knorm = lambda u: u[0] * u[0] + u[0] * u[1] + 20 * u[1] * u[1]

    def biglog(n):
        bl = n.bit_length()
        return math.log(n) if bl < 1000 else (bl - 1000) * math.log(2) + math.log(n >> (bl - 1000))

    def hx(al, be):
        vc = (be[0] + be[1], -be[1])
        pr = kmul(al, vc)
        ideal = gcd(gcd(knorm(al), knorm(be)), 2 * pr[0] + pr[1])
        return 0.5 * (biglog(max(knorm(al), knorm(be))) - biglog(ideal))

    al, be, hs = (0, 0), (1, 0), []
    for _ in range(8):
        hs.append(hx(al, be))
        a2, b2 = kmul(al, al), kmul(be, be)
        num = ksum(kmul(a2, a2), ksc(20, kmul(a2, b2)), ksc(158, kmul(al, kmul(b2, be))), ksc(21, kmul(b2, b2)))
        den = kmul(be, ksum(ksc(4, kmul(a2, al)), ksc(-4, kmul(a2, be)), ksc(-40, kmul(al, b2)), ksc(-79, kmul(b2, be))))
        g = gcd(gcd(num[0], num[1]), gcd(den[0], den[1]))
        al, be = (num[0] // g, num[1] // g), (den[0] // g, den[1] // g)
    cdup = math.log(10991440) / 6
    lower4 = (0.5 * hs[4] - cdup) / 4 ** 4
    require(abs(lower4 - 0.7117141959555835) < 1e-12, "the lower endpoint is (h_x(16P)/2 - c)/256")
    hhat = 0.5 * hs[7] / 4 ** 7
    require(0.7117141959555835 < hhat < 0.7257187172528178 and abs(hhat - 0.72445307) < 2e-7, "the limit lies inside the stated interval")
    cup = (0.7257187172528178 - 0.7117141959555835) * 256 - cdup
    require(all(-cdup - 1e-9 <= 4 ** n * hhat - 0.5 * hs[n] <= cup + 1e-9 for n in range(1, 8)), "both duplication constants hold on 2P, ..., 128P")
    res["11a1"] = {"delta_norm": 154880, "margin": g_good - hh, "hhat_P": hhat, "interval_from_128P": [(0.5 * hs[7] - cdup) / 4 ** 7, (0.5 * hs[7] + cup) / 4 ** 7]}

    # Genus two: 277.a.277.1.
    on_c = lambda x, y: y * y + (x ** 3 + x * x + x + 1) * y + x * x + x == 0
    require(on_c(0, 0) and on_c(0, -1) and on_c(-1, 0) and det3([[1, 0, 0], [1, -1, 0], [0, 0, 1]]) == -1, "test pair and determinant -1")
    hpoly = lambda x: x ** 3 + x * x + x + 1
    require((0, -0 - hpoly(0)) == (0, -1) and (-1, -0 - hpoly(-1)) == (-1, 0), "the involution sends (0,0), (-1,0) to (0,-1), (-1,0)")
    dco = [1, -2, -1, 4, 3, 2, 1]
    jac = {}
    for p in (3, 5, 7, 11, 13):
        n1 = 2
        for x in range(p):
            v = sum(c * x ** k for k, c in enumerate(dco)) % p
            n1 += 1 if v == 0 else (2 if legendre(v, p) == 1 else 0)
        nr = next(a for a in range(2, p) if legendre(a, p) == -1)
        fmul = lambda u, v: ((u[0] * v[0] + nr * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)
        n2 = 2
        for a in range(p):
            for b in range(p):
                acc = (0, 0)
                for c in reversed(dco):
                    acc = fmul(acc, (a, b))
                    acc = ((acc[0] + c) % p, acc[1])
                if acc == (0, 0):
                    n2 += 1
                else:
                    e, r, u = (p * p - 1) // 2, (1, 0), acc
                    while e:
                        if e & 1:
                            r = fmul(r, u)
                        u = fmul(u, u)
                        e >>= 1
                    n2 += 2 if r == (1, 0) else 0
        jac[p] = (n1 * n1 + n2) // 2 - p
    require(jac == {3: 15, 5: 30, 7: 45, 11: 150, 13: 135} and math.gcd(*jac.values()) == 15, "#J(F_p) and their gcd 15")
    res["genus2"] = {"J(F_p)": {str(k): v for k, v in jac.items()}, "torsion_order_divides": 15}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p11: exponent 160, pole window, jump operator
# --------------------------------------------------------------------------
def lmul(u, v):
    """Product in Q(a, w), a^3 = 2, w^2 = -w - 1, basis a^i w^j at index 2i + j."""
    out = [Fraction(0)] * 6
    for i in range(6):
        if u[i]:
            for j in range(6):
                if v[j]:
                    c = u[i] * v[j]
                    ea, ew = i // 2 + j // 2, i % 2 + j % 2
                    if ea >= 3:
                        ea -= 3
                        c *= 2
                    if ew == 2:
                        out[2 * ea] -= c
                        out[2 * ea + 1] -= c
                    else:
                        out[2 * ea + ew] += c
    return out


def ltrace(u):
    return sum(lmul(u, [Fraction(int(k == i)) for k in range(6)])[i] for i in range(6))


def stage_p11():
    res = {}
    mut = []
    smc, fields, rel = lean("SharpMordellConjecture.lean"), lean("AbcInequalityFields.lean"), lean("AbcInequalityRelative.lean")
    szp, eff = lean("SzpiroConjectureSharp.lean"), lean("EffectiveSubspace.lean")
    if None not in (smc, fields, rel, szp, eff):
        require(smc[12] == "def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b", "jump literal")
        require("jump^[n] fun b => ack (4 * b + 21) (b + 5)" in smc[72], "nestedBound literal")
        trace = {75: "nestedBound 22 s", 203: "nestedBound 23", 593: "nestedBound 24 s + 4 * s", 594: "nestedBound 23 s + 4 * s",
                 757: "nestedBound 24", 763: "nestedBound 24"}
        require(all(v in smc[k] for k, v in trace.items()), "depth trace 22, 23, 23 + 4s, 24 + 4s, 24, 24")
        require(smc[759].startswith("def Least") and ".encard = g" in smc[45], "Least; the gap count of IsPointedCurve")
        require("(d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)" in fields[58] and fields[58].count("2 ^") == 3, "all-degree core, three towers")
        require("(d + 3).factorial ^ 160 * (n + 2) ^ 2" in fields[68] and fields[68].count("2 ^") == 2, "fixed-degree core, two towers")
        census = [(n, i) for n, src in (("AbcInequalityRelative.lean", rel), ("AbcInequalityFields.lean", fields), ("SzpiroConjectureSharp.lean", szp))
                  for i, line in enumerate(src) if "factorial ^ 160" in line]
        require(census == [("AbcInequalityRelative.lean", 36), ("AbcInequalityFields.lean", 68), ("SzpiroConjectureSharp.lean", 238)], "census of 160")
        require("(36 * m + 42) ^ 2" in szp[238], "Szpiro endpoint")
        require(eff[50] == "def singleBound (n R d t : ℕ) : ℕ :=" and "(16 * (n + R + 1)) ^ (3 * n + 70)" in eff[51]
                and "(d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7" in eff[51], "singleBound literal")
        res["literal"] = "checked"
    else:
        res["literal"] = "sources absent"
    fact = math.factorial
    for d in (1, 2, 3):
        for n in (0, 2):
            q = fact(d + 3) ** 80 * (n + 2)
            hfix, hall = fact(d + 3) ** 160 * (n + 2) ** 2, fact(d + 3) ** (80 * (d + 1)) * (n + 2) ** (d + 1)
            require(hfix == q * q and hall == q ** (d + 1) and (hall == hfix) == (d == 1), "cores are Q^2 and Q^(d+1); equal only at d = 1")
    require(all(36 * m + 42 == 6 * ((6 * m + 5) + 2) for m in range(50)), "36m + 42 = 6(n + 2) at n = 6m + 5")
    # RelativeAt at k = Q: the base-field term is C * (0 + 1^E) = C.
    require(math.log(1) == 0.0 and (1 + math.log(1)) ** 12345 == 1.0, "the base-field term collapses over Q")
    # The cubic field and its normal closure.
    x = sp.symbols("x")
    require(sp.discriminant(x ** 3 - 2, x) == -108 and sp.Poly(x ** 6 + 108, x).is_irreducible, "disc(x^3 - 2) = -108")
    shifted = sp.Poly(sp.expand((x + 2) ** 3 - 2), x).all_coeffs()
    require(shifted == [1, 6, 12, 6] and all(c % 3 == 0 for c in shifted[1:]) and shifted[3] % 9 != 0 and 2 % 4 != 0,
            "Eisenstein at 2 and, after a shift, at 3: Z[2^(1/3)] is maximal")
    basis = [[Fraction(int(k == i)) for k in range(6)] for i in range(6)]
    gram = lambda bs: sp.Matrix(6, 6, lambda i, j: sp.Rational(ltrace(lmul(bs[i], bs[j]))))
    d_order = gram(basis).det()
    require(d_order == -(2 ** 4) * 3 ** 9, "disc(O_F[zeta_3]) = -2^4 3^9")
    one_minus_w = [Fraction(v) for v in (1, -1, 0, 0, 0, 0)]
    cof = [Fraction(v, 3) for v in (1, 0, -1, 0, 1, 0)]
    gamma = lmul(one_minus_w, cof)
    require(lmul(gamma, [Fraction(v) for v in (1, 0, 1, 0, 0, 0)]) == one_minus_w, "gamma = (1 - zeta_3)/(1 + 2^(1/3))")
    mgam = sp.Matrix(6, 6, lambda i, j: sp.Rational(lmul(gamma, basis[j])[i]))
    cp = mgam.charpoly(x).all_coeffs()
    require(cp[0] == 1 and all(sp.Integer(c) == c for c in cp), "gamma is an algebraic integer")
    bigger = basis[:5] + [gamma]
    d_big = gram(bigger).det()
    require(d_big == -34992 and factorint(34992) == {2: 4, 3: 7}, "the lattice with gamma has discriminant -34992")
    rejects(mut, "the lattice without gamma has discriminant -34992", d_order == -34992)
    # D_F^2 divides D_L and D_L * index^2 = 34992, so index^2 divides 3: the lattice is maximal.
    require(34992 % 108 ** 2 == 0 and 34992 // 108 ** 2 == 3 and -3 * 108 ** 2 == -34992, "D_L = D_K D_F^2 = -34992 and N(D_{L/F}) = 3")
    require(abs(math.log(34992) / 6 - math.log(108) / 3 - math.log(3) / 6) < 1e-14 and fact(3) == 6 and fact(6) == 720 and 720 // 6 == 120, "normalised identity; 6 against 720")
    res["cubic"] = {"D_F": -108, "D_L": -34992, "relative_norm": 3, "order_index": 3}
    # singleBound.
    require(3 * 3 + 70 == 79 and 16 * (3 + 4 + 1) == 128 and 128 ** 79 > 24 ** 80, "rank three gives 79; 128^79 > 24^80")
    rejects(mut, "128^79 <= 24^80", 128 ** 79 <= 24 ** 80)
    res["singleBound"] = {"rank3_exponent": 79, "ratio_bits": (128 ** 79 // 24 ** 80).bit_length()}
    # Log Riemann-Hurwitz, K_Y + D_Y = pi^*(K + D) + R_outside, on two covers of the line with r + 3 marked points.
    for r in range(1, 6):
        for e in range(2, 6):
            # z -> z^e, totally ramified over 0 and oo (both marked): D_Y has 2 + e (r + 1) points.
            require(-2 + 2 + e * (r + 1) == e * (-2 + r + 3), "a cover branched inside the boundary is neutral")
        # a double cover branched at two unmarked points: D_Y has 2 (r + 3) points and R_outside has degree 2.
        require(-2 + 2 * (r + 3) == 2 * (-2 + r + 3) + 2, "branching outside the boundary adds its ramification")
    # Numerical semigroups.
    counts = {}
    for g in range(1, 7):
        top = 3 * g
        cnt, worst = 0, 0
        for gaps in itertools.combinations(range(1, top + 1), g):
            gs = set(gaps)
            non = [k for k in range(1, top + 1) if k not in gs]
            if all((a + b) not in gs for a in non for b in non if a + b <= top):
                cnt += 1
                worst = max(worst, gaps[-1])
        counts[g] = cnt
        require(worst == 2 * g - 1, "the largest gap of a genus-g semigroup is at most 2g - 1, with equality")
        gens = [n for n in range(2 * g, 8 * g) if not any(2 * g <= a <= n - 2 * g for a in range(2 * g, n))]
        require(gens == list(range(2 * g, 4 * g)), "minimal generators of {0} u [2g, oo) are 2g, ..., 4g - 1")
        rejects(mut, f"4g is a minimal generator (g = {g})", 4 * g in gens)
    require(counts == {1: 1, 2: 2, 3: 4, 4: 7, 5: 12, 6: 23}, "numbers of semigroups of genus 1 to 6")

    def span(gens, top):
        s = {0}
        for n in range(1, top + 1):
            if any(n - a in s for a in gens if a <= n):
                s.add(n)
        return s

    require(sorted(set(range(12)) - span([2, 3], 12)) == [1] and sorted(set(range(12)) - span([2, 5], 12)) == [1, 3], "gaps of <2,3> and <2,5>")
    res["semigroups"] = {str(k): v for k, v in counts.items()}
    # Archimedean coefficient balls are not multiplicatively closed.
    sq = lambda co: [sum(co[i] * co[k - i] for i in range(len(co)) if 0 <= k - i < len(co)) for k in range(2 * len(co) - 1)]
    require(sq([1, 1]) == [1, 2, 1] and all(max(sq([1] * (n + 1))) == n + 1 for n in range(1, 30)), "(1 + T)^2 and (1 + ... + T^N)^2")
    # The jump operator on small functions: G(x) >= x gives J(G)(b) >= G(b).
    def iterate(fn, k, b):
        for _ in range(k):
            b = fn(b)
        return b

    for fn in (lambda v: v, lambda v: v + 1, lambda v: v + (v % 3 == 0)):
        for b in range(6):
            cur = fn
            for _ in range(2):
                jump = lambda v, cur=cur: iterate(cur, iterate(cur, 99, v), v)
                require(jump(b) >= cur(b) >= b, "jump is inflationary on inflationary functions")
                cur = jump if fn(0) == 0 and fn(5) == 5 else cur
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p13: X_7 septics
# --------------------------------------------------------------------------
def cyc_mul(a, b):
    out = [0] * 7
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[(i + j) % 7] += x * y
    return out


def jacobi_sums(q):
    g = next(g for g in range(2, q) if len({pow(g, k, q) for k in range(q - 1)}) == q - 1)
    log7 = {pow(g, k, q): k % 7 for k in range(q - 1)}
    out = {}
    for a in range(1, 7):
        for b in range(1, 7):
            if (a + b) % 7:
                al = [0] * 7
                for x in range(2, q):
                    al[(a * log7[x] + b * log7[(1 - x) % q]) % 7] -= 1
                out[(a, b)] = al
    return out


def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
        p += 1
    return -r if n > 1 else r


def partitions(n, top=None):
    top = top or n
    if n == 0:
        yield ()
        return
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def fermat_plane_data(q):
    """Zeta data of the plane Fermat septic over F_q from Jacobi sums in Z[zeta_7]."""
    al = jacobi_sums(q)
    require(len(al) == 30, "thirty Jacobi sums")
    counts, last = [], None
    for n in range(1, 8):
        tot = [0] * 7
        for v in al.values():
            pw = [1] + [0] * 6
            for _ in range(n):
                pw = cyc_mul(pw, v)
            tot = [s + t for s, t in zip(tot, pw)]
        red = [t - tot[6] for t in tot[:6]]
        require(all(v == 0 for v in red[1:]), "the power sum is rational")
        counts.append(q ** n + 1 - red[0])
        last = tot
    closed = []
    for d in range(1, 8):
        s = sum(mobius(d // e) * counts[e - 1] for e in range(1, d + 1) if d % e == 0)
        require(s % d == 0, "closed-point count is integral")
        closed.append(s // d)

    def effective(skip_degree_one):
        a = [1] + [0] * 7
        for d, c in enumerate(closed, 1):
            if skip_degree_one and d == 1:
                continue
            a = [sum(a[n - j * d] * comb(c + j - 1, j) for j in range(n // d + 1)) for n in range(8)]
        return a[7]

    strata = {}
    for part in partitions(7):
        cnt = 1
        for d in set(part):
            j = part.count(d)
            cnt *= comb(closed[d - 1] + j - 1, j)
        strata[part] = cnt
    poly = [[1] + [0] * 6]
    for v in al.values():
        new = [[0] * 7 for _ in range(len(poly) + 1)]
        for i, c in enumerate(poly):
            m = cyc_mul(c, v)
            for k in range(7):
                new[i][k] += c[k]
                new[i + 1][k] -= m[k]
        poly = new
    coeffs = []
    for c in poly:
        red = [t - c[6] for t in c[:6]]
        require(all(v == 0 for v in red[1:]), "zeta coefficient is rational")
        coeffs.append(red[0])
    return {"N": counts, "closed": closed, "A7": effective(False), "with_degree_one": effective(False) - effective(True),
            "strata": strata, "P": coeffs, "r0r1": (last[0], last[1])}


def residual_table(p):
    """Planes x0 + x1 + t(x2 + x3) = 0 through L; the residual sextic R_t, counted over F_p.

    With x = (-u - t s, u, s - v, v): G = s R_t(u, v, s), and on s = 1, G = A_t(u) + B(v).
    Returns t^7 -> (points, singular points, smooth points).
    """
    pe = [pow(x, 7, p) for x in range(p)]
    pd = [pow(x, 6, p) for x in range(p)]
    rows = {}
    for t in range(p):
        a = [(pe[(-u - t) % p] + pe[u]) % p for u in range(p)]
        b = [(pe[(1 - v) % p] + pe[v]) % p for v in range(p)]
        cnt = [0] * p
        for v in range(p):
            cnt[b[v]] += 1
        total = sum(cnt[(-a[u]) % p] for u in range(p))
        us = [u for u in range(p) if (pd[u] - pd[(u + t) % p]) % p == 0]
        vs = [v for v in range(p) if (pd[v] - pd[(1 - v) % p]) % p == 0]
        sing = sum(1 for u in us for v in vs if (a[u] + b[v]) % p == 0 and (-t * pd[(u + t) % p] + pd[(1 - v) % p]) % p == 0)
        total += sum(1 for v in range(p) if (pd[v] - t) % p == 0)
        sing += int(t == 0)
        rows.setdefault(pow(t, 7, p), set()).add((total, sing, total - sing))
    require(all(len(v) == 1 for v in rows.values()), "the counts depend only on t^7")
    return {k: next(iter(v)) for k, v in rows.items()}


def hyperflex_rank(p, length):
    """Rank over F_p of the Hasse jets of the 36 septic monomials at [1:-1:0] on the plane Fermat septic."""
    ser = [Fraction(0)] * length
    c, k = Fraction(1), 0
    while 7 * k < length:
        ser[7 * k] = -c
        c = c * (Fraction(1, 7) - k) / (k + 1)
        k += 1
    xs = [int(f.numerator * pow(f.denominator, -1, p) % p) for f in ser]

    def smul(a, b):
        out = [0] * length
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    if i + j >= length:
                        break
                    if v:
                        out[i + j] = (out[i + j] + u * v) % p
        return out

    xpow = [[1] + [0] * (length - 1)]
    for _ in range(7):
        xpow.append(smul(xpow[-1], xs))
    chk = xpow[7][:]
    chk[0] = (chk[0] + 1) % p
    if length > 7:
        chk[7] = (chk[7] + 1) % p
    require(not any(chk), "1 + x^7 + z^7 = 0 along the branch")
    cols, monos = [], []
    for b in range(8):
        for cc in range(8 - b):
            v = [0] * length
            for i, val in enumerate(xpow[b]):
                if i + cc < length:
                    v[i + cc] = val
            cols.append(v)
            monos.append((7 - b - cc, b, cc))
    rows0 = [list(r) for r in zip(*cols)]
    for poly in ({(7, 0, 0): 1, (0, 7, 0): 1, (0, 0, 7): 1}, {(7 - k, k, 0): comb(7, k) for k in range(8)}):
        vec = [poly.get(m, 0) % p for m in monos]
        require(all(sum(a * b for a, b in zip(r, vec)) % p == 0 for r in rows0), "B and (y1 + y2)^7 lie in the kernel")
    mat, r = [row[:] for row in rows0], 0
    for cidx in range(36):
        piv = next((i for i in range(r, len(mat)) if mat[i][cidx] % p), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][cidx], -1, p)
        mat[r] = [v * inv % p for v in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][cidx]:
                f = mat[i][cidx]
                mat[i] = [(u - f * v) % p for u, v in zip(mat[i], mat[r])]
        r += 1
    return r


def stage_p13():
    res = {}
    mut = []
    expect = {
        29: {"N": [21, 1001, 25011, 686609, 20474181, 594867077, 17250519552], "closed": [21, 490, 8330, 171402, 4094832, 99140181, 2464359933],
             "A7": 14410111488, "with1": 7509447865, "r0r1": (-44830636506, -44829993264), "P1": 6959941581149016363008},
        71: {"N": [21, 3353, 354585, 25363793, 1804182471, 128101575749, 9095148053376], "closed": [21, 1666, 118188, 6340110, 360836490, 21350202972, 1299306864765],
             "A7": 3790825025074, "with1": 976922490421, "r0r1": (-31912966421082, -31912938526098), "P1": 2413292052123654093613039616},
    }
    res["zeta"] = {}
    for q, want in expect.items():
        d = fermat_plane_data(q)
        require(d["N"] == want["N"] and d["closed"] == want["closed"], f"point and place counts at {q}")
        require(d["A7"] == want["A7"] and d["with_degree_one"] == want["with1"] and d["r0r1"] == want["r0r1"], f"effective divisors of degree seven at {q}")
        require(len(d["strata"]) == 15 and sum(d["strata"].values()) == d["A7"], "fifteen Frobenius strata sum to A_7")
        pol = d["P"]
        require(len(pol) == 31 and sum(pol) == want["P1"] and all(pol[30 - i] == q ** (15 - i) * pol[i] for i in range(16)), "zeta polynomial and functional equation")
        v7, s = 0, sum(pol)
        while s % 7 == 0:
            s //= 7
            v7 += 1
        require(v7 == 15 and all((pol[i] - (-1) ** i * comb(30, i)) % 7 == 0 for i in range(31)), "v_7(P(1)) = 15 and P = (1 - T)^30 mod 7")
        direct = sum(1 for a in range(q) for b in range(q) if (1 + pow(a, 7, q) + pow(b, 7, q)) % q == 0) + sum(1 for b in range(q) if (1 + pow(b, 7, q)) % q == 0)
        require(direct == 21 == d["N"][0], "direct count of rational points")
        rejects(mut, f"A_7 counts only divisors supported on the 21 rational points (q = {q})", comb(d["N"][0] + 6, 7) == d["A7"])
        res["zeta"][str(q)] = {"A7": d["A7"], "orbits_under_294": d["A7"] // 294, "N7": d["N"][6], "strata": 15}
    # Residual sextic pencil.
    want_res = {29: {28: (90, 0, 90), 12: (94, 0, 94), 17: (94, 0, 94), 1: (119, 1, 118), 0: (175, 1, 174)},
                71: {70: (96, 0, 96), 14: (110, 0, 110), 66: (110, 0, 110), 5: (112, 0, 112), 17: (112, 0, 112), 46: (112, 0, 112), 57: (112, 0, 112),
                     25: (114, 0, 114), 54: (114, 0, 114), 1: (215, 1, 214), 0: (427, 1, 426)}}
    res["residual_min_smooth"] = {}
    for p, want in want_res.items():
        tab = residual_table(p)
        require(tab == want, f"residual sextic table at {p}")
        least = min(v[2] for v in tab.values())
        require(least > p + 1, "more smooth points than a rational normalisation has")
        res["residual_min_smooth"][str(p)] = least
        rejects(mut, f"a residual sextic over F_{p} has at most p + 1 smooth points", any(v[2] <= p + 1 for v in tab.values()))
        rejects(mut, f"the member t^7 = 1 over F_{p} is smooth", tab[1][1] == 0)
    require(res["residual_min_smooth"] == {"29": 90, "71": 96}, "minima 90 and 96")
    # Hyperflex Hasse matrix.
    ranks = {p: [hyperflex_rank(p, n) for n in (49, 48, 43, 42)] for p in (29, 71)}
    require(ranks == {29: [34, 34, 33, 32], 71: [34, 34, 33, 32]}, "hyperflex ranks")
    rejects(mut, "length 42 already gives rank 34", ranks[29][3] == 34)
    res["hyperflex_rank_length_49"] = 34
    # The 147 lines over F_29 and their Gram matrix.
    q = 29
    zeta = pow(2, 4, q)
    require(pow(zeta, 7, q) == 1 and zeta != 1, "an element of order seven")
    lines = []
    for (a, b), (c, d) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for i in range(7):
            for j in range(7):
                pts = set()
                for s in range(q):
                    for t in range(q):
                        if s or t:
                            v = [0] * 4
                            v[b], v[a], v[d], v[c] = s, (-pow(zeta, i, q) * s) % q, t, (-pow(zeta, j, q) * t) % q
                            inv = pow(next(w for w in v if w), -1, q)
                            pts.add(tuple(w * inv % q for w in v))
                require(len(pts) == q + 1, "a line has q + 1 points")
                lines.append(pts)
    n = len(lines)
    gm = [[0] * n for _ in range(n)]
    for i in range(n):
        gm[i][i] = -5
        for j in range(i + 1, n):
            m = len(lines[i] & lines[j])
            require(m in (0, 1), "two lines meet in at most one point")
            gm[i][j] = gm[j][i] = m
    nb = [[j for j in range(n) if gm[i][j]] for i in range(n)]
    require(n == 147 and all(len(v) == 27 for v in nb), "147 lines, each meeting 26 others")

    def left(b):
        out = []
        for i in range(n):
            row = [0] * n
            for k in nb[i]:
                a, bk = gm[i][k], b[k]
                for j in range(n):
                    row[j] += a * bk[j]
            out.append(row)
        return out

    g2 = left(gm)
    g3 = left(g2)
    g4 = left(g3)
    tr = [sum(mm[i][i] for i in range(n)) for mm in (gm, g2, g3)]
    require(tr == [-735, 7497, -64827], "traces of G, G^2, G^3")
    require(all(g4[i][j] - 343 * g2[i][j] - 2058 * gm[i][j] == 0 for i in range(n) for j in range(n)), "G (G - 21)(G + 7)(G + 14) = 0")
    ma, mb, mc = sp.symbols("ma mb mc")
    sol = sp.solve([21 * ma - 7 * mb - 14 * mc - tr[0], 441 * ma + 49 * mb + 196 * mc - tr[1], 9261 * ma - 343 * mb - 2744 * mc - tr[2]], [ma, mb, mc])
    require(sol == {ma: 1, mb: 72, mc: 18} and 1 + 72 + 18 == 91, "multiplicities 1, 72, 18; rank 91")
    p7 = [pow(v, 7, q) for v in range(q)]
    cnt = sum(1 for a in range(q) for b in range(q) for c in range(q) if (p7[a] + p7[b] + p7[c] + 1) % q == 0)
    cnt += sum(1 for a in range(q) for b in range(q) if (p7[a] + p7[b] + 1) % q == 0) + sum(1 for a in range(q) if (p7[a] + 1) % q == 0)
    require(cnt == 3129 == len(set().union(*lines)), "X_7(F_29) has 3129 points, all on lines")
    res["lines"] = {"count": 147, "rank": 91, "X(F_29)": cnt, "points_off_lines": 0}
    # Wronskian identity and the characteristic-29 p-basis control.
    f, f1, f2, g, g1, g2_, h, h1, h2 = sp.symbols("f f1 f2 g g1 g2 h h1 h2")
    col = lambda a, a1, a2: [a ** 7, 7 * a ** 6 * a1, 7 * a ** 6 * a2 + 42 * a ** 5 * a1 ** 2]
    w7 = sp.Matrix([col(f, f1, f2), col(g, g1, g2_), col(h, h1, h2)]).T.det()
    w3 = sp.Matrix([[f, g, h], [f1, g1, h1], [f2, g2_, h2]]).det()
    pairs = (f * g1 - g * f1) * (f * h1 - h * f1) * (g * h1 - h * g1)
    require(sp.expand(w7 - 49 * (f * g * h) ** 5 * (f * g * h * w3 + 6 * pairs)) == 0, "W(f^7, g^7, h^7) = 49 (fgh)^5 [fgh W + 6 W_fg W_fh W_gh]")
    rejects(mut, "the Wronskian identity with 5 in place of 6", sp.expand(w7 - 49 * (f * g * h) ** 5 * (f * g * h * w3 + 5 * pairs)) == 0)
    require(3 * 49 - 6 == 141 and 4 * 7 * 5 == 140 and 6 * 7 - 6 == 36 and 49 < 71, "degrees 141, 140, 36; one residual linear factor")
    u = sp.symbols("u")
    minor = lambda cols3: sp.expand(sp.Matrix(cols3).det())
    dep = minor([[1, 0, u], [0, 1, 0], [0, 0, 0]])
    ind = minor([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    require(dep == 0 and ind == 1, "1, t, t^29 are dependent over F_29(t^29); 1, t, t^2 are not")
    # The in-repo degree-at-most-six theorem that supplies P13's two hypotheses.
    thm = ROOT / "attacks/wave-11/astra_audit_fable_x7_d6_classification.md"
    if thm.is_file():
        text = thm.read_text(encoding="utf-8")
        require("1,029" in text and "9,303" in text and "3,129" in text, "the in-repo theorem states 1,029 sextics and the two point counts")
        res["d6_theorem"] = "present; its F_29 count 3,129 is reproduced here"
    else:
        res["d6_theorem"] = "absent"
    require(294 == 2 * 3 * 49 and 4.9e7 < 14410111488 / 294 < 4.91e7, "about 4.9e7 orbits at p = 29 under the 294 automorphisms of the plane curve")
    # The zero-torsion stratum |H_B| is a projective plane over the prime field; a contact pencil has q members besides B.
    require([q * q + q + 1 for q in (29, 71)] == [871, 5113] and [(q + 1) - 1 for q in (29, 71)] == [29, 71], "871 and 5113 lines; q lifts per divisor")
    res["covered_fraction"] = {"29": "871/14410111488", "71": "5113/3790825025074"}
    price = {29: (14410111488, 417893233152, 864966942067200, 25259, 3484, 24388), 71: (3790825025074, 269148576780254, 227544272130066850, 363023, 51130, 357910)}
    for q, (a7, labels, ops, forms, split, comps) in price.items():
        lines_q = q * q + q + 1
        require(q * a7 == labels and 49 * 35 ** 2 * a7 == ops, "raw pencil labels and the operation envelope")
        require(lines_q * q == forms and lines_q * ((q - 1) // 7) == split and 7 * split == comps, "zero-torsion stratum: forms, split forms, components")
    gib, tib = 2 ** 30, 2 ** 40
    require(abs(8 * 14410111488 / gib - 107.364) < 5e-4 and abs(8 * 3790825025074 / tib - 27.582) < 5e-4 and abs(1715 * 14410111488 / tib - 22.477) < 5e-4,
            "storage figures")
    require((7 - 1) * (7 - 2) // 2 == 15 and 29 + 1 == 30 and 71 + 1 == 72, "a rational plane septic needs delta = 15; 30 and 72 points on the normalisation")
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p14: 277.a and the control y^2 = x^5 - 1
# --------------------------------------------------------------------------
def schur_cohn_no_zero_in_closed_disc(coeffs_low_to_high, r):
    """True iff the polynomial has no zero with |z| <= r (exact Schur-Cohn recursion)."""
    p = [Fraction(c) * Fraction(r) ** k for k, c in enumerate(coeffs_low_to_high)]
    while len(p) > 1:
        n = len(p) - 1
        ps = p[::-1]
        tp = [p[0] * p[k] - p[n] * ps[k] for k in range(n + 1)][:n]
        if tp[0] <= 0:
            return False
        p = tp
    return True


def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        t = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        dp = 1.0
        for _ in range(100):
            p0, p1 = 1.0, t
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * t * p1 - (k - 1) * p0) / k
            dp = n * (t * p1 - p0) / (t * t - 1)
            dt = p1 / dp
            t -= dt
            if abs(dt) < 1e-15:
                break
        xs.append(t)
        ws.append(2 / ((1 - t * t) * dp * dp))
    return xs, ws


def voronoi_nodes(roots, betas, nphi=60, gphi=4, grho=8, rc=3.0):
    """Quadrature nodes (z, weight) for the plane, in polar coordinates centred at each root over its
    Voronoi cell; rays are split where they cross the rays arg z = beta. The weight is d^2 z / prod |z - root|."""
    xp, wp = gauss_legendre(gphi)
    xr, wr = gauss_legendre(grho)
    two_pi = 2 * math.pi

    def rho_max(k, e):
        best, arg = math.inf, -1
        ak = roots[k]
        for j, aj in enumerate(roots):
            if j != k:
                d = aj - ak
                den = 2 * (d.real * e.real + d.imag * e.imag)
                if den > 1e-300:
                    val = (d.real * d.real + d.imag * d.imag) / den
                    if val < best:
                        best, arg = val, j
        return best, arg

    nodes = []
    for k, a in enumerate(roots):
        cuts = [two_pi * i / nphi for i in range(nphi + 1)]
        steps = 3600
        prev = rho_max(k, cmath.exp(0j))[1]
        for i in range(1, steps + 1):
            ph = two_pi * i / steps
            cur = rho_max(k, cmath.exp(1j * ph))[1]
            if cur != prev:
                lo, hi = two_pi * (i - 1) / steps, ph
                for _ in range(48):
                    mid = 0.5 * (lo + hi)
                    if rho_max(k, cmath.exp(1j * mid))[1] == prev:
                        lo = mid
                    else:
                        hi = mid
                cuts.append(0.5 * (lo + hi))
            prev = cur
        cuts.append(cmath.phase(-a) % two_pi)
        for b in betas:
            cuts.append(b % two_pi)
            cuts.append((b + math.pi) % two_pi)
        cuts = sorted(set(cuts))
        rot = [(a * cmath.exp(-1j * b)).imag for b in betas]
        for c0, c1 in zip(cuts, cuts[1:]):
            if c1 - c0 < 1e-12:
                continue
            for xi, wi in zip(xp, wp):
                ph = 0.5 * (c0 + c1) + 0.5 * (c1 - c0) * xi
                wph = 0.5 * (c1 - c0) * wi
                e = cmath.exp(1j * ph)
                rm = rho_max(k, e)[0]
                cross = []
                for b, im in zip(betas, rot):
                    sn = math.sin(ph - b)
                    if abs(sn) > 1e-14:
                        r0 = -im / sn
                        if 0 < r0 < rm and ((a + r0 * e) * cmath.exp(-1j * b)).real > 0:
                            cross.append(r0)
                r1 = min(rm, rc)
                inner = sorted([0.0] + [c for c in cross if c < r1] + [r1])
                for lo, hi in zip(inner, inner[1:]):
                    if hi - lo > 1e-15:
                        for xj, wj in zip(xr, wr):
                            r0 = 0.5 * (lo + hi) + 0.5 * (hi - lo) * xj
                            nodes.append((a + r0 * e, wph * 0.5 * (hi - lo) * wj * r0))
                if rm > rc:
                    s0 = rc / rm if math.isfinite(rm) else 0.0
                    outer = sorted([s0] + [rc / c for c in cross if c > rc] + [1.0])
                    for lo, hi in zip(outer, outer[1:]):
                        if hi - lo > 1e-15:
                            for xj, wj in zip(xr, wr):
                                s = 0.5 * (lo + hi) + 0.5 * (hi - lo) * xj
                                r0 = rc / s
                                nodes.append((a + r0 * e, wph * 0.5 * (hi - lo) * wj * (rc / (s * s)) * r0))
    out = []
    for z, wgt in nodes:
        den = 1.0
        for a in roots:
            den *= abs(z - a)
        out.append((z, wgt / den))
    return out


def cdet3(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])


def minor_sum(rows):
    return sum(abs(cdet3(rows[i], rows[j], rows[k])) for i, j, k in itertools.combinations(range(len(rows)), 3))


def frame_value(nodes, scale, rows):
    """prod_k N(Q_k) / |det| for N(Q) = scale * sum of weight * |Q(z)|."""
    norms = [0.0, 0.0, 0.0]
    for z, wgt in nodes:
        z2 = z * z
        for k, (c0, c1, c2) in enumerate(rows):
            norms[k] += wgt * abs(c0 + c1 * z + c2 * z2)
    return scale ** 3 * norms[0] * norms[1] * norms[2] / abs(cdet3(*rows)), [scale * v for v in norms]


def gauss_val(poly, slope=Fraction(3, 10), prime=2):
    """Gauss valuation on Q[t] with v(prime) = 1 and v(t) = slope (poly: list of rationals, low degree first)."""
    best = None
    for n, c in enumerate(poly):
        c = Fraction(c)
        if c:
            v, num, den = Fraction(0), abs(c.numerator), c.denominator
            while num % prime == 0:
                num //= prime
                v += 1
            while den % prime == 0:
                den //= prime
                v -= 1
            v += slope * n
            best = v if best is None else min(best, v)
    return best


def pmul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += Fraction(u) * Fraction(v)
    return out


def padd(a, b):
    n = max(len(a), len(b))
    return [Fraction(a[i] if i < len(a) else 0) + Fraction(b[i] if i < len(b) else 0) for i in range(n)]


def pder(a):
    return [Fraction(k) * Fraction(c) for k, c in enumerate(a)][1:] or [Fraction(0)]


def stage_p14():
    res = {}
    mut = []
    x, y = sp.symbols("x y")
    # ---- exact finite geometry of C : y^2 + h y + x^2 + x = 0
    hx = x ** 3 + x ** 2 + x + 1
    fxy = y ** 2 + hx * y + x ** 2 + x
    disc_poly = sp.expand(hx ** 2 - 4 * (x ** 2 + x))
    dco = [1, -2, -1, 4, 3, 2, 1]
    require(sp.Poly(disc_poly, x).all_coeffs()[::-1] == dco and sp.discriminant(disc_poly, x) == 2 ** 12 * 277, "D and its discriminant 2^12 * 277")
    fval = lambda e, a, b: int(e.subs({x: a, y: b}))
    for chart in (fxy, y ** 2 + (1 + x) * (1 + x ** 2) * y + x ** 4 * (1 + x)):
        cx, cy = sp.diff(chart, x), sp.diff(chart, y)
        require(sp.Poly(cy, x, y, modulus=2) == sp.Poly((x + 1) ** 3, x, y, modulus=2), "the y-derivative is (x + 1)^3 mod 2")
        require(sp.Poly(cx.subs(x, 1), y, modulus=2) == sp.Poly(1, y, modulus=2), "the x-derivative is 1 on x = 1 mod 2: both charts are smooth at 2")
    p = 277
    fac = sp.Poly((x - 22) ** 2 * (x + 1) * (x + 123) * (x ** 2 - 78 * x + 12), x, modulus=p)
    require(sp.Poly(disc_poly, x, modulus=p) == fac and legendre(78 * 78 - 48, p) == -1, "D mod 277")
    sing = [(a, b) for a in range(p) for b in range(p)
            if (b * b + (a ** 3 + a * a + a + 1) * b + a * a + a) % p == 0 and (2 * b + a ** 3 + a * a + a + 1) % p == 0
            and ((3 * a * a + 2 * a + 1) * b + 2 * a + 1) % p == 0]
    require(sing == [(22, 101)], "one singular point on the affine chart mod 277")
    gchart = lambda a, b: (b * b + (1 + a) * (1 + a * a) * b + a ** 4 * (1 + a)) % p
    require(all(not (gchart(0, b) == 0 and (2 * b + 1) % p == 0) for b in range(p)), "the points at infinity are smooth mod 277")
    require(fval(fxy, 22, 101) == 1137362 == 277 * 4106 and 4106 % 277 != 0, "F(22, 101) = 277 * 4106: thickness one")
    quad = (1, fval(sp.diff(fxy, x, y), 22, 101) % p, fval(sp.diff(fxy, x, 2), 22, 101) * pow(2, -1, p) % p)
    require(quad == (1, 112, 120) and (112 * 112 - 4 * 120) % p == 153 and legendre(153, p) == -1 and (153 * pow(17, -1, p)) % p == 9, "nonsplit node")
    rejects(mut, "the node at 277 is split", legendre(153, p) == 1)
    require(rho(2, 1) == Fraction(5, 3) < 2 and all(rho(2, Fraction(k, 6)) < rho(2, Fraction(k + 1, 6)) for k in range(1, 30)), "tau_277 = 5/3")
    l277 = math.log(277)
    bounds_c = [2 * min(2, 3 * 1) * l277, 11 * l277, (Fraction(5, 3) + 1) * l277, (5 * Fraction(5, 3) + 1) * l277]
    require([round(v / l277, 9) for v in bounds_c] == [4, 11, round(8 / 3, 9), round(28 / 3, 9)], "BoundsWith at g = 2, eps = 1 for C")
    require([2 * 2, 11, 2 + 1, 5 * 2 + 1] == [4, 11, 3, 11], "BoundsWith for the control with nu = oo, tau = 2")
    bmy, smc = lean("BogomolovMiyaokaYau.lean"), lean("SharpMordellConjecture.lean")
    if bmy is not None and smc is not None:
        require("(min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A" in bmy[285] and "(4 * g + 2 + ε) * (Δ +" in bmy[286]
                and "(tau C l + ε) * N l + A" in bmy[287] and "((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A" in bmy[288], "BoundsWith literal")
        require("∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)" in bmy[167] and "γ.det = 1" in bmy[167], "wedgeNorm literal")
        require("κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E" in bmy[283], "kappa literal")
        require(smc[614].rstrip().endswith("|h F P - w| ≤ c"), "IsPsiHeight is defined up to a bounded term")
        require("∃ u ∈ Subfield.closure (A : Set F⸨X⸩)" in smc[92] and "O.valuation (LaurentSeries.derivative F u / u) ^ m" in smc[93],
                "IsIntegralForm takes u in the function field over the base field")
        res["literal"] = "checked"
    else:
        res["literal"] = "sources absent"

    # ---- quadrature for C (numerical; independent of the response's certificate)
    mpmath.mp.dps = 40
    roots = [complex(r) for r in mpmath.polyroots(dco[::-1], maxsteps=200, extraprec=200)]
    rmin = min(abs(r) for r in roots)
    require(abs(rmin - 0.475514034222) < 1e-11, "smallest branch point modulus")
    require(schur_cohn_no_zero_in_closed_disc(dco, Fraction(19, 40)) and schur_cohn_no_zero_in_closed_disc(dco, Fraction(1, 3)), "no branch point in |x| <= 19/40")
    rejects(mut, "no branch point in |x| <= 12/25", schur_cohn_no_zero_in_closed_disc(dco, Fraction(12, 25)))
    off = math.pi / 15
    width = math.pi / 16
    nodes = voronoi_nodes(roots, [off + k * width for k in range(32)])
    i0 = ix = iy = j1 = i2 = 0.0
    l32 = [[0j, 0j, 0j] for _ in range(32)]
    for z, wgt in nodes:
        i0 += wgt
        ix += wgt * z.real
        iy += wgt * z.imag
        az = abs(z)
        j1 += wgt * az
        i2 += wgt * az * az
        row = l32[int(((cmath.phase(z) - off) % (2 * math.pi)) // width)]
        row[0] += 4 * wgt
        row[1] += 4 * wgt * z
        row[2] += 4 * wgt * z * z
    require(abs(i0 - 3.5407113) < 3e-5 and abs(ix + 0.9836085) < 3e-5 and abs(iy) < 1e-6 and abs(j1 - 3.162289) < 3e-5 and abs(i2 - 3.9663321) < 3e-5,
            "moments of 1/|D|")
    require(3.423 < i0 < 3.666 and -1.088 < ix < -0.881 and 3.051 < j1 < 3.280 and 3.811 < i2 < 4.119, "the response's four enclosures contain them")
    w1 = 4 * math.sqrt(i0 * i2 - ix * ix)
    upper_monomial = 64 * i0 * j1 * i2
    require(13.7761 < w1 < 15.1389 and abs(w1 - 14.46438) < 2e-4 and abs(upper_monomial - 2842.24) < 0.1 and upper_monomial < 3169.8454, "W_1 and the monomial frame")
    merge = lambda rows, k: [[sum(r[j] for r in rows[i:i + k]) for j in range(3)] for i in range(0, len(rows), k)]
    l8, l16 = merge(l32, 4), merge(l32, 2)
    s8, s16, s32 = minor_sum(l8), minor_sum(l16), minor_sum(l32)
    require(abs(s8 - 638.818) < 0.03 and abs(s16 - 740.008) < 0.03 and abs(s32 - 771.327) < 0.03, "sector minor sums for 8, 16 and 32 sectors")
    require(s8 > 431.6458598 > 430, "W_2 > 430 holds, with room")
    rejects(mut, "the unpadded eight-sector sum is 431.6458598", abs(s8 - 431.6458598) < 0.01 * s8)
    # A 0.002 pad on every real and imaginary part, propagated by rectangle arithmetic.
    pad = 0.002

    def imul(u, v):
        c = (u[0] * v[0], u[0] * v[1], u[1] * v[0], u[1] * v[1])
        return (min(c), max(c))

    def rmul(u, v):
        a, b, c, d = imul(u[0], v[0]), imul(u[1], v[1]), imul(u[0], v[1]), imul(u[1], v[0])
        return ((a[0] - b[1], a[1] - b[0]), (c[0] + d[0], c[1] + d[1]))

    def rsub(u, v):
        return ((u[0][0] - v[0][1], u[0][1] - v[0][0]), (u[1][0] - v[1][1], u[1][1] - v[1][0]))

    def radd(u, v):
        return ((u[0][0] + v[0][0], u[0][1] + v[0][1]), (u[1][0] + v[1][0], u[1][1] + v[1][1]))

    def gap(iv):
        return 0.0 if iv[0] <= 0 <= iv[1] else min(abs(iv[0]), abs(iv[1]))

    boxes = [[((v.real - pad, v.real + pad), (v.imag - pad, v.imag + pad)) for v in row] for row in l8]
    padded = 0.0
    for i, j, k in itertools.combinations(range(8), 3):
        a, b, c = boxes[i], boxes[j], boxes[k]
        d = radd(rsub(rmul(a[0], rsub(rmul(b[1], c[2]), rmul(b[2], c[1]))), rmul(a[1], rsub(rmul(b[0], c[2]), rmul(b[2], c[0])))),
                 rmul(a[2], rsub(rmul(b[0], c[1]), rmul(b[1], c[0]))))
        padded += math.hypot(gap(d[0]), gap(d[1]))
    require(620 < padded < s8, "with the stated 0.002 pad the certified sum stays above 620")
    rejects(mut, "the 0.002 pad accounts for 431.6458598", padded < 440)
    frame_c = [(0.850654, 1.0, 0.289803), (-0.58415, 0.842532, 1.0), (-0.371252, 1.0, -0.676712)]
    w2_frame, norms = frame_value(nodes, 4.0, frame_c)
    require(abs(w2_frame - 1883.498) < 0.05, "an explicit real frame gives W_2 <= 1883.5")
    rejects(mut, "the monomial frame is optimal", upper_monomial <= w2_frame)
    kappa_lo, kappa_hi = math.log(w1 / w2_frame), math.log(w1 / s32)
    require(-5.46315236 < -5.439 < math.log(w1 / upper_monomial) < kappa_lo < kappa_hi < math.log(w1 / s8) < -3.346 < -3.32455458, "nested kappa enclosures")
    require(abs(kappa_lo + 4.86920) < 1e-4 and abs(kappa_hi + 3.97650) < 1e-4 and abs(math.log(w1 / s8) + 3.78790) < 1e-4, "sharper endpoints")
    res["kappa_C"] = {"moments": [i0, ix, j1, i2], "W1": w1, "W2_monomial_frame": upper_monomial, "W2_explicit_frame": w2_frame,
                      "sector_sums": {"8": s8, "16": s16, "32": s32}, "padded_8_sector_bound": padded, "response_bound": 431.6458598,
                      "interval_response": [-5.439, -3.346], "interval_here": [kappa_lo, kappa_hi], "nodes": len(nodes)}
    # FormsLe on C.
    h1 = -0.5 * math.log(2 * (i0 - ix * ix / i2))
    wit1 = 2 * (947 / 2500) ** 2 * (i0 + 0.5 * ix + i2 / 16)
    require(-0.970 < h1 < -0.914 and abs(h1 + 0.943048) < 2e-5 and wit1 < 1 and abs(math.log(947 / 2500) + 0.9707469176) < 1e-9, "degree one")
    mass_q = sum(2 * wgt * abs(1 + 119 / 250 * z - z * z / 125) for z, wgt in nodes)
    require(abs(mass_q - 6.55182) < 2e-4 and mass_q < 6.80 and 2 * i0 < mass_q + 0.6 and math.log(5 / 34) > -1.917, "degree two witness")
    disc_bound = lambda m, sheets: (m / 2) * math.log(1 / (sheets * math.pi * (19 / 40) ** 2))
    require(abs(disc_bound(2, 2) + 0.3489961165) < 1e-9 and abs(disc_bound(3, 1) - 0.5162265961) < 1e-9 and abs(disc_bound(4, 1) - 0.6883021281) < 1e-9, "disc bounds")
    require(2 * i0 < 7.332 and -1.5 * math.log(7.332) > -2.989 and -2 * math.log(7.332) > -3.985, "degrees three and four from 2 I_0 < 7.332")
    require((1 / 20) ** (2 / 3) * 7.332 < 1 and (1 / 54) ** 0.5 * 7.332 < 1 and math.log(1 / 20) < -2.989 and math.log(1 / 54) < -3.985,
            "the named witnesses 1/20 and 1/54 are admissible but lie below the displayed endpoints")
    require(abs(0.5 * math.log(9 / math.pi) - 0.5262473457) < 1e-9 and abs(math.log(7 / math.pi) - 0.8011802632) < 1e-9, "printed uniform constants")
    res["formsle_C"] = {"H1": h1, "mass_Q": mass_q, "H2_upper": disc_bound(2, 2), "H3_upper": disc_bound(3, 1), "H4_upper": disc_bound(4, 1)}

    # ---- the control C_5 : y^2 = x^5 - 1
    mp = mpmath
    mp.mp.dps = 30
    bfun = lambda num, den: mp.pi / 5 * mp.gamma(mp.mpf(num) / den) * mp.gamma(mp.mpf(1) / 2 - mp.mpf(num) / den) / (
        mp.gamma(1 - mp.mpf(num) / den) * mp.gamma(mp.mpf(1) / 2 + mp.mpf(num) / den))
    b15, b310, b25 = bfun(1, 5), bfun(3, 10), bfun(2, 5)
    close = lambda v, s: abs(v - mp.mpf(s)) < mp.mpf(10) ** (-(len(s.split(".")[1]) - 1))
    require(close(b15, "5.710044778365224856") and close(b25, "8.331740226025702513") and abs(b15 - b310) < mp.mpf(10) ** -25, "B(1/5), B(2/5), B(3/10)")
    w1c, pc = mp.sqrt(b15 * b25), b15 ** 2 * b25
    fin = -mp.mpf(8) / 5 * mp.log(2) - mp.log(5)
    require(close(w1c, "6.897435013997127973") and close(pc, "271.6531521131622477") and close(-fin, "2.718473401330012870"), "W_1, P, finite correction")
    k_lo, k_hi = mp.log(w1c / pc) + fin, mp.log(w1c * 3 * mp.sqrt(3) / pc) + fin
    require(close(-k_lo, "6.391849872452653") and close(-k_hi, "4.743931439450487"), "kappa(C_5) endpoints of the response")
    m0 = b25 / 2
    require(close(m0, "4.165870113012851256") and close(mp.log(m0) / 2, "0.713462582243683173") and close(mp.log(m0), "1.426925164487366346"), "M_0 and the exact degree one and two values")
    arch = {m: (-mp.mpf(m) / 2 * mp.log(m0), (mp.mpf(m) / 2 - 1) * mp.log(5) - mp.mpf(m) / 2 * mp.log(m0)) for m in (3, 4)}
    require(close(-arch[3][0], "2.140387746731050") and close(-arch[3][1], "1.335668790513999") and close(-arch[4][0], "2.853850328974733")
            and close(-arch[4][1], "1.244412416540632"), "archimedean brackets in degrees three and four")
    require(close(mp.log(m0) / 2 + mp.log(10), "3.016047675237729") and close(mp.log(m0) + mp.log(10), "3.729510257481412"), "totals in degrees one and two")
    roots5 = [cmath.exp(2j * math.pi * k / 5) for k in range(5)]
    nodes5 = voronoi_nodes(roots5, [])
    n5 = [sum(wgt * abs(z) ** j for z, wgt in nodes5) for j in range(3)]
    require(all(abs(v - float(b)) < 5e-6 for v, b in zip(n5, (b15, b310, b25))), "quadrature reproduces the three beta values")
    frame_5 = [(-0.301971 - 0.807286j, 1.0, -0.210592 + 0.548506j), (0.714978 + 0.087891j, 1.0, 0.531539 - 0.063089j),
               (-0.491054 + 0.550115j, 1.0, -0.354491 - 0.387765j)]
    w2c_frame, _ = frame_value(nodes5, 1.0, frame_5)
    w2c_mono, _ = frame_value(nodes5, 1.0, [(1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)])
    require(abs(w2c_mono - float(pc)) < 1e-4 and abs(w2c_frame - 233.1848) < 2e-3 and float(pc) / (3 * math.sqrt(3)) < w2c_frame < float(pc),
            "an explicit complex frame gives W_2(C_5) <= 233.19 < P")
    rejects(mut, "the monomial frame is optimal on C_5", w2c_mono <= w2c_frame)
    k5_lo = math.log(float(w1c) / w2c_frame) + float(fin)
    require(float(k_lo) < k5_lo < float(k_hi) and abs(k5_lo + 6.23916) < 1e-4, "sharper lower endpoint for kappa(C_5)")
    res["kappa_C5"] = {"interval_response": [float(k_lo), float(k_hi)], "W2_monomial": float(pc), "W2_explicit_frame": w2c_frame, "lower_endpoint_here": k5_lo}

    # ---- the 2-adic FormsLe threshold of the control, by the Gauss valuation v(x) = 3/10 on Q(C_5)
    fr = Fraction
    vx = fr(3, 10)
    # z = y + 1 satisfies z^2 - 2 z + (2 - x^5) = 0; the Newton polygon forces v(z) = 1/2.
    c0, c1 = gauss_val([2, 0, 0, 0, 0, -1]), gauss_val([-2])
    require(c0 == 1 and c1 == 1 and c0 / 2 < c1, "both roots z have valuation 1/2")
    vz = fr(1, 2)
    # omega = 2 z / x^5 is a unit, and x^10 (omega^2 - (4/x^5) omega + 8/x^10 - 4/x^5) / 4 is the equation of z.
    om = sp.symbols("om")
    zz = x ** 5 * om / 2
    require(sp.expand(zz ** 2 - 2 * zz + 2 - x ** 5 - x ** 10 / 4 * (om ** 2 - 4 / x ** 5 * om + 8 / x ** 10 - 4 / x ** 5)) == 0, "minimal polynomial of omega")
    require(1 + vz - 5 * vx == 0 and 2 - 5 * vx > 0 and 3 - 10 * vx == 0, "omega is a unit; its reduction satisfies omega^2 = 1/T with T = x^10/8")
    # 1/T is not a square in F_2(T), so the residue degree is two and {1, z} is an orthogonal basis.
    val_u = lambda a, b: min(v for v in (gauss_val(a), None if gauss_val(b) is None else gauss_val(b) + vz) if v is not None)
    x5m1 = [-1, 0, 0, 0, 0, 1]

    def val_du(a, b):
        """v(du/dx) for u = A + B z, from 2 (x^5 - 1) u' = [2 (x^5 - 1) A' - 5 x^4 B] + [2 (x^5 - 1) B' + 5 x^4 B] z."""
        t = pmul([0, 0, 0, 0, 5], b)
        p0 = padd(pmul([2 * c for c in x5m1], pder(a)), [-c for c in t])
        p1 = padd(pmul([2 * c for c in x5m1], pder(b)), t)
        vals = [v for v in (gauss_val(p0), None if gauss_val(p1) is None else gauss_val(p1) + vz) if v is not None]
        return None if not vals else min(vals) - 1

    require(val_du([0, 1], [0]) - val_u([0, 1], [0]) == -vx and val_du([0], [1]) - val_u([0], [1]) == -vx, "u = x and u = z attain v(u'/u) = -3/10")
    worst = fr(0)
    rnd = 12345
    for _ in range(400):
        polys = []
        for _ in range(2):
            co = []
            for _ in range(4):
                rnd = (rnd * 1103515245 + 12345) % 2 ** 31
                co.append(fr((rnd >> 8) % 33 - 16, 2 ** ((rnd >> 20) % 4)))
            polys.append(co)
        if gauss_val(polys[0]) is None and gauss_val(polys[1]) is None:
            continue
        du = val_du(*polys)
        if du is not None:
            worst = min(worst, du - val_u(*polys))
    require(worst == -vx, "v(u'/u) >= -3/10 on 400 sampled u = A + B z, with equality")
    # beta = x dx/(2y) and v(y) = v(z - 1) = 0, so v(beta/dx) = 3/10 - 1 and v(beta/dlog u) <= -2/5 for every u.
    v_beta = vx - 1
    loss = v_beta + vx
    require(loss == fr(-2, 5), "v(beta / dlog u) <= -2/5 for every u in Q(C_5)")
    need = {m: math.ceil(-m * loss) for m in (1, 2, 3, 4)}
    claimed = {m: math.ceil(fr(m, 5)) for m in (1, 2, 3, 4)}
    require(need == {1: 1, 2: 1, 3: 2, 4: 2} and claimed == {1: 1, 2: 1, 3: 1, 4: 1}, "v_2 >= ceil(2m/5) is necessary; the response states ceil(m/5)")
    rejects(mut, "ceil(m/5) and ceil(2m/5) agree in degree three", need[3] == claimed[3])
    rejects(mut, "ceil(m/5) and ceil(2m/5) agree in degree four", need[4] == claimed[4])
    # A general regular form (A + B y) theta^m has A - B with top coefficient a_m, hence v_2(a_m) >= 2m/5 as well.
    require(all(fr(m) - 2 * vx * m == fr(2 * m, 5) for m in range(1, 9)), "the same bound for every regular form")
    # Slope g at 2: the bound is m * min(1 - 2g, 3g - 1/2); the two constraints cross at g = 3/10, value 2/5.
    require(1 - 2 * vx == 3 * vx - fr(1, 2) == fr(2, 5) and all(min(1 - 2 * fr(k, 100), 3 * fr(k, 100) - fr(1, 2)) < fr(2, 5) for k in range(20, 51) if k != 30),
            "3/10 is the best slope for this argument at 2")
    # The same argument at 5, in s = x - 1 with v(s) = 1/4, returns the threshold m/8 on which both responses agree.
    g5 = [0, 5, 10, 10, 5, 1]
    vs = fr(1, 4)
    val5 = lambda q: gauss_val(q, vs, 5)
    require(val5(g5) == fr(5, 4) and val5(pder(g5)) == 1, "v(x^5 - 1) = 5/4 and v(5 x^4) = 1 for v(x - 1) = 1/4")
    vy5 = fr(5, 8)
    require((vy5 / vs).denominator != 1 and (vy5 * 4).denominator != 1, "v(y) = 5/8 is not in the value group (1/4)Z: {1, y} is orthogonal")

    def val_u5(a, b):
        return min(v for v in (val5(a), None if val5(b) is None else val5(b) + vy5) if v is not None)

    def val_du5(a, b):
        """v(du/ds) for u = A + B y, from u' = A' + [(2 g B' + g' B)/(2 g)] y with g = x^5 - 1."""
        q1 = padd(pmul([2 * c for c in g5], pder(b)), pmul(pder(g5), b))
        vals = [v for v in (val5(pder(a)), None if val5(q1) is None else val5(q1) - fr(5, 4) + vy5) if v is not None]
        return min(vals) if vals else None

    require(val_du5([0, 1], [0]) - val_u5([0, 1], [0]) == -vs and val_du5([0], [1]) - val_u5([0], [1]) == -vs, "u = s and u = y attain -1/4")
    worst5 = fr(0)
    for _ in range(400):
        polys = []
        for _ in range(2):
            co = []
            for _ in range(4):
                rnd = (rnd * 1103515245 + 12345) % 2 ** 31
                co.append(fr((rnd >> 8) % 51 - 25, 5 ** ((rnd >> 20) % 3)))
            polys.append(co)
        if val5(polys[0]) is None and val5(polys[1]) is None:
            continue
        du = val_du5(*polys)
        if du is not None:
            worst5 = min(worst5, du - val_u5(*polys))
    require(worst5 == -vs, "v(u'/u) >= -1/4 on 400 sampled u = A + B y, with equality")
    need5 = {m: math.ceil(m * (vy5 - 2 * vs)) for m in (1, 2, 3, 4)}
    require(vy5 - 2 * vs == fr(1, 8) and need5 == {1: 1, 2: 1, 3: 1, 4: 1} and (1 + vs) / 2 == vy5, "v_5 >= ceil(m/8) is necessary")
    require({m: 2 ** need[m] * 5 ** need5[m] for m in need} == {1: 10, 2: 10, 3: 20, 4: 20}, "evaluation ideals 10Z, 10Z, 20Z, 20Z")
    rejects(mut, "the evaluation ideal is 10Z in all four degrees", all(2 ** need[m] * 5 ** need5[m] == 10 for m in need))
    corrected = {m: (float(arch[m][0] - mp.log(20)), float(arch[m][1] - mp.log(20))) for m in (3, 4)}
    printed = {3: (-4.442972839725096, -3.638253883508045), 4: (-5.156435421968779, -3.546997509534678)}
    require(all(abs(float(arch[m][k] - mp.log(10)) - printed[m][k]) < 1e-12 for m in (3, 4) for k in (0, 1)), "the response's totals use -log 10")
    require(all(corrected[m][1] < printed[m][1] and abs(corrected[m][k] - printed[m][k] + math.log(2)) < 1e-12 for m in (3, 4) for k in (0, 1)),
            "the corrected totals are lower by log 2")
    # Archimedean side in degrees three and four: the symmetrisation bound, and a ray test for beta^m.
    for m in (3, 4):
        floor_mass = float(m0) * 5 ** (2 / m - 1)
        require(abs(-m / 2 * math.log(floor_mass) - float(arch[m][1])) < 1e-12, "inf mass >= 5^(2/m - 1) M_0 is the response's upper endpoint")
    sq5 = [(z, wgt, cmath.sqrt(z ** 5 - 1)) for z, wgt in nodes5]

    def mass5(m, acoef, bcoef):
        tot = 0.0
        ex = 2 / m
        for z, wgt, sq in sq5:
            a = z ** m
            zk = 1.0
            for c in acoef:
                a += c * zk
                zk *= z
            b = 0j
            zk = 1.0
            for c in bcoef:
                b += c * zk
                zk *= z
            b *= sq
            tot += wgt * (abs(a + b) ** ex + abs(a - b) ** ex)
        return tot / 4

    rays = {}
    for m in (3, 4):
        base = mass5(m, [0j] * m, [0j] * (m - 2))
        require(abs(base - float(m0)) < 5e-6, "the mass of beta^m is M_0")
        least = math.inf
        for _ in range(3):
            direction = []
            for _ in range(2 * m - 2):
                rnd = (rnd * 1103515245 + 12345) % 2 ** 31
                re = ((rnd >> 8) % 2001 - 1000) / 1000
                rnd = (rnd * 1103515245 + 12345) % 2 ** 31
                direction.append(complex(re, ((rnd >> 8) % 2001 - 1000) / 1000))
            seq = [mass5(m, [t * c for c in direction[:m]], [t * c for c in direction[m:]]) for t in (0.6, 0.2)]
            require(seq[0] > seq[1] > base, "the mass increases along rays from beta^m")
            least = min(least, seq[1])
        rays[m] = least - base
        rejects(mut, f"a sampled degree-{m} form reaches the mass needed for the response's lower endpoint",
                least < math.exp(-2 / m * (printed[m][0] + math.log(20))))
    # Why beta^m should be the minimiser in every degree: with g = (A + B y)/x^m and N = A^2 - B^2 (x^5 - 1) monic of degree 2m,
    # Jensen gives mass >= M_0 exp((2/(m M_0)) sum_i U(r_i)) over the roots r_i of N, where
    # U(r) = int log|1 - r/x| dnu_0(x) and nu_0 = |x|^2 d^2x / (4 |x^5 - 1|). So U >= 0 suffices. Numerical samples:
    lead = [(z, wgt * abs(z) ** 2 / 4) for z, wgt in nodes5]
    pot = lambda r: sum(wgt * math.log(abs(1 - r / z)) for z, wgt in lead)
    usamples = {str(sv): pot(sv) for sv in (0.5, 1.0, 1.5, 3.0)}
    require(0.003 < usamples["0.5"] < 0.005 and 0.03 < usamples["1.0"] < 0.05 and 0.38 < usamples["1.5"] < 0.43 and 1.3 < usamples["3.0"] < 1.37,
            "U > 0 at four points of the positive real axis")
    require(all(pot(sv * cmath.exp(1j * math.pi / 5)) > usamples[str(sv)] for sv in (0.5, 1.0, 1.5)), "U is smallest in the direction of the branch points")
    x5 = sp.symbols("x5")
    a_s, b_s = sp.Poly(x5 ** 3 + 2 * x5 + 1, x5), sp.Poly(3, x5)
    norm_poly = a_s * a_s - b_s * b_s * sp.Poly(x5 ** 5 - 1, x5)
    require(norm_poly.degree() == 6 and norm_poly.LC() == 1, "N is monic of degree 2m (example in degree three)")
    res["formsle_C5_potential"] = usamples
    res["formsle_C5"] = {"necessary_v2": need, "necessary_v5": need5, "response_v2": claimed, "degree3_total": list(corrected[3]),
                         "degree4_total": list(corrected[4]), "degree1_total": float(-mp.log(m0) / 2 - mp.log(10)),
                         "degree2_total": float(-mp.log(m0) - mp.log(10)), "ray_test_margin": {str(k): v for k, v in rays.items()}}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p15: two rank-19 ADE double sextics
# --------------------------------------------------------------------------
def stage_p15():
    res = {}
    mut = []
    x, y, z, lam, p, s = sp.symbols("x y z lam p s")
    # 4 D4 + 3 A1.
    arrangement = [x, y, z, x - y, y - z, z - x]
    pts7 = [(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    through = [sum(1 for l in arrangement if l.subs({x: a, y: b, z: c}) == 0) for a, b, c in pts7]
    require(through == [3, 3, 3, 3, 2, 2, 2] and comb(6, 2) == 4 * 3 + 3, "four triple points and three double points")
    require(24 - 4 * (5 - sp.Rational(1, 8)) - 3 * (2 - sp.Rational(1, 2)) == 0, "orbifold Euler number 0")
    conic = -lam ** 2 * z ** 2 - 4 * lam * x * y + 2 * lam * x * z + 2 * lam * y * z - x ** 2 + 2 * x * y - y ** 2
    hess = sp.Matrix(3, 3, lambda i, j: sp.diff(conic, (x, y, z)[i], (x, y, z)[j]) / 2)
    require(sp.expand(hess.det() - 4 * lam ** 2 * (lam - 1) ** 2) == 0, "det A_lambda = 4 lambda^2 (lambda - 1)^2")
    squares = {(x, 0): y - lam * z, (y, 0): x - lam * z, (y, z): x + (lam - 1) * z, (z, x): y + (lam - 1) * x}
    for (var, val), root in squares.items():
        require(sp.expand(conic.subs(var, val) + root ** 2) == 0, "the conic is tangent to four branch lines")
    require(sp.expand(sp.discriminant(conic.subs({z: 0, y: 1}), x) - 16 * lam * (lam - 1)) == 0, "discriminant on z = 0")
    require(sp.expand(conic.subs(y, x) + lam * (lam * z ** 2 + 4 * x ** 2 - 4 * x * z)) == 0
            and sp.expand(sp.discriminant(4 * x ** 2 - 4 * x + lam, x) - 16 * (1 - lam)) == 0, "restriction to x = y")
    vals = [sp.expand(conic.subs({x: a, y: b, z: c})) for a, b, c in pts7]
    want = [-lam ** 2, -1, -1, -lam ** 2, -(lam - 1) ** 2, -(lam - 1) ** 2, -4 * lam]
    require(all(sp.expand(u - v) == 0 for u, v in zip(vals, want)), "values at the seven singular points")
    q2, q3 = conic.subs(lam, 2), conic.subs(lam, 3)
    require(sp.resultant(q2.subs({z: 0, y: 1}), q3.subs({z: 0, y: 1}), x) == 16 and sp.resultant(q2.subs({y: x, z: 1}), q3.subs({y: x, z: 1}), x) == 576, "resultants 16 and 576")
    rejects(mut, "the conic with lambda = 1 is smooth", hess.det().subs(lam, 1) != 0)
    require(2 * (-2) + 4 == 0 and 1 + 8 // 2 == 5 and 5 - 4 == 1, "four branch points: genus one; class 2h, arithmetic genus five, four nodes")
    res["4D4+3A1"] = {"smooth_for": "lambda != 0, 1", "tangencies": 4, "transverse_branch_points": 4, "normalisation_genus": 1}
    # 2 E8 + A3.
    sextic = y ** 3 * z ** 3 - 5 * x ** 2 * y ** 2 * z ** 2 + 15 * x ** 4 * y * z - 8 * x ** 5 * (y + z) + 5 * x ** 6
    require(sp.expand(sextic - sextic.subs({y: z, z: y}, simultaneous=True)) == 0, "symmetry y <-> z")
    f1 = sextic.subs(x, 1)
    gb1 = sp.groebner([f1, sp.diff(f1, y), sp.diff(f1, z)], y, z, order="lex")
    require(set(sp.factor(g) for g in gb1.exprs) == {y - z, (z - 1) ** 3}, "on x = 1 the singular ideal is (y - z, (z - 1)^3): one point, Tjurina number 3")
    hess1 = sp.Matrix(2, 2, lambda i, j: sp.diff(f1, (y, z)[i], (y, z)[j])).subs({y: 1, z: 1})
    require(hess1.rank() == 1, "corank one at [1:1:1]: an A_3 point")
    f2 = sextic.subs(z, 1)
    gb2 = sp.groebner([f2, sp.diff(f2, x), sp.diff(f2, y)], x, y, order="grevlex")
    lead = [sp.Poly(g, x, y).monoms(order="grevlex")[0] for g in gb2.exprs]
    dim = sum(1 for i in range(30) for j in range(30) if not any(i >= a and j >= b for a, b in lead))
    require(dim == 11 == 8 + 3, "on z = 1 the Tjurina algebra has dimension 11 = 8 + 3")
    low = sp.Poly(f2, x, y)
    weights = sorted((3 * i + 5 * j, c) for (i, j), c in zip(low.monoms(), low.coeffs()))
    require(weights[0][0] == 15 and weights[1][0] == 15 and weights[2][0] > 15 and {weights[0][1], weights[1][1]} == {1, -8},
            "weighted leading form y^3 - 8 x^5 at [0:0:1]: an E_8 point")
    require(sp.expand(sextic.subs(x, 0) - y ** 3 * z ** 3) == 0, "on x = 0 the sextic is y^3 z^3")
    require(24 - 2 * (9 - sp.Rational(1, 120)) - (4 - sp.Rational(1, 4)) == sp.Rational(34, 15) and sp.Rational(24) / sp.Rational(34, 15) == sp.Rational(180, 17), "orbifold Euler number 34/15")
    require(sp.expand(sextic.subs(y, 0) - x ** 5 * (5 * x - 8 * z)) == 0 and sp.expand(sextic.subs(z, y) - (x - y) ** 4 * (5 * x ** 2 + 4 * x * y + y ** 2)) == 0,
            "restrictions to y = 0 and z = y")
    require(sextic.subs({x: 1, y: 0, z: 0}) == 5 and (5 * x ** 2 + 4 * x * y + y ** 2).subs({x: 1, y: 1}) == 10, "meeting point over [1:0:0]; v^2 = 10 over the A_3 point")
    require(sp.expand(f1 - (p ** 3 - 5 * p ** 2 + 15 * p - 8 * s + 5).subs({p: y * z, s: y + z})) == 0
            and sp.expand((p ** 3 - 5 * p ** 2 + 15 * p + 5) ** 2 - 256 * p - (p - 1) ** 4 * (p ** 2 - 6 * p + 25)) == 0, "the branch curve is rational")
    p0 = {x: 1, y: 0, z: sp.Rational(5, 8)}
    grad = [sp.diff(sextic, v).subs(p0) for v in (x, y, z)]
    require(sextic.subs(p0) == 0 and grad == [5, sp.Rational(11, 8), -8], "p_0 lies on the branch curve; gradient (5, 11/8, -8)")
    line0 = 40 * x + 11 * y - 64 * z
    require([line0.subs({x: a, y: b, z: c}) for a, b, c in ((0, 0, 1), (0, 1, 0), (1, 1, 1))] == [-64, 11, -13], "L_0 avoids the three singular points")
    q4 = 163840 * x ** 4 - 217600 * x ** 3 * y + 14080 * x ** 2 * y ** 2 + 14520 * x * y ** 3 + 1331 * y ** 4
    require(sp.expand(64 ** 6 * sextic.subs(z, (40 * x + 11 * y) / sp.Integer(64)) - 2 ** 18 * y ** 2 * q4) == 0, "restriction of the sextic to L_0")
    dq = sp.discriminant(q4.subs(x, 1), y)
    require(dq == -(2 ** 36) * 3 * 5 ** 3 * 11 ** 10 * 13 ** 4 and q4.subs({x: 1, y: 0}) != 0, "one tangency and four further simple points")
    other = sp.Poly(sp.expand(64 ** 6 * sextic.subs(z, (40 * x + 12 * y) / sp.Integer(64))).subs(x, 1), y)
    rejects(mut, "the line 40x + 12y - 64z is tangent at p_0", other.coeff_monomial(y) == 0)
    zp = -sp.diff(f1, y) / sp.diff(f1, z)
    at = {y: 0, z: sp.Rational(5, 8)}
    zpp = sp.simplify((sp.diff(zp, y) + sp.diff(zp, z) * zp).subs(at))
    require(zp.subs(at) == sp.Rational(11, 64) and zpp == sp.Rational(5, 32), "z'(0) = 11/64 and z''(0) = 5/32: not a flex, the family dominates")
    qpt = {x: 53, y: 40, z: 40}
    line1 = 40 * x + 11 * z - 64 * y
    require(line0.subs(qpt) == 0 and line1.subs(qpt) == 0 and sextic.subs(qpt) == 689034125 and factorint(689034125) == {5: 3, 13: 4, 193: 1},
            "the two tangent lines meet at [53:40:40], off the branch curve")
    rejects(mut, "a point of the branch curve passes the off-branch test", sextic.subs(p0) != 0)
    require(1 + 2 // 2 == 2 and 2 - 1 == 1, "class h, arithmetic genus two, one node: geometric genus one")
    res["2E8+A3"] = {"tjurina": {"[1:1:1]": 3, "[0:0:1]": 8}, "tangent_line": "40x + 11y - 64z", "F(q)": 689034125, "normalisation_genus": 1}
    # Lattice arithmetic of section 4 and 5.
    require([rho_ - 5 for rho_ in (19, 20)] == [14, 15], "Meyer: rank K >= 5 means r <= 14 (rho = 19) and r <= 15 (rho = 20)")
    blh = lean("BombieriLangHeights.lean")
    if blh is not None:
        require("Real.log ((1 + ‖a‖) / (1 - ‖a‖))" in blh[240] and "c ≠ 0 → Chain S 0 p (c • p)" in blh[237], "Chain literal")
        require("(∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)" in blh[243], "HyperbolicModulo literal")
        res["literal"] = "checked"
    else:
        res["literal"] = "sources absent"
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("custody", stage_custody),
    ("p09", stage_p09),
    ("p10", stage_p10),
    ("p11", stage_p11),
    ("p13", stage_p13),
    ("p14", stage_p14),
    ("p15", stage_p15),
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
    """Round floats to eight significant digits so that the result digest does not depend on the last bits."""
    if isinstance(obj, float):
        return float(f"{obj:.8g}")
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
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()

    t_start = time.perf_counter()
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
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
        _, s1 = run(["--stage", "p11", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["p11"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"], "resumed results differ from computed results")
        # A checkpoint written by a different script version must be ignored.
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "p11", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s4["resumed"] == [], "a foreign checkpoint must not be reused")
        # A negative control: a stage that fails must raise, not pass.
        try:
            require(False, "deliberate failure")
        except CheckFailure:
            failed = True
        else:
            failed = False
        require(failed, "require() must raise on a false claim")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    return 0, {"selftest": "ok"}


if __name__ == "__main__":
    try:
        code, _ = run()
    except (CheckFailure, TimeoutError) as exc:
        print(f"FAIL: {SCRIPT_NAME} | {type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(1)
    sys.exit(code)
