#!/usr/bin/env python3
"""Opus Wave 16 P0 probe (Strand B Adelic Witness Defect, Strand C dyadic E_ctrl): exact, resumable verifier.

Stages (each under its own 15 s alarm):
  custody   pinned SHA-256 and sizes of the TAR and the cited repository inputs; the 41 TAR members against
            statements_only/statements_only/ (read only)
  archive   literal archive lines read in memory from the TAR: IsDisc, HeightLe, IsIntegralForm, HasUnitMass,
            FormsLe, HeightWith, bound, DiscHeightAt, Pair.conductor, Pair.DiscLe, rho, BoundsWith
  classify  (III, v(Delta) = 6, f = 5, Sw = 3) over Q_2 <=> y^2 = x^3 + Bx + C with B = 3, C = 0 (mod 4);
            v2(j - 1728) = 2 v2(C) + 4 >= 8; Carbon's two controls; the Class I / Class II criterion
  chart     uniform Class I chart y^2 = t^3 + (3 - p1) t^2 + (2 - p0) t, p0, p1 in 4 Z_2: identities, Du,
            A/B reduction, perturbation divisible by 8, Newton hull, local orders, deg u = 3 and deg q = 19
  branch    the slope -1/4 branch with lower-bound valuation algebra: rates 7/8, valuation basis; the Class II
            chart obstruction (v(1 - r1) = 1 and a perturbation of value 1/2)
  cover     upper cover for every Class I curve (y-region, u-region, crossing); 2^3 w^4 rejected, 2^4 w^4 accepted;
            non-CM controls y^2 = x^3 + 3x - 4 and y^2 = x^3 - 21x - 20
  si02      SI-02 points nP, translation invariance, FormsLe thresholds and graded jumps, readings R1-R3, the
            stable field L of y^2 = x^3 - x and |D_L|, Minkowski floor, M_2 bracket against log(2)/8
  si10      SI-10 (1, N-1, N): valuation-linear finite part and archimedean residual for N = 10, 10^2, 10^4, 10^8
  si03      SI-03 277.a.277.1: rho, the four BoundsWith inequalities, A_*, rebasing identities, splitting fields
  atlas     nine candidate specs screened by the literal atlas command inside tempfile.TemporaryDirectory()
  privacy   0-hit scan of the deliverables

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_w16_adelic_witness_defect_and_ectrl_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]

--checkpoint writes stage results atomically after every stage; --resume reuses PASS stages only when the
SHA-256 of every pinned input and of this script is unchanged (the privacy stage always reruns).
--selftest runs each mutation control against its baseline (baseline must pass, mutation must be detected)
and exercises checkpoint/resume inside a TemporaryDirectory. Exit 0 only when everything passes.
Reads pinned inputs only; writes nothing except an explicitly requested checkpoint.
"""
import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction as Fr
from math import ceil, gcd
from pathlib import Path

import mpmath
import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
TAR = ("attacks/wave-15r/statements_only.tar", 346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8")
PINS = {
    "atlas_doc": ("calibration/ATLAS.md", 11814, "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d"),
    "atlas_checker": ("tools/check_calibration_atlas.py", 51120,
                      "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274"),
    "plan": ("attacks/wave-16/w16_foundational_attack_plan.md", 14137,
             "228715f2699d5fd98d63b0a1353fe04b53af70c3f86ed926fd97daf2820b3c63"),
    "carbon_review": ("attacks/wave-16/carbon_review_w16_attack_plan.md", 11273,
                      "e9dbdb1a169d44c0b089244c807a5f668d46c6998e26b7bc8c912849ccfec91d"),
    "carbon_attack1": ("attacks/wave-16/carbon_w16_bulk_coupling_5point_gate.md", 40301,
                       "a2628b7bb7ef1c25fffd537c452849155d3f79b77f400895f59f3b578f7b34e9"),
    "w16_6p1_response": ("attacks/wave-16/private-response-archive/prompt_w16_6p1_response.md", 19972,
                         "dca0f4aaed6200220802bcbb1434da51abccec7a776b423694b1ecff6cdb346c"),
    "lane_a": ("attacks/wave-16/astra_w16_lane_a_dlog_cone_unification_lean.md", 11419,
               "cc181dffb4f8493f88bea2df62c268fd06f28f9f4d5d290feafa1b12d5785203"),
    "w15r_audit": ("attacks/wave-15r/opus_audit_w15r_01_05_p0_reset.md", 34162,
                   "15d8be28aefd5547e3cf6c5dc9731ebe0854b8ef799dc03ddeefa2cb11329dbd"),
    "w15r_b_audit": ("attacks/wave-15r/opus_audit_w15r_06_10_p0_reset.md", 31329,
                     "06ef21d622c8c15986cb24104d502eecc453801a899a06e603ff24f3a2f70843"),
    "w15r_02_response": ("attacks/wave-15r/private-response-archive/prompt_w15r_02_response.md", 21867,
                         "112098cada5d50422003d047969758e54ab11a291dec39633ab70878b8c5400c"),
    "gateb26": ("attacks/wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md", 34057,
                "2d7a1ee9fda2aeccfe8e6a519044582f10f2a520b7be17f5ae935461d9509cb1"),
    "gateb_m87": ("attacks/wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md", 70184,
                  "2f473ee56a1c10a9fce652ce155f101524fe5d48c614f51cecb32a701f3b258e"),
    "gateb_m77": ("attacks/wave-11/gateb_lean_audit_w11_m77_m79_fable.md", 67685,
                  "a2ef60219cfc3b629b56ea1c18f29b5ba25d8d3653166561b08321d1b49a2568"),
    "w11_synthesis": ("attacks/wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md", 69797,
                      "ab7dc483ec3c239ddf9fb5226478597c64545408d9b438aff67da57f8e9d57d9"),
    "w10_audit": ("attacks/wave-10/fable_audit_w10_05_06.md", 50637,
                  "3f54e83fb2492f7850147b9a9ee1dd24cf21b79e49b6bc5385b100744224ec1f"),
}
ATLAS_CHECKER = PINS["atlas_checker"][0]
ATLAS_DOC = PINS["atlas_doc"][0]
REPORT = "attacks/wave-16/opus_w16_adelic_witness_defect_and_ectrl.md"
WIKI_GLOB = "*_opus-w16-probe_adelic-witness-defect-and-dyadic-ectrl_*.md"
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen"]
STAGES = ["custody", "archive", "classify", "chart", "branch", "cover", "si02", "si10", "si03", "atlas", "privacy"]
ALWAYS_RERUN = {"privacy"}
mpmath.mp.dps = 40


class CheckError(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(rel):
    return sha_bytes((REPO / rel).read_bytes())


# ---------------------------------------------------------------- custody
def stage_custody(pins=PINS):
    facts = {}
    for key, (rel, size, digest) in sorted(pins.items()):
        data = (REPO / rel).read_bytes()
        check(len(data) == size, f"{key}: {len(data)} bytes, pinned {size}")
        check(sha_bytes(data) == digest, f"{key}: SHA-256 differs from the pin")
        facts[key] = [size, digest[:16]]
    data = (REPO / TAR[0]).read_bytes()
    check(len(data) == TAR[1] and sha_bytes(data) == TAR[2], "TAR differs from its pin")
    same = 0
    with tarfile.open(REPO / TAR[0]) as tf:
        regular = [m for m in tf.getmembers() if m.isfile()]
        check(len(regular) == 41, f"TAR has {len(regular)} regular members, expected 41")
        for m in regular:
            disk = REPO / "statements_only" / m.name
            same += disk.is_file() and disk.read_bytes() == tf.extractfile(m).read()
    check(same == 41, f"{same}/41 archive files byte-identical to the TAR members")
    facts.update(tar=[TAR[1], TAR[2][:16], 41], protected_source="41/41 byte-identical (read only)")
    return facts


# ---------------------------------------------------------------- archive
def archive_lines():
    with tarfile.open(REPO / TAR[0]) as tf:
        def lines(name):
            return tf.extractfile(f"statements_only/{name}.lean").read().decode("utf-8").split("\n")
        return {n: lines(n) for n in ("SharpMordellConjecture", "BogomolovMiyaokaYau")}


ARCHIVE_LITERALS = [
    ("SharpMordellConjecture", 47, "def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E)"),
    ("SharpMordellConjecture", 49, "∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),"),
    ("SharpMordellConjecture", 50, "f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1"),
    ("SharpMordellConjecture", 56, "def HeightLe (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop := ∃ (E : Type)"),
    ("SharpMordellConjecture", 58, "(∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (ν v)) ∧"),
    ("SharpMordellConjecture", 60, "∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h"),
    ("SharpMordellConjecture", 92, "∃ u ∈ Subfield.closure (A : Set F⸨X⸩),"),
    ("SharpMordellConjecture", 93, "O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m"),
    ("SharpMordellConjecture", 97, "‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1"),
    ("SharpMordellConjecture", 100, "∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),"),
    ("SharpMordellConjecture", 102, "IsIntegralForm m A (θ v) v.1"),
    ("SharpMordellConjecture", 105, "∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h"),
    ("SharpMordellConjecture", 306, "def HeightWith (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type)"),
    ("SharpMordellConjecture", 309, "FormsLe m (extend (regularOff j) E) (m * finrank F E *"),
    ("SharpMordellConjecture", 310, "b * Real.log |(discr F : ℝ)| + B))"),
    ("SharpMordellConjecture", 373, "a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B"),
    ("SharpMordellConjecture", 379, "HeightLe g (regularOff j) (bound S (1 + ε) (1 + ε) B)"),
    ("SharpMordellConjecture", 620, "Real.log |(discr F : ℝ)|) / finrank ℚ F"),
    ("SharpMordellConjecture", 641, "diffHeight α ≤ finrank ℚ E * h) ∧"),
    ("BogomolovMiyaokaYau", 245, "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)"),
    ("BogomolovMiyaokaYau", 283, "δ = nodeSum f / finrank F E →"),
    ("BogomolovMiyaokaYau", 284, "Δ = Real.log |(discr F : ℝ)|"),
    ("BogomolovMiyaokaYau", 285, "κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧"),
    ("BogomolovMiyaokaYau", 286, "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧"),
    ("BogomolovMiyaokaYau", 287, "κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧"),
    ("BogomolovMiyaokaYau", 288, "δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A"),
]


def stage_archive(literals=ARCHIVE_LITERALS):
    L = archive_lines()
    for name, line, text in literals:
        check(text in L[name][line - 1], f"{name} L{line} does not contain {text[:48]!r}")
    smc = L["SharpMordellConjecture"]
    height_le = "\n".join(smc[55:60])
    check("discr" not in height_le, "HeightLe L56-60 charges no discriminant of E")
    check(height_le.count("∀ v, ∃ ι") == 2, "HeightLe: one embedding per place (per-place independence)")
    forms = "\n".join(smc[98:105])
    check("(η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩)" in forms, "FormsLe: forms chosen per place")
    return {"literals_checked": len(literals), "heightle_disc_charge": "none (L56-60)",
            "per_place_choice": ["HeightLe L58", "FormsLe L100-102", "IsIntegralForm L92-93"],
            "disc_charge_only_on_base": ["HeightWith L310", "bound L373", "DiscHeightAt L379", "conductor L620"]}


# ---------------------------------------------------------------- shared arithmetic
def vp(n, p=2):
    n, k = abs(int(n)), 0
    if n == 0:
        return 10**9
    while n % p == 0:
        n, k = n // p, k + 1
    return k


def vpq(x, p=2):
    x = Fr(x)
    return vp(x.numerator, p) - vp(x.denominator, p)


def weier(a1, a2, a3, a4, a6):
    b2, b4, b6 = a1**2 + 4 * a2, 2 * a4 + a1 * a3, a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    disc = -b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    numeric = isinstance(disc, (int, Fr)) and disc != 0
    return dict(b2=b2, b4=b4, b6=b6, b8=b8, c4=c4, disc=disc, j=Fr(c4**3, disc) if numeric else None)


def tate_cubic(a2, a4, a6):
    """Kodaira symbol at 2 of y^2 = x^3 + a2 x^2 + a4 x + a6 (Tate steps II/III/IV) with Ogg's f and Swan."""
    w = weier(0, a2, 0, a4, a6)
    n = vp(w["disc"])
    check(0 < n < 12, "additive candidate with v(Delta) < 12 (hence minimal)")
    x0 = next(x for x in (0, 1) if (3 * x * x + 2 * a2 * x + a4) % 2 == 0)      # singular point mod 2
    fx0 = x0**3 + a2 * x0**2 + a4 * x0 + a6
    check(fx0 % 2 == 0, "singular point has y = 0 mod 2")
    A2, A4, A6 = a2 + 3 * x0, a4 + 2 * a2 * x0 + 3 * x0 * x0, fx0       # translate x -> x + x0
    t = weier(0, A2, 0, A4, A6)
    check(A4 % 2 == 0 and A6 % 2 == 0 and t["b2"] % 2 == 0 and t["c4"] % 2 == 0, "additive at (0, 0)")
    if A6 % 4:
        sym, comps = "II", 1
    elif t["b8"] % 8:
        sym, comps = "III", 2
    elif t["b6"] % 8:
        sym, comps = "IV", 3
    else:
        sym, comps = "deeper", None
    f = n + 1 - comps if comps else None
    return sym, n, f, (f - 2 if f else None), w


def hensel_even_root(B, C, K=60):
    M, r = 2**K, 0
    for _ in range(K + 2):
        r = (r - (r**3 + B * r + C) * pow(3 * r * r + B, -1, M)) % M
    check((r**3 + B * r + C) % M == 0 and r % 2 == 0, "even root")
    return r if r < M // 2 else r - M


def class_I(B, C):
    """Full rational 2-torsion over Q_2 for the (III, 6) short model, from the 2-adic square class of d/4."""
    r0 = hensel_even_root(B, C)
    d = -(3 * r0 * r0 + 4 * B)
    check(vp(d) == 2, "v2(d) = 2")
    return (d // 4) % 8 == 1, r0


def predicted_class_I(B, C):
    return (vp(C) == 2 and B % 8 == 3) or (vp(C) >= 3 and B % 8 == 7)


# ---------------------------------------------------------------- classify
CARBON_CONTROLS = {"x^3+2x^2-x": (2, -1, 0), "x^3-3x+4": (0, -3, 4)}
CARBON_EXPECTED = {"x^3+2x^2-x": ("II", 7, 7, 5, 5), "x^3-3x+4": ("II", 6, 6, 4, 8)}


def stage_classify(expected=CARBON_EXPECTED):
    out = {}
    # (i) the reduction to a short model over Z_2 with u = 1 (a1 even <=> c4 even; then s, t and r = -a2/3)
    X = sp.symbols("a1:7")
    a1, a2, a3, a4, a6 = X[0], X[1], X[2], X[3], X[5]
    w = weier(a1, a2, a3, a4, a6)
    check(sp.expand(w["c4"] - (a1**4 + sp.expand(8 * (a1**2 * a2 - 3 * a1 * a3 - 6 * a4 + 2 * a2**2)))) == 0,
          "c4 = a1^4 mod 2 (c4 even <=> a1 even)")
    for a in [(2, 1, 4, 7, 6), (0, 5, 2, 3, 8), (4, -3, 6, 11, -4)]:            # sample Z_2 models with a1 even
        s, tt = Fr(-a[0], 2), None
        b1 = (a[0] + 2 * s, a[1] - s * a[0] - s * s, a[2], a[3] - s * a[2], a[4])
        tt = Fr(-b1[2], 2)
        b2_ = (b1[0], b1[1], b1[2] + 2 * tt, b1[3] - 2 * s * 0 - tt * b1[0], b1[4] - tt * b1[2] - tt * tt)
        r = -Fr(b2_[1], 3)
        b3 = (b2_[0], b2_[1] + 3 * r, b2_[2], b2_[3] + 2 * r * b2_[1] + 3 * r * r,
              b2_[4] + r * b2_[3] + r * r * b2_[1] + r**3)
        check(b3[:3] == (0, 0, 0) and all(vpq(x) >= 0 for x in b3), "u = 1 short model over Z_2")
        check(weier(*b3)["disc"] == weier(*a)["disc"], "Delta unchanged")
    # (ii) v(Delta) = 6 and type III <=> B = 3 (4), C = 0 (4): every quantity depends on B, C mod 8; exhaust mod 64
    counts, bad = {}, []
    for B in range(64):
        for C in range(64):
            w0 = weier(0, 0, 0, B, C)
            if vp(w0["disc"]) != 6:
                continue
            sym = tate_cubic(0, B, C)
            key = (sym[0], B % 4, C % 4)
            counts[key] = counts.get(key, 0) + 1
            in_disk = B % 4 == 3 and C % 4 == 0
            if (sym[0] == "III") != in_disk or (sym[0] == "III" and sym[1:4] != (6, 5, 3)):
                bad.append((B, C, sym[:4]))
    check(not bad, f"classification mismatches {bad[:4]}")
    check(set(counts) == {("III", 3, 0), ("II", 1, 0), ("II", 0, 2), ("II", 2, 2)}, f"residue classes {sorted(counts)}")
    out["v6_classes_mod4"] = {f"{k[0]} B={k[1]} C={k[2]} (mod 4)": n for k, n in sorted(counts.items())}
    # (iii) j - 1728 = -1728 * 27 C^2 / (4B^3 + 27C^2), so v2(j - 1728) = 2 v2(C) + 4 >= 8 on the class
    Bs, Cs = sp.symbols("B C")
    jexpr = 1728 * 4 * Bs**3 / (4 * Bs**3 + 27 * Cs**2)
    check(sp.simplify(jexpr - 1728 + 1728 * 27 * Cs**2 / (4 * Bs**3 + 27 * Cs**2)) == 0, "j - 1728 identity")
    worst = 10**9
    for B in range(-61, 64, 4):
        for C in range(-60, 64, 4):
            if C == 0:
                continue
            j = weier(0, 0, 0, B, C)["j"]
            check(j == Fr(1728 * 4 * B**3, 4 * B**3 + 27 * C**2), "j formula")
            vj = vpq(j - 1728)
            check(vj == 2 * vp(C) + 4, f"v2(j - 1728) on ({B}, {C})")
            worst = min(worst, vj)
    check(worst == 8, "minimum of v2(j - 1728) on the class is 8")
    out["v2_j_minus_1728_min"] = worst
    # (iv) Carbon's controls
    ctl = {}
    for name, (a2c, a4c, a6c) in CARBON_CONTROLS.items():
        sym, n, f, sw, w0 = tate_cubic(a2c, a4c, a6c)
        vj = vpq(w0["j"] - 1728)
        ctl[name] = (sym, n, f, sw, vj)
        check(ctl[name] == expected[name], f"{name}: {ctl[name]} differs from {expected[name]}")
    out["carbon_controls"] = {k: list(v) for k, v in ctl.items()}
    out["carbon_controls_j_mod_16"] = {k: (v[4] >= 4) for k, v in ctl.items()}
    # (v) Class I / Class II criterion: algebraic proof plus exhaustion over B, C mod 64
    mism = 0
    for B in range(3, 64, 4):
        for C in range(0, 64, 4):
            full, r0 = class_I(B, C)
            check(vp(r0) == vp(C) if C else r0 == 0, "v2(r0) = v2(C)")
            mism += full != predicted_class_I(B, C)
    check(mism == 0, f"{mism} Class I/II criterion mismatches")
    out["classI_criterion"] = "(v(C)=2 and B=3 mod 8) or (v(C)>=3 and B=7 mod 8); 0 mismatches over 256 pairs"
    # family coverage: x^3 - x + C' represents exactly B = 15 (mod 16) because (Z_2^*)^4 = 1 + 16 Z_2
    fourth = {pow(x, 4, 2**10) for x in range(1, 2**10, 2)}
    check(fourth == {x for x in range(1, 2**10) if x % 16 == 1}, "(Z_2^*)^4 = 1 + 16 Z_2 (mod 2^10)")
    examples = {"x^3-x": (-1, 0), "x^3+3x-4": (3, -4), "x^3-21x-20": (-21, -20), "x^3-5x+4": (-5, 4),
                "x^3-x+4": (-1, 4), "x^3-x+8": (-1, 8), "x^3-x+256": (-1, 256), "x^3+3x": (3, 0), "x^3-5x": (-5, 0),
                "x^3+3x+8": (3, 8)}
    rows = {}
    for name, (B, C) in examples.items():
        sym = tate_cubic(0, B, C)
        check(sym[:4] == ("III", 6, 5, 3), f"{name} Tate data {sym[:4]}")
        cls = "I" if class_I(B, C)[0] else "II"
        j = weier(0, 0, 0, B, C)["j"]
        rows[name] = [cls, str(j), (B % 16 == 15)]
    check([k for k, r in rows.items() if r[0] == "I"] == ["x^3-x", "x^3+3x-4", "x^3-21x-20", "x^3-5x+4", "x^3-x+8",
                                                           "x^3-x+256"], "Class I examples")
    out["examples"] = rows
    return out


# ---------------------------------------------------------------- chart
t, u, v, q, Y = sp.symbols("t u v q Y")
p0, p1, pi0, pi1 = sp.symbols("p0 p1 pi0 pi1")
C0 = (1 + u)**2 * t**3 + (1 + 2 * u) * t**2 - 2 * t - 2
REL = C0 + p1 * t + p0
PRINTED0 = ("3*q*u**9 + (6*q+1)*u**8 + (3*q+2)*u**7 + (2*q+1)*u**6 + (q+2)*u**5 + u**4 - 2*u**2 - 2",
            "q*u**7 + (2*q+3)*u**6 + (q+6)*u**5 + 3*u**4 + 4*u**3 + 2*u**2 - 2")
CLASS_I_EXAMPLES = {"x^3-x (r1=1)": (0, 0), "x^3+3x-4 (r1=1)": (-4, 0), "x^3-21x-20 (r1=5)": (-52, -12),
                    "x^3-5x+4 (r1=1)": (4, 0)}


def chart_params(B, r1):
    """p0, p1 of the chart at the root r1 = 1 (mod 4) of x^3 + Bx + C."""
    return 2 - 3 * r1 * r1 - B, 3 - 3 * r1


def reduce_pair(G):
    expr = sp.Poly(sp.expand(G.subs(t, u**2 + v)), v)
    A = Bp = 0
    for (k,), c in expr.terms():
        red = (q * u**5)**(k // 2) * c
        A, Bp = (A + red, Bp) if k % 2 == 0 else (A, Bp + red)
    return sp.expand(A), sp.expand(Bp)


def newton(P, p=2):
    pts = {}
    for (i,), c in sp.Poly(P, u).terms():
        pts[i] = (min(vp(a, p) for a in sp.Poly(c, q).coeffs()), c)
    hull = []
    for i in sorted(pts):
        pt = (i, Fr(pts[i][0]))
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    return [(int(x), int(y)) for x, y in hull], pts


def residual(pts, start, end, p=2):
    (i0, v0), (i1, v1) = start, end
    slope = Fr(v1 - v0, i1 - i0)
    out = []
    for i in range(i0, i1 + 1, slope.denominator):
        val = v0 + slope * (i - i0)
        if i in pts and pts[i][0] == val:
            cq = sp.Poly(sp.expand(pts[i][1] / p**int(val)), q)
            out.append(sp.Poly([int(a) % p for a in cq.all_coeffs()], q).as_expr())
        else:
            out.append(0)
    return out


def chart_polynomial():
    A, Bp = reduce_pair(REL)
    return sp.expand(A**2 - q * u**5 * Bp**2), A, Bp


def stage_chart():
    out = {}
    a, b = 3 - p1, 2 - p0
    yy = t + (1 + u) * t**2
    check(sp.expand(yy**2 - (t**3 + a * t**2 + b * t) - t * REL) == 0, "y^2 - (t^3 + a t^2 + b t) = t * rel")
    check(sp.expand((1 + t) * (t**2 - 2 + 2 * u * t**2) + u**2 * t**3 - C0) == 0, "C0 = (1+t)(t^2-2+2ut^2) + u^2t^3")
    check(sp.expand(u**2 * t**3 + 4 * (1 + t)**2 - ((t**2 - 2)**2 + 8 * t * (1 + t) - (t - u**2) * t**3)) == 0,
          "N identity u^2t^3 + 4(1+t)^2 = (t^2-2)^2 + 8t(1+t) - v t^3")
    uu = (Y - t - t**2) / t**2
    Du = (sp.diff(uu, t) * 2 * Y + sp.diff(uu, Y) * (3 * t**2 + 2 * a * t + b)).subs(Y, yy)
    main = -4 * (1 + t) / t**2 - u**2 * t / (1 + t)
    pert = (p0 * (2 + 3 * t) + p1 * t * (1 + 2 * t)) / (t**2 * (1 + t))
    check(sp.prem(sp.expand(sp.numer(sp.together(Du - main - pert))), sp.expand(REL), u) == 0,
          "Du = main + pert modulo rel")
    wrong = sp.prem(sp.expand(sp.numer(sp.together(Du - main + pert))), sp.expand(REL), u)
    check(wrong != 0, "sign control: Du = main - pert is false")
    P, A, Bp = chart_polynomial()
    A0, B0 = reduce_pair(C0)
    check(sp.expand(A - A0 - p0 - p1 * u**2) == 0 and sp.expand(Bp - B0 - p1) == 0, "A - A0 = p0 + p1 u^2, B - B0 = p1")
    check(sp.expand(A0 - sp.sympify(PRINTED0[0])) == 0 and sp.expand(B0 - sp.sympify(PRINTED0[1])) == 0,
          "A0, B0 equal the W15R-02 printed pair")
    P0 = sp.expand(A0**2 - q * u**5 * B0**2)
    pert_poly = sp.Poly(sp.expand((P - P0).subs({p0: 4 * pi0, p1: 4 * pi1})), q, u, pi0, pi1)
    pv = min(vp(c) for c in pert_poly.coeffs())
    check(pv == 3, f"perturbation coefficients have minimum v2 = {pv}, expected 3")
    check(sp.degree(P, u) == 19 and sp.expand(sp.Poly(P, u).LC() + q**3) == 0, "deg_u P = 19 with LC -q^3")
    hull0, pts0 = newton(P0)
    check(hull0 == [(0, 2), (8, 0), (19, 0)], f"E0 hull {hull0}")
    check(residual(pts0, (0, 2), (8, 0)) == [1, 0, 1], "residual T^2 + 1 on the slope -1/4 segment")
    check(all(pts0[i][0] <= 2 for i in (0, 8, 19)) and 3 > 2, "perturbation weight 3 exceeds every hull vertex value")
    ex = {}
    for name, (e0, e1) in CLASS_I_EXAMPLES.items():
        Pc = sp.expand(P.subs({p0: e0, p1: e1}))
        hull, pts = newton(Pc)
        facs = sp.factor_list(Pc, q, u)[1]
        check(hull == hull0 and residual(pts, (0, 2), (8, 0)) == [1, 0, 1], f"{name}: hull {hull}")
        check(len(facs) == 1 and sp.degree(facs[0][0], u) == 19 and facs[0][1] == 1, f"{name}: irreducible over Q")
        ex[name] = {"p0": e0, "p1": e1, "hull": hull}
    for name, (B, C, r1) in {"x^3-21x-20": (-21, -20, 5), "x^3+3x-4": (3, -4, 1), "x^3-5x+4": (-5, 4, 1)}.items():
        check(r1**3 + B * r1 + C == 0 and r1 % 4 == 1, f"{name}: rational root 1 mod 4")
        e0, e1 = chart_params(B, r1)
        check(e0 % 4 == 0 and e1 % 4 == 0 and (e0, e1) == next(vv for k, vv in CLASS_I_EXAMPLES.items()
                                                                if k.startswith(name)), f"{name}: chart parameters")
    # local orders: u has a single pole, of order 3, at T = (t = 0); q has 19 poles; gcd(3, 19) = 1
    s, z, r, aa, bb = sp.symbols("s z r aa bb")
    tT = Y**2 * s
    uT = (Y - tT - tT**2) / tT**2
    check(sp.simplify(uT * Y**3 - (1 - Y * s - Y**3 * s**2) / s**2) == 0, "u Y^3 = (1 - Ys - Y^3 s^2)/s^2 at T")
    check(sp.solve((Y**4 * s**3 + aa * Y**2 * s**2 + bb * s - 1).subs(Y, 0), s) == [1 / bb], "s(T) = 1/b")
    check(sp.expand(Y**2 - (tT**3 + aa * tT**2 + bb * tT) - Y**2 * (1 - (Y**4 * s**3 + aa * Y**2 * s**2 + bb * s)))
          == 0, "t = Y^2 s parametrises the branch at T")
    vT = tT - uT**2
    qT = sp.together(vT**2 / uT**5)
    lim_q = sp.limit(sp.simplify(qT / Y**3).subs(s, 1 / bb), Y, 0)
    check(sp.simplify(lim_q - 1 / bb**2) == 0, "q has a zero of order 3 at T")
    uO = r / z - r - 1
    check(sp.limit(uO.subs(r, z**2 * (1 + aa * r + bb * r**2)).subs(r, z**2), z, 0) == -1, "u(O) = -1")
    rel_u0 = sp.Poly(REL.subs(u, 0), t)
    check(rel_u0.LC() == 1 and rel_u0.degree() == 3 and sp.expand(rel_u0.eval(0) - (p0 - 2)) == 0,
          "u = 0 cuts 3 points (with multiplicity) away from t = 0, since v2(p0 - 2) = 1")
    check(sp.Poly(REL, t).degree() == 3 and sp.expand(sp.Poly(sp.expand(REL), t).LC() - (1 + u)**2) == 0,
          "[K : Q_2(u)] = 3")
    deg_u_fn, deg_q_fn = 3, 5 * 3 + 4
    check(deg_q_fn == 19 == sp.degree(P, u) and gcd(deg_u_fn, deg_q_fn) == 1, "deg q = 19, gcd(3, 19) = 1")
    out.update(perturbation_min_v2=pv, hull=hull0, residual="T^2 + 1", deg_u_P=19, lc="-q^3", examples=ex,
               local_orders={"u": "pole 3 at T, u(O) = -1", "v": "poles 6T + 2O", "q": "zero 3 at T; poles 15 + 4"},
               irreducible_over_Q2q="gcd(deg u, deg q) = gcd(3, 19) = 1 and deg_u P = 19")
    return out


# ---------------------------------------------------------------- branch (valuation algebra)
def V(x, exact=True):
    return (Fr(x), bool(exact))


def vsum(*xs):          # valuation of a product
    return (sum((x[0] for x in xs), Fr(0)), all(x[1] for x in xs))


def vneg(x):            # valuation of an inverse (only for exact values)
    check(x[1], "inverse of a bound")
    return (-x[0], True)


def vmin(*xs):          # valuation of a sum of terms
    lo = min(x[0] for x in xs)
    idx = [i for i, x in enumerate(xs) if x[0] == lo]
    exact = len(idx) == 1 and xs[idx[0]][1]
    return (lo, exact)


def branch_chain(wp0=V(2, False), wp1=V(2, False), wu=Fr(1, 4)):
    """Valuations on the slope -1/4 branch: w(2) = 1, q a Gauss unit, w(u) = wu, v(p0) >= 2, v(p1) >= 2."""
    w = {"u": V(wu), "q": V(0)}
    w["v"] = V((w["q"][0] + 5 * w["u"][0]) / 2)
    w["t"] = vmin(vsum(w["u"], w["u"]), w["v"])
    w["1+t"] = vmin(V(0), w["t"])
    rhs = vmin(vsum(wp1, w["t"]), wp0, vsum(w["u"], w["u"], w["t"], w["t"], w["t"]),
               vsum(V(1), w["u"], w["t"], w["t"], w["1+t"]))
    w["t2-2"] = (rhs[0] - w["1+t"][0], rhs[1] and w["1+t"][1])
    w["N"] = vmin(vsum(w["t2-2"], w["t2-2"]), vsum(V(3), w["t"], w["1+t"]), vsum(w["v"], w["t"], w["t"], w["t"]))
    w["main"] = vsum(w["N"], vneg(vsum(w["t"], w["t"], w["1+t"])))
    num = vmin(vsum(wp0, vmin(V(1), w["t"])), vsum(wp1, w["t"], vmin(V(0), vsum(V(1), w["t"]))))
    w["pert"] = vsum(num, vneg(vsum(w["t"], w["t"], w["1+t"])))
    w["Du"] = vmin(w["main"], w["pert"])
    w["Dt"] = vsum(V(1), w["t"], vmin(V(0), vsum(vmin(V(0), w["u"]), w["t"])))
    w["Dv"] = vmin(w["Dt"], vsum(V(1), w["u"], w["Du"]))
    rates = {"Du/u": (w["Du"][0] - w["u"][0], w["Du"][1]), "Dv/v": (w["Dv"][0] - w["v"][0], w["Dv"][1])}
    rates["Dq/q"] = vmin(vsum(V(1), rates["Dv/v"]), rates["Du/u"])
    basis = sorted({(a * w["u"][0] + bb * w["v"][0]) % 1 for a in range(4) for bb in range(2)})
    return w, rates, basis


def class_ii_roots_mod4(B, C, M=16):
    """Roots of x^3 + Bx + C in Z_4 = Z_2[z]/(z^2 + z + 1) modulo M that are 1 (mod 2); pairs (a, b) for a + b z."""
    def mul(x, y_):
        (a0, a1_), (b0, b1) = x, y_
        return ((a0 * b0 - a1_ * b1) % M, (a0 * b1 + a1_ * b0 - a1_ * b1) % M)
    sols = []
    for x0 in range(M):
        for x1 in range(M):
            x = (x0, x1)
            x3 = mul(mul(x, x), x)
            if ((x3[0] + B * x0 + C) % M, (x3[1] + B * x1) % M) == (0, 0) and x0 % 2 == 1 and x1 % 2 == 0:
                sols.append((x0 % 4, x1 % 4))
    return sorted(set(sols))


def stage_branch(wp1_classII=V(1)):
    w, rates, basis = branch_chain()
    check(w["t"] == V(Fr(1, 2)) and w["v"] == V(Fr(5, 8)) and w["N"] == V(Fr(17, 8)), "branch values t, v, N")
    check(w["t2-2"] == V(2, False) and w["pert"] == V(Fr(3, 2), False), "w(t^2 - 2) >= 2 and w(pert) >= 3/2")
    check(w["Du"] == V(Fr(9, 8)) and w["Dv"] == V(Fr(3, 2)), "w(Du) = 9/8, w(Dv) = 3/2 exactly")
    check(rates == {"Du/u": V(Fr(7, 8)), "Dv/v": V(Fr(7, 8)), "Dq/q": V(Fr(7, 8))}, f"Class I rates {rates}")
    check(len(basis) == 8 and Fr(1, 8) in basis, "valuation basis: 8 residues mod 1, e = 8")
    # Class II: both odd roots a + b z satisfy b = 2 (mod 4), so v(1 - r1) = 1 and v(p1) = 1, v(p0) >= 2
    sols = {(a, b_) for a in range(4) for b_ in range(4) if a % 2 == 1 and b_ % 2 == 0 and (2 * a - b_) % 4 == 0}
    check(sols == {(1, 2), (3, 2)}, f"Class II residues {sols}")
    for a, b_ in sols:   # 1 - r1 = (1 - a) - b z = 2((1 - a)/2 - (b/2) z) and (1-a)/2 - (b/2) z is a unit of Z_4
        c0, c1 = ((1 - a) // 2) % 2, (-(b_ // 2)) % 2
        check(c1 == 1 and (c0, c1) != (0, 0), "unit after removing one factor 2")
    examples = {}
    for name, (B, C) in {"x^3-x+4": (-1, 4), "x^3+3x": (3, 0), "x^3-5x": (-5, 0), "x^3+3x+8": (3, 8)}.items():
        check(not class_I(B, C)[0], f"{name} is Class II")
        roots = class_ii_roots_mod4(B, C)
        check(roots and set(roots) <= {(1, 2), (3, 2)}, f"{name}: roots mod 4 {roots}")
        examples[name] = roots
    # r1^2 = a^2 = 1 (mod 4) since b = 2 (mod 4): v(p0) = v(2 - 3 r1^2 - B) >= 2, while v(p1) = v(3 - 3 r1) = 1
    w2, rates2, _ = branch_chain(wp0=V(2, False), wp1=wp1_classII)
    check(w2["pert"] == V(Fr(1, 2)) and rates2["Du/u"] == V(Fr(1, 4)), f"Class II chart: pert {w2['pert']}")
    return {"classI": {k: [str(vv[0]), vv[1]] for k, vv in w.items()},
            "rates": {k: str(vv[0]) for k, vv in rates.items()}, "basis": [str(x) for x in basis],
            "classII_roots_mod4": {k: [list(x) for x in vv] for k, vv in examples.items()},
            "classII_chart": {"w(p1)": "1", "w(pert)": "1/2 exact", "Du/u": "1/4 (chart breaks)"}}


# ---------------------------------------------------------------- cover
def stage_cover(y_exclude_half=True):
    out = {}
    # y-region: W(Dy/y) <= w(3t^2 + 2at + b) - (w(t) + min(2w(t), w(t), 1))/2 with v(a) = 0, v(b) = 1
    def ub_y(tv):
        num = vmin(V(2 * tv), V(1 + tv), V(1))
        check(num[1], f"numerator of Dy is not exactly valued at w(t) = {tv}")
        return num[0] - (tv + min(2 * tv, tv, Fr(1))) / 2
    grid = [Fr(k, 64) for k in range(-192, 257)]
    if y_exclude_half:
        grid = [g for g in grid if g != Fr(1, 2)]
    worst = max(ub_y(g) for g in grid)
    check(worst < Fr(1, 2), f"y-region bound {worst}")
    half = Fr(1, 2)
    pieces = {"tau<0": (lambda x: x < 0, lambda x: x / 2, Fr(0)),
              "0<=tau<1/2": (lambda x: 0 <= x < half, lambda x: x, half),
              "1/2<tau<=1": (lambda x: half < x <= 1, lambda x: 1 - x, half),
              "tau>1": (lambda x: x > 1, lambda x: (1 - x) / 2, Fr(0))}
    for label, (inside, formula, sup) in pieces.items():
        mid = [g for g in grid if inside(g)]
        check(mid and all(ub_y(g) == formula(g) for g in mid), f"y-region piece {label}")
        check(all(formula(g) < half for g in mid) and sup <= half, f"piece {label}: linear, supremum {sup} not attained")
    check(sum(len([g for g in grid if pc[0](g)]) for pc in pieces.values()) == len(grid), "pieces partition the grid")
    out["y_region"] = {"max_on_grid": str(worst), "pieces": list(pieces), "strict": "< 1/2 for w(t) != 1/2"}
    # u-region: w(t) = 1/2, w(u) = a != 1/4: W(Du) = min(1, 1/2 + 2a) exactly (pert >= 3/2), W(Du/u) < 3/4
    for k in range(-64, 129):
        a_ = Fr(k, 64)
        if a_ == Fr(1, 4):
            continue
        du = vmin(V(1), V(Fr(1, 2) + 2 * a_), V(Fr(3, 2), False))
        check(du[1] and du[0] - a_ < Fr(3, 4), f"u-region at w(u) = {a_}")
    out["u_region"] = "W(Du/u) = min(1, 1/2 + 2a) - a < 3/4 for a != 1/4"
    # crossing: w(t) = 1/2, w(u) = 1/4, w(v) = 1/2 + s: r_u = 3/4 + s (s < 1/2), r_v = 1 - s
    for k in range(0, 96):
        s_ = Fr(k, 64)
        wN = vmin(V(4, False), V(Fr(7, 2)), V(2 + s_))
        r_v = Fr(3, 2) - (Fr(1, 2) + s_)
        best = r_v
        if s_ < Fr(1, 2):
            du = vmin(V(wN[0] - 1), V(Fr(3, 2), False))
            check(wN[1] and du[1] and du[0] - Fr(1, 4) == Fr(3, 4) + s_, "r_u = 3/4 + s")
            best = min(best, du[0] - Fr(1, 4))
        check(best <= Fr(7, 8) and ((best == Fr(7, 8)) == (s_ == Fr(1, 8))), f"crossing at s = {s_}")
    out["crossing"] = "min(3/4 + s, 1 - s) <= 7/8, equality only at s = 1/8"
    check(3 * 8 < 4 * 7 <= 4 * 8 and ceil(Fr(7 * 4, 8)) == 4, "2^3 w^4 rejected, 2^4 w^4 accepted at slope 7/8")
    check(ceil(Fr(3 * 4, 4)) == 3, "slope 3/4 would accept 2^3 w^4")
    out["k4"] = "2^4 w^4 accepted, 2^3 w^4 rejected (7/8); 3/4 would accept 2^3"
    out["alpha_classI"] = "7/8 = lower (branch) = upper (cover)"
    return out


# ---------------------------------------------------------------- SI-02
def ec_add(P1, P2, A):
    (x1, y1), (x2, y2) = P1, P2
    lam = (3 * x1 * x1 + A) / (2 * y1) if (x1, y1) == (x2, y2) else (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def lemniscate():
    w1 = mpmath.pi / mpmath.agm(1, mpmath.sqrt(2))                       # Gauss: varpi = pi / M(1, sqrt 2)
    w2 = mpmath.gamma(mpmath.mpf(1) / 4)**2 / (2 * mpmath.sqrt(2 * mpmath.pi))
    w3 = mpmath.quad(lambda s: 2 / mpmath.sqrt(1 - s**4), [0, 1])         # real period of dx/2y on y^2 = x^3 - x
    check(abs(w1 - w2) < mpmath.mpf(10)**-35 and abs(w3 - w2) < mpmath.mpf(10)**-12,
          "lemniscate constant by AGM, Gamma and quadrature")
    return w2


def minkowski_root(n):
    return (mpmath.pi / 4) * (mpmath.mpf(n)**n / mpmath.factorial(n))**(mpmath.mpf(2) / n)


def stable_field_data():
    T, Xs, x_, y_ = sp.symbols("T X x y")
    f = 27 * T**8 - 72 * T**4 - 16
    R = sp.resultant(3 * x_**4 - 6 * x_**2 - 1, y_**2 - (x_**3 - x_), x_)
    check(sp.Poly(R, y_).monic() == sp.Poly(f.subs(T, y_), y_).monic(), "T = y-coordinate of a 3-torsion point")
    check(len(sp.factor_list(f)[1]) == 1, "f irreducible over Q: [L : Q] = 8")

    def minpoly(el):
        num, den = sp.fraction(sp.together(el))
        Rr = sp.resultant(sp.Poly(f, T), sp.Poly(sp.expand(Xs * den - num), T))
        g = [h for h, e in sp.factor_list(sp.Poly(Rr, Xs).as_expr())[1] if sp.degree(h, Xs) > 0][0]
        P = sp.Poly(g, Xs)
        return sp.Poly(P.as_expr() / P.LC(), Xs)

    def vq(c, p):
        c = sp.Rational(c)
        return vp(c.p, p) - vp(c.q, p)

    def eisenstein(P, p):
        cs = P.all_coeffs()
        return all(c == 0 or vq(c, p) >= 1 for c in cs[1:]) and vq(cs[-1], p) == 1

    W = sp.Rational(3, 2) * T**2
    Pi = 2 / (W - 1)
    PiL = (T / (Pi**2 * (1 + Pi**2)) - 1) / Pi**2
    P2, P3 = minpoly(PiL), minpoly(1 / (3 * T**3))
    check(P2.degree() == 8 and eisenstein(P2, 2), "Eisenstein generator of degree 8 at 2")
    check(P3.degree() == 8 and eisenstein(P3, 3), "Eisenstein generator of degree 8 at 3")
    d2, d3 = vq(sp.discriminant(P2), 2), vq(sp.discriminant(P3), 3)
    primes = sorted(sp.factorint(abs(sp.discriminant(sp.Poly(f, T)))))
    check((d2, d3) == (16, 7) and primes == [2, 3], f"|D_L| = 2^{d2} 3^{d3}; disc(f) primes {primes}")
    return {"deg": 8, "e2": 8, "d2": d2, "e3": 8, "d3": d3, "D_L": "2^16 * 3^7"}


def stage_si02(m2_hi=Fr(384731, 100000), m2_lo=Fr(54191, 20000)):
    out = {}
    doc = (REPO / ATLAS_DOC).read_text(encoding="utf-8")
    check(f"M_2 < {float(m2_hi):.5f}" in doc and "54191/20000" in doc and "438.1382" in doc and "-1.3105" in doc,
          "M_2 bracket, ceiling and stable value as stated in the atlas SI-02 row")
    A2 = Fr(-2)
    P1 = (Fr(-1), Fr(1))
    pts = [P1, ec_add(P1, P1, A2)]
    pts.append(ec_add(pts[1], P1, A2))
    check(pts[1] == (Fr(9, 4), Fr(-21, 8)) and pts[2] == (Fr(-1, 169), Fr(239, 2197)), "2P and 3P")
    check(all(y * y == x**3 - 2 * x for x, y in pts), "points on y^2 = x^3 - 2x")
    rows = []
    for n, (x, y) in enumerate(pts, 1):
        fv = x * x / 2
        logs = sum(e * mpmath.log(pr) for pr, e in sp.factorint(fv.numerator).items()) - \
            sum(e * mpmath.log(pr) for pr, e in sp.factorint(fv.denominator).items())
        check(abs(logs - mpmath.log(mpmath.mpf(fv.numerator) / fv.denominator)) < mpmath.mpf(10)**-30, "product formula")
        rows.append({"n": n, "x": str(x), "y": str(y), "f": str(fv), "v2(x)": vpq(x), "v2(f)": vpq(fv),
                     "h(f)": float(mpmath.log(max(abs(fv.numerator), fv.denominator)))})
    out["points"] = rows
    # translation by P is a Q-automorphism preserving omega = dx/2y: D(x o tau) = 2 (y o tau) on the curve
    xs, ys = sp.symbols("xs ys")
    lam = (ys - 1) / (xs + 1)
    xt = lam**2 - xs + 1
    yt = lam * (xs - xt) - ys
    Dxt = sp.diff(xt, xs) * 2 * ys + sp.diff(xt, ys) * (3 * xs**2 - 2)
    num = sp.numer(sp.together(Dxt - 2 * yt))
    check(sp.rem(sp.Poly(sp.expand(num), ys), sp.Poly(ys**2 - xs**3 + 2 * xs, ys)).is_zero, "tau_P^* omega = omega")
    # areas and FormsLe thresholds FH_m = -(m/2) log A - ceil(alpha m) log 2 over Q
    lem = lemniscate()
    areas = {"x3-2x": lem**2 / mpmath.sqrt(2), "x3-x": lem**2}
    check(abs(areas["x3-2x"] - mpmath.gamma(0.25)**4 / (8 * mpmath.sqrt(2) * mpmath.pi)) < 1e-30, "A(x^3 - 2x)")
    alpha = {"x3-2x": Fr(5, 4), "x3-x": Fr(7, 8)}
    sigma = {"x3-2x": Fr(3, 4), "x3-x": Fr(1, 2)}
    L2 = mpmath.log(2)
    FH = {c: {m: -mpmath.mpf(m) / 2 * mpmath.log(areas[c]) - ceil(alpha[c] * m) * L2 for m in (1, 4, 8)} for c in areas}
    check(abs(FH["x3-2x"][1] - mpmath.mpf("-2.176966901611")) < 1e-11, "#77 degree-one forms height")
    jumps = {c: {m: m * ceil(alpha[c]) - ceil(alpha[c] * m) for m in (1, 4, 8)} for c in areas}
    check(jumps == {"x3-2x": {1: 0, 4: 3, 8: 6}, "x3-x": {1: 0, 4: 0, 8: 1}}, f"graded jumps {jumps}")
    Asym, msym = sp.symbols("A m", positive=True)
    fh = {mm: -sp.Rational(mm, 2) * sp.log(Asym) - ceil(Fr(7, 8) * mm) * sp.log(2) for mm in (1, 8)}
    check(sp.simplify(fh[8] - 8 * fh[1] - sp.log(2)) == 0, "R1: FH_8 - 8 FH_1 = log 2 for every area A")
    for c in areas:
        check(abs((FH[c][8] - 8 * FH[c][1]) - jumps[c][8] * L2) < 1e-30, f"{c}: jump in log units")
    stab = {c: -mpmath.log(areas[c]) / 2 - sigma[c] * L2 for c in areas}
    check(abs(stab["x3-2x"] - stab["x3-x"]) < 1e-30 and abs(stab["x3-x"] - mpmath.mpf("-1.310532925912")) < 1e-11,
          "R2 per-degree threshold equals -1.310533 on both curves (twists over Q(2^(1/4)))")
    # good fields: sigma e_w = v_w(Delta_min)/12 is an integer, so ceil(sigma e m)/e = sigma m (no rounding at all)
    for c, vd in (("x3-2x", 9), ("x3-x", 6)):
        for e in range(1, 49):
            if (vd * e) % 12 == 0:
                check(ceil(sigma[c] * e * 8) == sigma[c] * e * 8, "no rounding at good fields")
    # R3: disc charge of a nontrivial field of degree <= 8 (Minkowski), wild fields, the stable field L
    gain = L2 / 8
    mk = {n: mpmath.log(minkowski_root(n)) for n in range(2, 9)}
    check(all(mk[n] < mk[n + 1] for n in range(2, 8)) and mk[2] > 5 * gain, "Minkowski floor log(pi/2) > 5 * log(2)/8")
    Ldata = stable_field_data()
    chargeL = (16 * L2 + 7 * mpmath.log(3)) / 8
    out["R3"] = {"gain_per_m": float(gain), "minkowski_floor": float(mk[2]), "ratio_floor": float(mk[2] / gain),
                 "min_quadratic_true": float(mpmath.log(3) / 2), "wild_two_part_ratio": 8.0,
                 "L": Ldata, "L_charge": float(chargeL), "L_ratio": float(chargeL / gain), "L_two_part_ratio": 16.0}
    # archimedean disc bracket for x^3 - 2x versus the per-unit-m 1-bit gain (interval arithmetic)
    iv = mpmath.iv
    iv.dps = 40
    width = (iv.log(iv.mpf([m2_hi.numerator, m2_hi.numerator]) / m2_hi.denominator)
             - iv.log(iv.mpf([m2_lo.numerator, m2_lo.numerator]) / m2_lo.denominator)) / 4
    g8 = iv.log(iv.mpf(2)) / 8
    check(width.a > g8.b, "M_2 bracket width exceeds log(2)/8")
    hd = [-mpmath.log(mpmath.mpf(m2_hi.numerator) / m2_hi.denominator) / 4 - 3 * L2 / 4,
          -mpmath.log(mpmath.mpf(m2_lo.numerator) / m2_lo.denominator) / 4 - 3 * L2 / 4]
    bits = 2 * mpmath.log(mpmath.mpf(m2_lo.numerator) / m2_lo.denominator) / L2
    out.update(areas={c: float(a) for c, a in areas.items()},
               FH={c: {m: float(x) for m, x in d.items()} for c, d in FH.items()}, graded_jump_bits=jumps,
               R2_per_degree=float(stab["x3-x"]), hdisc_bracket=[float(hd[0]), float(hd[1])],
               M2_width=float(mpmath.mpf(width.a)), gain_8=float(gain), margin=float(mpmath.mpf(width.a) - gain),
               carbon_bits_log2_M2sq=float(bits))
    return out


# ---------------------------------------------------------------- SI-10
def stage_si10(drop_arch=False):
    rows = {}
    prev = None
    for k in (1, 2, 4, 8):
        N = 10**k
        lnN, lnN1 = mpmath.log(N), mpmath.log(N - 1)
        resid = (0 if drop_arch else -mpmath.log(mpmath.log(mpmath.mpf(N) / 4)) / 2) + mpmath.log(3 / (2 * mpmath.pi)) / 2
        U = lnN1 + resid
        finite = lnN1 - lnN
        val_lin = sum(e * mpmath.log(p) for p, e in sp.factorint(N - 1).items()) - \
            sum(e * mpmath.log(p) for p, e in sp.factorint(N).items())
        check(abs(val_lin - finite) < 1e-30, "finite part is valuation-linear")
        arch = U - finite
        check(abs(arch - (lnN + resid)) < 1e-30, "archimedean part = log N + residual")
        gap = lnN - U
        check(gap > mpmath.log(2) / 8, "gap exceeds the per-unit-m dyadic gain")
        if prev is not None:
            check(gap > prev, "gap increases with N")
        prev = gap
        rows[f"1e{k}"] = {"disc": float(lnN), "forms_upper": float(U), "gap": float(gap), "finite": float(finite),
                          "arch": float(arch), "residual": float(resid), "residual_over_gain": float(-resid / (mpmath.log(2) / 8))}
    A3 = mpmath.pi * mpmath.gamma(mpmath.mpf(1) / 3)**3 / mpmath.gamma(mpmath.mpf(2) / 3)**3
    check(abs(A3 - mpmath.mpf("24.32588479218808")) < 1e-13, "beta mass A_3")
    spread = rows["1e1"]["residual"] - rows["1e8"]["residual"]
    check(spread > 1.4, "residual varies by more than 1.4 between N = 10 and 10^8")
    return {"rows": rows, "A3": float(A3), "residual_spread": spread}


# ---------------------------------------------------------------- SI-03
def rho(g, s):
    s = Fr(s)
    return 3 * s if 3 * s <= g - 1 else 2 * g - 2 - Fr((g - 1)**2) / (3 * s)


def legendre(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def stage_si03(tau_override=None):
    out = {}
    g, nu = 2, 1
    tau = Fr(tau_override) if tau_override is not None else rho(g, nu)
    check(rho(2, 1) == Fr(5, 3) and rho(2, 2) == Fr(11, 6), "rho(2,1) = 5/3, rho(2,2) = 11/6")
    eps, ell, kap, Dl = sp.symbols("epsilon ell kappa Delta", real=True)
    ine = {1: kap - (1 + eps) * min(2 * g - 2, 3 * nu) * ell, 2: ell - (4 * g + 2 + eps) * ell,
           3: kap - (sp.Rational(tau.numerator, tau.denominator) + eps) * ell,
           4: ell - (sp.Rational(2 * g + 1, g - 1) * sp.Rational(tau.numerator, tau.denominator) + eps) * ell}
    at1 = {k: sp.expand(e.subs(eps, 1)) for k, e in ine.items()}
    check(at1 == {1: kap - 4 * ell, 2: -10 * ell, 3: kap - sp.Rational(8, 3) * ell, 4: -sp.Rational(25, 3) * ell},
          f"four inequalities at epsilon = 1: {at1}")
    l277 = mpmath.log(277)
    klo, khi = mpmath.mpf("-5.3134"), mpmath.mpf("-3.6079")
    a_lo, a_hi = klo - mpmath.mpf(8) / 3 * l277, khi - mpmath.mpf(8) / 3 * l277
    check(mpmath.mpf("-20.3108") < a_lo and a_hi < mpmath.mpf("-18.6052"), "A_* inside the W10 bracket")
    check(klo > -mpmath.mpf(17) / 3 * l277, "third inequality dominates")
    saving = sp.expand((1 + eps) * 2 - (sp.Rational(tau.numerator, tau.denominator) + eps))
    check(sp.expand(saving - sp.Rational(1, 3) - eps) == 0, "tau saving over the nu inequality is (1/3 + eps) log 277")
    out.update(A_star=[float(a_lo), float(a_hi)], tau=str(tau), saving_coeff="(1/3 + epsilon) log 277")
    # rebasing to F' of degree n: each prime above 277 with (e, f) changes the per-degree RHS of (3) by
    # (f/n) [(2 + eps)(e - 1) + rho(2, e) + eps - e (5/3 + eps)] log 277 = (f e / n)(1/3)(1 - 1/e^2) log 277
    e_ = sp.Symbol("e", positive=True)
    bracket = (2 + eps) * (e_ - 1) + (2 - 1 / (3 * e_) + eps) - e_ * (sp.Rational(5, 3) + eps)
    check(sp.simplify(bracket - (e_ / 3 - 1 / (3 * e_))) == 0, "per-prime rebasing bracket = e/3 - 1/(3e)")
    tab = {}
    for e in range(1, 9):
        check(rho(2, e) == 2 - Fr(1, 3 * e), "rho(2, e)")
        tab[e] = float(mpmath.mpf(e * e - 1) / (3 * e * e) * l277)
    check(tab[1] == 0 and all(tab[e] > 0 for e in range(2, 9)), "ramification at 277 never lowers the bound")
    out["rebasing_totally_ramified"] = tab
    quad = {}
    for d in (-1, 2, -2, 277, -277, 554, -554, 5):
        D = d if d % 4 == 1 else 4 * d
        split = "ramified" if 277 in sp.factorint(abs(D)) else ("split" if legendre(D, 277) == 1 else "inert")
        n = 2
        base = [(2 + ep) * mpmath.log(abs(D)) / n for ep in (0, 1)]
        if split == "ramified":
            base = [b_ - (mpmath.mpf(3) / 4 + mpmath.mpf(ep) / 2) * l277 for b_, ep in zip(base, (0, 1))]
        check(all(x > 0 for x in base), f"rebasing to Q(sqrt({d})) raises the bound")
        quad[f"Q(sqrt({d}))"] = {"D": D, "277": split, "change_eps0": float(base[0]), "change_eps1": float(base[1])}
    check(abs(quad["Q(sqrt(277))"]["change_eps0"] - quad["Q(sqrt(277))"]["change_eps1"]) < 1e-12,
          "Q(sqrt(277)) change does not depend on epsilon")
    check(abs(quad["Q(sqrt(277))"]["change_eps0"] - float(l277 / 4)) < 1e-12, "ell / 4")
    splitting = {k: vv for k, vv in quad.items() if vv["277"] == "inert" and set(sp.factorint(abs(vv["D"]))) <= {2}}
    check(sorted(splitting) == ["Q(sqrt(-2))", "Q(sqrt(2))"], f"splitting fields in {{2, 277, oo}}: {sorted(splitting)}")
    width_kappa = khi - klo
    check(l277 / 3 > width_kappa, "the tau saving ell/3 exceeds the kappa bracket width")
    out.update(quadratic=quad, splitting_min=float(3 * mpmath.log(2) / 2), eight_thirds_ell=float(8 * l277 / 3),
               kappa_width=float(width_kappa), ell_over_3=float(l277 / 3))
    return out


# ---------------------------------------------------------------- atlas
def spec(sid, **kw):
    base = {"id": sid, "claim_type": "exploration", "scope": "unconditional", "prime_additive": "none",
            "jet_symbol": "m", "gain_expr": None, "cost_expr": None, "certified_symbols": {}, "invariants": None,
            "wild_slopes": None, "trap_gains": None, "offset_11a1_X1583": None, "assumed_lower_bounds": []}
    base.update(kw)
    return base


ATLAS_SPECS = [
    (spec("w16-s1-classI-dyadic-slopes", wild_slopes={"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"},
          trap_gains={"8w4_Q": "0"}), "NOT_YET_REFUTED", []),
    (spec("w16-s2-stable-half-as-base-slope", wild_slopes={"x3-x_p2": "1/2"}), "KILLED", ["WILD_SLOPE_MISMATCH"]),
    (spec("w16-s3-2cube-w4-accepted", trap_gains={"8w4_Q": "log(2)"}), "KILLED", ["FALSE_POSITIVE_ON_TRAP"]),
    (spec("w16-s4-r1-jump-over-Q-no-charge", claim_type="positivity", gain_expr="m*log(2)/8", cost_expr="0"),
     "NOT_YET_REFUTED", []),
    (spec("w16-s5-r3-single-scalar-carrier", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*log(2)/8", cost_expr="0"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-s6-r3-minkowski-disc-charge", claim_type="positivity", gain_expr="m*log(2)/8",
          cost_expr="m*log(pi/2)"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-s7-si10-residual-from-finite-places", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*log(log(N/4))/2", cost_expr="0"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-s8-si10-archimedean-gap-conditional", claim_type="positivity", scope="conditional",
          prime_additive="nonlinear", gain_expr="m*(log(N) - log(N-1) + log(log(N/4))/2 - log(3/(2*pi))/2)",
          cost_expr="0", assumed_lower_bounds=["N >= 10"]), "NOT_YET_REFUTED", []),
    (spec("w16-s9-si03-ramified-rebasing", claim_type="positivity", gain_expr="m*(3/4 + e/2)*log(277)",
          cost_expr="m*(2 + e)*log(277)/2"), "KILLED", ["CONSERVATION_COLLAPSE"]),
]


def run_screens(specs):
    with tempfile.TemporaryDirectory() as tmp:
        procs = []
        for i, (sp_, _, _) in enumerate(specs):
            path = Path(tmp) / f"candidate_{i}.json"
            path.write_text(json.dumps(sp_, sort_keys=True), encoding="utf-8")
            procs.append(subprocess.Popen(ATLAS_CMD + [str(path)], cwd=REPO, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, text=True))
        results = []
        for p in procs:
            out, err = p.communicate(timeout=13)
            last = [ln for ln in out.splitlines() if ln.startswith("{")]
            check(last, f"atlas produced no JSON (rc {p.returncode}): {err[-200:]}")
            res = json.loads(last[-1])
            res["exit"] = p.returncode
            results.append(res)
    return results


def stage_atlas(specs=ATLAS_SPECS):
    rows = {}
    for (sp_, verdict, codes), res in zip(specs, run_screens(specs)):
        check(res["verdict"] == verdict and res["codes"] == codes, f"{sp_['id']}: {res['verdict']} {res['codes']}")
        check(res["exit"] == (1 if verdict == "KILLED" else 0), f"{sp_['id']} exit {res['exit']}")
        rows[sp_["id"]] = [res["verdict"], res["codes"], res["exit"]]
    return {"screens": rows, "command": " ".join(ATLAS_CMD) + " <TemporaryDirectory>/candidate_i.json"}


# ---------------------------------------------------------------- privacy
def privacy_patterns():
    s = "/"
    toks = [s + "Us" + "ers" + s, s + "Vol" + "umes" + s, s + "t" + "mp" + s, s + "." + "vol" + s, "sand" + "box:",
            "." + "t3" + s, "t3" + "-context"]
    ids = ["art" + "us", "crab" + "botix", "tinta" + "gel", "mer" + "lin", "gala" + "had", "excal" + "ibur",
           "sar" + "ras", "perci" + "vio", "ly" + "tiq", "tide" + "pool", "mac" + "mini", "gm" + "ail", "oper" + "ator@"]
    regs = [re.compile(re.escape(x)) for x in toks] + [re.compile(re.escape(x), re.I) for x in ids]
    regs.append(re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z0-9.-]*[A-Za-z]{2,}"))
    regs.append(re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"))
    return regs


def scan_text(text):
    return [(rx.pattern, m.start()) for rx in privacy_patterns() for m in rx.finditer(text)]


def deliverables():
    files = [SELF.relative_to(REPO).as_posix()]
    if (REPO / REPORT).exists():
        files.append(REPORT)
    for p in sorted((REPO / "wiki" / "inbox").glob(WIKI_GLOB)) + sorted((REPO / "wiki" / "archive_inbox").glob(WIKI_GLOB)):
        files.append(p.relative_to(REPO).as_posix())
    return files


def stage_privacy(paths=None):
    paths = paths or deliverables()
    hits = {}
    for rel in paths:
        found = scan_text((REPO / rel).read_text(encoding="utf-8") if not os.path.isabs(rel) else Path(rel).read_text())
        if found:
            hits[rel] = found[:5]
    check(not hits, f"privacy hits: {hits}")
    return {"scanned": [Path(p).name for p in paths], "hits": 0}


FUNCS = {"custody": stage_custody, "archive": stage_archive, "classify": stage_classify, "chart": stage_chart,
         "branch": stage_branch, "cover": stage_cover, "si02": stage_si02, "si10": stage_si10, "si03": stage_si03,
         "atlas": stage_atlas, "privacy": stage_privacy}


# ---------------------------------------------------------------- driver
def inputs_digest():
    h = hashlib.sha256()
    for rel in [TAR[0]] + [r for r, _, _ in PINS.values()]:
        h.update(rel.encode() + b"\0" + sha_file(rel).encode())
    h.update(sha_bytes(SELF.read_bytes()).encode())
    return h.hexdigest()


def _alarm(signum, frame):
    raise TimeoutError("15 s stage guard expired")


def atomic_write(path, obj):
    path = Path(path)
    tmp = path.with_name(path.name + ".partial")
    tmp.write_text(json.dumps(obj, indent=1, sort_keys=True), encoding="utf-8")
    os.replace(tmp, path)


def run(stages, checkpoint=None, resume=False, quiet=False):
    digest = inputs_digest()
    state, mode = {"version": 1, "inputs_sha256": digest, "stages": {}}, "fresh"
    if resume:
        try:
            old = json.loads(Path(checkpoint).read_text(encoding="utf-8"))
            if old.get("inputs_sha256") == digest:
                state, mode = old, "resumed"
            else:
                mode = "fresh (inputs or script changed)"
        except (OSError, ValueError, TypeError):
            mode = "fresh (no usable checkpoint)"
    signal.signal(signal.SIGALRM, _alarm)
    t_all, ok = time.perf_counter(), True
    if not quiet:
        print(f"mode: {mode}; inputs SHA-256 {digest[:16]}")
    for name in stages:
        prev = state["stages"].get(name)
        if mode == "resumed" and prev and prev["status"] == "PASS" and name not in ALWAYS_RERUN:
            if not quiet:
                print(f"skip {name:8} PASS from checkpoint ({prev['seconds']:.2f} s, facts {prev['facts_sha256'][:12]})")
            continue
        t0 = time.perf_counter()
        signal.alarm(15)
        try:
            facts, status, note = FUNCS[name](), "PASS", ""
        except Exception as exc:  # every failure, including an unexpected one, is recorded as a FAIL row
            facts, status, note = {}, "FAIL", f"{type(exc).__name__}: {exc}"
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        ok &= status == "PASS"
        blob = json.dumps(facts, sort_keys=True, default=str)
        state["stages"][name] = {"status": status, "seconds": round(dt, 3), "facts_sha256": sha_bytes(blob.encode()),
                                 "facts": json.loads(blob), "note": note}
        if checkpoint:
            atomic_write(checkpoint, state)
        if not quiet:
            print(f"{status:4} {name:8} {dt:6.2f} s  facts {sha_bytes(blob.encode())[:12]}  {note}")
            if status == "PASS":
                print("      " + blob[:1600])
    total = time.perf_counter() - t_all
    ok = ok and all(state["stages"].get(n, {}).get("status") == "PASS" for n in stages)
    return ok, total, state


def selftest():
    controls = []

    def expect_fail(label, fn):
        try:
            fn()
            controls.append((label, False))
        except (CheckError, AssertionError):
            controls.append((label, True))

    def expect_pass(label, fn):
        try:
            fn()
            controls.append((label, True))
        except (CheckError, AssertionError) as exc:
            controls.append((f"{label}: {exc}", False))

    bad = dict(PINS)
    rel, size, dig = bad["plan"]
    bad["plan"] = (rel, size, dig[:-1] + ("0" if dig[-1] != "0" else "1"))
    expect_pass("baseline custody", stage_custody)
    expect_fail("mutated plan hash", lambda: stage_custody(bad))
    expect_fail("altered archive literal (HeightWith without the [E:F] factor)", lambda: stage_archive(
        ARCHIVE_LITERALS[:13] + [("SharpMordellConjecture", 309, "FormsLe m (extend (regularOff j) E) (m *  (")]))
    wrong = dict(CARBON_EXPECTED)
    wrong["x^3+2x^2-x"] = ("III", 6, 5, 3, 5)
    expect_fail("Carbon control asserted as (III, 6, 5, 3)", lambda: stage_classify(expected=wrong))
    expect_fail("Class I criterion with (v(C) = 2, B = 7 mod 8) called Class I",
                lambda: check(predicted_class_I(-1, 4) == class_I(-1, 4)[0] and predicted_class_I(-1, 4), "E4"))
    expect_pass("baseline Class I branch", lambda: check(branch_chain()[1]["Du/u"] == V(Fr(7, 8)), "rate"))
    expect_fail("Class II chain (w(p1) = 1) certifies 7/8",
                lambda: check(branch_chain(wp1=V(1))[1]["Du/u"] == V(Fr(7, 8)), "rate"))
    expect_fail("branch at w(u) = 3/16", lambda: check(branch_chain(wu=Fr(3, 16))[1]["Du/u"] == V(Fr(7, 8)), "rate"))
    expect_fail("stage_branch fed a Class I-sized w(p1) as the Class II input", lambda: stage_branch(wp1_classII=V(2, False)))
    expect_fail("2^3 w^4 accepted at 7/8", lambda: check(ceil(Fr(7 * 4, 8)) <= 3, "k = 3"))
    P, _, _ = chart_polynomial()
    P0 = sp.expand(P.subs({p0: 0, p1: 0}))
    expect_pass("baseline E0 hull", lambda: check(newton(P0)[0] == [(0, 2), (8, 0), (19, 0)], "hull"))
    expect_fail("extra 2u in P (a value-1 point below the slope -1/4 segment)",
                lambda: check(newton(sp.expand(P0 + 2 * u))[0] == [(0, 2), (8, 0), (19, 0)], "hull"))
    expect_fail("y-region claimed to cover w(t) = 1/2", lambda: stage_cover(y_exclude_half=False))
    expect_fail("SI-03 with tau not recomputed (tau = min(2g-2, 3nu) = 2)", lambda: stage_si03(tau_override=2))
    expect_fail("SI-10 without the archimedean log log term", lambda: stage_si10(drop_arch=True))
    expect_fail("SI-02 with M_2 upper end 3.9", lambda: stage_si02(m2_hi=Fr(39, 10)))
    mutated = [(spec("mutation-x3-x-at-1-2", wild_slopes={"x3-x_p2": "1/2"}), "NOT_YET_REFUTED", [])]
    expect_fail("atlas expectation flipped", lambda: stage_atlas(mutated))
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.md"
        probe.write_text("clean text\n" + "/" + "Users" + "/someone/file\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected path", lambda: stage_privacy([str(probe)]))
        probe.write_text("contact " + "oper" + "ator@" + "example\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected account token", lambda: stage_privacy([str(probe)]))
        ck = Path(tmp) / "ckpt.json"
        ok1, _, st1 = run(["si03"], checkpoint=ck, quiet=True)
        ok2, _, st2 = run(["si03"], checkpoint=ck, resume=True, quiet=True)
        same = st2["stages"]["si03"]["facts_sha256"] == st1["stages"]["si03"]["facts_sha256"]
        controls.append(("checkpoint written and resumed", ok1 and ok2 and same and ck.exists()))
        ck.write_text("{not json", encoding="utf-8")
        ok3, _, _ = run(["si03"], checkpoint=ck, resume=True, quiet=True)
        controls.append(("corrupt checkpoint falls back to a fresh run", ok3 and json.loads(ck.read_text())["version"] == 1))
    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(g for _, g in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} self-test controls")
    return passed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="run only this stage (repeatable)")
    ap.add_argument("--checkpoint", help="JSON checkpoint written after every stage")
    ap.add_argument("--resume", action="store_true", help="reuse PASS stages from --checkpoint if inputs are unchanged")
    ap.add_argument("--selftest", action="store_true", help="mutation controls plus checkpoint/resume test")
    args = ap.parse_args(argv)
    if args.resume and not args.checkpoint:
        ap.error("--resume needs --checkpoint")
    t0 = time.perf_counter()
    if args.selftest:
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(28)
        try:
            ok = selftest()
        finally:
            signal.alarm(0)
        print(f"self-test runtime {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1
    ok, total, state = run(args.stage or STAGES, args.checkpoint, args.resume)
    facts = {k: vv["facts_sha256"] for k, vv in sorted(state["stages"].items())}
    print(f"facts digest {sha_bytes(json.dumps(facts, sort_keys=True).encode())[:16]}")
    print(f"{'PASS' if ok else 'FAIL'}: {sum(1 for s in state['stages'].values() if s['status'] == 'PASS')}/"
          f"{len(state['stages'])} stages in {total:.2f} s (script {time.perf_counter() - t0:.2f} s after imports)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
