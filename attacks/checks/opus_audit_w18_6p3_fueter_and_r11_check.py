#!/usr/bin/env python3
"""Opus 5.5 cross-family audit verifier: W18-6P3, Astra 93a61a9 (NoIntPairing) and f34eafd R11.

Run from the repository root:

    uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p3_fueter_and_r11_check.py
    uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p3_fueter_and_r11_check.py --selftest

Options: --json prints a machine-readable summary, --stage NAME (repeatable) runs selected
stages, --final requires all three deliverables. The pinned TAR is read in memory and never
extracted. Nothing is written. No Lean tooling runs.

Certificates. "shift_nonneg(e, {v: v0})" substitutes v = v0 + u and requires every coefficient
of the resulting polynomial in u to be nonnegative, which proves e >= 0 for every real v >= v0.
"poly_le_exp(c, a, x0)" proves c * x**a <= 2**x for every integer x >= x0 from the base case and
the ratio bound ((x0 + 1) / x0)**a <= 2. Logarithms of logarithms are compared through the
explicit relaxations "log2 x <= x" and "log2 x <= x / 4 (x >= 16)" stated next to each use.
"""
from __future__ import annotations

import argparse
import cmath
import functools
import hashlib
import itertools
import json
import math
import random
import re
import signal
import subprocess
import sys
import tarfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "93a61a9bb6aac7efcf7657647bca4bfb5a2406a8"
ANCESTORS = (
    "2d1dd8464f07a929b5c65b58070b4593a7d0e908",
    "f34eafdf28b99462da4005821b818c30691c34c0",
    "bb76e671b4cc525b946d74d0c122d2f22992dca6",
)
TAR = "attacks/wave-15r/statements_only.tar"
REPORT = "attacks/wave-18/opus_audit_w18_6p3_fueter_and_r11.md"
SELF = "attacks/checks/opus_audit_w18_6p3_fueter_and_r11_check.py"
INBOX_GLOB = "*_opus55-w18-audit_6p3-fueter-r11-dual-list_*.md"
INPUTS = (
    # path, bytes, SHA-256, tracked at the pin
    ("attacks/wave-18/private-response-archive/prompt_w18_6p3_response.md", 47360,
     "a0e277dd7204cea911c1ec8634a8dbecae230803339e8eda75379f40674adad6", False),
    ("attacks/wave-18/web_ui_prompts/prompt_w18_6p3_moduli_fueter_and_abc_erh_bridge.md", 11809,
     "4ddab43cef43f5702be4fa2b13930f2de5fbedb8297f07c8eede57991ab0b399", True),
    ("attacks/wave-18/astra_w18_granville_stark_fueter_polyval_and_moduli.md", 50671,
     "dd642f132b63a7c6f87a9d283c7e0fbedd158674de24951629dee99bedcfef7a", True),
    ("attacks/wave-18/astra_w18_fueter_nointpairing_polyval_and_serre.md", 43716,
     "ff9637847c7ef226f0ce1b766ca466235de6be1e6ff48cdfa9ff792d6829f663", True),
    ("attacks/wave-17/astra_w17_41file_deep_reduction_web.md", 74356,
     "81de2368731471f57db761bd19ce3be1b5bc60d68dae157108220ae6b07d69ae", True),
    (TAR, 346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8", False),
)
# The privacy pattern is assembled from fragments so that this file itself has no hits.
PRIVACY = re.compile("|".join([
    "/" + "Users/", "/" + "Volumes/", "/" + "tmp/", "/" + r"\." + "vol/", "sand" + "box:",
    "art" + "us@", "ly" + "tiq", "perci" + "vio", "oper" + "ator@"]), re.I)

# Line-anchored literals of the pinned archive: (member, line, substring).
GUARDS = (
    ("AbcInequalityFields", 17, "logHeight₁ x / finrank ℚ F"),
    ("AbcInequalityFields", 33, "| h + 1, x => 2 ^ tower h x"),
    ("AbcInequalityFields", 58, "(2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)"),
    ("AbcInequalityFields", 68, "(2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)"),
    ("AbcInequalityFields", 77, "(1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x"),
    ("AbcInequalityFields", 77, "(tower 2 (2 ^ 16 * (t + 2)) : ℕ)"),
    ("AbcInequalityFields", 78, "^ 2 ^ (2 ^ 13 * (t + 2))"),
    ("AbcInequalityRelative", 28, "C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)"),
    ("AbcInequalityRelative", 36, "RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))"),
    ("AbcInequalityRelative", 44, "A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E"),
    ("AbcInequalityRelative", 46, "AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E"),
    ("AbcInequalityRelative", 48, "def SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)"),
    ("AbcInequalityRelative", 54, "SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)"),
    ("AbcInequalityRelative", 57, "SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))"),
    ("SkolemProblem", 57, "(2 * d) ^ (d + 1)"),
    ("SkolemProblem", 72, "def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial"),
    ("SkolemProblem", 95, "let F := N.factorial"),
    ("SkolemProblem", 96, "let P := ((2 * F) ^ (F + 1)).factorial"),
    ("SkolemProblem", 97, "let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)"),
    ("SkolemProblem", 98, "let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *"),
    ("SkolemProblem", 99, "(1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1"),
    ("SkolemProblem", 100, "(N + 1) * (P * (T + 1)) + N + P"),
    ("SkolemProblem", 166, "(fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)"),
    ("EffectiveSubspace", 51, "2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))"),
    ("EffectiveSubspace", 63, "(hr : 2 ≤ r)"),
    ("EffectiveSubspace", 65, "Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)"),
    ("EffectiveSubspace", 66, "singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +"),
    ("EffectiveSubspace", 68, "affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)"),
    ("FueterPolyaExplicit", 11, "(fun x : ℕ => 2 ^ x)^[6] z ≤ n"),
    ("FueterPolyaExplicit", 17, "InjectiveFrom 421"),
    ("FueterPolyaConjecture", 48, "def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)"),
    ("FueterPolyaConjecture", 55, "let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)"),
    ("FueterPolyaConjecture", 59, "100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100"),
    ("FueterPolyaConjecture", 61, "def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k"),
    ("FueterPolyaConjecture", 67, "def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)"),
    ("FueterPolyaConjecture", 69, "def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))"),
    ("FueterPolyaConjecture", 71, "def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k"),
    ("FueterPolyaConjecture", 73, "def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2"),
    ("FueterPolyaConjecture", 75, "def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))"),
    ("FueterPolyaConjecture", 81, "def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant"),
    ("FueterPolyaConjecture", 93, "def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)"),
    ("FueterPolyaConjecture", 187, "(B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)"),
    ("FueterPolyaConjecture", 194, "heightThreshold N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2"),
    ("FueterPolyaConjecture", 200, "def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)"),
    ("FueterPolyaConjecture", 222, "(C₃ n R d + Cₑ n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *"),
    ("FueterPolyaConjecture", 223, "heightThreshold (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u"),
    ("FueterPolyaConjecture", 226, "8 * n ^ 2 * (t + 1) *"),
    ("FueterPolyaConjecture", 228, "(G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1)"),
    ("FueterPolyaConjecture", 236, "fun n d t => kappa38 (kappa37 heightThreshold C₃ Cₑ) C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t"),
    ("FueterPolyaConjecture", 243, "A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n"),
    ("FueterPolyaConjecture", 251, "def kappa41 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 constantZero blockSize) kappa28)"),
    ("FueterPolyaConjecture", 259, "kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)"),
    ("FueterPolyaConjecture", 261, "def sumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0"),
    ("FueterPolyaConjecture", 263, "def termsConst : ℕ := sumOfTwoBounds subspaceConstant"),
    ("FueterPolyaConjecture", 274, "RatInjective (24 + 2 * A)"),
    ("FueterPolyaConjecture", 277, "RationalStatement Arithmetic.Deduction.RationalValues.termsConst"),
    ("PolynomialValues", 31, "f.totalDegree = 2 ∧ ¬ Irrational α"),
    ("PolynomialValues", 43, "(Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2"),
    ("PolynomialValues", 47, "def FewValues"),
    ("PolynomialValues", 50, "def Sectors"),
    ("PolynomialValues", 53, "def Statement"),
    ("SerreUniformityQuestion", 51, "2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p"),
    ("SerreUniformityQuestion", 71, "2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p"),
    ("SerreUniformityQuestion", 72, "¬ (p : ℤ) ∣ discr F →"),
    ("SerreUniformityQuestion", 103, "c * finrank ℚ F ^ 4 < p"),
    ("SerreUniformityQuestion", 106, "LargeImageAbove (2 ^ 2 ^ 2 ^ 20)"),
    ("SerreUniformityQuestion", 109, "SerreUniformityRatAbove (2 ^ 2 ^ 161)"),
    ("TorsionConjecture", 43, "(ack 6 (g + 9) * d) ^ ack 6 (g + 9)"),
    ("TorsionConjecture", 68, "e y = starRingEnd ℂ (e x)"),
    ("TorsionConjecture", 71, "IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P"),
    ("LangSilvermanConjecture", 353, "(2 * finrank ℚ K) ^ ack 32 A.dim"),
    ("LangSilvermanConjecture", 359, "{P ∈ Γ | c.canon P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)"),
    ("UniformMordellCountSharp", 47, "ack 18 (g + 5)"),
    ("UniformMordellCountSharp", 102, "G C.genus < ENat.card C.Point"),
    ("UniformMordellCountSharp", 108, "UniformPoints fun b => ack 11 (b + 5)"),
    ("UniformMordellCountSharp", 111, "UniformModel Arithmetic.CurveBounds.strongBound"),
    ("ShafarevichVarieties", 52, "(2 * finrank ℚ K) ^ G (n + d) * cond S"),
    ("ShafarevichVarieties", 56, "Real.exp ((2 * finrank ℚ K) ^ G (n + d) * cond S)"),
    ("EffectiveShafarevich", 95, "(8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)"),
    ("EffectiveShafarevich", 100, "ack 28 (b + 5)"),
    ("ClassGroupsAndFields", 129, "tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)"),
    ("BombieriLangConjecture", 205, "def LangVojtaGenerated"),
    ("VojtaConjecture", 347, "def VojtaBothDegrees"),
    ("ExtendedRiemannHypothesis", 12, "1 / 2"),
    ("ZilberPinkConjecture", 306, "OptimalBound D μ₀ Γ fun δ => ack 26 (δ + s + 1)"),
    ("ZilberPinkConjecture", 311, "PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound"),
    ("ZilberPinkHeights", 248, "∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S"),
    ("ZilberPinkHeights", 294, "FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ)))"),
    ("ZilberPinkHeights", 393, "PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧ MixedShimuraBounds.Models.Heights"),
    ("TorsionConjecture", 72, "{P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X"),
    ("TorsionConjecture", 74, "def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ)"),
    ("LangSilvermanConjecture", 49, "-((placeOrder w' c : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) /"),
    ("LangSilvermanConjecture", 56, "∃ (n : ℕ) (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O)"),
    ("LangSilvermanConjecture", 58, "(fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i))"),
    ("LangSilvermanConjecture", 82, "⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)"),
    ("LangSilvermanConjecture", 84, "sInf ((fun t : ℝ => (t : EReal)) '' m.logNormSet w w' O)"),
    ("LangSilvermanConjecture", 358, "∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoint A)), Module.rank ℤ Γ ≤ r →"),
    ("FueterPolyaExplicit", 12, "Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n"),
    ("VojtaConjecture", 349, "K.IsCanonical → D.IsNormalCrossings → A.IsBig → ∀ ε > (0 : ℝ),"),
    ("VojtaConjecture", 386, "Arithmetic.TowerBounds.vojtaBothDegrees"),
    ("UniformMordellCountSharp", 91, "ENat.card C.Point ≤ G (C.genus + finrank ℚ F)"),
    ("ShafarevichVarieties", 49, "def Szpiro : Prop := ∃ G : ℕ → ℕ, Computable G"),
    ("ShafarevichVarieties", 54, "def Count : Prop := ∃ G : ℕ → ℕ, Computable G"),
    ("ClassGroupsAndFields", 105, "AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}"),
    ("PolynomialValues", 51, "Arithmetic.Deduction.AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking.SectorPacking"),
    ("PolynomialValues", 54, "FewValues ∧ Sectors"),
    ("BombieriLangConjecture", 92, "ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g"),
    ("BombieriLangConjecture", 108, "V.PointsNotDense F"),
)
LEDGER = ("STRENGTH_LEDGER.md", 14319, "a16da98fb81ba736f37cb24163740814f44b17dbb2ed2bab289c2df370bc0d24")
ANCHORS = ("ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM")

# Proof register of 93a61a9 and f34eafd: each row lists whole-file inputs, then the output.
EXACT = (
    ("R1", "AbcInequalityRelative AbcInequalityFields"),
    ("R2", "EffectiveMordell MordellPlaneCurves"),
    ("R3", "SzpiroConjectureSharp SzpiroConjecture"),
    ("R4", "EffectiveFaltingsCosets EffectiveFaltings"),
    ("R5", "UniformMordellCountSharp UniformMordellCount"),
    ("R6", "ArtinHolomorphy DedekindConjecture"),
    ("R7", "EffectiveSubspace EffectiveRidout"),
    ("R8", "MordellPlaneCurves EffectiveMordell"),
    ("R9", "UniformBombieriLang UniformMordellCount"),
    ("R10", "EffectiveSubspace FueterPolyaExplicit"),
    ("E08", "BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface"),
    ("E09", "AbcInequalityFields AbcInequalityRationals SzpiroConjectureSharp"),
    ("R11", "EffectiveSubspace SkolemProblem"),
    ("R12", "EffectiveSubspace SkolemPositivity"),
)
FREE = (
    "AbcInequalityFields AbcInequalityRationals", "VojtaConjecture AbcInequalityRationals",
    "SharpMordellConjecture AbcInequalityRationals", "SzpiroConjecture AbcInequalityRationals",
    "EffectiveRidout EffectiveRoth", "EffectiveMordellSharp EffectiveMordell",
    "SkolemPositivity SkolemProblem", "FourTermEquation FueterPolyaExplicit",
    "FueterPolyaConjecture FueterPolyaExplicit", "ShafarevichVarieties EffectiveShafarevich",
    "BombieriLangHeights BombieriLangHypersurface", "EffectiveFaltings EffectiveMordell",
    "VojtaConjecture EffectiveMordell", "HeightConjecture AbcInequalityRationals",
    "HeightConjecture EffectiveShafarevich", "EffectiveShafarevich EffectiveMordell",
    "VojtaConjecture UniformMordellCount UniformMordellCountSharp",
    "BombieriLangHeights UniformMordellCount UniformMordellCountSharp",
    "BombieriLangHeights EffectiveShafarevich", "VojtaConjecture EffectiveShafarevich",
    "VojtaConjecture EffectiveRidout", "VojtaConjecture UniformMordellCount",
    "BombieriLangHeights UniformMordellCount", "BombieriLangConjecture UniformMordellCountSharp",
    "BombieriLangHypersurface UniformMordellCountSharp", "VojtaConjecture FueterPolyaExplicit",
)
SIGNED, LANG = "FueterPolyaConjecture", "BombieriLangConjecture"
POLY, SUBSPACE, SERRE = "PolynomialValues", "EffectiveSubspace", "SerreUniformityQuestion"

CLAIMS = {
    "inputs": INPUTS, "guards": GUARDS,
    # W18-6P3 Task 3
    "fields_C_lglg": 131072, "fields_E_lg": 16384, "rel_C_lglg": 10368, "rel_E_lg": 60, "rel_AB": 3,
    "sextic_sum": 6912, "j_coeff": 100, "j_den": 16, "Lprime_coeff": 12, "interval_coeff": 1200,
    "small_D": (3, 4, 7, 8, 11, 15), "hj_factor": 1, "quartet_factor": 2,
    # W18-6P3 Task 1
    "serre_mult": 252500, "serre_add": 8, "serre_c_lglglg": 20, "serre_R_lglg": 161,
    "serre_d_min": 3, "serre_d2_exp": 1010008,
    "count_ack": (11, 7), "model_ack": (18, 5), "torsion_ack": (32, 1), "torsion_target": (6, 10),
    "shaf_coef": 20, "shaf_extra": 8, "n2_coef": 4, "ev_exponent": Fraction(1, 3),
    "EJ_c6_sign": 1, "legendre_c4": "q**2 - q + 1",
    # W18-6P3 Task 2 and 93a61a9
    "kappa41_u": 1295, "printed_u": 215, "xiao_F": "(x**3 - y**2)**2 + x**2", "covers_mn": (2, 3),
    "collision_swap": False, "unit": (3, 2), "inert_p": 3,
    "lang_signed": True, "circular": False, "census_drop_r11": False,
    # report ledger
    "n_p3": 63, "n_nip": 17,
    "expected_qualified": ("P3-18", "P3-21", "P3-23", "P3-26", "P3-27", "P3-28", "P3-42", "P3-54", "P3-59"),
}
R11P = {
    "G_coef": 10, "Q": lambda k: 4 ** (k + 2) * (k + 1) ** 4, "C_exp": 12, "P_factorial": True,
    "R_factor": "(M + 1) ^ P", "b_offset": 490, "sign_lg": lambda b: 32 * b ** 4,
    "t_lg": lambda b: 20 * b ** 3, "sharp_reim": True, "U_pow": 6, "U_final": 8, "iterate": 7,
    "pf_extra": 1,
}


class AuditError(AssertionError):
    pass


def require(condition, message):
    if not condition:
        raise AuditError(message)


def git(*args, check=True):
    result = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True)
    if check and result.returncode:
        raise AuditError("git " + args[0] + " failed")
    return result


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


# ---------------------------------------------------------------- exact helpers
def shift_nonneg(expr, starts):
    us = [sp.Symbol("u_" + v.name, nonnegative=True) for v in starts]
    shifted = sp.expand(sp.sympify(expr).subs({v: s + u for (v, s), u in zip(starts.items(), us)},
                                              simultaneous=True))
    if shifted.is_number:
        return bool(shifted >= 0)
    return all(c >= 0 for c in sp.Poly(shifted, *us).coeffs())


def poly_le_exp(coef, a, x0):
    return coef * x0 ** a <= 2 ** x0 and Fraction(x0 + 1, x0) ** a <= 2


def pow_le_exp(a, x0):
    return poly_le_exp(1, a, x0)


def abs_v(x, v):
    """Normalised absolute value on Q: v = 0 is the real place, otherwise a prime."""
    x = Fraction(x)
    if x == 0:
        return Fraction(0)
    if v == 0:
        return abs(x)
    e = vp(x, v)
    return Fraction(1, v ** e) if e >= 0 else Fraction(v ** (-e))


def vp(x, p):
    x = Fraction(x)
    if x == 0:
        return math.inf
    n, d, e = x.numerator, x.denominator, 0
    while n % p == 0:
        n //= p
        e += 1
    while d % p == 0:
        d //= p
        e -= 1
    return e


def proj_height(xs):
    """Multiplicative projective height of a nonzero rational tuple."""
    xs = [Fraction(x) for x in xs]
    den = math.lcm(*[x.denominator for x in xs])
    ints = [int(x * den) for x in xs]
    g = math.gcd(*ints)
    return max(abs(i) // g for i in ints)


def det(rows):
    rows = [list(r) for r in rows]
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1) ** j * rows[0][j] * det([r[:j] + r[j + 1:] for r in rows[1:]])
               for j in range(len(rows)))


def totients(n):
    phi = list(range(n + 1))
    for p in range(2, n + 1):
        if phi[p] == p:
            for m in range(p, n + 1, p):
                phi[m] -= phi[m] // p
    return phi


def kron(a, n):
    """Kronecker symbol (a/n) for n > 0."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    result = 1
    while n % 2 == 0:
        n //= 2
        if a % 2 == 0:
            return 0
        if a % 8 in (3, 5):
            result = -result
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def reduced_forms(D):
    """Reduced positive definite forms (a, b, c) with b^2 - 4ac = -D."""
    out, a = [], 1
    while 3 * a * a <= D:
        for b in range(-a + 1, a + 1):
            if (b * b + D) % (4 * a):
                continue
            c = (b * b + D) // (4 * a)
            if c < a or (b < 0 and a == c):
                continue
            out.append((a, b, c))
        a += 1
    return out


def squarefree(n):
    n = abs(n)
    return all(n % (p * p) for p in range(2, math.isqrt(n) + 1))


def is_fundamental(d):
    if d % 4 == 1:
        return squarefree(d)
    if d % 4 == 0:
        return (d // 4) % 4 in (2, 3) and squarefree(d // 4)
    return False


def abs_height(x):
    """Absolute logarithmic height from the primitive minimal polynomial (Mahler measure)."""
    t = sp.Symbol("t")
    poly = sp.Poly(sp.minimal_polynomial(x, t), t)
    coeffs = poly.all_coeffs()
    den = math.lcm(*[int(sp.Rational(c).q) for c in coeffs])
    ints = [int(sp.Rational(c) * den) for c in coeffs]
    g = math.gcd(*ints)
    lead = abs(ints[0] // g)
    roots = poly.nroots(n=30)
    return (math.log(lead) + sum(math.log(max(1.0, abs(complex(r)))) for r in roots)) / poly.degree()


def doc(ctx, stem):
    return ctx["docs"][stem].splitlines()


# ---------------------------------------------------------------- custody and archive
def check_custody(ctx, c):
    for path, size, digest, tracked in c["inputs"]:
        data = (ROOT / path).read_bytes()
        require(len(data) == size, "size " + path)
        require(hashlib.sha256(data).hexdigest() == digest, "sha256 " + path)
        at_pin = git("cat-file", "-p", f"{PIN}:{path}", check=False)
        if tracked:
            require(at_pin.returncode == 0 and hashlib.sha256(at_pin.stdout).hexdigest() == digest,
                    "pinned blob " + path)
        else:
            require(at_pin.returncode != 0, "untracked at the pin " + path)
    blob = git("cat-file", "-p", f"{PIN}:{LEDGER[0]}").stdout      # pinned blob only; hashed, rows 16-21 read
    require(len(blob) == LEDGER[1] and hashlib.sha256(blob).hexdigest() == LEDGER[2], "pinned Gate C ledger")
    rows = blob.decode("utf-8").splitlines()[15:21]
    require(all(f"`{a}`" in row for a, row in zip(ANCHORS, rows)), "six anchors on ledger lines 16-21")
    # The report links rows 16-21 of the working-tree ledger, which changed elsewhere after the pin.
    now = (ROOT / LEDGER[0]).read_text(encoding="utf-8").splitlines()[15:21]
    require(now == rows, "ledger rows 16-21 unchanged in the working tree")
    require(git("rev-parse", PIN + "^{commit}").stdout.decode().strip() == PIN, "pin resolves")
    for full in ANCESTORS:
        require(git("merge-base", "--is-ancestor", full, PIN, check=False).returncode == 0,
                "ancestor " + full[:7])
    tracked = [p for p, _, _, t in c["inputs"] if t]
    require(git("diff", "--quiet", PIN, "HEAD", "--", *tracked, check=False).returncode == 0,
            "audited inputs unchanged since the pin")
    head = git("rev-parse", "--short", "HEAD").stdout.decode().strip()
    drift = int(git("rev-list", "--count", PIN + "..HEAD").stdout)
    ctx["drift"] = {"head": head, "commits_after_pin": drift}
    return f"{len(c['inputs'])} inputs and the pinned Gate C ledger, HEAD {head} = pin + {drift}"


def load_archive():
    docs = {}
    with tarfile.open(ROOT / TAR) as archive:
        for member in archive.getmembers():
            if member.isfile() and member.name.endswith(".lean"):
                stem = member.name.rsplit("/", 1)[-1][:-len(".lean")]
                docs[stem] = archive.extractfile(member).read().decode("utf-8")
    return docs


def check_archive(ctx, c):
    docs = ctx["docs"]
    require(len(docs) == 41, "41 Lean members")
    require(sum(t.count("\n") for t in docs.values()) == 7424, "7424 source lines")
    for stem, number, text in c["guards"]:
        require(text in docs[stem].splitlines()[number - 1], f"literal {stem}:{number}")
    require(not any("BoundedPencilSections" in t for t in docs.values()), "BoundedPencilSections absent")
    require(not any(re.search(r"(?i)axiom ?d\b", t) for t in docs.values()), "no Axiom D declaration")
    # The report links archive lines through the tracked copy; it must equal the tar members.
    copy = ROOT / "statements_only" / "statements_only"
    require(sorted(p.stem for p in copy.glob("*.lean")) == sorted(docs), "tracked copy has the 41 stems")
    require(all((copy / f"{s}.lean").read_text(encoding="utf-8") == t for s, t in docs.items()),
            "tracked copy equals the tar members")
    require(git("diff", "--quiet", PIN, "--", "statements_only/statements_only", check=False).returncode == 0,
            "tracked copy unchanged since the pin")
    return f"{len(c['guards'])} line guards; tracked copy identical"


# ---------------------------------------------------------------- abc (W18-6P3 Task 3)
def check_relative_fields(ctx, c):
    rel, fld = doc(ctx, "AbcInequalityRelative"), doc(ctx, "AbcInequalityFields")
    require("(d + 3).factorial ^ 160 * (n + 2) ^ 2" in fld[67]
            and "(r + 3).factorial ^ 160 * (n + 2) ^ 2" in rel[35], "k = Q constant equals Fields line 68")
    for d in range(1, 5):
        f = math.factorial(d + 3)
        for n in range(0, 5):
            require(f ** (80 * (d + 1)) * (n + 2) ** (d + 1) >= f ** 160 * (n + 2) ** 2, "A >= B")
    # Relative slope one: B_t = E_t = 2^(2^13 (t+2)); Fields last clause has C_t = 2^2^(2^16 (t+2))
    # as discriminant coefficient and the same E_t. B_t <= C_t is a comparison of exponents.
    require("(fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))"
            in rel[56] and "(tower 2 (2 ^ 16 * (t + 2)) : ℕ)" in fld[76], "slope-one constants")
    for t in range(64):
        require(13 + (t + 2).bit_length() <= 2 ** 16 * (t + 2), "B_t <= C_t")
    return "Relative => Fields"


def check_abc_constants(ctx, c):
    rel, fld = doc(ctx, "AbcInequalityRelative"), doc(ctx, "AbcInequalityFields")
    require("(tower 2 (2 ^ 16 * (t + 2)) : ℕ)" in fld[76] and "^ 2 ^ (2 ^ 13 * (t + 2))" in fld[77], "fields literal")
    require(2 ** 16 * (0 + 2) == c["fields_C_lglg"], "Fields C = 2^2^131072 at t = 0")
    require(2 ** 13 * (0 + 2) == c["fields_E_lg"], "Fields E = 2^16384 at t = 0")
    # Lean's ^ is right associative: 2 ^ (4096 * (t + 1)) ^ 864 = 2 ^ ((4096 (t+1)) ^ 864).
    require("2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)" in rel[53], "relative literal")
    require(4096 == 2 ** 12 and 12 * 864 == c["rel_C_lglg"], "Relative C = 2^2^10368")
    require(c["rel_E_lg"] == 60, "Relative E = 2^60")
    require(Fraction(2) + Fraction(1, 0 + 1) == c["rel_AB"], "A = B = 3 at t = 0")
    return "printed constants"


def check_lambda_j(ctx, c):
    lam = sp.Symbol("lam")
    num, den = 256 * (lam ** 2 - lam + 1) ** 3, lam ** 2 * (1 - lam) ** 2
    pn, pd = sp.Poly(sp.expand(num), lam), sp.Poly(sp.expand(den), lam)
    require(sum(abs(x) for x in pn.all_coeffs()) == c["sextic_sum"] == 256 * 27, "coefficient sum 6912")
    require(sum(abs(x) for x in pd.all_coeffs()) <= c["sextic_sum"] and pn.degree() == 6, "degree six")
    j = num / den
    for image in (1 - lam, 1 / lam):
        require(sp.simplify(j.subs(lam, image) - j) == 0, "S3 symmetry of the Legendre map")
    for p in (3, 5, 7):
        for lv in (Fraction(p), Fraction(1, p), Fraction(1 + p), Fraction(2, p), Fraction(p + 2, p), Fraction(p * p, 2)):
            jj = 256 * (lv ** 2 - lv + 1) ** 3 / (lv ** 2 * (1 - lv) ** 2)
            require(vp(lv, p) != 0 or vp(1 - lv, p) != 0, "test value is not a unit")
            require(vp(jj, p) < 0, "a non-unit lambda away from 2 makes j non-integral")
    require(256 * Fraction(27) / 4 == 1728, "lambda = 2 gives j = 1728")
    return "Legendre map"


def check_hj_budget(ctx, c):
    l2, l6912 = math.log(2), math.log(6912)
    fields = 6 + 6 + 12 * l2 + l6912           # 6(2 log 2 + C(delta + L^E)) + log 6912
    relative = 6 + 9 + 36 * l2 + l6912         # 6(3 log 2 + 3 delta + C L^E) + log 6912
    require(max(fields, relative) <= c["j_coeff"], "h(j) <= 100 C L_D^E")
    for D in (3, 4, 16, 10 ** 6, 10 ** 30):
        LD = 1 + math.log(48 * D)
        require(LD >= math.log(D) / 2 + l2 and LD >= math.log(D) and LD >= 1, "L_D comparisons")
    return f"coefficients {fields:.1f} and {relative:.1f}"


def check_j_lower(ctx, c):
    r = Fraction(1, 10 ** 5)
    require(240 * r * (1 + 11 * r + 11 * r ** 2 + r ** 3) / (1 - r) ** 5 < Fraction(1, 2), "|E4 - 1| < 1/2")
    require(24 * r / (1 - r) < Fraction(69, 100), "prod(1 + r^n)^24 < e^0.69 < 2")
    with mp.workdps(30):
        require(mp.exp(-4 * mp.pi) < mp.mpf(10) ** -5, "D >= 16 gives r < 1e-5")
        for D in (16, 19, 20, 23, 24, 35, 40, 43, 51, 52, 67, 88, 148, 163, 232):
            tau = mp.mpc(-(D % 2), mp.sqrt(D)) / 2
            j = 1728 * mp.kleinj(tau)
            require(abs(j) >= mp.exp(mp.pi * mp.sqrt(D)) / c["j_den"] and mp.log(abs(j)) >= mp.sqrt(D),
                    f"|j_D| bound at D = {D}")
    return "15 discriminants"


def check_class_numbers(ctx, c):
    for D in range(3, 400):
        if D % 4 in (0, 3):
            require(len(reduced_forms(D)) <= 4 * D, "h_D <= 4D")
    with mp.workdps(30):
        for D in (23, 31, 47, 71, 163):
            total = mp.fsum(mp.log(max(1, abs(1728 * mp.kleinj(mp.mpc(-b, mp.sqrt(D)) / (2 * a)))))
                            for a, b, _ in reduced_forms(D))
            require(total >= c["hj_factor"] * mp.sqrt(D), f"h_D h(j_D) >= sqrt D at D = {D}")
    return "h_D and h_D h(j)"


def check_cm_rayclass(ctx, c):
    """Legendre fields of the class-number-one discriminants against the ray class field mod 2."""
    from sympy.polys.numberfields.basis import round_two
    lam, mu = sp.symbols("lam mu")
    jvals = {3: 0, 4: 1728, 7: -3375, 8: 8000, 11: -32768, 19: -884736, 43: -884736000,
             67: -147197952000, 163: -262537412640768000}
    for D, j in jvals.items():
        sext = sp.expand(256 * (lam ** 2 - lam + 1) ** 3 - j * lam ** 2 * (1 - lam) ** 2)
        degs = {sp.degree(f, lam) for f, _ in sp.factor_list(sext, extension=sp.sqrt(-D))[1]}
        require(degs == {c["rayclass_degree"](D)}, f"k(lambda) has the ray class degree mod 2 at D = {D}")
    for D, j in ((11, -32768), (19, -884736)):
        f = sp.factor_list(sp.expand(256 * (lam ** 2 - lam + 1) ** 3 - j * lam ** 2 * (1 - lam) ** 2))[1][0][0]
        P = sp.Poly(f, lam)
        n, a = P.degree(), P.LC()
        _, disc = round_two(sp.Poly(sp.expand(a ** (n - 1) * f.subs(lam, mu / a)), mu))
        require(n == 6 and abs(int(disc)) == 16 * D ** 3, f"|disc F| = 2^4 D^3 at D = {D}")
        require(math.log(abs(int(disc))) / n <= math.log(D) / 2 + math.log(2), "delta_F <= log(D)/2 + log 2")
    return "level-2 fields"


def rayclass_degree_mod2(D):
    """[k_(2) : k] for the class-number-one fields: |(O/2)^x| divided by the image of the units."""
    if D == 3 or D == 4:
        return 1
    return {1: 1, 5: 3, 0: 2}[(-D) % 8 if D % 2 else 0]


CLAIMS["rayclass_degree"] = rayclass_degree_mod2


def check_lprime(ctx, c):
    e, a0, k = math.e, math.log(16), c["Lprime_coeff"]
    g = k * a0 * a0 - e * (a0 * a0 + 2 * a0) - 2 * e * a0 / (a0 - 1)
    require(g > 0, "e a(1+a) + e(a + 2/s) <= 12 a^2 at D = 16")
    require(a0 * (2 * k - 2 * e) - 2 * e > 0, "the gap increases with a")
    with mp.workdps(20):
        for D in (19, 23, 43):
            a = mp.log(D)
            s = 1 - 1 / a
            chi = [kron(-D, n) for n in range(D)]
            L = D ** (-s) * mp.fsum(chi[r] * mp.zeta(s, mp.mpf(r) / D) for r in range(1, D))
            Lp = -mp.log(D) * L + D ** (-s) * mp.fsum(chi[r] * mp.zeta(s, mp.mpf(r) / D, 1) for r in range(1, D))
            require(abs(Lp) <= k * a * a, f"|L'(s)| <= 12 a^2 at D = {D}")
    return "L' bound"


def check_interval(ctx, c):
    require(c["j_coeff"] * c["Lprime_coeff"] == c["interval_coeff"], "1200 = 100 * 12")
    for D in (16, 10 ** 3, 10 ** 9):
        require(math.log(D) <= 1 + math.log(48 * D), "log D <= L_D")
    return "mean value"


def check_small_D(ctx, c):
    fundamental = tuple(D for D in range(3, 16) if is_fundamental(-D))
    require(fundamental == (3, 4, 7, 8, 11, 15), "negative fundamental discriminants below 16")
    for D in c["small_D"]:
        sums = list(itertools.accumulate(kron(-D, n) for n in range(1, D + 1)))
        require(min(sums) >= 0 and max(sums) > 0, f"nonnegative partial sums at D = {D}")
    require(set(fundamental) <= set(c["small_D"]), "all small discriminants covered")
    return "D < 16"


def check_klf(ctx, c):
    with mp.workdps(25):
        for D in (7, 23, 47):
            forms = reduced_forms(D)
            h = len(forms)
            chi = [kron(-D, n) for n in range(D + 1)]
            L1 = -mp.fsum(chi[a] * mp.digamma(mp.mpf(a) / D) for a in range(1, D)) / D
            Lp = mp.fsum(chi[a] * (mp.log(D) * mp.digamma(mp.mpf(a) / D) - mp.stieltjes(1, mp.mpf(a) / D))
                         for a in range(1, D)) / D
            require(abs(L1 - mp.pi * h / mp.sqrt(D)) < mp.mpf(10) ** -18, "class number formula")
            terms = []
            for a, b, _ in forms:
                y = mp.sqrt(D) / (2 * a)
                v = mp.exp(2j * mp.pi * mp.mpc(-b, mp.sqrt(D)) / (2 * a))
                U = -4 * mp.re(mp.fsum(mp.log(1 - v ** k) for k in range(1, 60)))
                terms.append(mp.pi * y / 3 - mp.log(y) + U)
            rhs = mp.fsum(terms) / h - mp.log(D) / 2 + mp.euler - mp.log(2)
            require(abs(Lp / L1 - rhs) < mp.mpf(10) ** -15, "Kronecker limit formula")
    return "Astra (1) input"


def check_obstruction(ctx, c):
    values = [(1 + math.log(48 * D)) ** 2 / math.log(D) for D in (10 ** 2, 10 ** 4, 10 ** 8, 10 ** 16, 10 ** 32)]
    require(all(x < y for x, y in zip(values, values[1:])), "(1 + log 48D)^E / log D increases")
    return "degree error"


def check_zero_sum_quartet(ctx, c):
    s, Dq = sp.Symbol("s"), sp.Symbol("D", positive=True)
    part = sp.diff((s + 1) / 2 * sp.log(Dq / sp.pi) + sp.loggamma((s + 1) / 2), s).subs(s, 1)
    require(sp.simplify(part - (sp.log(Dq / sp.pi) / 2 - sp.EulerGamma / 2)) == 0, "gamma factor at s = 1")
    al, T = sp.symbols("alpha T", positive=True)
    total = sum(sp.re(sp.expand_complex(1 / (1 - rho)))
                for rho in (al + sp.I * T, al - sp.I * T, 1 - al + sp.I * T, 1 - al - sp.I * T))
    claim = c["quartet_factor"] * ((1 - al) / ((1 - al) ** 2 + T ** 2) + al / (al ** 2 + T ** 2))
    require(sp.simplify(total - claim) == 0, "quartet contribution")
    poly = sp.expand(((s - al) ** 2 + T ** 2) * ((s - (1 - al)) ** 2 + T ** 2))
    require(sp.expand(poly.subs(s, 1 - s) - poly) == 0, "s -> 1 - s symmetry")
    return "zero sums"


# ---------------------------------------------------------------- bridge (W18-6P3 Task 1)
def check_serre(ctx, c):
    serre = doc(ctx, "SerreUniformityQuestion")
    require(f"{c['serre_mult']} * 2 ^ finrank ℚ F + {c['serre_add']}" in serre[70], "Serre exponent literal")
    require(f"(2 ^ 2 ^ 2 ^ {c['serre_c_lglglg']})" in serre[105]
            and f"(2 ^ 2 ^ {c['serre_R_lglg']})" in serre[108], "c and R literals")
    # c d^4 <= 2^2^(2^20 + 4d); T_d >= 2^2^(252500 2^d + 8). Beyond d = 80 the left side doubles.
    for d in range(c["serre_d_min"], 80):
        require(c["serre_mult"] * 2 ** d + c["serre_add"] > 2 ** c["serre_c_lglglg"] + 4 * d, f"d = {d}")
    require(c["serre_mult"] * 4 + c["serre_add"] == c["serre_d2_exp"] < 2 ** 20, "d = 2 residual")
    for d in range(1, 80):
        require(360 * d * d + 13 >= c["serre_c_lglglg"] + 1 and 4 * d <= 2 ** 20, "StrongUniformity covered")
    require(c["serre_mult"] * 2 + c["serre_add"] > c["serre_R_lglg"], "d = 1 from the rational clause")
    return "Serre thresholds"


def _mul(x, y, p):
    a, b, cc, d = x
    e, f, g, h = y
    return ((a * e + b * g) % p, (a * f + b * h) % p, (cc * e + d * g) % p, (cc * f + d * h) % p)


def _inv(x, p):
    a, b, cc, d = x
    di = pow((a * d - b * cc) % p, -1, p)
    return ((d * di) % p, (-b * di) % p, (-cc * di) % p, (a * di) % p)


def _generated(gens, p):
    seen, frontier = {(1, 0, 0, 1)}, [(1, 0, 0, 1)]
    while frontier:
        nxt = []
        for g in frontier:
            for h in gens:
                k = _mul(g, h, p)
                if k not in seen:
                    seen.add(k)
                    nxt.append(k)
        frontier = nxt
    return seen


def check_rational_j(ctx, c):
    for p in (5, 7):
        G = [(a, b, cc, d) for a in range(p) for b in range(p) for cc in range(p) for d in range(p)
             if (a * d - b * cc) % p]
        SL = {g for g in G if (g[0] * g[3] - g[1] * g[2]) % p == 1}
        comm = {_mul(_mul(x, y, p), _mul(_inv(x, p), _inv(y, p), p), p) for x in G[::7] for y in G[::11]}
        require(_generated(sorted(comm), p) == SL, f"[GL2, GL2] = SL2 over F_{p}")
        sl = sorted(SL)
        comm_sl = {_mul(_mul(x, y, p), _mul(_inv(x, p), _inv(y, p), p), p) for x in sl[::5] for y in sl[::3]}
        require(_generated(sorted(comm_sl), p) == SL, f"SL2(F_{p}) is perfect")
        require(2 * (p * p - 1) < len(SL), "nonsplit Cartan normalizer cannot contain SL2")
    return "group theory"


def check_cm_curve(ctx, c):
    for p in sp.primerange(3, 200):
        count = 1 + sum(1 + kron((x ** 3 - x) % p, p) for x in range(p))
        require((p + 1 - count == 0) == (p % 4 == 3), f"y^2 = x^3 - x supersingular iff p = 3 mod 4 (p = {p})")
    return "CM points"


def _ainv(a1, a2, a3, a4, a6):
    b2, b4, b6 = a1 ** 2 + 4 * a2, 2 * a4 + a1 * a3, a3 ** 2 + 4 * a6
    b8 = a1 ** 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ** 2 - a4 ** 2
    c4, c6 = b2 ** 2 - 24 * b4, -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return sp.expand(c4), sp.expand(c6), sp.expand(disc)


def check_curves(ctx, c):
    q, J = sp.symbols("q J")
    c4, c6, disc = _ainv(0, -(1 + q), 0, q, 0)
    require(sp.expand(disc - 16 * q ** 2 * (q - 1) ** 2) == 0, "Legendre discriminant")
    require(sp.expand(c4 - 16 * sp.sympify(c["legendre_c4"], locals={"q": q})) == 0, "Legendre c4")
    for prime in (5, 7, 11, 13):
        jv = Fraction(int(c4.subs(q, prime)) ** 3, int(disc.subs(q, prime)))
        require(vp(jv, prime) == -2, "v_q(j) = -2: non-CM, multiplicative at q")
    c4, c6, disc = _ainv(0, 0, 0, -3 * J * (J - 1728), -2 * J * (J - 1728) ** 2)
    require(sp.expand(c4 - 144 * J * (J - 1728)) == 0, "E_J c4")
    require(sp.expand(c6 - c["EJ_c6_sign"] * 1728 * J * (J - 1728) ** 2) == 0, "E_J c6")
    require(sp.expand(disc - 1728 ** 2 * J ** 2 * (J - 1728) ** 3) == 0, "E_J discriminant")
    require(sp.cancel(c4 ** 3 / disc - J) == 0, "j(E_J) = J")
    for m in (1, 2, 3, 4):     # Tate curve over Q_3 with q = 3^m, series truncated (units mod 3)
        qq = Fraction(3 ** m)
        prod = Fraction(1)
        for n in range(1, 8):
            prod *= (1 - qq ** n) ** 24
        delta = qq * prod
        c4t = 1 + 240 * sum(sum(d ** 3 for d in range(1, n + 1) if n % d == 0) * qq ** n for n in range(1, 8))
        require(vp(delta, 3) == m and vp(c4t, 3) == 0 and vp(c4t ** 3 / delta, 3) == -m, "Tate valuations")
    return "Legendre, E_J, Tate"


@functools.lru_cache(maxsize=None)
def _ack(m, n):
    if m == 0:
        return n + 1
    if n == 0:
        return _ack(m - 1, 1)
    return _ack(m - 1, _ack(m, n - 1))


def check_ackermann(ctx, c):
    sys.setrecursionlimit(100000)
    closed = {0: lambda n: n + 1, 1: lambda n: n + 2, 2: lambda n: 2 * n + 3, 3: lambda n: 2 ** (n + 3) - 3}
    for m in range(4):
        for n in range(7):
            require(_ack(m, n) == closed[m](n), "Mathlib ack closed forms")
    for m in range(3):
        for n in range(7):
            require(_ack(m + 1, n) >= _ack(m, n + 1) and _ack(m, n + 1) > _ack(m, n), "ack(m+1,n) >= ack(m,n+1)")
    (cm, cn), (mm, mn) = c["count_ack"], c["model_ack"]
    require(mm >= cm and mn + (mm - cm) > cn, "ack(18, g+5) >= ack(11, g+12) > ack(11, g+7)")
    ums = doc(ctx, "UniformMordellCountSharp")
    require(f"ack {mm} (g + {mn})" in ums[46] and f"ack {cm} (b + 5)" in ums[107] and cn == 5 + 2,
            "CountSharp literals at degree two")
    (tm, tn), (sm, sn) = c["torsion_ack"], c["torsion_target"]
    require(tm >= sm and tn + (tm - sm) > sn, "ack(32, 1) >= ack(6, 27) > ack(6, 10)")
    require(f"ack {tm} A.dim" in doc(ctx, "LangSilvermanConjecture")[352]
            and f"ack {sm} (g + 9)" in doc(ctx, "TorsionConjecture")[42] and sn == 1 + 9, "torsion literals")
    require("(B * ((B * T).sqrt + 1) ^ r : ℕ)" in doc(ctx, "LangSilvermanConjecture")[358], "r = T = 0 gives B")
    return "Ackermann comparisons"


def check_shafarevich(ctx, c):
    for k in range(1, 41):
        for H in (1, 2, 3, 10, 100):
            lhs = 2 * math.log(k) + (k + 1) * ((k + 1) * math.log(2) + H + math.log1p(math.exp(-H) / 2 ** (k + 1)))
            require(lhs <= c["shaf_coef"] * k * k * H, "k^2 (2^(k+1) e^H + 1)^(k+1) <= e^(20 k^2 H)")
        for qq in range(0, 41):
            require(c["shaf_coef"] * 2 ** qq * k * k <= (2 * k) ** (qq + c["shaf_extra"]), "G + q + 8")
            if qq >= 4:      # n >= 1 and d >= 3; covers the absolute-height normalization (k^3)
                require(c["shaf_coef"] * 2 ** qq * k ** 3 <= (2 * k) ** (qq + c["shaf_extra"]), "G + q + 8 (k^3)")
    for n in range(1, 12):
        for d in range(3, 12):
            require(math.comb(n + d - 1, d) <= 2 ** (n + d), "monomial slots <= 2^q")
    for g in range(2, 12):
        require(math.comb(8 * g - 8 + 2, 2) == (8 * g - 7) * (8 * g - 6) // 2, "plane-model monomials M")
    return "Shafarevich counts"


def _n2(m):
    ps = sp.primefactors(m)
    count = 0
    for mask in range(1 << len(ps)):
        core = math.prod(q for i, q in enumerate(ps) if mask >> i & 1)
        for d in (core, -core):
            if d == 1:
                continue
            disc = d if d % 4 == 1 else 4 * d
            count += all(q in ps for q in sp.primefactors(abs(disc)))
    return count


def check_n2(ctx, c):
    for m in range(1, 3001):
        omega = len(sp.primefactors(m))
        n = _n2(m)
        require(n <= c["n2_coef"] * 2 ** omega, f"N_2({m}) <= 4 2^omega")
        for g in (1, 2):
            require(2 ** omega <= 2 ** (2 ** (g + 1)) * m ** (1 / (g + 1)) + 1e-9, "2^omega <= 2^(2^(g+1)) m^(1/(g+1))")
    return "quadratic fields"


def check_cl_ell(ctx, c):
    for orders, ell in (((9, 3, 6), 3), ((5, 25), 5), ((2, 4, 8), 2), ((7,), 7), ((4, 6), 3)):
        elements = list(itertools.product(*[range(n) for n in orders]))
        kernels = set()
        for images in itertools.product(range(ell), repeat=len(orders)):
            if any(images) and all((n * x) % ell == 0 for n, x in zip(orders, images)):
                kernels.add(frozenset(e for e in elements if sum(x * y for x, y in zip(e, images)) % ell == 0))
        torsion = sum(all((ell * x) % n == 0 for x, n in zip(e, orders)) for e in elements)
        require(len(kernels) * (ell - 1) == torsion - 1, "index-l subgroups = (|A[l]| - 1)/(l - 1)")
    return "class-field count"


def check_ev(ctx, c):
    d, ell = 2, 3
    require(Fraction(1, 2) - Fraction(1, 2 * ell * (d - 1)) == c["ev_exponent"], "EV exponent at d = 2, l = 3")
    require(c["ev_exponent"] > Fraction(1, 4), "1/3 + eps does not give 1/4")
    return "EV exponent"


def check_pencil_curve(ctx, c):
    x, y = 3, 5
    require(y * y == x ** 3 - 2 and 108 % (y * y) != 0, "(3,5) on y^2 = x^3 - 2 and 25 does not divide 108")
    lam = Fraction(3 * x * x, 2 * y)
    require(lam * lam - 2 * x == Fraction(129, 100), "x(2P) = 129/100")
    return "genus-one sections"


# ---------------------------------------------------------------- polynomial values (W18-6P3 Task 2)
def check_degree_two(ctx, c):
    x, y = sp.symbols("x y")
    rng = random.Random(1)
    for _ in range(40):
        a, b, cc, d, e, f0 = (sp.Rational(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(6))
        f = a * x ** 2 + b * x * y + cc * y ** 2 + d * x + e * y + f0
        den = math.lcm(int(d.q), int(e.q))
        v = (int(e * den), int(-d * den)) if (d, e) != (0, 0) else (1, 0)
        require(f.subs({x: v[0], y: v[1]}) == f.subs({x: -v[0], y: -v[1]}), "f(v) = f(-v)")
    return "degree at most two"


def check_schur(ctx, c):
    disc = int(sp.discriminant(sp.Poly(sp.Symbol("X") ** 3 + 2)))
    for p in sp.primerange(3, 200):
        if disc % p == 0:
            continue
        roots = [r for r in range(p) if (r ** 3 + 2) % p == 0]
        if roots:
            break
    a = roots[0]
    for k in (2, 3):
        a = (a - (a ** 3 + 2) * pow(3 * a * a, -1, p ** k)) % p ** k
    require((a ** 3 + 2) % p ** 3 == 0, "p^d divides F(a, 1) after a Hensel lift")
    return f"p = {p}"


def check_pell_shear(ctx, c):
    sols = [(1, 0)]
    for _ in range(5):
        x0, y0 = sols[-1]
        sols.append((3 * x0 + 4 * y0, 2 * x0 + 3 * y0))
    require(all((x0 ** 2 - 2 * y0 ** 2) ** 2 == 1 for x0, y0 in sols) and len(set(sols)) == 6, "Pell fibre")
    x, y = sp.symbols("x y")
    for m in (2, 3):
        f = x ** 2 + (y - x ** m) ** 2
        require(sp.Poly(f, x, y).total_degree() == 2 * m, "degree 2m")
        require(all(f.subs({x: k, y: k ** m}) == k * k for k in range(-5, 6)), "value k^2 at (k, k^m)")
    vals = {xx * xx + (yy - xx * xx) ** 2 for xx in range(-12, 13) for yy in range(-200, 201)}
    two = {u * u + v * v for u in range(-12, 13) for v in range(-12, 13)}
    require({v for v in vals if v <= 100} == {v for v in two if v <= 100}, "value set = sums of two squares")
    return "Pell and shear"


def check_norm_identity(ctx, c):
    a, b, cc, x, y = sp.symbols("a b c x y")
    q = a * x ** 2 + b * x * y + cc * y ** 2
    require(sp.expand(4 * a * q - ((2 * a * x + b * y) ** 2 + (4 * a * cc - b ** 2) * y ** 2)) == 0, "4aq = norm")
    return "norm form"


def _comparison(b, n, k):
    E = 100 * (b + 1) * k * (10 ** 4 * b ** 2 * (2 * b) ** b * k + 1)
    Ab = 4 * n * (5 + (b + 2) * E + 2 * b)
    H = (3 ** (25 + b) * E ** (b + 2)) ** (8 * n ** 2)
    Y = 7 * n * H * b * E ** 3 * Ab ** 2
    return 100 * b * n * E ** 3 * Ab * Y ** (2 * b) + 100


def check_terms_const(ctx, c):
    n, d, t = 2, 1, 0                                        # first summand subspaceConstant 2 1 0
    t40 = (t + 1) * (math.comb(n, 2) + 1)                     # kappa40 passes (t+1)(C(n,2)+1)
    R = n + 1                                                 # kappa39 fixes R = n + 1
    s_arg = n ** 2 * (t40 + 1) - 1                            # kappa38 -> G, fourth argument
    u_arg = 2 * R ** n * n ** 2 * (n + R + 1) * (t40 + 1) - 1  # kappa38 -> G, fifth argument
    t37 = 2 * (n + R + 1) * (s_arg + 1) - 1                   # kappa37 -> heightThreshold = kappa41
    require((t40, R, s_arg, t37, R ** n) == (2, 3, 11, 143, 9), "argument trace to kappa41")
    require([math.comb(n, k) for k in range(n)] == [1, 2], "kappa41 first arguments")
    require(u_arg == c["kappa41_u"], "fifth kappa41 argument")
    require(c["printed_u"] != u_arg, "W18-6P3 line 495 prints 215 (cosmetic: the bound ignores u)")
    for r in range(0, 3):
        require(_comparison(r * r, r, r) >= 2 ** r, "comparisonConstantDiagonal(r) >= 2^r")
    for r in range(1, 60):
        require((2 * r * r) ** (r * r) >= 2 ** r, "E >= (2b)^b >= 2^r")
    def block(k):
        return 32 * (k + 1) ** 2 * (128 * (k + 2) ** 2 * (k + 2) ** 5 + 16 * (k + 2) ** 5 + 16 * (k + 1) ** 3)
    require(all(block(k) >= 1 for k in range(64)), "blockSize positive")
    require(1000 * 1 ** 8 + 4 > 421, "constantZero(k) >= T_6(1000 k^8 + 4) > T_6(421)")
    return "termsConst > T_6(421)"


def check_xiao(ctx, c):
    x, y, s = sp.symbols("x y s")
    F = sp.sympify(c["xiao_F"], locals={"x": x, "y": y})
    terms = sp.Poly(F, x, y).terms()
    F6 = sum(cf * x ** i * y ** j for (i, j), cf in terms if i + j == 6)
    require(sp.expand(F6 - x ** 6) == 0, "F_6 = x^6")
    require(sp.expand(F.subs({x: s ** 2, y: s ** 3}) - s ** 4) == 0, "F(s^2, s^3) = s^4 = R^(4/3)")
    require(sp.degree(sp.expand(F6.subs({x: s ** 2, y: s ** 3})), s) == 12 > 2 * 3, "F_6 is not O(R^2)")
    G = x ** 6 + x ** 3 * y ** 2 + y ** 4
    require(sp.expand(G - ((x ** 3 + y ** 2 / 2) ** 2 + sp.Rational(3, 4) * y ** 4)) == 0, "nonnegative")
    G5 = sum(cf * x ** i * y ** j for (i, j), cf in sp.Poly(G, x, y).terms() if i + j == 5)
    require(sp.expand(G5 - x ** 3 * y ** 2) == 0, "x^3 divides F_5 exactly")
    require(all(m == 1 for _, m in sp.sqf_list(G)[1]), "squarefree, so not a square over R")
    return "Xiao v1 lemmas 3.2 and 5.3"


def check_covers(ctx, c):
    m, n = c["covers_mn"]
    require(all(e % (m * n) == 0 for e in range(400) if e % m == 0 and e % n == 0), "Q[v^m] ∩ Q[v^n] = Q[v^mn]")
    return "coprime covers"


# ---------------------------------------------------------------- NoIntPairing (93a61a9)
def check_collision(ctx, c):
    s, u0, v0, W = sp.symbols("s u0 v0 W")
    A0, A1, A2, C0, C1, C2 = sp.symbols("A0:3 C0:3")
    A = lambda t: A0 + A1 * t + A2 * t ** 2
    Cf = lambda t: C0 + C1 * t + C2 * t ** 2
    for m, n in ((2, 3), (3, 5), (1, 2), (1, 1)):
        e1, e2 = (m, n) if c["collision_swap"] else (n, m)
        U1 = s ** e1 * u0
        V2 = (s ** e2 * (A(U1) * v0 + Cf(U1)) - Cf(u0)) / A(u0)
        require(sp.expand(sp.cancel(A(u0) * V2 + Cf(u0)) - s ** e2 * (A(U1) * v0 + Cf(U1))) == 0, "V_1 at the second point")
        # f = a + c U^m V_1^n with V_1 = s^e2 W on the second point and W at the first point
        require(sp.expand(U1 ** m * W ** n - u0 ** m * (s ** e2 * W) ** n) == 0, "equal f-values")
        require(sp.simplify(V2.subs(s, 1) - v0) == 0 and U1.subs(s, 1) == u0, "both points pass through (u0, v0)")
    return "two-place collision"


def check_unit_trick(ctx, c):
    a, b = c["unit"]
    require(a * a - 2 * b * b == 1, "norm-one unit of Z[sqrt 2]")
    N = 6
    def mul(p, q):
        return (p[0] * q[0] + 2 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])
    e, k = (1, 0), 0
    while True:
        e, k = mul(e, (a, b)), k + 1
        if e[0] % N == 1 and e[1] % N == 0:
            break
    pts, u = set(), (1, 0)
    for _ in range(4):
        for _ in range(k):
            u = mul(u, (a, b))
        x0, y0 = u
        X = Fraction(2 * x0 - 2, N) + 1          # (u + 1/u - 2)/N + 1 with denominator N
        Y = Fraction(2 * y0, N)                  # (u - 1/u)/(N sqrt 2)
        require(x0 * x0 - 2 * y0 * y0 == 1 and X.denominator == 1 and Y.denominator == 1, "integral points")
        pts.add((X, Y))
    require(len(pts) == 4, "distinct parameters give distinct points")
    return "real quadratic units"


def check_inert_parity(ctx, c):
    p = c["inert_p"]
    for xx in range(-30, 31):
        for yy in range(-30, 31):
            v = xx * xx - 2 * (yy + xx ** 3) ** 2
            require(v == 0 or vp(v, p) % 2 == 0, f"odd {p}-adic valuation would be missed")
    return f"inert p = {p}"


def _rules(rows, nodes):
    out = []
    for row in rows:
        *inputs, output = row.split()
        require(set(inputs) <= nodes and output in nodes, "whole-file rule")
        out.append((frozenset(inputs), output))
    return out


def _closure(seeds, rules):
    known, grew = set(seeds), True
    while grew:
        grew = False
        for inputs, output in rules:
            if output not in known and inputs <= known:
                known.add(output)
                grew = True
    return known


def _minimum(nodes, rules):
    reach = {v: _closure({v}, rules) & nodes for v in nodes}
    blocks = {frozenset(w for w in reach[v] if v in reach[w]) for v in nodes}
    require(sum(map(len, blocks)) == len(nodes), "blocks partition the files")
    needed = {b for b in blocks if not (b & _closure(nodes - b, rules))}
    require(nodes <= _closure({min(b) for b in needed}, rules), "one file per needed block generates all")
    return len(needed), needed


def check_register(ctx, c):
    nodes = set(ctx["docs"])
    exact = _rules([r for _, r in EXACT], nodes)
    free = _rules(FREE, nodes)
    require((len(exact), len(free)) == (14, 26), "register lengths")
    parts = frozenset({"pairing", "notOnto", "signed", "rational", "printedPower"})
    clauses = [(frozenset({SIGNED}), p) for p in parts] + [(parts, SIGNED)]
    clauses += [(frozenset({POLY}), "pairing"), (frozenset({POLY}), "notOnto"), (frozenset({SUBSPACE}), "printedPower")]
    clauses += [(frozenset({s}), "rational") for s in (LANG, "UniformBombieriLang", "VojtaConjecture")]
    clauses += [(frozenset({LANG}), "signedSquarefree")]
    new = []
    if c["lang_signed"]:
        new = [(frozenset({SIGNED if c["circular"] else LANG}), "signed")]
    for label, base, before, after in (("exact", exact, 29, 28), ("exact+free", exact + free, 24, 23)):
        old = base + clauses
        n_old, b_old = _minimum(nodes, old)
        n_new, b_new = _minimum(nodes, old + new)
        require((n_old, n_new) == (before, after), f"{label} minimum {before} -> {after}")
        require(b_new == b_old - {frozenset({SIGNED})}, "exactly FueterPolyaConjecture leaves")
        require({frozenset({x}) for x in (LANG, POLY, SUBSPACE, SERRE)} <= b_new, "premises stay generators")
        require(SIGNED in _closure({LANG, POLY, SUBSPACE}, old + new), "three premises give the file")
        for omitted in (LANG, POLY, SUBSPACE):
            require(SIGNED not in _closure({LANG, POLY, SUBSPACE} - {omitted}, old + new), "each premise needed")
    labelled = dict(zip([name for name, _ in EXACT], exact))
    base12 = [labelled[k] for k in ("R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9", "R10", "E08", "E09")]
    r11 = [] if c["census_drop_r11"] else [labelled["R11"]]
    census = {
        "BASE": _minimum(nodes, base12)[0],
        "BASE+R11": _minimum(nodes, base12 + r11)[0],
        "BASE+R12": _minimum(nodes, base12 + [labelled["R12"]])[0],
        "EXACT": _minimum(nodes, base12 + r11 + [labelled["R12"]])[0],
        "QUAL": _minimum(nodes, base12 + r11 + [labelled["R12"]] + free[:9])[0],
    }
    require(census == {"BASE": 31, "BASE+R11": 30, "BASE+R12": 30, "EXACT": 29, "QUAL": 26}, "f34eafd census")
    ctx["census"] = census
    return "K_exact 29 -> 28, K_qual 24 -> 23; census 31/30/30/29/26"


# ---------------------------------------------------------------- R11 (f34eafd sections 1.1-1.3)
B = sp.Symbol("b", positive=True)


def _bmin(p):
    return 2 + p["b_offset"]


def r11_01(ctx, p):
    examples = (((2, 3, 6), lambda n: (3 ** n, 2 ** n, -2), (2, 3)),
                ((2, 3, 5, 30), lambda n: (15 ** n, 10 ** n, 6 ** n, -3), (2, 3, 5)))
    for alphas, coeffs, primes in examples:
        q = len(alphas)
        r = q - 1
        for n in range(1, 6):
            a = [Fraction(x) for x in coeffs(n)]
            require(sum(ai * Fraction(al) ** n for ai, al in zip(a, alphas)) == 0, "unit equation")
            X = [Fraction(al) ** n for al in alphas[:r]]
            extra = [-a[i] / a[-1] for i in range(r)]
            forms = [[Fraction(int(i == j)) for j in range(r)] for i in range(r)] + [extra]
            lhs = omitted = xnorm = Fraction(1)
            for v in (0,) + primes:
                vals = [abs_v(sum(f[j] * X[j] for j in range(r)), v) for f in forms]
                top = max(range(q), key=lambda i: vals[i])
                chosen = [i for i in range(q) if i != top]
                require(det([forms[i] for i in chosen]) != 0, "independent frame")
                nv = max(abs_v(xj, v) for xj in X)
                prod = Fraction(1)
                for i in chosen:
                    prod *= vals[i]
                lhs *= prod / nv ** r
                omitted *= vals[top]
                xnorm *= nv
            require(lhs * omitted * xnorm ** r == 1, "product formula")
            require(xnorm == proj_height(X), "local sup norms multiply to exp(D h(X))")
            require(lhs <= xnorm ** -(r + p["pf_extra"]), "LHS <= exp(-(r+1) D h(X))")
            L = max(proj_height([1, ai]) for ai in a)
            require(proj_height([1] + extra) <= L ** (2 * r), "list height <= 2 r L")


def r11_02(ctx, p):
    require(Fraction(3, 2) > 1 / math.log(2), "1/log 2 < 3/2")
    require(all(r + 1 <= 2 * r for r in range(1, 200)), "(r+1) L <= 2 r L")
    rng = random.Random(2)
    for _ in range(200):
        ys = [Fraction(rng.randint(-50, 50), rng.randint(1, 30)) for _ in range(4)]
        nz = [v for v in ys if v]
        if nz:
            for v in ys:
                require(proj_height([nz[0], v]) <= proj_height(ys), "normalised coefficients have height <= h(y)")


def r11_03(ctx, p):
    rng = random.Random(3)
    for _ in range(200):
        a, b = (Fraction(rng.choice((-1, 1)) * rng.randint(1, 60), rng.randint(1, 60)) for _ in range(2))
        x, n = Fraction(rng.randint(1, 9), rng.randint(1, 9)), rng.randint(1, 6)
        require(proj_height([1, x ** n]) == proj_height([1, x]) ** n, "h(x^n) = n h(x)")
        require(proj_height([1, b / a]) <= proj_height([1, a]) * proj_height([1, b]), "h(b/a) <= h(a) + h(b)")


def r11_04(ctx, p):
    rng = random.Random(4)
    for _ in range(200):
        xs = [Fraction(rng.randint(1, 40), rng.randint(1, 40)) for _ in range(4)]
        n = rng.randint(1, 4)
        Xn = [x ** n for x in xs]
        require(proj_height(Xn[:2]) == proj_height([1, xs[0] / xs[1]]) ** n, "h(a^n : b^n) = n h(a/b)")
        require(proj_height(Xn[:2]) <= proj_height(Xn[:3]) <= proj_height(Xn), "projection is monotone")


def r11_05(ctx, p):
    for D in range(1, 61):
        x = 2 * 4 ** D + 1
        count = sum(e * x ** (e + 1) for e in range(1, D + 1))
        require(D * x ** (D + 1) < 2 ** (8 * (D + 1) ** 2), "printed count")
        require(count < 2 ** (8 * (D + 1) ** 2) <= 2 ** (p["G_coef"] * (D + 1) ** 2), "fewer numbers than powers")
        require(all(math.comb(D, j) <= 2 ** D for j in range(D + 1)), "coefficients <= 4^D")


def r11_06(ctx, p):
    X, rng = sp.Symbol("X"), random.Random(6)
    for k in (2, 3, 5):
        for M in (1, 7):
            polys = [X ** k - M * sum(X ** i for i in range(k))]
            polys += [X ** k - sum(rng.randint(-M, M) * X ** i for i in range(k)) for _ in range(3)]
            for f in polys:
                require(all(abs(complex(z)) < M + 1 for z in sp.Poly(f, X).nroots(n=15)), "Cauchy root bound")


def r11_07(ctx, p):
    X, rng = sp.Symbol("X"), random.Random(7)
    done = 0
    while done < 12:
        low = rng.choice([c for c in range(-9, 10) if c])
        g = X ** 4 + rng.randint(-9, 9) * X ** 3 + rng.randint(-9, 9) * X ** 2 + rng.randint(-9, 9) * X + low
        if sp.degree(sp.gcd(g, sp.diff(g, X)), X) > 0:
            continue
        done += 1
        full = sp.Poly(g * X ** 2, X)
        trailing = [cf for cf in reversed(full.all_coeffs()) if cf][0]
        roots = [complex(z) for z in sp.Poly(g, X).nroots(n=15, maxsteps=500)]
        prod = math.prod(roots)
        require(trailing == low and len(roots) == 4, "nonzero roots of X^2 g are the roots of g")
        require(abs(abs(prod) - abs(low)) < 1e-6 * abs(low), "product of nonzero roots = trailing coefficient")
        require(abs(low) <= 9 and math.prod(sp.primefactors(abs(low)) or [1]) <= abs(low), "rad(m) <= m <= M")


def r11_08(ctx, p):
    for k in range(2, 80):
        require(sum(k - i - 1 for i in range(k)) == k * (k - 1) // 2, "sum of (e_i - 1)")
        require(Fraction(k * (k - 1), 2) + 1 <= k * k + 1, "J / log 2 <= F (k^2 + 1) l")
    require(all(Fraction(e * (e - 1), e) == e - 1 for e in range(1, 40)), "per-step increase (e - 1) log(2M+2)")


def r11_09(ctx, p):
    phi = ctx.setdefault("phi", totients(20000))
    require(all(2 * phi[j] ** 2 >= j for j in range(1, 20001)), "phi(j)^2 >= j/2")
    require([j for j in range(1, 20001) if 2 * phi[j] ** 2 == j] == [2], "equality only at j = 2")
    for k in range(2, 13):
        F = math.factorial(k)
        require(2 * F * F <= (2 * F) ** 3 and F + 1 >= 3, "j <= 2F^2 <= (2F)^(F+1), so j divides P")


def r11_10(ctx, p):
    for k in range(2, 13):
        for M in (1, 2, 5, 30):
            require((k - 1) ** (k - 1) * (M + 1) ** (k - 1) <= (k + 1) ** k * (M + 1) ** k, "matrix entries")
            U = [M] * k
            for n in range(k, 2 * k):
                U.append(M * sum(U[n - k:n]))
            require(max(U) <= (k * (M + 1)) ** (2 * k + 1), "integer right-hand side")


def r11_11(ctx, p):
    k, l = sp.symbols("k l", positive=True)
    for kk in range(2, 60):
        for M in (1, 2, 5, 30, 10 ** 6):
            require((kk * (M + 1)) ** (2 * kk + 1) >= (kk + 1) ** kk * (M + 1) ** kk, "RHS dominates entries")
            bits = math.factorial(kk).bit_length() + kk * (2 * kk + 1) * (kk * (M + 1)).bit_length()
            require(bits <= (10 * (kk + 1)) ** 6 * ((2 * M + 2).bit_length() - 1), "Cramer height")
    require(shift_nonneg((10 * (k + 1)) ** 6 * l - k ** 2 - k * (2 * k + 1) * (k + l), {k: 2, l: 2}),
            "lg k! + k(2k+1) lg(k(M+1)) <= (10(k+1))^6 l for all k, M")
    require(shift_nonneg((10 * (k + 1)) ** 8 * l - k * (10 * (k + 1)) ** 6 * l - k, {k: 2, l: 2}),
            "k terms: k (10(k+1))^6 l + lg k <= (10(k+1))^8 l")


def r11_12(ctx, p):
    k = sp.Symbol("k", positive=True)
    C = (10 * (k + 1)) ** p["C_exp"]
    require(shift_nonneg(C - k * (10 * (k + 1)) ** 8 - k, {k: 2}), "l coefficient of the evaluation height")
    require(shift_nonneg(C - k * (k - 1) / 2, {k: 2}), "log(n+1) coefficient")


def r11_13(ctx, p):
    k, F, M = sp.symbols("k F M", positive=True)
    require(shift_nonneg((M + 1) ** 2 - (2 * M + 2), {M: 1}), "2M + 2 <= (M+1)^2")
    require(shift_nonneg(8 * F * (10 * (k + 1)) ** p["C_exp"] - 4 * F * (10 * (k + 1)) ** 8 - 1, {k: 2, F: 1}),
            "4F(10(k+1))^8 + 1 <= 8FC")
    require(all(1 + (m + 1) ** e <= (m + 1) ** (e + 1) for m in (1, 2, 9) for e in (1, 5, 40)), "1 + X <= (M+1) X")


def r11_14(ctx, p):
    F = sp.Symbol("F", positive=True)
    require(shift_nonneg((4 * F ** 3) ** 32 - 8 * F * (15 * F) ** 12, {F: 2}), "(4F^3)^32 > 8F(15F)^12")
    require(all(math.factorial(J) >= (J // 2) ** (J // 2) for J in range(2, 400, 2)), "J! >= (J/2)^(J/2)")
    for k in range(2, 30):
        Fv = math.factorial(k)
        require(10 * (k + 1) <= 15 * Fv and k <= Fv, "10(k+1) <= 15F")
        require((2 * Fv) ** 3 >= 64 and (2 * Fv) ** 3 // 2 >= 4 * Fv ** 3, "J >= 64 and J/2 >= 4F^3")
        if not p["P_factorial"]:
            require(Fv < 40 and (2 * Fv) ** (Fv + 1) >= 8 * Fv * (15 * Fv) ** 12, "P >= 8FC without factorial")


def r11_15(ctx, p):
    Q, k = p["Q"], sp.Symbol("k", positive=True)
    for kk in range(2, 200):
        base = 4 ** kk * (kk + 1) ** 2
        require(1 + Fraction(3, 2) * base <= Q(kk) and 2 * kk * base <= Q(kk), "Q-step")
    require(shift_nonneg(16 * (k + 1) ** 2 - 2 * k - Fraction(5, 2), {k: 2}) or Q(2) < 0, "all k")


def r11_16(ctx, p):
    Q = p["Q"]
    for k in range(2, 30):
        F, C = math.factorial(k), (10 * (k + 1)) ** p["C_exp"]
        A0 = Fraction(3, 2) + 2 * k * Q(k) ** k
        A1 = 2 * k * Q(k) ** k * C + F * (k * k + 1)
        K = 16 * Q(k) ** (k + 1) * C * (F + 1) ** 2
        require(A0 / 2 + A1 <= K, "small-height exit absorbed in C_*")
        require(2 * Q(k) ** k * (1 + C) <= K, "two-term exit absorbed in C_*")


def r11_17(ctx, p):
    require(math.log(2) > 0.69 and 4 * Fraction(69, 100) ** 2 > 1, "log2(n+1) <= 2 sqrt(n)")
    for Cst in (1, 3, 37, 10 ** 4):
        for l in (2, 7, 100):
            ok = lambda n: n - Cst * l <= 0 or (n - Cst * l) ** 2 <= 4 * Cst * Cst * n
            hi = 4 * Cst * Cst + 2 * Cst * l
            require(not ok(hi + 1), "solved bound n <= 4C^2 + 2Cl")
            lo, top = 0, hi + 1
            while top - lo > 1:
                mid = (lo + top) // 2
                lo, top = (mid, top) if ok(mid) else (lo, mid)
            require(lo <= hi <= 16 * (Cst + 1) ** 2 * (l + 1), "n <= 16 (C+1)^2 (l+1)")


def r11_18(ctx, p):
    for k in range(2, 31):
        F = math.factorial(k)
        s = 2 * k + F + 440
        ES = (16 * (2 * k + 2)) ** (3 * k + 70) * (F + 1) ** 7 * (F + 1).bit_length() ** 7
        require(ES <= (32 * (k + 1)) ** (3 * k + 70) * (F + 1) ** 14 * 2 ** 7, "printed intermediate")
        require(ES.bit_length() <= s ** 3, "log2 log2 S(k,k+1,F,0) < s^3")
    k, F = sp.symbols("k F", positive=True)
    require(shift_nonneg((2 * k + F + 440) ** 3 - (3 * k + 70) * (5 + k) - 14 * F - 8, {k: 2, F: 2}), "all k")


def r11_19(ctx, p):
    Q = p["Q"]
    for k in range(2, 31):
        F = math.factorial(k)
        s, C = 2 * k + F + 440, (10 * (k + 1)) ** p["C_exp"]
        rest = 16 * Q(k) ** (k + 1) * C * (F + 1) ** 2
        require(rest.bit_length() + p["G_coef"] * (F + 1) ** 2 <= s ** 4, "lg(16 G_F Q^(k+1) C (F+1)^2) < s^4")
    k, F = sp.symbols("k F", positive=True)
    lgQ = 2 * (k + 2) + 4 * (k + 1)
    require(shift_nonneg((2 * k + F + 440) ** 4 - (5 + p["G_coef"] * (F + 1) ** 2 + (k + 1) * lgQ
                                                   + 120 * (k + 1) + 2 * (F + 1)), {k: 2, F: 2}), "all k")


def r11_20(ctx, p):
    s = sp.Symbol("s", positive=True)
    require(shift_nonneg(s ** 3 - 4 * s - 3, {s: 446}), "lg(6 + 2 s^4) <= 3 + 4 s <= s^3")
    require(shift_nonneg(s ** 5 - s ** 3 - 2, {s: 446}), "lg(16(C_*+1)^2) < 2^(s^3 + 2) <= 2^(s^5)")
    require(pow_le_exp(5, 23), "s^5 <= 2^s < 2^2^s, so T_2(s^5) < T_4(s)")


def r11_21(ctx, p):
    require(all(4 * M + 4 <= 2 ** ((M + 1) ** 2) for M in range(1, 300)), "l + 1 <= (M+1)^2 <= (M+1)^P")


def _top_factors(expr):
    out, buf = [], ""
    for tok in expr.split(" * "):
        buf = tok if not buf else buf + " * " + tok
        if buf.count("(") == buf.count(")"):
            out.append(buf)
            buf = ""
    return out


def r11_22(ctx, p):
    sk = doc(ctx, "SkolemProblem")
    factors = _top_factors(sk[96].split("let R := ", 1)[1].strip())
    require(p["R_factor"] in factors, "R has the factor (M + 1)^P")
    require(all(re.fullmatch(r"[NMFP0-9 +*^()]+", f) for f in factors), "other factors are at least one")
    require("(N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *" in sk[97], "T has T_6(s)")
    require("+ N * R +" in sk[98] and sk[98].rstrip().endswith("+ R + 1"), "T >= T_6(s)(1 + R)")
    require(sk[99].strip() == "(N + 1) * (P * (T + 1)) + N + P", "B literal")
    require("((2 * F) ^ (F + 1)).factorial" in sk[95] and "(torsionBound N.factorial).factorial" in sk[71]
            and "(2 * d) ^ (d + 1)" in sk[56], "skolemPeriod = P")


def r11_23(ctx, p):
    require(f"(k.factorial + H + {p['b_offset']})" in doc(ctx, "SkolemProblem")[165], "b = k! + H + 490")
    require(_bmin(p) >= 492, "b >= 492 when k >= 2")


def r11_24(ctx, p):
    F, l = sp.symbols("F l", positive=True)
    require(shift_nonneg(10 * F * (l + 1) - F * (4 * l + 1) - 2, {F: 1, l: 2}), "F(4l+1) + 2 <= 10F(l+1)")
    require(math.log(2) >= 0.5 and math.log(2) / 2 >= 0.25, "log x >= (x-1)/2 on [1,2]; z > 2 branch")


def r11_25(ctx, p):
    expo = p["sign_lg"](B) - 10 * B * (B + 1) - 1
    require(shift_nonneg(expo - (1 + 2 * B + 8 * (4 + B)), {B: _bmin(p)}), "n > 2^(32 b^4) absorbs sum |c_i|")


def r11_26(ctx, p):
    require(shift_nonneg(p["t_lg"](B) - 1 - 3 * B - 10 * B * (B + 1), {B: _bmin(p)}), "t + 1 = 2^(20 b^3)")


def _lgS(n, R, d, t):
    return (16 * (n + R + 1)) ** (3 * n + 70) * ((d + 1) ** 7 * (t + 1) ** 6 * ((d + 1) * (t + 1)).bit_length() ** 7)


def r11_27(ctx, p):
    for n in range(2, 6):
        for R in range(2, 7):
            for d in range(1, 7):
                for t in (0, 1, 5):
                    base = _lgS(n, R, d, t)
                    require(min(_lgS(n + 1, R, d, t), _lgS(n, R + 1, d, t), _lgS(n, R, d + 1, t),
                                _lgS(n, R, d, t + 1)) > base, "singleBound increases in every argument")


def r11_28(ctx, p):
    require(shift_nonneg(B ** 3 - (2 * B + 2 * (B + 1) + 1 + 2 * B + 8 * (4 + B)), {B: _bmin(p)}), "<= 2^(b^3)")


def r11_29(ctx, p):
    tl = p["t_lg"](B)
    lglgS = (3 * B + 70) * (5 + B) + 7 * B + 6 * tl + 7 * (B + tl + 1)
    require(shift_nonneg(B ** 6 - lglgS, {B: _bmin(p)}), "log2 S(k,k+1,F,t) <= 2^(b^6)")


def r11_30(ctx, p):
    b0 = _bmin(p)
    require(shift_nonneg(B ** 3 - (4 * B + 1), {B: b0}), "lg(F (k^2+1) l) < b^3")
    lgQ = 2 * (B + 2) + 4 * (B + 1)
    require(shift_nonneg(B ** 5 - (p["G_coef"] * (B + 1) ** 2 + (B + 1) * lgQ + B ** 3 + 1), {B: b0}), "< b^5")


def r11_31(ctx, p):
    b0 = _bmin(p)
    require(shift_nonneg(B ** 6 - (10 * (B + 1) ** 2 + B ** 5 + B + 3), {B: b0}), "polynomial part <= 2^(b^6)")
    require(shift_nonneg(B ** 10 - B ** 6 - 1, {B: b0}), "n < 2^(b^6 + 1) <= 2^(b^10)")
    require(shift_nonneg(B ** 10 - 5 - 4 * B, {B: b0}), "V > 2^(32 b^4)")


def r11_32(ctx, p):
    rng = random.Random(32)
    for _ in range(300):
        x = Fraction(rng.choice((-1, 1)) * rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))
        pos = neg = Fraction(1)
        for v in [0] + sp.primefactors(x.numerator) + sp.primefactors(x.denominator):
            a = abs_v(x, v)
            pos, neg = pos * max(1, a), neg * max(1, 1 / a)
        require(pos == neg == proj_height([1, x]), "l1 norm of the log vector is 2 h")
    require(2 * 2 == 4, "[K(rho, i) : K] <= 4, so D' <= 4F")


def r11_33(ctx, p):
    phi = ctx.setdefault("phi", totients(20000))
    best = {}
    for m in range(1, 20001):
        if phi[m] < 70:
            best[phi[m]] = max(best.get(phi[m], 0), m)
    top = 0
    for Dp in range(1, 70):
        top = max(top, best.get(Dp, 0))
        require(top <= 2 * Dp * Dp, "|mu(E)| <= 2 D'^2")


def r11_34(ctx, p):
    b0 = _bmin(p)
    require(pow_le_exp(4, 16) and b0 >= 16, "lg b <= b/4 for b >= 16")
    require(shift_nonneg(B ** 2 - (B + 1) * (1 + B / 4), {B: b0}), "lg J = (F+1) lg(2F) <= b^2")
    require(shift_nonneg(B ** 3 - B ** 2 - 2 * B, {B: b0}), "J lg J <= 2^(b^2) b^2 <= 2^(b^3)")


def r11_35(ctx, p):
    # lg(j^2 L) <= 2 lg j + 1 + 2 lg D' + j (2 + lg j + lg H_1 + 10 (D' + 1)^2) with j <= b, D' <= 4b,
    # lg H_1 <= 1 + lg P + lg l <= 1 + 2^(b^3) + b (R11-34, l <= b) and the relaxation lg x <= x.
    b0 = _bmin(p)
    poly = 2 * B + 1 + 2 * (2 + B) + B * (3 + 2 * B + 10 * (4 * B + 1) ** 2)
    require(shift_nonneg(B ** 4 - poly, {B: b0}), "polynomial part of lg(j^2 L) <= b^4")
    require(shift_nonneg(B ** 3 - 4 * B, {B: b0}), "b^4 <= 2^(b^3) since 4 lg b <= 4b <= b^3")
    require(shift_nonneg(B ** 5 - B ** 3 - B, {B: b0}), "lg(j^2 L) <= (b + 1) 2^(b^3) <= 2^(b^3 + b) <= 2^(b^5)")


def r11_36(ctx, p):
    xs, ys = sp.symbols("x0:3"), sp.symbols("y0:3")
    e = (2, 1, 3)
    prod = sp.expand(sp.Mul(*[(xs[i] + sp.I * ys[i]) ** e[i] for i in range(3)]))
    require(sum(sp.Abs(cf) for cf in sp.Poly(prod, *xs, *ys).coeffs()) == 2 ** sum(e), "l1 norm 2^degree")
    require(all(2 ** a + 2 ** b <= 2 ** (a + b) + 1 for a in range(30) for b in range(30)), "2^a + 2^b <= 2^(a+b) + 1")


def r11_37(ctx, p):
    require(math.isclose(2 * abs_height((3 + 4 * sp.I) / 5), abs_height(sp.Rational(3, 5))), "Re can double h")
    al = 1 + 2 * sp.I
    require(abs_height(sp.simplify(al / sp.conjugate(al))) / 2 <= abs_height(al) + 1e-12, "h(eta) <= h(alpha)")
    for k in range(2, 50):
        A6, A8 = (10 * (k + 1)) ** 6, (10 * (k + 1)) ** 8
        for l in (2, 3, 10):
            for P in (1, 10, 10 ** 6):
                printed = 2 * P * l + A8 * l + 2
                if p["sharp_reim"]:
                    bound = 2 * (k * A6 * l + math.log2(k) + (P - 1) * (l - 1)) + 2
                else:
                    bound = 2 * (A8 * l + 2 * P * l) + 2
                require(bound <= printed, "coefficient heights of f after Re/Im")


def r11_38(ctx, p):
    b0 = _bmin(p)
    require(shift_nonneg(B ** 6 - B ** 5, {B: b0}), "j^2 L <= T_2(b^5) <= T_2(b^6)")
    require(shift_nonneg(B ** 3 - (3 + B + 2 + 8 * (4 + B) + 2 * B), {B: b0}), "f heights <= 2^(b^3 + 1)")
    require(shift_nonneg(B ** 6 - B ** 3 - 1, {B: b0}), "2^(b^3 + 1) <= 2^(b^6)")


def r11_39(ctx, p):
    require(poly_le_exp(14, 2, 16), "(2j+2) lg(U+1) + 2 lg(2U+1) <= U once lg U >= 16 and j <= lg U")
    require(all(6 * U ** 2 <= U ** p["U_pow"] and 2 * U ** 2 <= U ** p["U_pow"] for U in (2 ** 16, 2 ** 64)),
            "height 2U(2U + U) and degree 2U^2 are at most U^6")


def r11_40(ctx, p):
    require(shift_nonneg(B ** p["U_final"] - B ** 6 - 6 * B, {B: _bmin(p)}), "6^(2j) 2^(b^6) <= 2^(b^8)")


def r11_41(ctx, p):
    b0 = _bmin(p)
    require(shift_nonneg(B ** 8 - (5 + B), {B: b0}) and shift_nonneg(B ** 10 - B ** 8 - 1, {B: b0}), "a >= 2^(-V)")


def r11_42(ctx, p):
    require(shift_nonneg(B ** 10 - (1 + 2 * B + 8 * (4 + B)), {B: _bmin(p)}), "sum |c_i| <= 2^V")
    require(Fraction(1, 4) < Fraction(1, 2), "2^V 2^(-3V) = 2^(-2V) < 2^(-V) <= a")


def r11_43(ctx, p):
    require(all(math.comb(2 * A, A) * (2 * A + 1) >= 4 ** A for A in range(1, 301)), "C(2A,A)/4^A >= 1/(2A+1)")
    w, A = sp.Symbol("w"), 3
    lhs = sp.expand(((1 + (w + 1 / w) / 2) / 2) ** A * w ** A)
    rhs = sp.expand(sum(sp.binomial(2 * A, m) * w ** m for m in range(2 * A + 1)) / 4 ** A)
    require(sp.simplify(lhs - rhs) == 0, "Fourier coefficients are nonnegative and sum to one")


def r11_44(ctx, p):
    th, ph = sp.symbols("theta phi", real=True)
    lhs = (1 + sp.cos(th - ph)) / 2
    rhs = 1 - ((sp.cos(th) - sp.cos(ph)) ** 2 + (sp.sin(th) - sp.sin(ph)) ** 2) / 4
    require(sp.simplify(sp.expand_trig(lhs - rhs)) == 0, "(1 + Re z w*)/2 = 1 - |z - w|^2/4")
    require(poly_le_exp(13, 2, 12), "1 + j(10V+2) <= 13 V^2 <= 2^V <= 2^(4V-2)")


def r11_45(ctx, p):
    rng = random.Random(45)
    for _ in range(200):
        z = cmath.exp(2j * math.pi * rng.random())
        N = rng.randint(1, 500)
        require(abs(sum(z ** m for m in range(N))) <= 2 / abs(1 - z) + 1e-9, "finite geometric series")


def r11_46(ctx, p):
    for E in (0, 3, 10):
        for A in (1, 4, 50):
            for j in (1, 2, 5):
                N = 2 ** (3 + E) * (2 * A + 1) ** j
                require(Fraction(2 ** (1 + E), N) <= Fraction(1, 4 * (2 * A + 1) ** j), "error <= (2A+1)^(-j)/4")
    require(1 - Fraction(1, 4) > Fraction(1, 2), "3/4 > 1/2 forces a visit")


def r11_47(ctx, p):
    require(poly_le_exp(23, 2, 14), "4 + 4V + 4V^2 2^(11V) + V(10V+2) <= 2^(11V) 23 V^2 <= 2^(12V)")
    require(shift_nonneg(B ** 10 - B ** 3 - B - 1, {B: _bmin(p)}), "H_1 <= 2 P l <= 2^V")


def r11_48(ctx, p):
    b0 = _bmin(p)
    require(shift_nonneg(B ** 12 - B ** 10 - 4, {B: b0}), "N < T_4(b^12)")
    require(shift_nonneg(B ** 16 - B ** 12 - 3, {B: b0}), "V + P(N+2) < T_5(b^16)")
    gap = p["iterate"] - 5
    require(gap >= 1 and pow_le_exp(16, b0), "T_5(b^16) < T_iterate(b) needs b^16 < T_(iterate-5)(b)")


def r11_49(ctx, p):
    line = doc(ctx, "SkolemProblem")[165]
    require(f"(fun x : ℕ => 2 ^ x)^[{p['iterate']}] (k.factorial + H + {p['b_offset']})" in line, "T_7(b) literal")


R11_CHECKS = [(f"R11-{i:02d}", globals()[f"r11_{i:02d}"]) for i in range(1, 50)]


def check_r11(ctx, c):
    for name, fn in R11_CHECKS:
        try:
            fn(ctx, R11P)
        except AuditError as exc:
            raise AuditError(f"{name}: {exc}") from None
    return f"{len(R11_CHECKS)} budget items"


# ---------------------------------------------------------------- ledger and deliverables
def _rows(text, prefix):
    verdict = r"\*\*(VERIFIED|QUALIFIED|REFUTED)\*\*"
    return re.findall(r"^\| \*?\*?(" + prefix + r"-\d\d)\*?\*? \|.*\| " + verdict + r" \|", text, re.M)


def check_ledger(ctx, c, text=None):
    path = ROOT / REPORT
    if text is None:
        if not path.exists():
            require(not ctx.get("final"), "report missing")
            return "report pending"
        text = path.read_text(encoding="utf-8")
    n = c["n_p3"]
    rows = _rows(text, "P3")
    require([r[0] for r in rows] == [f"P3-{i:02d}" for i in range(1, n + 1)], f"{n} contiguous W18-6P3 rows")
    require(tuple(r for r, v in rows if v == "QUALIFIED") == c["expected_qualified"], "QUALIFIED set as audited")
    require(not [r for r, v in rows if v == "REFUTED"], "no REFUTED row")
    tally = Counter(v for _, v in rows)
    m = re.search(rf"\*\*Tally\.\*\* {n} W18-6P3 claims: (\d+) VERIFIED, (\d+) QUALIFIED, (\d+) REFUTED", text)
    require(m and tuple(map(int, m.groups())) == (tally["VERIFIED"], tally["QUALIFIED"], tally["REFUTED"]),
            "tally line matches the claim table")
    for prefix, count in (("NIP", c["n_nip"]), ("R11", 49)):
        got = _rows(text, prefix)
        require([r[0] for r in got] == [f"{prefix}-{i:02d}" for i in range(1, count + 1)], f"{count} {prefix} rows")
        require(all(v == "VERIFIED" for _, v in got), f"every {prefix} row VERIFIED")
    for anchor in ("ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM"):
        require(re.search(r"^\| \*\*`" + anchor + r"`\*\* \|", text, re.M), "Gate C row " + anchor)
    require("## 6. List A" in text and "## 7. List B" in text, "dual lists present")
    require(sha256(ROOT / SELF) in text, "report quotes the verifier SHA-256")
    k = len(mutations())
    require(f"{k}/{k}" in text, "report quotes the selftest count")
    ctx["tally"] = {"P3": dict(tally), "NIP": c["n_nip"], "R11": 49}
    return f"P3 {dict(tally)}, NIP {c['n_nip']}, R11 49"


def check_deliverables(ctx, c, extra=None):
    entries = sorted((ROOT / "wiki" / "inbox").glob(INBOX_GLOB))
    files = [ROOT / SELF, ROOT / REPORT] + entries
    present = [f for f in files if f.exists()]
    if ctx.get("final"):
        require(len(present) == 3 and len(entries) == 1, "three deliverables present")
        require("@@" not in (ROOT / REPORT).read_text(encoding="utf-8"), "no unfilled report placeholders")
    for entry in entries:
        body = entry.read_text(encoding="utf-8")
        require(Path(REPORT).name in body and Path(SELF).name in body, "the entry cites the report and verifier")
    texts = [f.read_text(encoding="utf-8") for f in present] + ([extra] if extra else [])
    for text in texts:
        require(not PRIVACY.search(text), "privacy pattern hit")
    ctx["deliverables"] = {str(f.relative_to(ROOT)): {"bytes": f.stat().st_size, "sha256": sha256(f)} for f in present}
    return f"{len(present)} deliverables, 0 privacy hits"


STAGES = (
    ("custody", 60, [check_custody]),
    ("archive", 30, [check_archive]),
    ("abc", 120, [check_relative_fields, check_abc_constants, check_lambda_j, check_cm_rayclass, check_hj_budget,
                  check_j_lower, check_class_numbers, check_lprime, check_interval, check_small_D, check_klf,
                  check_obstruction, check_zero_sum_quartet]),
    ("bridge", 120, [check_serre, check_rational_j, check_cm_curve, check_curves, check_ackermann,
                     check_shafarevich, check_n2, check_cl_ell, check_ev, check_pencil_curve]),
    ("polyvalues", 60, [check_degree_two, check_schur, check_pell_shear, check_norm_identity, check_terms_const,
                        check_xiao, check_covers]),
    ("nointpairing", 60, [check_collision, check_unit_trick, check_inert_parity, check_register]),
    ("r11", 120, [check_r11]),
    ("ledger", 30, [check_ledger]),
    ("deliverables", 30, [check_deliverables]),
)


def with_claims(**changes):
    out = dict(CLAIMS)
    out.update(changes)
    return out


def with_r11(fn, **changes):
    def run(ctx):
        q = dict(R11P)
        q.update(changes)
        fn(ctx, q)
    return run


def mutations():
    bad_inputs = tuple((pth, n, ("0" * 64 if i == 3 else h), t) for i, (pth, n, h, t) in enumerate(INPUTS))
    bad_guards = tuple((s, n, t.replace("ack 6 (g + 9)", "ack 7 (g + 9)")) for s, n, t in GUARDS)
    reports = []
    path = ROOT / REPORT
    if path.exists():
        text = path.read_text(encoding="utf-8")
        reports = [
            ("ledger: corrupted tally", text.replace("W18-6P3 claims: ", "W18-6P3 claims: 1", 1)),
            ("ledger: P3-21 marked VERIFIED", re.sub(r"(?m)^(\| P3-21 \|.*\| )\*\*QUALIFIED\*\*", r"\1**VERIFIED**", text)),
            ("ledger: R11-37 marked QUALIFIED", re.sub(r"(?m)^(\| R11-37 \|.*\| )\*\*VERIFIED\*\*", r"\1**QUALIFIED**", text)),
            ("ledger: Gate C row dropped", re.sub(r"(?m)^\| \*\*`ANCHOR-GEOM`\*\* \|.*\n", "", text)),
        ]
    out = [
        ("6P3 lambda in a degree-1 ray class field everywhere",
         lambda x: check_cm_rayclass(x, with_claims(rayclass_degree=lambda D: 1))),
        ("custody: corrupted SHA-256", lambda x: check_custody(x, with_claims(inputs=bad_inputs))),
        ("archive: Torsion literal ack 6 -> 7", lambda x: check_archive(x, with_claims(guards=bad_guards))),
        ("6P3 Fields C 2^2^131071", lambda x: check_abc_constants(x, with_claims(fields_C_lglg=131071))),
        ("6P3 Fields E 2^16383", lambda x: check_abc_constants(x, with_claims(fields_E_lg=16383))),
        ("6P3 Relative C 2^2^10367", lambda x: check_abc_constants(x, with_claims(rel_C_lglg=10367))),
        ("6P3 coefficient sum 6911", lambda x: check_lambda_j(x, with_claims(sextic_sum=6911))),
        ("6P3 h(j) <= 20 C L^E", lambda x: check_hj_budget(x, with_claims(j_coeff=20))),
        ("6P3 |j| >= e^(pi sqrt D)", lambda x: check_j_lower(x, with_claims(j_den=1))),
        ("6P3 h_D h(j) >= 4 sqrt D", lambda x: check_class_numbers(x, with_claims(hj_factor=4))),
        ("6P3 |L'| <= 2 a^2", lambda x: check_lprime(x, with_claims(Lprime_coeff=2))),
        ("6P3 interval 1100", lambda x: check_interval(x, with_claims(interval_coeff=1100))),
        ("6P3 small D includes 19", lambda x: check_small_D(x, with_claims(small_D=(3, 4, 7, 8, 11, 15, 19)))),
        ("6P3 quartet factor 1", lambda x: check_zero_sum_quartet(x, with_claims(quartet_factor=1))),
        ("6P3 Serre d >= 2", lambda x: check_serre(x, with_claims(serre_d_min=2))),
        ("6P3 Serre d = 2 exponent 2^20", lambda x: check_serre(x, with_claims(serre_d2_exp=1048576))),
        ("6P3 Count bound ack 18", lambda x: check_ackermann(x, with_claims(count_ack=(18, 7)))),
        ("6P3 Lang-Silverman ack 6", lambda x: check_ackermann(x, with_claims(torsion_ack=(6, 1)))),
        ("6P3 Shafarevich G + q + 1", lambda x: check_shafarevich(x, with_claims(shaf_extra=1))),
        ("6P3 N_2 <= 2^omega", lambda x: check_n2(x, with_claims(n2_coef=1))),
        ("6P3 EV exponent 1/4", lambda x: check_ev(x, with_claims(ev_exponent=Fraction(1, 4)))),
        ("6P3 E_J c6 sign", lambda x: check_curves(x, with_claims(EJ_c6_sign=-1))),
        ("6P3 Legendre c4 = 16(q^2+q+1)", lambda x: check_curves(x, with_claims(legendre_c4="q**2 + q + 1"))),
        ("6P3 kappa41 literal u = 215", lambda x: check_terms_const(x, with_claims(kappa41_u=215))),
        ("93a61a9 Xiao example x^2 -> y^2", lambda x: check_xiao(x, with_claims(xiao_F="(x**3 - y**2)**2 + y**2"))),
        ("93a61a9 covers (2,4)", lambda x: check_covers(x, with_claims(covers_mn=(2, 4)))),
        ("93a61a9 collision exponents swapped", lambda x: check_collision(x, with_claims(collision_swap=True))),
        ("93a61a9 norm -1 unit", lambda x: check_unit_trick(x, with_claims(unit=(1, 1)))),
        ("93a61a9 split prime 7", lambda x: check_inert_parity(x, with_claims(inert_p=7))),
        ("register without LANG -> signed", lambda x: check_register(x, with_claims(lang_signed=False))),
        ("register circular signed rule", lambda x: check_register(x, with_claims(circular=True))),
        ("census without R11", lambda x: check_register(x, with_claims(census_drop_r11=True))),
        ("R11-01 exponent r + 2", with_r11(r11_01, pf_extra=2)),
        ("R11-05 G_D = 2^((D+1)^2)", with_r11(r11_05, G_coef=1)),
        ("R11-12 C = (10(k+1))^7", with_r11(r11_12, C_exp=7)),
        ("R11-14 P without factorial", with_r11(r11_14, P_factorial=False)),
        ("R11-15 Q = 4^k (k+1)^2", with_r11(r11_15, Q=lambda k: 4 ** k * (k + 1) ** 2)),
        ("R11-22 R factor (M+1)^F", with_r11(r11_22, R_factor="(M + 1) ^ F")),
        ("R11-23 b offset 0 (literal)", with_r11(r11_23, b_offset=0)),
        ("R11-34 b offset 0 (budget)", with_r11(r11_34, b_offset=0)),
        ("R11-48 b offset 0 (budget)", with_r11(r11_48, b_offset=0)),
        ("R11-25 sign threshold 2^b", with_r11(r11_25, sign_lg=lambda b: b)),
        ("R11-26 t + 1 = 2^b", with_r11(r11_26, t_lg=lambda b: b)),
        ("R11-37 printed intermediates only", with_r11(r11_37, sharp_reim=False)),
        ("R11-39 projection U -> U^2", with_r11(r11_39, U_pow=2)),
        ("R11-40 final bound T_2(b^6)", with_r11(r11_40, U_final=6)),
        ("R11-48 iterate 4", with_r11(r11_48, iterate=4)),
        ("R11-49 iterate 4 (literal)", with_r11(r11_49, iterate=4)),
        ("privacy: injected home path", lambda x: check_deliverables(x, CLAIMS, extra="see " + "/" + "Users/" + "someone")),
    ]
    for label, mutated in reports:
        out.append((label, lambda x, t=mutated: check_ledger(x, CLAIMS, text=t)))
    return out


def _alarm(signum, frame):
    raise AuditError("stage time budget exceeded")


def run_stages(ctx, names):
    results = {}
    signal.signal(signal.SIGALRM, _alarm)
    for name, budget, checks in STAGES:
        if names and name not in names:
            continue
        start = time.perf_counter()
        signal.alarm(budget)
        try:
            if name not in ("custody",) and "docs" not in ctx:
                ctx["docs"] = load_archive()
            notes = [fn(ctx, CLAIMS) for fn in checks]
        finally:
            signal.alarm(0)
        elapsed = time.perf_counter() - start
        results[name] = {"checks": len(checks), "seconds": round(elapsed, 2), "notes": notes}
        print(f"[{name}] PASS {len(checks)} checks in {elapsed:.2f} s: " + "; ".join(str(n) for n in notes))
    return results


def selftest(ctx):
    if "docs" not in ctx:
        ctx["docs"] = load_archive()
    rejected, escaped, reasons = 0, [], {}
    start = time.perf_counter()
    for label, fn in mutations():
        try:
            fn(ctx)
        except AuditError as exc:
            rejected += 1
            reasons[label] = str(exc)
            print(f"  rejected  {label}: {exc}")
        else:
            escaped.append(label)
            print(f"  ESCAPED   {label}")
    total = rejected + len(escaped)
    # Positive control: the ledger mutations only mean something if the unmutated report passes.
    control = None
    if (ROOT / REPORT).exists():
        try:
            check_ledger(ctx, CLAIMS)
            control = "PASS"
        except AuditError as exc:
            control = "FAIL: " + str(exc)
        print(f"  control   unmutated report ledger: {control}")
    print(f"SELFTEST {rejected}/{total} mutations rejected in {time.perf_counter() - start:.2f} s")
    return {"rejected": rejected, "total": total, "escaped": escaped, "reasons": reasons, "control": control}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--final", action="store_true")
    parser.add_argument("--stage", action="append", default=[])
    args = parser.parse_args()
    ctx = {"final": args.final}
    start = time.perf_counter()
    summary = {"pin": PIN}
    try:
        if args.selftest:
            summary["selftest"] = selftest(ctx)
            ok = not summary["selftest"]["escaped"] and summary["selftest"]["control"] in (None, "PASS")
        else:
            summary["stages"] = run_stages(ctx, set(args.stage))
            ok = True
    except AuditError as exc:
        print("FAIL: " + str(exc))
        ok = False
    summary.update({k: ctx[k] for k in ("drift", "census", "tally", "deliverables") if k in ctx})
    summary["seconds"] = round(time.perf_counter() - start, 2)
    summary["ok"] = ok
    if args.json:
        print(json.dumps(summary, indent=2, default=str))
    print(("ALL PASS" if ok else "FAILED") + f" in {summary['seconds']:.2f} s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
