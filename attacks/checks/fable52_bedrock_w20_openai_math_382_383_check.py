#!/usr/bin/env python3
"""Stress-test verifier for the Wave 20 hostile audit of openai/math 0a7d702b
(Family 382 core and Family 383) against the 41-file statements archive.

Stages. Arithmetic is exact (integers, Fractions) unless marked DEC, which
uses 60-digit decimals with a 1e-30 guard.

  A  custody digests and line anchors of the five manuscripts and of one
     context manuscript, citation counts between them        (--ext-root)
  B  two-point matrix specialisation of the adelic comparison     (DEC)
  C  function-field control and Frobenius triples
  D  conjugate control (Pell family) and the covering lemma
  E  interface arithmetic, tower bookkeeping, explicit constants
  F  split family (256, r^32-256, r^32) and the 67121 witness
  P  the degree-154 marked form and the prescribed constant -60
  T  bridge arithmetic for the trusted Lean interfaces: cutoff bracket,
     the tolerance theorem at its largest admissible tolerance,
     degree-one slices of the field statements, slope-two thresholds,
     dictionary samples, the other exponents at a deciding index, and the
     growth criterion for the unbounded-degree clause            (FLOAT)
  G  static Lean source scan, read from git objects              (--lean-repo)
  H  archive custody, 41 deciding lines, classification tally    (--archive-tar)
  M  planted mutations: every mutation must be detected

No build, no network, no file is written unless --json is given. Stage G reads
blobs with `git cat-file --batch` and never elaborates Lean: it reports visible
source markers, not kernel acceptance.

Exit 0 iff every executed check passes and every mutation is detected.
"""
import argparse
import collections
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd, isqrt

getcontext().prec = 60
GUARD = Decimal(10) ** -30
LN2 = Decimal(2).ln()

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
KEYS = ("ATG", "ADC", "ABC", "VOJ", "EZP")
DIRS = {
    "ATG": "Arithmetic-tensor-geometry-December-11-2026",
    "ADC": "Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026",
    "ABC": "The-abc-conjecture-December-11-2026",
    "VOJ": "Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026",
    "EZP": "Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026",
    "MON": "Monodromy-and-algebraic-relations-among-periods-December-11-2026",
}
DIGESTS = {
    "ATG": "e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23",
    "ADC": "d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c",
    "ABC": "107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7",
    "VOJ": "b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a",
    "EZP": "d132cbdcd0be7d46453df83af863bb00282213320b7e5099ba5ffe8cd5500b12",
}
LINES = {"ATG": 8156, "ADC": 16844, "ABC": 7129, "VOJ": 9427, "EZP": 13307}
# Context manuscript. It is not one of the five audited papers. Zilber-Pink
# adapts its arguments, and it is read here only for its calls of the
# transport theorem of the adelic paper.
CTX_DIGEST = "b0c0509595cf158f7e3b9b899a7c7e4a90856951845668f02911aaa53deb5bfd"
CTX_LINES = 10231
CTX_ANCHORS = [
    ("MON", 334, "Theorem~H.1(1)]{Adelic}"),
    ("MON", 2541, "{H.1}(3). For the straight arc"),
    ("MON", 2543, "1+\\log k+h_b=o(\\delta Ck)"),
    ("MON", 2546, "standard profile"),
    ("MON", 2576, "{H.1}(1) compares limiting squared"),
    ("MON", 4997, "{H.1}(3)."),
    ("MON", 5865, "{H.1}(3) on the"),
    ("MON", 6358, "label{thm:specialization}"),
    ("MON", 6388, "{H.1}(1)--(2) compared displacements"),
]
# Monodromy lines naming the transport theorem, and those among them that
# use its third assertion (the profile) as a black box
MON_THEOREM_LINES = [334, 344, 2541, 2576, 4997, 5865, 6388]
MON_BLACKBOX = [2541, 4997, 5865]
ANCHORS = [
    ("ABC", 128, "label{thm:abc}"),
    ("ABC", 132, "\\tow_6(10^{15}N)"),
    ("ABC", 188, "label{thm:binary}"),
    ("ABC", 229, "label{thm:curves}"),
    ("ABC", 257, "label{thm:scales}"),
    ("ABC", 372, "We do not claim effective error constants"),
    ("ABC", 769, "label{thm:obstruction}"),
    ("ABC", 1089, "Delta_m=\\frac4{h_m}"),
    ("ABC", 1480, "label{rational:finite}"),
    ("ABC", 3505, "label{prices:input}"),
    ("ABC", 3605, "label{prices:height}"),
    ("ABC", 3661, "label{prices:menu}"),
    ("ABC", 3727, "label{prices:residue}"),
    ("ABC", 4960, "argument gives no upper bound"),
    ("ABC", 4988, "Lemma~5.1 and (5.8)]{EffectiveVojta}"),
    ("ABC", 5039, "Appendix~A, Theorem~A.1]{EffectiveVojta}"),
    ("ABC", 6676, "label{quant:choices}"),
    ("ABC", 6679, "s=2^{\\lceil10^9/\\eta\\rceil}"),
    ("ABC", 6696, "4/h_{s-1}"),
    ("ABC", 6882, "Forty-one statements"),
    ("VOJ", 253, "label{thm:vojta}"),
    ("VOJ", 264, "prescribe any integer"),
    ("VOJ", 287, "no bound for the running time"),
    ("VOJ", 308, "label{thm:abc}"),
    ("VOJ", 366, "independently established arithmetic"),
    ("VOJ", 404, "label{thm:open}"),
    ("VOJ", 437, "label{thm:lang}"),
    ("VOJ", 804, "label{lem:search}"),
    ("VOJ", 1345, "label{thm:obs}"),
    ("VOJ", 1389, "e^{-400X}H\\le\\log\\ell"),
    ("VOJ", 1485, "Theorem~A.1(1)--(3)]{ArithmeticEstimates}"),
    ("VOJ", 2232, "label{pr:transfer}"),
    ("VOJ", 2795, "label{lem:thresholds}"),
    ("VOJ", 6772, "label{thm:geometric-bound}"),
    ("VOJ", 7899, "label{thm:tower}"),
    ("ADC", 240, "along a fixed nonprincipal ultrafilter"),
    ("ADC", 386, "label{thm:Aprices}"),
    ("ADC", 580, "label{def:Ablocked}"),
    ("ADC", 751, "label{lem:Aplane}"),
    ("ADC", 846, "label{lem:Aheight}"),
    ("ADC", 1367, "([L:K]-1)\\delta>B'"),
    ("ADC", 1439, "We use the trace without division by"),
    ("ADC", 1920, "label{prop:Abridge}"),
    ("ADC", 13781, "label{sec:H1}"),
    ("ADC", 13800, "label{sec:H1a}"),
    ("ADC", 13806, "fixed finite list of polarized"),
    ("ADC", 13835, "compact subsets of"),
    ("ADC", 13844, "label{sec:H1b}"),
    ("ADC", 13867, "k^{7/10}\\le S\\le Ck"),
    ("ADC", 13890, "bounded number of tests"),
    ("ADC", 13927, "label{sec:H1c}"),
    ("ADC", 13938, "1+\\log k+h_b+A=o(\\delta S)"),
    ("ADC", 13949, "label{thm:transport}"),
    ("ADC", 13956, "limits along the prescribed ultrafilter"),
    ("ATG", 234, "label{thm:geometric-cost}"),
    ("ATG", 1279, "label{modular:thm:flat}"),
    ("ATG", 5826, "label{sec:multiplier}"),
    ("ATG", 5836, "operatorname{size}(A)=\\max_{v\\mid\\infty}h_v(A)"),
    ("ATG", 5859, "label{lem:cover}"),
    ("ATG", 5865, "\\sum_v d_v r_v\\ge \\log\\big(r|\\disc K|^{1/r}\\big)"),
    ("ATG", 5910, "Banaszczyk's transference theorem"),
    ("ATG", 5931, "label{thm:archimedean-transfer}"),
    ("EZP", 230, "label{thm:main}"),
    ("EZP", 240, "label{thm:list}"),
    ("EZP", 358, "announced proofs of effective Zilber--Pink"),
    ("EZP", 495, "If the search"),
    ("EZP", 2244, "ultrapower along a nonprincipal ultrafilter"),
    ("EZP", 2285, "arbitrary countably saturated model of a fixed finite"),
    ("EZP", 2297, "Instead we shall prove that the"),
    ("EZP", 2310, "label{lem:proof-search}"),
    ("EZP", 2396, "Merely importing an"),
    ("EZP", 2397, "asymptotic theorem without its rate would not justify that step"),
    ("EZP", 2831, "label{thm:period}"),
    ("EZP", 6531, "label{thm:availability}"),
    ("EZP", 6540, "internally finite"),
    ("EZP", 6549, "(1+\\log k+h(x))\\le\\delta k^\\alpha"),
    ("EZP", 6837, "An asymptotic assertion interpreted in the model might hold only"),
    ("EZP", 6838, "beyond a nonstandard threshold"),
    ("EZP", 6842, "label{lem:grid-uniform}"),
    ("EZP", 6862, "We use the constructions of \\cite[Sections~D--H]{T02}"),
    ("EZP", 6572, "This extends the comparison of \\cite[Section~5.3]{T03} to growing"),
    ("EZP", 6613, "Section~H1c]{T02}"),
    ("EZP", 8076, "label{lem:seed-profile}"),
    ("EZP", 8086, "We use the proof of \\cite[Proposition~H.10]{T02}"),
    ("EZP", 8181, "The argument requires no uniform compactness of the bridge"),
    ("EZP", 8442, "We adapt the arithmetic specialization"),
    ("EZP", 8443, "theorem of \\cite[Theorem~10.1]{T03}"),
    ("EZP", 8512, "label{thm:specialization}"),
    ("EZP", 8660, "Two changes are essential"),
    ("EZP", 8661, "widely different rates"),
    ("EZP", 8662, "arbitrarily long list"),
    ("EZP", 8729, "Theorem~A.1]{T02}"),
    ("EZP", 10637, "Use countable saturation to choose internally finite lists"),
]

ARCHIVE_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
ARCHIVE_ANCHORS = [
    ("AbcInequalityRationals.lean", 30, "2 ^ tower h x"),
    ("AbcInequalityRationals.lean", 40, "tower 3 (12 * n + 90)"),
    ("AbcInequalityFields.lean", 58, "2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1))"),
    ("AbcInequalityFields.lean", 68, "2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)"),
    ("AbcInequalityRelative.lean", 54, "SlopeTwoExplicit"),
    ("VojtaConjecture.lean", 252, "tower 5 (10 ^ 16 * (b + 1) ^ 5)"),
    ("VojtaConjecture.lean", 376, "VojtaExplicitWith fiveExponentials threeFold"),
    ("ZilberPinkConjecture.lean", 269, "ack 22 (δ + s + 1)"),
    ("ZilberPinkConjecture.lean", 306, "ack 26 (δ + s + 1)"),
    ("ZilberPinkHeights.lean", 250, "ack 20 (s + 9)"),
    ("BombieriLangConjecture.lean", 218, "ack 17 (g + 5)"),
    ("SzpiroConjecture.lean", 21, "tower 3 (12 * n + 90)"),
    ("SzpiroConjectureSharp.lean", 31, "tower 3 (12 * n + 90)"),
    ("EffectiveRoth.lean", 13, "2 ^ (2 ^ 64"),
    ("UniformMordellCountSharp.lean", 108, "ack 11 (b + 5)"),
    ("LangSilvermanConjecture.lean", 353, "ack 32 A.dim"),
    ("TorsionConjecture.lean", 43, "ack 6 (g + 9)"),
    ("FourTermEquation.lean", 23, "ack 13 28"),
    ("ExtendedRiemannHypothesis.lean", 8, "def Statement"),
]

# One deciding line per archive file, in alphabetical (row) order, with the
# verdict used in the report: CONST printed constants not reached, HYP further
# hypotheses, definitions or uniformity needed, NONE no corresponding assertion
# in Families 382/383, COND a conditional paper transfer is on record,
# OUT384 the analytic rows served by Family 384.
ARCHIVE_ROWS = [
    ("AbcInequalityFields", 68, "2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)", "CONST"),
    ("AbcInequalityRationals", 40, "tower 3 (12 * n + 90)", "CONST"),
    ("AbcInequalityRelative", 54, "SlopeTwoExplicit", "HYP"),
    ("ArtinHolomorphy", 57, "def Statement", "OUT384"),
    ("BogomolovMiyaokaYau", 313, "def ComputableBounds", "NONE"),
    ("BombieriLangConjecture", 218, "ack 17 (g + 5)", "HYP"),
    ("BombieriLangHeights", 331, "ack 19 (g + 5)", "HYP"),
    ("BombieriLangHypersurface", 188, "ack 19 (g + 6)", "HYP"),
    ("ClassGroupsAndFields", 129, "tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)", "NONE"),
    ("DedekindConjecture", 22, "Quotient ∧ Compositum", "OUT384"),
    ("EffectiveFaltings", 117, "ack 17 (b + 5)", "HYP"),
    ("EffectiveFaltingsCosets", 376, "jump^[7]", "HYP"),
    ("EffectiveMordell", 51, "(15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d)", "CONST"),
    ("EffectiveMordellSharp", 76, "(2 * 10 ^ 8 * d)", "HYP"),
    ("EffectiveRidout", 44, "def ridoutExplicit", "CONST"),
    ("EffectiveRoth", 13, "2 ^ (2 ^ 64", "CONST"),
    ("EffectiveShafarevich", 100, "ack 28 (b + 5)", "HYP"),
    ("EffectiveSubspace", 50, "def singleBound", "HYP"),
    ("ErdosSzemeredi", 52, "tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)", "NONE"),
    ("ExtendedRiemannHypothesis", 8, "def Statement", "OUT384"),
    ("FourTermEquation", 23, "ack 13 28", "HYP"),
    ("FueterPolyaConjecture", 279, "def Statement", "HYP"),
    ("FueterPolyaExplicit", 11, "(fun x : ℕ => 2 ^ x)^[6] z ≤ n", "CONST"),
    ("HeightConjecture", 304, "ack 28 (g + n + d + 5)", "HYP"),
    ("LangSilvermanConjecture", 353, "ack 32 A.dim", "NONE"),
    ("MordellPlaneCurves", 61, "(2 * 10 ^ 9 * finrank ℚ K)", "CONST"),
    ("PolynomialValues", 53, "def Statement", "HYP"),
    ("SerreUniformityQuestion", 51, "2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13)", "HYP"),
    ("ShafarevichVarieties", 49, "Computable G", "HYP"),
    ("SharpMordellConjecture", 72, "def nestedBound", "HYP"),
    ("SkolemPositivity", 131, "Computable₂ N ∧ SignThresholdWith N", "COND"),
    ("SkolemProblem", 166, "^[7] (k.factorial + H + 490)", "CONST"),
    ("SzpiroConjecture", 21, "tower 3 (12 * n + 90)", "CONST"),
    ("SzpiroConjectureSharp", 238, "(36 * m + 42) ^ 2) + 72", "CONST"),
    ("TorsionConjecture", 43, "ack 6 (g + 9)", "HYP"),
    ("UniformBombieriLang", 88, "ack 23 (σ + 1)", "HYP"),
    ("UniformMordellCount", 19, "jump^[16]", "CONST"),
    ("UniformMordellCountSharp", 47, "ack 18 (g + 5)", "HYP"),
    ("VojtaConjecture", 262, "def threeFold", "HYP"),
    ("ZilberPinkConjecture", 269, "ack 22 (δ + s + 1)", "HYP"),
    ("ZilberPinkHeights", 383, "ack 26 (s + 1)", "HYP"),
]
ARCHIVE_TALLY = {"CONST": 11, "HYP": 22, "NONE": 4, "COND": 1, "OUT384": 3}

NOV_DIR = "Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026"

LEAN_EXPECT = {
    "OAI.NumberTheory.ABC.Main":
        (507, "809396656233b24c981be256821b0f2034a3b39ecf8247e3fb46491e40390058"),
    "OAI.NumberTheory.ABC.Effective.Main":
        (569, "702b9e08377f1ce86e234a5c1bcaacf673ef0649157b18fec3400a3421e741c2"),
    "OAI.NumberTheory.Vojta.Main":
        (1266, "a6be32968cf337890769d1b4fd4008b5cb59746c1c00b7d212cf363c9fa852f6"),
    "OAI.NumberTheory.EffectiveVojta.SolverTheorems":
        (1328, "ae58e4b2a3e55dff5a01a5074accb88c7df61403f1a9dc91630009f2809c5add"),
    "OAI.AlgebraicGeometry.ZilberPink.EffectiveTheorems":
        (13808, "e9a6d1e68a4b5eba66ea1ec0c6c4c5ed2309654f99fe28fa27d5b6944a431216"),
}
COMPARATORS = ("ClassicalABC", "EffectiveABC", "SharpHigherABC", "TruncatedVojta",
               "EffectiveVojta", "UnboundedVojta", "EffectiveZilberPink")
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


class Run:
    def __init__(self):
        self.rows = []
        self.notes = []

    def ok(self, name, cond, detail=""):
        self.rows.append((name, bool(cond), str(detail)))
        return bool(cond)

    def note(self, text):
        self.notes.append(text)

    @property
    def failed(self):
        return [r for r in self.rows if not r[1]]


def dec(x):
    if isinstance(x, Fraction):
        return Decimal(x.numerator) / Decimal(x.denominator)
    return Decimal(x)


def lcg(seed):
    x = seed
    while True:
        x = (1103515245 * x + 12345) % (1 << 31)
        yield x >> 8


def vp(n, p):
    n = abs(n)
    k = 0
    while n and n % p == 0:
        n //= p
        k += 1
    return k


def small_primes_of(n):
    n = abs(n)
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


# ---------------------------------------------------------------- stage A

def load_tex(root, key):
    for cand in (os.path.join(root, DIRS[key], "build", "main.tex"),
                 os.path.join(root, key, "main.tex")):
        if os.path.isfile(cand):
            with open(cand, "rb") as f:
                return f.read()
    return None


def custody_rows(run, key, data, want, lines_want, anchors, shift=0):
    run.ok("A.%s.sha256" % key, hashlib.sha256(data).hexdigest() == want)
    run.ok("A.%s.linecount" % key, data.count(b"\n") == lines_want,
           data.count(b"\n"))
    lines = data.decode("utf-8", errors="replace").split("\n")
    for k, ln, sub in anchors:
        if k != key:
            continue
        idx = ln - 1 + shift
        hit = 0 <= idx < len(lines) and sub in lines[idx]
        run.ok("A.%s.L%d" % (key, ln), hit, sub[:40])


# Lines carrying a citation of another manuscript, by bibliography key.
CITES = [
    ("ATG", "OGeometry", 56), ("ATG", "MatrixExponent", 6),
    ("ADC", "Transfer", 21), ("ADC", "OGeometry", 4), ("ADC", "OpenAIMM", 2),
    ("ABC", "ArithmeticEstimates", 5), ("ABC", "EffectiveVojta", 7),
    ("ABC", "EuclideanGeometry", 5),
    ("VOJ", "ArithmeticEstimates", 4), ("VOJ", "W", 71),
    ("VOJ", "EuclideanGeometry", 1),
    ("EZP", "T01", 2), ("EZP", "T02", 124), ("EZP", "T03", 98),
]
# Zilber-Pink lines citing Section H of the adelic paper, in any form
EZP_SECTION_H = [6613, 7157, 8086, 8112, 8114, 8120, 8124, 8151, 8160, 8176, 8714,
                 8847, 8923, 9062, 9177, 9195, 9343, 9612, 9651, 9686, 9720,
                 9771, 9773, 9805, 10143]


def cite_args(text, key):
    """(line, optional argument) for every citation of the key."""
    rx = re.compile(r"\\cite(?:\[([^\]]*)\])?\{[^}]*\b" + re.escape(key)
                    + r"\b[^}]*\}")
    out = []
    for i, line in enumerate(text.split("\n"), 1):
        for m in rx.finditer(line):
            out.append((i, m.group(1) or ""))
    return out


def transport_rows(run, hits, lines=None, transport_line=6613):
    """Zilber-Pink never cites the transport theorem of Section H; it names
    the subsection holding it exactly once."""
    lines = EZP_SECTION_H if lines is None else lines
    run.ok("A.cite.EZP.H.lines", sorted(set(i for i, a in hits)) == lines)
    run.ok("A.cite.EZP.H.no_theorem", not any("Theorem~H" in a for i, a in hits))
    run.ok("A.cite.EZP.H.first_subsection",
           [i for i, a in hits if re.search(r"Sections?~H1", a)]
           == [transport_line])


THEOREM_CALL = re.compile(r"theorem\.technical\.H\.1\}"
                          r"|\\cite\[[^\]]*Theorem~H\.1[^\]]*\]")
ANY_STYLE = re.compile(r"H\.1\b|technical\.H|AdelicRef")


def style_rows(run, key, text):
    """No reference to the transport theorem in any citation style."""
    hits = [i for i, line in enumerate(text.split("\n"), 1)
            if ANY_STYLE.search(line)]
    run.ok("A.cite.%s.no_transport_any_style" % key, not hits, hits[:5])


def monodromy_rows(run, text, want_lines=None, want_blackbox=None):
    """The Monodromy paper names the transport theorem on seven lines and
    uses its third assertion as a black box on three of them."""
    want_lines = MON_THEOREM_LINES if want_lines is None else want_lines
    want_blackbox = MON_BLACKBOX if want_blackbox is None else want_blackbox
    rows = text.split("\n")
    got = [i for i, line in enumerate(rows, 1) if THEOREM_CALL.search(line)]
    run.ok("A.cite.MON.theorem_lines", got == want_lines, got)
    box = [i for i, line in enumerate(rows, 1)
           if re.search(r"\{H\.1\}\(3\)", line)]
    run.ok("A.cite.MON.blackbox", box == want_blackbox, box)


def cite_rows(run, texts):
    for man, key, n in CITES:
        got = len(set(i for i, a in cite_args(texts[man], key)))
        run.ok("A.cite.%s.%s" % (man, key), got == n, got)
    # abc and Vojta enter the adelic paper through its Section A only
    for man in ("ABC", "VOJ"):
        args = [a for i, a in cite_args(texts[man], "ArithmeticEstimates") if a]
        run.ok("A.cite.%s.sectionA" % man, len(args) >= 3 and all(
            re.match(r"(Theorem|Section|Lemma)~A", a) for a in args), args)
    transport_rows(run, [(i, a) for i, a in cite_args(texts["EZP"], "T02")
                         if re.search(r"~\(?H", a)])
    for man in ("EZP", "ABC", "VOJ"):
        style_rows(run, man, texts[man])


def stage_custody(run, root):
    texts = {}
    for key in KEYS:
        data = load_tex(root, key)
        if data is None:
            run.ok("A.%s.present" % key, False, "main.tex not found")
            continue
        custody_rows(run, key, data, DIGESTS[key], LINES[key], ANCHORS)
        texts[key] = data.decode("utf-8")
    if len(texts) == len(KEYS):
        cite_rows(run, texts)
    data = load_tex(root, "MON")
    if data is None:
        run.ok("A.MON.present", False, "context manuscript not found")
        return
    custody_rows(run, "MON", data, CTX_DIGEST, CTX_LINES, CTX_ANCHORS)
    text = data.decode("utf-8")
    monodromy_rows(run, text)
    run.ok("A.cite.MON.Adelic", [a for i, a in cite_args(text, "Adelic")]
           == ["Theorem~A.1", "Theorem~H.1(1)", "", ""])


# ---------------------------------------------------------------- stage B

def minors2(M):
    n = len(M[0])
    return [M[0][i] * M[1][j] - M[0][j] * M[1][i]
            for i in range(n) for j in range(i + 1, n)]


def invariants(M):
    e1 = 0
    for row in M:
        for x in row:
            e1 = gcd(e1, abs(x))
    index = 0
    mins = minors2(M)
    for m in mins:
        index = gcd(index, abs(m))
    tr = sum(x * x for row in M for x in row)
    det2 = sum(m * m for m in mins)
    return e1, index, tr, det2


def rand_matrix(gen, n, bound=9):
    while True:
        M = [[next(gen) % (2 * bound + 1) - bound for _ in range(n)]
             for _ in range(2)]
        if any(minors2(M)):
            return M


def p_inf(tr, det2, w, lam, inc):
    """Archimedean value in the forced two-point model: width w + inc*lam."""
    wv = w + inc * lam
    mu = lam / wv
    s1sq = (Decimal(tr) + Decimal(tr * tr - 4 * det2).sqrt()) / 2
    s2sq = Decimal(det2) / s1sq
    half = dec(mu) / 2
    return dec(wv) * ((half * s1sq.ln()).exp() + (half * s2sq.ln()).exp()).ln()


def p_fin(e1, index, p, w, lam):
    v1 = vp(e1, p)
    v2 = vp(index, p) - v1
    ex = dec(lam / w)
    lp = Decimal(p).ln()
    return dec(w) * ((-(ex * v1) * lp).exp() + (-(ex * v2) * lp).exp()).ln()


def gap_total(M, w, lam, inc=Fraction(1, 2)):
    """Sum over all places of P_v - H in the two-point model."""
    e1, index, tr, det2 = invariants(M)
    H = dec(w) * LN2
    total = p_inf(tr, det2, w, lam, inc) - H
    for p in small_primes_of(index):
        total += p_fin(e1, index, p, w, lam) - H
    return total


def budget_rows(run):
    """The upper budget lambda * h_F is attained: exactly on the padded frame,
    up to the bounded deficit 2 w log 2 on diag(1, p^(2a)), the integral form
    of diag(p^a, p^-a); so the ratio tends to one along the diagonal family."""
    for j, (w, lam) in enumerate(((Fraction(1), Fraction(3, 2)),
                                  (Fraction(2), Fraction(1, 3)))):
        M = d1_frame(2)
        e1, index, tr, det2 = invariants(M)
        budget = dec(lam) / 2 * Decimal(tr).ln()          # lambda * h_F, F_p = 1
        run.ok("B.budget.frame.q%d" % j, index == 1
               and abs(gap_total(M, w, lam) - budget) <= GUARD)
        for p in (2, 3):
            for a in (10, 40, 160):
                M = [[1, 0], [0, p ** (2 * a)]]
                budget = dec(lam) / 2 * Decimal(1 + p ** (4 * a)).ln()
                deficit = budget - gap_total(M, w, lam)
                limit = 2 * dec(w) * LN2
                wv = w + lam / 2
                lp = Decimal(p).ln()
                slack = (dec(wv) * (-(2 * a) * dec(lam / wv) * lp).exp()
                         + dec(w) * (-(2 * a) * dec(lam / w) * lp).exp())
                run.ok("B.budget.diag%d.a%d.q%d" % (p, a, j),
                       limit - slack - GUARD <= deficit <= limit + GUARD)
                if a == 160:
                    run.ok("B.budget.diag%d.ratio.q%d" % (p, j),
                           deficit * 20 <= budget)


def model_rows(run, tag, M, w, lam, inc=Fraction(1, 2), omit_inf=False):
    e1, index, tr, det2 = invariants(M)
    H = dec(w) * LN2
    pin = p_inf(tr, det2, w, lam, inc)
    bound_inf = H + dec(lam) / 2 * Decimal(tr).ln()
    run.ok(tag + ".local.inf", pin <= bound_inf + GUARD)
    total = Decimal(0) if omit_inf else pin - H
    for p in small_primes_of(index):
        pf = p_fin(e1, index, p, w, lam)
        run.ok(tag + ".local.p%d" % p,
               pf <= H - dec(lam) * vp(e1, p) * Decimal(p).ln() + GUARD)
        total += pf - H
    run.ok(tag + ".global", total >= -GUARD)
    # sharpened form: slack inc*lam*log 2 plus the exterior-power height
    ext = dec(lam) / 2 * (Decimal(det2).ln() / 2 - Decimal(index).ln())
    run.ok(tag + ".global.sharp", total >= dec(inc * lam) * LN2 + ext - GUARD)
    return total


def d1_frame(d):
    cols = [[1 if i == j else 0 for i in range(d)] for j in range(d)]
    for mask in range(1 << (d - 1)):
        cols.append([1] + [1 if (mask >> i) & 1 else -1 for i in range(d - 1)])
    return [[c[i] for c in cols] for i in range(d)]


def d1_rows(run, d, flip=False, inc=Fraction(1, 2)):
    R = d1_frame(d)
    if flip:
        R[1][d] = -R[1][d]
    m = 1 << (d - 1)
    tight = all(sum(R[i][c] * R[j][c] for c in range(len(R[0])))
                == ((m + 1) if i == j else 0)
                for i in range(d) for j in range(d))
    run.ok("B.D1.d%d.tight" % d, tight)
    # all singular values equal sqrt(m+1): coefficients of log d and log(m+1)
    w, lam = Fraction(1), Fraction(3, 2)
    wv = w + inc * lam
    lhs = (wv, wv * (lam / wv) / 2)
    rhs = (w + lam / 2, lam / 2)
    run.ok("B.D1.d%d.saturates" % d, lhs == rhs)


def operation_rows(run, M, p, a, w, lam, drop_norm=False):
    e1, index, tr, det2 = invariants(M)
    M2 = [[x * p ** a for x in M[0]], list(M[1])]
    f1, i2, tr2, det22 = invariants(M2)
    inc = Fraction(1, 2)
    allowed = Decimal(0) if drop_norm else dec(lam) * a * Decimal(p).ln()
    d_inf = p_inf(tr2, det22, w, lam, inc) - p_inf(tr, det2, w, lam, inc)
    run.ok("B.op.inf", d_inf <= allowed + GUARD)
    d_fin = p_fin(f1, i2, p, w, lam) - p_fin(e1, index, p, w, lam)
    run.ok("B.op.fin", d_fin <= GUARD)


def scaling_rows(run, M, c, claim_index_invariant=False):
    e1, index, tr, det2 = invariants(M)
    Mc = [[c * x for x in row] for row in M]
    f1, i2, tr2, det22 = invariants(Mc)
    w, lam = Fraction(1), Fraction(1)
    inc = Fraction(1, 2)
    H = dec(w) * LN2
    g0 = H + dec(lam) / 2 * Decimal(tr).ln() - p_inf(tr, det2, w, lam, inc)
    g1 = H + dec(lam) / 2 * Decimal(tr2).ln() - p_inf(tr2, det22, w, lam, inc)
    run.ok("B.scale.gap.inf", abs(g0 - g1) <= GUARD)
    for p in small_primes_of(c * index):
        a0 = H - dec(lam) * vp(e1, p) * Decimal(p).ln() - p_fin(e1, index, p, w, lam)
        a1 = H - dec(lam) * vp(f1, p) * Decimal(p).ln() - p_fin(f1, i2, p, w, lam)
        run.ok("B.scale.gap.p%d" % p, abs(a0 - a1) <= GUARD)
    if claim_index_invariant:
        run.ok("B.scale.index", i2 == index)
    else:
        run.ok("B.scale.index", (index, i2) == (10, 10240) and i2 == c * c * index)


def stage_model(run, inc=Fraction(1, 2), omit_inf=False):
    gen = lcg(20261213)
    pairs = [(Fraction(1), Fraction(1)), (Fraction(1), Fraction(1, 2)),
             (Fraction(2), Fraction(3)), (Fraction(1), Fraction(4)),
             (Fraction(3, 7), Fraction(5, 11))]
    mats = [[[1, 0], [0, p ** m]] for p in (2, 3, 5) for m in (1, 3)]
    mats.append(d1_frame(2))
    mats.append([[2, 0, 6], [0, 4, 10]])
    for n in (2, 3, 4):
        for _ in range(12):
            mats.append(rand_matrix(gen, n))
    least = None
    for i, M in enumerate(mats):
        for j, (w, lam) in enumerate(pairs):
            t = model_rows(run, "B.m%d.q%d" % (i, j), M, w, lam, inc, omit_inf)
            least = t if least is None else min(least, t)
    run.note("B: %d matrices x %d parameter pairs, least global sum %.6f"
             % (len(mats), len(pairs), least))
    for d in range(2, 10):
        d1_rows(run, d, inc=inc)
    budget_rows(run)
    operation_rows(run, [[3, 1, 4], [1, 5, 9]], 5, 2, Fraction(1), Fraction(3, 2))
    scaling_rows(run, [[1, 0, 3], [0, 10, 20]], 32)


# ---------------------------------------------------------------- stage C

def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, q):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q
                  for i in range(n)])


def pneg(a, q):
    return ptrim([(-x) % q for x in a])


def pmul(a, b, q):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % q
    return ptrim(out)


def pdivmod(a, b, q):
    a = list(a)
    inv = pow(b[-1], q - 2, q)
    quo = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b) and a:
        c = a[-1] * inv % q
        k = len(a) - len(b)
        quo[k] = c
        for i, y in enumerate(b):
            a[i + k] = (a[i + k] - c * y) % q
        a = ptrim(a)
    return ptrim(quo), a


def pgcd(a, b, q):
    a, b = ptrim(a), ptrim(b)
    while b:
        a, b = b, pdivmod(a, b, q)[1]
    if a:
        inv = pow(a[-1], q - 2, q)
        a = [x * inv % q for x in a]
    return a


def monic_polys(deg, q):
    for idx in range(q ** deg):
        coeffs = []
        x = idx
        for _ in range(deg):
            coeffs.append(x % q)
            x //= q
        yield coeffs + [1]


def pfactor(a, q):
    """Monic irreducible factors with multiplicity (small degrees only)."""
    a = ptrim(a)
    out = []
    d = 1
    while len(a) - 1 >= 2 * d:
        for f in monic_polys(d, q):
            while True:
                quo, rem = pdivmod(a, f, q)
                if rem:
                    break
                out.append(f)
                a = quo
        d += 1
    if len(a) - 1 >= 1:
        inv = pow(a[-1], q - 2, q)
        out.append([x * inv % q for x in a])
    return out


def pval(a, f, q):
    k = 0
    a = ptrim(a)
    while a:
        quo, rem = pdivmod(a, f, q)
        if rem:
            break
        a = quo
        k += 1
    return k


def ff_rows(run, q, M, tag, wrong_sign=False):
    a, b, c, d = M
    det = padd(pmul(a, d, q), pneg(pmul(b, c, q), q), q)
    if not det:
        return False
    g = []
    for e in M:
        g = pgcd(g, e, q) if g else pgcd(e, [], q)
    maxdeg = max(len(ptrim(e)) - 1 for e in M if ptrim(e))
    degdet = len(det) - 1
    sgn = -1 if wrong_sign else 1
    x1 = Fraction(q) ** (sgn * maxdeg)
    x2 = Fraction(q) ** (sgn * (degdet - maxdeg))
    run.ok(tag + ".local.inf", x2 <= x1)
    prod = (x1 + x2) / 2
    pf = Fraction(q) ** degdet
    seen = []
    for f in pfactor(det, q):
        if f in seen:
            continue
        seen.append(f)
        fdeg = len(f) - 1
        v1 = pval(g, f, q)
        v2 = pval(det, f, q) - v1
        y1 = Fraction(1, q ** (fdeg * v1))
        y2 = Fraction(1, q ** (fdeg * v2))
        run.ok(tag + ".local.fin", y2 <= y1)
        prod *= (y1 + y2) / 2
        pf *= Fraction(1, q ** (fdeg * pval(det, f, q)))
    run.ok(tag + ".productformula", pf == 1)
    run.ok(tag + ".global", prod >= 1)
    return True


def frobenius_rows(run, p, claim_mason=False):
    # a = t^p, b = (1 - t)^p, c = 1 over F_p
    one_minus_t = [1, (-1) % p]
    b = [1]
    for _ in range(p):
        b = pmul(b, one_minus_t, p)
    a = [0] * p + [1]
    run.ok("C.frob%d.sum" % p, padd(a, b, p) == [1])
    run.ok("C.frob%d.binomial" % p, b == [1] + [0] * (p - 1) + [(-1) % p])
    height, rad_degree = p, 2
    if claim_mason:
        run.ok("C.frob%d.mason" % p, height <= rad_degree - 1)
    else:
        run.ok("C.frob%d.violates" % p, height > rad_degree - 1)


def stage_function_field(run, wrong_sign=False):
    count = 0
    for q, seed in ((2, 11), (3, 13)):
        gen = lcg(seed)
        while count < (30 if q == 2 else 60):
            M = [ptrim([next(gen) % q for _ in range(3)]) for _ in range(4)]
            if not all(M):
                continue
            if ff_rows(run, q, M, "C.q%d.m%d" % (q, count), wrong_sign):
                count += 1
    for p in (3, 5, 7):
        frobenius_rows(run, p)


# ---------------------------------------------------------------- stage D

def pell_rows(run, bad_step=False, distinguished_only=False):
    """k*sqrt3 - n*sqrt2 = (sqrt3 - sqrt2)^(2r+1) in Q(sqrt2, sqrt3): an integer
    of norm 1, tiny at two embeddings and large at the other two. The size of
    the source takes the maximum of log max(1, |a|_v) over all infinite places."""
    k, n = 1, 1
    sqrt2, sqrt3 = Decimal(2).sqrt(), Decimal(3).sqrt()
    unit = (sqrt3 + sqrt2).ln()
    for r in range(12):
        run.ok("D.pell%d.norm" % r, 3 * k * k - 2 * n * n == 1)
        large = (k * sqrt3 + n * sqrt2).ln()
        run.ok("D.pell%d.power" % r,
               abs(large - (2 * r + 1) * unit) <= Decimal(10) ** -40)
        accuracy = large                 # -log|k sqrt3 - n sqrt2|, by the norm
        logs = [-accuracy] if distinguished_only else [-accuracy, -accuracy,
                                                       large, large]
        size = max(max(x, Decimal(0)) for x in logs)
        run.ok("D.pell%d.size" % r, size >= accuracy - GUARD)
        k, n = 5 * k + 4 * n + (1 if bad_step else 0), 6 * k + 5 * n


def cover_q_rows(run, shrink=1):
    gen = lcg(77)
    for mod in range(1, 31):
        for a in range(mod):
            c = Fraction(next(gen) % 2000 - 1000, 7)
            if shrink != 1:
                c = Fraction(a) + Fraction(mod, 2)
            rho = Fraction(mod, shrink)
            x = a + mod * round((c - a) / mod)
            best = min(abs(x + j * mod - c) for j in (-1, 0, 1))
            run.ok("D.coverQ.m%d.a%d" % (mod, a), best <= rho)


def cmp_bsqrt2(b, q):
    """Sign of b*sqrt(2) - q for an integer b and a rational q."""
    if b == 0:
        return (q < 0) - (q > 0)
    lhs, rhs = 2 * b * b, q * q
    if b > 0:
        if q <= 0:
            return 1
        return (lhs > rhs) - (lhs < rhs)
    if q >= 0:
        return -1
    return (lhs < rhs) - (lhs > rhs)


def in_ball(a, b, c, rho):
    """|a + b*sqrt(2) - c| <= rho, exactly."""
    return cmp_bsqrt2(b, c - rho - a) >= 0 and cmp_bsqrt2(b, c + rho - a) <= 0


def point_sqrt2(c1, c2, rho1, rho2):
    span = float(rho1 + rho2) / 2.8284271247461903
    mid = float(c1 - c2) / 2.8284271247461903
    for b in range(int(mid - span) - 2, int(mid + span) + 3):
        root = isqrt(2 * b * b)
        base = (c1.numerator // c1.denominator) - (root if b >= 0 else -root)
        for a in range(base - 2, base + 3):
            if in_ball(a, b, c1, rho1) and in_ball(a, -b, c2, rho2):
                return True
    return False


def cover_sqrt2_rows(run, product=Fraction(32)):
    # Q(sqrt 2): r = 2, |disc| = 8, d_v = 1/2 at both real places, so the
    # hypothesis of the lemma reads rho1 * rho2 >= (2 * sqrt 8)^2 = 32.
    gen = lcg(4242)
    for j in (0, 2, 4, 6):
        for i in range(6 if product >= 1 else 12):
            c1 = Fraction(next(gen) % 4001 - 2000, 97)
            c2 = Fraction(next(gen) % 4001 - 2000, 89)
            rho1 = Fraction(1, 2 ** j)
            rho2 = product * 2 ** j
            run.ok("D.coverSqrt2.j%d.c%d" % (j, i), point_sqrt2(c1, c2, rho1, rho2))


def reducible_rows(run, claim_cover=False):
    # T_m = {(x, y) in Z^2 : x = y mod m} in Q x Q; radii (1/4, R), centre
    # (1/2, 0). No element for any R: the first coordinate is an integer. The
    # norm step of the lemma fails here, (0, m) being nonzero of norm 0.
    for m in (2, 7, 100):
        for big in (10 ** 3, 10 ** 9):
            rho1 = Fraction(1, 4)
            hit = any(abs(x - Fraction(1, 2)) <= rho1 for x in (0, 1))
            if claim_cover:
                run.ok("D.reducible.m%d" % m, hit)
            else:
                run.ok("D.reducible.m%d" % m, (not hit) and rho1 * big >= 32)


def stage_conjugates(run):
    pell_rows(run)
    cover_q_rows(run)
    cover_sqrt2_rows(run)
    reducible_rows(run)


# ---------------------------------------------------------------- stage E

def menu_rows(run, const=20):
    for num in range(1, 40):
        for den in (1, 3, 7):
            sigma = Fraction(num, den)
            alpha = sigma / (2 * (sigma + const))
            run.ok("E.menu.%d_%d" % (num, den),
                   (1 - alpha) * sigma - 20 * alpha == sigma / 2)


def tower_rows(run, top=10 ** 15):
    for N in list(range(2, 40)) + [10 ** 6, 10 ** 40]:
        ell = 10 ** 10 * N                    # log2 of s
        run.ok("E.tower.N%d.T1" % N, 4 * ell + 1 <= top * N)   # s^4 + 3 < T_1
    # the remaining links on the stand-in s = 2, with beta = log2 B = 2^(s^4);
    # they only improve as s grows
    s = 2
    beta = 2 ** (s ** 4)
    run.ok("E.tower.B6", 6 * beta < 2 ** (s ** 4 + 3))         # B^6 < 2^(2^(s^4+3))
    run.ok("E.tower.X3",                                       # X^3 < 2^(B^6)
           60 * (1 << (5 * beta)) + 3 * beta < (1 << (6 * beta)))
    run.ok("E.tower.ln2", LN2 > Decimal(1) / 2)                # T_5 / 2 < log T_6


def lean_constant_rows(run, witt_override=None):
    for n in list(range(0, 30)) + [10 ** 3, 10 ** 30]:
        delta = Fraction(1, n + 1)
        eta = delta / (1 + 2 * delta)
        run.ok("E.lean.eta.n%d" % n, eta == Fraction(1, n + 3))
        log2_s = 64000 * (n + 3)              # wittLength = 2^ceil(64000/eta)
        # cutoff = 3^(2^(k^3)) >= tower 3 (3 s^50), k = 2^(s^50)
        if witt_override is None:
            beats = 50 * log2_s >= (12 * n + 90).bit_length()
        else:
            beats = 3 * witt_override ** 50 > 12 * n + 90
        run.ok("E.lean.exceeds_archive.n%d" % n, beats)
        # archive budget for the height threshold: 2^(k^3) <= 2^(2^(12n+90)),
        # that is s^50 <= 4n + 30
        if witt_override is None:
            over = 50 * log2_s >= (4 * n + 30).bit_length()
        else:
            over = witt_override ** 50 > 4 * n + 30
        run.ok("E.lean.budget.n%d" % n, over)
        # paper: tow_6(10^15 (n+2)) against tower 3 (12n+90)
        run.ok("E.paper.exceeds_archive.n%d" % n, 10 ** 15 * (n + 2) > 12 * n + 90)
    # harmonic-number convergence: h_m <= 1 + log m, so h_{s-1} >= c/eta
    # forces log(s-1) >= c/eta - 1; with c = 1 and eta = 1/(n+3): s^50 > 4n+30
    for n in range(0, 200):
        need = n + 3 - 1                      # lower bound for log(s - 1)
        run.ok("E.witt.forced.n%d" % n, 50 * need > (4 * n + 30).bit_length())


def stage_interface(run):
    menu_rows(run)
    tower_rows(run)
    lean_constant_rows(run)


# ---------------------------------------------------------------- stage F

def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho_factor(n):
    if n % 2 == 0:
        return 2
    c = 1
    while True:
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factor(n, out=None):
    out = {} if out is None else out
    if n == 1:
        return out
    if is_prime(n):
        out[n] = out.get(n, 0) + 1
        return out
    d = rho_factor(n)
    factor(d, out)
    factor(n // d, out)
    return out


def rad(n):
    r = 1
    for p in factor(n):
        r *= p
    return r


def split_rows(run, rs=(3, 5, 7, 9, 11, 13), plus=4, eps_den=511):
    eps = Fraction(1, eps_den)
    run.ok("F.eps.exponent", Fraction(32) / (1 + eps) == Fraction(511, 16))
    run.ok("F.eps.slope", 32 - (Fraction(511, 16) - 1) == Fraction(17, 16))
    for r in rs:
        M = r ** 32 - 256
        f1, f2, f3 = r ** 16 + 16, r ** 8 - 4, r ** 8 + plus
        run.ok("F.r%d.identity" % r, f1 * f2 * f3 == M)
        run.ok("F.r%d.coprime" % r,
               gcd(f1, f2) == 1 and gcd(f1, f3) == 1 and gcd(f2, f3) == 1)
        run.ok("F.r%d.primitive" % r, gcd(256, r ** 32) == 1 and gcd(M, 2 * r) == 1)
        if f1 * f2 * f3 == M and r <= 13 and r % 2 == 1:
            radm = rad(f1) * rad(f2) * rad(f3)
            run.ok("F.r%d.radical" % r, rad(256 * r) * radm == 2 * rad(r) * radm
                   and M % radm == 0)
            loss = float(Decimal(M).ln() - Decimal(radm).ln())
            slope = loss / float(Decimal(r).ln())
            run.note("F: r=%d  Delta(M)=%.4f  Delta(M)/log r=%.4f" % (r, loss, slope))


def witness_rows(run, q=463297, r=67121, weight_with_gcd=True):
    main = r ** 16 + 16
    run.ok("F.witness.prime", is_prime(q))
    run.ok("F.witness.valuation", main % (q * q) == 0 and main % (q ** 3) != 0)
    k = 2
    weight = Fraction(7 * k, 8) - 1
    if weight_with_gcd:
        weight += Fraction(gcd(8, k), 8)
    run.ok("F.witness.weight", weight == 1)
    run.ok("F.witness.exceeds", q ** 128 > main ** 9 and q ** 8 > r ** 9)
    # the triple (256, r^32 - 256, r^32) itself: rad(abc) <= 2 r M / q, hence
    # c > rad(abc)^(1 + 1/511)
    M = r ** 32 - 256
    run.ok("F.witness.unit_constant", M % (q * q) == 0
           and r ** (32 * 511) > (2 * r * (M // q)) ** 512)


def stage_split(run):
    split_rows(run)
    witness_rows(run)


# ---------------------------------------------------------------- stage P

def zmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def zadd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(n)]


def zscale(c, a):
    return [c * x for x in a]


def zpow(a, e):
    out = [1]
    for _ in range(e):
        out = zmul(out, a)
    return out


def zeval(a, x):
    acc = 0
    for c in reversed(a):
        acc = acc * x + c
    return acc


def shared_form(run, duplicate=False):
    """P(t) = (t^8 - 256) C F_0 prod_j D_j G_j T_{j,2} T_{j,-4}, C = t - 1."""
    t, C = [0, 1], [-1, 1]
    F0, F1 = [-1, 2], [-2, 1]
    factors = [zadd(zpow(t, 8), [-256]), C, F0]
    if duplicate:
        factors.append(F1)                    # t - 2 already divides t^8 - 256
    branches = ((F0, zscale(-16, zmul(t, C)), zadd([1], zscale(-4, zmul(t, C)))),
                (F1, zscale(16, zmul(zmul(t, t), C)),
                 zadd(zmul(t, t), zscale(4, C))))
    for j, (F, B, D) in enumerate(branches):
        A = zscale(-1, zpow(F, 4))
        G = zscale(-1, zadd(A, zscale(8, B)))
        run.ok("P.branch%d.square" % j,
               ptrim(zadd(zadd(A, zscale(-1, B)), zmul(D, D))) == [])
        factors += [D, G, zadd(A, zscale(2, B)), zadd(A, zscale(-4, B))]
    P = [1]
    for f in factors:
        P = zmul(P, f)
    return ptrim(P)


def exp_floor(const):
    """An integer lower bound for exp(-16 const), zero if const >= 0."""
    if const >= 0:
        return 0
    return int(Decimal(-16 * const).exp() * (1 - Decimal(10) ** -40))


def forced_range(P, const):
    """Outside Z the theorem asserts, for the integer point [r:1],
        152 log r <= N + (1/16) log r + const,   N <= log|J(r)|,  J = r P(r^4),
    so [r:1] lies in Z whenever |J(r)|^16 < r^2431 exp(-16 const). With
    |P(t)| <= ||P||_1 t^38 for t >= 1 this covers 2 <= r <= crude; with
    |P(t)| <= (|lead| + 1) t^38 for t >= ||P||_1 it covers 10^5 <= r <= sharp."""
    norm1 = sum(abs(c) for c in P)
    E = exp_floor(const)
    crude = int_root(E // norm1 ** 16, 17)
    sharp = int_root(E // (abs(P[-1]) + 1) ** 16, 17)
    return E, crude, sharp


def form_rows(run, duplicate=False, const=-60):
    P = shared_form(run, duplicate)
    norm1 = sum(abs(c) for c in P)
    content = 0
    for c in P:
        content = gcd(content, abs(c))
    run.ok("P.degree", len(P) - 1 == 38, len(P) - 1)
    run.ok("P.constant", P[0] == 2 ** 22)
    run.ok("P.leading", P[-1] == -32768)
    run.ok("P.norm1", norm1 == 836239477423071446 and norm1 < 2 ** 60)
    run.ok("P.content", content == 1)
    red = ptrim([c % 13 for c in P])
    der = ptrim([(i * c) % 13 for i, c in enumerate(P)][1:])
    run.ok("P.squarefree.mod13", len(red) == len(P) and pgcd(red, der, 13) == [1])
    # Phi = X Y^153 P((X/Y)^4): zeros at 0, at the 152 roots of P(X^4), at infinity
    run.ok("P.form.degree", 1 + 4 * (len(P) - 1) + 1 == 154 and 154 - 2 == 152)
    # prescribed constant: the additive term log ||P||_1 + const must be negative
    run.ok("P.additive.negative", Decimal(norm1).ln() + const < 0)
    run.ok("P.additive.minus42", Decimal(norm1).ln() - 42 < 0
           and Decimal(norm1).ln() - 41 > 0)
    # the raw slope already fails at r = 3: Delta(J(3)) >= Delta(80) = log 8
    run.ok("P.small.r3", zeval(P, 81) % 80 == 0 and 8 ** 16 > 3 ** 17)
    # floor of the exceptional set
    E, crude, sharp = forced_range(P, const)
    run.ok("P.forced.overlap", crude >= 10 ** 5 and (10 ** 5) ** 4 >= norm1)
    run.ok("P.forced.range", sharp >= 10 ** 20)
    for r in (2, 3, 5, 10, 67121, 10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15,
              10 ** 18, 10 ** 20, sharp):
        J = r * zeval(P, r ** 4)
        run.ok("P.forced.r%d" % r,
               r >= 2 and J != 0 and abs(J) ** 16 < r ** 2431 * E)
    # the floor is not an artefact of the estimate: the sufficient condition
    # stops holding within a factor two of it
    r = 2 * sharp
    run.ok("P.forced.beyond",
           abs(r * zeval(P, r ** 4)) ** 16 >= r ** 2431 * (E + 1) * 2)
    run.note("P: constant %d: every integer 2 <= |r| <= %d is forced into the "
             "exceptional set (crude range %d)" % (const, sharp, crude))
    return sharp


def int_root(n, k):
    if n <= 0:
        return 0
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def stage_form(run):
    sharp60 = form_rows(run)
    P = shared_form(Run())
    # each unit of the constant moves the floor by exp(16/17): the alternative
    # -42, the least integer making the additive term negative
    E, crude, sharp42 = forced_range(P, -42)
    run.ok("P.minus42.floor", 10 ** 12 <= sharp42 < 10 ** 13, sharp42)
    run.ok("P.minus42.ratio", 22 * 10 ** 6 <= sharp60 // sharp42 <= 24 * 10 ** 6)
    for r in (10 ** 5, 10 ** 9, 10 ** 12, sharp42):
        J = r * zeval(P, r ** 4)
        run.ok("P.minus42.r%d" % r, abs(J) ** 16 < r ** 2431 * E)
    run.note("P: constant -42: floor %d" % sharp42)


# ---------------------------------------------------------------- stage T
# Bridge arithmetic for the trusted Lean interfaces. Numbers of the shape
# m * 2^e are compared without expanding them, and towers by peeling levels:
# 2^a < 2^b iff a < b, and 2^a + 1 <= 2^b iff a < b for integers a, b >= 0.

def lt_scaled(m1, e1, m2, e2):
    """m1 * 2^e1 < m2 * 2^e2 for positive integers m1, m2 and integers e1, e2."""
    d = e1 - e2
    if d >= 0:
        if d > m2.bit_length():
            return False
        return (m1 << d) < m2
    if -d > m1.bit_length():
        return True
    return m1 < (m2 << -d)


def lean_w(delta):
    """ceil(64000 / eta), eta = delta / (1 + 2 delta): log2 of the Witt length."""
    q = Fraction(64000) * (1 + 2 * delta) / delta
    return -((-q.numerator) // q.denominator)


def cutoff_cmp_tower4(e, x):
    """Compare cutoff = 3^T, T = 2^(2^(3 * 2^e)), with tower 4 x. Exact:
    3 * 2^e >= 2^x gives T >= tower 3 x, so 3^T > 2^T >= tower 4 x;
    3 * 2^e < 2^x gives 1 + 2^(3 * 2^e) <= 2^(2^x), so 3^T < 2^(2T) <= tower 4 x."""
    return -1 if lt_scaled(3, e, 1, x) else 1


def intercept_le_tower3(e, y):
    """T * log 3 <= 2^(2^(2^y)); exact because 1 < log 3 < 2."""
    return lt_scaled(3, e, 1, y)


def intercept_le_tower2(e, y):
    """T * log 3 <= 2^(2^y), that is 3 * 2^e < y; exact for the same reason."""
    return lt_scaled(3, e, y, 0)


def bridge_rows(run, shift=0, flip_fixed=False):
    run.ok("T.row01.exponents", 24 == 1 * 2 * 3 * 4 and 80 * (1 + 1) == 160)
    for n in list(range(0, 40)) + [10 ** 3, 10 ** 30]:
        w = lean_w(Fraction(1, n + 1))
        run.ok("T.w.n%d" % n, w == 64000 * (n + 3))
        e = 50 * w
        # tower 4 (50w + 1) < cutoff < tower 4 (50w + 2)
        run.ok("T.cutoff.above.n%d" % n, cutoff_cmp_tower4(e, e + 1 + shift) == 1)
        run.ok("T.cutoff.below.n%d" % n, cutoff_cmp_tower4(e, e + 2 + shift) == -1)
        # row 02: tower 3 (12n + 90), and the cap tower 3 (12n + 103) of the
        # shell with active index n, are below tower 4 (50w + 1)
        run.ok("T.row02.gap.n%d" % n, lt_scaled(12 * n + 90, 0, 1, e + 1))
        run.ok("T.row02.shell.n%d" % n, lt_scaled(12 * n + 103, 0, 1, e + 1))
        # row 01 at degree one: both printed exponents equal 24^160 (n+2)^2
        Q = 24 ** 160 * (n + 2) ** 2
        run.ok("T.row01.all_degrees.d1.n%d" % n, intercept_le_tower3(e, Q))
        run.ok("T.row01.fixed_degree.d1.n%d" % n,
               intercept_le_tower2(e, Q) == flip_fixed)
        # rows 01 (third conjunct) and 03 (slope one) over the rationals
        run.ok("T.row03.slope_one.q.n%d" % n,
               not intercept_le_tower2(e, 65536 * (n + 2)))


def slope_two_rows(run, tshift=0):
    for t in (0, 1, 2, 10, 63997, 63998, 63999, 64000, 10 ** 9):
        w = lean_w(1 + Fraction(1, t + 1))
        run.ok("T.slope2.w.t%d" % t,
               w == -((-64000 * (3 * t + 5)) // (t + 2)) and 160000 <= w <= 192000
               and (w == 192000) == (t >= 63999))
        # 2^(3 * 2^(50w)) >= (4096 (t+1))^864: the cutoff does not reach the
        # printed constant 2^((4096 (t+1))^864)
        run.ok("T.slope2.small.t%d" % t,
               lt_scaled(864 * (13 + (t + 1).bit_length()), 0, 3, 50 * w))
    e = 50 * 192000
    j0 = (1 << (e - 5)) // 9 - 11
    # for t + 1 = 2^j the cutoff suffices iff 2^e < 288 (12 + j)
    run.ok("T.slope2.threshold.at", lt_scaled(1, e, 288 * (12 + j0 + tshift), 0))
    run.ok("T.slope2.threshold.below",
           not lt_scaled(1, e, 288 * (12 + j0 - 1 + tshift), 0))
    run.ok("T.slope2.threshold.size", j0.bit_length() == e - 8, j0.bit_length())


def dictionary_rows(run, drop_minus_one=False, count=60):
    gen = lcg(20261213)
    done = 0
    while done < count:
        p = next(gen) % 4001 - 2000
        q = next(gen) % 2000 + 1
        if p == 0 or p == q or gcd(p, q) != 1:
            continue
        done += 1
        # primes at which x = p/q or x - 1 = (p - q)/q is not a unit
        bad = set(small_primes_of(p)) | set(small_primes_of(q))
        if not drop_minus_one:
            bad |= set(small_primes_of(p - q))
        a, b, c = sorted((abs(p), abs(q), abs(p - q)))
        run.ok("T.dict.triple.%d" % done, a > 0 and a + b == c and gcd(a, b) == 1)
        run.ok("T.dict.radical.%d" % done, bad == set(small_primes_of(a * b * c)))
        run.ok("T.dict.height.%d" % done, max(abs(p), q) <= c)


def charge_rows(run):
    # quadratic fields: the charge over the rationals is log(prod of ramified
    # primes) / 2, the normalised log discriminant is log |disc| / 2
    for m in range(-40, 41):
        if m in (0, 1) or any(m % (p * p) == 0 for p in (2, 3, 5)):
            continue
        disc = m if m % 4 == 1 else 4 * m
        prod = 1
        for p in small_primes_of(disc):
            prod *= p
        run.ok("T.charge.m%d" % m,
               prod <= abs(disc) and (prod == abs(disc)) == (disc % 2 != 0))


# A triple in the shell with active index i has c < tower 3 (12i + 103) and
# log2 c > (i + 1) * tower 2 (12i + 90) > 2^64. An instance of the trusted abc
# interface with Witt exponent m = ceil(64000 / eta) (eta the tolerance of the
# radical bound, or delta / (1 + 2 delta) for the bound at exponent delta) says
# something about the triple only if its height threshold tower 2 (3 * 2^(50m))
# is below log2 c, hence only if 3 * 2^(50m) < 12i + 103.

OTHER_SAMPLE = [0, 1, 2, 10, 10 ** 6, 10 ** 30, 1 << 6400047,
                (1 << 6400048) - 9, (1 << 6400048) - 8, (1 << 6400048) - 7,
                1 << 6400060, 1 << 9600010]


def other_exponent_rows(run, flat=False):
    scale = 1 if flat else 64000
    m_min = 3 if flat else 128001      # eta < 1/2

    def applies(i, m):
        if flat:
            return 3 * m < 12 * i + 103
        return lt_scaled(3, 50 * m, 12 * i + 103, 0)

    for k, i in enumerate(OTHER_SAMPLE):
        if flat:
            m_max = 4 * i + 34
        else:
            m_max = ((4 * i + 34).bit_length() - 1) // 50
        run.ok("T.other.mmax.%d" % k, applies(i, m_max) and not applies(i, m_max + 1))
        # at the deciding exponent 1/(i + 1) the tolerance is 1/(i + 3)
        run.ok("T.other.deciding.%d" % k, not applies(i, scale * (i + 3)))
        if m_max < m_min:
            run.ok("T.other.none.%d" % k, True)
            continue
        # every applicable tolerance, and every applicable exponent, is at
        # least scale / m_max
        a, b = scale, m_max
        run.ok("T.other.slope.%d" % k, a * i > 3 * b)
        # radical bound: (1 - eta) log c is below (i / (i + 2)) log c
        run.ok("T.other.radical.%d" % k, a * (i + 2) > 2 * b)
        # bound at exponent delta >= a/b, and the strict form above the
        # cutoff: (X + delta) / (1 + delta) < X i / (i + 2) at X = 2^64,
        # cross-multiplied; the difference grows with X once delta > 2/i
        X = 1 << 64
        run.ok("T.other.strict.%d" % k, a * i * (X - 1) > 2 * X * b + 2 * a)
    if not flat:
        first = (1 << 6400048) - 8
        run.ok("T.other.first",
               ((4 * first + 34).bit_length() - 1) // 50 == 128001
               and ((4 * (first - 1) + 34).bit_length() - 1) // 50 == 128000)
        run.ok("T.other.sample", OTHER_SAMPLE[8] == first
               and sum(1 for i in OTHER_SAMPLE if i >= first) == 4)


def growth_rows(run, fixed_u=None):
    """FLOAT. With t = log d: log(2d)^B d^(-u) <= 2^u (B / (e u))^B, sharp at
    log(2d) = B / u; and u = 1 / (1 + log d) gives d^u <= e and
    1/u <= log(2d) / log 2."""
    from math import log as ln, sqrt
    LOG2 = ln(2.0)
    ts = (0.0, 0.5, 1.0, 10.0, 100.0, 1e4, 1e8)
    for B in (1, 2, 16):
        for u in (1.0, 0.5, 0.125, 0.001):
            rhs = u * LOG2 + B * (ln(B) - 1.0 - ln(u))
            for t in ts:
                lhs = B * ln(t + LOG2) - u * t
                run.ok("T.growth.sup.B%d.u%g.t%g" % (B, u, t), lhs <= rhs + 1e-9,
                       "%r %r" % (lhs, rhs))
            t0 = B / u - LOG2
            run.ok("T.growth.sharp.B%d.u%g" % (B, u),
                   t0 >= 0 and abs(B * ln(t0 + LOG2) - u * t0 - rhs) < 1e-9)
        # growth exp(1/u) gives exp(2 sqrt(log d)), beyond every log power
        run.ok("T.growth.fast.B%d" % B, 2 * sqrt(1e8) > B * ln(1e8 + LOG2) + 50)
    for t in ts:
        u = fixed_u if fixed_u is not None else 1.0 / (1.0 + t)
        run.ok("T.growth.choice.t%g" % t, 0 < u <= 1 and u * t <= 1 + 1e-12)
        run.ok("T.growth.log.t%g" % t, 1.0 / u <= (t + LOG2) / LOG2 + 1e-9)


def tol_bin(n):
    """Least value of ceil(64000 / eta) over the tolerances eta < 1/2 with
    eta <= delta / (1 + delta), delta = 1 / (n + 1). These are the tolerances
    at which log_radical_bound gives slope at most 1 + delta above its height
    threshold. For n >= 1 the largest one is 1 / (n + 2). For n = 0 the value
    1/2 is excluded and the bin of every eta in [64000/128001, 1/2) is 128001."""
    if n == 0:
        return 128001
    return 64000 * (n + 2)


def tolerance_rows(run, bin_shift=0):
    """log_radical_bound at the tolerance eta gives, for every admissible
    triple, c <= exp(Theta) * rad^(1 + delta) with Theta the height threshold
    of eta, hence the natural multiplier 3^Theta. Its bin M is below the bin
    w of cutoff(delta), which uses eta = delta / (1 + 2 delta).
    The supremum of log c - (1 + delta) log rad that the whole family of
    tolerances leaves is U_M / ((M - 1)(n + 1)) for n >= 1 and U_128001 for
    n = 0, with U_j = 2^(2^(3 * 2^(50 j)))."""
    for n in list(range(0, 40)) + [10 ** 3, 10 ** 30]:
        delta = Fraction(1, n + 1)
        eta = delta / (1 + delta)
        N = n + 2
        M = tol_bin(n) + 64000 * bin_shift
        w = lean_w(delta)
        run.ok("T.tol.eta.n%d" % n,
               eta == Fraction(1, N) and 1 / (1 - eta) == 1 + delta
               and (eta < Fraction(1, 2)) == (n >= 1))
        if n >= 1:
            run.ok("T.tol.bin.n%d" % n, Fraction(64000) / eta == M)
        else:
            lo = Fraction(64000, 128001)
            run.ok("T.tol.bin.n0",
                   M == 128001 and lo < Fraction(1, 2) and 1 / (1 - lo) < 2
                   and -((-64000 * lo.denominator) // lo.numerator) == M
                   and Fraction(64000) / Fraction(1, 2) == 128000)
        e = 50 * M
        # tower 4 (50M + 1) < 3^Theta < tower 4 (50M + 2)
        run.ok("T.tol.above.n%d" % n, cutoff_cmp_tower4(e, e + 1) == 1)
        run.ok("T.tol.below.n%d" % n, cutoff_cmp_tower4(e, e + 2) == -1)
        # strictly below the cutoff: tower 4 (50M + 2) <= tower 4 (50w + 1)
        run.ok("T.tol.smaller.n%d" % n, M < w and e + 2 <= 50 * w + 1)
        # last bin: beta < 64000 / (M - 1), coefficient (N beta - 1) / (N - 1)
        if n >= 1:
            beta = Fraction(64000, M - 1)
            K = (M - 1) * (N - 1)
            run.ok("T.tol.sup.coef.n%d" % n,
                   (N * beta - 1) / (N - 1) == Fraction(1, K)
                   and Fraction(1, N) < beta < Fraction(1, 2))
        else:
            K = 1
            run.ok("T.tol.sup.coef.n0", 2 * Fraction(1) - 1 == 1)
        kb = K.bit_length()
        # the supremum U_M / K still exceeds log tower 3 (12n + 90)
        run.ok("T.tol.sup.row02.n%d" % n,
               lt_scaled(12 * n + 91, 0, 3, e) and kb <= 12 * n + 90)
        # degree-one slices against the supremum
        Q = 24 ** 160 * (n + 2) ** 2
        run.ok("T.tol.row01.all_degrees.d1.n%d" % n, lt_scaled(3, e, 1, Q))
        run.ok("T.tol.row01.fixed_degree.d1.n%d" % n,
               lt_scaled(Q, 0, 3, e) and kb <= Q)
        run.ok("T.tol.row03.slope_one.q.n%d" % n,
               lt_scaled(65536 * N, 0, 3, e) and kb <= 65536 * N)


def slope_two_tol_rows(run, tshift=0):
    """Exponent 2 + 1/(t+1) over the rationals: a positive excess needs
    beta > delta / alpha > 1/2, so only the bin 128001 matters, the
    coefficient of the height tends to alpha - delta = 1, and the supremum of
    the excess is U_128001 for every t."""
    for t in (0, 1, 2, 10, 63997, 63998, 63999, 64000, 10 ** 9):
        delta = 1 + Fraction(1, t + 1)
        alpha = 1 + delta
        run.ok("T.slope2tol.bin.t%d" % t,
               delta / alpha > Fraction(1, 2) and alpha - delta == 1
               and 128001 < lean_w(delta))
        # 2^(3 * 2^(50 * 128001)) > (4096 (t+1))^864 for these t
        run.ok("T.slope2tol.small.t%d" % t,
               lt_scaled(864 * (13 + (t + 1).bit_length()), 0, 3, 50 * 128001))
    e1 = 50 * 128001
    e0 = 50 * 192000
    j1 = (1 << (e1 - 5)) // 9 - 11
    j0 = (1 << (e0 - 5)) // 9 - 11
    # for t + 1 = 2^j the supremum is at most the printed constant iff
    # 2^e1 <= 288 (12 + j); equality is impossible because 9 divides no power of 2
    run.ok("T.slope2tol.threshold.at", lt_scaled(1, e1, 288 * (12 + j1 + tshift), 0))
    run.ok("T.slope2tol.threshold.below",
           not lt_scaled(1, e1, 288 * (12 + j1 - 1 + tshift), 0))
    run.ok("T.slope2tol.threshold.size", j1.bit_length() == e1 - 8, j1.bit_length())
    run.ok("T.slope2tol.noequality", pow(2, e1 - 5, 9) != 0 and e1 == 6400050)
    run.ok("T.slope2tol.earlier", j1 < j0 and e0 - e1 == 3199950)


def stage_bridge(run):
    bridge_rows(run)
    slope_two_rows(run)
    tolerance_rows(run)
    slope_two_tol_rows(run)
    dictionary_rows(run)
    charge_rows(run)
    other_exponent_rows(run)
    growth_rows(run)


# ---------------------------------------------------------------- stage G

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)\s*$")
SCAN = collections.OrderedDict([
    ("sorry", re.compile(r"(?<![A-Za-z0-9_.'])sorry(?![A-Za-z0-9_'])")),
    ("sorryAx", re.compile(r"sorryAx")),
    ("axiom", re.compile(r"(?<![A-Za-z0-9_.'])axiom\s")),
    ("native_decide", re.compile(r"native_decide|decide\s*\+native")),
    ("ofReduce", re.compile(r"ofReduceBool|ofReduceNat|trustCompiler")),
    ("implemented_by", re.compile(r"implemented_by")),
    ("extern", re.compile(r"@\[[^\]]*extern")),
    ("unsafe", re.compile(r"(?<![A-Za-z0-9_.'])unsafe\s")),
    ("addDecl", re.compile(r"addDecl|addAndCompile|axiomDecl")),
    ("admit_tactic", re.compile(r"(?<![A-Za-z0-9_.'])admit(?![A-Za-z0-9_'])")),
    ("opaque", re.compile(r"(?<![A-Za-z0-9_.'])opaque\s")),
])
ADMIT_IDENT = re.compile(r"(lemma|theorem|def)\s+admit\b|\badmit\s*(:=|\{|:)")
HARD = ("sorry", "sorryAx", "axiom", "native_decide", "ofReduce",
        "implemented_by", "extern", "unsafe", "addDecl", "admit_tactic")


def strip_lean(src):
    out = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                out.append(" \n" if src[i + 1] == "\n" else "  ")
                i += 2
            elif c == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif src.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif src.startswith("'\"'", i):
            out.append("   ")
            i += 3
        elif c == '"':
            in_str = True
            out.append('"')
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan_text(text):
    hits = collections.Counter()
    for line in strip_lean(text).split("\n"):
        for name, rx in SCAN.items():
            if rx.search(line):
                if name == "admit_tactic" and ADMIT_IDENT.search(line):
                    hits["admit_identifier"] += 1
                else:
                    hits[name] += 1
    return hits


def scanner_selftest(run, plant=None):
    clean = ("module\n/- sorry in a comment, axiom too -/\n"
             "-- sorry\n"
             "theorem t : 1 = 1 := by rfl\n"
             "def s : String := \"sorry axiom\"\n"
             "lemma admit (x : Nat) : x = x := rfl\n")
    text = clean
    if plant == "sorry":
        text += "theorem u : 1 = 2 := by sorry\n"
    if plant == "axiom":
        text += "axiom bad : False\n"
    hits = scan_text(text)
    run.ok("G.selftest.clean", sum(hits[k] for k in HARD) == 0, dict(hits))
    run.ok("G.selftest.identifier", hits["admit_identifier"] == 1)


class Blobs:
    def __init__(self, repo, rev):
        env = dict(os.environ)
        env["GIT_NO_LAZY_FETCH"] = "1"
        self.rev = rev
        self.p = subprocess.Popen(["git", "-C", repo, "cat-file", "--batch"],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  env=env)

    def get(self, path):
        self.p.stdin.write(("%s:%s\n" % (self.rev, path)).encode())
        self.p.stdin.flush()
        parts = self.p.stdout.readline().decode().split()
        if len(parts) < 3 or parts[1] != "blob":
            if len(parts) >= 3 and parts[2].isdigit():
                self.p.stdout.read(int(parts[2]) + 1)
            return None, None
        data = self.p.stdout.read(int(parts[2]))
        self.p.stdout.read(1)
        return parts[0], data

    def close(self):
        self.p.stdin.close()
        self.p.wait()


def module_info(blobs, mod, cache):
    if mod in cache:
        return cache[mod]
    sha, data = blobs.get("lean/" + mod.replace(".", "/") + ".lean")
    deps, external = [], collections.Counter()
    hits = collections.Counter()
    nlines = 0
    if data is None:
        hits["missing_module"] += 1
    else:
        text = data.decode("utf-8", errors="replace")
        nlines = text.count("\n")
        for line in strip_lean(text).split("\n"):
            m = IMPORT_RE.match(line)
            if m:
                dep = m.group(1)
                if dep.split(".")[0] in ("OAI", "ComparatorChallenges"):
                    deps.append(dep)
                else:
                    external[dep.split(".")[0]] += 1
                continue
            for name, rx in SCAN.items():
                if rx.search(line):
                    if name == "admit_tactic" and ADMIT_IDENT.search(line):
                        hits["admit_identifier"] += 1
                    else:
                        hits[name] += 1
    cache[mod] = (sha, deps, external, hits, nlines)
    return cache[mod]


def closure(blobs, root, cache):
    seen, queue = {}, [root]
    hits = collections.Counter()
    external = collections.Counter()
    nlines = 0
    while queue:
        mod = queue.pop()
        if mod in seen:
            continue
        sha, deps, ext, hit, n = module_info(blobs, mod, cache)
        seen[mod] = sha
        hits.update(hit)
        external.update(ext)
        nlines += n
        queue.extend(d for d in deps if d not in seen)
    h = hashlib.sha256()
    for mod in sorted(m for m, x in seen.items() if x):
        h.update(("%s %s\n" % (mod, seen[mod])).encode())
    return len([1 for x in seen.values() if x]), h.hexdigest(), hits, external, nlines


def stage_lean(run, repo, rev):
    blobs = Blobs(repo, rev)
    cache = {}
    for mod, (nfiles, digest) in LEAN_EXPECT.items():
        files, dig, hits, external, nlines = closure(blobs, mod, cache)
        short = mod.split("OAI.")[1]
        run.ok("G.%s.files" % short, files == nfiles, files)
        run.ok("G.%s.digest" % short, dig == digest)
        run.ok("G.%s.no_hard_marker" % short,
               sum(hits[k] for k in HARD) == 0 and hits["missing_module"] == 0,
               {k: hits[k] for k in hits})
        run.ok("G.%s.only_mathlib_lean" % short,
               set(external) <= {"Mathlib", "Lean"}, dict(external))
        run.note("G: %s  files=%d  lines=%d  opaque=%d  admit_identifier=%d"
                 % (short, files, nlines, hits["opaque"], hits["admit_identifier"]))
    for name in COMPARATORS:
        sha, data = blobs.get("lean/ComparatorChallenges/%s.json" % name)
        okay = False
        if data is not None:
            cfg = json.loads(data.decode())
            okay = set(cfg.get("permitted_axioms", [])) == STANDARD_AXIOMS
        run.ok("G.comparator.%s.axioms" % name, okay)
    sha, chal = blobs.get("lean/ComparatorChallenges/EffectiveABC.lean")
    sha, stmt = blobs.get("lean/OAI/NumberTheory/ABC/Effective/Statement.lean")
    sha, main = blobs.get("lean/OAI/NumberTheory/ABC/Effective/Main.lean")
    sha, solver = blobs.get(
        "lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean")
    blobs.close()
    # the Lean development names a source manuscript absent from the release
    env = dict(os.environ)
    env["GIT_NO_LAZY_FETCH"] = "1"
    listing = subprocess.run(["git", "-C", repo, "ls-tree", "--name-only", rev,
                              "preprints/"], stdout=subprocess.PIPE, env=env,
                             check=False).stdout.decode()
    names = [x for x in listing.split("\n") if x]
    run.ok("G.title.cited", main is not None
           and "Effective abc and exceptional hypersurfaces" in main.decode())
    run.ok("G.title.unreleased", len(names) > 100
           and not any("ffective-abc" in x for x in names)
           and sum(1 for x in names if "abc-conjecture" in x) == 1, len(names))
    run.ok("G.solver.env_reset", solver is not None and solver.decode().count(
        "run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}")
        == 1)
    # the November paper does not refer back to any December manuscript
    nov = "preprints/" + NOV_DIR
    files = subprocess.run(["git", "-C", repo, "ls-tree", "-r", "--name-only",
                            rev, nov], stdout=subprocess.PIPE, env=env,
                           check=False).stdout.decode().split()
    back = subprocess.run(["git", "-C", repo, "grep", "-l", "-i", "-E",
                           "Arithmetic tensor geometry|Adelic comparison|"
                           "abc conjecture|Vojta|Zilber|December.11", rev,
                           "--", nov], stdout=subprocess.PIPE, env=env,
                          check=False)
    run.ok("G.november.files", sum(1 for f in files if f.endswith(".tex")) == 24,
           len(files))
    run.ok("G.november.no_back_reference",
           back.returncode == 1 and back.stdout == b"")
    # encodings behind the claims on the solver output
    blobs2 = Blobs(repo, rev)
    sha, prob = blobs2.get("lean/OAI/NumberTheory/EffectiveVojta/Problem.lean")
    sha, codes = blobs2.get(
        "lean/OAI/NumberTheory/EffectiveVojta/PolynomialCodes.lean")
    sha, zp = blobs2.get("lean/ComparatorChallenges/EffectiveZilberPink.json")
    blobs2.close()
    run.ok("G.vojta.cut", prob is not None
           and prob.decode().split("\n")[32] == "abbrev Cut := ℕ × Poly")
    run.ok("G.vojta.poly", codes is not None and codes.decode().split("\n")[34]
           == "abbrev Poly := List (List ℕ × Coeff)")
    run.ok("G.vojta.prescribed", solver is not None
           and "0 < topologicalKrullDim P.X" in solver.decode())
    names_zp = json.loads(zp.decode()).get("theorem_names", []) if zp else []
    run.ok("G.zp.theorems", sorted(n.split(".")[-1] for n in names_zp)
           == ["computable_degree_bound", "computable_optimal_listing"], names_zp)
    want = ("2 ^ ⌈64000 / η⌉₊", "2 ^ ((wittLength η) ^ 50)",
            "2 ^ ((digitCount η) ^ 3)", "3 ^ heightThreshold (eta δ)",
            "δ / (1 + 2 * δ)")
    for i, frag in enumerate(want):
        both = (chal is not None and stmt is not None
                and frag in chal.decode() and frag in stmt.decode())
        run.ok("G.constants.%d" % i, both, frag)


# ---------------------------------------------------------------- stage H

def archive_rows(run, name, text, anchors):
    lines = text.split("\n")
    for fname, ln, sub in anchors:
        if fname != name:
            continue
        run.ok("H.%s.L%d" % (name, ln), ln - 1 < len(lines) and sub in lines[ln - 1],
               sub[:40])


def tally_rows(run, rows, tally):
    got = collections.Counter(r[3] for r in rows)
    run.ok("H.rows.count", len(rows) == 41 and len(set(r[0] for r in rows)) == 41)
    run.ok("H.rows.order", [r[0] for r in rows] == sorted(r[0] for r in rows))
    run.ok("H.rows.tally", dict(got) == tally, dict(got))
    run.ok("H.rows.none_implied", got["IMPLIED"] == 0)


def stage_archive(run, tar_path):
    with open(tar_path, "rb") as f:
        raw = f.read()
    run.ok("H.tar.sha256", hashlib.sha256(raw).hexdigest() == ARCHIVE_SHA)
    total = 0
    texts = {}
    with tarfile.open(tar_path) as tar:
        for member in tar.getmembers():
            if not member.name.endswith(".lean"):
                continue
            text = tar.extractfile(member).read().decode("utf-8")
            texts[os.path.basename(member.name)] = text
            total += text.count("\n")
    run.ok("H.tar.files", len(texts) == 41, len(texts))
    run.ok("H.tar.lines", total == 7424, total)
    run.ok("H.tar.names", sorted(texts) == [r[0] + ".lean" for r in ARCHIVE_ROWS])
    for name, text in sorted(texts.items()):
        archive_rows(run, name, text, ARCHIVE_ANCHORS)
        archive_rows(run, name, text,
                     [(r[0] + ".lean", r[1], r[2]) for r in ARCHIVE_ROWS])
        run.ok("H.%s.stub" % name,
               text.count("theorem statement : Statement := sorry") == 1)
    tally_rows(run, ARCHIVE_ROWS, ARCHIVE_TALLY)


# ---------------------------------------------------------------- stage M

def detected(fn):
    probe = Run()
    fn(probe)
    return len(probe.failed) > 0


def mutations():
    sample = b"line one\nlabel{thm:x}\nline three\n"
    good = hashlib.sha256(sample).hexdigest()
    anchors = [("S", 2, "label{thm:x}")]
    arch = "def a := 1\ndef b := tower 3 (12 * n + 90)\n"
    return [
        ("custody digest altered",
         lambda r: custody_rows(r, "S", sample, good[:-1] + ("0" if good[-1] != "0" else "1"),
                                3, anchors)),
        ("custody anchor shifted by one line",
         lambda r: custody_rows(r, "S", sample, good, 3, anchors, shift=1)),
        ("archimedean width increment lambda instead of lambda/2",
         lambda r: model_rows(r, "x", d1_frame(2), Fraction(1), Fraction(3, 2),
                              inc=Fraction(1))),
        ("tight frame with one sign flipped",
         lambda r: d1_rows(r, 3, flip=True)),
        ("frame saturation with the wrong increment",
         lambda r: d1_rows(r, 4, inc=Fraction(1))),
        ("archimedean place omitted from the product inequality",
         lambda r: model_rows(r, "x", [[1, 0], [0, 27]], Fraction(1), Fraction(1),
                              omit_inf=True)),
        ("operation bound without the norm term",
         lambda r: operation_rows(r, [[3, 1, 4], [1, 5, 9]], 5, 2, Fraction(1),
                                  Fraction(3, 2), drop_norm=True)),
        ("integral index claimed invariant under the scalar 32",
         lambda r: scaling_rows(r, [[1, 0, 3], [0, 10, 20]], 32,
                                claim_index_invariant=True)),
        ("function field: wrong sign of the degree valuation",
         lambda r: stage_function_field(r, wrong_sign=True)),
        ("Mason bound claimed for a Frobenius triple",
         lambda r: frobenius_rows(r, 5, claim_mason=True)),
        ("size computed at the distinguished embedding only",
         lambda r: pell_rows(r, distinguished_only=True)),
        ("Pell recurrence altered",
         lambda r: pell_rows(r, bad_step=True)),
        ("covering over Q with radius M/8",
         lambda r: cover_q_rows(r, shrink=8)),
        ("covering over Q(sqrt 2) below the covolume",
         lambda r: cover_sqrt2_rows(r, product=Fraction(1, 2))),
        ("covering claimed for the reducible order",
         lambda r: reducible_rows(r, claim_cover=True)),
        ("menu identity with constant 10",
         lambda r: menu_rows(r, const=10)),
        ("tower chain with T_1 exponent 4*10^10",
         lambda r: tower_rows(r, top=4 * 10 ** 10)),
        ("Witt length replaced by 1",
         lambda r: lean_constant_rows(r, witt_override=1)),
        ("split family with even r",
         lambda r: split_rows(r, rs=(4,))),
        ("split factor r^8+2",
         lambda r: split_rows(r, rs=(3,), plus=2)),
        ("epsilon 1/510",
         lambda r: split_rows(r, rs=(), eps_den=510)),
        ("witness prime shifted by two",
         lambda r: witness_rows(r, q=463299)),
        ("local weight without the gcd term",
         lambda r: witness_rows(r, weight_with_gcd=False)),
        ("marked form with the factor t - 2 counted twice",
         lambda r: form_rows(r, duplicate=True)),
        ("prescribed constant 0 in place of -60",
         lambda r: form_rows(r, const=0)),
        ("planted black-box citation of the transport theorem",
         lambda r: transport_rows(r, [(6613, "Section~H1c"),
                                      (8729, "Theorem~H.1")],
                                  lines=[6613, 8729])),
        ("planted macro reference to the transport theorem",
         lambda r: style_rows(r, "S", "text\nby Theorem~\\AdelicRef"
                                      "{theorem.technical.H.1}{H.1}(3)\n")),
        ("one more black-box call claimed for the Monodromy paper",
         lambda r: monodromy_rows(r, "a\nTheorem~\\AdelicRef"
                                     "{theorem.technical.H.1}{H.1}(3)\nb\n",
                                  want_lines=[2], want_blackbox=[2, 3])),
        ("one archive row booked as implied",
         lambda r: tally_rows(r, [ARCHIVE_ROWS[0][:3] + ("IMPLIED",)]
                              + ARCHIVE_ROWS[1:], ARCHIVE_TALLY)),
        ("planted sorry in Lean source",
         lambda r: scanner_selftest(r, plant="sorry")),
        ("planted axiom in Lean source",
         lambda r: scanner_selftest(r, plant="axiom")),
        ("archive anchor on the wrong line",
         lambda r: archive_rows(r, "X.lean", arch, [("X.lean", 1, "tower 3")])),
        ("cutoff claimed below tower 4 of 50w + 1",
         lambda r: bridge_rows(r, shift=-1)),
        ("fixed-degree constant at degree one claimed to follow from the cutoff",
         lambda r: bridge_rows(r, flip_fixed=True)),
        ("slope-two threshold one index too early",
         lambda r: slope_two_rows(r, tshift=-1)),
        ("radical dictionary without the x - 1 condition",
         lambda r: dictionary_rows(r, drop_minus_one=True)),
        ("height threshold claimed to be tower 2 of 3 / eta",
         lambda r: other_exponent_rows(r, flat=True)),
        ("unbounded-degree clause claimed from one fixed exponent u",
         lambda r: growth_rows(r, fixed_u=0.125)),
        ("cutoff claimed to be the least multiplier the tolerance theorem gives",
         lambda r: tolerance_rows(r, bin_shift=1)),
        ("slope-two threshold of the tolerance theorem one index too early",
         lambda r: slope_two_tol_rows(r, tshift=-1)),
    ]


# ---------------------------------------------------------------- driver

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--ext-root", help="directory holding the manuscripts")
    ap.add_argument("--lean-repo", help="git checkout of openai/math")
    ap.add_argument("--rev", default=PIN)
    ap.add_argument("--archive-tar", help="statements_only.tar")
    ap.add_argument("--require-all", action="store_true",
                    help="fail if an optional stage was not run")
    ap.add_argument("--json", help="write a machine-readable summary here")
    ap.add_argument("--verbose", action="store_true")
    a = ap.parse_args()

    run = Run()
    skipped = []
    if a.ext_root:
        stage_custody(run, a.ext_root)
    else:
        skipped.append("A")
    stage_model(run)
    stage_function_field(run)
    stage_conjugates(run)
    stage_interface(run)
    stage_split(run)
    stage_form(run)
    stage_bridge(run)
    scanner_selftest(run)
    tally_rows(run, ARCHIVE_ROWS, ARCHIVE_TALLY)
    if a.lean_repo:
        stage_lean(run, a.lean_repo, a.rev)
    else:
        skipped.append("G")
    if a.archive_tar:
        stage_archive(run, a.archive_tar)
    else:
        skipped.append("H")

    muts = [(name, detected(fn)) for name, fn in mutations()]
    missed = [name for name, hit in muts if not hit]

    by_stage = collections.OrderedDict()
    for name, okay, _ in run.rows:
        st = name.split(".")[0]
        good, tot = by_stage.get(st, (0, 0))
        by_stage[st] = (good + int(okay), tot + 1)
    for st, (good, tot) in by_stage.items():
        print("stage %s: %d/%d" % (st, good, tot))
    for note in run.notes:
        print("note  " + note)
    for name, okay, detail in run.rows:
        if a.verbose or not okay:
            print("%s %s %s" % ("PASS" if okay else "FAIL", name, detail))
    for name, hit in muts:
        if a.verbose or not hit:
            print("%s mutation: %s" % ("DETECTED" if hit else "MISSED", name))
    passed = len(run.rows) - len(run.failed)
    status = not run.failed and not missed and not (a.require_all and skipped)
    print("checks %d/%d  mutations detected %d/%d  skipped stages %s"
          % (passed, len(run.rows), len(muts) - len(missed), len(muts),
             ",".join(skipped) or "none"))
    print("RESULT " + ("PASS" if status else "FAIL"))
    if a.json:
        with open(a.json, "w") as f:
            json.dump({"pin": a.rev, "checks": len(run.rows), "passed": passed,
                       "mutations": len(muts), "detected": len(muts) - len(missed),
                       "skipped": skipped, "by_stage": by_stage,
                       "notes": run.notes, "result": "PASS" if status else "FAIL"},
                      f, indent=1)
            f.write("\n")
    return 0 if status else 1


if __name__ == "__main__":
    sys.exit(main())
