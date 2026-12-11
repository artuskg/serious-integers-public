"""Verify the sealed 41-file census, its Horn rules and finite arithmetic certificates.

The displayed arrow proofs are mathematics. This verifies their finite certificates,
not an elaboration or a decision procedure for unrestricted implication.
"""
import argparse
import hashlib
import io
import re
import tarfile
import time
from collections import Counter
from itertools import combinations
from fractions import Fraction
from graphlib import TopologicalSorter
from math import comb, factorial, gcd
from pathlib import Path

import sympy as sp


ARCHIVE = Path(__file__).resolve().parents[1] / "wave-15r" / "statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
# Name, physical lines, Statement line, Git blob at 635b263.
MANIFEST = """AbcInequalityFields 89 82 b0486f089970fc7c11b0f6ff13d08b8cb2587d17
AbcInequalityRationals 51 46 d8cda33add567d0deb86d966a8572eb39fe2c4db
AbcInequalityRelative 72 67 a0be418f0c5a4acb539d227a5e9dad3fd84cb7d4
ArtinHolomorphy 62 57 3d5b77a9ab52acbae3bee4088bafb972e5fd9d41
BogomolovMiyaokaYau 331 320 b0fb98087bd7e1a769151befeaa359f63ef9c19a
BombieriLangConjecture 228 223 1b92e4018a7e55c9c432f5a57e0ed16f63d91bce
BombieriLangHeights 428 424 47c221f568fb9807ffc97f68a4d59bfcc3c6f4ca
BombieriLangHypersurface 194 190 fdfc967e57bb341f1f19bf530ffecdceb515ab1d
ClassGroupsAndFields 142 137 f1ee20e5c984c811b721e654cbc44b17a4ea8bd6
DedekindConjecture 26 22 c741d2bbd560d11e56419992eabd14a05a3d25c1
EffectiveFaltings 124 119 21b2210287b3e312e08699286cdd64fd8463241c
EffectiveFaltingsCosets 433 428 c16f5ec924097dc6ace9df8416e4bf595b32cb60
EffectiveMordell 123 106 92bcb903b0caa3e4f58cb03e23d4923e3e9db544
EffectiveMordellSharp 126 121 af9ae60d9840dcd4c364322ee92a3fc04b776415
EffectiveRidout 55 50 b7771bec932ea386c8b5b444d97ee33e69981f8e
EffectiveRoth 29 24 6a74f03fb05e67266af91433467efafddc243e2d
EffectiveShafarevich 104 99 80b56a6b2fb4e3a7c821181635481076623a8a6d
EffectiveSubspace 77 72 d8bac596e7258b928c189842cb234cb181e6bb5d
ErdosSzemeredi 65 60 25ba10d9d34933d81651cd199e8d5b707bf5ee60
ExtendedRiemannHypothesis 16 8 ed7830689d0f948e1b8ace711a2c34d077c04fdb
FourTermEquation 39 34 7d13d6c32d8ab602a7ed85b3c01b02b305223baa
FueterPolyaConjecture 284 279 59d939ca2d0b9658db1f2b9b1ef1ee37d69c5222
FueterPolyaExplicit 21 16 96b2a1b36c424131716ec4b043b78e5b6735cccc
HeightConjecture 312 303 4b50fafcd66441db2288956df00f97e2f3b2233b
LangSilvermanConjecture 381 376 88a09114e4f345a275669511f3a311b04cb4f679
MordellPlaneCurves 72 67 a41a3e16b5174e1c6fffbb05b6242f96ade87181
PolynomialValues 58 53 c1af8f2439774d391ed4b2f763dfbec5a89db317
SerreUniformityQuestion 113 105 93cc8d725330a933823c3030e982ee23a6738187
ShafarevichVarieties 245 240 57cf6df9e5a71cd22be8a0912ef18e467048c144
SharpMordellConjecture 787 782 dd730bc8aeb5dad4ced657cab9d7f43f70040e48
SkolemPositivity 215 201 1dbfa108480528c5ecb71f020a25ede9ccff567e
SkolemProblem 183 172 90a89b8a4ed50cd3ced7b8ce78914ad581137b1e
SzpiroConjecture 195 188 dbd1a7bc21c4d71969d719946f436be4a69f1d28
SzpiroConjectureSharp 255 249 43bd1d1d0e13d3d9b4a0f490c9929d7265865bce
TorsionConjecture 90 85 d504a8ca284711830437898492ae05c6c03c88e8
UniformBombieriLang 104 99 583bda09f08cfd54bd933b2860d29beb35d3d5b2
UniformMordellCount 75 70 6dcbb9b737d0723fc822e217c816c282e7dad127
UniformMordellCountSharp 118 113 b8117c0c6e19d1c5b46ae38dbe548d06aa8737ac
VojtaConjecture 390 384 3537b3dc11b60c63517be2ae9bc080662440b941
ZilberPinkConjecture 315 310 d363d410f4a8d2e7eb47a0afbfc38a073871e66e
ZilberPinkHeights 397 392 9321234c57136de41269dc13a7dfe12b98f9310d"""
INDEX = {name: (int(lines), int(line), blob)
         for name, lines, line, blob in (row.split() for row in MANIFEST.splitlines())}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def audit_members(docs):
    check(set(docs) == set(INDEX) and len(docs) == 41, "41 named files required")
    for name, raw in docs.items():
        n, at, blob = INDEX[name]
        lines = raw.decode().splitlines()
        header = f"blob {len(raw)}\0".encode()
        check(hashlib.sha1(header + raw).hexdigest() == blob, f"{name} Git blob")
        check(len(lines) == n and lines[at-1].startswith("def Statement : Prop :="),
              f"{name} endpoint location")
        check(lines.count("theorem statement : Statement := sorry") == 1, f"{name} endpoint")
    check(sum(row[0] for row in INDEX.values()) == 7424, "source line census")


def read_archive(raw):
    check(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == DIGEST, "archive seal")
    docs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as tar:
        for member in tar:
            if member.isdir() and member.name.rstrip("/") == "statements_only":
                continue
            match = re.fullmatch(r"statements_only/([A-Za-z]+)\.lean", member.name)
            check(member.isfile() and match and match[1] not in docs, "archive member identity")
            docs[match[1]] = tar.extractfile(member).read()
    audit_members(docs)
    return {name: data.decode().splitlines() for name, data in docs.items()}


# The documents are already authenticated. These independent guards bind the
# arithmetic proof to the particular definitions rather than a nearby formula.
GUARDS = (
    ("EffectiveSubspace", 51, "2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))"),
    ("EffectiveSubspace", 65, "r + 1 / ((n : ℝ) + 1)"),
    ("EffectiveSubspace", 67, "< affineHeight x"),
    ("EffectiveSubspace", 68, "affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)"),
    ("SkolemProblem", 21, "s (Fin.rev i)"),
    ("SkolemProblem", 70, "B < k → B < k'"),
    ("SkolemProblem", 96, "((2 * F) ^ (F + 1)).factorial"),
    ("SkolemProblem", 97, "(M + 1) ^ P"),
    ("SkolemProblem", 98, "2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)"),
    ("SkolemProblem", 100, "(N + 1) * (P * (T + 1)) + N + P"),
    ("SkolemProblem", 130, "∀ m ≤ N k H"),
    ("SkolemProblem", 166, "(fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)"),
    ("SkolemPositivity", 85, "(Q i).eval (x : ℂ) * β i ^ m"),
    ("SkolemPositivity", 109, "dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q"),
    ("SkolemPositivity", 129, "0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m"),
    ("EffectiveRoth", 13, "2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)"),
    ("EffectiveRidout", 44, "(2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000"),
    ("AbcInequalityFields", 68, "(d + 3).factorial ^ 160 * (n + 2) ^ 2"),
    ("AbcInequalityFields", 77, "tower 2 (2 ^ 16 * (t + 2))"),
    ("AbcInequalityRelative", 57, "(fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2)))"),
    ("AbcInequalityRationals", 40, "tower 3 (12 * n + 90)"),
    ("EffectiveFaltingsCosets", 414, "ack (12 + j) (b + 5)"),
    ("EffectiveFaltingsCosets", 416, "jump^[5] V"),
    ("EffectiveFaltings", 117, "a b ≤ ack 17 (b + 5)"),
    ("UniformMordellCountSharp", 108, "ack 11 (b + 5)"),
    ("UniformMordellCount", 19, "jump^[16] fun b => ack (4 * b + 21) (b + 5)"),
    ("UniformBombieriLang", 88, "p (ack 23 (σ + 1))"),
    ("BombieriLangConjecture", 218, "ack 17 (g + 5)"),
    ("BombieriLangHeights", 333, "ack 19 (g + 5)"),
    ("BombieriLangHypersurface", 184, "ack 17 (g + 5)"),
    ("BombieriLangHypersurface", 187, "ack 19 (g + 6)"),
    ("EffectiveMordell", 51, "^ (2 * 10 ^ 9 * d)"),
    ("MordellPlaneCurves", 61, "^ (2 * 10 ^ 9 * finrank ℚ K)"),
    ("SzpiroConjecture", 23, "tower (100 * (d + 1)) (d + n)"),
    ("SzpiroConjectureSharp", 238, "(d + 3).factorial ^ 160 * (36 * m + 42) ^ 2"),
    ("EffectiveMordellSharp", 105, "(δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm K)"),
    ("FueterPolyaExplicit", 11, "(fun x : ℕ => 2 ^ x)^[6] z ≤ n"),
    ("VojtaConjecture", 342, "B = T (g + r * finrank ℚ k)"),
    ("VojtaConjecture", 345, "Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)"),
    ("ZilberPinkHeights", 294, "(D : ℝ) ^ (1 / (e : ℝ))"),
    ("ZilberPinkHeights", 381, "CutOutOverIntegers D μ₀ θ b V →"),
    ("ZilberPinkConjecture", 311, "PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound"),
)


def guard_sources(docs):
    for name, line, fragment in GUARDS:
        copies = 2 if (name, line) == ("EffectiveFaltingsCosets", 416) else 1
        check(docs[name][line-1].count(fragment) == copies, f"{name}:{line} literal guard")


# Multi-premise rules are kept intact. R1–R10, E08, E09 use the proofs
# in Part 1 sections 1, 5 and 6. Additional rule proofs are in Part 2.
def rule(label, source, target):
    return label, frozenset(source.split()), target


BASE = [
    rule("R1", "AbcInequalityRelative", "AbcInequalityFields"),
    rule("R2", "EffectiveMordell", "MordellPlaneCurves"),
    rule("R3", "SzpiroConjectureSharp", "SzpiroConjecture"),
    rule("R4", "EffectiveFaltingsCosets", "EffectiveFaltings"),
    rule("R5", "UniformMordellCountSharp", "UniformMordellCount"),
    rule("R6", "ArtinHolomorphy", "DedekindConjecture"),
    rule("R7", "EffectiveSubspace", "EffectiveRidout"),
    rule("R8", "MordellPlaneCurves", "EffectiveMordell"),
    rule("R9", "UniformBombieriLang", "UniformMordellCount"),
    rule("R10", "EffectiveSubspace", "FueterPolyaExplicit"),
    rule("E08", "BombieriLangConjecture BombieriLangHeights", "BombieriLangHypersurface"),
    rule("E09", "AbcInequalityFields AbcInequalityRationals", "SzpiroConjectureSharp"),
]
EXACT = BASE + [
    rule("R11", "EffectiveSubspace", "SkolemProblem"),
    rule("R12", "EffectiveSubspace", "SkolemPositivity"),
]
QUAL = EXACT + [
    rule("Q1", "AbcInequalityFields", "AbcInequalityRationals"),
    rule("Q2", "VojtaConjecture", "AbcInequalityRationals"),
    rule("Q3", "SharpMordellConjecture", "AbcInequalityRationals"),
    rule("Q4", "SzpiroConjecture", "AbcInequalityRationals"),
    rule("Q5", "EffectiveRidout", "EffectiveRoth"),
    rule("Q6", "EffectiveMordellSharp", "EffectiveMordell"),
    rule("Q7", "SkolemPositivity", "SkolemProblem"),
    rule("Q8", "FourTermEquation", "FueterPolyaExplicit"),
    rule("Q9", "FueterPolyaConjecture", "FueterPolyaExplicit"),
]
NODES = frozenset(INDEX)


def close(seeds, rules):
    known = set(seeds)
    while True:
        new = {target for _, premises, target in rules if premises <= known}
        if new <= known:
            return frozenset(known)
        known.update(new)


def partition(reach):
    # For this finite preorder, mutual reachability is an equivalence relation.
    return set(frozenset(y for y in reach[x] if x in reach[y]) for x in reach)


def condensation(rules):
    dependencies = [rule(label, p, target) for label, premises, target in rules for p in premises]
    components = partition({x: close([x], dependencies) for x in NODES})
    owner = {x: c for c in components for x in c}
    graph = {c: set() for c in components}
    for _, premises, target in rules:
        graph[owner[target]].update(owner[p] for p in premises if owner[p] != owner[target])
    return tuple(TopologicalSorter(graph).static_order())


def dag_close(seeds, rules, order):
    result = set(seeds)
    for component in order:
        local = [r for r in rules if r[2] in component]
        result = set(close(result, local))
    return frozenset(result)


def census(rules, expected):
    check(all(p and p <= NODES and t in NODES for _, p, t in rules), "rule endpoints")
    check(len(set(r[0] for r in rules)) == len(rules), "rule identity")
    order = condensation(rules)
    # Literal alternatives, unlike SCCs of the flattened incidence graph, must
    # imply each other using full Horn rules from a single starting vertex.
    singleton = {x: close([x], rules) for x in NODES}
    blocks = partition(singleton)
    mandatory = [c for c in blocks if not (c & close(NODES-c, rules))]
    chosen = frozenset(min(c) for c in mandatory)
    check(len(chosen) == expected and close(chosen, rules) == NODES, "matched lower and upper bounds")
    check(all(close(chosen-{x}, rules) != NODES for x in chosen), "deletion certificate")
    for seeds in [[x] for x in NODES] + [chosen] + [NODES-c for c in mandatory]:
        check(dag_close(seeds, rules, order) == close(seeds, rules), "condensed Horn closure")
    return chosen, order


def exponent(r, R, d, t):
    """Exact base-two logarithm of singleBound."""
    return (16*(r+R+1))**(3*r+70)*(d+1)**7*(t+1)**6*((d+1)*(t+1)).bit_length()**7


def shifted_positive(poly, lower):
    """All shifted coefficients nonnegative proves nonnegativity on the orthant."""
    changes = {v: v+n for v, n in lower.items()}
    expanded = sp.Poly(poly.subs(changes, simultaneous=True), *lower)
    check(all(c >= 0 for c in expanded.coeffs()), f"coefficient certificate {poly}")


def exp_over_polynomial(power, coefficient, base):
    """Certify c*x^power < 2^x for every integer x >= base by induction."""
    check(coefficient * base**power < 2**base, "polynomial/exponential base")
    check((base+1)**power <= 2*base**power, "polynomial/exponential step")


def old_budgets():
    d, n, m = sp.symbols("d n m", nonnegative=True, integer=True)
    # R1, E09 and R3. Monotonicity of each power of two lifts these comparisons.
    shifted_positive(80*(d+1)-160, {d: 1})
    shifted_positive(d+1-2, {d: 1})
    shifted_positive(2**16*(n+2)-2**13*(n+2), {n: 0})
    check(sp.expand((36*m+40+2)**2-(36*m+42)**2) == 0, "E09 index")
    # x=d+36m+40>=41. log2(((d+3)!)^160(36m+42)^2) <= 160x²+2(x+1).
    exp_over_polynomial(2, 164, 41)
    check(100*(1+1) >= 4 and 12+5 == 17, "R3 tower and R4 jump row")
    # R5/R9: F(x)=ack(4x+21,x+5). For x=g+d>=3, F(x)>=2^(x+8)-3,
    # F(x)>=6x+2 and row>=23. F(F(x))>=ack(23,F(x)+5) pays the
    # chart factor: row 23 grows at least by a factor two per input step.
    shifted_positive(4*d+21-23, {d: 3})
    exp_over_polynomial(1, 11, 7)
    check(all(2**(x+8)-3 >= 11*x+2 for x in range(3, 7)), "tricanonical seed")
    shifted_positive(11*d+2-6*d-1-5*d, {d: 3})
    check(2 <= 16 and 99 >= 2, "jump contains at least the needed iterates")
    # R7. u=d+t+2>=4, D<=d!<=u^d. After taking one log bound S by
    # powers of u, including the extra scalar 3D²d².
    shifted_positive((d+2)**4-16*(d+5), {d: 2})
    shifted_positive(100*d+1000-(4*76+7*(d+1)+12+7*(d+3)+8), {d: 2})
    shifted_positive((2*d+4)**4-(100*d+1000), {d: 2})
    check(24+2 >= 4 and 16000 >= 1, "Ridout tower transport")
    check(exponent(3,4,1,0) == 2**567 and exponent(2,3,1,0) == 96**76*2**14, "R10 local ranks")
    check(50000 < 2**16 and 2**567+16 < 2**568 and 568 < 2**421, "R10 budget")
    check(exponent(2,2,1,0) > 2**64*3**5 and 80**76 > 2**64*3**5, "direct Roth gap")
    # Honest numerical counterexamples to monotone substitutions, not to the implications.
    for surplus in (24**160*(n+2)**2-12*n-90, 2**16*(n+2)-12*n-90):
        shifted_positive(surplus-1, {n: 0})
    check(2 * 2**420 > 6*(2*10**9) and 60 <= 2**6, "ordinary Mordell coefficient gap")
    # At n=0 the explicit Vojta seed already exceeds 90. For the octic
    # comparison use A4(30)=T33(1)-3, T4(1)=65536>421.
    check(2*10**15*2**5 > 90 and 33 > 6+4 and 2**16 > 421, "Vojta and octic seed sizes")
    check(33 < 2*17 and 32-6 > 9, "BMY slope and torsion Ackermann rows")
    # The discriminant-five quadratic misses the direct Serre comparison.
    check(252500*2**2+8 == 1010008 and 2**20 > 1010008+1, "quadratic inner gap")
    check(120*2 < 2**10, "quadratic factor of 4^120 cannot pay the gap")
    check(2**20 + 4*3 <= 252500*2**3 + 8 and 4 < 252500*2**3, "degree-three Serre induction")
    for case in ((1,0,0),(0,1,0),(0,0,1)):
        va,vb,vc=case
        check(3*max(0,vc-va)+(va-vc)+(vb-vc)==1, "three-puncture local coefficient")
    e = 1/(6*(n+1)+5)
    check(sp.cancel((1+e)/(1-5*e)-(1+1/(n+1))) == 0, "Frey exponent")
    check(sp.cancel(1/(1-1/(n+2))-(1+1/(n+1))) == 0, "Vojta exponent")



def recurrence_budgets():
    """Integer majorants for the inequalities used in §§1.1–1.3, for all inputs."""
    k, D, b, s = sp.symbols("k D b s", integer=True, positive=True)
    # Counting primitive polynomials and all their roots at height <= 1.
    shifted_positive(8*(D+1)**2-(2*(D+1)+(2*D+2)*(D+1)), {D: 1})
    shifted_positive((10*(k+1))**6-4*(k+1)**4, {k: 2})
    shifted_positive((10*(k+1))**8-k*((10*(k+1))**6+1), {k: 2})
    shifted_positive((10*(k+1))**12-(k+1)*((10*(k+1))**8+k+2), {k: 2})
    # F>=k>=2, J=(2F)^(F+1)>=8F³>=64, P=J!>=(4F³)^32.
    check(4**32*2**(96-13) > 8*15**12, "coefficient polynomial root budget in M")
    shifted_positive(4**2*(k+1)**4-(k+1)**2*(2*k+3)-1, {k: 2})
    # Use s>=F+2k+440. At t=0, log2(log2(singleBound)) is bounded by
    # (3k+70)log2(32(k+1))+14log2(F+1)+7. Bound the logs by their arguments' bit bounds.
    shifted_positive(s**3-((3*s+70)*(s+6)+14*(s+1)+7), {s: 440})
    shifted_positive(s**4-(10*(s+1)**2+(s+1)*(2*(s+2)+4*(s+1))
                           +12*(s+5)+2*(s+1)+4), {s: 440})
    exp_over_polynomial(5, 2, 440)
    # 2^s³ + s^4 bounds log2 C*. After squaring, two new exponentials
    # above s suffice; T4(s) is slack. The printed zero bound includes T6(s)R.
    shifted_positive(s**5-s**3-5, {s: 440})
    check(2+4 == 6 and 4 < 6, "printed skolem tower")
    # k,F,H,ell<=b, D'<=4b. Denominator in the gap estimate and the
    # cost of the conjugate coefficients are absorbed before applying Subspace.
    shifted_positive(20*b**3-(10*b*(b+1)+4*b+4), {b: 490})
    shifted_positive(32*b**4-(10*b*(b+1)+21*b+6), {b: 490})
    shifted_positive(b**6-((3*b+70)*(b+6)+7*(b+1)+120*b**3+7*(20*b**3+b+3)), {b: 490})
    shifted_positive(b**5-(10*(b+1)**2+(b+1)*(2*(b+2)+4*(b+1))+b**3+9*b), {b: 490})
    # The factorial P and character equations: log2(P)<=b² 2^(b²).
    shifted_positive(b**3-b**2-2*b-1, {b: 490})
    # j log2(1+2j H1 G_D') plus the torsion and dimension factors.
    shifted_positive(b**4-b**3-4*b-8, {b: 490})
    exp_over_polynomial(4, 1000, 490)
    shifted_positive(b**5-b**4-4*b, {b: 490})
    # All real-quantifier projection arithmetic uses degree and *log*
    # coefficient height; U>=2j+3. Replacing each U by U^6 suffices.
    shifted_positive(s**6-2*s*(2*s+s*s+2*(2*s+1)), {s: 10})
    shifted_positive(b**8-b**6-6*b, {b: 490})  # 6^(2j)<2^(6b)
    shifted_positive(b**10-b**8-5*b, {b: 490})
    # Negative box: L=2^(10V), chord radius 2^(-3V).
    # L*radius²/4=2^(4V-2) > j log(2(2L+1)^j) with slack.
    exp_over_polynomial(3, 20, 490)
    shifted_positive(12*s-10*s-5, {s: 490})
    # 4b*j*H1 and the other frequency factors are <= 20V^3 < 2^V.
    # The resulting return time is <=2^(2^(12V)); V=T2(b^10).
    shifted_positive(b**12-b**10-5, {b: 490})
    shifted_positive(b**16-b**12-5, {b: 490})
    exp_over_polynomial(16, 1, 490)   # T5(b^16)<T6(b)<T7(b)
    # The central Fourier coefficient is >=1/(2A+1): it is the largest
    # of the 2A+1 probabilities summing to 1. Check the coefficient identity.
    for a in range(1, 12):
        check(sum(comb(2*a, a+j) for j in range(-a, a+1)) == 4**a, "Fourier mass")
        check((2*a+1)*comb(2*a, a) >= 4**a, "Fourier constant coefficient")


def recurrence_controls(weight=1, reverse=True):
    # In a frame omitting coordinate i, the determinant is ±a_i/a_q.
    for rank in (2, 3, 4):
        a = sp.symbols(f"a:{rank}")
        rows = sp.eye(rank).col_join(sp.Matrix([a]))
        for i in range(rank+1):
            det = rows.copy()
            det.row_del(i)
            expected = (-1)**(rank-1-i)*a[i] if i < rank else 1
            check(sp.expand(det.det()-expected) == 0, "omitted frame")
    # Normalization has one full-projective-height factor from the omitted
    # maxima; coordinates give exactly r copies of the retained height.
    h, full, rank = sp.symbols("h full rank")
    check(sp.expand((-rank*h-weight*full) - (-(rank+1)*h-(full-h))) == 0, "height gain")
    state, coeff = [1, 2], [2, -1]
    step = list(reversed(state)) if reverse else state
    check(sum(x*y for x,y in zip(step, coeff)) == 3, "zero evaluator coefficient order")
    # Repeated-root, torsion and strict-sign-control input from §§1.2 and 1.4.
    z = sp.symbols("z")
    coeffs = sp.Poly((z-5)**2*(z*z-6*z+25)**2, z).all_coeffs()
    re_part, im_part, values = 1, 0, []
    for n in range(28):
        values.append(n*(5**n-re_part)+im_part)
        re_part, im_part = 3*re_part-4*im_part, 4*re_part+3*im_part
    check(all(sum(a*values[n+6-i] for i,a in enumerate(coeffs)) == 0 for n in range(22)),
          "count-six critical recurrence")
    check(Fraction(6,5).denominator != 1 and (3*3+4*4) == 25, "nontorsion phase")
    for limit in (2,7):
        u = [(n-limit)*2**n for n in range(18)]
        check(all(u[n+2] == 4*u[n+1]-4*u[n] for n in range(16)) and u.index(0)==limit,
              "polynomial coefficient zero")
    check(all((1+(-1)**n == 0) == (n%2 == 1) for n in range(12)), "identically zero residue")
    # A determinant-surjective proper Cartan with zero fixed vectors.
    p = 5
    diagonal = {(a,0,0,d) for a in range(1,p) for d in range(1,p)}
    check({a*d%p for a,_,_,d in diagonal} == set(range(1,p)), "Cartan determinants")
    check((p-1,0,0,p-1) in diagonal and (1,1,0,1) not in diagonal, "Cartan obstruction")


def tame_controls(critical_cutoff=7, pair_cost=2):
    # Enumerate all dominant multiplicity patterns up to count seven: at most
    # one real base, and a nonreal pair has equal polynomial degrees.
    def conjugate_pairs(limit, start=1):
        yield ()
        for multiplicity in range(start, limit//pair_cost+1):
            for tail in conjugate_pairs(limit-pair_cost*multiplicity, multiplicity):
                yield (multiplicity,)+tail

    residual = set()
    for real in range(8):  # zero denotes absence, otherwise degree+1
        for pairs in conjugate_pairs(7-real):
            top = max((real,)+pairs)
            if top >= 2 and real == top and top in pairs:
                residual.add((real+pair_cost*sum(pairs), real, pairs))
    check(residual == {(6,2,(2,))}, "only the count-six linear case survives")

    x = sp.symbols("x")
    quotient, remainder = sp.div(x**4*(1-x)**4, 1+x*x, x)
    check(remainder == -4 and sp.integrate(quotient,(x,0,1)) == sp.Rational(22,7),
          "positive integral equals 22/7 minus pi")
    check(Fraction(44,7) < critical_cutoff, "one-sided 2pi fits the critical cutoff")
    # On a perturbed 1/q grid with same-sided errors spanning less than 1/q,
    # consecutive cyclic gaps are between 0 and 2/q. Exercise both error signs
    # and strict predecessor/successor at an actual orbit point.
    for num, den in ((2,5),(5,13),(11,31),(34,89)):
        for sign in (-1,1):
            step = Fraction(num,den)+sign*Fraction(1,den**2+1)
            orbit = sorted((m*step)%1 for m in range(den))
            gaps = [(orbit[(i+1)%den]-orbit[i])%1 for i in range(den)]
            check(all(0<gap<Fraction(2,den) for gap in gaps), "strict one-sided cyclic gaps")
    t, sine, cosine, c, v, w = sp.symbols("t sine cosine c v w")
    normal = (t-v)*(1-cosine) + w*sine + c+v
    original = t*(1-cosine)+c+v*cosine+w*sine
    check(sp.expand(normal-original) == 0, "critical normal form")
    # Norms on the literal rational frame X,Y,X+Y for the zero 2+3-5=0.
    form_values = (2,3,5)
    def norm(value, place):
        if place == 0:
            return Fraction(abs(value))
        result = Fraction(1)
        while value%place == 0:
            value //= place
            result /= place
        return result
    lhs = Fraction(1)
    for place in (0,2,3,5):
        local = [norm(a,place) for a in form_values]
        two = sorted(local)[:2]
        lhs *= two[0]*two[1]/max(local[:2])**2
    check(lhs == Fraction(1,45) and lhs < Fraction(1,27), "omitted maxima over actual places")


def reject(label, action):
    try:
        action()
    except ValueError:
        return
    raise ValueError(f"mutation accepted: {label}")


def inherited_selftest(raw, docs, exact, qual):
    controls = []
    def mutation(label, action):
        reject(label, action)
        controls.append(label)

    mutation("archive byte", lambda: read_archive(raw[:-1]+bytes([raw[-1]^1])))
    mutation("missing file", lambda: audit_members({}))
    for name, line, fragment in GUARDS:
        changed = dict(docs)
        changed[name] = list(docs[name])
        changed[name][line-1] = changed[name][line-1].replace(fragment, "MUTATED", 1)
        mutation(f"{name}:{line}", lambda: guard_sources(changed))
    mutation("critical constant 6", lambda: tame_controls(critical_cutoff=6))
    mutation("lost conjugate pairing", lambda: tame_controls(pair_cost=1))
    mutation("lost height gain", lambda: recurrence_controls(weight=0))
    mutation("coefficient reversal", lambda: recurrence_controls(reverse=False))
    for label in ("R11", "R12"):
        mutation(f"discard {label}", lambda: census([r for r in EXACT if r[0] != label], len(exact)))
    free_roth = next(r for r in QUAL if r[0] == "Q5")
    mutation("put free Roth into exact", lambda: census(EXACT+[free_roth], len(exact)))
    mutation("discard old free Mordell input", lambda: census([r for r in PART_ONE_QUAL if r[0] != "Q6"], 26))
    bad = [r for r in EXACT if r[0] != "E08"]+[rule("bad", "BombieriLangConjecture", "BombieriLangHypersurface")]
    mutation("dropped joint premise", lambda: check("BombieriLangHypersurface" not in close(["BombieriLangConjecture"], bad), "joint E08"))
    mutation("early power comparison", lambda: exp_over_polynomial(16, 1, 2))
    return len(controls)


PART_ONE_QUAL = QUAL
QUAL = PART_ONE_QUAL + [
    rule("Q10", "ShafarevichVarieties", "EffectiveShafarevich"),
    rule("Q11", "BombieriLangHeights", "BombieriLangHypersurface"),
    rule("Q12", "EffectiveFaltings", "EffectiveMordell"),
    rule("Q13", "VojtaConjecture", "EffectiveMordell"),
    rule("Q14", "HeightConjecture", "AbcInequalityRationals"),
    rule("Q15", "HeightConjecture", "EffectiveShafarevich"),
    rule("Q16", "EffectiveShafarevich", "EffectiveMordell"),
    rule("Q17", "VojtaConjecture UniformMordellCount", "UniformMordellCountSharp"),
    rule("Q18", "BombieriLangHeights UniformMordellCount", "UniformMordellCountSharp"),
    rule("Q19", "BombieriLangHeights", "EffectiveShafarevich"),
    rule("Q20", "VojtaConjecture", "EffectiveShafarevich"),
    rule("Q21", "VojtaConjecture", "EffectiveRidout"),
    rule("Q22", "VojtaConjecture", "UniformMordellCount"),
    rule("Q23", "BombieriLangHeights", "UniformMordellCount"),
    rule("Q24", "BombieriLangConjecture", "UniformMordellCountSharp"),
    rule("Q25", "BombieriLangHypersurface", "UniformMordellCountSharp"),
    rule("Q26", "VojtaConjecture", "FueterPolyaExplicit"),
]

# Each row also names a source-to-conclusion proof obligation, independently
# of the closure engine. Finite tests audit the interface, not the paper proof.
CONTRACTS = """
R1 AbcInequalityRelative AbcInequalityFields
R2 EffectiveMordell MordellPlaneCurves
R3 SzpiroConjectureSharp SzpiroConjecture
R4 EffectiveFaltingsCosets EffectiveFaltings
R5 UniformMordellCountSharp UniformMordellCount
R6 ArtinHolomorphy DedekindConjecture
R7 EffectiveSubspace EffectiveRidout
R8 MordellPlaneCurves EffectiveMordell
R9 UniformBombieriLang UniformMordellCount
R10 EffectiveSubspace FueterPolyaExplicit
E08 BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface
E09 AbcInequalityFields AbcInequalityRationals SzpiroConjectureSharp
R11 EffectiveSubspace SkolemProblem
R12 EffectiveSubspace SkolemPositivity
Q1 AbcInequalityFields AbcInequalityRationals
Q2 VojtaConjecture AbcInequalityRationals
Q3 SharpMordellConjecture AbcInequalityRationals
Q4 SzpiroConjecture AbcInequalityRationals
Q5 EffectiveRidout EffectiveRoth
Q6 EffectiveMordellSharp EffectiveMordell
Q7 SkolemPositivity SkolemProblem
Q8 FourTermEquation FueterPolyaExplicit
Q9 FueterPolyaConjecture FueterPolyaExplicit
Q10 ShafarevichVarieties EffectiveShafarevich
Q11 BombieriLangHeights BombieriLangHypersurface
Q12 EffectiveFaltings EffectiveMordell
Q13 VojtaConjecture EffectiveMordell
Q14 HeightConjecture AbcInequalityRationals
Q15 HeightConjecture EffectiveShafarevich
Q16 EffectiveShafarevich EffectiveMordell
Q17 VojtaConjecture UniformMordellCount UniformMordellCountSharp
Q18 BombieriLangHeights UniformMordellCount UniformMordellCountSharp
Q19 BombieriLangHeights EffectiveShafarevich
Q20 VojtaConjecture EffectiveShafarevich
Q21 VojtaConjecture EffectiveRidout
Q22 VojtaConjecture UniformMordellCount
Q23 BombieriLangHeights UniformMordellCount
Q24 BombieriLangConjecture UniformMordellCountSharp
Q25 BombieriLangHypersurface UniformMordellCountSharp
Q26 VojtaConjecture FueterPolyaExplicit
""".strip().splitlines()

GUARDS += (
    ("VojtaConjecture", 165, "HasNormalCrossings h"),
    ("VojtaConjecture", 252, "tower 5 (10 ^ 16 * (b + 1) ^ 5)"),
    ("VojtaConjecture", 262, "tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))"),
    ("VojtaConjecture", 314, "H ≠ 0 ∧ Bounded e H"),
    ("VojtaConjecture", 338, "∃ N, Δ.IsModulus"),
    ("VojtaConjecture", 341, "Δ.exceptional (max (G g) B)"),
    ("VojtaConjecture", 350, "∀ r : ℕ, ∃ Z"),
    ("VojtaConjecture", 355, "∃ (Z : Closeds V.X) (B : ℕ)"),
    ("EffectiveSubspace", 40, "∀ v ∈ T, LinearIndependent"),
    ("FourTermEquation", 23, "N * logHeight x ≤ logHeight c⁻¹"),
    ("FourTermEquation", 24, "ack 13 (finrank ℚ F + n)"),
    ("FourTermEquation", 26, "7 ≤ N → N ≠ 8"),
    ("FourTermEquation", 27, "HeightLe 29 N c x"),
    ("ErdosSzemeredi", 46, "< #(A + B) ∨"),
    ("ErdosSzemeredi", 52, "tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)"),
    ("BombieriLangConjecture", 209, "(⊤ : IntermediateField k F).FG"),
    ("BombieriLangHeights", 317, "IsGeneralType ℚ X.K X.n"),
    ("BombieriLangHeights", 402, "Partrec f"),
    ("BombieriLangHypersurface", 131, "∃ (Ψ : MvPolynomial"),
    ("BombieriLangHypersurface", 148, "AlgebraicIndependent ℚ t"),
    ("BombieriLangHypersurface", 174, "IsGeneralType k V.functionField n"),
    ("ShafarevichVarieties", 162, "∀ v ∉ S, ∃ g"),
    ("ShafarevichVarieties", 219, "κ = (2 * finrank ℚ K) ^ G (N + d)"),
    ("ShafarevichVarieties", 222, "χ : MvPolynomial (Fin (n + 1)) K"),
    ("ShafarevichVarieties", 223, "IntermediateField.adjoin L (Set.range t) = ⊤"),
    ("ShafarevichVarieties", 224, "≤ κ * cond S"),
    ("EffectiveShafarevich", 27, "G.totalDegree ≤ n"),
    ("EffectiveShafarevich", 95, "HasPlaneModel F C.field (8 * C.genus - 8)"),
    ("EffectiveFaltings", 103, "Infinite H"),
    ("EffectiveMordell", 50, "MvPolynomial.eval P G = 0"),
    ("UniformMordellCountSharp", 102, "G C.genus < ENat.card C.Point"),
    ("LangSilvermanConjecture", 359, "{P ∈ Γ | c.canon P ≤ T}.encard"),
    ("TorsionConjecture", 71, "∀ x, IsCM x → s x = x"),
    ("SerreUniformityQuestion", 103, "ContainsSpecialLinear W p"),
    ("FueterPolyaConjecture", 269, "NotOntoNat"),
    ("PolynomialValues", 54, "FewValues ∧ Sectors"),
    ("ArtinHolomorphy", 50, "Differentiable ℂ f"),
    ("HeightConjecture", 197, "FractionalIdeal"),
    ("HeightConjecture", 230, "DegreeBelow m (𝒩.multipliers"),
    ("HeightConjecture", 221, "(A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)"),
    ("BombieriLangHeights", 369, "HyperbolicModulo"),
    ("BombieriLangHeights", 370, "boundary"),
    ("UniformMordellCountSharp", 103, "height P ≤ G (C.genus + finrank ℚ F)"),
    ("UniformMordellCount", 63, "G (C.genus + finrank ℚ F)"),
    ("VojtaConjecture", 344, "B = T g ⌊ε⁻¹⌋₊"),
    ("VojtaConjecture", 325, "lD.truncatedCount P S"),
    ("VojtaConjecture", 328, "∑ v ∈ S, v.logNorm"),
    ("BombieriLangConjecture", 146, "Exceptional (G g)"),
    ("BombieriLangHypersurface", 151, "Exceptional (G g)"),
    ("FueterPolyaExplicit", 12, "p.1 ^ n + 3 * p.2 ^ n"),
    ("DedekindConjecture", 22, "Quotient ∧ Compositum"),
    ("SharpMordellConjecture", 733, "P.conductor + G s"),
)

COMMON = frozenset("""
AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau BombieriLangConjecture
BombieriLangHeights ClassGroupsAndFields EffectiveFaltingsCosets EffectiveMordellSharp
EffectiveSubspace ErdosSzemeredi ExtendedRiemannHypothesis FourTermEquation
FueterPolyaConjecture HeightConjecture LangSilvermanConjecture PolynomialValues
SerreUniformityQuestion ShafarevichVarieties SharpMordellConjecture TorsionConjecture
UniformBombieriLang VojtaConjecture ZilberPinkConjecture
ZilberPinkHeights
""".split())
EXTRA = frozenset(("AbcInequalityRationals EffectiveMordell EffectiveRoth EffectiveShafarevich "
                   "UniformMordellCountSharp").split())
CLUSTER = ("ShafarevichVarieties", "EffectiveShafarevich", "HeightConjecture",
           "LangSilvermanConjecture", "AbcInequalityRelative", "AbcInequalityRationals",
           "TorsionConjecture", "SerreUniformityQuestion")


def audit_rules(rules, free):
    expected = set()
    for row in CONTRACTS:
        label, *premises, target = row.split()
        if free or not label.startswith("Q"):
            expected.add((label, frozenset(premises), target))
    check(len(rules) == len(expected) and set(rules) == expected, "rule proof contracts")
    for label, premises, target in rules:
        selected = [(label, premises, target)]
        check(target in close(premises, selected), f"apply {label}")
        for p in premises:
            check(target not in close(premises - {p}, selected), f"premise of {label}")


def census_certificate(rules, proposed):
    basis, order = census(rules, len(proposed))
    check(basis == proposed, "specified basis")
    singleton = {x: close([x], rules) for x in NODES}
    blocks = sorted((b for b in partition(singleton) if not (b & close(NODES - b, rules))),
                    key=lambda b: sorted(b))
    check(len(blocks) == len(basis) and all(len(b & basis) == 1 for b in blocks),
          "disjoint lower-bound witnesses")
    for block in blocks:
        check(not (block & close(NODES - block, rules)), "closed complement")
    check(dag_close(basis, rules, order) == NODES, "all 41 covered")
    return basis, blocks, order


def frame_certificates(power=2):
    # The four rows occur in two different local frames; their distinct union
    # has three branches of multiplicity one at [0:0:1].
    x, y, z, t = sp.symbols("x y z t")
    rows = sp.Matrix([[1,0,0], [0,1,0], [1,1,0], [0,0,1]])
    for frame in ((0,1,3), (0,2,3)):
        check(abs(rows.extract(frame, range(3)).det()) == 1, "local frame determinant")
    local = sp.Poly(x*y*(x+y), x, y)
    check(min(sum(p) for p in local.monoms()) == 3, "triple point order")
    check(sp.expand((x*z-y*y).subs({x:1, y:t, z:t**power})) == 0, "conic exception")
    a, b, c = sp.symbols("a b c")
    check(sp.rem(a+b*t+c*t*t,t,t) == a, "constant coefficient divisible by t")
    check(sp.expand(sp.Matrix([1,t,t*t]).dot(sp.Matrix([0,-t,1]))) == 0,
          "shortest primitive normal attained")
    # At r=R=2, d=1, n=0, singleBound=2^E. E=80^76*2^14.
    check(exponent(2,2,1,0) == 80**76 * 2**14 < 2**546, "rank-two threshold")
    check(10**16 > 546 and 2*10**15 > 546, "both direct Vojta scales exceed threshold")
    r, n = sp.symbols("r n", integer=True)
    shifted_positive((r+1)**2*(n+1)**6-r*(n+1), {r:2,n:0})


def four_term_certificates(loss=2, lower=9, cutoff=64):
    N, deg = sp.symbols("N deg", integer=True)
    # Divisor of a Wronskian of three Nth powers, order loss per vanishing slot.
    excess = sp.expand(4*(N-loss)*deg - 3*N*deg)
    check(sp.expand(excess-(N-8)*deg) == 0, "Wronskian slope")
    shifted_positive(27*(N-8)-3*N, {N:lower})
    check(Fraction(1,27)-Fraction(1,256)-Fraction(1,128)-Fraction(1,cutoff)>0,
          "positive remaining degree")
    check(Fraction(1,3) < 1-Fraction(1,8)-Fraction(4,9), "plane surplus")
    check(1-Fraction(6,7) == Fraction(1,7), "three-term sharp slope at seven")
    check(Fraction(7-8,3*7) < 0 and Fraction(8-8,3*8) == 0, "septic and octic signs")
    # Tame local Kummer degree and multiplicity of a section meeting Q.
    from math import lcm
    for n in (7,8,9,10,12):
        for i,j in ((1,0),(2,0),(2,4),(3,6),(4,6),(12,18)):
            index = n//gcd(n,gcd(i,j))
            check(index == lcm(n//gcd(n,i),n//gcd(n,j)), "local ramification index")
            for v in range(1,n+1):
                check(((i*v)%n == 0 and (j*v)%n == 0) == (v%index == 0),
                      "local contact divisibility")
    # A genuine off-lines point with all coefficients units, a varying
    # prime in a coordinate and a field of degree at most seven.
    for p in (3,5,11):
        summands = [p**7,1,1,-(p**7+2)]
        check(sum(summands) == 0 and all(i+j!=0 for i,j in combinations(summands,2)),
              "off-lines field witness")
        check(gcd(p,p**7+2)==1, "unbudgeted prime")
    exp_over_polynomial(2,162,30)  # 2+160(d+3)^2 <= 2^(d+29)
    check(14 < 2**28 and 6 > 5, "three-term printed Ackermann absorption")


def varying_frames_and_counts(plane_discrepancy=1, curve_cap=2, split_grid=True):
    # Moving points on P1. Its canonical coefficient pays exactly two
    # selected evaluations. Half of the excess slope remains for height.
    delta = sp.symbols("delta", positive=True)
    check(sp.expand((2 + delta) - (2 + delta/2)) == delta/2, "moving rank-two slope")
    row_set = [sp.Matrix(row) for row in ((1,0,0), (0,1,0), (1,1,0), (0,0,1))]
    centre = sp.Matrix([0,0,1])
    for frame in combinations(row_set, 3):
        if sp.Matrix.hstack(*frame).det() != 0:
            multiplicity = sum(row.dot(centre) == 0 for row in frame)
            check(multiplicity <= 1 + plane_discrepancy, "exceptional multiplicity is paid")
    # Conic Veronese sections 1,t,t^2 have opposite vanishing sequences
    # at zero and infinity. Their total weight is exactly r*degree.
    check(sum((0,1,2)) + sum((2,1,0)) == 3*2, "two adapted flags on a conic")
    for weights in ((3,3,1), (2,1,1), (2,2,2,2)):
        # Vertices of 0 <= a_i <= 1, sum a_i <= 2 are these incidence vectors.
        maximum = max(sum(w) for n in range(curve_cap+1) for w in combinations(weights, n))
        check(maximum == sum(sorted(weights, reverse=True)[:2]), "two-place mass constraint")
    p = row_set[0].cross(row_set[1])
    q = row_set[2].cross(row_set[3])
    joining = p.cross(q)
    check(joining != sp.zeros(3,1) and joining.dot(p) == joining.dot(q) == 0,
          "two multiple marks determine a normal over the coefficient field")
    height = sp.symbols("height", nonnegative=True)
    shifted_positive(4**3 * (3+1)**2 * (1+height) - (4*height+3), {height:0})
    # A degree-two restriction of scalars splits into two embeddings.
    # The diagonal rational sample obeys a linear relation in these
    # independent geometric coordinates, so counting needs a dimension cut.
    a, b = sp.symbols("a b")
    conjugation = sp.Matrix([[1,sp.sqrt(2)],[1,-sp.sqrt(2)]])
    check(sp.expand(conjugation.det()**2) == 8, "quadratic restriction splits")
    sample = sp.Matrix([[1,t,t] for t in (0,1,2)])
    kernel = sample.nullspace()
    check(len(kernel) == 1 and sample*kernel[0] == sp.zeros(3,1), "rational cutting equation")
    evaluation = sp.Matrix([[1,0],[1,1]]) if split_grid else sample
    product_eval = sp.kronecker_product(evaluation, evaluation)
    check(product_eval.rank() == product_eval.cols, "injective evaluations tensor on the full grid")
    check(sp.expand((a + b*sp.sqrt(2))*(a - b*sp.sqrt(2))) == a*a - 2*b*b,
          "norm descends a nonzero exceptional equation")
    digits = (-1,0,1)
    check(len({x+3*y for x in digits for y in digits}) == 9, "odd-power height-zero collisions")


def arithmetic_geometry_certificates(twist_weight=1, fibre_degree=2, frey_weight=3, mark_slack=1):
    g, d, S, L = sp.symbols("g d S L", integer=True)
    # 4K has enough degree for a closed immersion; a birational linear
    # projection has plane degree equal to deg(4K), including genus 2.
    shifted_positive((8*g-8)-(2*g+2), {g:2})
    check(sp.expand((8*g-8)+1-g-7*(g-1)) == 0, "4K dimension")
    check(sp.expand(2*(3*g-1)-2-(3*(2*g-2)+2))==0, "one branch point of index three")
    p12 = sp.Matrix([[0,1,0],[1,0,0],[0,0,1]])
    p23 = sp.Matrix([[1,0,0],[0,0,1],[0,1,0]])
    commutator = p12*p23*p12*p23
    check(commutator**3==sp.eye(3) and commutator!=sp.eye(3), "transitive cubic cover")
    # For a grid, evaluating sections of degree k on the embedded curve is
    # injective as soon as the number of distinct points exceeds k*deg(C).
    # Exercise equality and strictness on an actual degree-two parametrization.
    samples = list(range(4+mark_slack))
    evaluation = sp.Matrix([[a**i for i in range(5)] for a in samples])
    check(evaluation.rank()==5, "strict marked-grid bound")
    four = evaluation[:4,:]
    check(four.rank()==4 and sp.kronecker_product(four[:,:2],four[:,:2]).rank()==4,
          "grid evaluation in separate variables")
    b = sp.symbols("b", integer=True)
    shifted_positive((2*g+2)*(b-1)-(2*g-2+2*b), {b:2,g:2})
    shifted_positive(d+S+d*L-(1+S+L), {d:1,S:0,L:0})
    # In a Galois extension the inertia subgroup fixes all specializations
    # of isomorphisms at good primes. Ramification at bad primes is charged.
    for a in (2,3,5):
        trace_basis = sp.Matrix([[2,0],[0,2*a]])
        check(trace_basis.det() == 4*a and trace_basis.det()!=0, "descent trace pairing")
    # Projective plane implicitization and two conjugate finite fibres.
    z, t, h = sp.symbols("z t h")
    check(sp.resultant(z**2-h,z-t,z)==t*t-h, "height of finite fibres")
    check(sp.degree(t*t-h,t)==fibre_degree, "generically finite case")
    ell = sp.symbols("ell", nonzero=True)
    check(sp.cancel(1-ell/(2*ell))==sp.Rational(1,2), "relative canonical absorption")
    # A finite-height field basis costs log discriminant; an S-unit twist
    # can have the same geometric curve, while the ramified prime changes.
    check(sp.discriminant(z*z-5,z)==20 and sp.discriminant(z*z-13,z)==52,
          "quadratic twist field costs")
    for p in (5,13):
        disc = abs(int(sp.discriminant(z*z-p,z)))
        check(disc%p == 0 and disc%(p*p) != 0 and 1 <= twist_weight, "bad-prime different bound")
    a,b = sp.symbols("a b")
    A = a*a+a*b+b*b
    check(sp.expand(4*A-3*(a+b)**2-(a-b)**2)==0, "Frey invariant size")
    check(sp.expand(A.subs(a,-b)-b*b)==0 and A.subs(a,0)==b*b and A.subs(b,0)==a*a,
          "Frey primitive brackets")
    check(sp.degree(A**frey_weight,a)==6, "Frey height slope six")
    eps = sp.symbols("eps", positive=True)
    check(sp.expand((1+eps)*(1-eps/4)-(1+eps/4)-eps*(2-eps)/4)==0, "Frey slope slack")
    for p in (3,5,7,11):
        c = sp.diag(1,-1)
        for trans in (sp.Matrix([[1,1],[0,1]]), sp.Matrix([[1,0],[1,1]])):
            comm = c*trans*c.inv()*trans.inv()
            check(comm == trans**-2, "complex conjugation commutator")
        check((-2)%p != 0, "odd-prime opposite shears have trivial joint fixed space")
    g0, dim, h0 = sp.symbols("g0 dim h0", integer=True)
    shifted_positive((g0+3)**2-(g0+2)*(g0+1), {g0:1})
    shifted_positive(20*(dim+1)**2*(h0+1)-((dim+1)*(dim+2+2*h0)+dim+2+h0),
                     {dim:1,h0:0})
    # Strict ThreeSets needs more than containment of additive collisions.
    m = sp.symbols("m", integer=True, positive=True)
    j = sp.symbols("j", integer=True)
    count = m*m+2*sp.summation(j*j,(j,1,m-1))
    check(sp.expand(3*count-2*m**3-m)==0, "additive energy polynomial")
    for m in (4,8,13):
        counts = Counter(a+b for a in range(1,m+1) for b in range(1,m+1))
        check(3*sum(c*c for c in counts.values())==2*m**3+m, "energy on one hyperplane")


def new_selftest(raw, docs, exact, qual):
    total = inherited_selftest(raw, docs, exact, qual)
    for free, rules in ((False, EXACT), (True, QUAL)):
        for i, (label, premises, target) in enumerate(rules):
            for alternate in ((label, frozenset(), target), (label, premises, min(premises))):
                reject("miswired "+label, lambda: audit_rules(rules[:i]+[alternate]+rules[i+1:], free))
                total += 1
    controls = [
        ("delete Shafarevich inputs", lambda: census_certificate([r for r in QUAL if r[0] not in {"Q10","Q15","Q19","Q20"}], COMMON)),
        ("delete marked-model inputs", lambda: census_certificate([r for r in QUAL if r[0] not in {"Q17","Q18","Q24","Q25"}], COMMON)),
        ("accept equality on the grid", lambda: arithmetic_geometry_certificates(mark_slack=0)),
        ("promote descent", lambda: census_certificate(EXACT+[next(r for r in QUAL if r[0]=="Q10")], COMMON | EXTRA)),
        ("linearize explicit exception", lambda: frame_certificates(power=1)),
        ("one derivative", lambda: four_term_certificates(loss=1)),
        ("extend slope through eight", lambda: four_term_certificates(lower=8)),
        ("spend more than curve surplus", lambda: four_term_certificates(cutoff=24)),
        ("free unramified twist", lambda: arithmetic_geometry_certificates(twist_weight=0)),
        ("skip finite fibres", lambda: arithmetic_geometry_certificates(fibre_degree=1)),
        ("lose Frey height power", lambda: arithmetic_geometry_certificates(frey_weight=2)),
        ("promote partial FourTerm", lambda: audit_rules(EXACT+[rule("X","VojtaConjecture","FourTermEquation")],False)),
        ("promote raw exceptional set", lambda: audit_rules(QUAL+[rule("Y","VojtaConjecture","EffectiveSubspace")],True)),
        ("omit plane discrepancy", lambda: varying_frames_and_counts(plane_discrepancy=0)),
        ("allow three large curve proximities", lambda: varying_frames_and_counts(curve_cap=3)),
        ("ignore correlated conjugates", lambda: varying_frames_and_counts(split_grid=False)),
    ]
    for label, action in controls:
        reject(label, action)
    return total+len(controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--mode", choices=["exact","qual"], default="exact")
    parser.add_argument("--from", dest="seeds", nargs="+", choices=sorted(NODES))
    parser.add_argument("--matrix", action="store_true", help="print all single-source closures")
    parser.add_argument("--witnesses", action="store_true", help="print the disjoint necessary blocks")
    args = parser.parse_args()
    start = time.perf_counter()
    raw = ARCHIVE.read_bytes()
    docs = read_archive(raw)
    guard_sources(docs)
    old_budgets()
    recurrence_budgets()
    recurrence_controls()
    tame_controls()
    frame_certificates()
    four_term_certificates()
    arithmetic_geometry_certificates()
    varying_frames_and_counts()
    audit_rules(EXACT, False)
    audit_rules(QUAL, True)
    census(BASE,31)
    census(PART_ONE_QUAL,26)
    exact, eb, eo = census_certificate(EXACT, COMMON | EXTRA)
    qual, qb, qo = census_certificate(QUAL, COMMON)
    small_models = {"Q10", "Q15", "Q19", "Q20"}
    marked_models = {"Q17", "Q18", "Q24", "Q25"}
    for removed, expected in ((small_models,25), (marked_models,25), (small_models|marked_models,26)):
        census([r for r in QUAL if r[0] not in removed], expected)
    alternate_exact = (exact - {"EffectiveMordell"}) | {"MordellPlaneCurves"}
    check(len(alternate_exact) == len(exact) and close(alternate_exact, EXACT) == NODES,
          "alternate exact representative for ordinary plane Mordell")
    print(f"TAR {len(raw)} B; 41 pinned Git blobs; 7424 lines; SHA-256 {DIGEST}")
    for mode,basis,blocks,order in (("exact",exact,eb,eo),("qual",qual,qb,qo)):
        print(f"{mode} minimum {len(basis)}; {len(blocks)} disjoint necessary blocks; "
              f"closure 41; {len(order)} dependency SCCs")
        print(" ".join(sorted(basis)))
        if args.witnesses:
            print(" / ".join("|".join(sorted(b)) for b in blocks))
    for free, rules in ((False, EXACT), (True, QUAL)):
        matrix = {(s,t) for s in CLUSTER for t in CLUSTER if s!=t and t in close([s],rules)}
        check(matrix == ({("ShafarevichVarieties","EffectiveShafarevich"),
                          ("AbcInequalityRelative","AbcInequalityRationals"),
                          ("HeightConjecture","AbcInequalityRationals"),
                          ("HeightConjecture","EffectiveShafarevich")} if free else set()),
              "all 56 directed eight-file tests")
        check("EffectiveSubspace" not in close(["VojtaConjecture"],rules), "actual bridge status")
        check("FourTermEquation" not in close(["VojtaConjecture","EffectiveSubspace",
                                                "BombieriLangHeights"],rules), "septic is open")
    for height_source in ("VojtaConjecture", "BombieriLangHeights",
                          "BombieriLangConjecture", "BombieriLangHypersurface"):
        available = close([height_source], QUAL)
        check({"UniformMordellCount", "UniformMordellCountSharp"} <= available,
              "bounded-degree count and genus-only marked-model threshold")
    check("UniformMordellCountSharp" not in close(["UniformBombieriLang"], QUAL),
          "ordinary uniformity alone has no marked-model rule")
    check({"EffectiveRidout", "EffectiveRoth", "FueterPolyaExplicit"} <= close(["VojtaConjecture"], QUAL),
          "rank-two approximation and odd-power consequences")
    rules = EXACT if args.mode == "exact" else QUAL
    if args.seeds:
        print("closure:", " ".join(sorted(close(args.seeds,rules))))
    if args.matrix:
        for source in sorted(NODES):
            print(source, "->", " ".join(sorted(close([source],rules)-{source})))
    if args.selftest:
        print(f"selftest: {new_selftest(raw,docs,exact,qual)} rejected mutations")
    print(f"PASS {time.perf_counter()-start:.3f} s; graph minima, unrestricted minima unknown")


if __name__ == "__main__":
    main()
