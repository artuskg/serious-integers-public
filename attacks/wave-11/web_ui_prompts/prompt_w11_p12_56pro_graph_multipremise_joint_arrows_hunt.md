# W11-P12 · Exhaustive pair and triple search for new full-file implications

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
The pinned rule set and deletion test are at wiki/pages/01-dependency-graph.md:5–15.

Find genuinely joint implications S₁∧S₂(∧S₃)⇒T among the 41 released Statement propositions. Prove the
best whole-file arrow or identify the exact missing clause. Search every unordered pair and triple of
generating components, with a reproducible record of the targets considered.

## Pinned graph and search universe

B77–B78 and B224 give nine unary arrows, 40 unary SCCs and 34 unary source components. E08 and E09 reduce
the irredundant generating count to 32. Forward closure then reaches all 41 files. The sole two-file SCC
is EffectiveMordell ⇔ MordellPlaneCurves. Use either member in deductions. The proposed W11-01 unary arrow
EffectiveSubspace ⇒ FueterPolyaExplicit gives a second, conditional 31-generator scenario. Carry both
baselines. Gate-B module totals certify no additional graph edge. Reserve R9's geometric completion,
W10-07's Skolem thresholds, W10-08's class-group three leaves, PolynomialValues ⇒ NotOntoNat and quadratic
pairing classification, and W11-01 itself. Known rules may be used inside new proofs. A strictly different
joint use of those premises is eligible.

## Exact input and enumeration

Each token in anchors gives the member stem and the one-based line of its top-level Statement. Inspect the
indicated declaration and recursively unfold all its clauses in the supplied TAR. Use the actual file stem
in every report. This pure Python control also works without filesystem access.

```python
from itertools import combinations
from math import comb
anchors = """
AbcInequalityFields:82 AbcInequalityRationals:46 AbcInequalityRelative:67
ArtinHolomorphy:57 BogomolovMiyaokaYau:320 BombieriLangConjecture:223
BombieriLangHeights:424 BombieriLangHypersurface:190 ClassGroupsAndFields:137
DedekindConjecture:22 EffectiveFaltings:119 EffectiveFaltingsCosets:428
EffectiveMordell:106 EffectiveMordellSharp:121 EffectiveRidout:50
EffectiveRoth:24 EffectiveShafarevich:99 EffectiveSubspace:72
ErdosSzemeredi:60 ExtendedRiemannHypothesis:8 FourTermEquation:34
FueterPolyaConjecture:279 FueterPolyaExplicit:16 HeightConjecture:303
LangSilvermanConjecture:376 MordellPlaneCurves:67 PolynomialValues:53
SerreUniformityQuestion:105 ShafarevichVarieties:240 SharpMordellConjecture:782
SkolemPositivity:201 SkolemProblem:172 SzpiroConjecture:188
SzpiroConjectureSharp:249 TorsionConjecture:85 UniformBombieriLang:99
UniformMordellCount:70 UniformMordellCountSharp:113 VojtaConjecture:384
ZilberPinkConjecture:310 ZilberPinkHeights:392
""".split()
names = {a.split(":")[0] for a in anchors}
known = """
AbcInequalityRelative>AbcInequalityFields EffectiveMordell>MordellPlaneCurves
SzpiroConjectureSharp>SzpiroConjecture EffectiveFaltingsCosets>EffectiveFaltings
UniformMordellCountSharp>UniformMordellCount ArtinHolomorphy>DedekindConjecture
EffectiveSubspace>EffectiveRidout MordellPlaneCurves>EffectiveMordell
UniformBombieriLang>UniformMordellCount
BombieriLangHeights+BombieriLangConjecture>BombieriLangHypersurface
AbcInequalityFields+AbcInequalityRationals>SzpiroConjectureSharp
""".split()
def closure(start, rules):
    reached = set(start)
    while True:
        nxt = reached | {b for a,b in rules if a <= reached}
        if nxt == reached:
            return nxt
        reached = nxt
for extra, size in [([],32), (["EffectiveSubspace>FueterPolyaExplicit"],31)]:
    rules = [(set(a.split("+")),b) for s in known+extra for a,b in [s.split(">")]]
    generators = (names-{b for _,b in rules}) | {"EffectiveMordell"}
    assert len(names)==41 and len(generators)==size and closure(generators,rules)==names
    assert all(closure(generators-{g},rules)!=names for g in generators)
    for k in (2,3):
        tuples = list(combinations(sorted(generators),k))
        assert len(tuples)==comb(size,k)
        print(size,k,len(tuples),sum(len(names-closure(S,rules)) for S in tuples))
```

At 32 expect 496 pairs and 4,960 triples. At 31 expect 465 pairs and 4,495 triples. For each S test all
targets outside its known closure. Deduplicate equal closures only with a mapping back to every tuple.
Output code that expands your classifications to one row per (scenario,S,T).

The numbers of target checks before grouping are 19,125 and 185,165 in the 32-generator
scenario, or 17,893 and 167,272 in the 31-generator scenario, for pairs and triples respectively.

## Turn enumeration into mathematics

Build a clause table for every target with field and degree quantifiers, effective functions,
model/descent requirements, height normalization, exceptional alternatives and strict inequalities. Use
existing closure to supply leaves, then test whether the second or third premise supplies the rest. A type
mismatch may block a particular specialization. State the precise substitution it blocks. Count separately
actual proofs, refuted proposed constructions and targets still untested or open. Grouping many cases
requires the same written argument to apply to every row in the group.

Give clause-level outcomes for these seven families even if another route succeeds.

- ZilberPinkHeights + ZilberPinkConjecture — use B170's pure hull, then check mixed cutouts and bounds.
- EffectiveFaltingsCosets + EffectiveMordellSharp — price a Jacobian embedding and translated cosets.
- VojtaConjecture + each AbcInequality input — compare radical, discriminant and exceptional-set slopes.
- BogomolovMiyaokaYau + SharpMordellConjecture — turn frame and node data into a complete target.
- LangSilvermanConjecture + TorsionConjecture — compare height-gap quantifiers and torsion cutoffs.
- ShafarevichVarieties + EffectiveShafarevich — distinguish a model over F from one after base change.
- EffectiveSubspace + EffectiveRoth — compare allowed degrees, precision and exceptional normal heights.

For every promising pair, try a third premise whose exact conclusion removes the uncovered hypothesis. A
proof may use an unconditional theorem with its stated hypotheses. Record any external conjecture as OPEN.
Test all proper subsets by known closure and by deleting their contribution to your proof. Failure of a
shorter derivation is not a logical independence proof.

## Deliverable

For each new derived edge assign E10-Joint, E11-Joint, … only after novelty and all clauses check. Give
the implication, argument per clause, at least one nonvacuous example and exact constant comparisons. Add
each proved edge to the executable closure. Find a generating set, prove any claimed minimum, and report
coverage, deletions, SCC count and generator change separately in each baseline. If none closes, return
the shortest remaining mathematical lemma for the best pair and best triple, plus the complete compressed
disposition table. Raw tuple counts alone do not constitute a search.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
