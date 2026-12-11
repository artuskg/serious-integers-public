# W15-P15 · Which height, counting and model bounds transfer between four archive endpoints?

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Audit the twelve ordered arrows between EffectiveFaltings, EffectiveMordell, UniformMordellCountSharp and SharpMordellConjecture. Each premise and conclusion means the literal Statement of that file. Work first on the six adjacent directions in the order just given. Include the other six in the final matrix. Seek whole-file arrows from a single premise and print exact proper-subclause results along the way. Any use of a second conjecture belongs to a separate joint route.

EffectiveFaltings asks for computable off-coset bounds and addition laws for all abelian charts, including the infinite-subgroup branch. It does not simply state a height bound on all points of an abstract curve. EffectiveMordell has a plane height bound on every qualifying affine point and the PlaneGenus equivalence. UniformMordellCountSharp asks both for ENat cardinality at ack 11 and, beyond a genus-only threshold, a bounded integral-size presentation of the function field with a sum of coefficient heights. SharpMordellConjecture bundles eight top-level families with further nested quantifiers. Inspect all eight, including Least, SplittingProperties, the two ring diagonals, ψ-comparisons, explicit constants and family hypotheses. Cite EffectiveFaltings.lean:38-56, EffectiveFaltings.lean:78-112, EffectiveFaltings.lean:116-120, EffectiveMordell.lean:29-52, EffectiveMordell.lean:72-91, EffectiveMordell.lean:101-107, UniformMordellCountSharp.lean:28-39, UniformMordellCountSharp.lean:88-103, UniformMordellCountSharp.lean:107-114, SharpMordellConjecture.lean:552-583, SharpMordellConjecture.lean:638-678 and SharpMordellConjecture.lean:748-783.

For the Jacobian construction choose a curve C with and without a rational base point. Trace the Abel–Jacobi or Picard-torsor embedding, nonspecial cosets, height of defining equations, difference-law charts and the conversion to *every* allowed plane point, including singular branches. Conversely, an ambient positive-dimensional abelian variety can have dimension >1. Exhibit the exact regularity, degree and chart-height bounds required to cut it down. Use y²=x⁵−1 over ℚ (smooth completion of genus two) as a positive-dimensional example. Translate x by an arbitrary integer M. Compute the growth of the displayed height budget on the translated model while genus and number of rational points are unchanged. Account for the existential choice of a small model in the reverse direction.

Turn a pointwise height estimate into cardinality with actual degree, discriminant, equation and Northcott constants. Compare to a uniform bound depending only on genus and ground degree. Test the cases of no points, one point, and more points than the model threshold. A vacuous small-model implication does not bound the cardinality. For every successful conversion preserve Ackermann levels, computability and the class of number fields. Label a counterexample to a proposed comparison separately from the truth of a whole arrow.

For graph arithmetic take the 41 archive members as vertices. The pinned working rules are AbcInequalityRelative → AbcInequalityFields, EffectiveMordell ↔ MordellPlaneCurves, SzpiroConjectureSharp → SzpiroConjecture, EffectiveFaltingsCosets → EffectiveFaltings, UniformMordellCountSharp → UniformMordellCount, ArtinHolomorphy → DedekindConjecture, EffectiveSubspace → EffectiveRidout and → FueterPolyaExplicit, UniformBombieriLang → UniformMordellCount, {BombieriLangHeights, BombieriLangConjecture} → BombieriLangHypersurface, and {AbcInequalityFields, AbcInequalityRationals} → SzpiroConjectureSharp. Their Horn closure has minimum generating size 31 and 40 unary strongly connected components. These are working rules with different proof statuses. For a saving, supply an explicit generating set or a deletion from a named 31-set, closure reaching all 41, and a lower bound. Test 29 only with two independently justified savings and check for circularity.

## Python 3.12 + SymPy starter

```python
from itertools import permutations
from sympy.utilities.iterables import subsets
names = ["EffectiveFaltings","EffectiveMordell","UniformMordellCountSharp","SharpMordellConjecture"]
raw = """AbcInequalityRelative AbcInequalityFields
EffectiveMordell MordellPlaneCurves
MordellPlaneCurves EffectiveMordell
SzpiroConjectureSharp SzpiroConjecture
EffectiveFaltingsCosets EffectiveFaltings
UniformMordellCountSharp UniformMordellCount
ArtinHolomorphy DedekindConjecture
EffectiveSubspace EffectiveRidout
EffectiveSubspace FueterPolyaExplicit
UniformBombieriLang UniformMordellCount
BombieriLangHeights BombieriLangConjecture BombieriLangHypersurface
AbcInequalityFields AbcInequalityRationals SzpiroConjectureSharp"""
rules = [tuple(row.split()) for row in raw.splitlines()]
vertices=set(names).union(*(set(row) for row in rules))
def minimum(R):
    forced=vertices-{row[-1] for row in R}
    def closure(seeds):
        known=set(seeds)
        while True:
            new=known|{row[-1] for row in R if set(row[:-1])<=known}
            if new==known: return known
            known=new
    missing=sorted(vertices-closure(forced))
    for k in range(len(missing)+1):
        for extra in subsets(missing,k):
            if closure(forced|set(extra))==vertices:
                return 41-len(vertices)+len(forced)+k
assert minimum(rules)==31
assert minimum(rules+[(names[0], names[1])])==30
assert minimum(rules+[(names[1], names[0])])==31
for a,b in permutations(names,2):
    print("if proved",a,"to",b,"minimum",minimum(rules+[(a,b)]))
```

Produce a directed 4×4 matrix, including vacuous, inhabited and parameter-sensitive subcases. For a new formal result give a complete Lean 4.34.1 term using only the candidate premise, the axiom report and the literal target. Identify the first missing construction for every open direction. Hypothetical generator counts in the starter are conditional.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
