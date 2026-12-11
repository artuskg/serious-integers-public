# W15-P14 · Can the literal Vojta inequalities supply any of four whole statements?

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Use Lean 4.34.1 and the attached definitions verbatim. The four candidate arrows have the same sole premise VojtaConjecture.Statement and the distinct targets BombieriLangConjecture.Statement, BombieriLangHypersurface.Statement, EffectiveMordell.Statement and AbcInequalityFields.Statement. Audit all four, including every nested target conjunct, even if one succeeds. Inventory the explicit atlas and computable sizes in the first Vojta branch, and the bounded-degree and unrestricted-degree exceptional-set inequalities in the second. Write out the order of Z, ε, S, Weil functions, modulus, k, F, P and constants, the divisors' shared support conditions and whether [F:k] or [F:ℚ] appears. Read VojtaConjecture.lean:90-112, VojtaConjecture.lean:142-166, VojtaConjecture.lean:172-186, VojtaConjecture.lean:294-325, VojtaConjecture.lean:327-359 and VojtaConjecture.lean:376-386.

1. For general type try D=0, a big canonical divisor and small ε. Derive the most precise number-field non-density statement you can, constructing the smooth model, a proper exceptional set and the translation to one homogeneous polynomial. Trace separately the archive's bounded-coordinate-height clause, its finiteness over finitely generated characteristic-zero fields, and its entire-curve hyperbolicity implication. Read BombieriLangConjecture.lean:52-57, BombieriLangConjecture.lean:85-97, BombieriLangConjecture.lean:138-147, BombieriLangConjecture.lean:174-179 and BombieriLangConjecture.lean:201-224.
2. For the hypersurface file track the quantified degree and discriminant cutoffs and the integer equation Ψ outside the prime ideal, uniformly covering all qualifying projective points. Produce the polynomial with its printed coefficient/degree bounds, both from supplied forms and from equations, and handle SizedDataExist. Check exceptional points rather than dropping them. Compare with the known joint arrow from BombieriLangHeights and BombieriLangConjecture. Read BombieriLangHypersurface.lean:124-136, BombieriLangHypersurface.lean:143-166 and BombieriLangHypersurface.lean:173-190.
3. For the affine plane model of a curve of normalization genus ≥2, handle singularities, the projective boundary and the exceptional rational points. Quantify the height of every point on every eligible plane model with the printed powers of 15δd, including models of unbounded coefficient height. Address separately the equivalence between the valuation-Riemann–Roch genus and the scheme genus. Read EffectiveMordell.lean:29-37, EffectiveMordell.lean:47-52 and EffectiveMordell.lean:101-107.
4. For abc use ℙ¹ with boundary {0,1,∞}, explicit local equations and an SNC check. Compare truncation at a highly ramified contact with radical support. Try a moving unit or extra coordinate to remove the proper exceptional set while controlling its cost. Track both fixed-degree towers and the all-degree bound in the archive, the slope 1+1/(n+1), and every discriminant denominator. Explain how all residual algebraic exceptional x are bounded, including coefficients of any defining equation. Read AbcInequalityFields.lean:15-21, AbcInequalityFields.lean:45-58 and AbcInequalityFields.lean:68-85.

For graph arithmetic take the 41 archive members as vertices. The pinned working rules are AbcInequalityRelative → AbcInequalityFields, EffectiveMordell ↔ MordellPlaneCurves, SzpiroConjectureSharp → SzpiroConjecture, EffectiveFaltingsCosets → EffectiveFaltings, UniformMordellCountSharp → UniformMordellCount, ArtinHolomorphy → DedekindConjecture, EffectiveSubspace → EffectiveRidout and → FueterPolyaExplicit, UniformBombieriLang → UniformMordellCount, {BombieriLangHeights, BombieriLangConjecture} → BombieriLangHypersurface, and {AbcInequalityFields, AbcInequalityRationals} → SzpiroConjectureSharp. Their Horn closure has minimum generating size 31 and 40 unary strongly connected components. These are working rules with different proof statuses. For a saving, supply an explicit generating set or a deletion from a named 31-set, closure reaching all 41, and a lower bound. Test 29 only with two independently justified savings and check for circularity.

## Python 3.12 + SymPy starter

```python
from fractions import Fraction
from sympy import factorint, Integer
for x in [Fraction(2),Fraction(81,80),Fraction(-8,9),Fraction(25,16)]:
    a,b=x.numerator,x.denominator
    support=factorint(abs(a*b*(b-a)))
    radical=Integer(1)
    for p in support:
        radical*=p
    print("point",str(x),"primitive height numerator",max(abs(a),b),
          "truncated product",radical,"multiplicities",support)
    assert all(k>=1 for k in support.values())
    if (a,b)==(81,80): assert radical == 30 and support == {2:4,3:4,5:1}
pairs=[(d,r) for d in range(1,5) for r in range(1,4)]
assert any(d*r!=r for d,r in pairs)
print("base, relative, absolute degree",[(d,r,d*r) for d,r in pairs])
```

Give a four-row endpoint table and explicitly indexed subrows for each target conjunct. Supply a complete term and independent axiom check for any formal arrow. Mark any weaker geometric implication with its exact scope. A coverage gap in one argument is not a refutation of the implication.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
