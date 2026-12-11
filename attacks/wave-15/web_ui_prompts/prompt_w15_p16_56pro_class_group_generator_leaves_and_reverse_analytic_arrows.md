# W15-P16 · The seven dependent field-count leaves and the remaining analytic arrows

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Determine whether any new whole-file implication follows from a subset of ArtinHolomorphy.Statement, DedekindConjecture.Statement and ExtendedRiemannHypothesis.Statement, with either an omitted analytic statement or ClassGroupsAndFields.Statement as target. Test every proper single- and two-premise analytic route, and all seven nonempty subsets into the field-count target. Use the existing theorem as the positive control. Module DirectArrow_Artin_Dedekind proves ArtinHolomorphy.Statement → DedekindConjecture.Statement, including arbitrary nonnormal intersecting subfields, both entire functions and all finite primes. Its certification is recorded in gateb_lean_audit_r6_e08_carbon.md:1-8. Count its existing graph effect once.

Verbatim from `DirectArrow_Artin_Dedekind.lean:1215-1217`

```lean
theorem artinHolomorphy_implies_dedekindConjecture :
    ArtinHolomorphy.Statement → DedekindConjecture.Statement :=
  fun h ↦ ⟨artinHolomorphy_implies_dedekindQuotient h, artinHolomorphy_implies_dedekindCompositum h⟩
```

List all ten counting leaves with their exact constants. An audited equivalence reduces the statement to the five-exponential unramified-outside bound for (d,g), the Malle upper bound at every permutation-index cutoff a, and class-group ℓ-torsion with shifted degree (d+1)ℓ. These imply fixed-discriminant multiplicity and near-linearity at five exponentials and all five six-exponential versions. For each of those seven say how it follows and whether the analytic hypotheses independently yield it. Then try to obtain all three generators from those same hypotheses. Give discriminant, degree, uniformity and all constant comparisons. An estimate for ideals or residue primes in a fixed field needs an explicit passage to embedded number fields or to class-group torsion. Use ClassGroupsAndFields.lean:30-39, ClassGroupsAndFields.lean:53-68, ClassGroupsAndFields.lean:80-96 and ClassGroupsAndFields.lean:104-138.

Verbatim from `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean:196-211`

```lean
theorem classGroups_statement_iff_three_leaves :
    ClassGroupsAndFields.Statement ↔
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
        (fun d l g =>
          ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g) := by
  constructor
  · intro h
    exact classGroups_countsFive_iff_three.mp h.1
  · intro h
    have h5 := classGroups_countsFive_iff_three.mpr h
    exact ⟨h5, fiveExponentials_implies_sixExponentials h5⟩
```

Read ArtinHolomorphy.lean:27-51 and ArtinHolomorphy.lean:57-60 for inertia invariants, the irreducible nontrivial representation, existence of factors and the product for *every* valid choice. DedekindConjecture.lean:10-22 includes the quotient for k⊂K and a separate compositum/intersection identity, each on Re(s)>1 for an entire witness. ExtendedRiemannHypothesis.lean:8-12 controls zeros of the entire regularized function with positive real part. For each reverse or joint route specify what controls pole orders and multiplicities in Artin or Brauer induction, including bad primes, and what could locate zeros on the line. Agreement on the convergent half-plane is a start. Quotients of entire functions can have poles. Explain which deduction needs a positive character, which only virtual rational data, and how to isolate individual complex irreducibles.

As a fresh obstruction test use G=C₇⋊C₃ with bab⁻¹=a². Compute all transitive permutation character rows at a and a³ and compare the two complex 3-dimensional characters induced from C₇. Separate indistinguishability of these characters by subfield data from a claim of logical independence. For a numerical arithmetic test choose an actual field realizing a tested group and certify its Galois action, local factors and the scope of any class-count consequence. The positive control remains available for all Galois closures.

For graph arithmetic take the 41 archive members as vertices. The pinned working rules are AbcInequalityRelative → AbcInequalityFields, EffectiveMordell ↔ MordellPlaneCurves, SzpiroConjectureSharp → SzpiroConjecture, EffectiveFaltingsCosets → EffectiveFaltings, UniformMordellCountSharp → UniformMordellCount, ArtinHolomorphy → DedekindConjecture, EffectiveSubspace → EffectiveRidout and → FueterPolyaExplicit, UniformBombieriLang → UniformMordellCount, {BombieriLangHeights, BombieriLangConjecture} → BombieriLangHypersurface, and {AbcInequalityFields, AbcInequalityRationals} → SzpiroConjectureSharp. Their Horn closure has minimum generating size 31 and 40 unary strongly connected components. These are working rules with different proof statuses. For a saving, supply an explicit generating set or a deletion from a named 31-set, closure reaching all 41, and a lower bound. Test 29 only with two independently justified savings and check for circularity.

## Python 3.12 + SymPy starter

```python
import sympy as s
from itertools import product
G=set(product(range(7),range(3)))
def mul(x,y):
    return ((x[0]+2**x[1]*y[0])%7,(x[1]+y[1])%3)
def cyc(x):
    H={(0,0)}
    v=x
    while v not in H:
        H.add(v)
        v=mul(v,x)
    return frozenset(H)
subs=sorted({cyc(x) for x in G}|{frozenset(G)},key=lambda H:(len(H),sorted(H)))
assert sorted(map(len,subs))==[1]+[3]*7+[7,21]
for H in subs:
    cosets={frozenset(mul(x,y) for y in H) for x in G}
    def fixed(g):
        return sum({mul(g,c) for c in C}==C for C in cosets)
    assert fixed((1,0))==fixed((3,0))
z=s.symbols("z")
phi=s.cyclotomic_poly(7,z)
h=z+z**2+z**4
assert s.rem(h*h+h+2,phi,z)==0 and s.rem(h-h.subs(z,z**3),phi,z)!=0
print("subgroup orders",[len(H) for H in subs],"two character values have discriminant",-7)
```

Return the full premise/target matrix plus a ten-row leaf map. For each claimed new Lean 4.34.1 arrow give a complete consumer and its axiom evidence. Recompute graph savings for the exact new premises. An analytic arrow may improve evidence without changing the 31-generator minimum.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
