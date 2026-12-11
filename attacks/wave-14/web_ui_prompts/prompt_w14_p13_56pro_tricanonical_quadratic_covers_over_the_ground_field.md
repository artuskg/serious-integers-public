# W14-P13 · Build the missing tricanonical quadratic cover over its number field

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Read the pinned Module 84 source `DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean:914-926` and `DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean:979-984` verbatim. Its exact interface follows. Everything downstream from this cover to the counting bound is already available.

```lean
def HasQuadraticOpenCover (F : Type) [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    (M : ℕ) : Prop :=
  ∃ (T : Fin (M + 1) → Set (MvPolynomial (Fin M) F))
    (j : ∀ i, Spec (.of (ChartRing (T i))) ⟶ X),
    (∀ i P, P ∈ T i → P.totalDegree ≤ 2) ∧ (∀ i, IsOpenImmersion (j i)) ∧
    (∀ i, j i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F (ChartRing (T i))))) ∧
    (∀ x : X, ∃ i, x ∈ Set.range (j i))

/-- The single remaining scheme theorem. A tricanonical quadratic embedding gives
this cover by dehomogenizing in its standard affine charts. -/
abbrev TricanonicalQuadraticEmbeddingHypothesis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    HasQuadraticOpenCover F C.hom (5 * C.genus - 6)
```

```lean
theorem uniformBombieriLang_implies_uniformMordellCount_of_tricanonical :
    UniformBombieriLang.Statement → TricanonicalQuadraticEmbeddingHypothesis →
      UniformMordellCount.Statement := by
  intro h H F _ _ C hg
  exact (count_of_quadratic_cover h F C hg (H F C hg)).trans
    (Nat.cast_le.mpr (ack_lt_degreeBound _ (by omega)).le)
```

1. Start with $C:y^2=x^5-1$ over ℚ. The candidates for $|3K|$ are $[1:x:x^2:x^3:y]$. Use three minors of the rational normal cubic cone plus $Z_4^2=Z_2Z_3-Z_0^2$ to construct all five affine charts over ℚ. On the chart at infinity identify the curve scheme and overlap explicitly. Verify generation of the defining ideal scheme-theoretically (saturation or a coordinate-ring isomorphism), the structural maps and open immersions. A rank computation for quadratic relations alone only gives the degree-two kernel.
2. For a smooth nonhyperelliptic plane quartic (use $X^4+Y^4+Z^4=0$ over ℚ), embed by the ten cubic monomials. Write generators of the Veronese ideal and lifts of the products of the quartic with the six degree-two monomials. Prove they generate the ideal in the Veronese subring and dehomogenize to ten charts in nine variables. A ground-field example without ℚ-points should still supply the required open cover of scheme points.
3. For arbitrary $F,C$, identify the archive's intersection of stalkwise Kähler-form spaces with $H^0(C,\omega_C)$, including a dimension argument after changing field. Show that $\deg(3K)=6g-6$, $h^0(3K)=5g-5$ and $\deg(3K)\ge2g+2$, with equality at $g=2$. Prove very ampleness, surjectivity of multiplication and generation of the homogeneous ideal by quadrics (or supply a precise normal-presentation theorem with hypotheses), and descend the kernels/coordinate basis over $F$. Spell out the graded localization and degree-zero affine equivalence *over $F$* and the covering by all coordinate opens. Include hyperelliptic curves, arbitrary closed points and the natural-number subtractions. The target genus is defined in `UniformMordellCount.lean:33-56`, the receiver in `UniformMordellCount.lean:58-71` and the upstream count in `UniformBombieriLang.lean:86-100`.
4. Produce a Lean 4.34.1 / Mathlib v4.34.1 dependency table, with exact proposed types and a consumer of the interface above. Distinguish existing declarations checked in that release, newly supplied compilable terms, and standalone mathematical lemmas still requiring implementation. Write a completed example theorem if possible. No placeholder/admitted theorem or invocation of an archive endpoint's admitted proof can establish the cover. State the mathematical R9 verdict and the kernel verdict separately.

## Python 3.12 + SymPy starter

```python
from itertools import combinations_with_replacement
from sympy import Matrix, Poly, symbols
x,y,z = symbols("x y z")
F = Poly(x**4+y**4+z**4,x,y,z)
cubics = [x**a*y**b*z**(3-a-b) for a in range(4) for b in range(4-a)]
products = [Poly(u*v,x,y,z).rem(F) for u,v in combinations_with_replacement(cubics,2)]
mons = sorted({e for p in products for e in p.monoms()})
rank = Matrix([[p.coeff_monomial(e) for p in products] for e in mons]).rank()
assert (len(cubics), len(products), rank, len(products)-rank)==(10,55,22,33)
f = Poly(y*y-x**5+1,y,x)
basis = [1,x,x*x,x**3,y]
pairs = [Poly(u*v,y,x).rem(f) for u,v in combinations_with_replacement(basis,2)]
mons2 = sorted({e for p in pairs for e in p.monoms()})
rank2 = Matrix([[p.coeff_monomial(e) for p in pairs] for e in mons2]).rank()
assert (len(pairs),rank2)==(15,11)
print("quadrics in genera 2 and 3",len(pairs)-rank2,len(products)-rank)
```

Return the two explicit covers and the shortest chain that proves the universal interface, with references for the geometric theorems and a compile/replay or precise missing-declaration report.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
