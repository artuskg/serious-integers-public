# W15-P02 · Positive-genus marked sections and the two remaining split-divisor implications

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Prove the following implications with exactly their archive premises in Lean 4.34.1, or give a mathematical obstruction to a particular construction. For ε=1/(s+1), g>0, g+n≤s, Pair 2 takes the ring-level PairHeightDiagonal to DivisorFormsAt g n s ε (nestedBound 23 s + 4s). Pair 7 takes scheme-level PairHeightAt g n s ε (ack 19 (s+5)) to DivisorFormsAt g n s ε (ack 19 (s+5) + 4s). The input quantifies over good marked pairs and the conclusion over supplied splits. Pair 5 is then a consequence of Pair 7 through the lossless implication to CanonicalHeightWith. The other independent cases are 1 and 6 in genus zero. Read SharpMordellConjecture.lean:144-152, SharpMordellConjecture.lean:178-203, SharpMordellConjecture.lean:218-231, SharpMordellConjecture.lean:326-350, SharpMordellConjecture.lean:381-389, SharpMordellConjecture.lean:421-449, SharpMordellConjecture.lean:542-555, SharpMordellConjecture.lean:582-594 and SharpMordellConjecture.lean:673-678.

Module 88 and the audit gateb_lean_audit_w12_m81_m83_m87_m88_fable.md:222-245 distinguish six auxiliary predicates. SectionChart is shared, HasDivisorChart is used by Pair 7, and HasReductionChart by Pair 2. RationalBaseChangeCharts belongs to the old direct Pair 5 route. HasLineChart and NormalizedLineIntercept concern the genus-zero rows. Account for all six and discharge the ones used by each proof. The following are the active interfaces from DirectArrow_W12_AllDiscToForms_RemainingPairs, including the quantifier on every clearing element.

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4286-4293`

```lean
def SectionChart (x : C.Point) (T : Set C.X) {A : Subalgebra E E⸨X⸩} (χ : Fin n → A →ₐ[E] E) : Prop :=
  ∃ j : C.field →ₐ[E] E⸨X⸩, IsExpansion x j ∧
    (∀ u, j u ∈ Subfield.closure (A : Set E⸨X⸩)) ∧
    ∀ m : ℕ, 0 < m → ∀ t, IsParameter x t → ∀ s a, IsSection x T m t s a →
      (∃ N : ℕ, ∀ b : A, (∀ i, χ i b = 0) →
        b.val^N * (j s * LaurentSeries.derivative E (j t)^m) ∈
          Submodule.span A (Set.range fun w : Fin m → A => ∏ i, LaurentSeries.derivative E (w i).val)) ∧
        ∀ σ, C.mass σ m s t ≤ 1 → HasUnitMass m A (j s * LaurentSeries.derivative E (j t)^m) σ
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4361-4365`

```lean
def HasDivisorChart {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (P : Pair F) {C' : SmoothCurve E} (p : C'.X ⟶ P.C.X) (x : C'.Point) (n : ℕ) : Prop :=
  ∃ (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff j)), IsExpansion P.x j ∧ P.IsIdeal j I ∧
    FiniteDimensional F (regularOff j ⧸ I) ∧ ∃ χ : Fin n → extend (regularOff j) E →ₐ[E] E,
      (∀ k a, a ∈ I → baseValue (χ k) a=0) ∧ SectionChart x (p ⁻¹' P.Δ) χ
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4901-4908`

```lean
def HasReductionChart {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F} {n : ℕ} (s : P.Split E n) (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∃ (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff j)),
    IsPointedCurve g (regularOff j) ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff j ⧸ I)=n ∧
    FiniteDimensional F (regularOff j ⧸ I) ∧
    (∀ w : FinitePlace F, w.maximalIdeal ∉ S → DivisorReduction g I w.1) ∧
    ∃ χ : Fin n → extend (regularOff j) E →ₐ[E] E,
      (∀ k a, a ∈ I → baseValue (χ k) a=0) ∧ SectionChart s.x (s.p ⁻¹' P.Δ) χ
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4935-4949`

```lean
theorem pair2_of_reductionCharts (s n g : ℕ) (hg : 0 < g) (hgn : g+n ≤ s)
    (D : PairHeightDiagonal) (charts : ForSplits g n s fun z S => HasReductionChart z g S) :
    DivisorFormsAt g n s (1/(s+1)) (nestedBound 23 s+4*s) :=
  divisor_of_reductionCharts hg _ _ (D.2 s g n hg hgn).2 charts

theorem pair5_of_baseChangeCharts (s g n : ℕ) (hg : 0 < g) (_ : g+n ≤ s)
    (D : PairHeightAt g n s (1/(s+1)) (ack 19 (s+5))) (charts : RationalBaseChangeCharts g n s) :
    CanonicalHeightWith g n s (1+1/(s+1)) (1+1/(s+1)) (ack 19 (s+5)+4*s) :=
  canonical_of_baseChangeCharts hg _ _ D charts

theorem pair7_of_splitCharts (s n g : ℕ) (hg : 0 < g) (_ : g+n ≤ s)
    (D : PairHeightAt g n s (1/(s+1)) (ack 19 (s+5)))
    (charts : ForSplits g n s fun {_F _E} _ _ _ _ _ {P} z _ => HasDivisorChart P z.p z.x n) :
    DivisorFormsAt g n s (1/(s+1)) (ack 19 (s+5)+4*s) :=
  divisor_of_splitCharts hg _ _ D charts
```

The audited lossless consumer and the auxiliary predicates for the other routes follow. Use them to certify the Pair 5 consequence and to identify exactly where the positive-genus proof ends.

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4814-4819`

```lean
theorem canonicalHeightWith_of_divisorFormsAt {g n r : ℕ} (ε B : ℝ) (H : DivisorFormsAt g n r ε B) :
    CanonicalHeightWith g n r (1+ε) (1+ε) B := by
  intro F E _ _ _ _ _ P C' p x S hr hg hc hd hp hx good
  obtain ⟨y,inj,div⟩ := marks_of_rational_baseChange P hc hd p hp
  let z : P.Split E n := ⟨C',p,x,y,hp,hx,inj,div⟩
  exact H F E P z S hr hg good
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4874-4878`

```lean
def RationalBaseChangeCharts (g n r : ℕ) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (P : Pair F) (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x : C'.Point) S,
    finrank ℚ F ≤ r → P.C.genus = g → P.Δ.card = n → P.degree = n → IsBaseChange p →
    p x.centre = P.x.centre → P.IsGoodOutside S → HasDivisorChart P p x n
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4834-4839`

```lean
def HasLineChart {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} {P : Pair F} (s : P.Split E n) : Prop :=
  ∃ (u : P.C.field) (f : F[X]) (α : Fin n → E) (o : Fin n),
    P.IsPolynomial u f ∧ f.map (algebraMap F E) = ∏ i, (Polynomial.X-Polynomial.C (α i)) ∧
    Function.Injective α ∧ ∃ χ : Fin n → extend (lineRing E) E →ₐ[E] E,
      SamePoints (fun i => lineValue (α i-α o)) χ ∧ SectionChart s.x (s.p ⁻¹' P.Δ) χ
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:5091-5093`

```lean
def NormalizedLineIntercept (s n : ℕ) : Prop :=
  ForSplits 0 n s fun {F _E} _ _ _ _ _ {P} _ _ => 2 < n → 1 < finrank ℚ F →
    discHeight F P ≤ (1+1/(s+1)) * P.conductor + nestedBound 24 s / finrank ℚ F
```

Construct the affine complement of the distinguished rational point and the regularOff identification using all base-trivial valuation subrings. Construct the Laurent expansion from the DVR, identify fractions and derive the genus gap count. Model the reduced divisor by its evaluation ideal, prove finite dimensionality, the quotient dimension n and its split characters over the supplied upstairs field. Include n=0, degree-one marks, and closed points of higher residue degree. For Pair 2 take each supplied étale integral model to a smooth affine complement with the required bounded-coefficient ring, finite formally unramified quotient and an actual disc at every good place. Do not assume an expansion over an arbitrary extension descends.

For SectionChart prove the single N for each section works for every b vanishing at all marks. Identify the archimedean character fibre sum with the scheme fibre integral via a separating projection, with multiplicities, ramification and exceptional fibres justified. Apply the existing positive-genus ring estimate m[E:F](h+½ log(256/π)[F:ℚ]), carry the tangent scaling through the product formula and recover +4r before specializing r=s. The archived exact checks for DivisorReduction and canonical mass are SharpMordellConjecture.lean:183-193 and SharpMordellConjecture.lean:423-441. An explicit chart for one elliptic example is an intermediate theorem with that scope.

## Python 3.12 + SymPy starter

```python
import sympy as s
x, y = s.symbols("x y")
eq = y**2 - x**3 + 2*x
for a, delta in [(-1, 4), (3, 84)]:
    f = s.Poly(eq.subs(x, a), y)
    assert f.degree() == 2 and f.discriminant() == delta
    for p in [3, 5, 7, 11]:
        fp = s.Poly(f.as_expr(), y, modulus=p)
        etale = s.gcd(fp, fp.diff()).degree() == 0
        assert etale == (delta % p != 0)
    print("x =", a, "quotient equation", s.factor(f.as_expr()), "trace discriminant", delta)
assert s.rem(eq.subs(x, 3), y**2-21, y) == 0
assert s.Poly(y*y-21,y,domain=s.QQ).is_irreducible
```

Give two separate final theorem types with every custom chart premise removed, or print the smallest surviving premise and a test that distinguishes it from the solved ring estimates. Exhibit the Pair 5 corollary with its exact constants. Report Lean replay and axiom dependencies only where actually checked.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
