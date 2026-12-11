import Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation

/-! Independent type ascriptions at the three original archive interfaces. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Wave16.LaneA SharpMordellConjecture.Arithmetic
open BombieriLangHeights.AbcStatement
open BombieriLangHeights.Arithmetic.DivisorialModels
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
open HeightConjecture.Arithmetic.AbelianHeights
open KaehlerDifferential NumberField
open scoped LaurentSeries TensorProduct

example {F : Type} [Field F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (v : AbsoluteValue F ℝ) :
    MilnorWood.IsIntegralForm m A η v ↔
      ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) →
        η ∈ dlogCone O (fun u : Subfield.closure (A : Set F⸨X⸩) =>
          (LaurentSeries.derivative F u.val / u.val) ^ m) := integral_iff m A η v

example {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (ξ : ⨂[K]^m Ω[K⁄k])
    (v : AbsoluteValue k ℝ) :
    SmoothCurve.IsLogarithmic ξ v ↔
      ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O ↔ v a ≤ 1) →
        ξ ∈ dlogCone O (fun u : K => SmoothCurve.power k m (u⁻¹ • D k K u)) := logarithmic_iff m ξ v

example (P : Pair) (m k : ℕ) (f : P.K) :
    IsDivisorialForm P m k f ↔
      ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O →
        (∀ i, P.x i / P.x b ∈ O) → f ∈ dlogCone O
          (fun u : {u : Fin P.n → P.K // P.logJacobian u ≠ 0 ∧
            ((∃ j, O.valuation (MvPolynomial.aeval (fun i => P.x i / P.x b) (P.g j)) = 1) →
              ∀ i, O.valuation (u i) = 1)} => P.x b ^ k * P.logJacobian u.val ^ m) :=
  divisorial_iff P m k f

section
variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

example (O : ValuationSubring K) (ξ : ⋀[K]^g Ω[K⁄L]) :
    Neron.RegularOn L O ξ ↔ ∃ n : ℕ, ∃ z : Fin n → ⋀[K]^g Ω[K⁄L],
      (∀ j, z j ∈ dlogCone O (unitWedge L O)) ∧ ξ = ∑ j, z j := regularOn_iff_sum_cone L O ξ

example [CharZero L] (t : Fin g → K) (ht : IsTranscendenceBasis L t)
    (O : ValuationSubring K) (ξ : ⋀[K]^g Ω[K⁄L]) :
    Neron.RegularOn L O ξ ↔ ∃ c ∈ O, ∃ u : Fin g → Oˣ,
      ξ = c • exteriorPower.ιMulti K g (fun i => ((u i).val : K)⁻¹ • D L K ((u i).val : K)) :=
  regularOn_iff_unitWitness L t ht O ξ

example (R : Type) [CommRing R] [Algebra R L] (ξ : ⋀[K]^g Ω[K⁄L]) (c : L) :
    c ∈ Neron.smoothMultipliers L R ξ ↔ ∀ (O : Subalgebra (𝓞 L) K) (h : Neron.IsSmoothPlace L O),
      (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      ∃ n : ℕ, ∃ z : Fin n → ⋀[K]^g Ω[K⁄L],
        (∀ j, z j ∈ dlogCone (smoothValuation L O h) (unitWedge L (smoothValuation L O h))) ∧
        algebraMap L K c • ξ = ∑ j, z j := smoothMultipliers_iff_sum_cone L R ξ c

example [CharZero L] (model : TopFormModel L K g) (R : Type) [CommRing R] [Algebra R L]
    (ξ : ⋀[K]^g Ω[K⁄L]) (c : L) :
    c ∈ Neron.smoothMultipliers L R ξ ↔ ∀ (O : Subalgebra (𝓞 L) K) (h : Neron.IsSmoothPlace L O),
      (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      algebraMap L K c • ξ ∈ dlogCone (ValuationSubring.ofSubring O.toSubring h.1)
        (unitWedge L (ValuationSubring.ofSubring O.toSubring h.1)) :=
  smoothMultipliers_topFormModel L model R ξ c

example [NumberField L] {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    [Algebra K K'] (model : TopFormModel L K g) (a : L →+* L')
    (hcomp : IsCompositum a (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (c : L') :
    c ∈ Neron.smoothMultipliers L' (𝓞 L') (model.formIn L' K') ↔
      ∀ (O : Subalgebra (𝓞 L') K') (h : Neron.IsSmoothPlace L' O),
        (∀ r : 𝓞 L', algebraMap L' K' (algebraMap (𝓞 L') L' r) ∈ O) →
        algebraMap L' K' c • model.formIn L' K' ∈
          dlogCone (smoothValuation L' O h) (unitWedge L' (smoothValuation L' O h)) :=
  smoothMultipliers_formIn model a hcomp c
end

example :
    let v : AbsoluteValue ℚ ℝ := AbsoluteValue.trivial
    SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 (Plane.ω 0)) v ∧
    SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 (Plane.ω 1)) v ∧
    ¬ SmoothCurve.IsLogarithmic
      (SmoothCurve.power ℚ 2 (Plane.ω 0) + SmoothCurve.power ℚ 2 (Plane.ω 1)) v :=
  Plane.logarithmic_not_additive

example : RationalLine.atZero = (RatFunc.polynomialValuationX ℚ).valuationSubring :=
  RationalLine.atZero_eq_X_adic

example :
    RationalLine.dtOverT ∈ dlogCone RationalLine.atZero
      (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)⁻¹ • D ℚ _ (u : RatFunc ℚ)) ∧
    RationalLine.dtOverT ∉ dlogCone RationalLine.atZero
      (fun u : RationalLine.atZeroˣ => (u.val : RatFunc ℚ)⁻¹ • D ℚ _ (u.val : RatFunc ℚ)) :=
  RationalLine.dtOverT_separates

example (v : AbsoluteValue ℚ ℝ) :
    SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 1 RationalLine.dtOverT) v ∧
    ¬ Neron.RegularOn ℚ RationalLine.atZero (exteriorPower.ιMulti (RatFunc ℚ) 1 fun _ => RationalLine.dtOverT) :=
  RationalLine.dtOverT_archive v

example :
    wildOrder 1 = 1 ∧ wildOrder 8 = 7 ∧ 8 * wildOrder 1 > wildOrder 8 := wild_jump

example : ¬ ∃ k : ℤ, ∀ m : ℕ, (wildOrder m : ℤ) = m * k := wild_not_linear

example :
    (Ideal.span {(2 : ℤ) ^ wildOrder 1} : Ideal ℤ) ^ 8 < Ideal.span {(2 : ℤ) ^ wildOrder 8} :=
  wild_strict_ideal_power 2 (by decide) (by decide)


open GradedChart in
example :
    let I := fun (m k : ℕ) => MilnorWood.IsIntegralForm m (⊤ : Subalgebra ℚ S)
      ((t ^ 8) ^ k * (t⁻¹ ^ 8) ^ m) (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ)
    ¬ I 1 0 ∧ I 1 1 ∧ ¬ I 8 6 ∧ I 8 7 := by
  obtain ⟨h1, h8, necessary⟩ := archive_endpoints
  refine ⟨fun h => ?_, h1, fun h => ?_, h8⟩
  · have := necessary 1 0 h
    rw [wild_jump.1] at this
    omega
  · have := necessary 8 6 h
    rw [wild_jump.2.1] at this
    omega

example (m : ℕ) (hm : 0 < m) (η : ℚ⸨X⸩) :
    MilnorWood.IsPluriform m
      (Polynomial.aeval (R := ℚ) (HahnSeries.single (-1 : ℤ) (1 : ℚ))).range η ↔ η = 0 :=
  InfinityChart.isPluriform_iff_zero ℚ m hm η

example (m : ℕ) (hm : 0 < m) : MilnorWood.FormsLe m (InfinityChart.functions ℚ) 0 :=
  InfinityChart.formsLe m hm 0

example :
    ∃ P : SmoothCurve.Pair ℚ,
      (∃ j : P.C.field →ₐ[ℚ] ℚ⸨X⸩, SmoothCurve.IsExpansion P.x j) ∧
      (∀ j : P.C.field →ₐ[ℚ] ℚ⸨X⸩, SmoothCurve.IsExpansion P.x j →
        ∀ m : ℕ, 0 < m → ∀ h : ℝ, MilnorWood.FormsLe m (MilnorWood.regularOff j) h) ∧
      (∀ h : ℝ, P.DiscLe h ↔ Real.log 9 ≤ h) := MarkedLine.four_marked_line

example :
    ¬ ∀ P : SmoothCurve.Pair ℚ,
      (∀ j : P.C.field →ₐ[ℚ] ℚ⸨X⸩, SmoothCurve.IsExpansion P.x j →
        ∀ m : ℕ, 0 < m → MilnorWood.FormsLe m (MilnorWood.regularOff j) 0) → P.DiscLe 0 :=
  MarkedLine.holomorphic_forms_do_not_imply_disc
