import SharpMordellConjecture
import BombieriLangHeights
import HeightConjecture
import DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1

/-! # Local logarithmic cones in the three arithmetic archives

The witness type records the admissible functions at each valuation ring.
The coefficient is integral and may vanish. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open SharpMordellConjecture.Arithmetic
open HeightConjecture.Arithmetic.AbelianHeights
open KaehlerDifferential NumberField
open scoped LaurentSeries TensorProduct

namespace Wave16.LaneA

/-- The union of the integral multiples of individual admissible generators. -/
def dlogCone {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    (O : ValuationSubring K) (frame : W → V) : Set V :=
  {x | ∃ u : W, ∃ c : O, x = (c : K) • frame u}

theorem integral_iff {F : Type} [Field F] (m : ℕ) (A : Subalgebra F F⸨X⸩)
    (η : F⸨X⸩) (v : AbsoluteValue F ℝ) :
    MilnorWood.IsIntegralForm m A η v ↔
      ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) →
        η ∈ dlogCone O (fun u : Subfield.closure (A : Set F⸨X⸩) =>
          (LaurentSeries.derivative F u.val / u.val) ^ m) := by
  constructor
  · intro h O hv
    obtain ⟨u, hu, hb⟩ := h O hv
    rw [← map_pow, O.valuation_le_iff] at hb
    obtain ⟨c, hc⟩ := hb
    exact ⟨⟨u, hu⟩, c, hc.symm⟩
  · intro h O hv
    obtain ⟨u, c, hc⟩ := h O hv
    exact ⟨u, u.property, by rw [← map_pow, O.valuation_le_iff]; exact ⟨c, hc.symm⟩⟩

theorem logarithmic_iff {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)
    (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) :
    SmoothCurve.IsLogarithmic ω v ↔
      ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O ↔ v a ≤ 1) →
        ω ∈ dlogCone O (fun u : K => SmoothCurve.power k m (u⁻¹ • D k K u)) := by
  constructor
  · intro h O hv
    obtain ⟨c, hc, u, e⟩ := h O hv
    exact ⟨u, ⟨c, hc⟩, e⟩
  · intro h O hv
    obtain ⟨u, c, e⟩ := h O hv
    exact ⟨c, c.property, u, e⟩

open BombieriLangHeights.AbcStatement
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
open BombieriLangHeights.Arithmetic.DivisorialModels

/-- The nonzero determinant and the conditional unit requirement from the chart. -/
def divisorialWitness (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :=
  {u : Fin P.n → P.K // P.logJacobian u ≠ 0 ∧
    ((∃ j, O.valuation (MvPolynomial.aeval (fun i => P.x i / P.x b) (P.g j)) = 1) →
      ∀ l, O.valuation (u l) = 1)}

theorem divisorial_iff (P : Pair) (m k : ℕ) (f : P.K) :
    IsDivisorialForm P m k f ↔
      ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O →
        (∀ i, P.x i / P.x b ∈ O) →
          f ∈ dlogCone O (fun u : divisorialWitness P O b =>
            P.x b ^ k * P.logJacobian u.val ^ m) := by
  constructor
  · intro h O b hd hx
    obtain ⟨u, hu, hf, hb⟩ := h O b hd hx
    let d := P.x b ^ k * P.logJacobian u ^ m
    have hn : d ≠ 0 := mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hu)
    exact ⟨⟨u, hu, hb⟩, ⟨f / d, hf⟩, (div_mul_cancel₀ f hn).symm⟩
  · intro h O b hd hx
    obtain ⟨u, c, e⟩ := h O b hd hx
    have hn := mul_ne_zero (pow_ne_zero k (P.x_ne b)) (pow_ne_zero m u.property.1)
    refine ⟨u.val, u.property.1, ?_, u.property.2⟩
    rw [e, smul_eq_mul, mul_div_cancel_right₀ _ hn]
    exact c.property

section Regular
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

/-- The exterior generator formed from units of the given valuation subring. -/
def unitWedge (O : ValuationSubring K) (u : Fin g → Oˣ) : ⋀[K]^g Ω[K⁄L] :=
  exteriorPower.ιMulti K g fun i => (((u i : O) : K))⁻¹ • D L K ((u i : O) : K)

private theorem unit_derivative (O : ValuationSubring K) (x : O) :
    ∃ u : Oˣ, D L K ((u : O) : K) = D L K (x : K) := by
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    exact ⟨u, rfl⟩
  · have h' : IsUnit (1 + x) :=
      (IsLocalRing.isUnit_or_isUnit_of_add_one (show -x + (1 + x) = 1 by abel)).resolve_left
        (by simpa using h)
    obtain ⟨u, hu⟩ := h'
    exact ⟨u, by rw [hu]; simp⟩

private theorem wedge_as_unit_multiple (O : ValuationSubring K) (f : Fin g → O) :
    ∃ u : Fin g → Oˣ, exteriorPower.ιMulti K g (fun i => D L K (f i : K)) =
      (((∏ i, (u i : O)) : O) : K) • unitWedge L O u := by
  classical
  choose u hu using fun i => unit_derivative L O (f i)
  refine ⟨u, ?_⟩
  have h (i : Fin g) : ((u i : O) : K) ≠ 0 := by
    exact_mod_cast (u i).ne_zero
  rw [unitWedge, AlternatingMap.map_smul_univ, smul_smul]
  simp only [SubmonoidClass.coe_finsetProd, Finset.prod_inv_distrib]
  rw [mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => h i), one_smul]
  simp_rw [hu]

/-- In every exterior degree, the archive's finite sums are exactly the finite sums
of elements of the unit-witness cone. This includes the empty presentation. -/
theorem regularOn_iff_sum_cone (O : ValuationSubring K) (ξ : ⋀[K]^g Ω[K⁄L]) :
    Neron.RegularOn L O ξ ↔ ∃ n : ℕ, ∃ z : Fin n → ⋀[K]^g Ω[K⁄L],
      (∀ j, z j ∈ dlogCone O (unitWedge L O)) ∧ ξ = ∑ j, z j := by
  constructor
  · rintro ⟨n, a, f, hf, rfl⟩
    refine ⟨n, _, ?_, rfl⟩
    intro j
    obtain ⟨u, h⟩ := wedge_as_unit_multiple L O (fun i => ⟨f j i, (hf j).2 i⟩)
    refine ⟨u, (⟨a j, (hf j).1⟩ : O) * ∏ i, (u i : O), ?_⟩
    dsimp only at h ⊢
    rw [h, smul_smul]
    rfl
  · rintro ⟨n, z, hz, rfl⟩
    choose u c hc using hz
    let a (j : Fin n) : O := c j * ∏ i, ((u j i)⁻¹ : Oˣ).val
    refine ⟨n, fun j => (a j : K), fun j i => ((u j i : O) : K), ?_, ?_⟩
    · exact fun j => ⟨(a j).property, fun i => (u j i).val.property⟩
    · apply Finset.sum_congr rfl
      intro j _
      rw [hc j, unitWedge, AlternatingMap.map_smul_univ, smul_smul]
      congr 1
      have hinv (i : Fin g) : ((((u j i)⁻¹).val : O) : K) = ((u j i).val : K)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        exact_mod_cast (u j i).inv_val
      simp [a, hinv]

/-- In a singly generated vector space the valuation compares any two summands,
even if one vanishes. Thus one integral ray absorbs their sum. -/
private theorem cone_add_of_spanning {V W : Type} [AddCommGroup V] [Module K V]
    (O : ValuationSubring K) (frame : W → V) (θ : V) (spans : ∀ x : V, ∃ a : K, a • θ = x)
    {x y : V} (hx : x ∈ dlogCone O frame) (hy : y ∈ dlogCone O frame) :
    x + y ∈ dlogCone O frame := by
  have absorb {v w : V} (hw : w ∈ dlogCone O frame) {a b : K}
      (hv' : a • θ = v) (hw' : b • θ = w) (hle : O.valuation a ≤ O.valuation b) :
      v + w ∈ dlogCone O frame := by
    obtain ⟨r, hr⟩ := (O.valuation_le_iff _ _).mp hle
    obtain ⟨u, c, hc⟩ := hw
    have hv : v = (r : K) • w := by rw [← hv', ← hw', smul_smul, hr]
    refine ⟨u, (r + 1) * c, ?_⟩
    rw [hv, hc]
    change (r : K) • ((c : K) • frame u) + (c : K) • frame u =
      (((r : K) + 1) * (c : K)) • frame u
    rw [← smul_smul, add_smul, one_smul]
  obtain ⟨a, ha⟩ := spans x
  obtain ⟨b, hb⟩ := spans y
  rcases le_total (O.valuation a) (O.valuation b) with h | h
  · exact absorb hy ha hb h
  · rw [add_comm]
    exact absorb hx hb ha h

theorem regularOn_iff_unitCone_of_spanning (O : ValuationSubring K) (ξ θ : ⋀[K]^g Ω[K⁄L])
    (spans : ∀ x : ⋀[K]^g Ω[K⁄L], ∃ a : K, a • θ = x) :
    Neron.RegularOn L O ξ ↔ ξ ∈ dlogCone O (unitWedge L O) := by
  rw [regularOn_iff_sum_cone]
  constructor
  · rintro ⟨n, z, hz, rfl⟩
    have sum_mem (s : Finset (Fin n)) : ∑ j ∈ s, z j ∈ dlogCone O (unitWedge L O) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => 1, 0, by simp⟩
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact cone_add_of_spanning O _ θ spans (hz j) ih
    exact sum_mem _
  · intro h
    exact ⟨1, fun _ => ξ, fun _ => h, by simp⟩


open scoped IntermediateField.algebraAdjoinAdjoin in
/-- In characteristic zero the differentials of a finite transcendence basis
are a basis. Localize the polynomial basis and use separability of the remaining extension. -/
theorem differential_basis [CharZero L] (t : Fin g → K) (ht : IsTranscendenceBasis L t) :
    ∃ B : Module.Basis (Fin g) K Ω[K⁄L], ∀ i, B i = D L K (t i) := by
  let R := MvPolynomial (Fin g) L
  let F := IntermediateField.adjoin L (Set.range t)
  let f : R →ₐ[L] F := (MvPolynomial.aeval t).codRestrict F.toSubalgebra fun p => by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [← MvPolynomial.aeval_range]
    exact ⟨p, rfl⟩
  let : Algebra R F := f.toRingHom.toAlgebra
  let : Algebra R K := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have : IsScalarTower R F K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L R K := .of_algebraMap_eq fun c => ((MvPolynomial.aeval t).commutes c).symm
  have : IsFractionRing R F :=
    IsFractionRing.of_ringEquiv_left ht.1.aevalEquiv.toRingEquiv fun a =>
      Subtype.ext (ht.1.algebraMap_aevalEquiv a).symm
  have : Algebra.IsAlgebraic F K := ht.isAlgebraic_field
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.comp R F K
  let C := mvPolynomialBasis L (Fin g)
  let e := tensorKaehlerEquivOfFormallyEtale L R K
  refine ⟨(C.baseChange K).map e, fun i => ?_⟩
  have hC : C i = D L R (MvPolynomial.X i) := by
    apply C.repr.injective
    rw [C.repr_self]
    exact (mvPolynomialBasis_repr_D_X L (Fin g) i).symm
  change e ((C.baseChange K) i) = _
  rw [Module.Basis.baseChange_apply, hC]
  have h := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap L R K (MvPolynomial.X i)
  rw [show algebraMap R K (MvPolynomial.X i) = t i from MvPolynomial.aeval_X t i] at h
  exact (e.symm_apply_eq.mp h).symm

theorem topForm_finrank [CharZero L] (t : Fin g → K) (ht : IsTranscendenceBasis L t) :
    Module.finrank K (⋀[K]^g Ω[K⁄L]) = 1 := by
  obtain ⟨B, _⟩ := differential_basis L t ht
  let : Module.Finite K Ω[K⁄L] := Module.Finite.of_basis B
  simp [exteriorPower.finrank_eq, Module.finrank_eq_card_basis B]

/-- Unit witnesses at arbitrary valuation subrings, in all top degrees including zero. -/
theorem regularOn_iff_unitWitness [CharZero L] (t : Fin g → K) (ht : IsTranscendenceBasis L t)
    (O : ValuationSubring K) (ξ : ⋀[K]^g Ω[K⁄L]) :
    Neron.RegularOn L O ξ ↔ ∃ c ∈ O, ∃ u : Fin g → Oˣ,
      ξ = c • exteriorPower.ιMulti K g (fun i => (((u i : O) : K))⁻¹ • D L K ((u i : O) : K)) := by
  obtain ⟨θ, _, hθ⟩ := (finrank_eq_one_iff').mp (topForm_finrank L t ht)
  rw [regularOn_iff_unitCone_of_spanning L O ξ θ hθ]
  constructor
  · rintro ⟨u, c, e⟩
    exact ⟨c, c.property, u, e⟩
  · rintro ⟨c, hc, u, e⟩
    exact ⟨u, ⟨c, hc⟩, e⟩

/-- A smooth place in the archive is already a valuation ring on the same carrier. -/
def smoothValuation (O : Subalgebra (𝓞 L) K) (h : Neron.IsSmoothPlace L O) : ValuationSubring K :=
  ValuationSubring.ofSubring O.toSubring h.1

/-- The unrestricted signature retains finite sums in arbitrary exterior degree. -/
theorem smoothMultipliers_iff_sum_cone (R : Type) [CommRing R] [Algebra R L]
    (ξ : ⋀[K]^g Ω[K⁄L]) (c : L) :
    c ∈ Neron.smoothMultipliers L R ξ ↔ ∀ (O : Subalgebra (𝓞 L) K) (h : Neron.IsSmoothPlace L O),
      (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      ∃ n : ℕ, ∃ z : Fin n → ⋀[K]^g Ω[K⁄L],
        (∀ j, z j ∈ dlogCone (smoothValuation L O h) (unitWedge L (smoothValuation L O h))) ∧
        algebraMap L K c • ξ = ∑ j, z j := by
  constructor
  · intro hc O h hR
    exact (regularOn_iff_sum_cone L (smoothValuation L O h) _).mp (hc O h hR)
  · intro hc O h hR
    exact (regularOn_iff_sum_cone L (smoothValuation L O h) _).mpr (hc O h hR)

/-- On the top-form line, each smooth-place test uses a single unit-witness wedge. -/
theorem smoothMultipliers_iff [CharZero L] (t : Fin g → K) (ht : IsTranscendenceBasis L t)
    (R : Type) [CommRing R] [Algebra R L] (ξ : ⋀[K]^g Ω[K⁄L]) (c : L) :
    c ∈ Neron.smoothMultipliers L R ξ ↔ ∀ (O : Subalgebra (𝓞 L) K) (h : Neron.IsSmoothPlace L O),
      (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      algebraMap L K c • ξ ∈ dlogCone (smoothValuation L O h) (unitWedge L (smoothValuation L O h)) := by
  constructor
  · intro hc O h hR
    obtain ⟨a, ha, u, e⟩ := (regularOn_iff_unitWitness L t ht (smoothValuation L O h) _).mp (hc O h hR)
    exact ⟨u, ⟨a, ha⟩, e⟩
  · intro hc O h hR
    obtain ⟨u, a, e⟩ := hc O h hR
    exact (regularOn_iff_unitWitness L t ht (smoothValuation L O h) _).mpr ⟨a, a.property, u, e⟩

theorem smoothMultipliers_topFormModel [CharZero L] (model : TopFormModel L K g)
    (R : Type) [CommRing R] [Algebra R L] (ξ : ⋀[K]^g Ω[K⁄L]) (c : L) :
    c ∈ Neron.smoothMultipliers L R ξ ↔ ∀ (O : Subalgebra (𝓞 L) K) (h : Neron.IsSmoothPlace L O),
      (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      algebraMap L K c • ξ ∈ dlogCone (smoothValuation L O h) (unitWedge L (smoothValuation L O h)) :=
  smoothMultipliers_iff L _ model.isTranscendenceBasis R ξ c

end Regular

/-- The compositum appearing in the archive's eventual height bound preserves the
transcendence basis. Its number-field constants are algebraic over ℚ. -/
theorem compositum_basis {L K L' K' : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] {g : ℕ}
    (model : TopFormModel L K g) (a : L →+* L')
    (comp : IsCompositum a (algebraMap L K) (algebraMap L' K') (algebraMap K K')) :
    IsTranscendenceBasis L' fun i => algebraMap K K' (model.coord i : K) := by
  have : CharZero K := Algebra.charZero_of_charZero L K
  have : CharZero K' := Algebra.charZero_of_charZero L' K'
  have : IsScalarTower ℚ L K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsScalarTower ℚ L' K' := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsScalarTower ℚ K K' := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic K K' := by
    constructor
    intro z
    apply mem_algebraicClosure_iff.mp
    have sub : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) ≤
        (algebraicClosure K K').toSubfield := by
      apply Subfield.closure_le.mpr
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · apply mem_algebraicClosure_iff.mpr
        exact (IsAlgebraic.tower_top K) ((isAlgebraic_algebraMap_iff (algebraMap L' K').injective).mpr
          (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l))
      · exact (algebraicClosure K K').algebraMap_mem k
    exact sub (comp.2.2 ▸ Subfield.mem_top z)
  have b := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ L).mpr model.isTranscendenceBasis
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ L').mp (b.algebraMap_comp (A := K'))

/-- The literal base-changed form and multiplier ring in the archive's Néron bound. -/
theorem smoothMultipliers_formIn {L K L' K' : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] {g : ℕ}
    (model : TopFormModel L K g) (a : L →+* L')
    (comp : IsCompositum a (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (c : L') :
    c ∈ Neron.smoothMultipliers L' (𝓞 L') (model.formIn L' K') ↔
      ∀ (O : Subalgebra (𝓞 L') K') (h : Neron.IsSmoothPlace L' O),
        (∀ r : 𝓞 L', algebraMap L' K' (algebraMap (𝓞 L') L' r) ∈ O) →
        algebraMap L' K' c • model.formIn L' K' ∈
          dlogCone (smoothValuation L' O h) (unitWedge L' (smoothValuation L' O h)) :=
  smoothMultipliers_iff L' _ (compositum_basis model a comp) _ _ c

/-! ## A sum rejected by the archive tensor predicate on the rational plane -/

namespace Plane

abbrev K := FractionRing (MvPolynomial (Fin 2) ℚ)

def x (i : Fin 2) : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X i)

def ω (i : Fin 2) : Ω[K⁄ℚ] := (x i)⁻¹ • D ℚ K (x i)

private theorem x_basis : IsTranscendenceBasis ℚ x := by
  let P := MvPolynomial (Fin 2) ℚ
  have : Algebra.IsAlgebraic P K := IsLocalization.isAlgebraic K (nonZeroDivisors P)
  exact (IsTranscendenceBasis.mvPolynomial (Fin 2) ℚ).algebraMap_comp

private theorem x_ne (i : Fin 2) : x i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K)).mpr (MvPolynomial.X_ne_zero i)

private def entry (p q : Ω[K⁄ℚ] →ₗ[K] K) : (⨂[K]^2 Ω[K⁄ℚ]) →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin 2) K).compLinearMap ![p, q])

private theorem entry_square (p q : Ω[K⁄ℚ] →ₗ[K] K) (z : Ω[K⁄ℚ]) :
    entry p q (SmoothCurve.power ℚ 2 z) = p z * q z := by
  simp [entry, SmoothCurve.power, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]

/-- The sum of the two coordinate squares has nonzero determinant after evaluation
by the coordinate functionals. Every scalar pure square has determinant zero. -/
theorem sum_ne_pure (c : K) (z : Ω[K⁄ℚ]) :
    SmoothCurve.power ℚ 2 (ω 0) + SmoothCurve.power ℚ 2 (ω 1) ≠ c • SmoothCurve.power ℚ 2 z := by
  obtain ⟨B, hB⟩ := differential_basis ℚ x x_basis
  let e (i : Fin 2) := x i • B.coord i
  have eval (i j : Fin 2) : e i (ω j) = if i = j then 1 else 0 := by
    simp only [e, ω, LinearMap.smul_apply, map_smul, ← hB, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp_all [x_ne]
  intro h
  have test (i j : Fin 2) := congrArg (entry (e i) (e j)) h
  simp only [map_add, map_smul, entry_square, eval, smul_eq_mul] at test
  have h00 := test 0 0
  have h01 := test 0 1
  have h11 := test 1 1
  norm_num at h00 h01 h11
  rcases h01 with hc | ha | hb
  · simp [hc] at h00
  · simp [ha] at h00
  · simp [hb] at h11

theorem logarithmic_not_additive :
    let v : AbsoluteValue ℚ ℝ := AbsoluteValue.trivial
    SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 (ω 0)) v ∧
    SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 (ω 1)) v ∧
    ¬ SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 (ω 0) + SmoothCurve.power ℚ 2 (ω 1)) v := by
  have good (i : Fin 2) : SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 (ω i)) AbsoluteValue.trivial :=
    fun O _ => ⟨1, O.one_mem, x i, (one_smul K _).symm⟩
  refine ⟨good 0, good 1, ?_⟩
  intro h
  have base (a : ℚ) : algebraMap ℚ K a ∈ (⊤ : ValuationSubring K) ↔
      (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) a ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · simp [AbsoluteValue.trivial_apply ha]
  obtain ⟨c, _, u, eq⟩ := h ⊤ base
  exact sum_ne_pure c (u⁻¹ • D ℚ K u) eq

end Plane

/-! ## The pole at zero on the rational function field -/

namespace RationalLine

open scoped RatFunc

abbrev K := RatFunc ℚ
private abbrev S := ℚ⸨X⸩
private abbrev P := PowerSeries ℚ

local instance : Algebra ℚ S := HahnSeries.instAlgebra
local instance : IsScalarTower ℚ P S :=
  IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := P) (A := S) (Subsingleton.elim _ _)
local instance : @IsScalarTower ℚ K S (inferInstance : Algebra ℚ K).toSMul
    (inferInstance : Algebra K S).toSMul (inferInstance : Algebra ℚ S).toSMul :=
  IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := K) (A := S) (Subsingleton.elim _ _)

private def seriesRing : ValuationSubring S := Valued.v.valuationSubring

/-- The valuation ring at the origin, via the Laurent expansion of rational functions. -/
def atZero : ValuationSubring K := seriesRing.comap (algebraMap K S)

theorem atZero_eq_X_adic : atZero = (RatFunc.polynomialValuationX ℚ).valuationSubring := by
  ext a
  change Valued.v (algebraMap K S a) ≤ 1 ↔ RatFunc.polynomialValuationX ℚ a ≤ 1
  rw [show Valued.v (algebraMap K S a) = RatFunc.polynomialValuationX ℚ a from
    (RatFunc.valuation_eq_LaurentSeries_valuation ℚ a).symm]

def dtOverT : Ω[K⁄ℚ] := (RatFunc.X : K)⁻¹ • D ℚ K RatFunc.X

private noncomputable def seriesTest : Ω[S⁄ℚ] →ₗ[S] S := by
  have : Algebra.FormallyEtale P S := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact (((Algebra.linearMap P S).comp (PowerSeries.derivative (R := ℚ)).liftKaehlerDifferential).liftBaseChange S).comp
    (tensorKaehlerEquivOfFormallyEtale ℚ P S).symm.toLinearMap

private theorem seriesTest_D (p : P) :
    seriesTest (D ℚ S (algebraMap P S p)) = algebraMap P S (PowerSeries.derivative (R := ℚ) p) := by
  have : Algebra.FormallyEtale P S := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  unfold seriesTest
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.linearMap_apply]

private def test : Ω[K⁄ℚ] →ₗ[K] S :=
  (seriesTest.restrictScalars K).comp (KaehlerDifferential.map ℚ ℚ K S)

private theorem test_D (a : K) :
    test (D ℚ K a) = seriesTest (D ℚ S (algebraMap K S a)) := by
  simp [test, KaehlerDifferential.map_D]

private theorem test_D_mem (a : K) (ha : a ∈ atZero) : test (D ℚ K a) ∈ seriesRing := by
  obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe ℚ _).mp
    (show Valued.v (algebraMap K S a) ≤ 1 from ha)
  rw [test_D, ← hp, show (p : S) = algebraMap P S p from rfl, seriesTest_D]
  exact (LaurentSeries.val_le_one_iff_eq_coe ℚ _).mpr ⟨_, rfl⟩

private theorem test_dt : test (D ℚ K RatFunc.X) = 1 := by
  have e : algebraMap K S RatFunc.X = algebraMap P S PowerSeries.X :=
    RatFunc.coe_X.trans PowerSeries.coe_X.symm
  rw [test_D, e, seriesTest_D, PowerSeries.derivative_X, map_one]

private theorem inv_t_not_mem : algebraMap K S (RatFunc.X : K)⁻¹ ∉ seriesRing := by
  intro h
  obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe ℚ _).mp h
  have coeff := congrArg (fun z : S => z.coeff (-1)) hp
  rw [map_inv₀, show algebraMap K S RatFunc.X = HahnSeries.single 1 1 from RatFunc.coe_X,
    HahnSeries.inv_single] at coeff
  norm_num [PowerSeries.coeff_coe, HahnSeries.coeff_single] at coeff

/-- The identical differential passes with a field-unit witness and fails with ring units.
Regular differentials at this place have regular formal derivatives. -/
theorem dtOverT_separates :
    dtOverT ∈ dlogCone atZero (fun u : Kˣ => (u : K)⁻¹ • D ℚ K (u : K)) ∧
    dtOverT ∉ dlogCone atZero (fun u : atZeroˣ => ((u.val : K))⁻¹ • D ℚ K (u.val : K)) := by
  refine ⟨⟨Units.mk0 _ RatFunc.X_ne_zero, 1, (one_smul K _).symm⟩, ?_⟩
  rintro ⟨u, c, he⟩
  have invu : ((u.val : K))⁻¹ ∈ atZero := by
    have e : (((u⁻¹).val : atZero) : K) = ((u.val : K))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact_mod_cast u.inv_val
    rw [← e]
    exact (u⁻¹).val.property
  have h := congrArg test he
  simp only [dtOverT, map_smul, test_dt, Algebra.smul_def, mul_one] at h
  apply inv_t_not_mem
  rw [h]
  exact seriesRing.mul_mem _ _ c.property (seriesRing.mul_mem _ _ invu (test_D_mem _ u.val.property))

/-- The actual tensor receiver accepts the logarithmic pole at every base absolute value.
The degree-one exterior representative fails the actual finite-sum regularity predicate. -/
theorem dtOverT_archive (v : AbsoluteValue ℚ ℝ) :
    SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 1 dtOverT) v ∧
    ¬ Neron.RegularOn ℚ atZero (exteriorPower.ιMulti K 1 fun _ => dtOverT) := by
  refine ⟨fun O _ => ⟨1, O.one_mem, RatFunc.X, (one_smul K _).symm⟩, ?_⟩
  have basis : IsTranscendenceBasis ℚ (fun _ : Fin 1 => (RatFunc.X : K)) := by
    have : Algebra.IsAlgebraic (Polynomial ℚ) K := IsLocalization.isAlgebraic K (nonZeroDivisors (Polynomial ℚ))
    convert (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := K) using 1
    ext i
    exact RatFunc.algebraMap_X.symm
  intro h
  obtain ⟨c, hc, u, e⟩ := (regularOn_iff_unitWitness ℚ _ basis atZero _).mp h
  apply dtOverT_separates.2
  exact ⟨u 0, ⟨c, hc⟩, by
    simpa only [map_smul, exteriorPower.oneEquiv_ιMulti] using
      congrArg (exteriorPower.oneEquiv K Ω[K⁄ℚ]) e⟩

end RationalLine

/-! ## The ceiling filtration at slope seven eighths -/

def wildOrder (m : ℕ) : ℕ := ⌈(m : ℚ) * (7 / 8)⌉₊

theorem wildOrder_le_iff (m k : ℕ) : wildOrder m ≤ k ↔ 7 * m ≤ 8 * k := by
  rw [wildOrder, Nat.ceil_le]
  constructor
  · intro h
    exact_mod_cast (show (7 : ℚ) * m ≤ 8 * k by linarith)
  · intro h
    have h' : (7 : ℚ) * m ≤ 8 * k := by exact_mod_cast h
    linarith

theorem wild_jump : wildOrder 1 = 1 ∧ wildOrder 8 = 7 ∧ 8 * wildOrder 1 > wildOrder 8 := by
  norm_num [wildOrder]

theorem wild_not_linear : ¬ ∃ k : ℤ, ∀ m : ℕ, (wildOrder m : ℤ) = m * k := by
  rintro ⟨k, hk⟩
  have h1 := hk 1
  have h8 := hk 8
  rw [wild_jump.1] at h1
  rw [wild_jump.2.1] at h8
  omega

/-- Ideal multiplication realizes tensor powers of a principal integral line.
Here the image of the eighth multiplication map is strictly smaller. -/
theorem wild_strict_ideal_power {R : Type} [CommRing R] [IsDomain R]
    (π : R) (hn : π ≠ 0) (hu : ¬ IsUnit π) :
    (Ideal.span {π ^ wildOrder 1} : Ideal R) ^ 8 < Ideal.span {π ^ wildOrder 8} := by
  rw [wild_jump.1, wild_jump.2.1, pow_one, Ideal.span_singleton_pow, Ideal.span_singleton_lt_span_singleton]
  exact ⟨pow_ne_zero _ hn, π, hu, pow_succ _ _⟩

/-- One exact local inequality in the archive's multiplicative valuation convention.
The hypotheses supply the measured slope: the value of the base uniformizer is
δ⁸ and the maximal admissible dlog has value δ⁷ times the reference form's value. -/
theorem local_integral_iff_wildOrder {F : Type} [Field F] (A : Subalgebra F F⸨X⸩)
    (O : ValuationSubring F⸨X⸩) (π ω : F⸨X⸩) (hω : ω ≠ 0)
    (δ : O.ValueGroup) (hδ : 0 < δ) (hδ' : δ < 1) (hπ : O.valuation π = δ ^ 8)
    (upper : ∀ u ∈ Subfield.closure (A : Set F⸨X⸩),
      O.valuation (LaurentSeries.derivative F u / u) ≤ δ ^ 7 * O.valuation ω)
    (attains : ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
      O.valuation (LaurentSeries.derivative F u / u) = δ ^ 7 * O.valuation ω) (m k : ℕ) :
    (∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
      O.valuation (π ^ k * ω ^ m) ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m) ↔
      wildOrder m ≤ k := by
  have hvalue : 0 < O.valuation ω ^ m := pow_pos (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hω)) _
  have scale : O.valuation (π ^ k * ω ^ m) ≤ (δ ^ 7 * O.valuation ω) ^ m ↔ wildOrder m ≤ k := by
    rw [map_mul, map_pow, map_pow, hπ, mul_pow, mul_le_mul_iff_left₀ hvalue, ← pow_mul, ← pow_mul,
      pow_le_pow_iff_right_of_lt_one₀ hδ hδ', wildOrder_le_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    exact scale.mp (h.trans (pow_le_pow_left₀ zero_le (upper u hu) _))
  · intro h
    obtain ⟨u, hu, he⟩ := attains
    exact ⟨u, hu, he ▸ scale.mpr h⟩

/-- An extending place with these sharp local data obstructs global archive
integrality at every smaller exponent. The other places remain quantified in the predicate. -/
theorem integral_requires_wildOrder {F : Type} [Field F] (A : Subalgebra F F⸨X⸩)
    (v : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hv : ∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) (π ω : F⸨X⸩) (hω : ω ≠ 0)
    (δ : O.ValueGroup) (hδ : 0 < δ) (hδ' : δ < 1) (hπ : O.valuation π = δ ^ 8)
    (upper : ∀ u ∈ Subfield.closure (A : Set F⸨X⸩),
      O.valuation (LaurentSeries.derivative F u / u) ≤ δ ^ 7 * O.valuation ω)
    (attains : ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
      O.valuation (LaurentSeries.derivative F u / u) = δ ^ 7 * O.valuation ω) (m k : ℕ)
    (hi : MilnorWood.IsIntegralForm m A (π ^ k * ω ^ m) v) : wildOrder m ≤ k :=
  (local_integral_iff_wildOrder A O π ω hω δ hδ hδ' hπ upper attains m k).mp (hi O hv)

/-! A concrete realization of the local inequality in ℚ((X)). The scale here is
π = X⁸ and the reference coefficient is X⁻⁸. -/
namespace GradedChart

abbrev S := ℚ⸨X⸩
def t : S := HahnSeries.single 1 1
private abbrev ord := AddValuation.toValuation (HahnSeries.addVal ℤ ℚ)
def O : ValuationSubring S := ord.valuationSubring

private theorem t_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

private theorem deriv_t : LaurentSeries.derivative ℚ t = 1 := by
  simp [t, LaurentSeries.derivative, ← HahnSeries.single_zero_one]

/-- The logarithmic derivative of any Laurent series has at most a simple pole. -/
theorem dlog_bound (u : S) : O.valuation (LaurentSeries.derivative ℚ u / u) ≤ O.valuation t⁻¹ := by
  by_cases hu : u = 0
  · simp [hu]
  rw [map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hu)), ← map_mul]
  apply (ord.isEquiv_valuation_valuationSubring _ _).mp
  change (t⁻¹ * u).orderTop ≤ (LaurentSeries.derivative ℚ u).orderTop
  rw [HahnSeries.orderTop_mul, t, HahnSeries.inv_single, inv_one, HahnSeries.orderTop_single one_ne_zero,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hu, ← WithTop.coe_add, HahnSeries.le_orderTop_iff_forall]
  intro n hn
  have h : n + 1 < u.order := by
    have := WithTop.coe_lt_coe.mp hn
    omega
  simp [HahnSeries.coeff_eq_zero_of_lt_order h]

theorem local_test (m k : ℕ) :
    (∃ u ∈ Subfield.closure ((⊤ : Subalgebra ℚ S) : Set S),
      O.valuation ((t ^ 8) ^ k * (t⁻¹ ^ 8) ^ m) ≤ O.valuation (LaurentSeries.derivative ℚ u / u) ^ m) ↔
      wildOrder m ≤ k := by
  have hn : O.valuation t ≠ 0 := (map_ne_zero O.valuation).mpr t_ne
  have ht : O.valuation t < 1 := by
    apply (ord.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).mp
    change (0 : WithTop ℤ) < t.orderTop
    simp [t, HahnSeries.orderTop_single]
  have he : O.valuation t ^ 7 * O.valuation (t⁻¹ ^ 8) = O.valuation t⁻¹ := by
    rw [map_pow, map_inv₀]
    field_simp
  apply local_integral_iff_wildOrder _ O _ _ (pow_ne_zero _ (inv_ne_zero t_ne)) (O.valuation t)
    (pos_iff_ne_zero.mpr hn) ht (map_pow _ _ _)
  · intro u _
    rw [he]
    exact dlog_bound u
  · exact ⟨t, Subfield.subset_closure (show t ∈ (⊤ : Subalgebra ℚ S) from trivial), by rw [he, deriv_t, one_div]⟩

private theorem extends_trivial (a : ℚ) :
    algebraMap ℚ S a ∈ O ↔ (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [AbsoluteValue.trivial_apply ha]
    have h : (algebraMap ℚ S a).orderTop = 0 := by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.orderTop_single ha]
      rfl
    change ((0 : WithTop ℤ) ≤ (algebraMap ℚ S a).orderTop) ↔ _
    rw [h]
    simp

private theorem exp_dlog : ∃ u : S, LaurentSeries.derivative ℚ u / u = 1 := by
  let p := PowerSeries.exp ℚ
  have der (f : PowerSeries ℚ) :
      LaurentSeries.derivative ℚ (f : S) = (PowerSeries.derivative f : PowerSeries ℚ) := by
    ext n
    rcases n with n | n
    · have hc (z : S) (i : ℤ) : (LaurentSeries.derivative ℚ z).coeff i =
          ((i : ℚ) + 1) * z.coeff (i + 1) := by simp [zsmul_eq_mul]
      simp only [hc, Int.ofNat_eq_natCast, ← Nat.cast_one (R := ℤ), ← Nat.cast_add,
        LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
      push_cast
      ring
    · cases n with
      | zero => simp [PowerSeries.coeff_coe]
      | succ n => simp [PowerSeries.coeff_coe, show Int.negSucc (n + 1) + 1 < 0 by omega]
  have hn : (p : S) ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : S => z.coeff 0) h
    simp [p, PowerSeries.coeff_coe] at h0
  exact ⟨p, by rw [der, show PowerSeries.derivative p = p from PowerSeries.derivative_exp ℚ, div_self hn]⟩

/-- At degrees one and eight the first accepted exponents are actually attained
in the global archive predicate. One extending place excludes every smaller exponent. -/
theorem archive_endpoints :
    let I := fun (m k : ℕ) => MilnorWood.IsIntegralForm m (⊤ : Subalgebra ℚ S)
      ((t ^ 8) ^ k * (t⁻¹ ^ 8) ^ m) (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ)
    I 1 1 ∧ I 8 7 ∧ ∀ m k, I m k → wildOrder m ≤ k := by
  refine ⟨?_, ?_, fun m k h => (local_test m k).mp (h O extends_trivial)⟩
  · obtain ⟨u, hu⟩ := exp_dlog
    intro W _
    refine ⟨u, Subfield.subset_closure (show u ∈ (⊤ : Subalgebra ℚ S) from trivial), ?_⟩
    rw [hu]
    simp [inv_pow, t_ne]
  · intro W _
    refine ⟨t, Subfield.subset_closure (show t ∈ (⊤ : Subalgebra ℚ S) from trivial), ?_⟩
    have e : (t ^ 8) ^ 7 * (t⁻¹ ^ 8) ^ 8 = (t⁻¹) ^ 8 := by
      field_simp [t_ne]
    rw [e, deriv_t, one_div, map_pow]

end GradedChart

/-! ## Holomorphic pluriforms on the affine chart opposite infinity -/

namespace InfinityChart

variable (F : Type) [Field F]

/-- Polynomials in the inverse of the local parameter at infinity. -/
def functions : Subalgebra F F⸨X⸩ :=
  (Polynomial.aeval (R := F) (HahnSeries.single (-1 : ℤ) (1 : F))).range

private theorem functions_support (a : functions F) (n : ℤ) (hn : 0 < n) :
    a.val.coeff n = 0 := by
  obtain ⟨p, hp⟩ := a.property
  rw [← hp]
  change (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F)) p).coeff n = 0
  rw [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.single_pow, HahnSeries.coeff_single_of_ne (by
    simp only [nsmul_eq_mul, mul_neg, mul_one]; omega), smul_zero]

private theorem derivative_support (a : functions F) (n : ℤ) (hn : -2 < n) :
    (LaurentSeries.derivative F a.val).coeff n = 0 := by
  by_cases h : n = -1
  · subst n
    simp
  · simp [functions_support F a (n + 1) (by omega)]

private theorem mul_support (x y : F⸨X⸩) (r s : ℤ)
    (hx : ∀ i, r < i → x.coeff i = 0) (hy : ∀ i, s < i → y.coeff i = 0)
    (n : ℤ) (hn : r + s < n) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have h := (Finset.mem_antidiagonal.mp hij).2.2
  by_cases left : r < ij.1
  · rw [hx _ left, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem product_support (m : ℕ) (a : Fin m → functions F) :
    ∀ n : ℤ, -2 * (m : ℤ) < n → (∏ i, LaurentSeries.derivative F (a i).val).coeff n = 0 := by
  induction m with
  | zero =>
    intro n hn
    simp [HahnSeries.coeff_one, show n ≠ 0 by omega]
  | succ m ih =>
    intro n hn
    rw [Fin.prod_univ_succ]
    apply mul_support F _ _ (-2) (-2 * (m : ℤ)) (derivative_support F (a 0))
      (ih (fun i => a i.succ)) n
    omega

/-- A regular pluriform has no coefficients below zero. Its presentation on this
chart has no coefficient above −2m. In positive degree these supports are disjoint. -/
theorem isPluriform_iff_zero (m : ℕ) (hm : 0 < m) (η : F⸨X⸩) :
    MilnorWood.IsPluriform m (functions F) η ↔ η = 0 := by
  constructor
  · rintro ⟨hneg, hspan⟩
    have support : ∀ n : ℤ, -2 * (m : ℤ) < n → η.coeff n = 0 := by
      clear hneg
      induction hspan using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact product_support F m a
      | zero => simp
      | add x y _ _ hx hy =>
        intro n hn
        rw [HahnSeries.coeff_add, hx _ hn, hy _ hn, add_zero]
      | smul a x _ hx =>
        intro n hn
        exact mul_support F a.val x 0 (-2 * (m : ℤ)) (functions_support F a) hx n (by omega)
    ext n
    by_cases hn : n < 0
    · exact hneg n hn
    · exact support n (by omega)
  · rintro rfl
    exact ⟨fun _ _ => rfl, Submodule.zero_mem _⟩

/-- At every real bound the holomorphic test on this chart has an empty family
of admissible archimedean inputs. -/
theorem formsLe (m : ℕ) (hm : 0 < m) (h : ℝ) :
    MilnorWood.FormsLe m (functions ℚ) h := by
  intro η _ hη
  let v := InfinitePlace.mk (algebraMap ℚ ℂ)
  have hz := (isPluriform_iff_zero ℚ m hm (η v)).mp (hη v).1
  exact False.elim ((hη v).2.1 (by rw [hz]; rfl))

end InfinityChart

/-! ## A four-marked projective line and the native expansion-wise implication -/

namespace MarkedLine

open SharpMordellP1

variable {F : Type} [Field F]

private theorem eval_coordinate (j : (curve F).field →ₐ[F] F⸨X⸩) (p : Polynomial F) :
    Polynomial.aeval (j (variableFn F 0)) p = j (inField F 0 p) := by
  rw [Polynomial.aeval_algHom_apply, ← inField_aeval]
  rfl

/-- Every element regular off infinity is polynomial in the affine coordinate.
A fraction outside the integral closure fails at a valuation ring containing that coordinate. -/
theorem regularOff_le_polynomials (j : (curve F).field →ₐ[F] F⸨X⸩)
    (hj : SmoothCurve.IsExpansion (point F 1 0) j) :
    MilnorWood.regularOff j ≤ (Polynomial.aeval (R := F) (j (variableFn F 0))).range := by
  let K := (curve F).field
  let : Algebra (Polynomial F) K := (inField F 0).toAlgebra
  have : IsFractionRing (Polynomial F) K := field_fractions F 0
  let B := integralClosure (Polynomial F) K
  apply Algebra.adjoin_le
  rintro _ ⟨x, hx, rfl⟩
  have integral : IsIntegral (Polynomial F) x := by
    by_contra hn
    obtain ⟨V, hB, hv⟩ := B.toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (show x ∉ B.toSubring from hn)
    apply hv
    apply hx V
    · intro a
      rw [← show inField F 0 (Polynomial.C a) = algebraMap F K a from
        RingHom.congr_fun (inField_constants F 0) a]
      exact hB (B.algebraMap_mem (Polynomial.C a))
    · exact ⟨variableFn F 0, hB (B.algebraMap_mem Polynomial.X),
        lt_of_not_ge (fun h => variable_pole F ((hj.2 _).mp h))⟩
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  exact ⟨p, (eval_coordinate j p).trans (congrArg j hp)⟩

/-- All admissible expansions give the same sign test on the order of an inverse,
because they have the same local ring at the distinguished point. -/
private theorem polynomial_order (j : (curve F).field →ₐ[F] F⸨X⸩)
    (hj : SmoothCurve.IsExpansion (point F 1 0) j) (p : Polynomial F) :
    (Polynomial.aeval (j (variableFn F 0)) p).order ≤ 0 := by
  let f := inField F 0 p
  rw [eval_coordinate]
  change (j f).order ≤ 0
  by_cases hf : f = 0
  · simp [hf]
  have hs : (expansion F f).order ≤ 0 := by
    apply RemainingDiscForms.line_order_le
    exact ⟨p, (expansion_affine_pol F p).symm⟩
  have invreg : f⁻¹ ∈ SmoothCurve.localRing (point F 1 0).centre := by
    apply ((expansion_isExpansion F).2 _).mp
    rw [map_inv₀, RemainingDiscForms.ord_inv ((map_ne_zero _).mpr hf)]
    omega
  have ho := (hj.2 _).mpr invreg
  rw [map_inv₀, RemainingDiscForms.ord_inv ((map_ne_zero _).mpr hf)] at ho
  omega

private theorem span_factors {z : F⸨X⸩} {A : Subalgebra F F⸨X⸩}
    (inc : A ≤ (Polynomial.aeval (R := F) z).range) {m : ℕ} {η : F⸨X⸩}
    (h : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).val)) :
    ∃ p : Polynomial F, η = Polynomial.aeval z p * (LaurentSeries.derivative F z) ^ m := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    choose p hp using fun i => inc (a i).property
    have hd (i : Fin m) : LaurentSeries.derivative F (a i).val =
        Polynomial.aeval z (p i).derivative * LaurentSeries.derivative F z := by
      rw [← hp i]
      exact (seriesDerivation F).map_aeval (p i) z
    refine ⟨∏ i, (p i).derivative, ?_⟩
    simp [hd, Finset.prod_mul_distrib]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by rw [map_add, add_mul]⟩
  | smul a x _ hx =>
    obtain ⟨p, hp⟩ := inc a.property
    obtain ⟨q, rfl⟩ := hx
    refine ⟨p * q, ?_⟩
    change a.val * _ = _
    rw [← hp, map_mul, mul_assoc]
    rfl

/-- Vanishing holds for every archive expansion centered at infinity. -/
theorem isPluriform_zero (j : (curve ℚ).field →ₐ[ℚ] ℚ⸨X⸩)
    (hj : SmoothCurve.IsExpansion (point ℚ 1 0) j) (m : ℕ) (hm : 0 < m) (η : ℚ⸨X⸩)
    (h : MilnorWood.IsPluriform m (MilnorWood.regularOff j) η) : η = 0 := by
  let z := j (variableFn ℚ 0)
  have hz : z.order < 0 := lt_of_not_ge (fun h => variable_pole ℚ ((hj.2 _).mp h))
  have hz0 : z ≠ 0 := fun he => by rw [he, HahnSeries.order_zero] at hz; omega
  have leading : (LaurentSeries.derivative ℚ z).coeff (z.order - 1) ≠ 0 := by
    rw [RemainingDiscForms.D_coeff, sub_add_cancel]
    have hn : ((z.order - 1 : ℤ) : ℚ) + 1 ≠ 0 := by exact_mod_cast (by omega : z.order - 1 + 1 ≠ 0)
    exact mul_ne_zero hn (HahnSeries.coeff_order_eq_zero.not.mpr hz0)
  have hd := HahnSeries.order_le_of_coeff_ne_zero leading
  have hd0 := HahnSeries.ne_zero_of_coeff_ne_zero leading
  obtain ⟨p, e⟩ := span_factors (regularOff_le_polynomials j hj) h.2
  change η = Polynomial.aeval z p * (LaurentSeries.derivative ℚ z) ^ m at e
  by_contra hη
  have hp : Polynomial.aeval z p ≠ 0 := fun hp => hη (by rw [e, hp, zero_mul])
  have ho := polynomial_order j hj p
  change (Polynomial.aeval z p).order ≤ 0 at ho
  have negative : η.order < 0 := by
    rw [e, HahnSeries.order_mul hp (pow_ne_zero _ hd0), HahnSeries.order_pow, nsmul_eq_mul]
    have := mul_neg_of_pos_of_neg (show 0 < (m : ℤ) by exact_mod_cast hm)
      (show (LaurentSeries.derivative ℚ z).order < 0 by omega)
    omega
  exact hη (HahnSeries.coeff_order_eq_zero.mp (h.1 _ negative))

theorem formsLe_expansion (j : (curve ℚ).field →ₐ[ℚ] ℚ⸨X⸩)
    (hj : SmoothCurve.IsExpansion (point ℚ 1 0) j) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    MilnorWood.FormsLe m (MilnorWood.regularOff j) h := by
  intro η _ hη
  let v := InfinitePlace.mk (algebraMap ℚ ℂ)
  have hz := isPluriform_zero j hj m hm (η v) (hη v).1
  exact False.elim ((hη v).2.1 (by rw [hz]; rfl))

/-- The distinguished point is infinity and the three finite marks are 0, 1, 9.
All expansions satisfy every positive-degree holomorphic bound. -/
theorem four_marked_line :
    ∃ P : SmoothCurve.Pair ℚ,
      (∃ j : P.C.field →ₐ[ℚ] ℚ⸨X⸩, SmoothCurve.IsExpansion P.x j) ∧
      (∀ j : P.C.field →ₐ[ℚ] ℚ⸨X⸩, SmoothCurve.IsExpansion P.x j →
        ∀ m : ℕ, 0 < m → ∀ h : ℝ, MilnorWood.FormsLe m (MilnorWood.regularOff j) h) ∧
      (∀ h : ℝ, P.DiscLe h ↔ Real.log 9 ≤ h) := by
  exact ⟨triplePair 1 9, ⟨expansion ℚ, expansion_isExpansion ℚ⟩, formsLe_expansion,
    triple_discLe_iff (a := 1) (b := 8) (c := 9) (by decide) (by decide) (by decide) (by decide)⟩

/-- Refute the uniform implication with the native arguments of both archive predicates. -/
theorem holomorphic_forms_do_not_imply_disc :
    ¬ ∀ P : SmoothCurve.Pair ℚ,
      (∀ j : P.C.field →ₐ[ℚ] ℚ⸨X⸩, SmoothCurve.IsExpansion P.x j →
        ∀ m : ℕ, 0 < m → MilnorWood.FormsLe m (MilnorWood.regularOff j) 0) → P.DiscLe 0 := by
  obtain ⟨P, _, forms, disc⟩ := four_marked_line
  intro h
  exact (not_le_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 9)))
    ((disc 0).mp (h P fun j hj m hm => forms j hj m hm 0))


end MarkedLine

end Wave16.LaneA
