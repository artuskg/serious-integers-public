import Mathlib
import BogomolovMiyaokaYau
import SharpMordellConjecture
import EffectiveMordell
import EffectiveMordellSharp
import SzpiroConjectureSharp
import HeightConjecture
import BombieriLangHeights

set_option autoImplicit false
noncomputable section

namespace Wave10BMY

open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open AlgebraicGeometry CategoryTheory Module NumberField IsDedekindDomain MeasureTheory
open scoped ENNReal NNReal TensorProduct

section Bounds

theorem epsilon_admissible_iff (ε : ℝ) :
    (∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ ε) ↔ 0 < ε := by
  constructor
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le (by positivity) hn
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    exact ⟨n, (div_le_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ h).mp hn
      nlinarith)⟩

theorem bounds_mono_constant {g d : ℕ} {ε A B : ℝ}
    (h : BoundsWith g d ε A) (hAB : A ≤ B) : BoundsWith g d ε B := by
  intro F E _ _ _ _ _ C D p X f i m deg gen stable n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N
    fr₁ fr₂ eκ eδ eΔ eN
  obtain ⟨hf, h₁, h₂, h₃, h₄⟩ := h F E C D p X f i m deg gen stable n₁ n₂ ξ₁ ξ₂ s₁ s₂
    t₁ t₂ κ δ Δ N fr₁ fr₂ eκ eδ eΔ eN
  exact ⟨hf, h₁.trans (add_le_add_right hAB _), h₂.trans (add_le_add_right hAB _),
    h₃.trans (add_le_add_right hAB _), h₄.trans (add_le_add_right hAB _)⟩

/-- Even at one fixed argument the existentially supplied computable witnesses are unbounded. -/
theorem unbounded_witness_at (h : ComputableBounds) (x : ℕ × ℕ × ℕ) (B : ℕ) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ B < A x ∧
      ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / ((n : ℝ) + 1) ≤ ε → BoundsWith g d ε (A (g, d, n)) := by
  obtain ⟨A, hc, hb⟩ := h
  refine ⟨fun y => A y + (B + 1), Primrec.nat_add.to_comp.comp hc (Computable.const _), by dsimp; omega, ?_⟩
  intro g d n ε hg he
  exact bounds_mono_constant (hb g d n ε hg he) (by exact_mod_cast Nat.le_add_right _ _)

theorem rational_genus_two_bounds (h : BogomolovMiyaokaYau.Statement) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ, BoundsWith 2 1 ε A := by
  obtain ⟨A, _, hA⟩ := h.1
  obtain ⟨n, hn⟩ := (epsilon_admissible_iff ε).2 he
  exact ⟨_, hA 2 1 n ε (by decide) hn⟩

/-- A scalar family of bounds at every positive slope can have no uniform endpoint bound. -/
theorem epsilon_endpoint_obstruction :
    (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ x : ℝ, x ≤ ε * x ^ 2 + A) ∧
    ¬ ∃ A : ℝ, ∀ x : ℝ, x ≤ 0 * x ^ 2 + A := by
  constructor
  · intro ε he
    refine ⟨1 / (4 * ε), fun x => ?_⟩
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * ε * x - 1)]
  · rintro ⟨A, h⟩
    have := h (A + 1)
    linarith

theorem degree_zero_bounds (g : ℕ) (ε A : ℝ) : BoundsWith g 0 ε A := by
  intro F E _ _ _ _ _ C D p X f i hp hd
  exact False.elim ((Nat.not_lt_of_ge hd) (finrank_pos (R := ℚ) (M := F)))

theorem rho_minimum {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    IsLeast ((fun u : ℝ => 3 * s * u ^ 2 + 2 * (g - 1) * (1 - u)) '' Set.Icc 0 1)
      (rho g s) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold rho
  split_ifs with h
  · refine ⟨⟨1, ⟨by norm_num, le_rfl⟩, by ring⟩, ?_⟩
    rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
    have hmul := mul_nonneg (sub_nonneg.mpr hu') (show
        0 ≤ 2 * ((g : ℝ) - 1) - 3 * s * (u + 1) by nlinarith [mul_nonneg hs (sub_nonneg.mpr hu')])
    nlinarith
  · have hpos : 0 < 3 * s := by linarith
    let u := ((g : ℝ) - 1) / (3 * s)
    have hu : u * (3 * s) = (g : ℝ) - 1 := div_mul_cancel₀ _ hpos.ne'
    refine ⟨⟨u, ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩, ?_⟩
    · dsimp [u]
      field_simp
      ring
    · rintro _ ⟨v, _, rfl⟩
      have hsq := sq_nonneg (3 * s * v - ((g : ℝ) - 1))
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
      nlinarith

theorem one_node_threshold (m : ℕ) (hm : 0 < m) :
    (m : ℝ) ≤ 5 * rho 2 (1 / m) ↔ m ≤ 3 := by
  by_cases h : m ≤ 3
  · interval_cases m <;> norm_num [rho]
  · have hm' : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    have hp : (0 : ℝ) < m := by linarith
    have he : 3 * (1 / (m : ℝ)) ≤ (2 : ℝ) - 1 := by
      rw [mul_one_div, div_le_iff₀ hp]
      linarith
    rw [rho, ite_eq_left (show 3 * (1 / (m : ℝ)) ≤ (↑(2 : ℕ) : ℝ) - 1 from he)]
    simp only [h, iff_false, not_le]
    rw [mul_one_div, mul_div_assoc', div_lt_iff₀ hp]
    nlinarith [sq_nonneg ((m : ℝ) - 4)]

theorem rho_two_comparison (s : ℝ) : 5 / 3 ≤ rho 2 s ↔ 1 ≤ s := by
  unfold rho
  split_ifs with h
  · norm_num at h ⊢
    constructor <;> intro _ <;> linarith
  · norm_num at h
    have hs : 0 < 3 * s := by linarith
    change 5 / 3 ≤ 2 * 2 - 2 - ((2 : ℝ) - 1)^2 / (3 * s) ↔ _
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hs]
    constructor <;> intro _ <;> linarith

/-- A unit reciprocal sum on one model gives the upper bound. Equality tests every other model. -/
theorem tau_unit_model_iff {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) (hg : C.genus = 2) {X : Scheme.{0}}
    {f : X ⟶ Spec (.of (Local l))} {i : C.X ⟶ X} (hm : IsModel C f i)
    (hu : (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ)) = 1) :
    tau C l = 5 / 3 ↔ ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (Local l))) (j : C.X ⟶ Y),
      IsModel C g j → 1 ≤ ∑ᶠ q : Node g (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ) := by
  unfold tau
  rw [hg]
  set S : Set ℝ := insert _ _
  have member (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (Local l))) (j : C.X ⟶ Y)
      (hj : IsModel C g j) :
      rho 2 (∑ᶠ q : Node g (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ)) ∈ S :=
    Set.mem_insert_of_mem _ ⟨Y, g, j, hj, rfl⟩
  have hat : (5 / 3 : ℝ) ∈ S := by
    have := member X f i hm
    rw [hu] at this
    convert this using 1
    norm_num [rho]
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r (rfl | ⟨Y, g, j, hj, rfl⟩)
    · norm_num
    · have hnon := finsum_nonneg (fun q : Node g (IsLocalRing.maximalIdeal _) =>
          (show (0 : ℝ) ≤ 1 / q.1.2 by positivity))
      obtain ⟨⟨u, ⟨hu₀, hu₁⟩, he⟩, _⟩ := rho_minimum (g := 2) (by decide) hnon
      rw [← he]
      dsimp
      positivity
  constructor
  · intro h Y g j hj
    exact (rho_two_comparison _).1 (h ▸ csInf_le hb (member Y g j hj))
  · intro h
    apply le_antisymm (csInf_le hb hat)
    apply le_csInf ⟨_, hat⟩
    rintro r (rfl | ⟨Y, g, j, hj, rfl⟩)
    · norm_num
    · exact (rho_two_comparison _).2 (h Y g j hj)

end Bounds

section Lattice

/-- The top wedge is the determinant line even over an integral base ring. -/
private def detLine {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (b : Basis (Fin n) R M) : ⋀[R]^n M ≃ₗ[R] R := by
  let e := exteriorPower.alternatingMapLinearEquiv b.det
  let w := exteriorPower.ιMulti R n (b : Fin n → M)
  let j : R →ₗ[R] ⋀[R]^n M := LinearMap.toSpanSingleton R _ w
  refine LinearEquiv.ofLinearMap e j ?_ ?_
  · ext
    simp [e, j, w, Basis.det_self]
  · apply exteriorPower.linearMap_ext
    apply b.ext_alternating
    intro v hv
    let σ := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    change (e (exteriorPower.ιMulti R n (b ∘ σ))) • w = exteriorPower.ιMulti R n (b ∘ σ)
    simp [e, w, AlternatingMap.map_perm, Basis.det_self]

/-- Works for singular integral frames as well, with the archive's infinite-cardinality convention. -/
theorem wedgeIndex_int {M : Type} [AddCommGroup M] [Module ℤ M] {n : ℕ}
    (b : Basis (Fin n) ℤ M) (ξ : Fin n → M) : wedgeIndex ℤ ξ = (b.det ξ).natAbs := by
  let e := detLine b
  have hmap : Submodule.map e.toLinearMap (Submodule.span ℤ {exteriorPower.ιMulti ℤ n ξ}) =
      Ideal.span {b.det ξ} := by
    rw [Submodule.map_span, Set.image_singleton]
    change Submodule.span ℤ {exteriorPower.alternatingMapLinearEquiv b.det (exteriorPower.ιMulti ℤ n ξ)} = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  unfold wedgeIndex
  rw [Nat.card_congr (Submodule.Quotient.equiv _ _ e hmap).toEquiv,
    Nat.card_congr (Int.quotientSpanEquivZMod (b.det ξ)).toEquiv, Nat.card_zmod]

theorem wedgeIndex_ringOfIntegers {E M : Type} [Field E] [NumberField E] [AddCommGroup M]
    [Module (𝓞 E) M] {n : ℕ} (b : Basis (Fin n) (𝓞 E) M) (ξ : Fin n → M) :
    wedgeIndex (𝓞 E) ξ = Ideal.absNorm (Ideal.span {b.det ξ}) := by
  let e := detLine b
  apply Nat.card_congr (Submodule.Quotient.equiv _ _ e ?_).toEquiv
  rw [Submodule.map_span, Set.image_singleton]
  change Submodule.span (𝓞 E) {exteriorPower.alternatingMapLinearEquiv b.det
    (exteriorPower.ιMulti (𝓞 E) n ξ)} = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

theorem diagonal_frame_index (d : Fin 2 → ℤ) :
    wedgeIndex ℤ (fun i => d i • Pi.basisFun ℤ (Fin 2) i) = (d 0 * d 1).natAbs := by
  rw [wedgeIndex_int (Pi.basisFun ℤ (Fin 2)), AlternatingMap.map_smul_univ]
  rw [Basis.det_self, smul_eq_mul, mul_one, Fin.prod_univ_two]

theorem index_49_7 (V : ℝ) (hV : 0 < V) :
    wedgeIndex ℤ (fun i => (![49, 1] : Fin 2 → ℤ) i • Pi.basisFun ℤ (Fin 2) i) = 49 ∧
    wedgeIndex ℤ (fun i => (![7, 1] : Fin 2 → ℤ) i • Pi.basisFun ℤ (Fin 2) i) = 7 ∧
    Real.log 49 + Real.log V = Real.log (7 * V) + Real.log 7 := by
  refine ⟨by rw [diagonal_frame_index]; decide, by rw [diagonal_frame_index]; decide, ?_⟩
  rw [show (49 : ℝ) = 7 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) hV.ne']
  ring

/-- A fixed determinant does not bound a single evaluation on the unit ball. -/
theorem unbounded_unit_evaluation (H : ℝ) :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      D.PosDef ∧ D.det = 1 ∧ dotProduct v (D.mulVec v) = 1 ∧ H < v 0 := by
  let T := |H| + 1
  have ht : 0 < T := by dsimp [T]; positivity
  let d : Fin 2 → ℝ := ![(T ^ 2)⁻¹, T ^ 2]
  refine ⟨Matrix.diagonal d, ![T, 0], Matrix.PosDef.diagonal ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [d, ht]
  · simp [Matrix.det_diagonal, Fin.prod_univ_two, d, ht.ne']
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal, d]
    field_simp
  · change H < |H| + 1
    linarith [le_abs_self H]

end Lattice

section Metric

variable {F : Type} [Field F] (C : SmoothCurve F) (σ : F →+* ℂ)

theorem integral_volume (a : ℝ≥0) (m : ℕ) {n : ℕ} (s : Fin n → C.field)
    (t : C.field) (c : Fin n → ℂ) :
    integral C a σ m s t c = (a : ℝ≥0∞) * integral C 1 σ m s t c := by
  unfold Parshin.SchemeSetting.integral
  rw [one_smul, lintegral_smul_measure]
  rfl

/-- This identity follows directly from the double infimum over determinant-one matrices. -/
theorem wedgeNorm_volume (a : ℝ≥0) (ha : 0 < a) (m : ℕ) {n : ℕ}
    (s : Fin n → C.field) (t : C.field) :
    wedgeNorm C a σ m s t = (((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) ^ n) * wedgeNorm C 1 σ m s t := by
  have hpos : (0 : ℝ≥0∞) < a := by exact_mod_cast ha
  have hn : ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) ^ n ≠ 0 := by positivity
  have hfin : ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) ^ n ≠ ⊤ := by finiteness
  unfold wedgeNorm
  rw [ENNReal.mul_iInf_of_ne hn hfin]
  apply iInf_congr
  intro γ
  rw [ENNReal.mul_iInf_of_ne hn hfin]
  apply iInf_congr
  intro _
  simp only [integral_volume C σ a, ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ (m : ℝ) / 2 by positivity),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Metric

section AnalyticBounds

theorem determinant_row_bound {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin n → ℝ) (hB : ∀ i j, ‖γ i j‖ ≤ B i) :
    ‖γ.det‖ ≤ n.factorial * ∏ i, B i := by
  classical
  rw [Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ∏ i, B i := by
      apply Finset.sum_le_sum
      intro π _
      have hnorm (z : ℂ) : ‖Equiv.Perm.sign π • z‖ = ‖z‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, Units.smul_def]
      rw [hnorm, norm_prod, ← Equiv.prod_comp π B]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hB (π i) i)
    _ = _ := by simp [Fintype.card_perm]

theorem quadratic_wedge_floor (C : SmoothCurve ℚ) (s : Fin 3 → C.field) (t : C.field)
    (hrow : ∀ (c : Fin 3 → ℂ) j,
      ‖c j‖ ≤ (7 / 2 : ℝ) * (integral C 2 (algebraMap ℚ ℂ) 2 s t c).toReal) :
    ENNReal.ofReal (4 / 1029) ≤ wedgeNorm C 2 (algebraMap ℚ ℂ) 2 s t := by
  apply le_iInf
  intro γ
  apply le_iInf
  intro hγ
  simp only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  apply (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
  let I := fun i => (integral C 2 (algebraMap ℚ ℂ) 2 s t (γ i)).toReal
  have hdet := determinant_row_bound γ (fun i => 7 / 2 * I i) (fun i j => hrow (γ i) j)
  rw [hγ, norm_one, Finset.prod_mul_distrib] at hdet
  norm_num [Nat.factorial] at hdet
  rw [ENNReal.toReal_prod]
  linarith

end AnalyticBounds

section RationalMetric

variable (C : SmoothCurve ℚ) {X : Scheme.{0}} {f : X ⟶ Spec (.of (𝓞 ℚ))} {i : C.X ⟶ X}

theorem rational_detDegree (a : ℝ≥0) {m n : ℕ} (ξ : Fin n → GlobalSections C f i m)
    (s : Fin n → C.field) (t : C.field) :
    detDegree C a ξ s t = Real.log (wedgeIndex (𝓞 ℚ) ξ) -
      Real.log (wedgeNorm C a (algebraMap ℚ ℂ) m s t).toReal := by
  unfold detDegree
  rw [Fintype.sum_subsingleton _ (algebraMap ℚ ℂ)]

/-- Both weights are computed from the literal integral. Only the unit-volume norms need
    positivity and finiteness. Frame identities and the statement are unnecessary here. -/
theorem genus_two_volume_shift (a : ℝ≥0) (ha : 0 < a)
    (ξ₁ : Fin 2 → GlobalSections C f i 1) (ξ₂ : Fin 3 → GlobalSections C f i 2)
    (s₁ : Fin 2 → C.field) (s₂ : Fin 3 → C.field) (t₁ t₂ : C.field)
    (hw₁ : 0 < (wedgeNorm C 1 (algebraMap ℚ ℂ) 1 s₁ t₁).toReal)
    (hw₂ : 0 < (wedgeNorm C 1 (algebraMap ℚ ℂ) 2 s₂ t₂).toReal) :
    detDegree C a ξ₂ s₂ t₂ - detDegree C a ξ₁ s₁ t₁ =
      detDegree C 1 ξ₂ s₂ t₂ - detDegree C 1 ξ₁ s₁ t₁ - 2 * Real.log a := by
  have hR : (0 : ℝ) < a := ha
  simp only [rational_detDegree, wedgeNorm_volume C (algebraMap ℚ ℂ) a ha,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]
  rw [Real.log_mul (by positivity) hw₂.ne', Real.log_mul (by positivity) hw₁.ne',
    Real.log_pow, Real.log_pow, Real.log_rpow hR, Real.log_rpow hR]
  push_cast
  ring

theorem rational_reframing (h : DegreeIdentities) (hm : IsModel C f i) {m n : ℕ}
    (hmpos : 0 < m) (b : Basis (Fin n) (𝓞 ℚ) (GlobalSections C f i m))
    {ξ : Fin n → GlobalSections C f i m} {s s' : Fin n → C.field} {t t' : C.field}
    (hb : IsFrame C f i m b s t) (hf : IsFrame C f i m ξ s' t') {q : ℕ}
    (hq : b.det ξ = (q : 𝓞 ℚ)) :
    (wedgeNorm C 1 (algebraMap ℚ ℂ) m s' t').toReal =
      q * (wedgeNorm C 1 (algebraMap ℚ ℂ) m s t).toReal := by
  let σ := algebraMap ℚ ℂ
  have frame := (h ℚ C X f i m hm hmpos).2 n
  have hb' := frame b s t 1 hb (by norm_num)
  have hf' := frame ξ s' t' 1 hf (by norm_num)
  have hD := hb'.2.2.2.2 ξ s' t' hf
  have hI : wedgeIndex (𝓞 ℚ) ξ = q := by
    rw [wedgeIndex_ringOfIntegers b, hq, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
    simp
  have hIb : wedgeIndex (𝓞 ℚ) (b : Fin n → _) = 1 := by
    rw [wedgeIndex_ringOfIntegers b, Basis.det_self]
    simp
  have hwb := ENNReal.toReal_pos (hb'.2.2.1 σ).1.ne' (hb'.2.2.1 σ).2.1.ne
  have hwf := ENNReal.toReal_pos (hf'.2.2.1 σ).1.ne' (hf'.2.2.1 σ).2.1.ne
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (hI ▸ hf'.1)
  simp [rational_detDegree, hIb, hI] at hD
  apply Real.log_injOn_pos hwf (mul_pos hq' hwb)
  rw [Real.log_mul hq'.ne' hwb.ne']
  linarith

/-- The remaining analytic inputs for 277 are row estimates. The signed degree, both
    determinant bounds and the final numerical constant are computed here. -/
theorem kappa_from_row_estimates
    (ξ₁ : Fin 2 → GlobalSections C f i 1) (ξ₂ : Fin 3 → GlobalSections C f i 2)
    (s₁ : Fin 2 → C.field) (s₂ : Fin 3 → C.field) (t₁ t₂ : C.field)
    (hI₁ : wedgeIndex (𝓞 ℚ) ξ₁ = 1) (hI₂ : wedgeIndex (𝓞 ℚ) ξ₂ = 1)
    (hupper : (∏ k, integral C 2 (algebraMap ℚ ℂ) 1 s₁ t₁ ((1 : Matrix (Fin 2) (Fin 2) ℂ) k)
      ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal (10^96))
    (hrow : ∀ (c : Fin 3 → ℂ) j,
      ‖c j‖ ≤ (7 / 2 : ℝ) * (integral C 2 (algebraMap ℚ ℂ) 2 s₂ t₂ c).toReal) :
    detDegree C 2 ξ₂ s₂ t₂ - detDegree C 2 ξ₁ s₁ t₁ < 891 := by
  let w₁ := wedgeNorm C 2 (algebraMap ℚ ℂ) 1 s₁ t₁
  let w₂ := wedgeNorm C 2 (algebraMap ℚ ℂ) 2 s₂ t₂
  let id₃ : Matrix (Fin 3) (Fin 3) ℂ := 1
  have hfinite : w₂ ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (iInf_le_of_le id₃ (iInf_le _ (Matrix.det_one (n := Fin 3) (R := ℂ))))
    apply ENNReal.prod_ne_top
    intro k _
    simp only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    intro ht
    have hb := hrow (id₃ k) k
    rw [ht, ENNReal.toReal_top, mul_zero] at hb
    norm_num [id₃] at hb
  have hu : w₁ ≤ ENNReal.ofReal (10^96) :=
    iInf_le_of_le 1 (iInf_le_of_le (Matrix.det_one (n := Fin 2) (R := ℂ)) (by simpa using hupper))
  have hu' : w₁.toReal ≤ (10 : ℝ)^96 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  have hl : (4 / 1029 : ℝ) ≤ w₂.toReal := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 1029)] using
      ENNReal.toReal_mono hfinite (quadratic_wedge_floor C s₂ t₂ hrow)
  have hlog₁ : Real.log w₁.toReal ≤ 96 * Real.log 10 := by
    rcases w₁.toReal_nonneg.eq_or_lt with hz | hp
    · rw [← hz, Real.log_zero]
      positivity
    · simpa [Real.log_pow] using Real.log_le_log hp hu'
  have hlog₂ : -(3 * Real.log 10) < Real.log w₂.toReal := by
    have hp : ((10 : ℝ)^3)⁻¹ < w₂.toReal := lt_of_lt_of_le (by norm_num) hl
    simpa [Real.log_inv, Real.log_pow] using Real.log_lt_log (by positivity) hp
  have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  simp only [rational_detDegree, hI₁, hI₂, Nat.cast_one, Real.log_one, zero_sub]
  change -Real.log w₂.toReal - -Real.log w₁.toReal < 891
  linarith

/-- The four pointwise conclusions at epsilon one and constant 1000, driven by
    the actual metric and node sum. No universal constant or bounds package is assumed. -/
theorem pointwise_277_of_metric
    (ξ₁ : Fin 2 → GlobalSections C f i 1) (ξ₂ : Fin 3 → GlobalSections C f i 2)
    (s₁ : Fin 2 → C.field) (s₂ : Fin 3 → C.field) (t₁ t₂ : C.field)
    (hκ : detDegree C 2 ξ₂ s₂ t₂ - detDegree C 2 ξ₁ s₁ t₁ < 891)
    (hδ : nodeSum f = Real.log 277) :
    let κ := detDegree C 2 ξ₂ s₂ t₂ - detDegree C 2 ξ₁ s₁ t₁
    κ ≤ 4 * Real.log 277 + 1000 ∧ nodeSum f ≤ 11 * Real.log 277 + 1000 ∧
    κ ≤ 8 / 3 * Real.log 277 + 1000 ∧ nodeSum f ≤ 28 / 3 * Real.log 277 + 1000 := by
  dsimp only
  rw [hδ]
  have hL := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 277)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end RationalMetric

section Curves

def sharpCurve {F : Type} [Field F] (C : SmoothCurve F) : SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }

def effectiveCurve {F : Type} [Field F] (C : SmoothCurve F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }

theorem common_genus {F : Type} [Field F] (C : SmoothCurve F) :
    (sharpCurve C).genus = C.genus ∧ (effectiveCurve C).genus = C.genus := ⟨rfl, rfl⟩

theorem globalModel_curve_witnesses (h : GlobalModel) :
    (∃ C : SharpMordellConjecture.Arithmetic.SmoothCurve ℚ, 2 ≤ C.genus) ∧
    (∃ C : EffectiveMordell.Arithmetic.SmoothCurve ℚ, 2 ≤ C.genus) := by
  obtain ⟨C, _, _, _, hg, _⟩ := h
  exact ⟨⟨sharpCurve C, hg⟩, ⟨effectiveCurve C, hg⟩⟩

theorem self_base_change {F : Type} [Field F] (C : SmoothCurve F) :
    SmoothCurve.IsBaseChange (C' := C) (C := C) (𝟙 C.X) := by
  unfold SmoothCurve.IsBaseChange
  change IsPullback (𝟙 _) C.hom C.hom (Spec.map (𝟙 _))
  rw [Spec.map_id]
  exact IsPullback.of_id_fst

theorem exists_transcendental_coordinate {F : Type} [Field F] [CharZero F] (C : SmoothCurve F)
    (hg : 0 < C.genus) : ∃ t : C.field, Transcendental F t := by
  by_contra! he
  have : Algebra.IsAlgebraic F C.field := ⟨fun t => Classical.not_not.mp (he t)⟩
  have := Algebra.FormallyUnramified.of_isSeparable F C.field
  have hz : C.genus = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- The full statement supplies a genuine simultaneous pair of positive-rank frames
    on its rational witness, at the same transcendental coordinate. -/
theorem statement_has_frames (h : BogomolovMiyaokaYau.Statement) :
    ∃ (C : SmoothCurve ℚ) (X : Scheme.{0}) (f : X ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ X),
      2 ≤ C.genus ∧ IsStable C f i ∧ ∃ (t : C.field) (n₁ n₂ : ℕ)
        (ξ₁ : Fin n₁ → GlobalSections C f i 1) (ξ₂ : Fin n₂ → GlobalSections C f i 2)
        (s₁ : Fin n₁ → C.field) (s₂ : Fin n₂ → C.field),
        IsFrame C f i 1 ξ₁ s₁ t ∧ IsFrame C f i 2 ξ₂ s₂ t ∧
        n₁ = C.genus ∧ n₂ = 3 * (C.genus - 1) := by
  obtain ⟨C, X, f, i, hg, hs⟩ := h.2.2.2.2.2.2
  obtain ⟨t, ht⟩ := exists_transcendental_coordinate C (by omega)
  obtain ⟨n₁, ξ₁, s₁, h₁⟩ := ((h.2.2.1 ℚ C X f i 1 hs.1 (by decide)).1 t ht)
  obtain ⟨n₂, ξ₂, s₂, h₂⟩ := ((h.2.2.1 ℚ C X f i 2 hs.1 (by decide)).1 t ht)
  obtain ⟨r₁, r₂⟩ := h.2.2.2.2.1 ℚ ℚ C C _ X f i (self_base_change C) hs.1 hg
  exact ⟨C, X, f, i, hg, hs, t, n₁, n₂, ξ₁, ξ₂, s₁, s₂, h₁, h₂,
    h₁.rank.symm.trans r₁, h₂.rank.symm.trans (r₂ 2 (by decide))⟩

private theorem smooth_stalk {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  apply Scheme.Hom.mem_smoothLocus.mp
  rw [f.smoothLocus_eq_top]
  trivial

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F))

theorem sharp_goodReduction_iff_smooth_model (h : FibreIdentities) :
    (sharpCurve C).HasGoodReduction (l.valuation F).valuationSubring ↔
      ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of (Local l))) (i : C.X ⟶ X), IsModel C f i ∧ Smooth f := by
  constructor
  · rintro ⟨X, f, i, hs, hp, hf⟩
    let : Smooth f := hs
    refine ⟨X, f, i, (h F (Local l) C X f i).2 ⟨hf, hp, inferInstance, ?_⟩, hs⟩
    intro k _ _ o y
    exact Or.inl (smooth_stalk (Limits.pullback.snd f o) y)
  · rintro ⟨X, f, i, hm, hs⟩
    exact ⟨X, f, i, hs, hm.proper, hm.fibre⟩

private theorem node_base {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R))
    (P : Ideal R) [P.IsPrime] (q : Node f P) :
    (f (q.1.1 (IsLocalRing.closedPoint _))).asIdeal = P := by
  have he := congrArg (fun z : Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ Spec (.of R) =>
    (z (IsLocalRing.closedPoint _)).asIdeal) q.2.1
  refine he.trans ?_
  change Ideal.comap (algebraMap R (AlgebraicClosure P.ResidueField)) _ = P
  rw [IsScalarTower.algebraMap_eq R P.ResidueField (AlgebraicClosure P.ResidueField), ← Ideal.comap_comap]
  simp only [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField)) (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField)).injective]
  exact P.ker_algebraMap_residueField

theorem nu_zero_of_sharp_good (h : BogomolovMiyaokaYau.Statement)
    (hg : (sharpCurve C).HasGoodReduction (l.valuation F).valuationSubring) : nu C l = 0 := by
  obtain ⟨X, f, i, hm, hs⟩ := (sharp_goodReduction_iff_smooth_model C l h.2.2.2.2.2.1).1 hg
  let : Smooth f := hs
  let P := IsLocalRing.maximalIdeal (Local l)
  have : IsEmpty (Node f P) := ⟨fun q => by
    let y := q.1.1 (IsLocalRing.closedPoint _)
    have hP : (f y).asIdeal = P := node_base f P q
    have H := ((h.2.2.2.1 F (Local l) C X f i hm).1 y).1
    rw [hP] at H
    exact H.mpr ⟨_, q.2.2⟩ (smooth_stalk f y)⟩
  apply le_antisymm _ bot_le
  unfold nu
  exact (iInf_le_of_le X (iInf_le_of_le f (iInf_le_of_le i (iInf_le_of_le hm
    ((ENat.card_eq_zero_iff_empty _).2 inferInstance).le))))

theorem bad_support_in_sharp_set (h : BogomolovMiyaokaYau.Statement)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hg : (sharpCurve C).IsGoodOutside S) :
    {v | nu C v ≠ 0} ⊆ (S : Set _) := by
  intro v hv
  by_contra hn
  exact hv (nu_zero_of_sharp_good C v h (hg v hn))

/-- I2 on a stable integral model, in terms of Sharp Mordell's given set of bad
    places. The constant is uniform in the field, curve, model and chosen set. -/
theorem sharp_goodOutside_node_bound (h : BogomolovMiyaokaYau.Statement) (g d : ℕ)
    (hg : 2 ≤ g) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℕ, ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (X : Scheme.{0})
      (f : X ⟶ Spec (.of (𝓞 F))) (i : C.X ⟶ X) (S : Finset (HeightOneSpectrum (𝓞 F))),
      finrank ℚ F ≤ d → C.genus = g → IsStable C f i → (sharpCurve C).IsGoodOutside S →
      nodeSum f ≤ (4 * (g : ℝ) + 2 + ε) * (Real.log |(discr F : ℝ)| +
        ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) + A := by
  classical
  obtain ⟨A, _, hb⟩ := h.1
  obtain ⟨n, hn⟩ := (epsilon_admissible_iff ε).2 he
  refine ⟨A (g,d,n), ?_⟩
  intro F _ _ C X f i S hd hgen hst hgood
  obtain ⟨t, ht⟩ := exists_transcendental_coordinate C (by omega)
  obtain ⟨n₁, ξ₁, s₁, hf₁⟩ := (h.2.2.1 F C X f i 1 hst.1 (by decide)).1 t ht
  obtain ⟨n₂, ξ₂, s₂, hf₂⟩ := (h.2.2.1 F C X f i 2 hst.1 (by decide)).1 t ht
  let N := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)
  have hi := (hb g d n ε hg hn F F C C (𝟙 _) X f i (self_base_change C) hd hgen hst
    n₁ n₂ ξ₁ ξ₂ s₁ s₂ t t _ (nodeSum f) _ N hf₁ hf₂ rfl (by simp) rfl (fun _ => rfl)).2.2.1
  have hs : (∑ᶠ v, ∑ᶠ _ : nu C v ≠ 0, N v) = ∑ v ∈ S, ∑ᶠ _ : nu C v ≠ 0, N v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    apply bad_support_in_sharp_set C h S hgood
    intro hz
    exact hv (by simp [hz])
  have hnS : (∑ v ∈ S, ∑ᶠ _ : nu C v ≠ 0, N v) ≤ ∑ v ∈ S, N v := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hz : nu C v = 0
    · simp only [hz, ne_eq, not_true_eq_false, finsum_false]
      apply Real.log_nonneg
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
    · simp [hz]
  rw [hs] at hi
  have hcoeff : (0 : ℝ) ≤ 4 * (g : ℝ) + 2 + ε := by positivity
  have hsum := mul_le_mul_of_nonneg_left (add_le_add_right hnS (Real.log |(discr F : ℝ)|)) hcoeff
  exact hi.trans (add_le_add_left hsum _)

theorem sharp_mass_from_frame (h : DegreeIdentities) {X : Scheme.{0}}
    {f : X ⟶ Spec (.of (𝓞 F))} {i : C.X ⟶ X} (hm : IsModel C f i) {m n : ℕ}
    (hmpos : 0 < m) {ξ : Fin n → GlobalSections C f i m} {s : Fin n → C.field} {t : C.field}
    (hf : IsFrame C f i m ξ s t) (σ : F →+* ℂ) (c : Fin n → F) :
    integral C 1 σ m s t (fun j => σ (c j)) = (sharpCurve C).mass σ m (∑ j, c j • s j) t := by
  change _ = C.mass σ m (∑ j, c j • s j) t
  simpa using ((h F C X f i m hm hmpos).2 n ξ s t 1 hf (by norm_num)).2.2.2.1 σ c

open SharpMordellConjecture.Arithmetic.MilnorWood in
open scoped LaurentSeries in
theorem formsLe_requires_unit_evaluation {m : ℕ} {A : Subalgebra ℚ ℚ⸨X⸩} {H : ℝ}
    (h : FormsLe m A H) (η : ℚ⸨X⸩) (hη : IsPluriform m A η) (hn : η.coeff 0 ≠ 0)
    (hu : HasUnitMass m A η (algebraMap ℚ ℂ))
    (θ : FinitePlace ℚ → ℚ⸨X⸩) (hθ : ∀ v, IsPluriform m A (θ v) ∧
      IsIntegralForm m A (θ v) v.1 ∧ (θ v).coeff 0 = 1) :
    Real.log (Rat.infinitePlace (η.coeff 0)) ≤ H := by
  have hb := h (fun _ => η) θ (fun _ => ⟨hη, hn, fun σ _ =>
    Subsingleton.elim (algebraMap ℚ ℂ) σ ▸ hu⟩)
    (fun v => ⟨(hθ v).1, by simp [(hθ v).2.2], (hθ v).2.1⟩)
    (by simp [fun v => (hθ v).2.2])
  rw [Fintype.sum_subsingleton _ Rat.infinitePlace] at hb
  simpa [fun v => (hθ v).2.2, Rat.isReal_infinitePlace.mult_eq_one] using hb

end Curves

section Curve277

def prime277 : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨277, by norm_num⟩

theorem norm_prime277 : Ideal.absNorm prime277.asIdeal = 277 := by
  change Ideal.absNorm ((Ideal.span {((277 : ℕ) : ℤ)}).map
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) = 277
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank]
  simp

/-- Literal specialization of all four archive bounds. The geometric inputs about the
    277 model are explicit. The constant is the same one as in BoundsWith. -/
theorem bounds_at_277 {ε A : ℝ} (h : BoundsWith 2 1 ε A) (C : SmoothCurve ℚ)
    {X : Scheme.{0}} {f : X ⟶ Spec (.of (𝓞 ℚ))} {i : C.X ⟶ X}
    (hg : C.genus = 2) (hst : IsStable C f i)
    {ξ₁ : Fin 2 → GlobalSections C f i 1} {ξ₂ : Fin 3 → GlobalSections C f i 2}
    {s₁ : Fin 2 → C.field} {s₂ : Fin 3 → C.field} {t₁ t₂ : C.field}
    (h₁ : IsFrame C f i 1 ξ₁ s₁ t₁) (h₂ : IsFrame C f i 2 ξ₂ s₂ t₂)
    (hν : nu C prime277 = 1) (hgood : ∀ v ≠ prime277, nu C v = 0)
    (hτ : tau C prime277 = 5 / 3) (hδ : nodeSum f = Real.log 277) :
    let κ := detDegree C 2 ξ₂ s₂ t₂ - detDegree C 2 ξ₁ s₁ t₁
    κ ≤ (1 + ε) * (2 * Real.log 277) + A ∧
    Real.log 277 ≤ (10 + ε) * Real.log 277 + A ∧
    κ ≤ (5 / 3 + ε) * Real.log 277 + A ∧
    Real.log 277 ≤ (25 / 3 + ε) * Real.log 277 + A := by
  classical
  let N := fun v : HeightOneSpectrum (𝓞 ℚ) => Real.log (Ideal.absNorm v.asIdeal)
  have hh := h ℚ ℚ C C (𝟙 _) X f i (self_base_change C) (by simp) hg hst 2 3 ξ₁ ξ₂ s₁ s₂ t₁ t₂
    _ (Real.log 277) 0 N h₁ h₂ rfl (by simp [hδ]) (by simp) (fun _ => rfl)
  have hs (w : HeightOneSpectrum (𝓞 ℚ) → ℝ) :
      (∑ᶠ v, ∑ᶠ _ : nu C v ≠ 0, w v) = w prime277 := by
    rw [finsum_eq_single _ prime277]
    · simp [hν]
    · intro v hv
      simp [hgood v hv]
  obtain ⟨_, a, b, c, d⟩ := hh
  rw [finsum_eq_single _ prime277 (fun v hv => by simp [hgood v hv])] at a
  rw [hs] at b c d
  norm_num [N, hν, hτ, norm_prime277] at a b c d ⊢
  exact ⟨a, b, c, d⟩

def chart277 {R : Type} [CommRing R] (x y : R) : R :=
  y ^ 2 + (x ^ 3 + x ^ 2 + x + 1) * y + x ^ 2 + x

theorem chart_overlap {K : Type} [Field K] (x y : K) (hx : x ≠ 0) :
    let u := x⁻¹
    let v := y / x ^ 3
    x ^ 6 * (v ^ 2 + (1 + u + u ^ 2 + u ^ 3) * v + u ^ 4 + u ^ 5) = chart277 x y := by
  dsimp [chart277]
  field_simp

open Polynomial in
def doubleCoverPolynomial {R : Type} [CommRing R] (h q : R) : R[X] := X ^ 2 + (C h * X + C q)

/-- Transition of the actual Kähler form du/(2v+h∞) on the two chart coordinates. -/
theorem chart_differential_transition {k K : Type} [Field k] [Field K] [Algebra k K]
    (x y : K) (hx : x ≠ 0) :
    (2*(y/x^3) + (1+x⁻¹+(x⁻¹)^2+(x⁻¹)^3))⁻¹ • KaehlerDifferential.D k K (x⁻¹) =
      (-x) • ((2*y+(x^3+x^2+x+1))⁻¹ • KaehlerDifferential.D k K x) := by
  have step : 2*(y/x^3) + (1+x⁻¹+(x⁻¹)^2+(x⁻¹)^3) = (2*y+(x^3+x^2+x+1))/x^3 := by
    field_simp
  rw [step, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 1
  by_cases hzero : 2*y+(x^3+x^2+x+1) = 0
  · simp [hzero]
  · field_simp

/-- Coefficient windows for the two summands on the double cover. Identifying
    these windows with the archive's global sections is a geometric obligation. -/
theorem polynomial_frame_ranks (m : ℕ) :
    finrank ℤ (Polynomial.degreeLT ℤ (m+1) × Polynomial.degreeLT ℤ (m-2)) = m+1+(m-2) := by
  rw [finrank_eq_card_basis (Polynomial.degreeLT.basisProd ℤ (m+1) (m-2)), Fintype.card_fin]

open Polynomial in
theorem quadratic_chart_free (h q : ℤ[X]) :
    Module.Free ℤ[X] (AdjoinRoot (doubleCoverPolynomial h q)) ∧
    Module.Finite ℤ[X] (AdjoinRoot (doubleCoverPolynomial h q)) ∧
    finrank ℤ[X] (AdjoinRoot (doubleCoverPolynomial h q)) = 2 := by
  have hd : (C h * X + C q).degree < 2 :=
    (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by decide))
      (degree_C_le.trans_lt (by decide)))
  have hm : (doubleCoverPolynomial h q).Monic := monic_X_pow_add hd
  refine ⟨hm.free_adjoinRoot, hm.finite_adjoinRoot, ?_⟩
  rw [finrank_eq_card_basis (AdjoinRoot.powerBasis' hm).basis, Fintype.card_fin]
  change (X ^ 2 + (C h * X + C q)).natDegree = 2
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hd), natDegree_X_pow]

open Polynomial in
theorem quadratic_chart_finite_flat (h q : ℤ[X]) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] (AdjoinRoot (doubleCoverPolynomial h q))))
    IsFinite f ∧ Flat f := by
  obtain ⟨hfree, hfin, _⟩ := quadratic_chart_free h q
  exact ⟨(IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr hfin),
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.mpr inferInstance)⟩

private def scaleChartHom {R : Type} [CommRing R] {h q h' q' : R}
    (a : R) (hh : h' = a * h) (hq : q' = a ^ 2 * q) :
    AdjoinRoot (doubleCoverPolynomial h' q') →ₐ[R] AdjoinRoot (doubleCoverPolynomial h q) := by
  let p := doubleCoverPolynomial h q
  let j := algebraMap R (AdjoinRoot p)
  have he : AdjoinRoot.root p ^ 2 + (j h * AdjoinRoot.root p + j q) = 0 := by
    have hr : Polynomial.aeval (AdjoinRoot.root p) (doubleCoverPolynomial h q) = 0 := AdjoinRoot.eval₂_root p
    simpa only [doubleCoverPolynomial, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using hr
  refine AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (j a * AdjoinRoot.root p) ?_
  change Polynomial.aeval (j a * AdjoinRoot.root p) (doubleCoverPolynomial h' q') = 0
  simp only [doubleCoverPolynomial, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hh, hq]
  change (j a * _) ^ 2 + (j a * j h * (j a * _) + j a ^ 2 * j q) = 0
  linear_combination (j a)^2 * he

private theorem scaleChartHom_root {R : Type} [CommRing R] {h q h' q' : R}
    (a : R) (hh : h' = a * h) (hq : q' = a ^ 2 * q) :
    scaleChartHom a hh hq (AdjoinRoot.root _) =
      algebraMap R _ a * AdjoinRoot.root (doubleCoverPolynomial h q) := by
  apply AdjoinRoot.liftAlgHom_root

private def quadraticOverlap {R : Type} [CommRing R] {h q h' q' : R}
    (a : Rˣ) (hh : h' = a * h) (hq : q' = (a : R) ^ 2 * q) :
    AdjoinRoot (doubleCoverPolynomial h' q') ≃ₐ[R] AdjoinRoot (doubleCoverPolynomial h q) := by
  have hhi : h = (↑a⁻¹ : R) * h' := by simp [hh, ← mul_assoc]
  have hqi : q = (↑a⁻¹ : R) ^ 2 * q' := by simp [hq, ← mul_assoc, ← mul_pow]
  refine AlgEquiv.ofAlgHom (scaleChartHom (a : R) hh hq) (scaleChartHom (↑a⁻¹ : R) hhi hqi) ?_ ?_
  all_goals
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, scaleChartHom_root, map_mul, AlgHom.commutes, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul]
    simp

/-- The two concrete affine coordinate algebras are isomorphic on the Laurent overlap.
    The infinity generator maps to the finite generator multiplied by x⁻³. -/
theorem chart_overlap_algebra {R : Type} [CommRing R] (x : Rˣ) :
    let u := (↑x⁻¹ : R)
    let p := doubleCoverPolynomial ((x : R)^3 + (x : R)^2 + (x : R) + 1) ((x : R)^2 + (x : R))
    let q := doubleCoverPolynomial (1 + u + u^2 + u^3) (u^4 + u^5)
    ∃ e : AdjoinRoot q ≃ₐ[R] AdjoinRoot p,
      e (AdjoinRoot.root q) = algebraMap R _ (u^3) * AdjoinRoot.root p := by
  dsimp only
  have hx : (↑x⁻¹ : R) * (x : R) = 1 := by simp
  let a := x⁻¹ ^ 3
  have hh : 1 + (↑x⁻¹ : R) + (↑x⁻¹ : R)^2 + (↑x⁻¹ : R)^3 =
      (a : R) * ((x : R)^3 + (x : R)^2 + (x : R) + 1) := by
    simp only [a, Units.val_pow_eq_pow_val]
    grind
  have hq : (↑x⁻¹ : R)^4 + (↑x⁻¹ : R)^5 =
      (a : R)^2 * ((x : R)^2 + (x : R)) := by
    simp only [a, Units.val_pow_eq_pow_val]
    grind
  exact ⟨quadraticOverlap a hh hq, scaleChartHom_root (a : R) hh hq⟩

/-- Translation has inverse translation and preserves the affine curve. The coordinate
    height at its translated rational point exceeds any prescribed bound. -/
theorem translated_point_heights (H : ℝ) :
    ∃ N : ℕ, (∀ x y : ℚ, chart277 ((x + N) - N) y = chart277 x y) ∧
      chart277 ((N : ℚ) - N) 0 = 0 ∧
      H < EffectiveMordell.AbcStatement.absoluteLogHeight (N : ℚ) ∧
      H < EffectiveMordellSharp.AbcStatement.absoluteLogHeight (N : ℚ) := by
  obtain ⟨N, hn⟩ := exists_nat_gt (Real.exp H)
  have hp : (0 : ℝ) < N := (Real.exp_pos H).trans hn
  have : NeZero N := ⟨by exact_mod_cast hp.ne'⟩
  have hlog := (Real.lt_log_iff_exp_lt hp).2 hn
  refine ⟨N, by simp, by simp [chart277], ?_, ?_⟩ <;>
    simpa [EffectiveMordell.AbcStatement.absoluteLogHeight, EffectiveMordellSharp.AbcStatement.absoluteLogHeight,
      Rat.logHeight₁_natCast] using hlog

theorem elliptic_input_outside_gate :
    ∃ W : WeierstrassCurve ℚ, W.Δ ≠ 0 ∧ ¬ (2 ≤ (1 : ℕ)) := by
  exact ⟨⟨0, 0, 0, -1, 0⟩, by norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈], by decide⟩

theorem szpiro_rational_slice {B : ℕ → ℕ → ℕ}
    (h : SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith B)
    (m : ℕ) (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.logMinDisc W ≤ (6 + 1 / (m + 1 : ℝ)) *
      SzpiroConjectureSharp.Corollaries.logTameCond W + B 1 m := by
  simpa using h 1 m ℚ (by simp) W hW

theorem direct_szpiro_slope_obstruction (ε A B : ℝ) :
    ∃ T > (0 : ℝ), (6 + ε) * T + B < (10 + ε) * T + A := by
  use |B - A| + 1
  constructor
  · positivity
  · nlinarith [le_abs_self (B - A), abs_nonneg (B - A)]

theorem sharp_sextic_gate : EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition 2 6 :=
  ⟨by decide, 3, by decide, Or.inl rfl⟩

end Curve277

section RegularForms

open KaehlerDifferential
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
open HeightConjecture.Arithmetic.AbelianHeights

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Tensor the canonical identification of differentials with their first exterior power. -/
def linePluri (m : ℕ) : (⨂[K]^m Ω[K⁄k]) ≃ₗ[K] PluriForm k K 1 m :=
  PiTensorProduct.congr (fun _ => (exteriorPower.oneEquiv K Ω[K⁄k]).symm)

theorem regularOn_iff_pluriform (S : Subring K) (hS : ∀ z : k, algebraMap k K z ∈ S)
    (m : ℕ) (ω : ⨂[K]^m Ω[K⁄k]) :
    IsRegularOn k 1 m S (linePluri m ω) ↔ ω ∈ SmoothCurve.pluriformsOn k m S := by
  constructor
  · rintro ⟨r, c, z, hc, hz, hr⟩
    apply_fun (linePluri (k := k) (K := K) m).symm at hr
    rw [LinearEquiv.symm_apply_apply, map_sum] at hr
    rw [hr]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.subset_span
    refine ⟨c j, hc j, fun e => z j e 0, fun e => hz j e 0, ?_⟩
    simp [linePluri, wedgeD]
  · intro hw
    obtain ⟨r, a, v, hv⟩ := Submodule.mem_span_set'.1 hw
    have terms (j : Fin r) := (v j).property
    choose c hc z hz he using terms
    refine ⟨r, fun j => algebraMap k K (a j) * c j, fun j e _ => z j e,
      fun j => S.mul_mem (hS _) (hc j), fun j e _ => hz j e, ?_⟩
    rw [← hv, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← IsScalarTower.algebraMap_smul K (a j), he j, smul_smul, map_smul]
    simp [linePluri, wedgeD, exteriorPower.oneEquiv_symm_apply]

theorem neron_regularOn_iff_form (S : Subring K) (hS : ∀ z : k, algebraMap k K z ∈ S)
    (ω : Ω[K⁄k]) :
    Neron.RegularOn k (S : Set K) ((exteriorPower.oneEquiv K Ω[K⁄k]).symm ω) ↔
      ω ∈ SmoothCurve.formsOn k S := by
  constructor
  · rintro ⟨r, c, z, h, he⟩
    apply_fun exteriorPower.oneEquiv K Ω[K⁄k] at he
    rw [LinearEquiv.apply_symm_apply, map_sum] at he
    rw [he]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.subset_span ⟨_, (h j).1, _, (h j).2 0, by simp⟩
  · intro hw
    obtain ⟨r, a, v, hv⟩ := Submodule.mem_span_set'.1 hw
    have terms (j : Fin r) := (v j).property
    choose c hc z hz he using terms
    refine ⟨r, fun j => algebraMap k K (a j) * c j, fun j _ => z j,
      fun j => ⟨S.mul_mem (hS _) (hc j), fun _ => hz j⟩, ?_⟩
    rw [← hv, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← IsScalarTower.algebraMap_smul K (a j), he j, smul_smul, map_smul]
    rfl

theorem constant_in_localRing (C : SmoothCurve k) (y : C.X) (z : k) :
    algebraMap k C.field z ∈ SmoothCurve.localRing y := by
  let a := C.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv z)
  refine ⟨C.X.presheaf.germ ⊤ y trivial a, ?_⟩
  have : Nonempty (⊤ : C.X.Opens) := ⟨⟨y, trivial⟩⟩
  exact C.X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := y) trivial a

theorem global_section_regularOn {F : Type} [Field F] [NumberField F] (h : SectionIdentities)
    (C : SmoothCurve F) {X : Scheme.{0}} {f : X ⟶ Spec (.of (𝓞 F))} {i : C.X ⟶ X}
    (hm : IsModel C f i) {m : ℕ} (hmpos : 0 < m) (ω : GlobalSections C f i m) (y : C.X) :
    IsRegularOn F 1 m (SmoothCurve.localRing y : Set C.field) (linePluri m ω.val) := by
  apply (regularOn_iff_pluriform _ (constant_in_localRing C y) m ω.val).2
  have he := (h F C X f i m hm hmpos).2.2.2.2
  have hw : ω.val ∈ C.pluriforms ∅ m := he ▸ Submodule.subset_span ω.property
  exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw y) (Set.notMem_empty _)

/-- The valuative criterion on the proper curve supplies the missing centre of a horizontal valuation. -/
theorem valuation_has_centre (C : SmoothCurve k) (O : ValuationSubring C.field)
    (hO : ∀ a : k, algebraMap k C.field a ∈ O) :
    ∃ y : C.X, SmoothCurve.localRing y ≤ O.toSubring := by
  let η := genericPoint C.X
  let base := (algebraMap k C.field).codRestrict O hO
  have hgeneric : C.X.fromSpecStalk η ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k C.field)) := by
    change _ = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ η trivial)
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ_assoc,
      ← Scheme.toSpecΓ_naturality, Category.assoc, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  let S : ValuativeCommSq C.hom := {
    R := O, K := C.field, i₁ := C.X.fromSpecStalk η, i₂ := Spec.map (CommRingCat.ofHom base)
    commSq := ⟨by rw [hgeneric, ← Spec.map_comp]; rfl⟩ }
  have HC : UniversallyClosed C.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at HC
  have : S.commSq.HasLift := HC.1 S
  let lift := S.commSq.lift
  let y := lift (IsLocalRing.closedPoint O)
  let θ : C.X.presheaf.stalk y ⟶ .of O := Scheme.stalkClosedPointTo lift
  let inc := CommRingCat.ofHom O.subtype
  have e : C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes (Set.mem_univ y)) = θ ≫ inc := by
    apply Spec.map_injective
    apply (cancel_mono (C.X.fromSpecStalk y)).mp
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact S.commSq.fac_left.symm
  refine ⟨y, ?_⟩
  rintro _ ⟨r, rfl⟩
  change (C.X.presheaf.stalkSpecializes _) r ∈ O
  rw [e]
  exact (θ r).property

/-- The entire regularity conjunct of dimension-one general type holds for images of
    global model sections. Independent ratios and transcendence degree are separate inputs. -/
theorem global_section_divisorial_regular {F : Type} [Field F] [NumberField F] (h : SectionIdentities)
    (C : SmoothCurve F) {X : Scheme.{0}} {f : X ⟶ Spec (.of (𝓞 F))} {i : C.X ⟶ X}
    (hm : IsModel C f i) {m : ℕ} (hmpos : 0 < m) (ω : GlobalSections C f i m)
    (O : ValuationSubring C.field) (ho : IsDivisorial F 1 O) :
    IsRegularOn F 1 m (O : Set C.field) (linePluri m ω.val) := by
  obtain ⟨y, hy⟩ := valuation_has_centre C O ho.1
  obtain ⟨r, c, z, hc, hz, he⟩ := global_section_regularOn h C hm hmpos ω y
  exact ⟨r, c, z, fun j => hy (hc j), fun j e t => hy (hz j e t), he⟩

theorem generalType_from_frame_ratios {F : Type} [Field F] [NumberField F]
    (h : BogomolovMiyaokaYau.Statement) (C : SmoothCurve F)
    {X : Scheme.{0}} {f : X ⟶ Spec (.of (𝓞 F))} {i : C.X ⟶ X}
    (hm : IsModel C f i) {m : ℕ} (hmpos : 0 < m) (ω : Fin 2 → GlobalSections C f i m)
    (hd : HasTrdeg F C.field 1) (hr : IndependentRatios F 1 m (fun j => linePluri m (ω j).val)) :
    IsGeneralType F C.field 1 :=
  ⟨hd, m, _, hr, fun j O ho => global_section_divisorial_regular h.2.1 C hm hmpos (ω j) O ho⟩

set_option maxHeartbeats 800000 in
/-- The existential cross-file consequence has rank at least two and no additional model,
    valuation, coordinate, rank or form hypotheses. -/
theorem statement_has_two_divisorial_forms (h : BogomolovMiyaokaYau.Statement) :
    ∃ (C : SmoothCurve ℚ) (w : Fin 2 → PluriForm ℚ C.field 1 1), 2 ≤ C.genus ∧
      LinearIndependent ℚ w ∧ ∀ j (O : ValuationSubring C.field), IsDivisorial ℚ 1 O →
        IsRegularOn ℚ 1 1 (O : Set C.field) (w j) := by
  obtain ⟨C, X, f, i, hg, hs, t, n, _, ξ, _, s, _, hf, _, hn, _⟩ := statement_has_frames h
  let e := Fin.castLEEmb (show 2 ≤ n by omega)
  let b := fun j : Fin 2 => (ξ (e j)).val
  let incl := (GlobalSections C f i 1).subtype
  have hI : LinearIndependent (𝓞 ℚ) b :=
    (hf.independent.comp e e.injective).map' incl (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  have hQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing (𝓞 ℚ) ℚ).1 hI
  let E := linePluri (k := ℚ) (K := C.field) 1
  let L : (⨂[C.field]^1 Ω[C.field⁄ℚ]) →ₗ[ℚ] PluriForm ℚ C.field 1 1 :=
    E.toLinearMap.restrictScalars ℚ
  have hinj : Function.Injective L := E.injective
  have hi : LinearIndependent ℚ (L ∘ b) := (L.linearIndependent_iff_of_injOn hinj.injOn).2 hQ
  exact ⟨C, L ∘ b, hg, hi,
    fun j O ho => global_section_divisorial_regular h.2.1 C hs.1 (by decide) (ξ (e j)) O ho⟩

open scoped nonZeroDivisors in
theorem rational_degreeBelow {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (m : TopFormModel ℚ K g) (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) (hI : I ≠ 0) (H : ℝ) :
    Neron.DegreeBelow m (I : Set ℚ) H ↔
      -(Real.log (FractionalIdeal.absNorm I) + Real.log (m.archSqNorm (algebraMap ℚ ℂ)).toReal / 2) ≤ H := by
  constructor
  · rintro ⟨J, _, hJI, h⟩
    have e : J = I := SetLike.coe_injective hJI
    simpa [e, Fintype.sum_subsingleton _ (algebraMap ℚ ℂ)] using h
  · intro h
    exact ⟨I, hI, rfl, by simpa [Fintype.sum_subsingleton _ (algebraMap ℚ ℂ)] using h⟩

end RegularForms

section SingularLocus

open MvPolynomial

def chartInfinity {R : Type} [CommRing R] (u v : R) : R :=
  v^2 + (1 + u + u^2 + u^3)*v + u^4 + u^5

private theorem cancel_four {R : Type} [CommRing R] {c z : R} (hz : 2*z = 1) (hc : 4*c = 0) :
    c = 0 := calc
  c = (2*z)^2*c := by rw [hz]; ring
  _ = z^2*(4*c) := by ring
  _ = 0 := by rw [hc, mul_zero]

/-- Integral Jacobian ideal certificate, valid even for test rings with nilpotents. -/
theorem finite_chart_singular_iff {R : Type} [CommRing R] (x y : R) :
    chart277 x y = 0 ∧ (3*x^2 + 2*x + 1)*y + 2*x + 1 = 0 ∧ 2*y + x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 22 ∧ y = 101 := by
  constructor
  · rintro ⟨hf, hx, hy⟩
    unfold chart277 at hf
    let D := x^6 + 2*x^5 + 3*x^4 + 4*x^3 - x^2 - 2*x + 1
    let d := 3*x^5 + 5*x^4 + 6*x^3 + 6*x^2 - x - 1
    have hD : D = 0 := by dsimp [D]; linear_combination (2*y + x^3+x^2+x+1)*hy - 4*hf
    have hd : d = 0 := by dsimp [d]; linear_combination (3*x^2+2*x+1)*hy - 2*hx
    have h4 : (4*(277 : R)) = 0 := by
      dsimp [D, d] at hD hd
      linear_combination (231*x^4+1312*x^3+1626*x^2+2440*x+1527)*hD +
        (-77*x^5-463*x^4-722*x^3-1234*x^2-1033*x+419)*hd
    let z := -2*x^2-2*x-(x+1)*y^3-(5*x^4+7*x^3+6*x^2+3*x+1)*y^2-
      (6*x^3+7*x^2+4*x+1)*y
    have hz : 2*z = 1 := by
      dsimp [z]
      linear_combination -((3*x^2+2*x+1)*y+2*x+1)*hx - (x+1)*y^2*hy
    have hp := cancel_four hz h4
    have h22 : x = 22 := by
      dsimp [D, d] at hD hd
      linear_combination (133*x^3+129*x^2+7*x-90)*hD + (48*x^4-27*x^3+97*x^2-23*x-68)*hd -
        (x^9+2*x^8+4*x^7+5*x^6+x^5-2*x^4-4*x^3-x^2+x)*hp
    rw [h22] at hy
    exact ⟨hp, h22, by linear_combination 139*hy-(y+5598)*hp⟩
  · rintro ⟨hp, rfl, rfl⟩
    unfold chart277
    exact ⟨by linear_combination 4106*hp, by linear_combination 546*hp, by linear_combination 41*hp⟩

/-- The other chart has the same reduced singular subscheme in its Laurent overlap. -/
theorem infinity_chart_singular_iff {R : Type} [CommRing R] (x y : R) :
    chartInfinity x y = 0 ∧ (3*x^2+2*x+1)*y + 4*x^3+5*x^4 = 0 ∧ 2*y+x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 63 ∧ y = 103 := by
  constructor
  · rintro ⟨hf, hx, hy⟩
    unfold chartInfinity at hf
    let D := x^6-2*x^5-x^4+4*x^3+3*x^2+2*x+1
    let d := 3*x^5-5*x^4-2*x^3+6*x^2+3*x+1
    have hD : D = 0 := by dsimp [D]; linear_combination (2*y+x^3+x^2+x+1)*hy-4*hf
    have hd : d = 0 := by dsimp [d]; linear_combination (3*x^2+2*x+1)*hy-2*hx
    have h4 : (4*(277 : R)) = 0 := by
      dsimp [D, d] at hD hd
      linear_combination (-2553*x^4+6292*x^3-2998*x^2-3404*x+163)*hD +
        (851*x^5-2381*x^4+942*x^3+2918*x^2+243*x+945)*hd
    let z := -13*x^8-23*x^7-16*x^6-13*x^5-15*x^4-13*x^3-8*x^2-3*x-(x+1)*y^3-
      (5*x^4+7*x^3+6*x^2+3*x+1)*y^2-(15*x^6+23*x^5+18*x^4+14*x^3+10*x^2+5*x+1)*y
    have hz : 2*z = 1 := by
      dsimp [z]
      linear_combination -((3*x^2+2*x+1)*y+4*x^3+5*x^4)*hx-((x+1)*y^2+(x+1)^5)*hy
    have hp := cancel_four hz h4
    have h63 : x = 63 := by
      dsimp [D, d] at hD hd
      linear_combination (40*x^3+112*x^2+100)*hD+(79*x^4+121*x^3-27*x^2+13*x+114)*hd-
        (x^9-4*x^7+2*x^6+6*x^5+2*x^3+4*x^2+2*x+1)*hp
    rw [h63] at hy
    exact ⟨hp, h63, by linear_combination 139*hy-(y+127499)*hp⟩
  · rintro ⟨hp, rfl, rfl⟩
    unfold chartInfinity
    exact ⟨by linear_combination 3734189*hp, by linear_combination 292435*hp, by linear_combination 918*hp⟩

private abbrev Poly₂ := MvPolynomial (Fin 2) ℤ

private def hamiltonian (P : Poly₂) : Derivation ℤ Poly₂ Poly₂ :=
  pderiv 1 P • pderiv 0 - pderiv 0 P • pderiv 1

private theorem plane_dualising (P : Poly₂) :
    ∃ δ : Derivation ℤ (SmoothCurve.PlaneRing P) (SmoothCurve.PlaneRing P),
      SmoothCurve.IsDualising δ ∧ ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (hamiltonian P p) := by
  classical
  let rel := fun _ : Fin 1 => P
  unfold SmoothCurve.PlaneRing
  rw [show ({P} : Set Poly₂) = Set.range rel by simp [rel]]
  let I := Ideal.span (Set.range rel)
  let q := Ideal.Quotient.mkₐ ℤ I
  have hP : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨0, rfl⟩)
  have hdP : hamiltonian P P = 0 := by simp [hamiltonian, smul_eq_mul, mul_comm]
  have desc (p : Poly₂) (hp : q p = 0) : q (hamiltonian P p) = 0 := by
    have hmem := Ideal.Quotient.eq_zero_iff_mem.1 hp
    have : P ∣ p := Ideal.mem_span_singleton.mp (by simpa [I, rel] using hmem)
    obtain ⟨b, rfl⟩ := this
    simp [Derivation.leibniz, hdP, smul_eq_mul, hP]
  let δ := Derivation.liftOfSurjective (f := q) Ideal.Quotient.mk_surjective desc
  have acts (p : Poly₂) : δ (q p) = q (hamiltonian P p) := Derivation.liftOfSurjective_apply _ _ _
  refine ⟨δ, ?_, acts⟩
  let pres := Algebra.Presentation.naive (v := rel)
  have hq : aeval pres.val = q := by apply MvPolynomial.algHom_ext; intro j; rw [aeval_X]; rfl
  refine ⟨1, pres, fun p => ?_⟩
  rw [hq, acts]
  apply congrArg q
  change hamiltonian P p = SmoothCurve.jacobianWith rel p
  simp [hamiltonian, SmoothCurve.jacobianWith, Matrix.det_fin_two, rel, smul_eq_mul, mul_comm]

private theorem unramified_of_integer_generators {R : Type} [CommRing R] [Algebra ℤ R]
    (φ : Poly₂ →ₐ[ℤ] R) (hs : Function.Surjective φ) (a b : ℤ)
    (ha : φ (X 0) = a) (hb : φ (X 1) = b) : Algebra.FormallyUnramified ℤ R := by
  let j := Algebra.ofId ℤ R
  let ev := aeval (R := ℤ) (![a,b] : Fin 2 → ℤ)
  have hj (w : ℤ) : j w = (w : R) := by
    change (algebraMap ℤ R) w = (Int.castRingHom R) w
    exact DFunLike.congr_fun (Subsingleton.elim _ _) w
  have hφ : φ = j.comp ev := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, ev, aeval_X]
      exact ha.trans (hj a).symm
    · simp only [AlgHom.comp_apply, ev, aeval_X]
      exact hb.trans (hj b).symm
  refine Algebra.FormallyUnramified.of_surjective j (fun z => ?_)
  obtain ⟨p, rfl⟩ := hs z
  exact ⟨ev p, congrArg (fun f : Poly₂ →ₐ[ℤ] R => f p) hφ.symm⟩

private theorem plane_dualising_nodal (P : Poly₂) (a b : ℤ)
    (sing : ∀ (R : Type) [CommRing R] (φ : Poly₂ →ₐ[ℤ] R), φ P = 0 → φ (pderiv 0 P) = 0 →
      φ (pderiv 1 P) = 0 → φ (X 0) = a ∧ φ (X 1) = b) :
    ∃ δ : Derivation ℤ (SmoothCurve.PlaneRing P) (SmoothCurve.PlaneRing P),
      SmoothCurve.IsDualising δ ∧ SmoothCurve.IsNodal δ := by
  obtain ⟨δ, hd, acts⟩ := plane_dualising P
  let q := Ideal.Quotient.mkₐ ℤ (Ideal.span {P})
  let e := Ideal.Quotient.mkₐ ℤ (Ideal.span (Set.range δ))
  let φ := e.comp q
  have hP : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton P))
  have vanish (p : Poly₂) : φ (hamiltonian P p) = 0 := by
    change e (q (hamiltonian P p)) = 0
    rw [show q (hamiltonian P p) = δ (q p) from (acts p).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨q p, rfl⟩)
  have hx : φ (pderiv 0 P) = 0 := by
    simpa [hamiltonian, pderiv_X, Pi.single_apply, smul_eq_mul] using vanish (X 1)
  have hy : φ (pderiv 1 P) = 0 := by
    simpa [hamiltonian, pderiv_X, Pi.single_apply, smul_eq_mul] using vanish (X 0)
  have hf : φ P = 0 := by change e (q P) = 0; rw [hP, map_zero]
  obtain ⟨ha, hb⟩ := sing (SmoothCurve.PlaneRing P ⧸ Ideal.span (Set.range δ)) φ hf hx hy
  have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  exact ⟨δ, hd, unramified_of_integer_generators φ hs a b ha hb⟩

theorem finite_chart_dualising_nodal :
    let P : MvPolynomial (Fin 2) ℤ := chart277 (X 0) (X 1)
    ∃ δ : Derivation ℤ (SmoothCurve.PlaneRing P) (SmoothCurve.PlaneRing P),
      SmoothCurve.IsDualising δ ∧ SmoothCurve.IsNodal δ := by
  apply plane_dualising_nodal _ 22 101
  intro R _ φ h hx hy
  let x := φ (X 0)
  let y := φ (X 1)
  push_cast
  apply ((finite_chart_singular_iff x y).1 ?_).2
  refine ⟨by simpa [chart277, x, y] using h, ?_, ?_⟩
  all_goals
    simp [chart277, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, smul_eq_mul] at hx hy
    simp only [show φ 2 = 2 from map_ofNat φ.toRingHom 2,
      show φ 3 = 3 from map_ofNat φ.toRingHom 3] at hx hy
    dsimp [x, y]
    first | linear_combination hx | linear_combination hy

theorem infinity_chart_dualising_nodal :
    let P : MvPolynomial (Fin 2) ℤ := chartInfinity (X 0) (X 1)
    ∃ δ : Derivation ℤ (SmoothCurve.PlaneRing P) (SmoothCurve.PlaneRing P),
      SmoothCurve.IsDualising δ ∧ SmoothCurve.IsNodal δ := by
  apply plane_dualising_nodal _ 63 103
  intro R _ φ h hx hy
  let x := φ (X 0)
  let y := φ (X 1)
  push_cast
  apply ((infinity_chart_singular_iff x y).1 ?_).2
  refine ⟨by simpa [chartInfinity, x, y] using h, ?_, ?_⟩
  all_goals
    simp [chartInfinity, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, smul_eq_mul] at hx hy
    simp only [show φ 2 = 2 from map_ofNat φ.toRingHom 2, show φ 3 = 3 from map_ofNat φ.toRingHom 3,
      show φ 4 = 4 from map_ofNat φ.toRingHom 4, show φ 5 = 5 from map_ofNat φ.toRingHom 5] at hx hy
    dsimp [x, y]
    first | linear_combination hx | linear_combination hy

end SingularLocus

end Wave10BMY

#print axioms Wave10BMY.epsilon_admissible_iff
#print axioms Wave10BMY.bounds_mono_constant
#print axioms Wave10BMY.unbounded_witness_at
#print axioms Wave10BMY.rational_genus_two_bounds
#print axioms Wave10BMY.epsilon_endpoint_obstruction
#print axioms Wave10BMY.degree_zero_bounds
#print axioms Wave10BMY.rho_minimum
#print axioms Wave10BMY.one_node_threshold
#print axioms Wave10BMY.rho_two_comparison
#print axioms Wave10BMY.tau_unit_model_iff
#print axioms Wave10BMY.wedgeIndex_int
#print axioms Wave10BMY.wedgeIndex_ringOfIntegers
#print axioms Wave10BMY.diagonal_frame_index
#print axioms Wave10BMY.index_49_7
#print axioms Wave10BMY.unbounded_unit_evaluation
#print axioms Wave10BMY.integral_volume
#print axioms Wave10BMY.wedgeNorm_volume
#print axioms Wave10BMY.determinant_row_bound
#print axioms Wave10BMY.quadratic_wedge_floor
#print axioms Wave10BMY.rational_detDegree
#print axioms Wave10BMY.genus_two_volume_shift
#print axioms Wave10BMY.rational_reframing
#print axioms Wave10BMY.kappa_from_row_estimates
#print axioms Wave10BMY.pointwise_277_of_metric
#print axioms Wave10BMY.common_genus
#print axioms Wave10BMY.globalModel_curve_witnesses
#print axioms Wave10BMY.self_base_change
#print axioms Wave10BMY.exists_transcendental_coordinate
#print axioms Wave10BMY.statement_has_frames
#print axioms Wave10BMY.sharp_goodReduction_iff_smooth_model
#print axioms Wave10BMY.nu_zero_of_sharp_good
#print axioms Wave10BMY.bad_support_in_sharp_set
#print axioms Wave10BMY.sharp_goodOutside_node_bound
#print axioms Wave10BMY.sharp_mass_from_frame
#print axioms Wave10BMY.formsLe_requires_unit_evaluation
#print axioms Wave10BMY.norm_prime277
#print axioms Wave10BMY.bounds_at_277
#print axioms Wave10BMY.chart_overlap
#print axioms Wave10BMY.chart_differential_transition
#print axioms Wave10BMY.polynomial_frame_ranks
#print axioms Wave10BMY.quadratic_chart_free
#print axioms Wave10BMY.quadratic_chart_finite_flat
#print axioms Wave10BMY.chart_overlap_algebra
#print axioms Wave10BMY.translated_point_heights
#print axioms Wave10BMY.elliptic_input_outside_gate
#print axioms Wave10BMY.szpiro_rational_slice
#print axioms Wave10BMY.direct_szpiro_slope_obstruction
#print axioms Wave10BMY.sharp_sextic_gate
#print axioms Wave10BMY.regularOn_iff_pluriform
#print axioms Wave10BMY.neron_regularOn_iff_form
#print axioms Wave10BMY.constant_in_localRing
#print axioms Wave10BMY.global_section_regularOn
#print axioms Wave10BMY.valuation_has_centre
#print axioms Wave10BMY.global_section_divisorial_regular
#print axioms Wave10BMY.generalType_from_frame_ratios
#print axioms Wave10BMY.statement_has_two_divisorial_forms
#print axioms Wave10BMY.rational_degreeBelow
#print axioms Wave10BMY.finite_chart_singular_iff
#print axioms Wave10BMY.infinity_chart_singular_iff
#print axioms Wave10BMY.finite_chart_dualising_nodal
#print axioms Wave10BMY.infinity_chart_dualising_nodal
