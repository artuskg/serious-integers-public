import Mathlib
import SharpMordellConjecture
import BombieriLangHeights
import AbcInequalityRationals

/-!
# Wave 11 core engine: the `SmoothCurve` half, discs to forms, genus zero and abc

Everything here is stated on the unmodified archive predicates of `SharpMordellConjecture`,
`BombieriLangHeights` and `AbcInequalityRationals`.  No archive predicate is redefined and no archive
`statement` is used.

* `LogForms.logFormsAreDivisorial` proves the archive conjunct
  `BombieriLangHeights.LogFormsAreDivisorial` unconditionally.
* `Anatomy.regularOff_eq_map` and `Anatomy.regularOff_order_le` show that `regularOff j` is the image of
  a subalgebra of the function field and that none of its elements has positive order.
* `Anatomy.discHeightAt_to_heightWith_of_ring` reduces the pair `DiscHeightAt g r ε B` to
  `HeightWith g r (1 + ε) (1 + ε) (B + 4 * r)` to a statement about pointed Laurent algebras.  That
  statement is a hypothesis here.  It is not proved in this file.
* `GenusZero.isLogarithmic_three_point` gives the sufficiency half of the three-point lattice for the
  archive's `IsLogarithmic`.
* `GenusZero.diffHeight_three`, `GenusZero.naturalInequalityAt_of_discMordell` and
  `GenusZero.naturalInequalityAt_of_lineHeightWith` derive the archive's `NaturalInequalityAt` from
  `DiscMordell` and from `LineHeightWith 3`, given the three-point pairs on the projective line as a
  hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace Wave11SmoothCurve
namespace LogForms
open BombieriLangHeights BombieriLangHeights.AbcStatement MvPolynomial

/-- Evaluation of derivations at an element, as a linear functional. -/
private def evalAt (P : Pair) (z : P.K) : Derivation ℚ P.K P.K →ₗ[P.K] P.K where
  toFun D := D z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Greedy choice: `r` elements cut the space of derivations down by at least `r` dimensions. -/
private theorem exists_cutting (P : Pair) : ∀ r : ℕ, r ≤ P.n →
    ∃ (z : Fin r → P.K) (W : Submodule P.K (Derivation ℚ P.K P.K)),
      (∀ D, D ∈ W ↔ ∀ i, D (z i) = 0) ∧ Module.finrank P.K W + r ≤ P.n := by
  have : Module.Finite P.K (Derivation ℚ P.K P.K) := Module.Finite.of_basis P.der
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ⊤, fun D => ⟨fun _ i => i.elim0, fun _ => Submodule.mem_top⟩, ?_⟩
    rw [finrank_top, Module.finrank_eq_card_basis P.der, Fintype.card_fin, Nat.add_zero]
  | succ r ih =>
    intro hr
    obtain ⟨z, W, hW, hdim⟩ := ih (Nat.le_of_succ_le hr)
    by_cases hbot : W = ⊥
    · refine ⟨Fin.cons 0 z, ⊥, fun D => ?_, ?_⟩
      · rw [Submodule.mem_bot, Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, map_zero, true_and]
        rw [← hW D, hbot, Submodule.mem_bot]
      · rw [finrank_bot]; omega
    · obtain ⟨D₀, hD₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨z₀, hz₀⟩ : ∃ z₀, D₀ z₀ ≠ 0 := by
        by_contra h
        exact hne (Derivation.ext fun a => by
          simpa using not_not.mp (not_exists.mp h a))
      refine ⟨Fin.cons z₀ z, W ⊓ LinearMap.ker (evalAt P z₀), fun D => ?_, ?_⟩
      · rw [Submodule.mem_inf, LinearMap.mem_ker, Fin.forall_fin_succ, hW D]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      · have hlt : W ⊓ LinearMap.ker (evalAt P z₀) < W := by
          refine lt_of_le_of_ne inf_le_left fun h => hz₀ ?_
          have : D₀ ∈ W ⊓ LinearMap.ker (evalAt P z₀) := by rw [h]; exact hD₀
          exact LinearMap.mem_ker.mp this.2
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

/-- A frame of valuation units with nonzero logarithmic Jacobian. -/
private theorem exists_unit_frame (P : Pair) (O : ValuationSubring P.K) :
    ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ P.logJacobian u ≠ 0 := by
  classical
  have : Module.Finite P.K (Derivation ℚ P.K P.K) := Module.Finite.of_basis P.der
  obtain ⟨z, W, hW, hdim⟩ := exists_cutting P P.n le_rfl
  have hWbot : W = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    omega
  have sep : ∀ D : Derivation ℚ P.K P.K, (∀ i, D (z i) = 0) → D = 0 := fun D h =>
    (Submodule.mem_bot P.K).mp (hWbot ▸ (hW D).mpr h)
  let v := O.valuation
  let u : Fin P.n → P.K := fun i =>
    if v (z i) = 1 then z i else if v (z i) < 1 then 1 + z i else 1 + (z i)⁻¹
  have hu : ∀ i, v (u i) = 1 := by
    intro i
    by_cases h1 : v (z i) = 1
    · simp only [u, h1, ↓reduceIte]
    · by_cases h2 : v (z i) < 1
      · simp only [u, h1, h2, ↓reduceIte]
        exact v.map_one_add_of_lt h2
      · simp only [u, h1, h2, ↓reduceIte]
        have h3 : 1 < v (z i) := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
        apply v.map_one_add_of_lt
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ h3
  have hune : ∀ i, u i ≠ 0 := fun i h => by
    have := hu i
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hD : ∀ (D : Derivation ℚ P.K P.K) (i : Fin P.n), D (u i) = 0 → D (z i) = 0 := by
    intro D i h
    by_cases h1 : v (z i) = 1
    · simpa only [u, h1, ↓reduceIte] using h
    · by_cases h2 : v (z i) < 1
      · simp only [u, h1, h2, ↓reduceIte, map_add, Derivation.map_one_eq_zero, zero_add] at h
        exact h
      · simp only [u, h1, h2, ↓reduceIte, map_add, Derivation.map_one_eq_zero, zero_add] at h
        have hz : z i ≠ 0 := by
          rintro e
          rw [e, map_zero] at h2
          exact h2 zero_lt_one
        rw [Derivation.leibniz_inv, smul_eq_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hz)))
        · exact h
  refine ⟨u, hu, fun hdet => ?_⟩
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : (∑ j, w j • P.der j) = 0 := by
    apply sep
    intro i
    apply hD
    have hi := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    have : (∑ j, w j • P.der j) (u i) = u i * ∑ j, P.der j (u i) / u i * w j := by
      change evalAt P (u i) (∑ j, w j • P.der j) = _
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      change w j * P.der j (u i) = _
      field_simp [hune i]
    rw [this, hi, mul_zero]
  have hrep : ∀ j, w j = 0 := fun j => by
    have := congrArg (fun D => P.der.repr D j) hzero
    simpa [map_sum, Finsupp.single_apply] using this
  exact hw0 (funext hrep)

/-- **`LogFormsAreDivisorial` holds unconditionally.**
Every regular logarithmic form of the chart description is divisorial for every valuation ring that
contains a chart: the centre of the valuation ring is a point of the chart, and among the finitely many
logarithmic frames at that point one has the largest Jacobian. -/
theorem logFormsAreDivisorial : BombieriLangHeights.LogFormsAreDivisorial := by
  intro P m k f hf O b hO hx
  classical
  let v := O.valuation
  have hchart : ∀ s : P.chart b, (s : P.K) ∈ O := by
    intro s
    have hle : P.chart b ≤ ({ O.toSubring with algebraMap_mem' := hO.1 } : Subalgebra ℚ P.K) :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hx i)
    exact hle s.2
  let φ : P.chart b →+* O :=
    { toFun := fun s => ⟨s.1, hchart s⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let q : PrimeSpectrum (P.chart b) := ⟨Ideal.comap φ (IsLocalRing.maximalIdeal O), inferInstance⟩
  have reg : ∀ y, P.RegularAt b q y → v y ≤ 1 := by
    rintro y ⟨s, hs, hsy⟩
    have hunit : IsUnit (φ s) := by
      by_contra h
      exact hs (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr h))
    have hs1 : v (s : P.K) = 1 := (O.valuation_eq_one_iff (φ s)).mp hunit
    have h2 : v ((s : P.K) * y) ≤ 1 := (O.valuation_le_one_iff _).mpr (hchart ⟨_, hsy⟩)
    rwa [map_mul, hs1, one_mul] at h2
  have unitOff : ∀ w, P.UnitOff b q w →
      (∃ j, v (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → v w = 1 := by
    rintro w ⟨hw0, hw⟩ ⟨j, hj⟩
    obtain ⟨N, h1, h2⟩ := hw j
    have a1 := reg _ h1
    have a2 := reg _ h2
    rw [map_mul, map_pow, hj, one_pow, one_mul] at a1 a2
    rw [map_inv₀] at a2
    exact le_antisymm a1 ((inv_le_one₀ (v.pos_iff.mpr hw0)).mp a2)
  obtain ⟨t, c, u, hc, hu, heq⟩ := hf b q
  by_cases hex : ∃ p : Fin t × Fin m, P.logJacobian (u p.1 p.2) ≠ 0
  · -- a frame with the largest Jacobian
    obtain ⟨p₁, hp₁⟩ := hex
    obtain ⟨p₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin t × Fin m => v (P.logJacobian (u p.1 p.2))) ⟨p₁, Finset.mem_univ _⟩
    have hw0 : P.logJacobian (u p₀.1 p₀.2) ≠ 0 := by
      intro h0
      have := hmax p₁ (Finset.mem_univ _)
      rw [h0, map_zero] at this
      exact hp₁ (v.zero_iff.mp (le_antisymm this zero_le))
    refine ⟨u p₀.1 p₀.2, hw0, ?_, fun hj l => unitOff _ (hu p₀.1 p₀.2 l) hj⟩
    rw [← O.valuation_le_one_iff, ← div_div, heq, map_div₀, map_pow,
      div_le_one₀ (pow_pos (v.pos_iff.mpr hw0) m)]
    refine v.map_sum_le fun a _ => ?_
    rw [map_mul, map_prod]
    calc v (c a) * ∏ e, v (P.logJacobian (u a e))
        ≤ 1 * ∏ _e : Fin m, v (P.logJacobian (u p₀.1 p₀.2)) :=
          mul_le_mul' (reg _ (hc a)) (Finset.prod_le_prod fun e _ => hmax (a, e) (Finset.mem_univ _))
      _ = v (P.logJacobian (u p₀.1 p₀.2)) ^ m := by
          rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · -- every frame is degenerate: the form is a regular function or zero
    have hex : ∀ p : Fin t × Fin m, P.logJacobian (u p.1 p.2) = 0 := fun p =>
      not_not.mp (not_exists.mp hex p)
    obtain ⟨u₀, hu₀, hne⟩ := exists_unit_frame P O
    refine ⟨u₀, hne, ?_, fun _ l => hu₀ l⟩
    rw [← O.valuation_le_one_iff, ← div_div, heq]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero, div_one]
      refine v.map_sum_le fun a _ => ?_
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact reg _ (hc a)
    · have : ∑ a, c a * ∏ e, P.logJacobian (u a e) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (hex (a, ⟨0, hm⟩)), mul_zero]
      rw [this, zero_div, map_zero]
      exact zero_le

end LogForms

end Wave11SmoothCurve

open scoped LaurentSeries
open NumberField Module
open SharpMordellConjecture.Arithmetic.MilnorWood SharpMordellConjecture.Arithmetic.SmoothCurve

namespace Wave11SmoothCurve
namespace Anatomy

section RegularOff
variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- No nonzero Laurent series of positive order is algebraic over the coefficient field. -/
private theorem not_integral_of_pos_order {s : k⸨X⸩} (hs : 0 < s.order) : ¬ IsIntegral k s := by
  intro hint
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  -- the subalgebra of series without negative coefficients
  let T : Subalgebra k k⸨X⸩ :=
    { carrier := {t | ∀ n : ℤ, n < 0 → t.coeff n = 0}
      mul_mem' := by
        intro a b ha hb n hn
        rw [HahnSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        have hsum := (Finset.mem_antidiagonal.mp hij).2.2
        by_cases h1 : ij.1 < 0
        · rw [ha _ h1, zero_mul]
        · rw [hb _ (by omega), mul_zero]
      one_mem' := by
        intro n hn
        rw [HahnSeries.coeff_one, ite_eq_right (by omega)]
      add_mem' := by
        intro a b ha hb n hn
        rw [HahnSeries.coeff_add, ha n hn, hb n hn, add_zero]
      zero_mem' := fun n _ => HahnSeries.coeff_zero
      algebraMap_mem' := by
        intro c n hn
        rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] }
  have hsT : s ∈ T := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hn.trans hs)
  have hinv : s⁻¹ ∈ T := hint.inv_mem hsT
  have hi0 : s⁻¹ ≠ 0 := inv_ne_zero hs0
  have hord : s.order + (s⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul hs0 hi0, mul_inv_cancel₀ hs0, HahnSeries.order_one]
  have hlead : (s⁻¹).coeff (s⁻¹).order ≠ 0 := by
    rwa [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_ne_zero]
  exact hlead (hinv _ (by omega))

/-- The generating set of `regularOff j` as a subalgebra of the function field. -/
private def regularFunctions (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  one_mem' P _ _ := P.one_mem
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  zero_mem' P _ _ := P.zero_mem
  algebraMap_mem' c _ h1 _ := h1 c

/-- **`regularOff j` is the image of a subalgebra of the function field.** -/
theorem regularOff_eq_map (j : K →ₐ[k] k⸨X⸩) : regularOff j = (regularFunctions j).map j := by
  unfold regularOff
  rw [← Algebra.adjoin_eq (regularFunctions j), Algebra.adjoin_image]
  rfl

/-- **`regularOff j` is pointed: no element has positive order.**  A function regular away from the
point and vanishing at the point lies in every valuation ring of the function field over the
constants, so it is algebraic over the constants, and a Laurent series of positive order is not. -/
theorem regularOff_order_le (j : K →ₐ[k] k⸨X⸩) : ∀ f ∈ regularOff j, f.order ≤ 0 := by
  intro f hf
  rw [regularOff_eq_map] at hf
  obtain ⟨y, hy, rfl⟩ := hf
  by_contra hpos
  have hpos : 0 < (j y).order := not_le.mp hpos
  have hjy : j y ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hy0 : y ≠ 0 := by rintro rfl; exact hjy (map_zero j)
  refine not_integral_of_pos_order hpos ((isIntegral_algHom_iff j j.injective).mpr ?_)
  by_contra hni
  have hmem : y ∉ (integralClosure k K).toSubring := hni
  obtain ⟨V, hV, hyV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hmem
  refine hyV ?_
  have hk : ∀ a, algebraMap k K a ∈ V := fun a => hV ((integralClosure k K).algebraMap_mem a)
  by_cases hex : ∃ z ∈ V, (j z).order < 0
  · exact hy V hk hex
  · rcases V.mem_or_inv_mem y with h | h
    · exact h
    · exfalso
      refine hex ⟨y⁻¹, h, ?_⟩
      have hi0 : j y⁻¹ ≠ 0 := by rw [map_inv₀]; exact inv_ne_zero hjy
      have hord : (j y).order + (j y⁻¹).order = 0 := by
        rw [← HahnSeries.order_mul hjy hi0, ← map_mul, mul_inv_cancel₀ hy0, map_one,
          HahnSeries.order_one]
      omega

end RegularOff

section Shapes

/-- A forms bound can be weakened. -/
theorem formsLe_mono {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (H : FormsLe m A h) (hh : h ≤ h') : FormsLe m A h' :=
  fun η θ h1 h2 h3 => (H η θ h1 h2 h3).trans hh

/-- A disc bound can be weakened. -/
theorem heightLe_mono {F : Type} [Field F] {g : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (H : HeightLe g A h) (hh : h ≤ h') : HeightLe g A h' := by
  obtain ⟨E, i1, i2, i3, μ, ν, h1, h2, h3, h4⟩ := H
  exact ⟨E, i1, i2, i3, μ, ν, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))⟩

/-- The bound in `HeightWith` is the archive's `bound`. -/
theorem heightWith_iff (g r : ℕ) (a b B : ℝ) : HeightWith g r a b B ↔
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SharpMordellConjecture.Arithmetic.SmoothCurve F) (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))),
      finrank ℚ F ≤ r → C.genus = g → IsExpansion x j → C.IsGoodOutside S → ∀ m : ℕ, 0 < m →
        FormsLe m (extend (regularOff j) E) (m * finrank F E * bound S a b B) :=
  Iff.rfl

/-- **Pair 3 of 7, reduced to rings.**  If discs bound forms on every pointed Laurent algebra with
constant `c ≤ 4` per unit degree, then the archive's `HeightWith` conjunct with `B + 4 * r` follows from
its `DiscHeightAt` sibling with `B`.  No scheme-side input is used beyond the fact that `regularOff j`
is pointed, which is `regularOff_order_le`. -/
theorem discHeightAt_to_heightWith_of_ring (c : ℝ) (hc : c ≤ 4)
    (ring : ∀ (g : ℕ), 0 < g → ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (h : ℝ),
      (∀ f ∈ A, f.order ≤ 0) → HeightLe g A h →
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (m : ℕ), 0 < m →
        FormsLe m (extend A E) (m * finrank F E * (h + c * finrank ℚ F)))
    (g r : ℕ) (hg : 0 < g) (ε B : ℝ) (hD : DiscHeightAt g r ε B) :
    HeightWith g r (1 + ε) (1 + ε) (B + 4 * r) := by
  intro F E _ _ _ _ _ C x j S hr hgen hexp hgood m hm
  have H := ring g hg F (regularOff j) _ (regularOff_order_le j) (hD F C x j S hr hgen hexp hgood) E m hm
  refine formsLe_mono H ?_
  have h1 : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h3 : c * finrank ℚ F ≤ 4 * r := by nlinarith
  have h4 : (0 : ℝ) ≤ m * finrank F E := by positivity
  unfold bound
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- The constant `½ log (256 / π)` of the paper proof of discs-bound-forms is at most `4`. -/
theorem half_log_const_le_four : Real.log (256 / Real.pi) / 2 ≤ 4 := by
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : Real.log (256 / Real.pi) ≤ Real.log 256 :=
    Real.log_le_log (by positivity) (div_le_self (by norm_num) hπ)
  have h2 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_two_lt_d9
  linarith

/-- **Pair 3 in the archive's shape.**  The conjunct of `HeightAckermannBounds` at `(s, g)`:
the `HeightWith` half with `ack 19 (s + 5) + 4 * s` follows from the `DiscHeightAt` half with
`ack 19 (s + 5)`, given the ring-side statement. -/
theorem heightAckermann_pair_of_ring (c : ℝ) (hc : c ≤ 4)
    (ring : ∀ (g : ℕ), 0 < g → ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (h : ℝ),
      (∀ f ∈ A, f.order ≤ 0) → HeightLe g A h →
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (m : ℕ), 0 < m →
        FormsLe m (extend A E) (m * finrank F E * (h + c * finrank ℚ F)))
    (s g : ℕ) (hg : 0 < g) (hD : DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5))) :
    HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s) :=
  discHeightAt_to_heightWith_of_ring c hc ring g s hg _ _ hD

end Shapes

end Anatomy

namespace GenusZero

section Lattice
variable {k K M : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup M] [Module K M] [Module k M]

/-- Logarithmic derivative of `t / (1 - t)`. -/
private theorem dlog_ratio (δ : Derivation k K M) (t : K) (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) :
    (t / (1 - t))⁻¹ • δ (t / (1 - t)) = (t * (1 - t))⁻¹ • δ t := by
  have h1 : δ (1 - t) = -δ t := by rw [map_sub, Derivation.map_one_eq_zero, zero_sub]
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, h1, smul_neg, neg_smul, neg_neg,
    smul_smul, ← add_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- Logarithmic derivative of `1 - t`. -/
private theorem dlog_one_sub (δ : Derivation k K M) (t : K) :
    (1 - t)⁻¹ • δ (1 - t) = (-(1 - t)⁻¹) • δ t := by
  rw [map_sub, Derivation.map_one_eq_zero, zero_sub, smul_neg, neg_smul]

/-- A polynomial of degree at most `m` with coefficients in a valuation ring, divided by `t ^ m`,
lies in the ring when `t⁻¹` does. -/
private theorem aeval_div_pow_mem (W : ValuationSubring K) (t : K) (ht0 : t ≠ 0) (ht : t⁻¹ ∈ W)
    (P : Polynomial k) (m : ℕ) (hdeg : P.natDegree ≤ m) (hc : ∀ i, algebraMap k K (P.coeff i) ∈ W) :
    Polynomial.aeval t P * t⁻¹ ^ m ∈ W := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : P.coeff i • t ^ i * t⁻¹ ^ m = algebraMap k K (P.coeff i) * t⁻¹ ^ (m - i) := by
    rw [Algebra.smul_def, mul_assoc]
    congr 1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le him
    rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
  rw [e]
  exact W.mul_mem _ _ (hc i) (pow_mem ht _)

/-- A polynomial with coefficients in a valuation ring takes values in the ring on its elements. -/
private theorem aeval_mem (W : ValuationSubring K) (t : K) (ht : t ∈ W) (P : Polynomial k)
    (hc : ∀ i, algebraMap k K (P.coeff i) ∈ W) : Polynomial.aeval t P ∈ W := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact W.mul_mem _ _ (hc i) (pow_mem ht _)

end Lattice

section Scheme
variable {k K : Type} [Field k] [Field K] [Algebra k K]
open KaehlerDifferential

/-- **Three-point lattice, scheme side.**  On any function field `K` over `k` and for any `t ≠ 0, 1`,
the form `P(t) dt^m / (t (1 - t))^m` with `deg P ≤ m` and `v`-integral coefficients satisfies the
archive's `IsLogarithmic` at `v`.  The witness is `u = t / (1 - t)` on valuation rings containing `t`
and `u = 1 - t` on the others. -/
theorem isLogarithmic_three_point (m : ℕ) (v : AbsoluteValue k ℝ) (t : K) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (P : Polynomial k) (hdeg : P.natDegree ≤ m) (hint : ∀ i, v (P.coeff i) ≤ 1) :
    IsLogarithmic ((Polynomial.aeval t P / (t * (1 - t)) ^ m) • power k m (D k K t)) v := by
  intro W hW
  have hc : ∀ i, algebraMap k K (P.coeff i) ∈ W := fun i => (hW _).mpr (hint i)
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  have hpow : ∀ s : K, power k m (s • D k K t) = s ^ m • power k m (D k K t) := by
    intro s
    unfold power
    have := MultilinearMap.map_smul_univ (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄k]))
      (fun _ => s) (fun _ => D k K t)
    simpa using this
  by_cases htW : t ∈ W
  · refine ⟨Polynomial.aeval t P, aeval_mem W t htW P hc, t / (1 - t), ?_⟩
    rw [dlog_ratio (D k K) t ht0 h1t, hpow, smul_smul, inv_pow, div_eq_mul_inv]
  · have htinv : t⁻¹ ∈ W := (W.mem_or_inv_mem t).resolve_left htW
    refine ⟨(-1) ^ m * (Polynomial.aeval t P * t⁻¹ ^ m),
      W.mul_mem _ _ (pow_mem (W.neg_mem _ W.one_mem) m) (aeval_div_pow_mem W t ht0 htinv P m hdeg hc),
      1 - t, ?_⟩
    rw [dlog_one_sub (D k K) t, hpow, smul_smul]
    congr 1
    have h : (-(1 - t)⁻¹) ^ m = (-1) ^ m * ((1 - t) ^ m)⁻¹ := by rw [neg_pow, inv_pow]
    have h2 : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [h, mul_pow, div_eq_mul_inv, mul_inv, inv_pow]
    linear_combination (-(Polynomial.aeval t P * (t ^ m)⁻¹ * ((1 - t) ^ m)⁻¹)) * h2

end Scheme

section Abc
open AbcInequalityRationals.AbcStatement

/-- **`diffHeight (0, a, c) = log c`** for coprime integers `0 < a < c`, on the archive's definition. -/
theorem diffHeight_three (a c : ℤ) (ha : 0 < a) (hac : a < c) (hcop : IsCoprime a c) :
    diffHeight ![(0 : ℚ), (a : ℚ), (c : ℚ)] = Real.log c := by
  let z : Fin 3 → ℤ := ![0, a, c]
  let x : Fin 3 × Fin 3 → ℤ := fun p => z p.1 - z p.2
  have hfun : (fun p : Fin 3 × Fin 3 => (![(0 : ℚ), (a : ℚ), (c : ℚ)]) p.1 - (![(0 : ℚ), (a : ℚ), (c : ℚ)]) p.2) =
      ((↑) : ℤ → ℚ) ∘ x := by
    funext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [x, z]
  have hgcd : Finset.univ.gcd x = 1 := by
    have h1 : Finset.univ.gcd x ∣ a := by
      have := Finset.gcd_dvd (f := x) (Finset.mem_univ ((1 : Fin 3), (0 : Fin 3)))
      simpa [x, z] using this
    have h2 : Finset.univ.gcd x ∣ c := by
      have := Finset.gcd_dvd (f := x) (Finset.mem_univ ((2 : Fin 3), (0 : Fin 3)))
      simpa [x, z] using this
    have hunit : IsUnit (Finset.univ.gcd x) := hcop.isUnit_of_dvd' h1 h2
    have hnorm := Finset.normalize_gcd (s := (Finset.univ : Finset (Fin 3 × Fin 3))) (f := x)
    rw [← hnorm]
    exact normalize_eq_one.mpr hunit
  have hsup : (⨆ p, |x p|) = c := by
    apply le_antisymm
    · refine ciSup_le fun p => ?_
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [x, z, abs_le] <;> omega
    · have h0 : |x ((2 : Fin 3), (0 : Fin 3))| = c := by
        simp [x, z, abs_of_pos (ha.trans hac)]
      calc c = |x ((2 : Fin 3), (0 : Fin 3))| := h0.symm
        _ ≤ ⨆ p, |x p| := le_ciSup (f := fun p => |x p|) (Set.finite_range _).bddAbove _
  unfold diffHeight
  rw [hfun, Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd, hsup]

/-- Exponentiating a logarithmic bound. -/
private theorem exp_bound {c R : ℕ} (hc : 0 < c) (hR : 0 < R) {κ L B : ℝ} (hκ : 0 ≤ κ)
    (hL : L ≤ Real.log R) (h : Real.log c ≤ κ * L + B) : (c : ℝ) ≤ Real.exp B * (R : ℝ) ^ κ := by
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have h2 : Real.log c ≤ B + Real.log R * κ := by nlinarith [mul_le_mul_of_nonneg_left hL hκ]
  calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hc').symm
    _ ≤ Real.exp (B + Real.log R * κ) := Real.exp_le_exp.mpr h2
    _ = Real.exp B * (R : ℝ) ^ κ := by rw [Real.exp_add, Real.rpow_def_of_pos hR']

private theorem radical_pos (n : ℕ) : 0 < naturalRadical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem coprime_cast {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c) : IsCoprime (a : ℤ) (c : ℤ) := by
  rw [Nat.isCoprime_iff_coprime, ← habc]
  exact Nat.coprime_self_add_right.mpr hab

private theorem factor_three (a c : ℚ) :
    (Polynomial.X * (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C c) : Polynomial ℚ).map (algebraMap ℚ ℚ) =
      ∏ i, (Polynomial.X - Polynomial.C ((![(0 : ℚ), a, c]) i)) := by
  have : algebraMap ℚ ℚ = RingHom.id ℚ := Subsingleton.elim _ _
  rw [this, Polynomial.map_id, Fin.prod_univ_three]
  simp

/-- **Discs give abc directly.**  The polynomial branch of the archive's `Pair.DiscLe`, applied to a
genus-zero pair of degree three whose divisor is cut out by `T (T - a) (T - c)`, bounds
`diffHeight (0, a, c) = log c`.  Hence `DiscMordell G` gives the archive's `NaturalInequalityAt` with
exponent `1 + 1 / (s + 1)` and constant `exp (G s)` for every `s ≥ 3`, provided the three-point pairs
exist with conductor at most `log rad (abc)`.  That existence is the only scheme-side input; it is a
hypothesis here and is not proved. -/
theorem naturalInequalityAt_of_discMordell (G : ℕ → ℕ) (hG : DiscMordell G) (s : ℕ) (hs : 3 ≤ s)
    (model : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      ∃ (P : Pair ℚ) (u : P.C.field), P.C.genus = 0 ∧ P.degree = 3 ∧
        P.IsPolynomial u (Polynomial.X * (Polynomial.X - Polynomial.C (a : ℚ)) * (Polynomial.X - Polynomial.C (c : ℚ))) ∧
        P.conductor ≤ Real.log (naturalRadical (a * b * c))) :
    NaturalInequalityAt (1 / (s + 1)) (Real.exp (G s)) := by
  intro a b c ha hb hab habc
  obtain ⟨P, u, hgen, hdeg, hpoly, hcond⟩ := model a b c ha hb hab habc
  have hD := hG s ℚ P (by rw [Module.finrank_self]; omega) (by omega)
  have h1 := hD.1 ℚ u _ 3 ![(0 : ℚ), (a : ℚ), (c : ℚ)] hpoly (factor_three a c)
  have hlog := diffHeight_three (a : ℤ) (c : ℤ) (by exact_mod_cast ha) (by exact_mod_cast (by omega : a < c))
    (coprime_cast hab habc)
  simp only [Int.cast_natCast] at hlog
  rw [hlog, Module.finrank_self, Nat.cast_one, one_mul] at h1
  have hκ : (0 : ℝ) ≤ 1 + 1 / ((s : ℝ) + 1) := by positivity
  exact exp_bound (by omega) (radical_pos _) hκ hcond (by exact_mod_cast h1)

/-- **Heights of three points give abc.**  The same consumer for the archive's `LineHeightWith 3`. -/
theorem naturalInequalityAt_of_lineHeightWith (r : ℕ) (hr : 1 ≤ r) (ε B : ℝ) (hε : 0 ≤ ε)
    (hL : LineHeightWith 3 r (1 + ε) (1 + ε) B)
    (model : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      ∃ (P : Pair ℚ) (u : P.C.field) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))),
        P.IsPolynomial u (Polynomial.X * (Polynomial.X - Polynomial.C (a : ℚ)) * (Polynomial.X - Polynomial.C (c : ℚ))) ∧ P.IsGoodOutside S ∧
        ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ≤ Real.log (naturalRadical (a * b * c))) :
    NaturalInequalityAt ε (Real.exp B) := by
  intro a b c ha hb hab habc
  obtain ⟨P, u, S, hpoly, hgood, hS⟩ := model a b c ha hb hab habc
  have h1 := hL ℚ ℚ P u _ ![(0 : ℚ), (a : ℚ), (c : ℚ)] S (by rw [Module.finrank_self]; exact hr) hpoly
    (factor_three a c) hgood
  have hlog := diffHeight_three (a : ℤ) (c : ℤ) (by exact_mod_cast ha) (by exact_mod_cast (by omega : a < c))
    (coprime_cast hab habc)
  simp only [Int.cast_natCast] at hlog
  rw [hlog, Module.finrank_self, Nat.cast_one, div_one] at h1
  unfold bound at h1
  rw [Rat.numberField_discr] at h1
  simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero] at h1
  exact exp_bound (by omega) (radical_pos _) (by linarith) hS h1

/-- **Scaling.**  Equal weights on `log a`, `log b`, `log c` cannot bound `log c`: at `a = 1` the
symmetric mean is at most `(2/3) log c`.  This is why the `m = 3` forms height alone does not give abc. -/
theorem equal_weights_scaling (N : ℕ) (hN : 2 ≤ N) :
    (1 / 3 : ℝ) * (Real.log 1 + Real.log ((N - 1 : ℕ) : ℝ) + Real.log N) ≤ 2 / 3 * Real.log N := by
  have h1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have h2 : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log h1 (by exact_mod_cast Nat.sub_le N 1)
  rw [Real.log_one]
  linarith

/-- **Unequal weights.**  A bound on a weighted mean with weight `γ > 0` on `log c` and nonnegative
weights on `log a`, `log b` bounds `log c` with the loss `1 / γ`.  With `γ = 1 - 2 ε'` this is the
all-`m` route from the genus-zero forms height to abc. -/
theorem weighted_mean_bounds_log (a b c : ℕ) (α β γ R : ℝ) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 < γ) (h : α * Real.log a + β * Real.log b + γ * Real.log c ≤ R) :
    Real.log c ≤ R / γ := by
  have h1 : 0 ≤ Real.log a := Real.log_natCast_nonneg a
  have h2 : 0 ≤ Real.log b := Real.log_natCast_nonneg b
  rw [le_div_iff₀ hγ]
  nlinarith [mul_nonneg hα h1, mul_nonneg hβ h2]

end Abc

end GenusZero

end Wave11SmoothCurve
