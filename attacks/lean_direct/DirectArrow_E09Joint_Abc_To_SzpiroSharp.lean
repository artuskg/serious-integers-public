import Mathlib
import AbcInequalityFields
import AbcInequalityRationals
import SzpiroConjectureSharp
import SzpiroConjecture

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-
Partial source deliverable for W7-L1 / E09-Joint.
The requested filename is retained, but none of the four locked implication
signatures is asserted here. These helper proofs require compilation in the
specified Lean 4.34.1 / Mathlib environment; no local compiler was available.
The archive imports are unchanged. Conditional reductions retain their
hypotheses explicitly. The measure-theoretic area bound, arithmetic conductor
bridges, Tamagawa bounds, field height/radical estimates, and the full ordinary
Szpiro constant/computability gates remain open.
-/

namespace E09Joint

/- Field source specializations and elementary reductions. -/
open NumberField Module


theorem absoluteLogHeight_bridge
    {F : Type} [Field F] [NumberField F] (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight x =
      SzpiroConjectureSharp.AbcStatement.absoluteLogHeight x := by
  rfl

theorem abcFields_at_szpiroIndex
    (h : AbcInequalityFields.Statement)
    (d m : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    SzpiroConjectureSharp.AbcStatement.absoluteLogHeight x ≤
      (1 + 1 / (36 * (m : ℝ) + 41)) *
        (AbcInequalityFields.AbcStatement.logarithmicRadical x +
          Real.log |(discr F : ℝ)| / d) +
        ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) : ℕ) : ℝ) := by
  have habc := h.2.1 d (36 * m + 40) F hd x hx0 hx1
  have hden : (((36 * m + 40 : ℕ) : ℝ) + 1) =
      36 * (m : ℝ) + 41 := by
    push_cast
    ring
  have hidx : (36 * m + 40) + 2 = 36 * m + 42 := by omega
  rw [absoluteLogHeight_bridge, hden, hidx] at habc
  exact habc

theorem logMinDisc_le_naiveCurveHeight
    {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) :
    SzpiroConjectureSharp.Corollaries.logMinDisc W ≤
      SzpiroConjectureSharp.Corollaries.naiveCurveHeight W := by
  classical
  unfold SzpiroConjectureSharp.Corollaries.naiveCurveHeight
  apply le_add_of_nonneg_right
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro σ _hσ
    exact Real.log_nonneg (le_max_left 1 ‖σ
      (SzpiroConjectureSharp.Corollaries.jInv W)‖)
  · exact Nat.cast_nonneg _

theorem generalised_implies_discriminant
    (C : ℕ → ℕ → ℕ)
    (h : SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith C) :
    SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith C := by
  intro d m F _instF _instNF hd W hΔ
  exact (logMinDisc_le_naiveCurveHeight W).trans (h d m F hd W hΔ)

theorem szpiro_denominator_identity (m : ℕ) :
    1 - 5 * (1 / (36 * (m : ℝ) + 41)) =
      36 * ((m : ℝ) + 1) / (36 * (m : ℝ) + 41) := by
  have hq : 36 * (m : ℝ) + 41 ≠ 0 := by positivity
  field_simp [hq]; ring

theorem szpiro_denominator_pos (m : ℕ) :
    0 < 1 - 5 * (1 / (36 * (m : ℝ) + 41)) := by
  rw [szpiro_denominator_identity]
  positivity

theorem szpiro_slope_identity (m : ℕ) :
    6 * (1 + 1 / (36 * (m : ℝ) + 41)) /
        (1 - 5 * (1 / (36 * (m : ℝ) + 41))) =
      6 + 1 / ((m : ℝ) + 1) := by
  rw [szpiro_denominator_identity]
  have hq : 36 * (m : ℝ) + 41 ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq, hm]; ring

theorem szpiro_multiplier_identity (m : ℕ) :
    6 / (1 - 5 * (1 / (36 * (m : ℝ) + 41))) =
      (36 * (m : ℝ) + 41) / (6 * ((m : ℝ) + 1)) := by
  rw [szpiro_denominator_identity]
  have hq : 36 * (m : ℝ) + 41 ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq, hm]; ring

theorem szpiro_multiplier_le (m : ℕ) :
    6 / (1 - 5 * (1 / (36 * (m : ℝ) + 41))) ≤ 41 / 6 := by
  rw [szpiro_multiplier_identity]
  apply (div_le_iff₀ (by positivity : 0 < 6 * ((m : ℝ) + 1))).2
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

theorem szpiro_multiplier_lt_seven (m : ℕ) :
    6 / (1 - 5 * (1 / (36 * (m : ℝ) + 41))) < 7 := by
  exact lt_of_le_of_lt (szpiro_multiplier_le m) (by norm_num)

/- The tame auxiliary inequality in the proposed blueprint is false. -/
theorem tame_threshold_triple :
    (3 : ℕ) ≤ 3 ∧ (4 : ℕ) ≤ 5 ∧
      min (min (3 * 3) (2 * 4)) (8 : ℕ) = 8 := by
  norm_num

theorem tame_local_audit_counterexample :
    ¬ ((6 + 1 / ((0 : ℝ) + 1)) * ((1 : ℝ) - 2) +
      min (min (3 * 3) (2 * 4)) (8 : ℝ) ≤ 0) := by
  norm_num

/- Polynomial identity, proved by expanding the literal invariant definitions. -/
theorem c4_c6_discriminant_identity
    {R : Type} [CommRing R] (W : WeierstrassCurve R) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem tame_radical_accounting
    (A B D : ℕ) (hmin : A ≤ 3 ∨ B ≤ 5) :
    min (min (3 * A) (2 * B)) D +
        (if 3 * A = D ∧ 2 * B = D then 0 else 1) ≤
      A + B + (if D = 0 then 0 else if A = 0 then 1 else 2) := by
  have hgA : min (min (3 * A) (2 * B)) D ≤ 3 * A :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hgB : min (min (3 * A) (2 * B)) D ≤ 2 * B :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hgD : min (min (3 * A) (2 * B)) D ≤ D := min_le_right _ _
  split_ifs <;> omega

theorem normalized_j_identity
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    SzpiroConjectureSharp.Corollaries.jInv W / 1728 =
      W.c₄ ^ 3 / (1728 * W.Δ) := by
  simp only [SzpiroConjectureSharp.Corollaries.jInv, div_div]
  congr 1; ring

theorem normalized_j_sub_one_identity
    {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.jInv W / 1728 - 1 =
      W.c₆ ^ 2 / (1728 * W.Δ) := by
  rw [normalized_j_identity]
  have hden : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero (by norm_num) hΔ
  apply (eq_div_iff hden).2
  rw [sub_mul, div_mul_cancel₀ _ hden, one_mul]
  linear_combination c4_c6_discriminant_identity W

theorem normalized_j_ne_zero_one
    {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.jInv W / 1728 ≠ 0 ∧
      SzpiroConjectureSharp.Corollaries.jInv W / 1728 ≠ 1 := by
  have hden : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero (by norm_num) hΔ
  constructor
  · rw [normalized_j_identity]
    exact div_ne_zero (pow_ne_zero _ h4) hden
  · intro hx
    have hz : W.c₆ ^ 2 / ((1728 : F) * W.Δ) = 0 := by
      rw [← normalized_j_sub_one_identity W hΔ, hx, sub_self]
    exact (div_ne_zero (pow_ne_zero _ h6) hden) hz

theorem abcFields_at_normalized_j
    (h : AbcInequalityFields.Statement)
    (d m : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0) :
    SzpiroConjectureSharp.AbcStatement.absoluteLogHeight
        (SzpiroConjectureSharp.Corollaries.jInv W / 1728) ≤
      (1 + 1 / (36 * (m : ℝ) + 41)) *
        (AbcInequalityFields.AbcStatement.logarithmicRadical
            (SzpiroConjectureSharp.Corollaries.jInv W / 1728) +
          Real.log |(discr F : ℝ)| / d) +
        ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) : ℕ) : ℝ) := by
  obtain ⟨hx0, hx1⟩ := normalized_j_ne_zero_one W hΔ h4 h6
  exact abcFields_at_szpiroIndex h d m F hd
    (SzpiroConjectureSharp.Corollaries.jInv W / 1728) hx0 hx1

/- Rational source specializations and analytic reductions. -/
theorem rationalTower_eq_sharpTower (h x : ℕ) :
    AbcInequalityRationals.AbcStatement.tower h x =
      SzpiroConjectureSharp.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
      change 2 ^ AbcInequalityRationals.AbcStatement.tower h x =
        2 ^ SzpiroConjectureSharp.AbcStatement.tower h x
      rw [ih]

theorem integerConstant_eq_rationalTower (n : ℕ) :
    SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant n =
      AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) := by
  exact (rationalTower_eq_sharpTower 3 (12 * n + 90)).symm

theorem abc_rationals_at_n_add_five
    (h : AbcInequalityRationals.Statement) (n : ℕ) :
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt
      (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
        (n + 5) : ℕ) := by
  rw [integerConstant_eq_rationalTower]
  exact h (n + 5)

theorem abc_rationals_normalized_bound
    (h : AbcInequalityRationals.Statement) (n a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hsum : a + b = c) :
    (c : ℝ) ≤
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
        (n + 5) : ℕ) *
      (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^
        ((1 : ℝ) + 1 / ((n + 5 : ℕ) + 1)) := by
  exact abc_rationals_at_n_add_five h n a b c ha hb hab hsum

theorem twoCubic_depressed (W : WeierstrassCurve ℂ) (z : ℂ) :
    SzpiroConjectureSharp.Corollaries.twoCubic W (z - W.b₂ / 12) =
      4 * z ^ 3 - W.c₄ / 12 * z - W.c₆ / 216 := by
  simp only [SzpiroConjectureSharp.Corollaries.twoCubic,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring


theorem disc_polynomial_bound (B a b r : ℝ)
    (hr : 0 ≤ r) (ha : a ≤ B ^ 4) (hb : b ≤ B ^ 6)
    (hR : r ≤ B ^ 2 / 6) :
    4 * r ^ 3 + a / 12 * r + b / 216 ≤ B ^ 6 / 27 := by
  have hR0 : 0 ≤ B ^ 2 / 6 := by positivity
  have hcubic : r ^ 3 ≤ (B ^ 2 / 6) ^ 3 := by
    have hprod : 0 ≤ (B ^ 2 / 6 - r) *
        ((B ^ 2 / 6) ^ 2 + (B ^ 2 / 6) * r + r ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hR) (by positivity)
    nlinarith
  have hlinear : a / 12 * r ≤ B ^ 4 / 12 * (B ^ 2 / 6) := by
    calc
      a / 12 * r ≤ B ^ 4 / 12 * r :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ha (by norm_num)) hr
      _ ≤ B ^ 4 / 12 * (B ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
  calc
    4 * r ^ 3 + a / 12 * r + b / 216 ≤
        4 * (B ^ 2 / 6) ^ 3 + B ^ 4 / 12 * (B ^ 2 / 6) + B ^ 6 / 216 :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hcubic (by norm_num)) hlinear)
        (div_le_div_of_nonneg_right hb (by norm_num))
    _ = B ^ 6 / 27 := by ring

theorem twoCubic_norm_on_disc (W : WeierstrassCurve ℂ) (B : ℝ) (z : ℂ)
    (h4 : ‖W.c₄‖ ≤ B ^ 4) (h6 : ‖W.c₆‖ ≤ B ^ 6)
    (hz : ‖z‖ ≤ B ^ 2 / 6) :
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W (z - W.b₂ / 12)‖ ≤
      B ^ 6 / 27 := by
  rw [twoCubic_depressed]
  calc
    ‖4 * z ^ 3 - W.c₄ / 12 * z - W.c₆ / 216‖ ≤
        ‖4 * z ^ 3 - W.c₄ / 12 * z‖ + ‖W.c₆ / 216‖ :=
      norm_sub_le _ _
    _ ≤ (‖4 * z ^ 3‖ + ‖W.c₄ / 12 * z‖) + ‖W.c₆ / 216‖ :=
      add_le_add_left (norm_sub_le _ _) _
    _ = 4 * ‖z‖ ^ 3 + ‖W.c₄‖ / 12 * ‖z‖ + ‖W.c₆‖ / 216 := by
      norm_num [norm_mul, norm_div, norm_pow]
    _ ≤ B ^ 6 / 27 :=
      disc_polynomial_bound B ‖W.c₄‖ ‖W.c₆‖ ‖z‖ (norm_nonneg z) h4 h6 hz

theorem faltingsHeightInt_le_log_of_area_lower_bound
    (W : WeierstrassCurve ℤ) (B : ℝ) (hB : 0 < B)
    (harea : (B ^ 2)⁻¹ ≤
      SzpiroConjectureSharp.Corollaries.curveArea
        (W.map (Int.castRingHom ℂ))) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B := by
  have hpos : 0 < (B ^ 2)⁻¹ := by positivity
  have hlog := Real.log_le_log hpos harea
  simp only [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hlog
  unfold SzpiroConjectureSharp.Corollaries.faltingsHeightInt
  nlinarith

theorem faltingsHeightInt_le_log_of_area_zero
    (W : WeierstrassCurve ℤ) (B : ℝ) (hB : 1 ≤ B)
    (harea : SzpiroConjectureSharp.Corollaries.curveArea
      (W.map (Int.castRingHom ℂ)) = 0) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B := by
  simpa [SzpiroConjectureSharp.Corollaries.faltingsHeightInt, harea]
    using Real.log_nonneg hB

theorem faltingsHeightInt_le_log_of_not_integrable
    (W : WeierstrassCurve ℤ) (B : ℝ) (hB : 1 ≤ B)
    (hi : ¬ MeasureTheory.Integrable (fun x : ℂ =>
      ‖SzpiroConjectureSharp.Corollaries.twoCubic
        (W.map (Int.castRingHom ℂ)) x‖⁻¹)) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B := by
  apply faltingsHeightInt_le_log_of_area_zero W B hB
  simp [SzpiroConjectureSharp.Corollaries.curveArea,
    MeasureTheory.integral_undef hi]

/- Exact bridges from sharp Szpiro to ordinary Szpiro. -/
theorem sharp_integerConstant_eq (n : ℕ) :
    SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant n =
      SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant n := by
  rfl

theorem sharp_sizeRoot_eq (ε K : ℝ) (N : ℕ) :
    SzpiroConjectureSharp.Corollaries.sizeRoot ε K N =
      SzpiroConjecture.Corollaries.sizeRoot ε K N := by
  rfl

theorem sharp_isGloballyMinimal_iff (W : WeierstrassCurve ℤ) :
    SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W ↔
      SzpiroConjecture.Corollaries.IsGloballyMinimal W := by
  rfl

section NumberField

variable {F : Type} [Field F] [NumberField F]

theorem sharp_logMinDisc_eq (W : WeierstrassCurve F) :
    SzpiroConjectureSharp.Corollaries.logMinDisc W =
      SzpiroConjecture.Corollaries.logMinDisc W := by
  rfl

theorem sharp_logTameCond_eq (W : WeierstrassCurve F) :
    SzpiroConjectureSharp.Corollaries.logTameCond W =
      SzpiroConjecture.Corollaries.logTameCond W := by
  rfl

end NumberField

theorem sharp_szpiroFieldSharpWith_iff (C : ℕ → ℕ → ℕ) :
    SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith C ↔
      SzpiroConjecture.Corollaries.SzpiroFieldSharpWith C := by
  rfl

def kodairaEquiv :
    SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol ≃
      SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol where
  toFun
    | .typeI n => .typeI n
    | .typeII => .typeII
    | .typeIII => .typeIII
    | .typeIV => .typeIV
    | .typeIStar n => .typeIStar n
    | .typeIVStar => .typeIVStar
    | .typeIIIStar => .typeIIIStar
    | .typeIIStar => .typeIIStar
  invFun
    | .typeI n => .typeI n
    | .typeII => .typeII
    | .typeIII => .typeIII
    | .typeIV => .typeIV
    | .typeIStar n => .typeIStar n
    | .typeIVStar => .typeIVStar
    | .typeIIIStar => .typeIIIStar
    | .typeIIStar => .typeIIStar
  left_inv κ := by cases κ <;> rfl
  right_inv κ := by cases κ <;> rfl

theorem kodaira_componentCount_eq
    (κ : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol) :
    (kodairaEquiv κ).componentCount = κ.componentCount := by
  cases κ <;> rfl

section Padic

variable {p : ℕ} [Fact p.Prime]

theorem sharp_isTateForm_iff (W : WeierstrassCurve ℤ_[p])
    (κ : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W κ ↔
      SzpiroConjecture.Corollaries.ConductorCount.IsTateForm W (kodairaEquiv κ) := by
  cases κ with
  | typeI n => rfl
  | typeII => rfl
  | typeIII => rfl
  | typeIV => rfl
  | typeIStar n => cases n <;> rfl
  | typeIVStar => rfl
  | typeIIIStar => rfl
  | typeIIStar => rfl

theorem sharp_oggValues_eq (E : WeierstrassCurve ℚ_[p]) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues E =
      SzpiroConjecture.Corollaries.ConductorCount.oggValues E := by
  ext f
  constructor
  · rintro ⟨W, κ, hM, hT, hf⟩
    refine ⟨W, kodairaEquiv κ, hM, (sharp_isTateForm_iff W κ).mp hT, ?_⟩
    simpa only [kodaira_componentCount_eq] using hf
  · rintro ⟨W, κ, hM, hT, hf⟩
    obtain ⟨κ', rfl⟩ := kodairaEquiv.surjective κ
    refine ⟨W, κ', hM, (sharp_isTateForm_iff W κ').mpr hT, ?_⟩
    simpa only [kodaira_componentCount_eq] using hf

theorem sharp_conductorExponent_eq (E : WeierstrassCurve ℚ_[p]) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent E =
      SzpiroConjecture.Corollaries.ConductorCount.conductorExponent E := by
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent
    SzpiroConjecture.Corollaries.ConductorCount.conductorExponent
  rw [sharp_oggValues_eq]

end Padic

theorem sharp_conductor_eq (E : WeierstrassCurve ℚ) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductor E =
      SzpiroConjecture.Corollaries.ConductorCount.conductor E := by
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor
    SzpiroConjecture.Corollaries.ConductorCount.conductor
  congr 1
  funext p
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [sharp_conductorExponent_eq]

theorem sharp_overRationals_implies_szpiro_overRationals
    (h : SzpiroConjectureSharp.OverRationals) :
    SzpiroConjecture.OverRationals := by
  intro n W hΔ hW B hB
  have hB' : B = SzpiroConjectureSharp.Corollaries.sizeRoot
      (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor
        (W.baseChange ℚ)) := by
    simpa only [sharp_conductor_eq, sharp_sizeRoot_eq, sharp_integerConstant_eq] using hB
  exact (h n W hΔ ((sharp_isGloballyMinimal_iff W).mpr hW) B hB').1

end E09Joint

#print axioms E09Joint.absoluteLogHeight_bridge
#print axioms E09Joint.abcFields_at_szpiroIndex
#print axioms E09Joint.logMinDisc_le_naiveCurveHeight
#print axioms E09Joint.generalised_implies_discriminant
#print axioms E09Joint.szpiro_denominator_identity
#print axioms E09Joint.szpiro_denominator_pos
#print axioms E09Joint.szpiro_slope_identity
#print axioms E09Joint.szpiro_multiplier_identity
#print axioms E09Joint.szpiro_multiplier_le
#print axioms E09Joint.szpiro_multiplier_lt_seven
#print axioms E09Joint.tame_threshold_triple
#print axioms E09Joint.tame_local_audit_counterexample
#print axioms E09Joint.c4_c6_discriminant_identity
#print axioms E09Joint.tame_radical_accounting
#print axioms E09Joint.normalized_j_identity
#print axioms E09Joint.normalized_j_sub_one_identity
#print axioms E09Joint.normalized_j_ne_zero_one
#print axioms E09Joint.abcFields_at_normalized_j
#print axioms E09Joint.rationalTower_eq_sharpTower
#print axioms E09Joint.integerConstant_eq_rationalTower
#print axioms E09Joint.abc_rationals_at_n_add_five
#print axioms E09Joint.abc_rationals_normalized_bound
#print axioms E09Joint.twoCubic_depressed
#print axioms E09Joint.disc_polynomial_bound
#print axioms E09Joint.twoCubic_norm_on_disc
#print axioms E09Joint.faltingsHeightInt_le_log_of_area_lower_bound
#print axioms E09Joint.faltingsHeightInt_le_log_of_area_zero
#print axioms E09Joint.faltingsHeightInt_le_log_of_not_integrable
#print axioms E09Joint.sharp_integerConstant_eq
#print axioms E09Joint.sharp_sizeRoot_eq
#print axioms E09Joint.sharp_isGloballyMinimal_iff
#print axioms E09Joint.sharp_logMinDisc_eq
#print axioms E09Joint.sharp_logTameCond_eq
#print axioms E09Joint.sharp_szpiroFieldSharpWith_iff
#print axioms E09Joint.kodaira_componentCount_eq
#print axioms E09Joint.sharp_isTateForm_iff
#print axioms E09Joint.sharp_oggValues_eq
#print axioms E09Joint.sharp_conductorExponent_eq
#print axioms E09Joint.sharp_conductor_eq
#print axioms E09Joint.sharp_overRationals_implies_szpiro_overRationals
