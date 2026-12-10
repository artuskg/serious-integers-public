import Mathlib
import AbcInequalityFields
import SzpiroConjectureSharp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-
W9-05: partial result, uncompiled source.

This module contains archive-level elementary lemmas, integer local
inequalities, and a real-variable absorption theorem. It does not establish
minimal-model existence in the zero-minimum case, the local-model/order
bridge, the global height identities, or the requested OverField implication.
The real-variable absorption theorem states its analytic premises explicitly.
-/

namespace W905

open NumberField Module IsDedekindDomain
open SzpiroConjectureSharp.Corollaries

theorem absoluteLogHeight_eq {F : Type} [Field F] [NumberField F] (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight x =
      SzpiroConjectureSharp.AbcStatement.absoluteLogHeight x := by
  rfl

theorem logMinDisc_le_naiveCurveHeight
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    logMinDisc W ≤ naiveCurveHeight W := by
  classical
  unfold naiveCurveHeight
  apply le_add_of_nonneg_right
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro σ hσ
    exact Real.log_nonneg (le_max_left _ _)
  · positivity

theorem generalised_implies_discriminant
    {C : ℕ → ℕ → ℕ} (h : GeneralisedSzpiroFieldSharpWith C) :
    SzpiroFieldSharpWith C := by
  intro d m F instF instNF hd W hΔ
  exact (logMinDisc_le_naiveCurveHeight W).trans (h d m F hd W hΔ)

theorem abc_at_aligned_parameter
    (h : AbcInequalityFields.Statement) (d m : ℕ) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt d
      (1 / (36 * (m : ℝ) + 41))
      (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) : ℕ) := by
  have hn : (36 * m + 40) + 2 = 36 * m + 42 := by omega
  have he : (((36 * m + 40 : ℕ) : ℝ) + 1) = 36 * (m : ℝ) + 41 := by
    push_cast; ring
  simpa only [hn, he] using h.2.1 d (36 * m + 40)

theorem condExp_le_two
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W ≤ 2 := by
  classical
  unfold condExp
  split_ifs <;> omega

theorem condExp_eq_zero_iff
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W = 0 ↔ minDiscOrd v W = 0 := by
  classical
  unfold condExp
  split_ifs <;> simp_all

theorem condExp_pos_iff
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    0 < condExp v W ↔ minDiscOrd v W ≠ 0 := by
  classical
  unfold condExp
  split_ifs <;> simp_all

theorem minDiscOrd_le_of_model
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (n : ℕ) (hmodel : IsModelAt v W W') (hbound : ¬ DivAt v W'.Δ (n + 1)) :
    minDiscOrd v W ≤ n := by
  unfold minDiscOrd
  apply Nat.sInf_le
  exact ⟨W', hmodel, hbound⟩

theorem minimal_model_of_nonempty
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hne : ∃ n : ℕ, ∃ W' : WeierstrassCurve F,
      IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)) :
    ∃ W' : WeierstrassCurve F,
      IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) := by
  let S : Set ℕ := {n | ∃ W' : WeierstrassCurve F,
    IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}
  have hs : S.Nonempty := hne
  have hm : sInf S ∈ S := Nat.sInf_mem hs
  exact hm

theorem minimal_model_of_minDiscOrd_ne_zero
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hD : minDiscOrd v W ≠ 0) :
    ∃ W' : WeierstrassCurve F,
      IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) := by
  classical
  let S : Set ℕ := {n | ∃ W' : WeierstrassCurve F,
    IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}
  have hne : S.Nonempty := by
    by_contra hne
    have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    apply hD
    change sInf S = 0
    simp [hempty]
  have hm : sInf S ∈ S := Nat.sInf_mem hne
  exact hm

theorem c4_cube_sub_c6_square
    {R : Type} [CommRing R] (W : WeierstrassCurve R) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem abc_argument_sub_one
    {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    W.c₄ ^ 3 / (1728 * W.Δ) - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
  have hi := c4_cube_sub_c6_square W
  field_simp [hΔ]; linear_combination hi

theorem abc_argument_ne_zero
    {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc4 : W.c₄ ≠ 0) :
    W.c₄ ^ 3 / (1728 * W.Δ) ≠ 0 := by
  apply div_ne_zero (pow_ne_zero 3 hc4)
  exact mul_ne_zero (by norm_num) hΔ

theorem abc_argument_ne_one
    {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    W.c₄ ^ 3 / (1728 * W.Δ) ≠ 1 := by
  intro hx
  have hi := abc_argument_sub_one W hΔ
  rw [hx, sub_self] at hi
  have hn : W.c₆ ^ 2 / (1728 * W.Δ) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hc6) (mul_ne_zero (by norm_num) hΔ)
  exact hn hi.symm

theorem model_discriminant_div_minDiscOrd_of_pos
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hmodel : IsModelAt v W W') (hD : 0 < minDiscOrd v W) :
    DivAt v W'.Δ (minDiscOrd v W) := by
  classical
  by_contra hnot
  have heq : (minDiscOrd v W - 1) + 1 = minDiscOrd v W := by omega
  have hbound : ¬ DivAt v W'.Δ ((minDiscOrd v W - 1) + 1) := by
    simpa only [heq] using hnot
  have hle := minDiscOrd_le_of_model v W W' (minDiscOrd v W - 1) hmodel hbound
  omega

theorem minimal_model_interval_of_pos
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hD : 0 < minDiscOrd v W) :
    ∃ W' : WeierstrassCurve F,
      IsModelAt v W W' ∧ DivAt v W'.Δ (minDiscOrd v W) ∧
        ¬ DivAt v W'.Δ (minDiscOrd v W + 1) := by
  obtain ⟨W', hmodel, hupper⟩ :=
    minimal_model_of_minDiscOrd_ne_zero v W (ne_of_gt hD)
  exact ⟨W', hmodel, model_discriminant_div_minDiscOrd_of_pos v W W' hmodel hD,
    hupper⟩

theorem abc_argument_eq_j_div
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    W.c₄ ^ 3 / (1728 * W.Δ) = jInv W / 1728 := by
  simp [jInv, div_div, mul_comm]

theorem abc_on_curve
    (habc : AbcInequalityFields.Statement) (d m : ℕ)
    (F : Type) [Field F] [NumberField F] (hd : finrank ℚ F = d)
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight
        (W.c₄ ^ 3 / (1728 * W.Δ)) ≤
      (1 + 1 / (36 * (m : ℝ) + 41)) *
        (AbcInequalityFields.AbcStatement.logarithmicRadical
          (W.c₄ ^ 3 / (1728 * W.Δ)) + Real.log |(discr F : ℝ)| / d) +
        (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) : ℕ) := by
  exact abc_at_aligned_parameter habc d m F hd _
    (abc_argument_ne_zero W hΔ hc4) (abc_argument_ne_one W hΔ hc6)

theorem dropping_minimality_counterexample :
    let A : ℤ := 4
    let B : ℤ := 6
    let D : ℤ := 13
    (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D) ∧
    ((D = 3 * A ∧ 3 * A ≤ 2 * B) ∨
      (D = 2 * B ∧ 2 * B ≤ 3 * A) ∨
      (3 * A = 2 * B ∧ 3 * A ≤ D)) ∧
    ¬ (A < 4 ∨ B < 6) ∧
    6 * (if D = 0 then (0 : ℤ) else if A = 0 then 1 else 2) <
      D - max 0 (D - 3 * A) +
        6 * (if 3 * A = D ∧ 2 * B = D then (0 : ℤ) else 1) -
        2 * max 0 (3 * A - D) - 3 * max 0 (2 * B - D) := by
  norm_num [max_def]

theorem dropping_valuation_counterexample :
    let A : ℤ := 4
    let B : ℤ := 0
    let D : ℤ := 20
    (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D) ∧
    (A < 4 ∨ B < 6) ∧
    ¬ ((D = 3 * A ∧ 3 * A ≤ 2 * B) ∨
      (D = 2 * B ∧ 2 * B ≤ 3 * A) ∨
      (3 * A = 2 * B ∧ 3 * A ≤ D)) ∧
    6 * (if D = 0 then (0 : ℤ) else if A = 0 then 1 else 2) <
      D - max 0 (D - 3 * A) +
        6 * (if 3 * A = D ∧ 2 * B = D then (0 : ℤ) else 1) -
        2 * max 0 (3 * A - D) - 3 * max 0 (2 * B - D) := by
  norm_num [max_def]

/-- Integer-order form of the tame local absorption inequality.

The hypotheses explicitly include both the ultrametric minimum condition and
the short-Weierstrass minimality condition. This theorem does not construct
orders or minimal models from the definitions in the imported archive.
-/
theorem tame_local_absorption
    (A B D : ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hminimal : A < 4 ∨ B < 6)
    (hvaluation :
      (D = 3 * A ∧ 3 * A ≤ 2 * B) ∨
      (D = 2 * B ∧ 2 * B ≤ 3 * A) ∨
      (3 * A = 2 * B ∧ 3 * A ≤ D)) :
    D - max 0 (D - 3 * A) +
        6 * (if 3 * A = D ∧ 2 * B = D then (0 : ℤ) else 1) -
        2 * max 0 (3 * A - D) - 3 * max 0 (2 * B - D) ≤
      6 * (if D = 0 then (0 : ℤ) else if A = 0 then 1 else 2) := by
  rcases hminimal with hminimal | hminimal <;>
    rcases hvaluation with ⟨heq, hle⟩ | ⟨heq, hle⟩ | ⟨heq, hle⟩ <;>
    simp only [max_def] <;>
    split_ifs <;>
    omega


/-- The same integer-order inequality with the exact denominator orders
`ord(1728) = 6 e2 + 3 e3` and the short-model minimality thresholds.
No disjointness hypothesis on `e2` and `e3` is needed.
-/
theorem wild_local_absorption
    (A B D e2 e3 : ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (he2 : 0 ≤ e2) (he3 : 0 ≤ e3)
    (hminimal : A < 4 + 4 * e2 + e3 ∨ B < 6 + 5 * e2 + 3 * e3)
    (hvaluation :
      (D + (6 * e2 + 3 * e3) = 3 * A ∧ 3 * A ≤ 2 * B) ∨
      (D + (6 * e2 + 3 * e3) = 2 * B ∧ 2 * B ≤ 3 * A) ∨
      (3 * A = 2 * B ∧ 3 * A ≤ D + (6 * e2 + 3 * e3))) :
    D - max 0 (D + (6 * e2 + 3 * e3) - 3 * A) +
        6 * (if 3 * A = D + (6 * e2 + 3 * e3) ∧
          2 * B = D + (6 * e2 + 3 * e3) then (0 : ℤ) else 1) -
        2 * max 0 (3 * A - D - (6 * e2 + 3 * e3)) -
        3 * max 0 (2 * B - D - (6 * e2 + 3 * e3)) ≤
      6 * (if D = 0 then (0 : ℤ) else if A = 0 then 1 else 2) +
        (6 * e2 + 3 * e3) := by
  rcases hminimal with hminimal | hminimal <;>
    rcases hvaluation with ⟨heq, hle⟩ | ⟨heq, hle⟩ | ⟨heq, hle⟩ <;>
    simp only [max_def] <;>
    split_ifs <;>
    omega


/-- Integer-order bound in the `c₄ = 0` case. -/
theorem exceptional_c4_zero_orders
    (B D e2 e3 : ℤ)
    (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (_he2 : 0 ≤ e2) (he3 : 0 ≤ e3)
    (hminimal : B < 6 + 5 * e2 + 3 * e3)
    (hvaluation : D + (6 * e2 + 3 * e3) = 2 * B) :
    D ≤ 6 * (if D = 0 then (0 : ℤ) else 2) + 4 * e2 + 3 * e3 := by
  split_ifs <;> omega


/-- Integer-order bound in the `c₆ = 0` case. -/
theorem exceptional_c6_zero_orders
    (A D e2 e3 : ℤ)
    (_hA : 0 ≤ A) (_hD : 0 ≤ D)
    (he2 : 0 ≤ e2) (_he3 : 0 ≤ e3)
    (hminimal : A < 4 + 4 * e2 + e3)
    (hvaluation : D + (6 * e2 + 3 * e3) = 3 * A) :
    D ≤ 6 * (if D = 0 then (0 : ℤ) else 2) + 6 * e2 := by
  split_ifs <;> omega

theorem epsilon_bounds (m : ℕ) :
    0 ≤ 1 / (36 * (m : ℝ) + 41) ∧
      1 / (36 * (m : ℝ) + 41) ≤ (1 / 41 : ℝ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd : (0 : ℝ) < 36 * (m : ℝ) + 41 := by positivity
  constructor
  · positivity
  · apply (div_le_iff₀ hd).2
    nlinarith

theorem absorption_denominator_pos (m : ℕ) :
    0 < 1 - 5 * (1 / (36 * (m : ℝ) + 41)) := by
  have he := (epsilon_bounds m).2
  linarith

theorem absorption_coefficient_identity (m : ℕ) :
    6 * (1 + 1 / (36 * (m : ℝ) + 41)) =
      (1 - 5 * (1 / (36 * (m : ℝ) + 41))) *
        (6 + 1 / ((m : ℝ) + 1)) := by
  have h₁ : (36 * (m : ℝ) + 41) ≠ 0 := by positivity
  have h₂ : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h₁, h₂]; ring

theorem absorption_coefficient_eq (m : ℕ) :
    6 * (1 + 1 / (36 * (m : ℝ) + 41)) /
        (1 - 5 * (1 / (36 * (m : ℝ) + 41))) =
      6 + 1 / ((m : ℝ) + 1) := by
  apply (div_eq_iff (ne_of_gt (absorption_denominator_pos m))).2
  simpa only [mul_comm] using absorption_coefficient_identity m

theorem abc_constant_multiplier_le (m : ℕ) :
    6 / (1 - 5 * (1 / (36 * (m : ℝ) + 41))) ≤ (41 / 6 : ℝ) := by
  apply (div_le_iff₀ (absorption_denominator_pos m)).2
  have he := (epsilon_bounds m).2
  nlinarith

theorem log_1728_identity :
    Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
  calc
    Real.log (1728 : ℝ) = Real.log ((2 : ℝ) ^ 6 * (3 : ℝ) ^ 3) := by
      congr 1; norm_num
    _ = Real.log ((2 : ℝ) ^ 6) + Real.log ((3 : ℝ) ^ 3) :=
      Real.log_mul (by norm_num) (by norm_num)
    _ = 6 * Real.log 2 + 3 * Real.log 3 := by
      rw [Real.log_pow, Real.log_pow]; norm_num

theorem numerical_correction_bound :
    (5 / 2 : ℝ) * Real.log 1728 + (7 / 2 : ℝ) * Real.log 2 ≤
      (67 / 2 : ℝ) := by
  have h₂ : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h₃ : Real.log (3 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  rw [log_1728_identity]
  nlinarith

/-- A real-variable elimination lemma. Its three analytic inequalities are
explicit hypotheses, not established number-field facts in this module. -/
theorem absorption_at_exact_parameter
    (m : ℕ) (H h R N δ C : ℝ) (hC : 0 ≤ C)
    (habc : h ≤ (1 + 1 / (36 * (m : ℝ) + 41)) * (R + δ) + C)
    (hlocal : H ≤ 6 * (h - R) + 6 * N +
      2 * Real.log 1728 + 3 * Real.log 2)
    (hcompare : h ≤ H + Real.log 1728) :
    H ≤ (6 + 1 / ((m : ℝ) + 1)) * (N + δ) +
      (41 / 6 : ℝ) * C + (67 / 2 : ℝ) := by
  let ε : ℝ := 1 / (36 * (m : ℝ) + 41)
  let t : ℝ := 1 - 5 * ε
  have he0 : 0 ≤ ε := (epsilon_bounds m).1
  have he41 : ε ≤ 1 / 41 := (epsilon_bounds m).2
  have ht : 0 < t := absorption_denominator_pos m
  have hlocal' := mul_le_mul_of_nonneg_left hlocal (show 0 ≤ 1 + ε by linarith)
  have hcompare' := mul_le_mul_of_nonneg_left hcompare (show 0 ≤ 6 * ε by positivity)
  have habc' : h ≤ (1 + ε) * (R + δ) + C := habc
  have hmain : t * H ≤ 6 * (1 + ε) * (N + δ) + 6 * C +
      (2 + 8 * ε) * Real.log 1728 + 3 * (1 + ε) * Real.log 2 := by
    dsimp only [t]
    nlinarith only [habc', hlocal', hcompare']
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog1728 : 0 ≤ Real.log (1728 : ℝ) := Real.log_nonneg (by norm_num)
  have hLcoef : 2 + 8 * ε ≤ (5 / 2 : ℝ) * t := by
    dsimp only [t]
    linarith
  have hlcoef : 3 * (1 + ε) ≤ (7 / 2 : ℝ) * t := by
    dsimp only [t]
    linarith
  have hL := mul_le_mul_of_nonneg_right hLcoef hlog1728
  have hl := mul_le_mul_of_nonneg_right hlcoef hlog2
  have hbudget := mul_le_mul_of_nonneg_left numerical_correction_bound (le_of_lt ht)
  have hcorrection :
      (2 + 8 * ε) * Real.log 1728 + 3 * (1 + ε) * Real.log 2 ≤
        t * (67 / 2 : ℝ) := by
    nlinarith only [hL, hl, hbudget]
  have hCcoef : (6 : ℝ) ≤ (41 / 6 : ℝ) * t := by
    dsimp only [t]
    linarith
  have hCbound := mul_le_mul_of_nonneg_right hCcoef hC
  have hid : 6 * (1 + ε) = t * (6 + 1 / ((m : ℝ) + 1)) :=
    absorption_coefficient_identity m
  rw [hid] at hmain
  have hmul : t * H ≤ t * ((6 + 1 / ((m : ℝ) + 1)) * (N + δ) +
      (41 / 6 : ℝ) * C + (67 / 2 : ℝ)) := by
    nlinarith only [hmain, hcorrection, hCbound]
  exact le_of_mul_le_mul_left hmul ht

theorem absorption_with_archive_budget
    (m : ℕ) (H h R N δ C : ℝ) (hC : 0 ≤ C)
    (habc : h ≤ (1 + 1 / (36 * (m : ℝ) + 41)) * (R + δ) + C)
    (hlocal : H ≤ 6 * (h - R) + 6 * N +
      2 * Real.log 1728 + 3 * Real.log 2)
    (hcompare : h ≤ H + Real.log 1728) :
    H ≤ (6 + 1 / ((m : ℝ) + 1)) * (N + δ) + 7 * C + 72 := by
  have hb := absorption_at_exact_parameter m H h R N δ C hC habc hlocal hcompare
  nlinarith

#print axioms absoluteLogHeight_eq
#print axioms logMinDisc_le_naiveCurveHeight
#print axioms generalised_implies_discriminant
#print axioms abc_at_aligned_parameter
#print axioms condExp_le_two
#print axioms condExp_eq_zero_iff
#print axioms condExp_pos_iff
#print axioms minDiscOrd_le_of_model
#print axioms minimal_model_of_nonempty
#print axioms minimal_model_of_minDiscOrd_ne_zero
#print axioms c4_cube_sub_c6_square
#print axioms abc_argument_sub_one
#print axioms abc_argument_ne_zero
#print axioms abc_argument_ne_one
#print axioms model_discriminant_div_minDiscOrd_of_pos
#print axioms minimal_model_interval_of_pos
#print axioms abc_argument_eq_j_div
#print axioms abc_on_curve
#print axioms dropping_minimality_counterexample
#print axioms dropping_valuation_counterexample
#print axioms tame_local_absorption
#print axioms wild_local_absorption
#print axioms exceptional_c4_zero_orders
#print axioms exceptional_c6_zero_orders
#print axioms epsilon_bounds
#print axioms absorption_denominator_pos
#print axioms absorption_coefficient_identity
#print axioms absorption_coefficient_eq
#print axioms abc_constant_multiplier_le
#print axioms log_1728_identity
#print axioms numerical_correction_bound
#print axioms absorption_at_exact_parameter
#print axioms absorption_with_archive_budget

end W905
