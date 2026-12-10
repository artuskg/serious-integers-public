import Mathlib
import EffectiveRoth

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
Partial formalization only. The irrationality-measure conclusions below have
an explicit hypothesis q <= 10^120. The unrestricted Padé construction is
not formalized in this file. This source has not been compiled in this
sandbox. The imported EffectiveRoth theorem is never used.
-/

namespace Wave6Cbrt2

/-- The concrete cubic underlying this problem. -/
noncomputable def cbrtTwoPolynomial : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.C 2

theorem cbrtTwoPolynomial_natDegree : cbrtTwoPolynomial.natDegree = 3 := by
  change ((Polynomial.X : Polynomial ℤ) ^ 3 - Polynomial.C 2).natDegree = 3
  have hdeg : (Polynomial.C (2 : ℤ)).natDegree <
      ((Polynomial.X : Polynomial ℤ) ^ 3).natDegree := by norm_num
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg]
  norm_num

theorem cbrtTwoPolynomial_aeval (γ : ℝ) :
    Polynomial.aeval γ cbrtTwoPolynomial = γ ^ 3 - 2 := by
  simp [cbrtTwoPolynomial, map_ofNat]

theorem exponent_comparison :
    (59 : ℝ) / 20 < (cbrtTwoPolynomial.natDegree : ℝ) ∧
      (3 : ℝ) - (59 : ℝ) / 20 = (1 : ℝ) / 20 := by
  rw [cbrtTwoPolynomial_natDegree]
  norm_num

/-- Exact arithmetic needed by the proposed infinite Padé argument. -/
theorem pade_numeric_constants :
    (877 : ℕ) ^ 20 * 5 ^ 39 < 162 ^ 39 ∧
      25 * (877 : ℕ) ^ 2 < 3 * 10 ^ 7 ∧
      (3 : ℝ) * 506 ^ 2 < 877 ^ 2 ∧
      (3 : ℝ) * ((6 : ℝ) / 337) ^ 2 < ((5 : ℝ) / 162) ^ 2 := by
  norm_num

/-- A rational bound for the elementary factor in the corrected integral. -/
theorem pade_integrand_rational_bound (t : ℝ) (ht : 0 ≤ t) :
    t * (1 - t) / (1 + ((3 : ℝ) / 125) * t) ≤ (250 : ℝ) / 1011 := by
  have hd : 0 < 1 + ((3 : ℝ) / 125) * t := by positivity
  apply (div_le_iff₀ hd).2
  nlinarith [sq_nonneg (2022 * t - 1005)]

/-- Elementary parity descent: a cube is never twice a nonzero cube. -/
theorem nat_cube_ne_two_mul_cube (a q : ℕ) (hq : 0 < q) :
    a ^ 3 ≠ 2 * q ^ 3 := by
  revert a hq
  induction q using Nat.strong_induction_on with
  | h q ih =>
      intro a hq heq
      have ha2 : 2 ∣ a :=
        Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a ^ 3 from ⟨q ^ 3, heq⟩)
      obtain ⟨b, hb⟩ := ha2
      have hqb : q ^ 3 = 4 * b ^ 3 := by
        rw [hb] at heq
        nlinarith [heq]
      have hq2 : 2 ∣ q :=
        Nat.prime_two.dvd_of_dvd_pow
          (show 2 ∣ q ^ 3 from ⟨2 * b ^ 3, by nlinarith [hqb]⟩)
      obtain ⟨c, hc⟩ := hq2
      have hcpos : 0 < c := by omega
      have hclt : c < q := by omega
      have hbc : b ^ 3 = 2 * c ^ 3 := by
        rw [hc] at hqb
        nlinarith [hqb]
      exact ih c hclt b hcpos hbc

/-- The numerator in the elementary cubic Liouville argument is nonzero. -/
theorem int_cubic_gap_ne_zero (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    2 * (q : ℤ) ^ 3 - p ^ 3 ≠ 0 := by
  intro hzero
  have heq : p ^ 3 = 2 * (q : ℤ) ^ 3 := by linarith
  have habs : p.natAbs ^ 3 = 2 * q ^ 3 := by
    have h := congrArg Int.natAbs heq
    simp [Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  exact nat_cube_ne_two_mul_cube p.natAbs q (by omega) habs

/-- A useful rational enclosure of the real root; no `rpow` is involved. -/
theorem cubic_root_bounds (γ : ℝ) (hγ : γ ^ 3 = 2) :
    1 < γ ∧ γ < (13 : ℝ) / 10 := by
  constructor
  · have hfactor : 0 < γ ^ 2 + γ + 1 := by
      nlinarith [sq_nonneg (γ + (1 : ℝ) / 2)]
    by_contra h
    have hnonpos : γ - 1 ≤ 0 := by linarith
    have hprod := mul_nonpos_of_nonpos_of_nonneg hnonpos hfactor.le
    nlinarith [hγ, hprod]
  · have hfactor : 0 < γ ^ 2 + ((13 : ℝ) / 10) * γ +
        ((13 : ℝ) / 10) ^ 2 := by
      nlinarith [sq_nonneg (γ + (13 : ℝ) / 20)]
    by_contra h
    have hnonneg : 0 ≤ γ - (13 : ℝ) / 10 := by linarith
    have hprod := mul_nonneg hnonneg hfactor.le
    nlinarith [hγ, hprod]

/-- A concrete unconditional cubic Liouville bound, uniform in the numerator. -/
theorem cubic_liouville (γ : ℝ) (hγ : γ ^ 3 = 2)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) / 6 ≤ |γ - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 3 := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqzero : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hqpow : (1 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have hprod := mul_nonneg
      (sub_nonneg.mpr hqR)
      (show (0 : ℝ) ≤ (q : ℝ) ^ 2 + (q : ℝ) + 1 by positivity)
    nlinarith [hprod]
  let x : ℝ := (p : ℝ) / (q : ℝ)
  have hδ : 0 ≤ |γ - x| := abs_nonneg _
  change (1 : ℝ) / 6 ≤ |γ - x| * (q : ℝ) ^ 3
  by_cases hfar : (1 : ℝ) / 6 ≤ |γ - x|
  · have hm := mul_le_mul hfar hqpow (by norm_num : (0 : ℝ) ≤ 1) hδ
    simpa using hm
  · have hnear : |γ - x| < (1 : ℝ) / 6 := lt_of_not_ge hfar
    obtain ⟨hγlo, hγhi⟩ := cubic_root_bounds γ hγ
    have hγpos : 0 < γ := by linarith
    have hnear' := abs_lt.mp hnear
    have hxpos : 0 < x := by linarith [hnear'.1, hnear'.2]
    have hxhi : x < (3 : ℝ) / 2 := by linarith [hnear'.1, hnear'.2]
    let F : ℝ := γ ^ 2 + γ * x + x ^ 2
    have hFnonneg : 0 ≤ F := by
      dsimp [F]
      positivity
    have hγsq : γ ^ 2 ≤ ((13 : ℝ) / 10) ^ 2 := by
      have hm := mul_le_mul hγhi.le hγhi.le hγpos.le
        (by norm_num : (0 : ℝ) ≤ (13 : ℝ) / 10)
      simpa only [pow_two] using hm
    have hxsq : x ^ 2 ≤ ((3 : ℝ) / 2) ^ 2 := by
      have hm := mul_le_mul hxhi.le hxhi.le hxpos.le
        (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
      simpa only [pow_two] using hm
    have hγx : γ * x ≤ ((13 : ℝ) / 10) * ((3 : ℝ) / 2) :=
      mul_le_mul hγhi.le hxhi.le hxpos.le
        (by norm_num : (0 : ℝ) ≤ (13 : ℝ) / 10)
    have hF : F ≤ 6 := by
      dsimp [F]
      nlinarith [hγsq, hxsq, hγx]
    have hfactor : (2 : ℝ) - x ^ 3 = (γ - x) * F := by
      dsimp [F]
      nlinarith [hγ]
    have habsfactor : |(2 : ℝ) - x ^ 3| = |γ - x| * F := by
      rw [hfactor, abs_mul, abs_of_nonneg hFnonneg]
    have hgap : (1 : ℝ) ≤
        |((2 * (q : ℤ) ^ 3 - p ^ 3 : ℤ) : ℝ)| := by
      have hpos : (0 : ℤ) < |2 * (q : ℤ) ^ 3 - p ^ 3| :=
        abs_pos.mpr (int_cubic_gap_ne_zero p q hq)
      have hge : (1 : ℤ) ≤ |2 * (q : ℤ) ^ 3 - p ^ 3| := by omega
      exact_mod_cast hge
    have hid : ((2 * (q : ℤ) ^ 3 - p ^ 3 : ℤ) : ℝ) =
        (q : ℝ) ^ 3 * ((2 : ℝ) - x ^ 3) := by
      dsimp [x]
      push_cast
      field_simp [hqzero]
    rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 3),
      habsfactor] at hgap
    have hm := mul_le_mul_of_nonneg_left hF
      (show (0 : ℝ) ≤ (q : ℝ) ^ 3 * |γ - x| by positivity)
    nlinarith [hgap, hm]

/-- Clearing the irrationality-measure exponent over the huge elementary range. -/
theorem cubic_small_q_measure_cleared (γ : ℝ) (hγ : γ ^ 3 = 2)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hqmax : q ≤ 10 ^ 120) :
    (1 : ℝ) / 10 ^ 7 <
      |γ - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ ((59 : ℝ) / 20) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqbound : (q : ℝ) ≤ (10 : ℝ) ^ 120 := by exact_mod_cast hqmax
  let u : ℝ := (q : ℝ) ^ ((1 : ℝ) / 20)
  have hunonneg : 0 ≤ u := Real.rpow_nonneg hqpos.le _
  have hu20 : u ^ 20 = (q : ℝ) := by
    dsimp [u]
    calc
      ((q : ℝ) ^ ((1 : ℝ) / 20)) ^ 20 =
          ((q : ℝ) ^ ((1 : ℝ) / 20)) ^ (20 : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = (q : ℝ) ^ (((1 : ℝ) / 20) * (20 : ℝ)) :=
        (Real.rpow_mul hqpos.le _ _).symm
      _ = (q : ℝ) := by norm_num
  have hu : u ≤ (10 : ℝ) ^ 6 := by
    by_contra h
    have hlt : (10 : ℝ) ^ 6 < u := lt_of_not_ge h
    have hlt20 : ((10 : ℝ) ^ 6) ^ 20 < u ^ 20 := by
      gcongr
    have hconst : ((10 : ℝ) ^ 6) ^ 20 = (10 : ℝ) ^ 120 := by
      rw [← pow_mul]
    rw [hconst, hu20] at hlt20
    exact (not_lt_of_ge hqbound) hlt20
  have hsplit : (q : ℝ) ^ ((59 : ℝ) / 20) * u = (q : ℝ) ^ 3 := by
    dsimp [u]
    calc
      (q : ℝ) ^ ((59 : ℝ) / 20) * (q : ℝ) ^ ((1 : ℝ) / 20) =
          (q : ℝ) ^ (((59 : ℝ) / 20) + ((1 : ℝ) / 20)) :=
        (Real.rpow_add hqpos _ _).symm
      _ = (q : ℝ) ^ (3 : ℝ) := by norm_num
      _ = (q : ℝ) ^ 3 := Real.rpow_natCast _ _
  have hLiouville := cubic_liouville γ hγ p q hq
  have hnonneg : (0 : ℝ) ≤
      |γ - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ ((59 : ℝ) / 20) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hu hnonneg
  rw [mul_assoc, hsplit] at hmul
  nlinarith [hLiouville, hmul]

/-- The two requested formulations are equivalent for every positive q. -/
theorem measure_forms_iff (γ : ℝ) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    ((10 : ℝ) ^ (-7 : ℤ) * (q : ℝ) ^ (-(59 : ℝ) / 20) <
        |γ - (p : ℝ) / (q : ℝ)|) ↔
      ((1 : ℝ) / 10 ^ 7 <
        |γ - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ ((59 : ℝ) / 20)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hpowpos : 0 < (q : ℝ) ^ ((59 : ℝ) / 20) :=
    Real.rpow_pos_of_pos hqpos _
  have hneg : (q : ℝ) ^ (-(59 : ℝ) / 20) =
      ((q : ℝ) ^ ((59 : ℝ) / 20))⁻¹ := by
    rw [show (-(59 : ℝ) / 20) = -((59 : ℝ) / 20) by ring]
    exact Real.rpow_neg hqpos.le _
  have hten : (10 : ℝ) ^ (-7 : ℤ) = (1 : ℝ) / 10 ^ 7 := by norm_num
  rw [hten, hneg, ← div_eq_mul_inv, div_lt_iff₀ hpowpos]

/-- The negative-exponent form over the same explicitly bounded range. -/
theorem cubic_small_q_measure (γ : ℝ) (hγ : γ ^ 3 = 2)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hqmax : q ≤ 10 ^ 120) :
    (10 : ℝ) ^ (-7 : ℤ) * (q : ℝ) ^ (-(59 : ℝ) / 20) <
      |γ - (p : ℝ) / (q : ℝ)| :=
  (measure_forms_iff γ p q hq).mpr
    (cubic_small_q_measure_cleared γ hγ p q hq hqmax)

/-- The `Real.rpow` expression is the real cubic root. -/
theorem real_rpow_one_third_cube :
    ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  calc
    ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 =
        ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = (2 : ℝ) ^ (((1 : ℝ) / 3) * (3 : ℝ)) :=
      (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ = 2 := by norm_num

/-- Concrete unconditional target, with the explicitly stated finite-range limit. -/
theorem cbrt_two_effective_irrationality_measure_up_to_10_pow_120
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hqmax : q ≤ 10 ^ 120) :
    (10 : ℝ) ^ (-7 : ℤ) * (q : ℝ) ^ (-(59 : ℝ) / 20) <
      |(2 : ℝ) ^ ((1 : ℝ) / 3) - (p : ℝ) / (q : ℝ)| :=
  cubic_small_q_measure _ real_rpow_one_third_cube p q hq hqmax

/-- The equivalent cleared-exponent target over the same stated range. -/
theorem cbrt_two_effective_irrationality_measure_cleared_up_to_10_pow_120
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hqmax : q ≤ 10 ^ 120) :
    (1 : ℝ) / 10 ^ 7 <
      |(2 : ℝ) ^ ((1 : ℝ) / 3) - (p : ℝ) / (q : ℝ)| *
        (q : ℝ) ^ ((59 : ℝ) / 20) :=
  cubic_small_q_measure_cleared _ real_rpow_one_third_cube p q hq hqmax

#print axioms cbrtTwoPolynomial_natDegree
#print axioms cbrtTwoPolynomial_aeval
#print axioms exponent_comparison
#print axioms pade_numeric_constants
#print axioms pade_integrand_rational_bound
#print axioms nat_cube_ne_two_mul_cube
#print axioms int_cubic_gap_ne_zero
#print axioms cubic_root_bounds
#print axioms cubic_liouville
#print axioms cubic_small_q_measure_cleared
#print axioms cubic_small_q_measure
#print axioms measure_forms_iff
#print axioms real_rpow_one_third_cube
#print axioms cbrt_two_effective_irrationality_measure_up_to_10_pow_120
#print axioms cbrt_two_effective_irrationality_measure_cleared_up_to_10_pow_120

end Wave6Cbrt2
