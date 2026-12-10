import Mathlib
import FourTermEquation
import AbcInequalityRelative
import EffectiveRoth
import EffectiveSubspace

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
W6-05: algebraic certificates and direct lemmas about the supplied definitions.
This complete source is uncompiled. No imported placeholder-backed theorem is
used. The accompanying report states the mathematical infinitude proof and the
parts that have not been formalized in this module.
-/

namespace Wave6Octic

open scoped BigOperators

theorem octic_from_quadrics {R : Type*} [CommRing R]
    (B C X Z : R)
    (h₁ : B ^ 2 - C ^ 2 = 2 * X * Z)
    (h₂ : B * C = X ^ 2 - 2 * Z ^ 2) :
    B ^ 8 + C ^ 8 - 2 * X ^ 8 - 32 * Z ^ 8 = 0 := by
  calc
    B ^ 8 + C ^ 8 - 2 * X ^ 8 - 32 * Z ^ 8 =
        (B ^ 2 - C ^ 2) ^ 4 +
          4 * (B * C) ^ 2 * (B ^ 2 - C ^ 2) ^ 2 +
          2 * (B * C) ^ 4 - 2 * X ^ 8 - 32 * Z ^ 8 := by ring
    _ = (2 * X * Z) ^ 4 +
          4 * (X ^ 2 - 2 * Z ^ 2) ^ 2 * (2 * X * Z) ^ 2 +
          2 * (X ^ 2 - 2 * Z ^ 2) ^ 4 - 2 * X ^ 8 - 32 * Z ^ 8 := by
      rw [h₁, h₂]
    _ = 0 := by ring

def mapB {R : Type*} [CommRing R] (q y : R) : R :=
  y * (q - 1) + 2 * (q + 13) * (q + 6)

def mapC {R : Type*} [CommRing R] (q y : R) : R :=
  y * (q - 1) - 2 * (q + 13) * (q + 6)

def mapX {R : Type*} [CommRing R] (q y : R) : R := y * (q + 13)

def mapZ {R : Type*} [CommRing R] (q : R) : R := 4 * (q + 6) * (q - 1)

theorem map_first_quadric {R : Type*} [CommRing R] (q y : R) :
    mapB q y ^ 2 - mapC q y ^ 2 = 2 * mapX q y * mapZ q := by
  simp only [mapB, mapC, mapX, mapZ]
  ring

theorem map_second_identity {R : Type*} [CommRing R] (q y : R) :
    mapB q y * mapC q y - (mapX q y ^ 2 - 2 * mapZ q ^ 2) =
      28 * (q + 6) * (q ^ 3 - 59 * q - 138 - y ^ 2) := by
  simp only [mapB, mapC, mapX, mapZ]
  ring

theorem map_second_polynomial_identity (q y : Polynomial ℚ) :
    mapB q y * mapC q y - (mapX q y ^ 2 - 2 * mapZ q ^ 2) =
      28 * (q + 6) * (q ^ 3 - 59 * q - 138 - y ^ 2) :=
  map_second_identity q y

theorem map_second_quadric {R : Type*} [CommRing R] (q y : R)
    (hE : y ^ 2 = q ^ 3 - 59 * q - 138) :
    mapB q y * mapC q y = mapX q y ^ 2 - 2 * mapZ q ^ 2 := by
  apply sub_eq_zero.mp
  rw [map_second_identity, hE, sub_self, mul_zero]

theorem elliptic_map_octic {R : Type*} [CommRing R] (q y : R)
    (hE : y ^ 2 = q ^ 3 - 59 * q - 138) :
    mapB q y ^ 8 + mapC q y ^ 8 - 2 * mapX q y ^ 8 -
      32 * mapZ q ^ 8 = 0 :=
  octic_from_quadrics (mapB q y) (mapC q y) (mapX q y) (mapZ q)
    (map_first_quadric q y) (map_second_quadric q y hE)

def octicCoefficients : Fin 4 → ℚ := ![1, 1, -2, -32]
def rationalPoint : Fin 4 → ℚ := ![1, 1, 1, 0]

theorem rationalPoint_quadric_witness :
    (1 : ℚ) ^ 2 - 1 ^ 2 = 2 * 1 * 0 ∧
      (1 : ℚ) * 1 = 1 ^ 2 - 2 * 0 ^ 2 := by norm_num

theorem rationalPoint_coefficients_nonzero :
    ∀ i : Fin 4, octicCoefficients i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [octicCoefficients]

theorem rationalPoint_equation :
    (∑ i : Fin 4, octicCoefficients i * rationalPoint i ^ 8) = 0 := by
  norm_num [octicCoefficients, rationalPoint, Fin.sum_univ_succ]

theorem rationalPoint_offLine :
    ∀ i j : Fin 4, i ≠ j →
      octicCoefficients i * rationalPoint i ^ 8 +
        octicCoefficients j * rationalPoint j ^ 8 ≠ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals norm_num [octicCoefficients, rationalPoint]

theorem missing_quadric_negative_control :
    (1 : ℚ) ^ 2 - 1 ^ 2 = 2 * 0 * 0 ∧
      (1 : ℚ) * 1 ≠ 0 ^ 2 - 2 * 0 ^ 2 ∧
      (1 : ℚ) ^ 8 + 1 ^ 8 - 2 * 0 ^ 8 - 32 * 0 ^ 8 ≠ 0 := by
  norm_num

theorem off_curve_map_negative_control :
    mapB (0 : ℚ) 0 * mapC 0 0 ≠ mapX 0 0 ^ 2 - 2 * mapZ 0 ^ 2 := by
  norm_num [mapB, mapC, mapX, mapZ]

theorem short_curve_discriminant :
    (-16 : ℚ) * (4 * (-59) ^ 3 + 27 * (-138) ^ 2) = 4917248 ∧
      (-16 : ℚ) * (4 * (-59) ^ 3 + 27 * (-138) ^ 2) ≠ 0 := by
  norm_num

theorem short_curve_j :
    (1728 : ℚ) * (4 * (-59) ^ 3) /
      (4 * (-59) ^ 3 + 27 * (-138) ^ 2) = 11090466 / 2401 := by
  norm_num

theorem quotient_j_chain :
    (256 : ℚ) * (9 ^ 2 - 3 * 8) ^ 3 / (8 ^ 2 * (9 ^ 2 - 4 * 8)) =
      740772 / 49 ∧
    (256 : ℚ) * ((-12) ^ 2 - 3 * 64) ^ 3 /
      (64 ^ 2 * ((-12) ^ 2 - 4 * 64)) = 432 / 7 := by
  norm_num

theorem twoIsogeny_cleared_identity {R : Type*} [CommRing R]
    (a b x y : R) :
    (y * (x ^ 2 - b)) ^ 2 -
        x * (x ^ 2 + a * x + b) *
          ((x ^ 2 + a * x + b) ^ 2 -
            2 * a * x * (x ^ 2 + a * x + b) +
            (a ^ 2 - 4 * b) * x ^ 2) =
      (x ^ 2 - b) ^ 2 * (y ^ 2 - x * (x ^ 2 + a * x + b)) := by
  ring

theorem short_curve_translation (q : ℚ) :
    (q + 6) ^ 3 - 18 * (q + 6) ^ 2 + 49 * (q + 6) =
      q ^ 3 - 59 * q - 138 := by ring

theorem twist_point :
    (48 : ℚ) ^ 2 = (-6) ^ 3 - 236 * (-6) + 1104 := by norm_num

theorem twist_tangent_slope :
    ((3 : ℚ) * (-6) ^ 2 - 236) / (2 * 48) = -4 / 3 := by norm_num

theorem twist_double_coordinates :
    (-4 / 3 : ℚ) ^ 2 - 2 * (-6) = 124 / 9 ∧
      (-4 / 3 : ℚ) * (-6 - 124 / 9) - 48 = -584 / 27 := by norm_num

theorem twist_double_on_curve :
    (-584 / 27 : ℚ) ^ 2 = (124 / 9) ^ 3 - 236 * (124 / 9) + 1104 := by
  norm_num

theorem twist_double_x_not_integral :
    ¬ ∃ z : ℤ, (z : ℚ) = 124 / 9 := by
  rintro ⟨z, hz⟩
  have hq : (9 : ℚ) * (z : ℚ) = 124 := by
    rw [hz]
    norm_num
  have hi : (9 : ℤ) * z = 124 := by exact_mod_cast hq
  omega

theorem twist_mutation_negative_control :
    (49 : ℚ) ^ 2 ≠ (-6) ^ 3 - 236 * (-6) + 1104 := by norm_num

theorem quadratic_point_curve {R : Type*} [CommRing R]
    (s : R) (hs : s ^ 2 = -2) :
    (12 * s) ^ 2 = (3 : R) ^ 3 - 59 * 3 - 138 := by
  calc
    (12 * s) ^ 2 = 144 * s ^ 2 := by ring
    _ = (3 : R) ^ 3 - 59 * 3 - 138 := by rw [hs]; ring

theorem quadratic_point_map {R : Type*} [CommRing R] (s : R) :
    mapB (3 : R) (12 * s) = 24 * (12 + s) ∧
    mapC (3 : R) (12 * s) = 24 * (s - 12) ∧
    mapX (3 : R) (12 * s) = 24 * (8 * s) ∧
    mapZ (3 : R) = 24 * 3 := by
  simp only [mapB, mapC, mapX, mapZ]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring


end Wave6Octic

namespace Wave6Source

open scoped BigOperators

theorem fourTerm_scale {F : Type} [Field F] (N : ℕ)
    (c x : Fin 4 → F) (μ lam : F) :
    (∑ i : Fin 4, (μ * c i) * (lam * x i) ^ N) =
      (μ * lam ^ N) * ∑ i : Fin 4, c i * x i ^ N := by
  simp only [mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fourTerm_pair_scale {F : Type} [Field F] (N : ℕ)
    (c x : Fin 4 → F) (μ lam : F) (i j : Fin 4) :
    (μ * c i) * (lam * x i) ^ N + (μ * c j) * (lam * x j) ^ N =
      (μ * lam ^ N) * (c i * x i ^ N + c j * x j ^ N) := by
  simp only [mul_pow]
  ring

theorem fourTerm_equation_scale_iff {F : Type} [Field F] (N : ℕ)
    (c x : Fin 4 → F) (μ lam : F) (hμ : μ ≠ 0) (hlam : lam ≠ 0) :
    (∑ i : Fin 4, (μ * c i) * (lam * x i) ^ N) = 0 ↔
      (∑ i : Fin 4, c i * x i ^ N) = 0 := by
  rw [fourTerm_scale]
  have hs : μ * lam ^ N ≠ 0 := mul_ne_zero hμ (pow_ne_zero N hlam)
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hs
  · intro h
    rw [h, mul_zero]

theorem fourTerm_offLine_scale_iff {F : Type} [Field F] (N : ℕ)
    (c x : Fin 4 → F) (μ lam : F) (hμ : μ ≠ 0) (hlam : lam ≠ 0) :
    (∀ i j : Fin 4, i ≠ j →
      (μ * c i) * (lam * x i) ^ N + (μ * c j) * (lam * x j) ^ N ≠ 0) ↔
    (∀ i j : Fin 4, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) := by
  have hs : μ * lam ^ N ≠ 0 := mul_ne_zero hμ (pow_ne_zero N hlam)
  constructor
  · intro h i j hij hz
    apply h i j hij
    rw [fourTerm_pair_scale, hz, mul_zero]
  · intro h i j hij
    rw [fourTerm_pair_scale]
    exact mul_ne_zero hs (h i j hij)

def degenerateC : Fin 4 → ℚ := ![1, -1, 1, -1]
def degenerateX : Fin 4 → ℚ := ![1, 1, 2, 2]

theorem onLine_negative_control :
    (∀ i : Fin 4, degenerateC i ≠ 0) ∧
    (∑ i : Fin 4, degenerateC i * degenerateX i ^ 8) = 0 ∧
    ¬ (∀ i j : Fin 4, i ≠ j →
      degenerateC i * degenerateX i ^ 8 +
        degenerateC j * degenerateX j ^ 8 ≠ 0) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [degenerateC]
  constructor
  · norm_num [degenerateC, degenerateX, Fin.sum_univ_succ]
  · intro h
    have hb := h 0 1 (by decide)
    norm_num [degenerateC, degenerateX] at hb

theorem zero_scale_negative_control :
    ¬ (∀ i j : Fin 4, i ≠ j →
      ((0 : ℚ) * Wave6Octic.octicCoefficients i) * Wave6Octic.rationalPoint i ^ 8 +
        ((0 : ℚ) * Wave6Octic.octicCoefficients j) * Wave6Octic.rationalPoint j ^ 8 ≠ 0) := by
  intro h
  have hb := h 0 1 (by decide)
  norm_num at hb

theorem offLines_specialize_seven
    (h : FourTermEquation.Arithmetic.PlaneOctic.OffLines)
    (F : Type) [Field F] [NumberField F] (c x : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (he : (∑ i : Fin 4, c i * x i ^ 7) = 0)
    (hp : ∀ i j : Fin 4, i ≠ j → c i * x i ^ 7 + c j * x j ^ 7 ≠ 0) :
    FourTermEquation.Arithmetic.PlaneOctic.HeightLe 29 7 c x :=
  h F 7 (by omega) (by omega) c x hc he hp

/- This lemma exposes its two exact scalar hypotheses. It does not claim to
   have formalized the number-field discriminant lower bound or ack monotonicity. -/
theorem heightLe_mono_of_scalar_bounds
    {F : Type} [Field F] [NumberField F] (n m N : ℕ) (c x : Fin 4 → F)
    (h : FourTermEquation.Arithmetic.PlaneOctic.HeightLe n N c x)
    (ha : ack 13 (Module.finrank ℚ F + n) ≤ ack 13 (Module.finrank ℚ F + m))
    (hd : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|) :
    FourTermEquation.Arithmetic.PlaneOctic.HeightLe m N c x := by
  unfold FourTermEquation.Arithmetic.PlaneOctic.HeightLe at h ⊢
  have har : (ack 13 (Module.finrank ℚ F + n) : ℝ) ≤
      (ack 13 (Module.finrank ℚ F + m) : ℝ) := by
    exact_mod_cast ha
  have hmul := mul_le_mul_of_nonneg_right har hd
  linarith

theorem relative_rhs_literal_split
    (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    (n C E : ℕ) (x : F) :
    (1 + 1 / ((n : ℝ) + 1)) *
        (AbcInequalityRelative.AbcStatement.logarithmicRadical x +
          Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
      C * (Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k +
        (1 + Real.log (Module.finrank ℚ k)) ^ E) =
    (1 + 1 / ((n : ℝ) + 1)) *
        AbcInequalityRelative.AbcStatement.logarithmicRadical x +
      (1 + 1 / ((n : ℝ) + 1)) *
        (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F -
          Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k) +
      (1 + 1 / ((n : ℝ) + 1) + C) *
        (Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k) +
      C * (1 + Real.log (Module.finrank ℚ k)) ^ E := by
  ring

theorem relativeAt_split
    (r n C E : ℕ)
    (h : AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt r n C E)
    (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (hr : Module.finrank k F = r)
    (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
      (1 + 1 / ((n : ℝ) + 1)) *
        AbcInequalityRelative.AbcStatement.logarithmicRadical x +
      (1 + 1 / ((n : ℝ) + 1)) *
        (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F -
          Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k) +
      (1 + 1 / ((n : ℝ) + 1) + C) *
        (Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k) +
      C * (1 + Real.log (Module.finrank ℚ k)) ^ E := by
  have hb := h k F hr x hx0 hx1
  rw [relative_rhs_literal_split k F n C E x] at hb
  exact hb

theorem relativeAt_split_of_discriminant_tower
    (r n C E : ℕ)
    (h : AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt r n C E)
    (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (hr : Module.finrank k F = r)
    (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (deltaRel : ℝ)
    (hd : Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F =
      Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k + deltaRel) :
    AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
      (1 + 1 / ((n : ℝ) + 1)) *
        AbcInequalityRelative.AbcStatement.logarithmicRadical x +
      (1 + 1 / ((n : ℝ) + 1)) * deltaRel +
      (1 + 1 / ((n : ℝ) + 1) + C) *
        (Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k) +
      C * (1 + Real.log (Module.finrank ℚ k)) ^ E := by
  have hb := relativeAt_split r n C E h k F hr x hx0 hx1
  rw [hd] at hb
  convert hb using 1
  ring

theorem relative_constant_signature (r n : ℕ) :
    (2 : ℕ) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) =
      2 ^ (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) := rfl

theorem split_positive_control :
    (3 / 2 : ℚ) * (5 + (2 + 3)) + 7 * (2 + 4) =
      (3 / 2 : ℚ) * 5 + (3 / 2 : ℚ) * 3 +
        (3 / 2 + 7 : ℚ) * 2 + 7 * 4 := by
  norm_num

theorem split_swapped_coefficients_negative_control :
    (3 / 2 : ℚ) * (5 + (2 + 3)) + 7 * (2 + 4) ≠
      (3 / 2 : ℚ) * 5 + (3 / 2 + 7 : ℚ) * 3 +
        (3 / 2 : ℚ) * 2 + 7 * 4 := by
  norm_num

theorem roth_threshold_literal (e n : ℕ) :
    EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold e n =
      2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5) := rfl

theorem roth_epsilon_inverse_sixth (n : ℕ) :
    ((1 / ((n : ℝ) + 1))⁻¹) ^ 6 = ((n : ℝ) + 1) ^ 6 := by
  simp

theorem subspace_bound_literal (a R d t : ℕ) :
    EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound a R d t =
      2 ^ ((16 * (a + R + 1)) ^ (3 * a + 70) *
        ((d + 1) ^ 7 * (t + 1) ^ 6 *
          (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := rfl

theorem epsilon_positive_control :
    ((1 / ((1 : ℝ) + 1))⁻¹) ^ 6 = 64 := by norm_num

theorem cofactor_is_not_epsilon_control :
    (4 : ℕ) ^ 2 * (2 + 1) ^ 2 = 144 ∧
      (4 : ℕ) ^ 2 * (2 + 1) ^ 2 ≠ 64 := by norm_num


end Wave6Source

namespace Wave6Different

open scoped BigOperators Matrix

def inclusion (m : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, m]
def traceGram (m : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 4 * m ^ 2]
def saturation (m : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, m⁻¹]

theorem inclusion_det (m : ℚ) : (inclusion m).det = m := by
  simp [inclusion, Matrix.det_fin_two]

theorem traceGram_det (m : ℚ) : (traceGram m).det = 8 * m ^ 2 := by
  simp [traceGram, Matrix.det_fin_two]
  ring

theorem saturation_transport (m : ℚ) (hm : m ≠ 0) :
    (saturation m)ᵀ * traceGram m * saturation m = traceGram 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [saturation, traceGram, Matrix.mul_apply, Fin.sum_univ_succ]
  field_simp [hm]

theorem saturated_discriminant (m : ℚ) (hm : m ≠ 0) :
    ((saturation m)ᵀ * traceGram m * saturation m).det = 8 := by
  rw [saturation_transport m hm, traceGram_det]
  norm_num

theorem nonsaturated_negative_control :
    (traceGram 2).det = 32 ∧ (traceGram 2).det ≠ 8 := by
  norm_num [traceGram_det]

theorem saturation_zero_negative_control :
    ((saturation 0)ᵀ * traceGram 0 * saturation 0).det ≠ 8 := by
  norm_num [saturation, traceGram, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_succ]

/- Rows are the evaluations of the divided t-jets of 1,x,x^2,
   with t=x^e. The displayed rational formulas also make sense for
   arbitrary nonzero numerical e and t. -/
def hasse3 (e x t : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, x, x ^ 2;
     0, x / (e * t), 2 * x ^ 2 / (e * t);
     0, (1 - e) * x / (2 * (e * t) ^ 2),
       (2 - e) * x ^ 2 / (e * t) ^ 2]

def logHasse3 (e x : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, x, x ^ 2;
     0, x / e, 2 * x ^ 2 / e;
     0, (1 - e) * x / (2 * e ^ 2), (2 - e) * x ^ 2 / e ^ 2]

def ordinary3 (e x t : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, x, x ^ 2;
     0, x / (e * t), 2 * x ^ 2 / (e * t);
     0, (1 - e) * x / (e * t) ^ 2,
       2 * (2 - e) * x ^ 2 / (e * t) ^ 2]

theorem hasse3_det (e x t : ℚ) (he : e ≠ 0) (ht : t ≠ 0) :
    (hasse3 e x t).det = x ^ 3 / (e * t) ^ 3 := by
  simp [hasse3, Matrix.det_fin_three]
  field_simp [he, ht]
  ring

theorem logHasse3_det (e x : ℚ) (he : e ≠ 0) :
    (logHasse3 e x).det = x ^ 3 / e ^ 3 := by
  simp [logHasse3, Matrix.det_fin_three]
  field_simp [he]
  ring

theorem ordinary3_det (e x t : ℚ) (he : e ≠ 0) (ht : t ≠ 0) :
    (ordinary3 e x t).det = 2 * x ^ 3 / (e * t) ^ 3 := by
  simp [ordinary3, Matrix.det_fin_three]
  field_simp [he, ht]
  ring

theorem quadratic_cover_hasse3 (x : ℚ) (hx : x ≠ 0) :
    (hasse3 2 x (x ^ 2)).det * (2 * x) ^ 3 = 1 := by
  rw [hasse3_det 2 x (x ^ 2) (by norm_num) (pow_ne_zero 2 hx)]
  field_simp [hx]

theorem logarithmic_correction3 (e x t : ℚ) (he : e ≠ 0) (ht : t ≠ 0) :
    (logHasse3 e x).det = t ^ 3 * (hasse3 e x t).det := by
  rw [logHasse3_det e x he, hasse3_det e x t he ht]
  field_simp [he, ht]

theorem native_hasse3_det (x : ℚ) :
    ( (!![1, x, x ^ 2; 0, 1, 2 * x; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℚ)).det = 1 := by
  simp [Matrix.det_fin_three]

theorem quadratic_loss_negative_control :
    (hasse3 2 1 1).det = 1 / 8 ∧
      (hasse3 2 1 1).det ≠ 1 / 4 := by
  norm_num [hasse3, Matrix.det_fin_three]

theorem wild_logarithmic_negative_control :
    (logHasse3 2 1).det = 1 / 8 ∧
      (logHasse3 3 1).det = 1 / 27 ∧
      (logHasse3 2 1).det ≠ 1 := by
  norm_num [logHasse3, Matrix.det_fin_three]

theorem tame_denominator_control :
    (logHasse3 2 1).det = 1 / 8 ∧ ¬ (5 : ℕ) ∣ 8 := by
  norm_num [logHasse3, Matrix.det_fin_three]

theorem first_order_directions_dependent (a b u v : ℚ) :
    ( (!![a * u, a * v; b * u, b * v] :
      Matrix (Fin 2) (Fin 2) ℚ)).det = 0 := by
  simp [Matrix.det_fin_two]
  ring

theorem independent_matrix_positive_control :
    ( (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)).det = 1 := by
  norm_num [Matrix.det_fin_two]

end Wave6Different

namespace Wave6Octic

theorem quartic_bezout (T : Polynomial ℚ) :
    (36 * T ^ 2 - 98) * (-T ^ 4 + 9 * T ^ 2 - 8) +
      (-9 * T ^ 3 + 65 * T) * (-4 * T ^ 3 + 18 * T) = 784 := by
  ring

theorem quartic_no_repeated_root {F : Type*} [Field F] [CharZero F]
    (t : F) (hf : -t ^ 4 + 9 * t ^ 2 - 8 = 0)
    (hd : -4 * t ^ 3 + 18 * t = 0) : False := by
  have h : (36 * t ^ 2 - 98) * (-t ^ 4 + 9 * t ^ 2 - 8) +
      (-9 * t ^ 3 + 65 * t) * (-4 * t ^ 3 + 18 * t) = 784 := by ring
  rw [hf, hd] at h
  norm_num at h

theorem quartic_simple_root_control :
    -(1 : ℚ) ^ 4 + 9 * 1 ^ 2 - 8 = 0 ∧
      -4 * (1 : ℚ) ^ 3 + 18 * 1 ≠ 0 := by norm_num

theorem quartic_birational_cleared (q Y : ℚ) :
    (14 * Y) ^ 2 +
      ((q + 13) ^ 2 - (q - 1) ^ 2) *
        ((q + 13) ^ 2 - 8 * (q - 1) ^ 2) =
      196 * (Y ^ 2 - q ^ 3 + 59 * q + 138) := by ring

theorem contact_section_identity {R : Type*} [CommRing R]
    (u v : R) (h : v ^ 2 = u * (u ^ 2 - 3 * u + 4)) :
    (v + u) ^ 4 + (v - u) ^ 4 = 2 * u ^ 6 + 32 * u ^ 2 := by
  apply sub_eq_zero.mp
  calc
    (v + u) ^ 4 + (v - u) ^ 4 - (2 * u ^ 6 + 32 * u ^ 2) =
        (v ^ 2 - u * (u ^ 2 - 3 * u + 4)) *
          (2 * u ^ 3 + 6 * u ^ 2 + 8 * u + 2 * v ^ 2) := by ring
    _ = 0 := by rw [h, sub_self, zero_mul]

theorem contact_section_negative_control :
    ((0 : ℚ) + 1) ^ 4 + (0 - 1) ^ 4 ≠ 2 * 1 ^ 6 + 32 * 1 ^ 2 := by
  norm_num

theorem symmetric_contact_coefficients (a h : ℚ) :
    2 * a + 6 * (a - 2 * h) = 4 * (2 * a - 3 * h) ∧
    a ^ 2 + 2 * h ^ 2 + 6 * a * (a - 2 * h) + (a - 2 * h) ^ 2 =
      2 * (2 * a - h) * (2 * a - 3 * h) := by
  constructor <;> ring

theorem symmetric_contact_condition (a h : ℚ) :
    (2 * a + 6 * (a - 2 * h) = 0 ∧
      a ^ 2 + 2 * h ^ 2 + 6 * a * (a - 2 * h) + (a - 2 * h) ^ 2 = 0) ↔
      2 * a = 3 * h := by
  constructor
  · intro hc
    linarith [hc.1]
  · intro hc
    rw [(symmetric_contact_coefficients a h).1,
      (symmetric_contact_coefficients a h).2]
    rw [hc, sub_self]
    constructor <;> ring

theorem symmetric_contact_controls :
    2 * (-3 : ℚ) = 3 * (-2) ∧
      2 * (1 : ℚ) ≠ 3 * 1 := by norm_num

theorem sextic_from_quadrics {F : Type*} [Field F] [CharZero F]
    (A B Z W : F)
    (h₁ : 2 * Z ^ 2 = A ^ 2 + A * B - B ^ 2)
    (h₂ : 2 * W ^ 2 = A ^ 2 - A * B - B ^ 2) :
    A ^ 6 - B ^ 6 - 4 * Z ^ 6 - 4 * W ^ 6 = 0 := by
  have hh : 2 * (A ^ 6 - B ^ 6 - 4 * Z ^ 6 - 4 * W ^ 6) = 0 := by
    calc
      2 * (A ^ 6 - B ^ 6 - 4 * Z ^ 6 - 4 * W ^ 6) =
          2 * A ^ 6 - 2 * B ^ 6 - (2 * Z ^ 2) ^ 3 - (2 * W ^ 2) ^ 3 := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem descent_primitive_residues :
    ∀ u v : Fin 16, u.val % 2 = 1 ∨ v.val % 2 = 1 →
      (7 * u.val ^ 4 + 6 * u.val ^ 2 * v.val ^ 2 + 15 * v.val ^ 4) % 16 = 7 ∨
      (7 * u.val ^ 4 + 6 * u.val ^ 2 * v.val ^ 2 + 15 * v.val ^ 4) % 16 = 12 ∨
      (7 * u.val ^ 4 + 6 * u.val ^ 2 * v.val ^ 2 + 15 * v.val ^ 4) % 16 = 15 := by
  decide

theorem descent_square_residues :
    ∀ w : Fin 16, w.val ^ 2 % 16 = 0 ∨ w.val ^ 2 % 16 = 1 ∨
      w.val ^ 2 % 16 = 4 ∨ w.val ^ 2 % 16 = 9 := by decide

theorem descent_residue_negative_control :
    ¬ ∃ w : Fin 16, w.val ^ 2 % 16 = 7 := by decide

end Wave6Octic

namespace Wave6Source

theorem epsilon_absorption (h R d B ε : ℝ) (hε : ε < 1)
    (hh : h ≤ R + d + ε * h + B) :
    h ≤ (R + d + B) / (1 - ε) := by
  apply (le_div_iff₀ (sub_pos.mpr hε)).2
  nlinarith

theorem slope_absorption_identity (n : ℕ) :
    (1 + 1 / ((n : ℝ) + 1)) * (1 - 1 / ((n : ℝ) + 2)) = 1 := by
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h₁, h₂]
  ring

theorem absorption_controls :
    (1 + 1 / (2 : ℚ)) * (1 - 1 / 3) = 1 ∧
      (1 + 1 / (2 : ℚ)) * (1 - 1 / 2) ≠ 1 := by norm_num

end Wave6Source

#print axioms Wave6Octic.octic_from_quadrics
#print axioms Wave6Octic.map_first_quadric
#print axioms Wave6Octic.map_second_identity
#print axioms Wave6Octic.map_second_polynomial_identity
#print axioms Wave6Octic.map_second_quadric
#print axioms Wave6Octic.elliptic_map_octic
#print axioms Wave6Octic.rationalPoint_quadric_witness
#print axioms Wave6Octic.rationalPoint_coefficients_nonzero
#print axioms Wave6Octic.rationalPoint_equation
#print axioms Wave6Octic.rationalPoint_offLine
#print axioms Wave6Octic.missing_quadric_negative_control
#print axioms Wave6Octic.off_curve_map_negative_control
#print axioms Wave6Octic.short_curve_discriminant
#print axioms Wave6Octic.short_curve_j
#print axioms Wave6Octic.quotient_j_chain
#print axioms Wave6Octic.twoIsogeny_cleared_identity
#print axioms Wave6Octic.short_curve_translation
#print axioms Wave6Octic.twist_point
#print axioms Wave6Octic.twist_tangent_slope
#print axioms Wave6Octic.twist_double_coordinates
#print axioms Wave6Octic.twist_double_on_curve
#print axioms Wave6Octic.twist_double_x_not_integral
#print axioms Wave6Octic.twist_mutation_negative_control
#print axioms Wave6Octic.quadratic_point_curve
#print axioms Wave6Octic.quadratic_point_map
#print axioms Wave6Source.fourTerm_scale
#print axioms Wave6Source.fourTerm_pair_scale
#print axioms Wave6Source.fourTerm_equation_scale_iff
#print axioms Wave6Source.fourTerm_offLine_scale_iff
#print axioms Wave6Source.onLine_negative_control
#print axioms Wave6Source.zero_scale_negative_control
#print axioms Wave6Source.offLines_specialize_seven
#print axioms Wave6Source.heightLe_mono_of_scalar_bounds
#print axioms Wave6Source.relative_rhs_literal_split
#print axioms Wave6Source.relativeAt_split
#print axioms Wave6Source.relativeAt_split_of_discriminant_tower
#print axioms Wave6Source.relative_constant_signature
#print axioms Wave6Source.split_positive_control
#print axioms Wave6Source.split_swapped_coefficients_negative_control
#print axioms Wave6Source.roth_threshold_literal
#print axioms Wave6Source.roth_epsilon_inverse_sixth
#print axioms Wave6Source.subspace_bound_literal
#print axioms Wave6Source.epsilon_positive_control
#print axioms Wave6Source.cofactor_is_not_epsilon_control
#print axioms Wave6Different.inclusion_det
#print axioms Wave6Different.traceGram_det
#print axioms Wave6Different.saturation_transport
#print axioms Wave6Different.saturated_discriminant
#print axioms Wave6Different.nonsaturated_negative_control
#print axioms Wave6Different.saturation_zero_negative_control
#print axioms Wave6Different.hasse3_det
#print axioms Wave6Different.logHasse3_det
#print axioms Wave6Different.ordinary3_det
#print axioms Wave6Different.quadratic_cover_hasse3
#print axioms Wave6Different.logarithmic_correction3
#print axioms Wave6Different.native_hasse3_det
#print axioms Wave6Different.quadratic_loss_negative_control
#print axioms Wave6Different.wild_logarithmic_negative_control
#print axioms Wave6Different.tame_denominator_control
#print axioms Wave6Different.first_order_directions_dependent
#print axioms Wave6Different.independent_matrix_positive_control
#print axioms Wave6Octic.quartic_bezout
#print axioms Wave6Octic.quartic_no_repeated_root
#print axioms Wave6Octic.quartic_simple_root_control
#print axioms Wave6Octic.quartic_birational_cleared
#print axioms Wave6Octic.contact_section_identity
#print axioms Wave6Octic.contact_section_negative_control
#print axioms Wave6Octic.symmetric_contact_coefficients
#print axioms Wave6Octic.symmetric_contact_condition
#print axioms Wave6Octic.symmetric_contact_controls
#print axioms Wave6Octic.sextic_from_quadrics
#print axioms Wave6Octic.descent_primitive_residues
#print axioms Wave6Octic.descent_square_residues
#print axioms Wave6Octic.descent_residue_negative_control
#print axioms Wave6Source.epsilon_absorption
#print axioms Wave6Source.slope_absorption_identity
#print axioms Wave6Source.absorption_controls
