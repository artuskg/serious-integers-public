import Mathlib
import FourTermEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
namespace Wave9Wall2

open NumberField IsDedekindDomain Height Module
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm
open FourTermEquation.Arithmetic.PlaneOctic

def heightRHS {F : Type} [Field F] [NumberField F]
    (n : ℕ) (c : Fin 4 → F) : ℝ :=
  logHeight c⁻¹ +
    (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) +
      ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

theorem heightLe_iff {F : Type} [Field F] [NumberField F]
    (n N : ℕ) (c x : Fin 4 → F) :
    HeightLe n N c x ↔ (N : ℝ) * logHeight x ≤ heightRHS n c := Iff.rfl

theorem not_offLines_of_height_violation {F : Type} [Field F] [NumberField F]
    (c x : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : ∑ i, c i * x i ^ 7 = 0)
    (hpair : ∀ i j, i ≠ j → c i * x i ^ 7 + c j * x j ^ 7 ≠ 0)
    (hh : heightRHS 29 c < 7 * logHeight x) : ¬ OffLines := by
  intro h
  have hx := h F 7 (by norm_num) (by norm_num) c x hc heq hpair
  have hle := (heightLe_iff 29 7 c x).mp hx
  norm_num at hle
  exact (not_lt_of_ge hle) hh

theorem not_statement_of_unbounded_height {F : Type} [Field F] [NumberField F]
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (hunbounded : ∀ B : ℝ, ∃ x : Fin 4 → F,
      (∑ i, c i * x i ^ 7 = 0) ∧
      (∀ i j, i ≠ j → c i * x i ^ 7 + c j * x j ^ 7 ≠ 0) ∧
      B < logHeight x) : ¬ FourTermEquation.Statement := by
  obtain ⟨x, heq, hpair, hh⟩ := hunbounded (heightRHS 29 c / 7)
  have hv : heightRHS 29 c < 7 * logHeight x := by linarith
  exact not_offLines_of_height_violation c x hc heq hpair hv

theorem not_statement_of_height_growth {F : Type} [Field F] [NumberField F]
    {T : Type*} (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (point : T → Fin 4 → F) (parameterHeight : T → ℝ)
    (good : T → Prop) (d C : ℝ) (hd : 0 < d)
    (hunbounded : ∀ B : ℝ, ∃ t, good t ∧ B < parameterHeight t)
    (heq : ∀ t, good t → ∑ i, c i * point t i ^ 7 = 0)
    (hpair : ∀ t, good t → ∀ i j, i ≠ j →
      c i * point t i ^ 7 + c j * point t j ^ 7 ≠ 0)
    (hgrowth : ∀ t, good t → d * parameterHeight t - C ≤ logHeight (point t)) :
    ¬ FourTermEquation.Statement := by
  apply not_statement_of_unbounded_height c hc
  intro B
  obtain ⟨t, ht, hgt⟩ := hunbounded ((B + C) / d)
  refine ⟨point t, heq t ht, hpair t ht, ?_⟩
  have hm : B + C < d * parameterHeight t := by
    have hh := (div_lt_iff₀ hd).mp hgt
    nlinarith
  have hlo := hgrowth t ht
  linarith

theorem heightRHS_one (F : Type) [Field F] [NumberField F] (n : ℕ) :
    heightRHS n (1 : Fin 4 → F) =
      ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|) := by
  have hz : (count fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i : Fin 4, v.valuation F ((1 : Fin 4 → F) i) ≠ 1) = 0 := by
    simp [count]
  rw [heightRHS, hz]
  simp only [inv_one, Height.logHeight_one, mul_zero, zero_add]

theorem heightLe_septic_one_iff (F : Type) [Field F] [NumberField F]
    (x : Fin 4 → F) :
    HeightLe 29 7 (1 : Fin 4 → F) x ↔
      7 * logHeight x ≤
        ack 13 (finrank ℚ F + 29) * (1 + Real.log |(discr F : ℝ)|) := by
  rw [heightLe_iff, heightRHS_one]
  norm_num

theorem fermat_line_equation {K : Type*} [CommRing K] (s t : K) :
    ∑ i : Fin 4, (![s, -s, t, -t] i) ^ 7 = 0 := by
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  ring

theorem fermat_line_has_cancellation {K : Type*} [CommRing K] (s t : K) :
    ¬ (∀ i j : Fin 4, i ≠ j →
      (![s, -s, t, -t] i) ^ 7 + (![s, -s, t, -t] j) ^ 7 ≠ 0) := by
  intro h
  have hp := h 0 1 (by decide)
  exact hp (by norm_num; ring)

theorem off_line_at_most_one_zero {K : Type*} [CommRing K]
    (c x : Fin 4 → K)
    (hpair : ∀ i j, i ≠ j → c i * x i ^ 7 + c j * x j ^ 7 ≠ 0)
    (i j : Fin 4) (hi : x i = 0) (hj : x j = 0) : i = j := by
  by_contra hij
  exact hpair i j hij (by simp [hi, hj])

theorem admissible_rational_tuple :
    let c : Fin 4 → ℚ := ![1, 2, 3, -6]
    let x : Fin 4 → ℚ := 1
    (∀ i, c i ≠ 0) ∧
      (∑ i, c i * x i ^ 7 = 0) ∧
      (∀ i j, i ≠ j → c i * x i ^ 7 + c j * x j ^ 7 ≠ 0) := by
  dsimp
  constructor
  · intro i
    fin_cases i <;> norm_num
  constructor
  · norm_num [Fin.sum_univ_succ]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *

theorem scaling_preserves_logHeight {F : Type} [Field F] [NumberField F]
    (x : Fin 4 → F) (a : F) (ha : a ≠ 0) :
    logHeight (a • x) = logHeight x :=
  Height.logHeight_smul_eq_logHeight x ha

theorem coordinate_ratio_height_le {F : Type} [Field F] [NumberField F]
    (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have h : (x ∘ ![i, j]) = ![x i, x j] := by
    funext k
    fin_cases k <;> rfl
  rw [← h]
  exact Height.logHeight_comp_le _ _

theorem finite_ratio_image_of_offLines {F : Type} [Field F] [NumberField F]
    {T : Type*} (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (point : T → Fin 4 → F)
    (heq : ∀ t, ∑ k, c k * point t k ^ 7 = 0)
    (hpair : ∀ t, ∀ i j, i ≠ j →
      c i * point t i ^ 7 + c j * point t j ^ 7 ≠ 0)
    (i j : Fin 4) (hOff : OffLines) :
    (Set.range (fun t => point t i / point t j)).Finite := by
  apply (NumberField.finite_setOfPred_logHeight₁_le F (heightRHS 29 c / 7)).subset
  rintro a ⟨t, rfl⟩
  have hbound := (heightLe_iff 29 7 c (point t)).mp
    (hOff F 7 (by norm_num) (by norm_num) c (point t) hc (heq t) (hpair t))
  have hratio := coordinate_ratio_height_le (point t) i j
  norm_num at hbound
  dsimp
  linarith

theorem not_statement_of_infinite_ratio_image {F : Type} [Field F] [NumberField F]
    {T : Type*} (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (point : T → Fin 4 → F)
    (heq : ∀ t, ∑ k, c k * point t k ^ 7 = 0)
    (hpair : ∀ t, ∀ i j, i ≠ j →
      c i * point t i ^ 7 + c j * point t j ^ 7 ≠ 0)
    (i j : Fin 4)
    (hinfinite : (Set.range (fun t => point t i / point t j)).Infinite) :
    ¬ FourTermEquation.Statement := by
  intro h
  exact hinfinite (finite_ratio_image_of_offLines c hc point heq hpair i j h)

theorem infinite_polynomial_ratio_image {K : Type*} [Field K]
    (f g : Polynomial K) (S : Set K) (hS : S.Infinite) (hg : g ≠ 0)
    (hnonconstant : ∀ a : K, f - Polynomial.C a * g ≠ 0) :
    ((fun t => f.eval t / g.eval t) '' S).Infinite := by
  intro himage
  apply hS
  apply Set.Finite.of_finite_fibers (fun t => f.eval t / g.eval t) himage
  intro a ha
  apply ((Polynomial.finite_setOfPred_isRoot hg).union
    (Polynomial.finite_setOfPred_isRoot (hnonconstant a))).subset
  rintro t ⟨ht, hvalue⟩
  by_cases hden : g.eval t = 0
  · exact Or.inl hden
  · right
    have heq : f.eval t / g.eval t = a := hvalue
    have hmul := (div_eq_iff hden).mp heq
    change (f - Polynomial.C a * g).eval t = 0
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, sub_eq_zero] using hmul

theorem not_statement_of_polynomial_parametrization
    {F : Type} [Field F] [NumberField F]
    (f : Fin 4 → Polynomial F)
    (hsum : ∑ k, f k ^ 7 = 0)
    (hpairs : ∀ i j, i ≠ j → f i ^ 7 + f j ^ 7 ≠ 0)
    (i j : Fin 4) (hj : f j ≠ 0)
    (hnonconstant : ∀ a : F, f i - Polynomial.C a * f j ≠ 0) :
    ¬ FourTermEquation.Statement := by
  let S : Set F := {t | ∀ k l : Fin 4, k ≠ l →
    (f k).eval t ^ 7 + (f l).eval t ^ 7 ≠ 0}
  have hgood : ∀ᶠ t in Filter.cofinite, t ∈ S := by
    apply Filter.eventually_all.mpr
    intro k
    apply Filter.eventually_all.mpr
    intro l
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall (fun _ hne => (hne hkl).elim)
    · filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite (hpairs k l hkl)]
        with t ht
      intro _
      simpa only [Polynomial.eval_add, Polynomial.eval_pow] using ht
  have hS : S.Infinite :=
    Filter.frequently_cofinite_mem_iff_infinite.mp hgood.frequently
  let point : S → Fin 4 → F := fun t k => (f k).eval t
  have heq : ∀ t : S, ∑ k, (1 : Fin 4 → F) k * point t k ^ 7 = 0 := by
    intro t
    have h := congrArg (Polynomial.eval (t : F)) hsum
    simpa [point, Polynomial.eval_finsetSum] using h
  have hpair : ∀ t : S, ∀ k l, k ≠ l →
      (1 : Fin 4 → F) k * point t k ^ 7 +
        (1 : Fin 4 → F) l * point t l ^ 7 ≠ 0 := by
    intro t k l hkl
    simpa only [Pi.one_apply, one_mul, point] using t.property k l hkl
  apply not_statement_of_infinite_ratio_image (1 : Fin 4 → F)
    (by intro k; simp) point heq hpair i j
  have h := infinite_polynomial_ratio_image (f i) (f j) S hS hj hnonconstant
  simpa only [Set.image_eq_range, point] using h

end Wave9Wall2

namespace Wave9Wall2

open Polynomial

theorem four_triple_divisors
    {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    (f g h k w : R) (n : ℕ) (hprod : f * g * h * k ≠ 0)
    (hcover : ∀ p : R, Prime p → ¬p ∣ f ∨ ¬p ∣ g ∨ ¬p ∣ h ∨ ¬p ∣ k)
    (hf : (g * h * k) ^ n ∣ w) (hg : (f * h * k) ^ n ∣ w)
    (hh : (f * g * k) ^ n ∣ w) (hk : (f * g * h) ^ n ∣ w) :
    (f * g * h * k) ^ n ∣ w := by
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero n hprod)).mpr
  intro p hp
  rcases hcover p hp with hf0 | hg0 | hh0 | hk0
  · have he := emultiplicity_eq_zero.mpr hf0
    simpa only [emultiplicity_pow hp, emultiplicity_mul hp, he, zero_add] using
      (emultiplicity_le_emultiplicity_of_dvd_right (a := p) hf)
  · have he := emultiplicity_eq_zero.mpr hg0
    simpa only [emultiplicity_pow hp, emultiplicity_mul hp, he, add_zero] using
      (emultiplicity_le_emultiplicity_of_dvd_right (a := p) hg)
  · have he := emultiplicity_eq_zero.mpr hh0
    simpa only [emultiplicity_pow hp, emultiplicity_mul hp, he, add_zero] using
      (emultiplicity_le_emultiplicity_of_dvd_right (a := p) hh)
  · have he := emultiplicity_eq_zero.mpr hk0
    simpa only [emultiplicity_pow hp, emultiplicity_mul hp, he, add_zero] using
      (emultiplicity_le_emultiplicity_of_dvd_right (a := p) hk)

def detThree {R : Type*} [CommRing R]
    (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

theorem detThree_eq_matrix_det {R : Type*} [CommRing R]
    (a b c d e f g h i : R) :
    detThree a b c d e f g h i =
      Matrix.det !![a, b, c; d, e, f; g, h, i] := by
  simp [Matrix.det_fin_three, detThree]
  ring

def W3 {R : Type*} [CommRing R] (f g h : R[X]) : R[X] :=
  detThree f g h (derivative f) (derivative g) (derivative h)
    (derivative (derivative f)) (derivative (derivative g))
    (derivative (derivative h))

def reducedW3 {R : Type*} [CommRing R] (f g h : R[X]) : R[X] :=
  detThree (f ^ 2) (g ^ 2) (h ^ 2)
    (f * derivative f) (g * derivative g) (h * derivative h)
    (6 * derivative f ^ 2 + f * derivative (derivative f))
    (6 * derivative g ^ 2 + g * derivative (derivative g))
    (6 * derivative h ^ 2 + h * derivative (derivative h))

theorem wronskian_seventh_powers {R : Type*} [CommRing R]
    (f g h : R[X]) :
    W3 (f ^ 7) (g ^ 7) (h ^ 7) =
      49 * (f * g * h) ^ 5 * reducedW3 f g h := by
  simp only [W3, reducedW3, detThree, derivative_pow, derivative_mul, map_natCast]
  norm_num
  ring

theorem wronskian_triple_factor {R : Type*} [CommRing R]
    (f g h : R[X]) :
    (f * g * h) ^ 5 ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  refine ⟨49 * reducedW3 f g h, ?_⟩
  rw [wronskian_seventh_powers]
  ring

theorem wronskian_swap_first {R : Type*} [CommRing R]
    (f g h : R[X]) : W3 g f h = -W3 f g h := by
  unfold W3 detThree
  ring

theorem wronskian_cycle {R : Type*} [CommRing R]
    (f g h : R[X]) : W3 h f g = W3 f g h := by
  unfold W3 detThree
  ring

theorem wronskian_four_term_relation {R : Type*} [CommRing R]
    (f g h k : R[X]) (hrel : f + g + h + k = 0) :
    W3 f g h = -W3 f g k := by
  have hk : k = -(f + g + h) := by linear_combination hrel
  rw [hk]
  simp only [W3, detThree, derivative_neg, derivative_add]
  ring

theorem wronskian_fourth_factor {R : Type*} [CommRing R]
    (f g h k : R[X]) (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0) :
    k ^ 5 ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  rw [wronskian_four_term_relation _ _ _ _ hrel]
  apply dvd_neg.mpr
  exact (show k ^ 5 ∣ (f * g * k) ^ 5 by
    rw [mul_pow]
    exact dvd_mul_left _ _).trans (wronskian_triple_factor f g k)

theorem wronskian_global_product_factor {R : Type*} [CommRing R]
    (f g h k : R[X])
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : Ideal.span ({f, g, h, k} : Set R[X]) = ⊤) :
    (f * g * h * k) ^ 5 ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  have hA : W3 (g ^ 7) (h ^ 7) (k ^ 7) =
      -W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
    calc
      _ = -W3 (g ^ 7) (h ^ 7) (f ^ 7) :=
        wronskian_four_term_relation _ _ _ _ (by linear_combination hrel)
      _ = _ := by rw [← wronskian_cycle (g ^ 7) (h ^ 7) (f ^ 7)]
  have hB : W3 (f ^ 7) (h ^ 7) (k ^ 7) =
      W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
    calc
      _ = -W3 (f ^ 7) (h ^ 7) (g ^ 7) :=
        wronskian_four_term_relation _ _ _ _ (by linear_combination hrel)
      _ = _ := by unfold W3 detThree; ring
  have hC : W3 (f ^ 7) (g ^ 7) (k ^ 7) =
      -W3 (f ^ 7) (g ^ 7) (h ^ 7) :=
    wronskian_four_term_relation _ _ _ _ (by linear_combination hrel)
  have hfa : (g * h * k) ^ 5 ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
    have hh := wronskian_triple_factor g h k
    rw [hA] at hh
    exact dvd_neg.mp hh
  have hfb : (f * h * k) ^ 5 ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
    simpa only [hB] using wronskian_triple_factor f h k
  have hfc : (f * g * k) ^ 5 ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
    have hh := wronskian_triple_factor f g k
    rw [hC] at hh
    exact dvd_neg.mp hh
  have hfd := wronskian_triple_factor f g h
  apply Ideal.mem_span_singleton.mp
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem
    (Ideal.span ({(f * g * h * k) ^ 5} : Set R[X]))
    ({f, g, h, k} : Set R[X]) hbase
  rintro ⟨r, hr⟩
  refine ⟨5, Ideal.mem_span_singleton.mpr ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rcases hfa with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only [smul_eq_mul, hq]
    ring
  · rcases hfb with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only [smul_eq_mul, hq]
    ring
  · rcases hfc with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only [smul_eq_mul, hq]
    ring
  · rcases hfd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only [smul_eq_mul, hq]
    ring

theorem wronskian_first_column_order {R : Type*} [CommRing R]
    (f g h q : R[X]) (n : ℕ) (hf : q ^ n ∣ f) :
    q ^ (n - 2) ∣ W3 f g h := by
  have h0 : q ^ (n - 2) ∣ f := (pow_dvd_pow q (Nat.sub_le _ _)).trans hf
  have h1 : q ^ (n - 2) ∣ derivative f :=
    (pow_dvd_pow q (by omega : n - 2 ≤ n - 1)).trans
      (pow_sub_one_dvd_derivative_of_pow_dvd hf)
  have h2 : q ^ (n - 2) ∣ derivative (derivative f) := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      (pow_sub_dvd_iterate_derivative_of_pow_dvd 2 hf)
  unfold W3 detThree
  exact (h0.mul_right _).sub
    (((h1.mul_right _).sub (h2.mul_left _)).mul_left _)
    |>.add (((h1.mul_right _).sub (h2.mul_left _)).mul_left _)

theorem seventh_power_multiple_root_order {R : Type*} [CommRing R]
    (f g h q : R[X]) (m : ℕ) (hf : q ^ m ∣ f) :
    q ^ (7 * m - 2) ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  apply wronskian_first_column_order
  simpa only [← pow_mul, Nat.mul_comm] using pow_dvd_pow_of_dvd hf 7

theorem wronskian_two_column_order {R : Type*} [CommRing R]
    (f g h q : R[X]) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hf : q ^ m ∣ f) (hg : q ^ n ∣ g) :
    q ^ (m + n - 3) ∣ W3 f g h := by
  have hprod {a b : R[X]} {u v : ℕ}
      (huv : m + n - 3 ≤ u + v) (ha : q ^ u ∣ a) (hb : q ^ v ∣ b) :
      q ^ (m + n - 3) ∣ a * b := by
    exact (pow_dvd_pow q huv).trans (by simpa only [pow_add] using mul_dvd_mul ha hb)
  have hf1 := pow_sub_one_dvd_derivative_of_pow_dvd hf
  have hg1 := pow_sub_one_dvd_derivative_of_pow_dvd hg
  have hf2 : q ^ (m - 2) ∣ derivative (derivative f) := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      pow_sub_dvd_iterate_derivative_of_pow_dvd 2 hf
  have hg2 : q ^ (n - 2) ∣ derivative (derivative g) := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      pow_sub_dvd_iterate_derivative_of_pow_dvd 2 hg
  have hw : W3 f g h =
      (f * derivative g) * derivative (derivative h) -
      (f * derivative (derivative g)) * derivative h -
      (derivative f * g) * derivative (derivative h) +
      (derivative (derivative f) * g) * derivative h +
      (derivative f * derivative (derivative g)) * h -
      (derivative (derivative f) * derivative g) * h := by
    unfold W3 detThree
    ring
  rw [hw]
  exact (((((hprod (by omega) hf hg1).mul_right _).sub
    ((hprod (by omega) hf hg2).mul_right _)).sub
    ((hprod (by omega) hf1 hg).mul_right _)).add
    ((hprod (by omega) hf2 hg).mul_right _)).add
    ((hprod (by omega) hf1 hg2).mul_right _) |>.sub
    ((hprod (by omega) hf2 hg1).mul_right _)

theorem seventh_power_common_root_order {R : Type*} [CommRing R]
    (f g h q : R[X]) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : q ^ m ∣ f) (hg : q ^ n ∣ g) :
    q ^ (7 * m + 7 * n - 3) ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  apply wronskian_two_column_order _ _ _ _ (7 * m) (7 * n) (by omega) (by omega)
  · simpa only [← pow_mul, Nat.mul_comm] using pow_dvd_pow_of_dvd hf 7
  · simpa only [← pow_mul, Nat.mul_comm] using pow_dvd_pow_of_dvd hg 7

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem wronskian_common_factor_identity {R : Type*} [CommRing R]
    (a f g h : R[X]) :
    W3 (a * f) (a * g) h =
      a ^ 2 * W3 f g h +
      (a * derivative a) *
        (h * (f * derivative (derivative g) - derivative (derivative f) * g) -
          2 * derivative h * (f * derivative g - derivative f * g)) +
      (2 * derivative a ^ 2 - a * derivative (derivative a)) *
        (f * derivative g - derivative f * g) * h := by
  simp only [W3, detThree, derivative_mul, derivative_add]
  ring

theorem wronskian_equal_two_column_order {R : Type*} [CommRing R]
    (f g h q : R[X]) (n : ℕ) (hn : 2 ≤ n)
    (hf : q ^ n ∣ f) (hg : q ^ n ∣ g) :
    q ^ (2 * n - 2) ∣ W3 f g h := by
  rcases hf with ⟨a, rfl⟩
  rcases hg with ⟨b, rfl⟩
  have hprod {a b : R[X]} {u v : ℕ}
      (huv : 2 * n - 2 ≤ u + v) (ha : q ^ u ∣ a) (hb : q ^ v ∣ b) :
      q ^ (2 * n - 2) ∣ a * b := by
    exact (pow_dvd_pow q huv).trans (by simpa only [pow_add] using mul_dvd_mul ha hb)
  have h0 : q ^ n ∣ q ^ n := dvd_rfl
  have h1 := pow_sub_one_dvd_derivative_of_pow_dvd h0
  have h2 : q ^ (n - 2) ∣ derivative (derivative (q ^ n)) := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      pow_sub_dvd_iterate_derivative_of_pow_dvd 2 h0
  have h00 : q ^ (2 * n - 2) ∣ (q ^ n) ^ 2 := by
    simpa only [pow_two] using hprod (by omega) h0 h0
  have h01 := hprod (by omega) h0 h1
  have h11 : q ^ (2 * n - 2) ∣ derivative (q ^ n) ^ 2 := by
    simpa only [pow_two] using hprod (by omega) h1 h1
  have h02 := hprod (by omega) h0 h2
  rw [wronskian_common_factor_identity]
  exact ((h00.mul_right _).add (h01.mul_right _)).add
    ((((h11.mul_left 2).sub h02).mul_right _).mul_right _)

theorem seventh_power_equal_common_root_order {R : Type*} [CommRing R]
    (f g h q : R[X]) (m : ℕ) (hm : 1 ≤ m)
    (hf : q ^ m ∣ f) (hg : q ^ m ∣ g) :
    q ^ (14 * m - 2) ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  have hh := wronskian_equal_two_column_order (f ^ 7) (g ^ 7) (h ^ 7) q
    (7 * m) (by omega)
    (by simpa only [← pow_mul, Nat.mul_comm] using pow_dvd_pow_of_dvd hf 7)
    (by simpa only [← pow_mul, Nat.mul_comm] using pow_dvd_pow_of_dvd hg 7)
  have hnum : 2 * (7 * m) - 2 = 14 * m - 2 := by omega
  simpa only [hnum] using hh

theorem seventh_power_common_root_excess_two {R : Type*} [CommRing R]
    (f g h q : R[X]) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : q ^ m ∣ f) (hg : q ^ n ∣ g) :
    q ^ (5 * (m + n) + 2) ∣ W3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  by_cases heq : m = n
  · subst n
    exact (pow_dvd_pow q (by omega : 5 * (m + m) + 2 ≤ 14 * m - 2)).trans
      (seventh_power_equal_common_root_order f g h q m hm hf hg)
  · exact (pow_dvd_pow q (by omega : 5 * (m + n) + 2 ≤ 7 * m + 7 * n - 3)).trans
      (seventh_power_common_root_order f g h q m n hm hn hf hg)

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem wronskian_common_factor {K : Type*} [CommRing K]
    (d f g : K[X]) :
    Polynomial.wronskian (d * f) (d * g) = d ^ 2 * Polynomial.wronskian f g := by
  simp only [Polynomial.wronskian, derivative_mul]
  ring

theorem wronskian_zero_proportional {K : Type*} [Field K] [CharZero K]
    (f g : K[X]) (hf : f ≠ 0) (hw : Polynomial.wronskian f g = 0) :
    ∃ c : K, g = C c * f := by
  classical
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨a, ha⟩ := gcd_dvd_left f g
  obtain ⟨b, hb⟩ := gcd_dvd_right f g
  let d := gcd f g
  have hd : d ≠ 0 := gcd_ne_zero_of_left hf
  have ha' : f = d * a := ha
  have hb' : g = d * b := hb
  have ha0 : a ≠ 0 := (mul_ne_zero_iff.mp (ha' ▸ hf)).2
  have hab : IsCoprime a b := by
    have hqa := EuclideanDomain.eq_div_of_mul_eq_right hd ha'.symm
    have hqb := EuclideanDomain.eq_div_of_mul_eq_right hd hb'.symm
    rw [hqa, hqb]
    exact isCoprime_div_gcd_div_gcd hg
  have hwab : Polynomial.wronskian a b = 0 := by
    rw [ha', hb', wronskian_common_factor] at hw
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hd)
  obtain ⟨hda, hdb⟩ := hab.wronskian_eq_zero_iff.mp hwab
  have hac := eq_C_of_derivative_eq_zero hda
  have hbc := eq_C_of_derivative_eq_zero hdb
  have hac0 : a.coeff 0 ≠ 0 := by
    intro h
    apply ha0
    rw [hac, h, C_0]
  refine ⟨b.coeff 0 / a.coeff 0, ?_⟩
  calc
    g = d * C (b.coeff 0) := hb'.trans (congrArg (fun z => d * z) hbc)
    _ = C (b.coeff 0 / a.coeff 0) * (d * C (a.coeff 0)) := by
      rw [mul_left_comm, ← C_mul, div_mul_cancel₀ _ hac0]
    _ = C (b.coeff 0 / a.coeff 0) * f := by rw [ha', ← hac]

theorem nested_wronskian_identity {K : Type*} [CommRing K]
    (f g h : K[X]) :
    Polynomial.wronskian (Polynomial.wronskian f g) (Polynomial.wronskian f h) =
      f * W3 f g h := by
  simp only [Polynomial.wronskian, W3, detThree, derivative_sub, derivative_mul]
  ring

theorem W3_zero_relation {K : Type*} [Field K] [CharZero K]
    (f g h : K[X]) (hf : f ≠ 0) (hw : W3 f g h = 0) :
    ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      C a * f + C b * g + C c * h = 0 := by
  by_cases hfg : Polynomial.wronskian f g = 0
  · obtain ⟨a, ha⟩ := wronskian_zero_proportional f g hf hfg
    refine ⟨-a, 1, 0, Or.inr (Or.inl one_ne_zero), ?_⟩
    simp only [C_neg, C_1, C_0, neg_mul, one_mul, zero_mul, add_zero, ha]
    ring
  · have hnest : Polynomial.wronskian (Polynomial.wronskian f g)
        (Polynomial.wronskian f h) = 0 := by
      rw [nested_wronskian_identity, hw, mul_zero]
    obtain ⟨a, ha⟩ := wronskian_zero_proportional
      (Polynomial.wronskian f g) (Polynomial.wronskian f h) hfg hnest
    have hrel : Polynomial.wronskian f (h - C a * g) = 0 := by
      simp only [Polynomial.wronskian, derivative_sub, derivative_C_mul] at ha ⊢
      linear_combination ha
    obtain ⟨b, hb⟩ := wronskian_zero_proportional f (h - C a * g) hf hrel
    refine ⟨-b, -a, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
    simp only [C_neg, C_1, neg_mul, one_mul]
    linear_combination hb

theorem W3_ne_zero_of_linearIndependent {K : Type*} [Field K] [CharZero K]
    (f g h : K[X]) (hli : LinearIndependent K ![f, g, h]) : W3 f g h ≠ 0 := by
  intro hw
  have hf : f ≠ 0 := by simpa using hli.ne_zero 0
  obtain ⟨a, b, c, hn, heq⟩ := W3_zero_relation f g h hf hw
  have hc := (Fintype.linearIndependent_iff.mp hli) ![a, b, c]
  have hsum : ∑ i : Fin 3, ![a, b, c] i • ![f, g, h] i = 0 := by
    simpa only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero, smul_eq_C_mul, add_assoc] using heq
  have hz := hc hsum
  rcases hn with ha | hb | hh
  · exact ha (hz 0)
  · exact hb (hz 1)
  · exact hh (hz 2)

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem wronskian_cancelLeads_equal_degree {K : Type*} [CommRing K]
    (f g : K[X]) (hdeg : f.natDegree = g.natDegree) :
    Polynomial.wronskian f (f.cancelLeads g) =
      C f.leadingCoeff * Polynomial.wronskian f g := by
  simp only [cancelLeads, hdeg, Nat.sub_self, pow_zero, mul_one,
    Polynomial.wronskian, derivative_sub, derivative_C_mul]
  ring

theorem wronskian_natDegree_le_twice_sub_two {K : Type*} [Field K]
    (f g : K[X]) (D : ℕ) (hfD : f.natDegree ≤ D) (hgD : g.natDegree ≤ D)
    (hw : Polynomial.wronskian f g ≠ 0) :
    (Polynomial.wronskian f g).natDegree ≤ 2 * D - 2 := by
  have hb := natDegree_wronskian_lt_add hw
  by_cases hfEq : f.natDegree = D
  · by_cases hgEq : g.natDegree = D
    · have hD : 0 < D := by omega
      have hf : f ≠ 0 := by intro h; simp [h] at hw
      have hfg : f.natDegree = g.natDegree := hfEq.trans hgEq.symm
      have hc : (f.cancelLeads g).natDegree < D := by
        simpa only [hgEq] using
          natDegree_cancelLeads_lt_of_natDegree_le_natDegree hfg.le (by omega)
      have heq := wronskian_cancelLeads_equal_degree f g hfg
      have hw' : Polynomial.wronskian f (f.cancelLeads g) ≠ 0 := by
        rw [heq]
        exact mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)) hw
      have hlt := natDegree_wronskian_lt_add hw'
      rw [heq, natDegree_C_mul (leadingCoeff_ne_zero.mpr hf)] at hlt
      omega
    · omega
  · omega

theorem W3_natDegree_bound_first_max {K : Type*} [Field K]
    (f g h : K[X]) (D : ℕ) (hD : 2 ≤ D)
    (hfD : f.natDegree = D) (hgD : g.natDegree ≤ D) (hhD : h.natDegree ≤ D)
    (hw : W3 f g h ≠ 0) : (W3 f g h).natDegree ≤ 3 * D - 6 := by
  have hf : f ≠ 0 := by intro h; simp [h] at hfD; omega
  have hnest : Polynomial.wronskian (Polynomial.wronskian f g)
      (Polynomial.wronskian f h) ≠ 0 := by
    rw [nested_wronskian_identity]
    exact mul_ne_zero hf hw
  have hfg : Polynomial.wronskian f g ≠ 0 := by
    intro he
    simp only [he, wronskian_zero_left, ne_eq, not_true_eq_false] at hnest
  have hfh : Polynomial.wronskian f h ≠ 0 := by
    intro he
    simp only [he, wronskian_zero_right, ne_eq, not_true_eq_false] at hnest
  have hU := wronskian_natDegree_le_twice_sub_two f g D hfD.le hgD hfg
  have hV := wronskian_natDegree_le_twice_sub_two f h D hfD.le hhD hfh
  have hUV := wronskian_natDegree_le_twice_sub_two _ _ (2 * D - 2) hU hV hnest
  rw [nested_wronskian_identity, natDegree_mul hf hw, hfD] at hUV
  omega

theorem W3_zero_of_natDegree_le_one {K : Type*} [CommRing K]
    (f g h : K[X]) (hf : f.natDegree ≤ 1) (hg : g.natDegree ≤ 1)
    (hh : h.natDegree ≤ 1) : W3 f g h = 0 := by
  have hd (p : K[X]) (hp : p.natDegree ≤ 1) : derivative (derivative p) = 0 := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      iterate_derivative_eq_zero (p := p) (x := 2) (by omega)
  simp only [W3, detThree, hd f hf, hd g hg, hd h hh, mul_zero, sub_self, add_zero]

theorem W3_natDegree_bound {K : Type*} [Field K]
    (f g h : K[X]) (D : ℕ) (hD : 2 ≤ D)
    (hfD : f.natDegree ≤ D) (hgD : g.natDegree ≤ D) (hhD : h.natDegree ≤ D)
    (hw : W3 f g h ≠ 0) : (W3 f g h).natDegree ≤ 3 * D - 6 := by
  have hmax (a b c : K[X]) (ha : a.natDegree ≤ D)
      (hb : b.natDegree ≤ a.natDegree) (hc : c.natDegree ≤ a.natDegree)
      (habc : W3 a b c ≠ 0) : (W3 a b c).natDegree ≤ 3 * D - 6 := by
    have htwo : 2 ≤ a.natDegree := by
      by_contra hnot
      have ha1 : a.natDegree ≤ 1 := by omega
      exact habc (W3_zero_of_natDegree_le_one a b c ha1 (by omega) (by omega))
    have h := W3_natDegree_bound_first_max a b c a.natDegree htwo rfl hb hc habc
    omega
  by_cases hfg : g.natDegree ≤ f.natDegree
  · by_cases hfh : h.natDegree ≤ f.natDegree
    · exact hmax f g h hfD hfg hfh hw
    · have he : W3 h f g = W3 f g h := wronskian_cycle f g h
      have hh := hmax h f g hhD (by omega) (by omega) (by simpa only [he] using hw)
      simpa only [he] using hh
  · by_cases hgh : h.natDegree ≤ g.natDegree
    · have he : W3 g f h = -W3 f g h := wronskian_swap_first f g h
      have hh := hmax g f h hgD (by omega) hgh (by simpa only [he, neg_ne_zero] using hw)
      simpa only [he, natDegree_neg] using hh
    · have he : W3 h f g = W3 f g h := wronskian_cycle f g h
      have hh := hmax h f g hhD (by omega) (by omega) (by simpa only [he] using hw)
      simpa only [he] using hh

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem seventh_two_Wronskian_factor {K : Type*} [CommRing K] (f g : K[X]) :
    Polynomial.wronskian (f ^ 7) (g ^ 7) =
      7 * (f * g) ^ 6 * Polynomial.wronskian f g := by
  simp only [Polynomial.wronskian, derivative_pow, map_natCast]
  norm_num
  ring

theorem seventh_two_term_wronskian_zero {K : Type*} [Field K] [CharZero K]
    (f g : K[X]) (hf : f ≠ 0) (hg : g ≠ 0) (a b : K)
    (hn : a ≠ 0 ∨ b ≠ 0) (heq : C a * f ^ 7 + C b * g ^ 7 = 0) :
    Polynomial.wronskian f g = 0 := by
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, C_0, zero_mul, add_zero] at heq
    have ha0 := C_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (pow_ne_zero 7 hf))
    rcases hn with ha | hb
    · exact ha ha0
    · exact hb hb0
  have hd := congrArg derivative heq
  simp only [derivative_add, derivative_C_mul, derivative_zero] at hd
  have hw : C b * Polynomial.wronskian (f ^ 7) (g ^ 7) = 0 := by
    unfold Polynomial.wronskian
    linear_combination (f ^ 7) * hd - derivative (f ^ 7) * heq
  have hw7 : Polynomial.wronskian (f ^ 7) (g ^ 7) = 0 :=
    (mul_eq_zero.mp hw).resolve_left (C_ne_zero.mpr hb)
  rw [seventh_two_Wronskian_factor] at hw7
  exact (mul_eq_zero.mp hw7).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 6 (mul_ne_zero hf hg)))

theorem weighted_seventh_relation_wronskian_zero {K : Type*} [Field K] [CharZero K]
    (f g h : K[X]) (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (heq : C a * f ^ 7 + C b * g ^ 7 + C c * h ^ 7 = 0) :
    Polynomial.wronskian f g = 0 := by
  classical
  obtain ⟨f', hff⟩ := gcd_dvd_left f g
  obtain ⟨g', hgg⟩ := gcd_dvd_right f g
  let d := gcd f g
  have hd : d ≠ 0 := gcd_ne_zero_of_left hf
  have hff' : f = d * f' := hff
  have hgg' : g = d * g' := hgg
  have hfc : f' ≠ 0 := (mul_ne_zero_iff.mp (hff' ▸ hf)).2
  have hgc : g' ≠ 0 := (mul_ne_zero_iff.mp (hgg' ▸ hg)).2
  have hcop : IsCoprime f' g' := by
    rw [EuclideanDomain.eq_div_of_mul_eq_right hd hff'.symm,
      EuclideanDomain.eq_div_of_mul_eq_right hd hgg'.symm]
    exact isCoprime_div_gcd_div_gcd hg
  have hdiv : d ^ 7 ∣ C c * h ^ 7 := by
    refine ⟨-(C a * f' ^ 7 + C b * g' ^ 7), ?_⟩
    rw [hff', hgg'] at heq
    linear_combination heq
  have hdc : IsCoprime (d ^ 7) (C c) := by
    refine ⟨0, C c⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc, C_1]
  obtain ⟨h', hhh⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (n := 7) (by norm_num)).mp
    (hdc.dvd_of_dvd_mul_left hdiv)
  have hhc : h' ≠ 0 := (mul_ne_zero_iff.mp (hhh ▸ hh)).2
  have hnormalized : C a * f' ^ 7 + C b * g' ^ 7 + C c * h' ^ 7 = 0 := by
    apply (mul_eq_zero.mp (show d ^ 7 *
        (C a * f' ^ 7 + C b * g' ^ 7 + C c * h' ^ 7) = 0 by
      rw [hff', hgg', hhh] at heq
      linear_combination heq)).resolve_left (pow_ne_zero 7 hd)
  have hflt := Polynomial.flt_catalan (p := 7) (q := 7) (r := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (7 : K) ≠ 0) (by norm_num : (7 : K) ≠ 0)
    (by norm_num : (7 : K) ≠ 0) hfc hgc hhc hcop ha hb hc hnormalized
  have hfder : derivative f' = 0 := derivative_eq_zero.mpr hflt.1
  have hgder : derivative g' = 0 := derivative_eq_zero.mpr hflt.2.1
  rw [hff', hgg', wronskian_common_factor, Polynomial.wronskian, hfder, hgder]
  ring

theorem W3_zero_of_pair_wronskian_zero {K : Type*} [Field K]
    (f g h : K[X]) (hf : f ≠ 0) (hfg : Polynomial.wronskian f g = 0) :
    W3 f g h = 0 := by
  have hprod : f * W3 f g h = 0 := by
    rw [← nested_wronskian_identity, hfg, wronskian_zero_left]
  exact (mul_eq_zero.mp hprod).resolve_left hf

theorem W3_zero_of_seventh_power_relation {K : Type*} [Field K] [CharZero K]
    (f g h : K[X]) (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (a b c : K) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (heq : C a * f ^ 7 + C b * g ^ 7 + C c * h ^ 7 = 0) : W3 f g h = 0 := by
  by_cases ha : a = 0
  · have hbc : b ≠ 0 ∨ c ≠ 0 := by
      simpa only [ha, ne_eq, not_true_eq_false, false_or] using hn
    rw [ha, C_0, zero_mul, zero_add] at heq
    have hgh := seventh_two_term_wronskian_zero g h hg hh b c hbc heq
    have hz := W3_zero_of_pair_wronskian_zero g h f hg hgh
    rwa [← wronskian_cycle g h f] at hz
  by_cases hb : b = 0
  · rw [hb, C_0, zero_mul, add_zero] at heq
    have hfh := seventh_two_term_wronskian_zero f h hf hh a c (Or.inl ha) heq
    have hz := W3_zero_of_pair_wronskian_zero f h g hf hfh
    unfold W3 detThree at hz ⊢
    linear_combination -hz
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, add_zero] at heq
    exact W3_zero_of_pair_wronskian_zero f g h hf
      (seventh_two_term_wronskian_zero f g hf hg a b (Or.inl ha) heq)
  exact W3_zero_of_pair_wronskian_zero f g h hf
    (weighted_seventh_relation_wronskian_zero f g h hf hg hh a b c ha hb hc heq)

theorem seventh_W3_ne_zero_of_linearIndependent {K : Type*} [Field K] [CharZero K]
    (f g h : K[X]) (hli : LinearIndependent K ![f, g, h]) :
    W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0 := by
  intro hw
  have hf : f ≠ 0 := by simpa using hli.ne_zero 0
  have hg : g ≠ 0 := by simpa using hli.ne_zero 1
  have hh : h ≠ 0 := by simpa using hli.ne_zero 2
  obtain ⟨a, b, c, hn, heq⟩ := W3_zero_relation (f ^ 7) (g ^ 7) (h ^ 7)
    (pow_ne_zero 7 hf) hw
  exact (W3_ne_zero_of_linearIndependent f g h hli)
    (W3_zero_of_seventh_power_relation f g h hf hg hh a b c hn heq)

end Wave9Wall2

namespace Wave9Wall2
open MvPolynomial

abbrev Binary (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

def binaryW3 {R : Type*} [CommRing R] (f g h : Binary R) : Binary R :=
  detThree (pderiv 0 (pderiv 0 f)) (pderiv 0 (pderiv 0 g))
    (pderiv 0 (pderiv 0 h))
    (pderiv 0 (pderiv 1 f)) (pderiv 0 (pderiv 1 g))
    (pderiv 0 (pderiv 1 h))
    (pderiv 1 (pderiv 1 f)) (pderiv 1 (pderiv 1 g))
    (pderiv 1 (pderiv 1 h))

def binaryReducedW3 {R : Type*} [CommRing R] (f g h : Binary R) : Binary R :=
  detThree
    (6 * pderiv 0 f ^ 2 + f * pderiv 0 (pderiv 0 f))
    (6 * pderiv 0 g ^ 2 + g * pderiv 0 (pderiv 0 g))
    (6 * pderiv 0 h ^ 2 + h * pderiv 0 (pderiv 0 h))
    (6 * pderiv 0 f * pderiv 1 f + f * pderiv 0 (pderiv 1 f))
    (6 * pderiv 0 g * pderiv 1 g + g * pderiv 0 (pderiv 1 g))
    (6 * pderiv 0 h * pderiv 1 h + h * pderiv 0 (pderiv 1 h))
    (6 * pderiv 1 f ^ 2 + f * pderiv 1 (pderiv 1 f))
    (6 * pderiv 1 g ^ 2 + g * pderiv 1 (pderiv 1 g))
    (6 * pderiv 1 h ^ 2 + h * pderiv 1 (pderiv 1 h))

theorem binary_seventh_powers {R : Type*} [CommRing R]
    (f g h : Binary R) :
    binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) =
      343 * (f * g * h) ^ 5 * binaryReducedW3 f g h := by
  simp only [binaryW3, binaryReducedW3, detThree, pderiv_pow, pderiv_mul,
    Derivation.map_natCast, zero_mul, zero_add]
  norm_num
  ring

theorem binary_triple_factor {R : Type*} [CommRing R]
    (f g h : Binary R) :
    (f * g * h) ^ 5 ∣ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  refine ⟨343 * binaryReducedW3 f g h, ?_⟩
  rw [binary_seventh_powers]
  ring

theorem binary_four_term_relation {R : Type*} [CommRing R]
    (f g h k : Binary R) (hrel : f + g + h + k = 0) :
    binaryW3 f g h = -binaryW3 f g k := by
  have hk : k = -(f + g + h) := by linear_combination hrel
  rw [hk]
  simp only [binaryW3, detThree, map_neg, map_add]
  ring

theorem binary_fourth_factor {R : Type*} [CommRing R]
    (f g h k : Binary R) (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0) :
    k ^ 5 ∣ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  rw [binary_four_term_relation _ _ _ _ hrel]
  apply dvd_neg.mpr
  exact (show k ^ 5 ∣ (f * g * k) ^ 5 by
    rw [mul_pow]
    exact dvd_mul_left _ _).trans (binary_triple_factor f g k)

private theorem detThree_homogeneous {R : Type*} [CommRing R]
    {a b c d e f g h i : Binary R} {n : ℕ}
    (ha : a.IsHomogeneous n) (hb : b.IsHomogeneous n) (hc : c.IsHomogeneous n)
    (hd : d.IsHomogeneous n) (he : e.IsHomogeneous n) (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (hh : h.IsHomogeneous n) (hi : i.IsHomogeneous n) :
    (detThree a b c d e f g h i).IsHomogeneous (3 * n) := by
  have hdet := ((ha.mul ((he.mul hi).sub (hf.mul hh))).sub
    (hb.mul ((hd.mul hi).sub (hf.mul hg)))).add
    (hc.mul ((hd.mul hh).sub (he.mul hg)))
  simpa only [detThree, show n + (n + n) = 3 * n by omega] using hdet

theorem binaryW3_homogeneous {R : Type*} [CommRing R]
    {f g h : Binary R} {D : ℕ} (hD : 2 ≤ D)
    (hf : f.IsHomogeneous D) (hg : g.IsHomogeneous D) (hh : h.IsHomogeneous D) :
    (binaryW3 f g h).IsHomogeneous (3 * D - 6) := by
  have he := detThree_homogeneous
    ((hf.pderiv (i := 0)).pderiv (i := 0))
    ((hg.pderiv (i := 0)).pderiv (i := 0))
    ((hh.pderiv (i := 0)).pderiv (i := 0))
    ((hf.pderiv (i := 1)).pderiv (i := 0))
    ((hg.pderiv (i := 1)).pderiv (i := 0))
    ((hh.pderiv (i := 1)).pderiv (i := 0))
    ((hf.pderiv (i := 1)).pderiv (i := 1))
    ((hg.pderiv (i := 1)).pderiv (i := 1))
    ((hh.pderiv (i := 1)).pderiv (i := 1))
  change (binaryW3 f g h).IsHomogeneous (3 * (D - 1 - 1)) at he
  convert he using 1
  omega

theorem binary_seventh_totalDegree {K : Type*} [Field K]
    {f g h : Binary K} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hh : h.IsHomogeneous d)
    (hW : binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0) :
    (binaryW3 (f ^ 7) (g ^ 7) (h ^ 7)).totalDegree = 21 * d - 6 := by
  have he := binaryW3_homogeneous (by omega : 2 ≤ d * 7)
    (hf.pow 7) (hg.pow 7) (hh.pow 7)
  have he' := he.totalDegree hW
  convert he' using 1
  omega

theorem binary_product_totalDegree {K : Type*} [Field K]
    {f g h k : Binary K} {d : ℕ}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hh : h.IsHomogeneous d) (hk : k.IsHomogeneous d)
    (hp : f * g * h * k ≠ 0) :
    ((f * g * h * k) ^ 5).totalDegree = 20 * d := by
  have he := (((hf.mul hg).mul hh).mul hk).pow 5
  have he' := he.totalDegree (pow_ne_zero 5 hp)
  convert he' using 1
  omega

theorem binary_degree_obstruction {K : Type*} [Field K]
    {f g h k : Binary K} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hh : h.IsHomogeneous d) (hk : k.IsHomogeneous d)
    (hp : f * g * h * k ≠ 0)
    (hW : binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0)
    (hdiv : (f * g * h * k) ^ 5 ∣ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7)) :
    6 ≤ d := by
  have hle := totalDegree_le_of_dvd_of_isDomain hdiv hW
  rw [binary_seventh_totalDegree hd hf hg hh hW,
    binary_product_totalDegree hf hg hh hk hp] at hle
  omega

theorem binary_sextic_constant_quotient {K : Type*} [Field K]
    {f g h k : Binary K}
    (hf : f.IsHomogeneous 6) (hg : g.IsHomogeneous 6)
    (hh : h.IsHomogeneous 6) (hk : k.IsHomogeneous 6)
    (hp : f * g * h * k ≠ 0)
    (hW : binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0)
    (hdiv : (f * g * h * k) ^ 5 ∣ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7)) :
    ∃ c : K, c ≠ 0 ∧ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) =
      C c * (f * g * h * k) ^ 5 := by
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by intro h0; simp only [h0, mul_zero] at hq; exact hW hq
  have hdegW := binary_seventh_totalDegree (by norm_num : 1 ≤ 6) hf hg hh hW
  have hdegP := binary_product_totalDegree hf hg hh hk hp
  rw [hq, totalDegree_mul_of_isDomain (pow_ne_zero 5 hp) hq0, hdegP] at hdegW
  have hqdeg : q.totalDegree = 0 := by omega
  have hqC : q = C (q.coeff 0) := (totalDegree_eq_zero_iff_eq_C).mp hqdeg
  refine ⟨q.coeff 0, ?_, ?_⟩
  · intro hc
    apply hq0
    rw [hqC, hc, map_zero]
  · calc
      _ = (f * g * h * k) ^ 5 * q := hq
      _ = (f * g * h * k) ^ 5 * C (q.coeff 0) := congrArg _ hqC
      _ = _ := mul_comm _ _

theorem binary_global_product_factor {K : Type*} [Field K]
    (f g h k : Binary K) (hp : f * g * h * k ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : ∀ p : Binary K, Prime p → ¬p ∣ f ∨ ¬p ∣ g ∨ ¬p ∣ h ∨ ¬p ∣ k) :
    (f * g * h * k) ^ 5 ∣ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) := by
  apply four_triple_divisors f g h k _ 5 hp hbase
  · have he := binary_four_term_relation (g ^ 7) (h ^ 7) (k ^ 7) (f ^ 7)
      (by linear_combination hrel)
    have hc : binaryW3 (g ^ 7) (h ^ 7) (f ^ 7) =
        binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) := by unfold binaryW3 detThree; ring
    rw [hc] at he
    have hv := binary_triple_factor g h k
    rw [he] at hv
    exact dvd_neg.mp hv
  · have he := binary_four_term_relation (f ^ 7) (h ^ 7) (k ^ 7) (g ^ 7)
      (by linear_combination hrel)
    have hc : -binaryW3 (f ^ 7) (h ^ 7) (g ^ 7) =
        binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) := by unfold binaryW3 detThree; ring
    rw [hc] at he
    simpa only [he] using binary_triple_factor f h k
  · have he := binary_four_term_relation (f ^ 7) (g ^ 7) (k ^ 7) (h ^ 7)
      (by linear_combination hrel)
    have hv := binary_triple_factor f g k
    rw [he] at hv
    exact dvd_neg.mp hv
  · exact binary_triple_factor f g h

theorem binary_quintic_global_obstruction {K : Type*} [Field K]
    {f g h k : Binary K}
    (hf : f.IsHomogeneous 5) (hg : g.IsHomogeneous 5)
    (hh : h.IsHomogeneous 5) (hk : k.IsHomogeneous 5)
    (hp : f * g * h * k ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : ∀ p : Binary K, Prime p → ¬p ∣ f ∨ ¬p ∣ g ∨ ¬p ∣ h ∨ ¬p ∣ k) :
    binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) = 0 := by
  by_contra hW
  have := binary_degree_obstruction (by norm_num : 1 ≤ 5) hf hg hh hk hp hW
    (binary_global_product_factor f g h k hp hrel hbase)
  omega

theorem binary_sextic_global_constant_quotient {K : Type*} [Field K]
    {f g h k : Binary K}
    (hf : f.IsHomogeneous 6) (hg : g.IsHomogeneous 6)
    (hh : h.IsHomogeneous 6) (hk : k.IsHomogeneous 6)
    (hp : f * g * h * k ≠ 0)
    (hW : binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : ∀ p : Binary K, Prime p → ¬p ∣ f ∨ ¬p ∣ g ∨ ¬p ∣ h ∨ ¬p ∣ k) :
    ∃ c : K, c ≠ 0 ∧ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) =
      C c * (f * g * h * k) ^ 5 :=
  binary_sextic_constant_quotient hf hg hh hk hp hW
    (binary_global_product_factor f g h k hp hrel hbase)

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

def binaryDehom {R : Type*} [CommRing R] : Binary R →ₐ[R] R[X] :=
  MvPolynomial.aeval ![Polynomial.X, 1]

theorem binaryDehom_pderiv_zero {R : Type*} [CommRing R] (f : Binary R) :
    binaryDehom (MvPolynomial.pderiv 0 f) = Polynomial.derivative (binaryDehom f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [binaryDehom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;>
      simp [binaryDehom, Polynomial.derivative_mul] at hp ⊢ <;>
      simp [hp, add_comm, mul_comm]

theorem binaryDehom_pderiv_one {R : Type*} [CommRing R]
    {f : Binary R} {D : ℕ} (hf : f.IsHomogeneous D) :
    binaryDehom (MvPolynomial.pderiv 1 f) =
      (D : R[X]) * binaryDehom f - Polynomial.X * Polynomial.derivative (binaryDehom f) := by
  have he : Polynomial.X * binaryDehom (MvPolynomial.pderiv 0 f) +
      binaryDehom (MvPolynomial.pderiv 1 f) = (D : R[X]) * binaryDehom f := by
    simpa [binaryDehom, Fin.sum_univ_two, nsmul_eq_mul] using
      congrArg (fun p : Binary R => binaryDehom p) hf.sum_X_mul_pderiv
  rw [← binaryDehom_pderiv_zero f]
  linear_combination he

theorem binaryDehom_rehomogenize {R : Type*} [CommRing R]
    {f : Binary R} {D : ℕ} (hf : f.IsHomogeneous D) :
    (binaryDehom f).homogenize D = f :=
  Polynomial.homogenize_eq_of_isHomogeneous hf rfl

theorem binaryDehom_linearIndependent {K : Type*} [Field K]
    {ι : Type*} {f : ι → Binary K} {D : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous D) (hlin : LinearIndependent K f) :
    LinearIndependent K (fun i => binaryDehom (f i)) := by
  apply LinearIndependent.of_comp (Polynomial.homogenizeLM D)
  have he : (Polynomial.homogenizeLM D) ∘ (fun i => binaryDehom (f i)) = f := by
    funext i
    exact binaryDehom_rehomogenize (hf i)
  rw [he]
  exact hlin

theorem binaryDehom_pderiv_zero_one {R : Type*} [CommRing R]
    {f : Binary R} {D : ℕ} (hf : f.IsHomogeneous D) :
    binaryDehom (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)) =
      ((D : R[X]) - 1) * derivative (binaryDehom f) -
        X * derivative (derivative (binaryDehom f)) := by
  rw [binaryDehom_pderiv_zero, binaryDehom_pderiv_one hf]
  simp only [derivative_sub, derivative_mul, derivative_X, derivative_natCast,
    zero_mul, zero_add, one_mul]
  ring

theorem binaryDehom_pderiv_one_one {R : Type*} [CommRing R]
    {f : Binary R} {D : ℕ} (hD : 1 ≤ D) (hf : f.IsHomogeneous D) :
    binaryDehom (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f)) =
      (D : R[X]) * ((D : R[X]) - 1) * binaryDehom f -
        2 * ((D : R[X]) - 1) * X * derivative (binaryDehom f) +
        X ^ 2 * derivative (derivative (binaryDehom f)) := by
  rw [binaryDehom_pderiv_one (hf.pderiv (i := 1)),
    Nat.cast_sub hD, Nat.cast_one, binaryDehom_pderiv_one hf]
  simp only [derivative_sub, derivative_mul, derivative_X, derivative_natCast,
    zero_mul, zero_add, one_mul]
  ring

theorem binaryDehom_wronskian {R : Type*} [CommRing R]
    {f g h : Binary R} {D : ℕ} (hD : 1 ≤ D)
    (hf : f.IsHomogeneous D) (hg : g.IsHomogeneous D) (hh : h.IsHomogeneous D) :
    binaryDehom (binaryW3 f g h) =
      -(D : R[X]) * ((D : R[X]) - 1) ^ 2 *
        W3 (binaryDehom f) (binaryDehom g) (binaryDehom h) := by
  simp only [binaryW3, detThree, map_add, map_sub, map_mul]
  rw [binaryDehom_pderiv_zero_one hf, binaryDehom_pderiv_zero_one hg,
    binaryDehom_pderiv_zero_one hh,
    binaryDehom_pderiv_one_one hD hf, binaryDehom_pderiv_one_one hD hg,
    binaryDehom_pderiv_one_one hD hh]
  simp only [binaryDehom_pderiv_zero, W3, detThree]
  ring

theorem binaryW3_ne_zero_of_affine {K : Type*} [Field K] [CharZero K]
    {f g h : Binary K} {D : ℕ} (hD : 2 ≤ D)
    (hf : f.IsHomogeneous D) (hg : g.IsHomogeneous D) (hh : h.IsHomogeneous D)
    (hW : W3 (binaryDehom f) (binaryDehom g) (binaryDehom h) ≠ 0) :
    binaryW3 f g h ≠ 0 := by
  intro hz
  have he := binaryDehom_wronskian (by omega : 1 ≤ D) hf hg hh
  rw [hz, map_zero] at he
  have hD0 : (D : K[X]) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hD1 : (D : K[X]) - 1 ≠ 0 := by
    intro hc
    have hc' : (D : K[X]) = (1 : ℕ) := by linear_combination hc
    have : D = 1 := by exact_mod_cast hc'
    omega
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD0) (pow_ne_zero 2 hD1)) hW) he.symm

theorem binary_seventh_W3_ne_zero_of_linearIndependent {K : Type*} [Field K] [CharZero K]
    {f g h : Binary K} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hh : h.IsHomogeneous d)
    (hlin : LinearIndependent K ![f, g, h]) : binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0 := by
  have hhom : ∀ i : Fin 3, (![f, g, h] i).IsHomogeneous d := by
    intro i
    fin_cases i <;> assumption
  have hli := binaryDehom_linearIndependent hhom hlin
  have he : (fun i => binaryDehom (![f, g, h] i)) =
      ![binaryDehom f, binaryDehom g, binaryDehom h] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hli
  apply binaryW3_ne_zero_of_affine (by omega : 2 ≤ d * 7)
    (hf.pow 7) (hg.pow 7) (hh.pow 7)
  simpa only [map_pow] using seventh_W3_ne_zero_of_linearIndependent
    (binaryDehom f) (binaryDehom g) (binaryDehom h) hli

theorem no_homogeneous_nonplanar_rational_quintic {K : Type*} [Field K] [CharZero K]
    {f g h k : Binary K}
    (hf : f.IsHomogeneous 5) (hg : g.IsHomogeneous 5)
    (hh : h.IsHomogeneous 5) (hk : k.IsHomogeneous 5)
    (hp : f * g * h * k ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : ∀ p : Binary K, Prime p → ¬p ∣ f ∨ ¬p ∣ g ∨ ¬p ∣ h ∨ ¬p ∣ k)
    (hlin : LinearIndependent K ![f, g, h]) : False := by
  exact binary_seventh_W3_ne_zero_of_linearIndependent (by norm_num : 1 ≤ 5)
    hf hg hh hlin (binary_quintic_global_obstruction hf hg hh hk hp hrel hbase)

theorem homogeneous_sextic_constant_quotient_of_linearIndependent
    {K : Type*} [Field K] [CharZero K] {f g h k : Binary K}
    (hf : f.IsHomogeneous 6) (hg : g.IsHomogeneous 6)
    (hh : h.IsHomogeneous 6) (hk : k.IsHomogeneous 6)
    (hp : f * g * h * k ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : ∀ p : Binary K, Prime p → ¬p ∣ f ∨ ¬p ∣ g ∨ ¬p ∣ h ∨ ¬p ∣ k)
    (hlin : LinearIndependent K ![f, g, h]) :
    ∃ c : K, c ≠ 0 ∧ binaryW3 (f ^ 7) (g ^ 7) (h ^ 7) =
      MvPolynomial.C c * (f * g * h * k) ^ 5 := by
  exact binary_sextic_global_constant_quotient hf hg hh hk hp
    (binary_seventh_W3_ne_zero_of_linearIndependent (by norm_num : 1 ≤ 6) hf hg hh hlin)
    hrel hbase

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem affine_sextic_constant_quotient {K : Type*} [Field K]
    (f g h k : K[X])
    (hfd : f.natDegree = 6) (hgd : g.natDegree = 6)
    (hhd : h.natDegree = 6) (hkd : k.natDegree = 6)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : Ideal.span ({f, g, h, k} : Set K[X]) = ⊤)
    (hW : W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ W3 (f ^ 7) (g ^ 7) (h ^ 7) =
      C c * (f * g * h * k) ^ 5 := by
  have hfn : f ≠ 0 := by intro he; simp [he] at hfd
  have hgn : g ≠ 0 := by intro he; simp [he] at hgd
  have hhn : h ≠ 0 := by intro he; simp [he] at hhd
  have hkn : k ≠ 0 := by intro he; simp [he] at hkd
  have hp : (f * g * h * k) ^ 5 ≠ 0 :=
    pow_ne_zero 5 (mul_ne_zero (mul_ne_zero (mul_ne_zero hfn hgn) hhn) hkn)
  have hdegP : ((f * g * h * k) ^ 5).natDegree = 120 := by
    rw [natDegree_pow,
      natDegree_mul (mul_ne_zero (mul_ne_zero hfn hgn) hhn) hkn,
      natDegree_mul (mul_ne_zero hfn hgn) hhn,
      natDegree_mul hfn hgn, hfd, hgd, hhd, hkd]
  have hbound := W3_natDegree_bound (f ^ 7) (g ^ 7) (h ^ 7) 42
    (by norm_num) (by simp [natDegree_pow, hfd])
    (by simp [natDegree_pow, hgd]) (by simp [natDegree_pow, hhd]) hW
  obtain ⟨q, hq⟩ := wronskian_global_product_factor f g h k hrel hbase
  have hq0 : q ≠ 0 := by intro hz; rw [hz, mul_zero] at hq; exact hW hq
  rw [hq, natDegree_mul hp hq0, hdegP] at hbound
  have hqdeg : q.natDegree = 0 := by omega
  have hqC := eq_C_of_natDegree_eq_zero hqdeg
  refine ⟨q.coeff 0, ?_, ?_⟩
  · intro hc
    apply hq0
    rw [hqC, hc, C_0]
  · calc
      _ = (f * g * h * k) ^ 5 * q := hq
      _ = (f * g * h * k) ^ 5 * C (q.coeff 0) := congrArg _ hqC
      _ = _ := mul_comm _ _

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem rootMultiplicity_power_nonzero {K : Type*} [Field K]
    (f : K[X]) (a : K) (n : ℕ) (hf : f ≠ 0) :
    rootMultiplicity a (f ^ n) = n * rootMultiplicity a f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih]
    ring

theorem constant_quotient_rootMultiplicity {K : Type*} [Field K]
    (f g h k : K[X]) (a c : K) (hc : c ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5) :
    rootMultiplicity a (W3 (f ^ 7) (g ^ 7) (h ^ 7)) =
      5 * (rootMultiplicity a f + rootMultiplicity a g +
        rootMultiplicity a h + rootMultiplicity a k) := by
  have hp : f * g * h * k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hf hg) hh) hk
  rw [hquot, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hp)),
    rootMultiplicity_C, rootMultiplicity_power_nonzero _ _ _ hp,
    rootMultiplicity_mul hp,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf hg) hh),
    rootMultiplicity_mul (mul_ne_zero hf hg)]
  omega

theorem constant_quotient_no_common_first_two {K : Type*} [Field K]
    (f g h k : K[X]) (a c : K) (hc : c ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hah : eval a h ≠ 0) (hak : eval a k ≠ 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5) :
    ¬(eval a f = 0 ∧ eval a g = 0) := by
  rintro ⟨haf, hag⟩
  have hm : 1 ≤ rootMultiplicity a f := (rootMultiplicity_pos hf).mpr haf
  have hn : 1 ≤ rootMultiplicity a g := (rootMultiplicity_pos hg).mpr hag
  have hW : W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0 := by
    rw [hquot]
    exact mul_ne_zero (C_ne_zero.mpr hc)
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hg) hh) hk))
  have hd := seventh_power_common_root_excess_two f g h (X - C a)
    (rootMultiplicity a f) (rootMultiplicity a g) hm hn
    (pow_rootMultiplicity_dvd f a) (pow_rootMultiplicity_dvd g a)
  have hl := (le_rootMultiplicity_iff hW).mpr hd
  have he := constant_quotient_rootMultiplicity f g h k a c hc hf hg hh hk hquot
  have hmh : rootMultiplicity a h = 0 := rootMultiplicity_eq_zero hah
  have hmk : rootMultiplicity a k = 0 := rootMultiplicity_eq_zero hak
  omega

theorem constant_quotient_first_root_simple {K : Type*} [Field K]
    (f g h k : K[X]) (a c : K) (hc : c ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hag : eval a g ≠ 0) (hah : eval a h ≠ 0) (hak : eval a k ≠ 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5) :
    rootMultiplicity a f ≤ 1 := by
  have hW : W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0 := by
    rw [hquot]
    exact mul_ne_zero (C_ne_zero.mpr hc)
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hg) hh) hk))
  have hd := seventh_power_multiple_root_order f g h (X - C a)
    (rootMultiplicity a f) (pow_rootMultiplicity_dvd f a)
  have hl := (le_rootMultiplicity_iff hW).mpr hd
  have he := constant_quotient_rootMultiplicity f g h k a c hc hf hg hh hk hquot
  have hmg : rootMultiplicity a g = 0 := rootMultiplicity_eq_zero hag
  have hmh : rootMultiplicity a h = 0 := rootMultiplicity_eq_zero hah
  have hmk : rootMultiplicity a k = 0 := rootMultiplicity_eq_zero hak
  omega

theorem fermat_pair_root_other_coordinates_nonzero {K : Type*} [Field K]
    (f g h k : K[X]) (a : K)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : eval a f ≠ 0 ∨ eval a g ≠ 0 ∨ eval a h ≠ 0 ∨ eval a k ≠ 0)
    (haf : eval a f = 0) (hag : eval a g = 0) :
    eval a h ≠ 0 ∧ eval a k ≠ 0 := by
  have hv := congrArg (Polynomial.eval a) hrel
  simp only [eval_add, eval_pow, eval_zero, haf, hag, zero_pow (by decide : 7 ≠ 0),
    zero_add] at hv
  constructor
  · intro hh
    have hk : eval a k = 0 := eq_zero_of_pow_eq_zero (n := 7) (by
      simpa only [hh, zero_pow (by decide : 7 ≠ 0), zero_add] using hv)
    rcases hbase with h0 | h1 | h2 | h3 <;> contradiction
  · intro hk
    have hh : eval a h = 0 := eq_zero_of_pow_eq_zero (n := 7) (by
      simpa only [hk, zero_pow (by decide : 7 ≠ 0), add_zero] using hv)
    rcases hbase with h0 | h1 | h2 | h3 <;> contradiction

theorem constant_quotient_basepoint_free_pair_exclusion {K : Type*} [Field K]
    (f g h k : K[X]) (a c : K) (hc : c ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : eval a f ≠ 0 ∨ eval a g ≠ 0 ∨ eval a h ≠ 0 ∨ eval a k ≠ 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5) :
    ¬(eval a f = 0 ∧ eval a g = 0) := by
  rintro ⟨haf, hag⟩
  have hhk := fermat_pair_root_other_coordinates_nonzero f g h k a hrel hbase haf hag
  exact constant_quotient_no_common_first_two f g h k a c hc hf hg hh hk
    hhk.1 hhk.2 hquot ⟨haf, hag⟩

theorem wronskian_swap_last {R : Type*} [CommRing R]
    (f g h : R[X]) : W3 f h g = -W3 f g h := by
  unfold W3 detThree
  ring

theorem constant_quotient_first_root_rigid {K : Type*} [Field K]
    (f g h k : K[X]) (a c : K) (hc : c ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : eval a f ≠ 0 ∨ eval a g ≠ 0 ∨ eval a h ≠ 0 ∨ eval a k ≠ 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5)
    (haf : eval a f = 0) :
    eval a g ≠ 0 ∧ eval a h ≠ 0 ∧ eval a k ≠ 0 ∧ rootMultiplicity a f = 1 := by
  have hqfh : W3 (f ^ 7) (h ^ 7) (g ^ 7) = C (-c) * (f * h * g * k) ^ 5 := by
    rw [wronskian_swap_last, hquot, map_neg]
    ring
  have hqfk : W3 (f ^ 7) (k ^ 7) (g ^ 7) = C c * (f * k * g * h) ^ 5 := by
    rw [wronskian_swap_last,
      wronskian_four_term_relation (f ^ 7) (g ^ 7) (k ^ 7) (h ^ 7)
        (by linear_combination hrel), neg_neg, hquot]
    ring
  have hag : eval a g ≠ 0 := fun hag =>
    constant_quotient_basepoint_free_pair_exclusion f g h k a c hc hf hg hh hk
      hrel hbase hquot ⟨haf, hag⟩
  have hah : eval a h ≠ 0 := fun hah =>
    constant_quotient_basepoint_free_pair_exclusion f h g k a (-c) (neg_ne_zero.mpr hc)
      hf hh hg hk (by linear_combination hrel) (by aesop) hqfh ⟨haf, hah⟩
  have hak : eval a k ≠ 0 := fun hak =>
    constant_quotient_basepoint_free_pair_exclusion f k g h a c hc hf hk hg hh
      (by linear_combination hrel) (by aesop) hqfk ⟨haf, hak⟩
  refine ⟨hag, hah, hak, ?_⟩
  have hm := constant_quotient_first_root_simple f g h k a c hc hf hg hh hk
    hag hah hak hquot
  have hp : 0 < rootMultiplicity a f := (rootMultiplicity_pos hf).mpr haf
  omega

theorem constant_quotient_product_roots_simple {K : Type*} [Field K]
    (f g h k : K[X]) (a c : K) (hc : c ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : eval a f ≠ 0 ∨ eval a g ≠ 0 ∨ eval a h ≠ 0 ∨ eval a k ≠ 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5) :
    rootMultiplicity a (f * g * h * k) ≤ 1 := by
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hg) hh) hk),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf hg) hh),
    rootMultiplicity_mul (mul_ne_zero hf hg)]
  by_cases haf : eval a f = 0
  · obtain ⟨hag, hah, hak, hm⟩ :=
      constant_quotient_first_root_rigid f g h k a c hc hf hg hh hk hrel hbase hquot haf
    simp only [hm, rootMultiplicity_eq_zero hag, rootMultiplicity_eq_zero hah,
      rootMultiplicity_eq_zero hak, add_zero, le_refl]
  have hmf : rootMultiplicity a f = 0 := rootMultiplicity_eq_zero haf
  by_cases hag : eval a g = 0
  · have hq : W3 (g ^ 7) (f ^ 7) (h ^ 7) = C (-c) * (g * f * h * k) ^ 5 := by
      rw [wronskian_swap_first, hquot, map_neg]
      ring
    obtain ⟨haf', hah, hak, hm⟩ :=
      constant_quotient_first_root_rigid g f h k a (-c) (neg_ne_zero.mpr hc)
        hg hf hh hk (by linear_combination hrel) (by aesop) hq hag
    simp only [hmf, hm, rootMultiplicity_eq_zero hah, rootMultiplicity_eq_zero hak,
      add_zero, zero_add, le_refl]
  have hmg : rootMultiplicity a g = 0 := rootMultiplicity_eq_zero hag
  by_cases hah : eval a h = 0
  · have hq : W3 (h ^ 7) (f ^ 7) (g ^ 7) = C c * (h * f * g * k) ^ 5 := by
      rw [wronskian_cycle, hquot]
      ring
    obtain ⟨haf', hag', hak, hm⟩ :=
      constant_quotient_first_root_rigid h f g k a c hc hh hf hg hk
        (by linear_combination hrel) (by aesop) hq hah
    simp only [hmf, hmg, hm, rootMultiplicity_eq_zero hak, add_zero, zero_add, le_refl]
  have hmh : rootMultiplicity a h = 0 := rootMultiplicity_eq_zero hah
  by_cases hak : eval a k = 0
  · have hq : W3 (k ^ 7) (f ^ 7) (g ^ 7) = C (-c) * (k * f * g * h) ^ 5 := by
      rw [wronskian_cycle,
        wronskian_four_term_relation (f ^ 7) (g ^ 7) (k ^ 7) (h ^ 7)
          (by linear_combination hrel), hquot, map_neg]
      ring
    obtain ⟨haf', hag', hah', hm⟩ :=
      constant_quotient_first_root_rigid k f g h a (-c) (neg_ne_zero.mpr hc)
        hk hf hg hh (by linear_combination hrel) (by aesop) hq hak
    simp only [hmf, hmg, hmh, hm, zero_add, le_refl]
  simp only [hmf, hmg, hmh, rootMultiplicity_eq_zero hak, zero_add, Nat.zero_le]

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem span_top_eval_nonvanishing {K : Type*} [Field K]
    (f g h k : K[X]) (a : K)
    (hbase : Ideal.span ({f, g, h, k} : Set K[X]) = ⊤) :
    eval a f ≠ 0 ∨ eval a g ≠ 0 ∨ eval a h ≠ 0 ∨ eval a k ≠ 0 := by
  by_contra hnot
  simp only [not_or, not_not] at hnot
  have hle : Ideal.span ({f, g, h, k} : Set K[X]) ≤
      RingHom.ker (Polynomial.evalRingHom a) := by
    apply Ideal.span_le.mpr
    intro p hp
    change eval a p = 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hnot.1
    · exact hnot.2.1
    · exact hnot.2.2.1
    · exact hnot.2.2.2
  have h1 : (1 : K[X]) ∈ RingHom.ker (Polynomial.evalRingHom a) :=
    hle (by rw [hbase]; trivial)
  have hz : (1 : K) = 0 := by
    change Polynomial.eval a (1 : K[X]) = 0 at h1
    rw [Polynomial.eval_one] at h1
    exact h1
  exact one_ne_zero hz

theorem affine_sextic_product_roots_simple {K : Type*} [Field K]
    (f g h k : K[X])
    (hfd : f.natDegree = 6) (hgd : g.natDegree = 6)
    (hhd : h.natDegree = 6) (hkd : k.natDegree = 6)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : Ideal.span ({f, g, h, k} : Set K[X]) = ⊤)
    (hW : W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0) :
    ∀ a : K, rootMultiplicity a (f * g * h * k) ≤ 1 := by
  obtain ⟨c, hc, hquot⟩ := affine_sextic_constant_quotient f g h k
    hfd hgd hhd hkd hrel hbase hW
  have hf : f ≠ 0 := by intro hz; simp [hz] at hfd
  have hg : g ≠ 0 := by intro hz; simp [hz] at hgd
  have hh : h ≠ 0 := by intro hz; simp [hz] at hhd
  have hk : k ≠ 0 := by intro hz; simp [hz] at hkd
  intro a
  exact constant_quotient_product_roots_simple f g h k a c hc hf hg hh hk hrel
    (span_top_eval_nonvanishing f g h k a hbase) hquot

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem affine_sextic_product_separable_of_splits {K : Type*} [Field K]
    (f g h k : K[X])
    (hfd : f.natDegree = 6) (hgd : g.natDegree = 6)
    (hhd : h.natDegree = 6) (hkd : k.natDegree = 6)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : Ideal.span ({f, g, h, k} : Set K[X]) = ⊤)
    (hW : W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0)
    (hsplit : (f * g * h * k).Splits) :
    (f * g * h * k).Separable := by
  classical
  have hf : f ≠ 0 := by intro hz; simp [hz] at hfd
  have hg : g ≠ 0 := by intro hz; simp [hz] at hgd
  have hh : h ≠ 0 := by intro hz; simp [hz] at hhd
  have hk : k ≠ 0 := by intro hz; simp [hz] at hkd
  apply (nodup_roots_iff_of_splits
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hg) hh) hk) hsplit).mp
  apply Multiset.nodup_iff_count_le_one.mpr
  intro a
  rw [count_roots]
  exact affine_sextic_product_roots_simple f g h k hfd hgd hhd hkd hrel hbase hW a

theorem affine_sextic_product_separable {K : Type*} [Field K] [IsAlgClosed K]
    (f g h k : K[X])
    (hfd : f.natDegree = 6) (hgd : g.natDegree = 6)
    (hhd : h.natDegree = 6) (hkd : k.natDegree = 6)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : Ideal.span ({f, g, h, k} : Set K[X]) = ⊤)
    (hW : W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0) :
    (f * g * h * k).Separable :=
  affine_sextic_product_separable_of_splits f g h k hfd hgd hhd hkd hrel hbase hW
    (IsAlgClosed.splits _)

theorem affine_sextic_product_squarefree {K : Type*} [Field K] [IsAlgClosed K]
    (f g h k : K[X])
    (hfd : f.natDegree = 6) (hgd : g.natDegree = 6)
    (hhd : h.natDegree = 6) (hkd : k.natDegree = 6)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : Ideal.span ({f, g, h, k} : Set K[X]) = ⊤)
    (hW : W3 (f ^ 7) (g ^ 7) (h ^ 7) ≠ 0) :
    Squarefree (f * g * h * k) :=
  (affine_sextic_product_separable f g h k hfd hgd hhd hkd hrel hbase hW).squarefree

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

theorem seventh_fifth_logarithmic_identity {R : Type*} [CommRing R]
    (q : R[X]) (a b : R) :
    7 * (C a * q ^ 7) * derivative (C b * q ^ 5) =
      5 * (C b * q ^ 5) * derivative (C a * q ^ 7) := by
  simp only [derivative_C_mul, derivative_pow, map_natCast]
  norm_num
  ring

theorem logarithmic_filter_power_relation {K : Type*} [Field K] [CharZero K]
    (S T : K[X]) (hS : S ≠ 0) (hT : T ≠ 0)
    (hlog : 7 * S * derivative T = 5 * T * derivative S) :
    ∃ c : K, c ≠ 0 ∧ T ^ 7 = C c * S ^ 5 := by
  have hw : Polynomial.wronskian (S ^ 5) (T ^ 7) = 0 := by
    have he : Polynomial.wronskian (S ^ 5) (T ^ 7) =
        S ^ 4 * T ^ 6 * (7 * S * derivative T - 5 * T * derivative S) := by
      simp only [Polynomial.wronskian, derivative_pow, map_natCast]
      norm_num
      ring
    rw [he, hlog, sub_self, mul_zero]
  obtain ⟨c, hc⟩ := wronskian_zero_proportional (S ^ 5) (T ^ 7) (pow_ne_zero 5 hS) hw
  refine ⟨c, ?_, hc⟩
  intro hz
  apply pow_ne_zero 7 hT
  simpa only [hz, C_0, zero_mul] using hc

theorem constant_quotient_reduced_identity {K : Type*} [Field K] [CharZero K]
    (f g h k : K[X]) (c : K) (hprod : f * g * h ≠ 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5) :
    reducedW3 f g h = C (c / 49) * k ^ 5 := by
  have hp := pow_ne_zero 5 hprod
  have he : (f * g * h) ^ 5 * (49 * reducedW3 f g h) =
      (f * g * h) ^ 5 * (C c * k ^ 5) := by
    calc
      _ = W3 (f ^ 7) (g ^ 7) (h ^ 7) := by rw [wronskian_seventh_powers]; ring
      _ = _ := by rw [hquot, mul_pow]; ring
  have hred : 49 * reducedW3 f g h = C c * k ^ 5 := mul_left_cancel₀ hp he
  have hc : (49 : K[X]) * C (c / 49) = C c := by
    change C (49 : K) * C (c / 49) = C c
    rw [← C_mul]
    congr 1
    field_simp
  apply mul_left_cancel₀ (by norm_num : (49 : K[X]) ≠ 0)
  rw [hred, ← mul_assoc, hc]

theorem constant_quotient_differential_filter {K : Type*} [Field K] [CharZero K]
    (f g h k : K[X]) (c : K) (hprod : f * g * h ≠ 0)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hquot : W3 (f ^ 7) (g ^ 7) (h ^ 7) = C c * (f * g * h * k) ^ 5) :
    7 * (f ^ 7 + g ^ 7 + h ^ 7) * derivative (reducedW3 f g h) =
      5 * reducedW3 f g h * derivative (f ^ 7 + g ^ 7 + h ^ 7) := by
  have hs : f ^ 7 + g ^ 7 + h ^ 7 = C (-1) * k ^ 7 := by
    simp only [map_neg, map_one, neg_mul, one_mul]
    linear_combination hrel
  rw [hs, constant_quotient_reduced_identity f g h k c hprod hquot]
  exact seventh_fifth_logarithmic_identity k (-1) (c / 49)

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def charThirteenForms : Fin 4 → (ZMod 13)[X] :=
  ![X ^ 2, (2 * X + 1) ^ 2, (3 * X + 10) ^ 2, (5 * X + 4) ^ 2]

theorem charThirteen_linear_fourteenth (a b : ZMod 13) :
    ((C a * X + C b) ^ 2) ^ 7 =
      (C a * X ^ 13 + C b) * (C a * X + C b) := by
  calc
    _ = (C a * X + C b) ^ 13 * (C a * X + C b) := by ring
    _ = _ := by
      rw [add_pow_char, mul_pow]
      simp only [← map_pow, ZMod.pow_card]

theorem charThirteen_seventh_sum :
    ∑ i : Fin 4, charThirteenForms i ^ 7 = 0 := by
  have hf (a b : ZMod 13) := charThirteen_linear_fourteenth a b
  have h0 : (X ^ 2 : (ZMod 13)[X]) ^ 7 = X ^ 14 := by ring
  have h1 := hf 2 1
  have h2 := hf 3 10
  have h3 := hf 5 4
  norm_num only [map_ofNat, map_one] at h1 h2 h3
  simp [Fin.sum_univ_four, charThirteenForms, h0, h1, h2, h3]
  have h13 : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  calc
    _ = 13 * (3 * X ^ 14 + 4 * X ^ 13 + 4 * X + 9) := by ring
    _ = 0 := by rw [h13, zero_mul]

theorem charThirteen_no_pair_cancellation (i j : Fin 4) (hij : i ≠ j) :
    charThirteenForms i ^ 7 + charThirteenForms j ^ 7 ≠ 0 := by
  intro h
  have hv := congrArg (Polynomial.eval 0) h
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [charThirteenForms] at hv
  all_goals exact absurd hv (by decide)

theorem charThirteen_wronskian_zero :
    W3 (charThirteenForms 0 ^ 7) (charThirteenForms 1 ^ 7)
      (charThirteenForms 2 ^ 7) = 0 := by
  have hsecond (a b : ZMod 13) :
      derivative (derivative (((C a * X + C b) ^ 2) ^ 7)) = 0 := by
    rw [charThirteen_linear_fourteenth]
    simp only [derivative_mul, derivative_add, derivative_C, derivative_X,
      derivative_pow, map_natCast]
    have h13 : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
    simp [h13]
  have h0 := hsecond 1 0
  have h1 := hsecond 2 1
  have h2 := hsecond 3 10
  norm_num only [map_ofNat, map_one, map_zero, one_mul, add_zero] at h0 h1 h2
  simp [W3, detThree, charThirteenForms, h0, h1, h2]

theorem charThirteen_does_not_divide_42 : ¬13 ∣ 42 := by norm_num

theorem charThirteen_first_two_coprime :
    IsCoprime (charThirteenForms 0) (charThirteenForms 1) := by
  change IsCoprime (X ^ 2 : (ZMod 13)[X]) ((2 * X + 1) ^ 2)
  exact (show IsCoprime (X : (ZMod 13)[X]) (2 * X + 1) from
    ⟨-2, 1, by ring⟩).pow

theorem charThirteen_first_degree : (charThirteenForms 0).natDegree = 2 := by
  simp [charThirteenForms]

end Wave9Wall2

namespace Wave9Wall2
open Polynomial

/-- Every surviving nonplanar sextic has a squarefree product of coordinates. -/
theorem nonplanar_sextic_product_squarefree
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (f g h k : K[X])
    (hfd : f.natDegree = 6) (hgd : g.natDegree = 6)
    (hhd : h.natDegree = 6) (hkd : k.natDegree = 6)
    (hrel : f ^ 7 + g ^ 7 + h ^ 7 + k ^ 7 = 0)
    (hbase : Ideal.span ({f, g, h, k} : Set K[X]) = ⊤)
    (hli : LinearIndependent K ![f, g, h]) : Squarefree (f * g * h * k) :=
  affine_sextic_product_squarefree f g h k hfd hgd hhd hkd hrel hbase
    (seventh_W3_ne_zero_of_linearIndependent f g h hli)

end Wave9Wall2

end

#print axioms Wave9Wall2.heightLe_iff
#print axioms Wave9Wall2.not_offLines_of_height_violation
#print axioms Wave9Wall2.not_statement_of_unbounded_height
#print axioms Wave9Wall2.not_statement_of_height_growth
#print axioms Wave9Wall2.heightRHS_one
#print axioms Wave9Wall2.heightLe_septic_one_iff
#print axioms Wave9Wall2.fermat_line_equation
#print axioms Wave9Wall2.fermat_line_has_cancellation
#print axioms Wave9Wall2.off_line_at_most_one_zero
#print axioms Wave9Wall2.admissible_rational_tuple
#print axioms Wave9Wall2.scaling_preserves_logHeight
#print axioms Wave9Wall2.coordinate_ratio_height_le
#print axioms Wave9Wall2.finite_ratio_image_of_offLines
#print axioms Wave9Wall2.not_statement_of_infinite_ratio_image
#print axioms Wave9Wall2.infinite_polynomial_ratio_image
#print axioms Wave9Wall2.not_statement_of_polynomial_parametrization
#print axioms Wave9Wall2.four_triple_divisors
#print axioms Wave9Wall2.detThree_eq_matrix_det
#print axioms Wave9Wall2.wronskian_seventh_powers
#print axioms Wave9Wall2.wronskian_triple_factor
#print axioms Wave9Wall2.wronskian_swap_first
#print axioms Wave9Wall2.wronskian_cycle
#print axioms Wave9Wall2.wronskian_four_term_relation
#print axioms Wave9Wall2.wronskian_fourth_factor
#print axioms Wave9Wall2.wronskian_global_product_factor
#print axioms Wave9Wall2.wronskian_first_column_order
#print axioms Wave9Wall2.seventh_power_multiple_root_order
#print axioms Wave9Wall2.wronskian_two_column_order
#print axioms Wave9Wall2.seventh_power_common_root_order
#print axioms Wave9Wall2.wronskian_common_factor_identity
#print axioms Wave9Wall2.wronskian_equal_two_column_order
#print axioms Wave9Wall2.seventh_power_equal_common_root_order
#print axioms Wave9Wall2.seventh_power_common_root_excess_two
#print axioms Wave9Wall2.wronskian_common_factor
#print axioms Wave9Wall2.wronskian_zero_proportional
#print axioms Wave9Wall2.nested_wronskian_identity
#print axioms Wave9Wall2.W3_zero_relation
#print axioms Wave9Wall2.W3_ne_zero_of_linearIndependent
#print axioms Wave9Wall2.wronskian_cancelLeads_equal_degree
#print axioms Wave9Wall2.wronskian_natDegree_le_twice_sub_two
#print axioms Wave9Wall2.W3_natDegree_bound_first_max
#print axioms Wave9Wall2.W3_zero_of_natDegree_le_one
#print axioms Wave9Wall2.W3_natDegree_bound
#print axioms Wave9Wall2.seventh_two_Wronskian_factor
#print axioms Wave9Wall2.seventh_two_term_wronskian_zero
#print axioms Wave9Wall2.weighted_seventh_relation_wronskian_zero
#print axioms Wave9Wall2.W3_zero_of_pair_wronskian_zero
#print axioms Wave9Wall2.W3_zero_of_seventh_power_relation
#print axioms Wave9Wall2.seventh_W3_ne_zero_of_linearIndependent
#print axioms Wave9Wall2.binary_seventh_powers
#print axioms Wave9Wall2.binary_triple_factor
#print axioms Wave9Wall2.binary_four_term_relation
#print axioms Wave9Wall2.binary_fourth_factor
#print axioms Wave9Wall2.binaryW3_homogeneous
#print axioms Wave9Wall2.binary_seventh_totalDegree
#print axioms Wave9Wall2.binary_product_totalDegree
#print axioms Wave9Wall2.binary_degree_obstruction
#print axioms Wave9Wall2.binary_sextic_constant_quotient
#print axioms Wave9Wall2.binary_global_product_factor
#print axioms Wave9Wall2.binary_quintic_global_obstruction
#print axioms Wave9Wall2.binary_sextic_global_constant_quotient
#print axioms Wave9Wall2.binaryDehom_pderiv_zero
#print axioms Wave9Wall2.binaryDehom_pderiv_one
#print axioms Wave9Wall2.binaryDehom_rehomogenize
#print axioms Wave9Wall2.binaryDehom_linearIndependent
#print axioms Wave9Wall2.binaryDehom_pderiv_zero_one
#print axioms Wave9Wall2.binaryDehom_pderiv_one_one
#print axioms Wave9Wall2.binaryDehom_wronskian
#print axioms Wave9Wall2.binaryW3_ne_zero_of_affine
#print axioms Wave9Wall2.binary_seventh_W3_ne_zero_of_linearIndependent
#print axioms Wave9Wall2.no_homogeneous_nonplanar_rational_quintic
#print axioms Wave9Wall2.homogeneous_sextic_constant_quotient_of_linearIndependent
#print axioms Wave9Wall2.affine_sextic_constant_quotient
#print axioms Wave9Wall2.rootMultiplicity_power_nonzero
#print axioms Wave9Wall2.constant_quotient_rootMultiplicity
#print axioms Wave9Wall2.constant_quotient_no_common_first_two
#print axioms Wave9Wall2.constant_quotient_first_root_simple
#print axioms Wave9Wall2.fermat_pair_root_other_coordinates_nonzero
#print axioms Wave9Wall2.constant_quotient_basepoint_free_pair_exclusion
#print axioms Wave9Wall2.wronskian_swap_last
#print axioms Wave9Wall2.constant_quotient_first_root_rigid
#print axioms Wave9Wall2.constant_quotient_product_roots_simple
#print axioms Wave9Wall2.span_top_eval_nonvanishing
#print axioms Wave9Wall2.affine_sextic_product_roots_simple
#print axioms Wave9Wall2.affine_sextic_product_separable_of_splits
#print axioms Wave9Wall2.affine_sextic_product_separable
#print axioms Wave9Wall2.affine_sextic_product_squarefree
#print axioms Wave9Wall2.seventh_fifth_logarithmic_identity
#print axioms Wave9Wall2.logarithmic_filter_power_relation
#print axioms Wave9Wall2.constant_quotient_reduced_identity
#print axioms Wave9Wall2.constant_quotient_differential_filter
#print axioms Wave9Wall2.charThirteen_linear_fourteenth
#print axioms Wave9Wall2.charThirteen_seventh_sum
#print axioms Wave9Wall2.charThirteen_no_pair_cancellation
#print axioms Wave9Wall2.charThirteen_wronskian_zero
#print axioms Wave9Wall2.charThirteen_does_not_divide_42
#print axioms Wave9Wall2.charThirteen_first_two_coprime
#print axioms Wave9Wall2.charThirteen_first_degree
#print axioms Wave9Wall2.nonplanar_sextic_product_squarefree
