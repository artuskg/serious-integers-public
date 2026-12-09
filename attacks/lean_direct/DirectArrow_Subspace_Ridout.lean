import EffectiveSubspace
import EffectiveRidout

set_option autoImplicit false

/-
PARTIAL OFFLINE DEVELOPMENT. The locked implication is not declared.
This file has not been compiled. Every bridge premise is explicit.
-/

noncomputable section

namespace W503Helpers

/-- Algebraic use of the denominator lower bound for the finite-place weight. -/
theorem weighted_normalized_error
    (X Y E P q : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hlower : 1 ≤ X * Y * P) (hweighted : E * P * Y ^ 2 ≤ q) :
    E * Y ≤ X * q := by
  have h₁ := mul_le_mul_of_nonneg_left hlower (mul_nonneg hE hY)
  have h₂ := mul_le_mul_of_nonneg_left hweighted hX
  nlinarith [h₁, h₂]

/-- A small weighted error bounds the ratio after using its denominator bound. -/
theorem weighted_ratio_bound
    (α x y P q : ℝ) (hy : 0 < y)
    (hlower : 1 ≤ |x| * y * P)
    (hweighted : |α - x / y| * P * y ^ 2 ≤ q) (hq : q ≤ 1 / 2) :
    |x| ≤ 2 * |α| * y := by
  have herror := weighted_normalized_error |x| y |α - x / y| P q
    (abs_nonneg x) hy.le (abs_nonneg _) hlower hweighted
  have htriangle₀ : |x / y| ≤ |α| + |α - x / y| := by
    calc
      |x / y| = |α + -(α - x / y)| := by congr 1 <;> ring
      _ ≤ |α| + |-(α - x / y)| := abs_add_le _ _
      _ = |α| + |α - x / y| := by rw [abs_neg]
  have htriangle : |x| ≤ (|α| + |α - x / y|) * y := by
    apply (div_le_iff₀ hy).mp
    simpa only [abs_div, abs_of_pos hy] using htriangle₀
  have hhalf := mul_le_mul_of_nonneg_right hq (abs_nonneg x)
  nlinarith [herror, htriangle, hhalf]

theorem weighted_height_bound
    (α x y P q C : ℝ) (hy : 0 < y) (hroot : |α| ≤ C)
    (hlower : 1 ≤ |x| * y * P)
    (hweighted : |α - x / y| * P * y ^ 2 ≤ q) (hq : q ≤ 1 / 2) :
    max |x| y ≤ 2 * (C + 1) * y := by
  have hx := weighted_ratio_bound α x y P q hy hlower hweighted hq
  have hrooty := mul_le_mul_of_nonneg_right hroot hy.le
  have hC : 0 ≤ C := (abs_nonneg α).trans hroot
  have hCy : 0 ≤ C * y := mul_nonneg hC hy.le
  apply max_le <;> nlinarith [hx, hrooty, hCy]

theorem height_le_square (H C y : ℝ) (hy : 0 ≤ y)
    (hH : H ≤ C * y) (hC : C ≤ y) : H ≤ y ^ 2 := by
  calc
    H ≤ C * y := hH
    _ ≤ y * y := mul_le_mul_of_nonneg_right hC hy
    _ = y ^ 2 := by ring

/-- The factor `(y/H)^2` gives this sharper exponent comparison. -/
theorem exponential_budget
    (ε logH logY : ℝ) (hε : 0 ≤ ε) (hH : logH ≤ 2 * logY) :
    Real.exp (-ε * logY - 2 * logH) ≤
      Real.exp (-(2 + ε / 2) * logH) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hH hε
  nlinarith [h]

theorem doubled_parameter (t : ℕ) :
    (1 : ℝ) / (((2 * t + 1 : ℕ) : ℝ) + 1) =
      (1 / ((t : ℝ) + 1)) / 2 := by
  have hden : (((2 * t + 1 : ℕ) : ℝ) + 1) = ((t : ℝ) + 1) * 2 := by
    push_cast
    ring
  rw [hden, div_mul_eq_div_div]

/-- Every nonzero annihilator of a two-coordinate vector is a scalar multiple. -/
theorem annihilator_scalar
    {K : Type*} [Field K] (x y : K) (z : Fin 2 → K)
    (hy : y ≠ 0) (hz : z ≠ 0) (hdot : z ⬝ᵥ ![x, y] = 0) :
    ∃ c : K, c ≠ 0 ∧ z = c • ![-y, x] := by
  have hdot' : z 0 * x + z 1 * y = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hdot
  have hz₀ : z 0 ≠ 0 := by
    intro hz₀
    have hz₁ : z 1 = 0 := by
      have h : z 1 * y = 0 := by simpa [hz₀] using hdot'
      exact (mul_eq_zero.mp h).resolve_right hy
    apply hz
    funext i
    fin_cases i
    · simpa using hz₀
    · simpa using hz₁
  refine ⟨-(z 0 / y), neg_ne_zero.mpr (div_ne_zero hz₀ hy), ?_⟩
  funext i
  fin_cases i
  · change z 0 = -(z 0 / y) * (-y)
    field_simp [hy] <;> ring
  · change z 1 = -(z 0 / y) * x
    calc
      z 1 = (-(z 0 * x)) / y := by
        apply (eq_div_iff hy).mpr
        linear_combination hdot'
      _ = -(z 0 / y) * x := by ring

open NumberField
open EffectiveSubspace.Arithmetic.Roth.Subspace

/-- Projective height invariance remains an explicit arithmetic premise here. -/
theorem annihilator_height_eq
    {K : Type} [Field K] [NumberField K]
    (x y : K) (z : Fin 2 → K) (hy : y ≠ 0) (hz : z ≠ 0)
    (hdot : z ⬝ᵥ ![x, y] = 0)
    (hscale : ∀ c : K, c ≠ 0 →
      affineHeight (c • ![-y, x]) = affineHeight ![-y, x]) :
    affineHeight z = affineHeight ![-y, x] := by
  obtain ⟨c, hc, hzc⟩ := annihilator_scalar x y z hy hz hdot
  rw [hzc]
  exact hscale c hc

/-- Exact consumption of the archive's source statement, with all input bridges
and projective height invariance explicitly required. -/
theorem subspace_fin_two_contradiction
    {K : Type} [Field K] [NumberField K]
    (h : EffectiveSubspace.Statement) (R n : ℕ)
    (L : Fin R → Fin 2 → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin 2 → Fin R)
    (fF : FinitePlace K → Fin 2 → Fin R)
    (hF : Frames L T fI fF) (x y : K) (hy : y ≠ 0)
    (hle : leftHandSide L T fI fF ![x, y] ≤
      Real.exp (-(2 + 1 / ((n : ℝ) + 1)) * Module.finrank ℚ K *
        affineHeight ![x, y]))
    (hlt : (singleBound 2 R (Module.finrank ℚ K) n : ℝ) *
      (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) <
      affineHeight ![x, y])
    (hscale : ∀ c : K, c ≠ 0 →
      affineHeight (c • ![-y, x]) = affineHeight ![-y, x])
    (hgap : 144 * (1 + listHeight L) < affineHeight ![-y, x]) : False := by
  have hv : (![x, y] : Fin 2 → K) ≠ 0 := by
    intro hv
    have hy₀ : y = 0 := by simpa using congrFun hv 1
    exact hy hy₀
  obtain ⟨z, hz, hdot, hzheight⟩ :=
    h 2 R n K L T fI fF (by decide) hF ![x, y] hv hle hlt
  have heq := annihilator_height_eq x y z hy hz hdot hscale
  norm_num at hzheight
  rw [heq] at hzheight
  exact (not_lt_of_ge hzheight) hgap

/-- A single small local factor is not its square. -/
theorem one_place_factor_ne_square
    (e : ℝ) (he₀ : 0 < e) (he₁ : e < 1) :
    e * (1 : ℝ) ^ (2 - 1) * (1 : ℝ) ^ 2 ≠ (e * 1) ^ 2 := by
  have hpos : 0 < e * (1 - e) := mul_pos he₀ (sub_pos.mpr he₁)
  have hstrict : e ^ 2 < e := by nlinarith
  simpa only [one_pow, mul_one] using (ne_of_gt hstrict)

/-- Numerical mismatch in the proposed one-real-place construction for √2. -/
theorem sqrt_two_one_place_mismatch :
    (Real.sqrt 2 - 1) * (1 : ℝ) ^ (2 - 1) * (1 : ℝ) ^ 2 ≠
      ((Real.sqrt 2 - 1) * 1) ^ 2 := by
  have hs₀ : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hs₁ : (1 : ℝ) < Real.sqrt 2 := by
    by_contra h
    have hle : Real.sqrt 2 ≤ (1 : ℝ) := le_of_not_gt h
    have hm : Real.sqrt 2 * Real.sqrt 2 ≤ (1 : ℝ) * 1 :=
      mul_le_mul hle hle hs₀ (by norm_num)
    nlinarith [hm]
  have hs₂ : Real.sqrt 2 < (2 : ℝ) := by
    by_contra h
    have hle : (2 : ℝ) ≤ Real.sqrt 2 := le_of_not_gt h
    have hm : (2 : ℝ) * 2 ≤ Real.sqrt 2 * Real.sqrt 2 :=
      mul_le_mul hle hle (by norm_num) hs₀
    nlinarith [hm]
  exact one_place_factor_ne_square (Real.sqrt 2 - 1)
    (by linarith) (by linarith)

end W503Helpers

#print axioms W503Helpers.weighted_ratio_bound
#print axioms W503Helpers.weighted_height_bound
#print axioms W503Helpers.exponential_budget
#print axioms W503Helpers.annihilator_scalar
#print axioms W503Helpers.subspace_fin_two_contradiction
#print axioms W503Helpers.sqrt_two_one_place_mismatch
