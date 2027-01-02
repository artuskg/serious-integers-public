import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric Real
open scoped ENNReal

namespace Frozen

noncomputable def potential (μ : Measure ℂ) (w : ℂ) : ℝ :=
  ∫ t, Real.log ‖w - t‖ ∂μ

noncomputable def energy (μ : Measure ℂ) : ℝ :=
  ∫ w, potential μ w ∂μ

noncomputable def densityCost (μ : Measure ℂ) (A : ℂ → ℝ) : ℝ :=
  ∫ w, Real.log (A w) ∂μ

noncomputable def offDiag (q : ℕ) (y : Fin q → ℂ) : ℝ :=
  ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, Real.log ‖y i - y j‖

structure Input where
  μ : Measure ℂ
  A : ℂ → ℝ
  q : ℕ
  y : Fin q → ℂ

structure Hyp (p : Input) : Prop where
  prob : IsProbabilityMeasure p.μ
  diffuse : NullSingletonClass p.μ
  compact : ∃ K : Set ℂ, IsCompact K ∧ ∀ᵐ w ∂p.μ, w ∈ K
  finiteLog : ∀ w : ℂ, Integrable (fun t ↦ Real.log ‖w - t‖) p.μ
  cont : Continuous (potential p.μ)
  disks : ∀ᵐ w ∂p.μ, 1 ≤ p.A w ∧ ∀ r : ℝ, 0 < r →
    p.μ.real (ball w r) ≤ min 1 (p.A w * r)
  logA : Integrable (fun w ↦ Real.log (p.A w)) p.μ
  positive : 1 ≤ p.q
  distinct : Function.Injective p.y

def Statement : Prop :=
  ∀ (μ : Measure ℂ) (A : ℂ → ℝ) (q : ℕ) (y : Fin q → ℂ), Hyp ⟨μ, A, q, y⟩ →
    offDiag q y ≤ 2 * (q : ℝ) * (∑ i, potential μ (y i)) - (q : ℝ) ^ 2 * energy μ +
      12 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)) + densityCost μ A)

-- Section 4, first application of (3) to the m poles, before the cross resultant.
noncomputable def scale (d : ℕ) (H S : ℝ) : ℝ :=
  1 + Real.log d + (H + S) / d

def Consumer : Prop :=
  ∀ (μ : Measure ℂ) (A : ℂ → ℝ) (m : ℕ) (ρ : Fin m → ℂ)
    (d : ℕ) (H S J Dg : ℝ),
    Hyp ⟨μ, A, m, ρ⟩ → 8 * (m + 1) ≤ d → 0 ≤ H → 0 ≤ S →
    Dg = offDiag m ρ → (∑ i, potential μ (ρ i)) = J / d →
    energy μ = H / d + J / (d : ℝ) ^ 2 → densityCost μ A ≤ 100 * scale d H S →
    Dg ≤ (2 * ((m : ℝ) / d) - ((m : ℝ) / d) ^ 2) * J -
      (m : ℝ) ^ 2 * H / d + 2000 * m * scale d H S

private theorem cost_at_poles (m d : ℕ) (H S D : ℝ) (hm : 1 ≤ m)
    (hmd : 8 * (m + 1) ≤ d) (hH : 0 ≤ H) (hS : 0 ≤ S) (hD : D ≤ 100 * scale d H S) :
    12 * (m : ℝ) * (1 + Real.log (2 * (m : ℝ)) + D) ≤ 2000 * m * scale d H S := by
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hle : 2 * (m : ℝ) ≤ d := by exact_mod_cast (show 2 * m ≤ d by omega)
  have hlog := Real.log_le_log (by positivity) hle
  have ht : 1 + Real.log d ≤ scale d H S :=
    le_add_of_nonneg_right (div_nonneg (add_nonneg hH hS) (by positivity))
  have h : 12 * (1 + Real.log (2 * (m : ℝ)) + D) ≤ 2000 * scale d H S := by
    linarith only [hlog, ht, Real.log_nonneg hd, hD]
  linarith only [mul_le_mul_of_nonneg_left h hm'.le]

theorem adapter : Statement → Consumer := by
  intro core μ A m ρ d H S J Dg hp hmd hH hS hdisc hsum hI hD
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have e := core μ A m ρ hp
  rw [hsum, hI] at e
  rw [hdisc]
  refine e.trans (add_le_add ?_ (cost_at_poles m d H S _ hp.positive hmd hH hS hD))
  apply le_of_eq
  field_simp
  ring

-- Normalized circular arclength, with a single constant density factor at every scale.
noncomputable def circleLaw : Measure ℂ :=
  ENNReal.ofReal ((2 * π)⁻¹) •
    (volume.restrict (Ioc 0 (2 * π))).map (circleMap 0 1)

private theorem circle_prob : IsProbabilityMeasure circleLaw := by
  constructor
  rw [circleLaw, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_circleMap _ _).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ two_pi_pos.ne', ENNReal.ofReal_one]

private theorem circle_diffuse : NullSingletonClass circleLaw := by
  constructor
  intro z
  rw [circleLaw, Measure.smul_apply,
    Measure.map_apply (continuous_circleMap _ _).measurable (measurableSet_singleton z),
    ((countable_singleton z).preimage_circleMap 0 one_ne_zero).measure_zero, smul_zero]

private theorem circle_support : ∀ᵐ w ∂circleLaw, w ∈ sphere (0 : ℂ) 1 := by
  rw [circleLaw]
  apply Measure.ae_smul_measure
  apply (ae_map_iff (p := fun w ↦ w ∈ sphere (0 : ℂ) 1)
    (continuous_circleMap 0 1).measurable.aemeasurable isClosed_sphere.measurableSet).mpr
  exact Filter.Eventually.of_forall (circleMap_mem_sphere 0 zero_le_one)

private theorem circle_finite (w : ℂ) : Integrable (fun t ↦ Real.log ‖w - t‖) circleLaw := by
  simp_rw [norm_sub_rev w]
  unfold circleLaw
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    (continuous_circleMap _ _).measurable.aemeasurable]
  exact (circleIntegrable_log_norm_sub_const (a := w) (c := 0) 1).1

private theorem circle_value (w : ℂ) : potential circleLaw w = Real.posLog ‖w‖ := by
  unfold potential circleLaw
  simp_rw [norm_sub_rev w]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_map (continuous_circleMap _ _).measurable.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)),
    ← circleAverage_log_norm_sub_const_eq_posLog (a := w), circleAverage_def,
    intervalIntegral.integral_of_le two_pi_pos.le]

-- On a semicircle the angular separation is at most π/2 times the chord.
private theorem chord (x y : ℝ) :
    dist (circleMap 0 1 x) (circleMap 0 1 y) = 2 * |Real.sin ((x - y) / 2)| := by
  have h : circleMap 0 1 x - circleMap 0 1 y =
      (Complex.exp (Complex.I * (↑(x - y) : ℂ)) - 1) * circleMap 0 1 y := by
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, sub_mul, Complex.ofReal_sub,
      ← Complex.exp_add]
    rw [show Complex.I * (↑x - ↑y) + ↑y * Complex.I = ↑x * Complex.I by ring]
  rw [dist_eq_norm, h, norm_mul, norm_circleMap_zero, abs_one, mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem semicircle_estimate (w : ℂ) (r a b : ℝ) (hab : b - a ≤ π) :
    volume (circleMap 0 1 ⁻¹' ball w r ∩ Ioc a b) ≤ ENNReal.ofReal (π * r) := by
  refine (Real.volume_le_diam _).trans (ediam_le_of_forall_dist_le ?_)
  rintro x ⟨hx, hxa, hxb⟩ y ⟨hy, hya, hyb⟩
  have hxy : |x - y| ≤ π := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu := Real.mul_abs_le_abs_sin (x := (x - y) / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  have ht := (dist_triangle_right (circleMap 0 1 x) (circleMap 0 1 y) w).trans
    (add_le_add (mem_ball.mp hx).le (mem_ball.mp hy).le)
  rw [chord] at ht
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 / π * (|x - y| / 2) = |x - y| / π by ring] at hu
  rw [Real.dist_eq, mul_comm, ← div_le_iff₀ Real.pi_pos]
  linarith

private theorem circle_ball (w : ℂ) (r : ℝ) (hr : 0 < r) :
    circleLaw.real (ball w r) ≤ r := by
  apply ENNReal.toReal_le_of_le_ofReal hr.le
  rw [circleLaw, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_circleMap _ _).measurable measurableSet_ball,
    Measure.restrict_apply (measurableSet_ball.preimage (continuous_circleMap _ _).measurable),
    ← Ioc_union_Ioc_eq_Ioc pi_pos.le (show π ≤ 2 * π by linarith [pi_pos]),
    inter_union_distrib_left]
  refine (mul_le_mul_right (measure_union_le _ _) _).trans ?_
  have h₁ := semicircle_estimate w r 0 π (by linarith)
  have h₂ := semicircle_estimate w r π (2 * π) (by linarith)
  refine (mul_le_mul_right (add_le_add h₁ h₂) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    show (2 * π)⁻¹ * (π * r + π * r) = r by field_simp; ring]

private theorem admissible_circle (q : ℕ) (y : Fin q → ℂ) (hq : 1 ≤ q)
    (hy : Function.Injective y) : Hyp ⟨circleLaw, fun _ ↦ 1, q, y⟩ := by
  refine ⟨circle_prob, circle_diffuse, ⟨sphere 0 1, isCompact_sphere _ _, circle_support⟩,
    circle_finite, ?_, ?_, ?_, hq, hy⟩
  · change Continuous (potential circleLaw)
    rw [show potential circleLaw = (fun w ↦ Real.posLog ‖w‖) from funext circle_value]
    exact Real.continuous_posLog.comp continuous_norm
  · have hp := circle_prob
    refine Filter.Eventually.of_forall (fun w ↦ ⟨le_rfl, fun r hr ↦ ?_⟩)
    exact le_min (measureReal_le_one (μ := circleLaw)) (by simpa using circle_ball w r hr)
  · simp

def NontrivialCase (p : Input) : Prop :=
  2 ≤ p.q ∧ ∃ i j, i ≠ j ∧ 0 < Real.log ‖p.y i - p.y j‖

noncomputable def good : Input :=
  ⟨circleLaw, fun _ ↦ 1, 2, fun i ↦ if i = 0 then (0 : ℂ) else 2⟩

noncomputable def bad : Input :=
  ⟨circleLaw, fun _ ↦ 1, 2, fun _ ↦ (0 : ℂ)⟩

noncomputable def single : Input :=
  ⟨circleLaw, fun _ ↦ 1, 1, fun _ ↦ (1 : ℂ)⟩

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨by decide, (0 : Fin 2), (1 : Fin 2), (show (0 : Fin 2) ≠ 1 by decide), ?_⟩, ?_⟩
  · apply Real.log_pos
    change 1 < ‖(0 : ℂ) - 2‖
    norm_num
  · apply admissible_circle _ _ (by decide)
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro h
  exact (show (0 : Fin 2) ≠ 1 by decide) (h.distinct (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl)

example : ¬ Hyp bad := excluded

private theorem circle_energy : energy circleLaw = 0 := by
  unfold energy
  apply integral_eq_zero_of_ae
  filter_upwards [circle_support] with w hw
  have hn : ‖w‖ = 1 := by simpa using hw
  simp [circle_value, hn, Real.posLog]

def Endpoint : Prop :=
  Hyp single ∧ offDiag single.q single.y = 0 ∧
    offDiag single.q single.y ≤
      2 * (1 : ℝ) * (∑ i, potential single.μ (single.y i)) - (1 : ℝ) ^ 2 * energy single.μ +
      12 * (1 : ℝ) * (1 + Real.log (2 * (1 : ℝ)) + densityCost single.μ single.A)

theorem boundary : Endpoint := by
  refine ⟨admissible_circle _ _ le_rfl (fun _ _ _ ↦ Subsingleton.elim _ _), ?_, ?_⟩
  · simp [single, offDiag]
  · simp [single, offDiag, circle_value, circle_energy, densityCost, Real.posLog]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

example : Endpoint := boundary

end Frozen
