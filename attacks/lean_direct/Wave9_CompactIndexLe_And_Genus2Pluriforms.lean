import Mathlib
import SharpMordellConjecture

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
Wave 9, W9-01. Intended toolchain: Lean 4.34.1, Mathlib d13f23b7.
UNCOMPILED CANDIDATE, PARTIAL FORMALIZATION; NOT A COMPLETE GATE-A CERTIFICATE.

Contains candidate proofs of local carrying-loss optima, matrix determinant
identities, number-field product-formula assembly, elementary scaling
consequences, and lemmas about the unmodified pluriform interfaces.

Not supplied: construction of the genus-two Laurent subalgebra and its
IsPointedCurve proof; geometric Riemann--Roch; metrized Mumford; the complete
complex-lattice-to-scalar bridge; universal FormsLe for the explicit curve.
-/

noncomputable section
open NumberField MeasureTheory
open scoped LaurentSeries

/- Real local carrying-loss separation for every nonarchimedean absolute
   value with v(2)=1/2. UNCOMPILED. No imported IndexLe is redefined. -/
namespace Wave9Nonarch

theorem nonarch_det_bound {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x - y) ≤ max (v x) (v y))
    (A : Matrix (Fin 2) (Fin 2) K) {r s : ℝ} (hr : 0 ≤ r)
    (h₀ : ∀ i, v (A i 0) ≤ r) (h₁ : ∀ i, v (A i 1) ≤ s) :
    v A.det ≤ r * s := by
  calc
    v A.det = v (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      rw [Matrix.det_fin_two]
    _ ≤ max (v (A 0 0 * A 1 1)) (v (A 0 1 * A 1 0)) := hna _ _
    _ = max (v (A 0 0) * v (A 1 1)) (v (A 0 1) * v (A 1 0)) := by
      rw [v.map_mul, v.map_mul]
    _ ≤ r * s := by
      apply max_le
      · exact mul_le_mul (h₀ 0) (h₁ 1) (v.nonneg _) hr
      · rw [mul_comm (v (A 0 1)) (v (A 1 0))]
        exact mul_le_mul (h₀ 1) (h₁ 0) (v.nonneg _) hr

theorem log_loss_half {a δ : ℝ}
    (hb : Real.exp (-δ) ≤ a) (ha : a ≤ 1 / 2) : Real.log 2 ≤ δ := by
  have he : Real.exp (-Real.log (2 : ℝ)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h : Real.exp (-δ) ≤ Real.exp (-Real.log (2 : ℝ)) := by
    rw [he]
    exact hb.trans ha
  have h' := Real.exp_le_exp.mp h
  linarith

theorem log_loss_quarter {a δ : ℝ}
    (hb : Real.exp (-δ) ≤ a) (ha : a ≤ 1 / 4) : 2 * Real.log 2 ≤ δ := by
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 * Real.log 2 := by simp [Real.log_pow]
  have he : Real.exp (-Real.log (4 : ℝ)) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have h : Real.exp (-δ) ≤ Real.exp (-Real.log (4 : ℝ)) := by
    rw [he]
    exact hb.trans ha
  have h' := Real.exp_le_exp.mp h
  linarith


variable {K : Type*} [Field K]

def CarriesHalf (v : AbsoluteValue K ℝ) (t : Bool)
    (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (∀ i j, v (A i j) ≤ 1) ∧
    ∀ i, v (A i (if t then 0 else 1)) ≤ 1 / 2

def LocalLossLe (v : AbsoluteValue K ℝ) (δ : ℝ)
    (A : Matrix (Fin 2) (Fin 2) K) : Prop := Real.exp (-δ) ≤ v A.det

def DependentLoss (v : AbsoluteValue K ℝ) (δ : ℝ) : Prop :=
  ∀ t, ∃ A, CarriesHalf v t A ∧ LocalLossLe v δ A

def IndependentLoss (v : AbsoluteValue K ℝ) (δ : ℝ) : Prop :=
  ∃ A, (∀ t, CarriesHalf v t A) ∧ LocalLossLe v δ A

def splitCarrier (t : Bool) : Matrix (Fin 2) (Fin 2) K :=
  if t then !![2, 0; 0, 1] else !![1, 0; 0, 2]

def commonCarrier : Matrix (Fin 2) (Fin 2) K := !![2, 0; 0, 2]

private theorem exp_neg_log_two : Real.exp (-Real.log (2 : ℝ)) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem exp_neg_two_log_two :
    Real.exp (-(2 * Real.log (2 : ℝ))) = 1 / 4 := by
  rw [show -(2 * Real.log (2 : ℝ)) =
    -Real.log (2 : ℝ) + -Real.log (2 : ℝ) by ring]
  rw [Real.exp_add, exp_neg_log_two]
  norm_num

private theorem splitCarrier_properties (v : AbsoluteValue K ℝ)
    (h₂ : v (2 : K) = 1 / 2) (t : Bool) :
    CarriesHalf v t (splitCarrier t) ∧ v (splitCarrier t).det = 1 / 2 := by
  constructor
  · constructor
    · intro i j
      cases t <;> fin_cases i <;> fin_cases j <;>
        norm_num [splitCarrier, h₂]
    · intro i
      cases t <;> fin_cases i <;> norm_num [splitCarrier, h₂]
  · cases t <;> simp [splitCarrier, Matrix.det_fin_two, h₂]

private theorem commonCarrier_properties (v : AbsoluteValue K ℝ)
    (h₂ : v (2 : K) = 1 / 2) :
    (∀ t, CarriesHalf v t commonCarrier) ∧ v commonCarrier.det = 1 / 4 := by
  constructor
  · intro t
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [commonCarrier, h₂]
    · intro i
      cases t <;> fin_cases i <;> norm_num [commonCarrier, h₂]
  · have hd : (commonCarrier : Matrix (Fin 2) (Fin 2) K).det =
        (2 : K) * 2 := by simp [commonCarrier, Matrix.det_fin_two]
    rw [hd, v.map_mul, h₂]
    norm_num

private theorem carries_det_le (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x - y) ≤ max (v x) (v y))
    {t : Bool} {A : Matrix (Fin 2) (Fin 2) K} (h : CarriesHalf v t A) :
    v A.det ≤ 1 / 2 := by
  rcases h with ⟨hi, hc⟩
  cases t with
  | false =>
      have hdet := nonarch_det_bound v hna A (r := 1) (s := 1 / 2)
        (by norm_num) (fun i => hi i 0) hc
      simpa using hdet
  | true =>
      have hdet := nonarch_det_bound v hna A (r := 1 / 2) (s := 1)
        (by norm_num) hc (fun i => hi i 1)
      simpa using hdet

private theorem common_det_le (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x - y) ≤ max (v x) (v y))
    {A : Matrix (Fin 2) (Fin 2) K} (h : ∀ t, CarriesHalf v t A) :
    v A.det ≤ 1 / 4 := by
  have hdet := nonarch_det_bound v hna A (r := 1 / 2) (s := 1 / 2)
    (by norm_num) (fun i => (h true).2 i) (fun i => (h false).2 i)
  norm_num at hdet
  exact hdet

/-- Exact optimum, including every real loss parameter. -/
theorem dependentLoss_iff (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x - y) ≤ max (v x) (v y))
    (h₂ : v (2 : K) = 1 / 2) (δ : ℝ) :
    DependentLoss v δ ↔ Real.log 2 ≤ δ := by
  constructor
  · intro h
    obtain ⟨A, hc, hl⟩ := h true
    exact log_loss_half hl (carries_det_le v hna hc)
  · intro hδ t
    obtain ⟨hc, hd⟩ := splitCarrier_properties v h₂ t
    refine ⟨splitCarrier t, hc, ?_⟩
    change Real.exp (-δ) ≤ v (splitCarrier t).det
    rw [hd, ← exp_neg_log_two]
    exact Real.exp_le_exp.mpr (neg_le_neg hδ)

/-- Exact common-carrier optimum, including every real loss parameter. -/
theorem independentLoss_iff (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x - y) ≤ max (v x) (v y))
    (h₂ : v (2 : K) = 1 / 2) (δ : ℝ) :
    IndependentLoss v δ ↔ 2 * Real.log 2 ≤ δ := by
  constructor
  · rintro ⟨A, hc, hl⟩
    exact log_loss_quarter hl (common_det_le v hna hc)
  · intro hδ
    obtain ⟨hc, hd⟩ := commonCarrier_properties v h₂
    refine ⟨commonCarrier, hc, ?_⟩
    change Real.exp (-δ) ≤ v commonCarrier.det
    rw [hd, ← exp_neg_two_log_two]
    exact Real.exp_le_exp.mpr (neg_le_neg hδ)

/-- Both positive and negative controls, with a strict logarithmic gap. -/
theorem strict_real_separation (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x - y) ≤ max (v x) (v y))
    (h₂ : v (2 : K) = 1 / 2) :
    DependentLoss v (Real.log 2) ∧ ¬ DependentLoss v 0 ∧
    IndependentLoss v (2 * Real.log 2) ∧ ¬ IndependentLoss v (Real.log 2) ∧
    Real.log (2 : ℝ) < 2 * Real.log 2 := by
  rw [dependentLoss_iff v hna h₂, dependentLoss_iff v hna h₂,
    independentLoss_iff v hna h₂, independentLoss_iff v hna h₂]
  have hp : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  constructor
  · exact le_rfl
  constructor
  · linarith
  constructor
  · exact le_rfl
  constructor <;> linarith

end Wave9Nonarch

namespace Wave9Nonarch

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

noncomputable def twoAdic : AbsoluteValue ℚ ℝ where
  toFun q := (padicNorm 2 q : ℝ)
  map_mul' x y := by exact_mod_cast (padicNorm.mul (p := 2) x y)
  nonneg' q := by exact_mod_cast (padicNorm.nonneg (p := 2) q)
  eq_zero' q := by
    constructor
    · intro h
      apply padicNorm.zero_of_padicNorm_eq_zero (p := 2)
      exact_mod_cast h
    · intro h
      subst q
      simp
  add_le' x y := by exact_mod_cast (padicNorm.triangle_ineq (p := 2) x y)

private theorem twoAdic_sub (x y : ℚ) :
    twoAdic (x - y) ≤ max (twoAdic x) (twoAdic y) := by
  change (padicNorm 2 (x - y) : ℝ) ≤ max (padicNorm 2 x : ℝ) (padicNorm 2 y : ℝ)
  exact_mod_cast (padicNorm.sub (p := 2) (q := x) (r := y))

private theorem twoAdic_two : twoAdic (2 : ℚ) = 1 / 2 := by
  change (padicNorm 2 (2 : ℚ) : ℝ) = 1 / 2
  rw [show padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ from
    padicNorm.padicNorm_p (by norm_num)]
  norm_num

/-- A concrete rational family, not just a model under hypothetical valuations. -/
theorem rational_optima (δ : ℝ) :
    (DependentLoss twoAdic δ ↔ Real.log 2 ≤ δ) ∧
      (IndependentLoss twoAdic δ ↔ 2 * Real.log 2 ≤ δ) :=
  ⟨dependentLoss_iff twoAdic twoAdic_sub twoAdic_two δ,
    independentLoss_iff twoAdic twoAdic_sub twoAdic_two δ⟩

theorem rational_strict_separation :
    DependentLoss twoAdic (Real.log 2) ∧ ¬ DependentLoss twoAdic 0 ∧
    IndependentLoss twoAdic (2 * Real.log 2) ∧ ¬ IndependentLoss twoAdic (Real.log 2) ∧
    Real.log (2 : ℝ) < 2 * Real.log 2 :=
  strict_real_separation twoAdic twoAdic_sub twoAdic_two

end Wave9Nonarch

namespace Wave9Nonarch

def halfLift (t : Bool) : Matrix (Fin 2) (Fin 2) ℚ :=
  if t then !![1 / 2, 0; 0, 1] else !![1, 0; 0, 1 / 2]

def complexHalfLift (t : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if t then !![1 / 2, 0; 0, 1] else !![1, 0; 0, 1 / 2]

theorem split_carrier_lifts_to_identity (t : Bool) :
    (splitCarrier t : Matrix (Fin 2) (Fin 2) ℚ) * halfLift t = 1 := by
  cases t <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [splitCarrier, halfLift, Matrix.mul_apply, Fin.sum_univ_two]

theorem complex_twist_gram_determinant (t : Bool) :
    ((complexHalfLift t).conjTranspose * complexHalfLift t).det = (1 / 4 : ℂ) := by
  cases t <;>
    norm_num [complexHalfLift, Matrix.det_fin_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The two carriers in a mixed Gram determinant may be different. -/
theorem mixed_gram_determinant (n : ℕ)
    (A G B : Matrix (Fin n) (Fin n) ℂ) :
    (A.conjTranspose.transpose * G * B.transpose).det =
      star A.det * G.det * B.det := by
  simp [Matrix.det_mul, Matrix.det_transpose, Matrix.det_conjTranspose]

theorem two_log_budget_controls :
    Real.log (2 : ℝ) < 2 * Real.log 2 ∧
    (0 : ℝ) + 2 * Real.log 2 + (-2 * Real.log 2) = 0 ∧
    -Real.log (16 : ℝ) ≤ -2 * Real.log 2 ∧
    ¬ ((0 : ℝ) ≤ -2 * Real.log 2) := by
  have hp : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsixteen : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    calc
      Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ 4) := by norm_num
      _ = 4 * Real.log 2 := by simp [Real.log_pow]
  constructor
  · linarith
  constructor
  · ring
  constructor
  · linarith
  · linarith

end Wave9Nonarch

namespace Wave9Determinant

variable {K : Type*} [Field K] [NumberField K]

/-- A finite-support logarithmic form of Mathlib's actual number-field product
formula. H is one global, nonzero element, not independently selected local data. -/
theorem log_product_formula_finite {H : K} (hH : H ≠ 0)
    (S : Finset (FinitePlace K))
    (hS : ∀ v : FinitePlace K, v ∉ S → v H = 1) :
    (∑ v : InfinitePlace K, v.mult * Real.log (v H)) +
      (∑ v ∈ S, Real.log (v H)) = 0 := by
  classical
  have hi : ∀ v : InfinitePlace K, v H ^ v.mult ≠ 0 := by
    intro v
    exact pow_ne_zero _ ((v.1.ne_zero_iff).2 hH)
  have hf : ∀ v : FinitePlace K, v H ≠ 0 := by
    intro v
    exact (v.1.ne_zero_iff).2 hH
  have hfp : (∏ᶠ v : FinitePlace K, v H) = ∏ v ∈ S, v H := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hvS
    exact hv (hS v hvS)
  have hip : (∏ v : InfinitePlace K, v H ^ v.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v _ => hi v)
  have hsp : (∏ v ∈ S, v H) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
  have hp := NumberField.prod_abs_eq_one hH
  rw [hfp] at hp
  have hl := congrArg Real.log hp
  rw [Real.log_mul hip hsp,
    Real.log_prod (fun v _ => hi v),
    Real.log_prod (fun v _ => hf v), Real.log_one] at hl
  simpa only [Real.log_pow] using hl

/-- Scalar determinant assembly with twist-dependent left and right carriers.
The hypotheses explicitly retain the geometric-to-scalar obligations: `hsplit`
is the determinant ratio identity, and `hintegral` is integral Gram pairing.
The two carrier log valuations are separately bounded, so no invalid equality
between a p-adic determinant and its complex conjugate is used. -/
theorem one_determinant_selected {H : K} (hH : H ≠ 0)
    (S : Finset (FinitePlace K))
    (hS : ∀ v : FinitePlace K, v ∉ S → v H = 1)
    {T : Type*} (θ : FinitePlace K → T)
    (g r a b : FinitePlace K → T → ℝ) (e : FinitePlace K → ℝ)
    (c δ b_volume : ℝ)
    (hsplit : ∀ v ∈ S, Real.log (v H) = r v (θ v) + g v (θ v))
    (hleft : ∀ v ∈ S, -e v ≤ a v (θ v))
    (hright : ∀ v ∈ S, -e v ≤ b v (θ v))
    (hintegral : ∀ v ∈ S, a v (θ v) + g v (θ v) + b v (θ v) ≤ 0)
    (harch : (∑ v : InfinitePlace K, v.mult * Real.log (v H)) ≤ c)
    (hloss : (∑ v ∈ S, e v) ≤ δ)
    (hvolume : (∑ v ∈ S, r v (θ v)) ≤ b_volume) :
    0 ≤ c + 2 * δ + b_volume := by
  classical
  have hpf := log_product_formula_finite hH S hS
  have hlocal : ∀ v ∈ S, Real.log (v H) ≤ r v (θ v) + 2 * e v := by
    intro v hv
    have h₁ := hleft v hv
    have h₂ := hright v hv
    have h₃ := hintegral v hv
    rw [hsplit v hv]
    linarith
  have hsum : (∑ v ∈ S, Real.log (v H)) ≤
      (∑ v ∈ S, r v (θ v)) + 2 * (∑ v ∈ S, e v) := by
    calc
      _ ≤ ∑ v ∈ S, (r v (θ v) + 2 * e v) :=
        Finset.sum_le_sum (fun v hv => hlocal v hv)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  linarith

/-- If the uncarried twisted Gram determinant is already integral at every
selected finite place, its volume correction cannot beat the intrinsic
product-formula lower bound. Carrier choices do not occur in this theorem. -/
theorem intrinsic_volume_bound {H : K} (hH : H ≠ 0)
    (S : Finset (FinitePlace K))
    (hS : ∀ v : FinitePlace K, v ∉ S → v H = 1)
    {T : Type*} (θ : FinitePlace K → T)
    (g r : FinitePlace K → T → ℝ) (b_volume : ℝ)
    (hsplit : ∀ v ∈ S, Real.log (v H) = r v (θ v) + g v (θ v))
    (hintegral : ∀ v ∈ S, g v (θ v) ≤ 0)
    (hvolume : (∑ v ∈ S, r v (θ v)) ≤ b_volume) :
    -(∑ v : InfinitePlace K, v.mult * Real.log (v H)) ≤ b_volume := by
  classical
  have hpf := log_product_formula_finite hH S hS
  have hsum : (∑ v ∈ S, Real.log (v H)) ≤ ∑ v ∈ S, r v (θ v) := by
    apply Finset.sum_le_sum
    intro v hv
    rw [hsplit v hv]
    exact add_le_of_nonpos_right (hintegral v hv)
  linarith


end Wave9Determinant

namespace Wave9Scaling

/-- The pole semigroup of the displayed hyperelliptic affine coordinate ring.
This definition alone does not construct that coordinate ring in Lean. -/
def PoleSemigroup (k : ℕ) : Prop := ∃ a b : ℕ, k = 2 * a + 5 * b

theorem pole_gaps (k : ℕ) : ¬ PoleSemigroup k ↔ k = 1 ∨ k = 3 := by
  constructor
  · intro hn
    by_contra h
    have hk1 : k ≠ 1 := by tauto
    have hk3 : k ≠ 3 := by tauto
    apply hn
    by_cases he : k % 2 = 0
    · exact ⟨k / 2, 0, by omega⟩
    · exact ⟨(k - 5) / 2, 1, by omega⟩
  · rintro (rfl | rfl) ⟨a, b, hab⟩ <;> omega

/-- Indices for x^i omega^m and x^j y omega^m. Identification with
actual global sections is a separate geometric obligation. -/
abbrev Genus2Index (m : ℕ) := Sum (Fin (m + 1)) (Fin (m - 2))

theorem genus2_index_card (m : ℕ) :
    Fintype.card (Genus2Index m) = m + 1 + (m - 2) := by
  simp [Genus2Index]

theorem genus2_index_card_ge_two (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Genus2Index m) = 2 * m - 1 := by
  rw [genus2_index_card]
  omega

theorem genus2_four_counts :
    Fintype.card (Genus2Index 1) = 2 ∧
    Fintype.card (Genus2Index 2) = 3 ∧
    Fintype.card (Genus2Index 3) = 5 ∧
    Fintype.card (Genus2Index 4) = 7 := by
  norm_num [Genus2Index]

theorem degree_three_extra_direction :
    Fintype.card (Genus2Index 3) > Fintype.card (Fin 4) := by
  norm_num [Genus2Index]

/-- Exact polynomial certificate used in the smoothness calculation. -/
theorem genus2_jacobian_identity (x y : ℚ) (h : y ^ 2 = x ^ 5 - x) :
    ((5 * x ^ 4 - 4) / 4) * (5 * x ^ 4 - 1) -
      (25 / 4 : ℚ) * x ^ 3 * y ^ 2 = 1 := by
  rw [h]
  ring

/-- The numerical RR consequence, explicitly conditional on RR and vanishing.
This is not a proof of geometric Riemann--Roch. -/
theorem rank_from_rr_and_vanishing (g m h0 h1 : ℝ)
    (hRR : h0 - h1 = m * (2 * g - 2) + 1 - g)
    (hvan : h1 = 0) : h0 = (2 * m - 1) * (g - 1) := by
  rw [hvan] at hRR
  nlinarith

/-- The quadratic term isolated by the metrized Mumford identity.
No equality with an arithmetic determinant degree is asserted here. -/
def leadingDegree (W m : ℝ) : ℝ := m * (m - 1) / 2 * W

def rankPolynomial (g m : ℝ) : ℝ := (2 * m - 1) * (g - 1)

def leadingSlope (W g m : ℝ) : ℝ := leadingDegree W m / rankPolynomial g m

theorem leading_degree_increment (W m : ℝ) :
    leadingDegree W (m + 1) - leadingDegree W m = m * W := by
  unfold leadingDegree
  ring

theorem rank_increment (g m : ℝ) :
    rankPolynomial g (m + 1) - rankPolynomial g m = 2 * (g - 1) := by
  unfold rankPolynomial
  ring

/-- An exact decomposition: slope is asymptotically linear, not exactly
proportional to m at each finite m. -/
theorem leading_slope_decomposition (W g m : ℝ)
    (hg : g ≠ 1) (hm : 2 * m - 1 ≠ 0) :
    leadingSlope W g m =
      W * m / (4 * (g - 1)) - W / (8 * (g - 1)) -
        W / (8 * (g - 1) * (2 * m - 1)) := by
  have hg' : g - 1 ≠ 0 := sub_ne_zero.mpr hg
  unfold leadingSlope leadingDegree rankPolynomial
  have hden : 8 * (g - 1) * (2 * m - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hg') hm
  have h4 : 4 * (g - 1) ≠ 0 := mul_ne_zero (by norm_num) hg'
  have h8 : 8 * (g - 1) ≠ 0 := mul_ne_zero (by norm_num) hg'
  have hmul : (2 * m - 1) * (g - 1) ≠ 0 := mul_ne_zero hm hg'
  apply mul_right_cancel₀ hden
  rw [sub_mul (W * m / (4 * (g - 1)) - W / (8 * (g - 1))),
    sub_mul (W * m / (4 * (g - 1))), div_mul_cancel₀ _ hden]
  have t1 : W * m / (4 * (g - 1)) * (8 * (g - 1) * (2 * m - 1)) =
      W * m * (2 * (2 * m - 1)) := by
    rw [show 8 * (g - 1) * (2 * m - 1) = (4 * (g - 1)) * (2 * (2 * m - 1)) by ring,
      ← mul_assoc, div_mul_cancel₀ _ h4]
  have t2 : W / (8 * (g - 1)) * (8 * (g - 1) * (2 * m - 1)) = W * (2 * m - 1) := by
    rw [← mul_assoc, div_mul_cancel₀ _ h8]
  have tl : m * (m - 1) / 2 * W / ((2 * m - 1) * (g - 1)) * (8 * (g - 1) * (2 * m - 1)) =
      m * (m - 1) / 2 * W * 8 := by
    rw [show 8 * (g - 1) * (2 * m - 1) = ((2 * m - 1) * (g - 1)) * 8 by ring,
      ← mul_assoc, div_mul_cancel₀ _ hmul]
  rw [t1, t2, tl]
  ring

theorem quadratic_degree_linear_slope_controls :
    leadingDegree 1 2 = 1 ∧ leadingDegree 1 4 = 6 ∧
    leadingSlope 1 2 2 = 1 / 3 ∧ leadingSlope 1 2 4 = 6 / 7 ∧
    leadingDegree 1 4 ≠ 2 * leadingDegree 1 2 ∧
    leadingSlope 1 2 4 ≠ 2 * leadingSlope 1 2 2 := by
  norm_num [leadingDegree, leadingSlope, rankPolynomial]

theorem average_does_not_bound_maximum :
    ((10 : ℝ) + (-10)) / 2 = 0 ∧ ¬ ((10 : ℝ) ≤ 0) := by
  norm_num

end Wave9Scaling

namespace Wave9Interfaces

open SharpMordellConjecture.Arithmetic.MilnorWood

variable {F : Type} [Field F]

/-- Zero satisfies the two clauses defining a pluriform, at every degree. -/
theorem zero_isPluriform (m : ℕ) (A : Subalgebra F F⸨X⸩) :
    IsPluriform m A 0 := by
  constructor
  · intro n hn
    simp
  · exact Submodule.zero_mem _

/-- The valuation test allows zero; the nonzero evaluation is a separate condition. -/
theorem zero_isIntegralForm (m : ℕ) (A : Subalgebra F F⸨X⸩)
    (v : AbsoluteValue F ℝ) : IsIntegralForm m A 0 v := by
  intro O hO
  refine ⟨0, Subfield.zero_mem _, ?_⟩
  simp

/-- An actual degree-zero positive control for the unmodified pluriform interface. -/
theorem one_isPluriform_degree_zero (A : Subalgebra F F⸨X⸩) :
    IsPluriform 0 A 1 := by
  constructor
  · intro n hn
    have hn0 : n ≠ 0 := ne_of_lt hn
    simp [hn0]
  · apply Submodule.subset_span
    refine ⟨fun i : Fin 0 => Fin.elim0 i, ?_⟩
    simp

/-- The spanning clause is exactly a product of derivatives; regularity at the
marked point must still be supplied. This lemma makes no curve-existence claim. -/
theorem derivative_power_isPluriform (m : ℕ) (A : Subalgebra F F⸨X⸩)
    (φ : A)
    (hregular : ∀ n < 0,
      ((LaurentSeries.derivative F φ.1) ^ m).coeff n = 0) :
    IsPluriform m A ((LaurentSeries.derivative F φ.1) ^ m) := by
  refine ⟨hregular, Submodule.subset_span ?_⟩
  refine ⟨fun _ : Fin m => φ, ?_⟩
  simp

/-- Raising an integral form to a tensor power costs the same power in the
logarithmic-derivative valuation test; no factorial is introduced. -/
theorem isIntegralForm_pow {m : ℕ} {A : Subalgebra F F⸨X⸩}
    {η : F⸨X⸩} {v : AbsoluteValue F ℝ}
    (hη : IsIntegralForm m A η v) (k : ℕ) :
    IsIntegralForm (m * k) A (η ^ k) v := by
  intro O hO
  rcases hη O hO with ⟨u, hu, hbound⟩
  refine ⟨u, hu, ?_⟩
  simpa only [map_pow, pow_mul] using
    (pow_le_pow_left₀ zero_le hbound k)

/-- Exact pointwise identity for the exponent in the archive's mass integral. -/
theorem power_mass_integrand {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (z : ℂ) :
    ‖z ^ k‖ₑ ^ (2 / ((m * k : ℕ) : ℝ)) =
      ‖z‖ₑ ^ (2 / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  rw [enorm_pow, ← ENNReal.rpow_natCast_mul]
  congr 1
  push_cast
  field_simp [hm0, hk0]

/-- Zero has mass at most one; 'unit mass' in this interface means ≤1, not =1. -/
theorem zero_hasUnitMass {m : ℕ} (hm : 0 < m)
    (A : Subalgebra F F⸨X⸩) (σ : F →+* ℂ) :
    HasUnitMass m A 0 σ := by
  have hexp : 0 < (2 : ℝ) / (m : ℝ) := by positivity
  refine ⟨0, 0, 1, one_ne_zero, ?_, ?_⟩
  · simp
  · simp [ENNReal.zero_rpow_of_pos hexp]

/-- Powers preserve the archive's mass bound exactly, using the same map φ. -/
theorem hasUnitMass_pow {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {A : Subalgebra F F⸨X⸩} {η : F⸨X⸩} {σ : F →+* ℂ}
    (hη : HasUnitMass m A η σ) :
    HasUnitMass (m * k) A (η ^ k) σ := by
  rcases hη with ⟨φ, a, b, hb, heq, hmass⟩
  refine ⟨φ, a ^ k, b ^ k, pow_ne_zero k hb, ?_, ?_⟩
  · simpa [mul_pow, pow_mul] using
      congrArg (fun z : F⸨X⸩ => z ^ k) heq
  · simp_rw [map_pow, ← div_pow, power_mass_integrand hm hk]
    exact hmass

/-- Negative control: all three local predicates can hold for zero, which is
nevertheless excluded from FormsLe by its separate evaluation hypothesis. -/
theorem zero_local_controls {m : ℕ} (hm : 0 < m)
    (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (σ : F →+* ℂ) :
    IsPluriform m A 0 ∧ IsIntegralForm m A 0 v ∧
      HasUnitMass m A 0 σ ∧ ¬ ((0 : F⸨X⸩).coeff 0 ≠ 0) := by
  exact ⟨zero_isPluriform m A, zero_isIntegralForm m A v,
    zero_hasUnitMass hm A σ, by simp⟩

variable [NumberField F]

/-- This is the raw place sum appearing in FormsLe; its definition has no /m. -/
def formLogValue (η : InfinitePlace F → F⸨X⸩)
    (θ : FinitePlace F → F⸨X⸩) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
    ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0))

theorem formsLe_mono {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hform : FormsLe m A h) (hle : h ≤ h') : FormsLe m A h' := by
  intro η θ hη hθ hfin
  exact (hform η θ hη hθ hfin).trans hle

/-- Dividing by positive m is an exact reformulation of the linear bound
FormsLe m A (m*h). It does not prove that this bound holds. -/
theorem formsLe_iff_normalized (m : ℕ) (hm : 0 < m)
    (A : Subalgebra F F⸨X⸩) (h : ℝ) :
    FormsLe m A ((m : ℝ) * h) ↔
      ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
        (∀ v, IsPluriform m A (η v) ∧ (η v).coeff 0 ≠ 0 ∧
          ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (η v) σ) →
        (∀ v, IsPluriform m A (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
          IsIntegralForm m A (θ v) v.1) →
        {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
          formLogValue η θ / (m : ℝ) ≤ h := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro hform η θ hη hθ hfin
    apply (div_le_iff₀ hm').2
    simpa [formLogValue, mul_comm] using hform η θ hη hθ hfin
  · intro hform η θ hη hθ hfin
    have hh := (div_le_iff₀ hm').1 (hform η θ hη hθ hfin)
    simpa [formLogValue, mul_comm] using hh

/-- A vacuity control: the predicates alone do not establish existence of
nonvanishing admissible forms. An actual curve argument must do that work. -/
theorem formsLe_of_no_nonzero_evaluation (m : ℕ)
    (A : Subalgebra F F⸨X⸩) (v₀ : InfinitePlace F)
    (hzero : ∀ η : F⸨X⸩, IsPluriform m A η → η.coeff 0 = 0)
    (h : ℝ) : FormsLe m A h := by
  intro η θ hη hθ hfin
  exact False.elim ((hη v₀).2.1 (hzero (η v₀) (hη v₀).1))

/-- Concrete m=2 control: a raw linear bound cannot be relabeled as an
unscaled bound. The division must actually be performed. -/
theorem raw_linear_bound_is_not_unscaled :
    (2 : ℝ) ≤ 2 * 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by
  norm_num


end Wave9Interfaces

end

#print axioms Wave9Nonarch.nonarch_det_bound
#print axioms Wave9Nonarch.log_loss_half
#print axioms Wave9Nonarch.log_loss_quarter
#print axioms Wave9Nonarch.dependentLoss_iff
#print axioms Wave9Nonarch.independentLoss_iff
#print axioms Wave9Nonarch.strict_real_separation
#print axioms Wave9Nonarch.rational_optima
#print axioms Wave9Nonarch.rational_strict_separation
#print axioms Wave9Nonarch.split_carrier_lifts_to_identity
#print axioms Wave9Nonarch.complex_twist_gram_determinant
#print axioms Wave9Nonarch.mixed_gram_determinant
#print axioms Wave9Nonarch.two_log_budget_controls
#print axioms Wave9Determinant.log_product_formula_finite
#print axioms Wave9Determinant.one_determinant_selected
#print axioms Wave9Determinant.intrinsic_volume_bound
#print axioms Wave9Scaling.pole_gaps
#print axioms Wave9Scaling.genus2_index_card
#print axioms Wave9Scaling.genus2_index_card_ge_two
#print axioms Wave9Scaling.genus2_four_counts
#print axioms Wave9Scaling.degree_three_extra_direction
#print axioms Wave9Scaling.genus2_jacobian_identity
#print axioms Wave9Scaling.rank_from_rr_and_vanishing
#print axioms Wave9Scaling.leading_degree_increment
#print axioms Wave9Scaling.rank_increment
#print axioms Wave9Scaling.leading_slope_decomposition
#print axioms Wave9Scaling.quadratic_degree_linear_slope_controls
#print axioms Wave9Scaling.average_does_not_bound_maximum
#print axioms Wave9Interfaces.zero_isPluriform
#print axioms Wave9Interfaces.zero_isIntegralForm
#print axioms Wave9Interfaces.one_isPluriform_degree_zero
#print axioms Wave9Interfaces.derivative_power_isPluriform
#print axioms Wave9Interfaces.isIntegralForm_pow
#print axioms Wave9Interfaces.power_mass_integrand
#print axioms Wave9Interfaces.zero_hasUnitMass
#print axioms Wave9Interfaces.hasUnitMass_pow
#print axioms Wave9Interfaces.zero_local_controls
#print axioms Wave9Interfaces.formsLe_mono
#print axioms Wave9Interfaces.formsLe_iff_normalized
#print axioms Wave9Interfaces.formsLe_of_no_nonzero_evaluation
#print axioms Wave9Interfaces.raw_linear_bound_is_not_unscaled
