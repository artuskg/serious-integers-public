import Mathlib
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Wave8Wall3


def e11 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

theorem e11_invariants : e11.c₄ = 496 ∧ e11.Δ = -161051 := by
  norm_num [e11, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

def e11Mod (p : ℕ) : WeierstrassCurve (ZMod p) :=
  e11.map (Int.castRingHom (ZMod p))

def affinePoints (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun q : ZMod p × ZMod p =>
    q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1 ^ 2 - 10 * q.1 - 20)

theorem mem_affinePoints (p : ℕ) [NeZero p] (q : ZMod p × ZMod p) :
    q ∈ affinePoints p ↔ (e11Mod p).toAffine.Equation q.1 q.2 := by
  simp [affinePoints, WeierstrassCurve.Affine.equation_iff, e11Mod,
    e11, WeierstrassCurve.map, sub_eq_add_neg]

def affineCount (p : ℕ) [NeZero p] : ℕ := (affinePoints p).card

theorem e11_affine_count5 : affineCount 5 = 4 := by decide

theorem e11_affine_count7 : affineCount 7 = 9 := by decide

theorem e11_affine_count13 : affineCount 13 = 9 := by decide

theorem e11_affine_count19 : affineCount 19 = 19 := by decide

/-- Trace values obtained from one point at infinity and the exact affine counts. -/
theorem e11_trace_controls :
    (5 : ℤ) + 1 - ((affineCount 5 : ℤ) + 1) = 1 ∧
    (7 : ℤ) + 1 - ((affineCount 7 : ℤ) + 1) = -2 ∧
    (13 : ℤ) + 1 - ((affineCount 13 : ℤ) + 1) = 4 ∧
    (19 : ℤ) + 1 - ((affineCount 19 : ℤ) + 1) = 0 := by
  norm_num [e11_affine_count5, e11_affine_count7,
    e11_affine_count13, e11_affine_count19]


/-- The exact second-order Honda model, not the coefficients in an arbitrary parameter. -/
def honda (p : ℕ) (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | n + 2 => a * honda p a (n + 1) - (p : ℤ) * honda p a n

theorem honda_mod (p : ℕ) (a : ℤ) (n : ℕ) :
    (honda p a n : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [honda]
  | one => simp [honda]
  | more n hn hn1 =>
      simp [honda, hn1, pow_succ, mul_comm]

theorem honda_not_dvd (p : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) : ¬ (p : ℤ) ∣ honda p a n := by
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
  intro hn
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (honda p a n) p).2 hn
  rw [honda_mod] at hz
  exact pow_ne_zero n ha0 hz

theorem honda_padicValInt_zero (p : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) : padicValInt p (honda p a n) = 0 := by
  exact padicValInt.eq_zero_of_not_dvd (honda_not_dvd p a ha n)

theorem honda_supersingular_divisibility (p : ℕ) (a : ℤ)
    (ha : (p : ℤ) ∣ a) (n : ℕ) :
    (p : ℤ) ^ ((n + 1) / 2) ∣ honda p a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [honda]
  | one => simpa [honda] using ha
  | more n hn hn1 =>
      have he : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      have hle : (n + 1) / 2 ≤ (n + 1 + 1) / 2 := by omega
      have hd : (p : ℤ) ^ ((n + 1) / 2) ∣ honda p a (n + 1) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hle) hn1
      have hleft : (p : ℤ) ^ ((n + 1) / 2 + 1) ∣ a * honda p a (n + 1) := by
        simpa [pow_succ, mul_comm] using mul_dvd_mul ha hd
      have hright : (p : ℤ) ^ ((n + 1) / 2 + 1) ∣ (p : ℤ) * honda p a n := by
        simpa [pow_succ, mul_comm] using mul_dvd_mul (dvd_refl (p : ℤ)) hn
      simpa [honda, he] using dvd_sub hleft hright

theorem honda_matched_residual (p : ℕ) (a : ℤ) :
    honda p a 2 - a * honda p a 1 = -(p : ℤ) := by
  simp [honda]

theorem honda_separation (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hab : (a : ZMod p) ≠ (b : ZMod p)) :
    ¬ (p : ℤ) ∣ honda p a 2 - b * honda p a 1 := by
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (honda p a 2 - b * honda p a 1) p).2 hd
  have hfac : (a : ZMod p) * ((a : ZMod p) - (b : ZMod p)) = 0 := by
    simpa [honda, mul_sub, mul_comm] using hz
  exact (sub_ne_zero.mpr hab) ((mul_eq_zero.mp hfac).resolve_left ha0)

theorem twist_separation_at_5 : ¬ (5 : ℤ) ∣ honda 5 1 2 - (-1) * honda 5 1 1 := by
  norm_num [honda]

theorem twist_separation_at_7 : ¬ (7 : ℤ) ∣ honda 7 (-2) 2 - 2 * honda 7 (-2) 1 := by
  norm_num [honda]

theorem twist_separation_at_13 : ¬ (13 : ℤ) ∣ honda 13 4 2 - (-4) * honda 13 4 1 := by
  norm_num [honda]


/-- Normalized quantities retaining the logarithmic factor in the source balance. -/
def normalizedDefect (A f m k b L E : ℝ) : ℝ := A * f * (m / k) * b * L + E

def normalizedBudget (f a L m k : ℝ) : ℝ := f * a * L ^ 3 / (m * k)

/-- Necessary source-scale balance. The remainder E is retained, not silently omitted. -/
theorem defect_balance_exact (A f a b x m k L E : ℝ)
    (hf : 0 < f) (hb : 0 < b) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (ha : a = x * b)
    (h : normalizedDefect A f m k b L E ≤ normalizedBudget f a L m k) :
    A * m ^ 2 + E * m * k / (f * b * L) ≤ x * L ^ 2 := by
  dsimp [normalizedDefect, normalizedBudget] at h
  rw [ha] at h
  have hmk : 0 < m * k := mul_pos hm hk
  have hfbL : 0 < f * b * L := mul_pos (mul_pos hf hb) hL
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hmul := (le_div_iff₀ hmk).mp h
  have heq : (A * f * (m / k) * b * L + E) * (m * k) =
      (A * m ^ 2) * (f * b * L) + E * m * k := by
    field_simp
  rw [heq] at hmul
  apply (mul_le_mul_iff_right₀ hfbL).mp
  convert hmul using 1 <;> field_simp

/-- Dropping a nonnegative remainder loses no valid necessary upper bound. -/
theorem defect_balance_necessary (A f a b x m k L E : ℝ)
    (hf : 0 < f) (hb : 0 < b) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (hE : 0 ≤ E) (ha : a = x * b)
    (h : normalizedDefect A f m k b L E ≤ normalizedBudget f a L m k) :
    A * m ^ 2 ≤ x * L ^ 2 := by
  have he := defect_balance_exact A f a b x m k L E hf hb hm hk hL ha h
  have hn : 0 ≤ E * m * k / (f * b * L) := by positivity
  linarith

/-- A genuine square-root bound needs a separate bound on the logarithmic ratio. -/
theorem defect_balance_uniform (A f a b x m k L E C : ℝ)
    (hA : 0 < A) (hf : 0 < f) (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (hL : 0 < L) (hE : 0 ≤ E) (hx : 0 ≤ x) (ha : a = x * b)
    (hlog : L ^ 2 ≤ A * C)
    (h : normalizedDefect A f m k b L E ≤ normalizedBudget f a L m k) :
    m ^ 2 ≤ C * x := by
  have hn := defect_balance_necessary A f a b x m k L E hf hb hm hk hL hE ha h
  have hc := mul_le_mul_of_nonneg_left hlog hx
  nlinarith

/-- A logarithmic boundary family with the actual relation L = log b. -/
theorem logarithmic_boundary_feasible (L : ℝ) (_hL : 0 < L) :
    Real.log (Real.exp L) = L ∧
    normalizedDefect 1 1 L 1 (Real.exp L) L 0 =
      normalizedBudget 1 (Real.exp L) L L 1 := by
  constructor
  · exact Real.log_exp L
  · dsimp [normalizedDefect, normalizedBudget]
    field_simp
    ring

/-- The logarithmic balance alone does not force m ≤ 2 sqrt(x). -/
theorem normalized_constant_two_counterexample :
    Real.log (Real.exp (3 : ℝ)) = 3 ∧
    normalizedDefect 1 1 3 1 (Real.exp 3) 3 0 ≤
      normalizedBudget 1 (Real.exp 3) 3 3 1 ∧
    ¬ (3 : ℝ) ^ 2 ≤ 4 * 1 := by
  constructor
  · exact Real.log_exp 3
  constructor
  · dsimp [normalizedDefect, normalizedBudget]
    ring_nf
    rfl
  · norm_num

/-- Above the actual logarithmic boundary the same tuple fails. -/
theorem normalized_above_boundary_infeasible :
    ¬ normalizedDefect 1 1 4 1 (Real.exp 3) 3 0 ≤
      normalizedBudget 1 (Real.exp 3) 3 4 1 := by
  dsimp [normalizedDefect, normalizedBudget]
  have hp := Real.exp_pos (3 : ℝ)
  norm_num
  nlinarith

/-- The square-root consequence retains the logarithmic factor. -/
theorem sqrt_scale_of_logarithmic_balance (A x m L : ℝ)
    (hA : 0 < A) (h : A * m ^ 2 ≤ x * L ^ 2) :
    m ≤ Real.sqrt (x * L ^ 2 / A) := by
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hA).2
  nlinarith

/-- An exact positive control with L = log b for both comparisons. -/
theorem coupled_square_root_boundary_feasible :
    Real.log (Real.exp (1 : ℝ)) = 1 ∧
    normalizedDefect 1 1 2 1 (Real.exp 1) 1 0 =
      normalizedBudget 1 (4 * Real.exp 1) 1 2 1 ∧
    (1 : ℝ) * (3 - 3 * 1) ≤ 1 * (3 - 2 * 2 + 1) + 2 * 0 ∧
    (2 : ℝ) ^ 2 = 4 := by
  constructor
  · exact Real.log_exp 1
  constructor
  · dsimp [normalizedDefect, normalizedBudget]
    ring
  · norm_num

/-- In the main comparison, losing rank is favorable when M and L are nonnegative. -/
theorem favorable_rank_cancellation (d n M m R L δ : ℝ)
    (hnd : n ≤ d) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (h : d * (M - 3 * L) ≤ n * (M - m * R + L) + 2 * δ) :
    n * m * R ≤ 4 * d * L + 2 * δ := by
  have h1 : n * M ≤ d * M := mul_le_mul_of_nonneg_right hnd hM
  have h2 : n * L ≤ d * L := mul_le_mul_of_nonneg_right hnd hL
  nlinarith

/-- Direct use of the archive's Statement, never its unfinished theorem. -/
theorem erh_completion_no_offline_zero (h : ExtendedRiemannHypothesis.Statement)
    (F : Type) [Field F] [NumberField F] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → Z s ≠ 0) := by
  obtain ⟨Z, hZ, heq, hzeros⟩ := h F
  refine ⟨Z, hZ, heq, ?_⟩
  intro s hs hne hz
  exact hne (hzeros s hs hz)

/-- Positive control: the critical line has the exact real part allowed by Statement. -/
theorem critical_line_positive_control (γ : ℝ) :
    0 < ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I).re ∧
    ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I).re = 1 / 2 := by
  norm_num

/-- Moving the zero-free boundary left crosses every critical-line zero. -/
theorem zero_crossing_scale (Z : ℂ → ℂ) (γ η : ℝ) (hη : 0 < η)
    (hzero : Z ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0)
    (hfree : ∀ s : ℂ, 1 / 2 - η < s.re → Z s ≠ 0) : False := by
  apply hfree ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) _ hzero
  norm_num
  linarith

/-- Negative control away from the line, derived from the actual archive predicate. -/
theorem erh_shifted_line_negative_control (h : ExtendedRiemannHypothesis.Statement)
    (F : Type) [Field F] [NumberField F] (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ γ : ℝ, Z ((1 / 2 - (η : ℂ)) + (γ : ℂ) * Complex.I) ≠ 0) := by
  obtain ⟨Z, hZ, heq, hnz⟩ := erh_completion_no_offline_zero h F
  refine ⟨Z, hZ, heq, ?_⟩
  intro γ
  apply hnz
  · norm_num
    linarith
  · norm_num
    linarith

theorem honda_supersingular_19 :
    honda 19 0 1 = 0 ∧ honda 19 0 2 = -19 ∧
    honda 19 0 3 = 0 ∧ honda 19 0 4 = 361 := by
  norm_num [honda]


/-- A nonpositive oscillatory function; its Mellin calculation is separate. -/
def oneSidedExample (x : ℝ) : ℝ :=
  -(2 + Real.cos (Real.log x)) / Real.sqrt x

theorem oneSidedExample_nonpos (x : ℝ) : oneSidedExample x ≤ 0 := by
  dsimp [oneSidedExample]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [Real.neg_one_le_cos (Real.log x)]
  · exact Real.sqrt_nonneg x

end Wave8Wall3

#print axioms Wave8Wall3.e11_invariants
#print axioms Wave8Wall3.mem_affinePoints
#print axioms Wave8Wall3.e11_affine_count5
#print axioms Wave8Wall3.e11_affine_count7
#print axioms Wave8Wall3.e11_affine_count13
#print axioms Wave8Wall3.e11_affine_count19
#print axioms Wave8Wall3.e11_trace_controls
#print axioms Wave8Wall3.honda_mod
#print axioms Wave8Wall3.honda_not_dvd
#print axioms Wave8Wall3.honda_padicValInt_zero
#print axioms Wave8Wall3.honda_supersingular_divisibility
#print axioms Wave8Wall3.honda_matched_residual
#print axioms Wave8Wall3.honda_separation
#print axioms Wave8Wall3.twist_separation_at_5
#print axioms Wave8Wall3.twist_separation_at_7
#print axioms Wave8Wall3.twist_separation_at_13
#print axioms Wave8Wall3.defect_balance_exact
#print axioms Wave8Wall3.defect_balance_necessary
#print axioms Wave8Wall3.defect_balance_uniform
#print axioms Wave8Wall3.logarithmic_boundary_feasible
#print axioms Wave8Wall3.normalized_constant_two_counterexample
#print axioms Wave8Wall3.normalized_above_boundary_infeasible
#print axioms Wave8Wall3.sqrt_scale_of_logarithmic_balance
#print axioms Wave8Wall3.coupled_square_root_boundary_feasible
#print axioms Wave8Wall3.favorable_rank_cancellation
#print axioms Wave8Wall3.erh_completion_no_offline_zero
#print axioms Wave8Wall3.critical_line_positive_control
#print axioms Wave8Wall3.zero_crossing_scale
#print axioms Wave8Wall3.erh_shifted_line_negative_control
#print axioms Wave8Wall3.honda_supersingular_19
#print axioms Wave8Wall3.oneSidedExample_nonpos
