import Mathlib
import SharpMordellConjecture

set_option maxHeartbeats 1600000

/-!
Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean

UNCOMPILED SOURCE.

This is a corrected obstruction and arithmetic certificate.
It is not a completion of the original Gate-A specification:
the requested constant-positive-ratio nonnegativity theorem is false.

The finite height model below is the logarithmic S-unit specialization
for S = {2, 3}. A multiplier is one pair of integer exponents,
representing the single rational number H = 2^m₂ * 3^m₃.

No concrete Laurent-series model of the elliptic curve is constructed
in this file. The final interface theorem uses the actual imported
IsMarkedDisc and IsDisc definitions.
-/

open scoped BigOperators LaurentSeries

namespace Wave8

namespace FiniteHeight

def multiplier (m₂ m₃ : ℤ) : ℚ :=
  (2 : ℚ) ^ m₂ * (3 : ℚ) ^ m₃

theorem multiplier_nonzero (m₂ m₃ : ℤ) :
    multiplier m₂ m₃ ≠ 0 := by
  have h : 0 < multiplier m₂ m₃ := by
    unfold multiplier
    positivity
  exact ne_of_gt h

theorem explicit_multipliers :
    multiplier (-2) 0 = (1 / 4 : ℚ) ∧
    multiplier (-2) (-2) = (1 / 36 : ℚ) := by
  norm_num [multiplier]

noncomputable def arch (a₂ a₃ : ℤ) : ℝ :=
  (a₂ : ℝ) * Real.log 2 + (a₃ : ℝ) * Real.log 3

noncomputable def gram (a₂ a₃ : ℤ) : ℝ :=
  2 * arch a₂ a₃

/--
The input exponents are the valuations of the selected local ratios.
The multiplier exponents are global, shared by both places.
All omitted primes have valuation zero.
-/
def HeightLe (a₂ a₃ : ℤ) (b : ℝ) : Prop :=
  ∃ (m₂ m₃ : ℤ) (α h₂ h₃ : ℝ),
    arch m₂ m₃ ≤ α ∧
    0 ≤ h₂ ∧
    0 ≤ h₃ ∧
    -((m₂ : ℝ) + (a₂ : ℝ)) ≤ h₂ ∧
    -((m₃ : ℝ) + (a₃ : ℝ)) ≤ h₃ ∧
    α + h₂ * Real.log 2 + h₃ * Real.log 3 ≤ b

private theorem log_two_pos :
    0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

private theorem log_three_pos :
    0 < Real.log (3 : ℝ) :=
  Real.log_pos (by norm_num)

/-- The exact finite-place product-formula minimum. -/
theorem height_iff (a₂ a₃ : ℤ) (b : ℝ) :
    HeightLe a₂ a₃ b ↔ -arch a₂ a₃ ≤ b := by
  constructor
  · rintro ⟨m₂, m₃, α, h₂, h₃, hα, _, _, hp₂, hp₃, hb⟩
    have h₂' :=
      mul_le_mul_of_nonneg_right hp₂ (le_of_lt log_two_pos)
    have h₃' :=
      mul_le_mul_of_nonneg_right hp₃ (le_of_lt log_three_pos)
    dsimp [arch] at hα ⊢
    linarith
  · intro hb
    refine ⟨-a₂, -a₃, -arch a₂ a₃, 0, 0,
      ?_, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · simp only [arch, Int.cast_neg]
      linarith
    · simp
    · simp
    · simpa using hb

/-- Constant q = 4, with global multiplier H = 1/4. -/
theorem constant_four_negative :
    HeightLe 2 0 (-2 * Real.log 2) ∧
      -2 * Real.log 2 < 0 := by
  constructor
  · apply (height_iff _ _ _).2
    norm_num [arch]
  · nlinarith [log_two_pos]

/-- The requested negative control already fails for constant q = 4. -/
theorem requested_constant_control_is_false :
    ¬ (∀ b : ℝ, HeightLe 2 0 b → 0 ≤ b) := by
  intro h
  exact (not_le_of_gt constant_four_negative.2)
    (h _ constant_four_negative.1)

/-- A correct nonnegative control when the constant ratio is at most one. -/
theorem constant_nonnegative_of_arch_nonpos
    (a₂ a₃ : ℤ) (b : ℝ)
    (hq : arch a₂ a₃ ≤ 0)
    (hb : HeightLe a₂ a₃ b) :
    0 ≤ b := by
  have hh := (height_iff a₂ a₃ b).1 hb
  linarith

/-- Ratios 4 at 2 and 9 at 3, with global multiplier H = 1/36. -/
theorem varying_negative :
    HeightLe 2 2 (-2 * Real.log 2 - 2 * Real.log 3) ∧
      -2 * Real.log 2 - 2 * Real.log 3 < 0 := by
  constructor
  · apply (height_iff _ _ _).2
    norm_num [arch]; linarith
  · nlinarith [log_two_pos, log_three_pos]

private theorem arch_nonneg
    {a₂ a₃ : ℤ} (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃) :
    0 ≤ arch a₂ a₃ := by
  have h₂r : (0 : ℝ) ≤ (a₂ : ℝ) := by
    exact_mod_cast h₂
  have h₃r : (0 : ℝ) ≤ (a₃ : ℝ) := by
    exact_mod_cast h₃
  exact add_nonneg
    (mul_nonneg h₂r (le_of_lt log_two_pos))
    (mul_nonneg h₃r (le_of_lt log_three_pos))

/--
Rank-one determinant core.

b = baseline lift exponents;
t = selected lift exponents;
r = vector exponents;
d = carrying exponents.

The same d is used with all twists in any application.
The inequalities d+r+t >= 0 express carried-vector integrality.
-/
theorem covolume_add_index_nonneg
    (b₂ b₃ t₂ t₃ r₂ r₃ d₂ d₃ : ℤ)
    (c δ z : ℝ)
    (_hd₂ : 0 ≤ d₂)
    (_hd₃ : 0 ≤ d₃)
    (hi₂ : 0 ≤ d₂ + r₂ + t₂)
    (hi₃ : 0 ≤ d₃ + r₃ + t₃)
    (hc : gram (b₂ + r₂) (b₃ + r₃) ≤ c)
    (hd : arch d₂ d₃ ≤ δ)
    (hz : HeightLe (2 * (b₂ - t₂)) (2 * (b₃ - t₃)) z) :
    0 ≤ c + 2 * δ + z := by
  have hp := arch_nonneg hi₂ hi₃
  have hh := (height_iff _ _ _).1 hz
  simp only [gram, arch, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat] at hc hd hp hh
  nlinarith

/--
The intrinsic determinant bound dominates the negative volume gain.
k denotes the exponents of a basis of the chosen intrinsic lattice.
-/
theorem intrinsic_comparison
    (b₂ b₃ t₂ t₃ k₂ k₃ : ℤ) (z : ℝ)
    (hi₂ : 0 ≤ k₂ + t₂)
    (hi₃ : 0 ≤ k₃ + t₃)
    (hz : HeightLe (2 * (b₂ - t₂)) (2 * (b₃ - t₃)) z) :
    gram (k₂ + t₂) (k₃ + t₃) ≤
        gram (k₂ + b₂) (k₃ + b₃) + z ∧
      0 ≤ gram (k₂ + b₂) (k₃ + b₃) + z := by
  have hp := arch_nonneg hi₂ hi₃
  have hh := (height_iff _ _ _).1 hz
  simp only [gram, arch, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat] at hp hh ⊢
  constructor <;> nlinarith

/-- Explicit integral lifts 6, 3, 2. -/
def liftZ (ξ : Fin 3) (v : ℤ) : ℤ :=
  (if ξ = 0 then 6 else if ξ = 1 then 3 else 2) * v

def liftQ (ξ : Fin 3) (v : ℚ) : ℚ :=
  (if ξ = 0 then 6 else if ξ = 1 then 3 else 2) * v

theorem lift_integral (ξ : Fin 3) (v : ℤ) :
    liftQ ξ (v : ℚ) = (liftZ ξ v : ℚ) := by
  fin_cases ξ <;> simp [liftQ, liftZ]

theorem lift_injective (ξ : Fin 3) :
    Function.Injective (liftQ ξ) := by
  intro x y h
  fin_cases ξ <;> simp [liftQ] at h <;> linarith

theorem intrinsic_witness_equality :
    gram 1 1 + 2 * (0 : ℝ) +
      (-2 * Real.log 2 - 2 * Real.log 3) = 0 := by
  norm_num [gram, arch]; ring

theorem intrinsic_witness_core :
    0 ≤ gram 1 1 + 2 * (0 : ℝ) +
      (-2 * Real.log 2 - 2 * Real.log 3) := by
  have hz := varying_negative.1
  exact covolume_add_index_nonneg
    1 1 0 0 0 0 0 0
    (gram 1 1) 0 (-2 * Real.log 2 - 2 * Real.log 3)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num [arch])
    (by simpa using hz)

end FiniteHeight

namespace FormalJets

def rhoInert (p : ℚ) : ℚ :=
  1 / (p ^ 2 - 1)

def rhoSplit (p : ℚ) : ℚ :=
  1 / (p - 1)

def gain (p ρ : ℚ) : ℚ :=
  1 / (p - 1) - ρ

theorem exact_rho_values :
    rhoInert 3 = 1 / 8 ∧
    rhoInert 7 = 1 / 48 ∧
    rhoInert 11 = 1 / 120 ∧
    rhoInert 19 = 1 / 360 ∧
    rhoSplit 5 = 1 / 4 ∧
    rhoSplit 13 = 1 / 12 := by
  norm_num [rhoInert, rhoSplit]

theorem exact_gain_values :
    gain 3 (rhoInert 3) = 3 / 8 ∧
    gain 7 (rhoInert 7) = 7 / 48 ∧
    gain 11 (rhoInert 11) = 11 / 120 ∧
    gain 19 (rhoInert 19) = 19 / 360 ∧
    gain 5 (rhoSplit 5) = 0 ∧
    gain 13 (rhoSplit 13) = 0 := by
  norm_num [gain, rhoInert, rhoSplit]

/-- Coefficient form of the formal Hurwitz jet matrix. -/
noncomputable def jetMatrix (N : ℕ) (T : PowerSeries ℚ) :
    Matrix (Fin N) (Fin N) ℚ :=
  fun i j =>
    (i.val.factorial : ℚ) *
      PowerSeries.coeff i.val (T ^ j.val)

/--
Every normalized parameter can be written X*U with constantCoeff U = 1.
The determinant is independent of the higher coefficients of U.
-/
theorem complete_jet_determinant
    (N : ℕ) (U : PowerSeries ℚ)
    (hU : PowerSeries.constantCoeff U = 1) :
    (jetMatrix N (PowerSeries.X * U)).det =
      ∏ i : Fin N, (i.val.factorial : ℚ) := by
  have htri :
      (jetMatrix N (PowerSeries.X * U)).IsLowerTriangular := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) :=
      Nat.not_le_of_gt hlt
    simp [jetMatrix, mul_pow,
      PowerSeries.coeff_X_pow_mul', hnot]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_congr rfl
  intro i hi
  simp [jetMatrix, mul_pow, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]

end FormalJets

namespace CurveArithmetic

def basePoint : ℚ × ℚ := (-1, 1)

def doubleAffine (P : ℚ × ℚ) : ℚ × ℚ :=
  let m := (3 * P.1 ^ 2 - 2) / (2 * P.2)
  let x := m ^ 2 - 2 * P.1
  (x, m * (P.1 - x) - P.2)

def addAffine (P R : ℚ × ℚ) : ℚ × ℚ :=
  let m := (R.2 - P.2) / (R.1 - P.1)
  let x := m ^ 2 - P.1 - R.1
  (x, m * (P.1 - x) - P.2)

def point2 : ℚ × ℚ :=
  (9 / 4, -21 / 8)

def point4 : ℚ × ℚ :=
  (12769 / 84 ^ 2, 900271 / 84 ^ 3)

def point8 : ℚ × ℚ :=
  (68970122119586689 / 151245528 ^ 2,
   -15996928681879073722729151 / 151245528 ^ 3)

def d12 : ℕ :=
  2316186053639990532

def a12 : ℤ :=
  113430878631471464907295822495116028129

def b12 : ℤ :=
  1205378180937915135356751930894986712177521991851642093009

def point12 : ℚ × ℚ :=
  ((a12 : ℚ) / (d12 : ℚ) ^ 2,
   (b12 : ℚ) / (d12 : ℚ) ^ 3)

def OnCurve (P : ℚ × ℚ) : Prop :=
  P.2 ^ 2 = P.1 ^ 3 - 2 * P.1

theorem basePoint_onCurve :
    OnCurve basePoint := by
  norm_num [OnCurve, basePoint]

theorem double_basePoint :
    doubleAffine basePoint = point2 := by
  apply Prod.ext <;>
    norm_num [doubleAffine, basePoint, point2]

theorem double_point2 :
    doubleAffine point2 = point4 := by
  apply Prod.ext <;>
    norm_num [doubleAffine, point2, point4]

theorem double_point4 :
    doubleAffine point4 = point8 := by
  apply Prod.ext <;>
    norm_num [doubleAffine, point4, point8]

theorem point4_point8_nonvertical :
    point4.1 ≠ point8.1 := by
  norm_num [point4, point8]

theorem add_point4_point8 :
    addAffine point4 point8 = point12 := by
  apply Prod.ext <;>
    norm_num [addAffine, point4, point8, point12,
      a12, b12, d12]

theorem point12_integer_equation :
    b12 ^ 2 = a12 ^ 3 - 2 * a12 * (d12 : ℤ) ^ 4 := by
  norm_num [a12, b12, d12]

theorem point12_onCurve :
    OnCurve point12 := by
  norm_num [OnCurve, point12, a12, b12, d12]

theorem discriminant_value :
    (-16 : ℤ) * (4 * (-2) ^ 3) = 512 := by
  norm_num

theorem d12_factorization :
    d12 =
      2 ^ 2 * 3 ^ 2 * 7 * 11 * 13 * 23 * 47 *
        239 * 359 * 577 * 1201 := by
  norm_num [d12]

/-- Exact exponent certificate expressed using divisibility. -/
def ExactExponent (p e d : ℕ) : Prop :=
  p ^ e ∣ d ∧ ¬ p ^ (e + 1) ∣ d

theorem denominator_exponents :
    ExactExponent 3 1 84 ∧
    ExactExponent 7 1 84 ∧
    ExactExponent 3 1 151245528 ∧
    ExactExponent 7 1 151245528 ∧
    ExactExponent 2 2 d12 ∧
    ExactExponent 3 2 d12 ∧
    ExactExponent 7 1 d12 ∧
    ExactExponent 11 1 d12 ∧
    ExactExponent 23 1 d12 ∧
    ExactExponent 47 1 d12 := by
  norm_num [ExactExponent, d12]

end CurveArithmetic

namespace ArchiveInterface

open SharpMordellConjecture.Arithmetic.MilnorWood

/--
This theorem uses the imported definitions directly.
It does not introduce a replacement curve or disc structure.
-/
theorem markedDisc_isDisc
    {F E : Type}
    [Field F] [Field E] [Algebra F E]
    {g n : ℕ}
    {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ}
    {ι : A →ₐ[F] E⸨X⸩}
    {μ : E}
    (h : IsMarkedDisc g χ v ι μ) :
    IsDisc g v ι μ := by
  classical
  rcases h with ⟨hμ, hlead, hw⟩
  refine ⟨hμ, hlead, ?_⟩
  intro k hk
  rcases hw k hk with ⟨c, f, hf, ho, hl, hi, hmarked⟩
  refine ⟨f, ?_, ho, hl, hi⟩
  rw [hf]
  change
    (∑ a ∈ c.support, c a • ι a) ∈
      Submodule.span E (Set.range ι)
  exact Submodule.sum_mem _ fun a ha =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end ArchiveInterface

end Wave8

#print axioms Wave8.FiniteHeight.multiplier_nonzero
#print axioms Wave8.FiniteHeight.explicit_multipliers
#print axioms Wave8.FiniteHeight.height_iff
#print axioms Wave8.FiniteHeight.constant_four_negative
#print axioms Wave8.FiniteHeight.requested_constant_control_is_false
#print axioms Wave8.FiniteHeight.constant_nonnegative_of_arch_nonpos
#print axioms Wave8.FiniteHeight.varying_negative
#print axioms Wave8.FiniteHeight.covolume_add_index_nonneg
#print axioms Wave8.FiniteHeight.intrinsic_comparison
#print axioms Wave8.FiniteHeight.lift_integral
#print axioms Wave8.FiniteHeight.lift_injective
#print axioms Wave8.FiniteHeight.intrinsic_witness_equality
#print axioms Wave8.FiniteHeight.intrinsic_witness_core
#print axioms Wave8.FormalJets.exact_rho_values
#print axioms Wave8.FormalJets.exact_gain_values
#print axioms Wave8.FormalJets.complete_jet_determinant
#print axioms Wave8.CurveArithmetic.basePoint_onCurve
#print axioms Wave8.CurveArithmetic.double_basePoint
#print axioms Wave8.CurveArithmetic.double_point2
#print axioms Wave8.CurveArithmetic.double_point4
#print axioms Wave8.CurveArithmetic.point4_point8_nonvertical
#print axioms Wave8.CurveArithmetic.add_point4_point8
#print axioms Wave8.CurveArithmetic.point12_integer_equation
#print axioms Wave8.CurveArithmetic.point12_onCurve
#print axioms Wave8.CurveArithmetic.discriminant_value
#print axioms Wave8.CurveArithmetic.d12_factorization
#print axioms Wave8.CurveArithmetic.denominator_exponents
#print axioms Wave8.ArchiveInterface.markedDisc_isDisc
