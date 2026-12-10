import Mathlib
import ArtinHolomorphy
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

open scoped BigOperators

/- W6-03. Exact finite character tables, induction-row lattice, concrete
   quadratic-residue Gram certificates, and the unmodified Artin HasProd API.
   No compiler was available. The finite-table identification with actual A5
   inductions and the selected Frobenius classes is checked by the accompanying
   exact Python programs, not constructed as Galois representations here.
   Imported statement proof placeholders are never invoked. -/

namespace Wave6A5Table

noncomputable section

/-- The five conjugacy classes in the usual A5 character table.
The five-cycle labels are chosen so chi3a(c5a)=(1+sqrt(5))/2. -/
inductive FiveClass where
  | e | c2 | c3 | c5a | c5b
  deriving DecidableEq

instance : Fintype FiveClass where
  elems := {FiveClass.e, FiveClass.c2, FiveClass.c3, FiveClass.c5a, FiveClass.c5b}
  complete x := by cases x <;> simp

open FiveClass

def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_relation : phi ^ 2 = phi + 1 := by
  have hs : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi
  nlinarith

theorem phi_bounds : 1 < phi ∧ phi < (13 : ℝ) / 8 := by
  have hs : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

def chi1 : FiveClass → ℝ := fun _ => 1

def chi3a : FiveClass → ℝ
  | e => 3
  | c2 => -1
  | c3 => 0
  | c5a => phi
  | c5b => 1 - phi

def chi3b : FiveClass → ℝ
  | e => 3
  | c2 => -1
  | c3 => 0
  | c5a => 1 - phi
  | c5b => phi

def chi4 : FiveClass → ℝ
  | e => 4
  | c2 => 0
  | c3 => 1
  | c5a => -1
  | c5b => -1

def chi5 : FiveClass → ℝ
  | e => 5
  | c2 => 1
  | c3 => -1
  | c5a => 0
  | c5b => 0

/-- Class of the square of an element. -/
def squareClass : FiveClass → FiveClass
  | e => e
  | c2 => e
  | c3 => c3
  | c5a => c5b
  | c5b => c5a

def tensorChar (f g : FiveClass → ℝ) : FiveClass → ℝ := fun k => f k * g k

def symSquareChar (f : FiveClass → ℝ) : FiveClass → ℝ :=
  fun k => (f k ^ 2 + f (squareClass k)) / 2

def exteriorSquareChar (f : FiveClass → ℝ) : FiveClass → ℝ :=
  fun k => (f k ^ 2 - f (squareClass k)) / 2

theorem tensor_self (k : FiveClass) :
    tensorChar chi3a chi3a k = chi1 k + chi3a k + chi5 k := by
  have hp := phi_relation
  cases k <;> norm_num [tensorChar, chi1, chi3a, chi5] <;> nlinarith

theorem tensor_cross (k : FiveClass) :
    tensorChar chi3a chi3b k = chi4 k + chi5 k := by
  have hp := phi_relation
  cases k <;> norm_num [tensorChar, chi3a, chi3b, chi4, chi5] <;> nlinarith

theorem sym_square (k : FiveClass) :
    symSquareChar chi3a k = chi1 k + chi5 k := by
  have hp := phi_relation
  cases k <;> norm_num [symSquareChar, squareClass, chi1, chi3a, chi5] <;> nlinarith

theorem exterior_square (k : FiveClass) :
    exteriorSquareChar chi3a k = chi3a k := by
  have hp := phi_relation
  cases k <;> norm_num [exteriorSquareChar, squareClass, chi3a] <;> nlinarith

def sumChar (k : FiveClass) : ℝ := chi1 k + chi3a k + chi3b k + chi4 k + chi5 k

/-- Exact nonnegative irreducible multiplicities in the square of the sum of all irreps. -/
theorem sum_tensor_square (k : FiveClass) :
    sumChar k ^ 2 = 5 * chi1 k + 13 * chi3a k + 13 * chi3b k +
      17 * chi4 k + 21 * chi5 k := by
  cases k <;> norm_num [sumChar, chi1, chi3a, chi3b, chi4, chi5] <;> ring

/-- Uniform rational weight floor used for nonzero prime rows in the Gram matrix. -/
theorem chi3a_sq_lower (k : FiveClass) (hk : k ≠ c3) :
    (3 : ℝ) / 8 ≤ chi3a k ^ 2 := by
  have hp := phi_relation
  have hl := phi_bounds.1
  have hu := phi_bounds.2
  cases k <;> norm_num [chi3a] at * <;> nlinarith

/-- Positive witness at the class with the smallest nonzero squared character value. -/
theorem smallest_weight_positive :
    (3 : ℝ) / 8 < chi3a c5b ^ 2 := by
  have hp := phi_relation
  have hu := phi_bounds.2
  change (3 : ℝ) / 8 < (1 - phi) ^ 2
  nlinarith

/-- The c3 exclusion is necessary: this actual character class has zero weight. -/
theorem zero_weight_negative_witness :
    chi3a c3 ^ 2 = 0 ∧ ¬ ((3 : ℝ) / 8 ≤ chi3a c3 ^ 2) := by
  norm_num [chi3a]

/-- The two three-dimensional constituents cannot be swapped in the self-tensor formula. -/
theorem wrong_tensor_negative_witness :
    tensorChar chi3a chi3a c5a ≠ chi1 c5a + chi3b c5a + chi5 c5a := by
  have hp := phi_relation
  have hl := phi_bounds.1
  norm_num [tensorChar, chi1, chi3a, chi3b, chi5]
  intro heq
  nlinarith

/-- A positive cross-tensor witness includes both nontrivial constituents already at identity. -/
theorem tensor_degree_positive_witness :
    tensorChar chi3a chi3b e = 9 ∧ chi4 e + chi5 e = 9 := by
  norm_num [tensorChar, chi3a, chi3b, chi4, chi5]

/-- Omitting the trivial constituent is detected at identity. -/
theorem missing_trivial_negative_witness :
    tensorChar chi3a chi3a e ≠ chi3a e + chi5 e := by
  norm_num [tensorChar, chi3a, chi5]

def unramifiedEuler (k : FiveClass) (z : ℂ) : ℂ :=
  1 - (chi3a k : ℂ) * z + (chi3a k : ℂ) * z ^ 2 - z ^ 3

theorem unramified_euler_witnesses (k : FiveClass) :
    unramifiedEuler k 0 = 1 ∧ unramifiedEuler k 1 = 0 ∧
      unramifiedEuler k ≠ (fun _ => (0 : ℂ)) := by
  refine ⟨by simp [unramifiedEuler], by simp [unramifiedEuler], ?_⟩
  intro h
  have hz := congrFun h (0 : ℂ)
  norm_num [unramifiedEuler] at hz

theorem coefficient_square_tensor_mismatch :
    (symSquareChar chi3a c2) ^ 2 = 4 ∧
      symSquareChar (tensorChar chi3a chi3a) c2 = 5 := by
  norm_num [symSquareChar, tensorChar, squareClass, chi3a]

end
end Wave6A5Table

namespace Wave6BrauerMass

/- Columns are [1, 3a, 3b, 4, 5]. Rows are, in order:
   1; C2 triv, sign; C3 triv, nontriv; C5 triv, a, b;
   V4 triv, nontriv; S3 triv, sign; D5 triv, sign;
   A4 triv, nontriv; A5 triv.
   Conjugate linear characters with the same induction share one row.
   The A5 trivial row is included, so allowing H = G changes no optimum.
   The independent exact Python enumeration binds these 17 rows to all
   159 linear characters on all 59 actual permutation subgroups of A5.
-/
def inductionRows : Matrix (Fin 17) (Fin 5) ℤ :=
  ![![1, 3, 3, 4, 5], ![1, 1, 1, 2, 3], ![0, 2, 2, 2, 2],
    ![1, 1, 1, 2, 1], ![0, 1, 1, 1, 2], ![1, 1, 1, 0, 1],
    ![0, 1, 0, 1, 1], ![0, 0, 1, 1, 1], ![1, 0, 0, 1, 2],
    ![0, 1, 1, 1, 1], ![1, 0, 0, 1, 1], ![0, 1, 1, 1, 0],
    ![1, 0, 0, 0, 1], ![0, 1, 1, 0, 0], ![1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]]

def target : Fin 5 → ℤ := ![0, 1, 0, 0, 0]

def dualRow (i : Fin 17) : ℤ :=
  inductionRows i 1 - inductionRows i 2 - inductionRows i 3

theorem dual_row_bounds : ∀ i : Fin 17, -4 ≤ dualRow i ∧ dualRow i ≤ 0 := by
  decide

def negativeMass (c : Fin 17 → ℤ) : ℤ := ∑ i, max (-c i) 0

def represents (c : Fin 17 → ℤ) : Prop :=
  ∀ k : Fin 5, ∑ i, c i * inductionRows i k = target k

theorem dual_term_bound (c d : ℤ) (hd : -4 ≤ d ∧ d ≤ 0) :
    c * d ≤ 4 * max (-c) 0 := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_right (by omega : -c ≤ 0)]
    simpa using mul_nonpos_of_nonneg_of_nonpos hc hd.2
  · have hc' : c ≤ 0 := by omega
    rw [max_eq_left (by omega : 0 ≤ -c)]
    have h := mul_le_mul_of_nonpos_left hd.1 hc'
    nlinarith

theorem scaled_dual_lower (c : Fin 17 → ℤ) (hc : represents c) :
    1 ≤ 4 * negativeMass c := by
  have hdual : (∑ i, c i * dualRow i) = 1 := by
    simp only [dualRow, mul_sub, Finset.sum_sub_distrib]
    rw [hc 1, hc 2, hc 3]
    norm_num [target]
  calc
    1 = ∑ i, c i * dualRow i := hdual.symm
    _ ≤ ∑ i, 4 * max (-c i) 0 :=
      Finset.sum_le_sum (fun i _ => dual_term_bound (c i) (dualRow i) (dual_row_bounds i))
    _ = 4 * negativeMass c := by simp only [negativeMass, Finset.mul_sum]

theorem integer_mass_lower (c : Fin 17 → ℤ) (hc : represents c) :
    1 ≤ negativeMass c := by
  have h := scaled_dual_lower c hc
  omega

def integerPrimal : Fin 17 → ℤ :=
  ![0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]

theorem integer_primal_represents : represents integerPrimal := by
  intro k; fin_cases k <;> decide

theorem integer_primal_mass : negativeMass integerPrimal = 1 := by decide

theorem integer_minimum_mass :
    (∀ c : Fin 17 → ℤ, represents c → 1 ≤ negativeMass c) ∧
      (∃ c : Fin 17 → ℤ, represents c ∧ negativeMass c = 1) := by
  exact ⟨integer_mass_lower,
    ⟨integerPrimal, integer_primal_represents, integer_primal_mass⟩⟩

/- Three-term witness using only nontrivial inducing characters. -/
def nontrivialPrimal : Fin 17 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0]

theorem nontrivial_primal_represents : represents nontrivialPrimal := by
  intro k; fin_cases k <;> decide

theorem nontrivial_primal_mass : negativeMass nontrivialPrimal = 1 := by decide

/- Exact feasibility witness for all monomial holomorphy order inequalities. -/
def valuationWitness : Fin 5 → ℤ := ![0, -1, 1, 0, 1]

theorem valuation_inductions_nonnegative :
    ∀ i : Fin 17, 0 ≤ ∑ k, inductionRows i k * valuationWitness k := by decide

theorem valuation_has_simple_pole : valuationWitness 1 = -1 := by decide

theorem valuation_tensor_cancels :
    valuationWitness 0 + valuationWitness 1 + valuationWitness 4 = 0 := by decide

def positiveTensorDecomposition : Fin 5 → ℤ := ![5, 13, 13, 17, 21]

theorem valuation_positive_tensor_has_zero :
    ∑ k, positiveTensorDecomposition k * valuationWitness k = 21 := by decide

/- Negative witness: an isolated pole without compensating zeros is forbidden. -/
def isolatedPole : Fin 5 → ℤ := ![0, -1, 0, 0, 0]

theorem isolated_pole_violates_induction :
    ¬ (∀ i : Fin 17, 0 ≤ ∑ k, inductionRows i k * isolatedPole k) := by decide

/- Negative witness: deleting the only negative induction does not represent 3a. -/
def removedDenominator : Fin 17 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]

theorem removed_denominator_fails : ¬ represents removedDenominator := by
  intro h
  have h1 := h 1
  revert h1
  decide

def rationalRows (i : Fin 17) (k : Fin 5) : ℚ := (inductionRows i k : ℚ)

def rationalDualRow (i : Fin 17) : ℚ :=
  rationalRows i 1 - rationalRows i 2 - rationalRows i 3

def rationalTarget : Fin 5 → ℚ := ![0, 1, 0, 0, 0]

def rationalRepresents (c : Fin 17 → ℚ) : Prop :=
  ∀ k : Fin 5, ∑ i, c i * rationalRows i k = rationalTarget k

def rationalMass (c : Fin 17 → ℚ) : ℚ := ∑ i, max (-c i) 0

theorem rational_dual_row_bounds :
    ∀ i : Fin 17, -4 ≤ rationalDualRow i ∧ rationalDualRow i ≤ 0 := by
  intro i
  fin_cases i <;> norm_num [rationalDualRow, rationalRows, inductionRows]

theorem rational_dual_term (c d : ℚ) (hd : -4 ≤ d ∧ d ≤ 0) :
    c * d ≤ 4 * max (-c) 0 := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_right (by linarith : -c ≤ 0)]
    simpa using mul_nonpos_of_nonneg_of_nonpos hc hd.2
  · have hc' : c ≤ 0 := by linarith
    rw [max_eq_left (by linarith : 0 ≤ -c)]
    have h := mul_le_mul_of_nonpos_left hd.1 hc'
    nlinarith

theorem rational_mass_lower (c : Fin 17 → ℚ) (hc : rationalRepresents c) :
    (1 : ℚ) / 4 ≤ rationalMass c := by
  have hdual : (∑ i, c i * rationalDualRow i) = 1 := by
    simp only [rationalDualRow, mul_sub, Finset.sum_sub_distrib]
    rw [hc 1, hc 2, hc 3]
    norm_num [rationalTarget]
  have hbound : (1 : ℚ) ≤ 4 * rationalMass c := by
    calc
      1 = ∑ i, c i * rationalDualRow i := hdual.symm
      _ ≤ ∑ i, 4 * max (-c i) 0 :=
        Finset.sum_le_sum
          (fun i _ => rational_dual_term (c i) (rationalDualRow i)
            (rational_dual_row_bounds i))
      _ = 4 * rationalMass c := by simp only [rationalMass, Finset.mul_sum]
  linarith

def rationalPrimal : Fin 17 → ℚ :=
  ![-1/4, 0, 0, 0, 0, 1/4, 1, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0]

theorem rational_primal_represents : rationalRepresents rationalPrimal := by
  intro k
  fin_cases k <;>
    simp [rationalPrimal, rationalRows, inductionRows, rationalTarget, Fin.sum_univ_succ] <;>
    norm_num

theorem rational_primal_mass : rationalMass rationalPrimal = 1/4 := by
  simp [rationalMass, rationalPrimal, Fin.sum_univ_succ]
  norm_num

theorem rational_minimum_mass :
    (∀ c : Fin 17 → ℚ, rationalRepresents c → 1/4 ≤ rationalMass c) ∧
      (∃ c : Fin 17 → ℚ, rationalRepresents c ∧ rationalMass c = 1/4) := by
  exact ⟨rational_mass_lower,
    ⟨rationalPrimal, rational_primal_represents, rational_primal_mass⟩⟩

/- Negative witness to the incorrect claim that the continuous optimum is 1. -/
theorem rational_mass_is_less_than_one : rationalMass rationalPrimal < 1 := by
  rw [rational_primal_mass]
  norm_num

end Wave6BrauerMass

namespace Wave6Analytic

open NumberField IsDedekindDomain

noncomputable section

/-- Direct, unmodified statement extraction; no use of the imported proof placeholder. -/
theorem artin_entire_euler
    (hAH : ArtinHolomorphy.Statement)
    {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (hV : Nontrivial V)
    (hirr : ∀ W : Submodule ℂ V,
      (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnt : ∃ g, ρ g ≠ 1)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hP : ∀ v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
  exact (hAH K L V ρ hV hirr hnt).2 P hP

theorem actual_euler_factor_at_zero
    {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ)
    (hP : ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v P) : P 0 = 1 := by
  rcases hP with ⟨Q, hQ, hQv, σ, hσ, A, hA, hdet⟩
  simpa using hdet 0

theorem zero_is_not_an_actual_euler_factor
    {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v (fun _ => 0) := by
  intro h
  have hh := actual_euler_factor_at_zero ρ v (fun _ => 0) h
  norm_num at hh

theorem erh_source_extract
    (hERH : ExtendedRiemannHypothesis.Statement)
    (F : Type) [Field F] [NumberField F] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) := by
  exact hERH F

/-- Product transfer uses actual IsEulerFactor premises and a supplied trivial-factor product.
The hypotheses do not assert that explicit A5 representations have already been constructed. -/
theorem tensor_euler_hasProd
    (hAH : ArtinHolomorphy.Statement)
    {K L V W : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (τ : Representation ℂ (L ≃ₐ[K] L) W)
    (hV : Nontrivial V) (hW : Nontrivial W)
    (hρirr : ∀ U : Submodule ℂ V,
      (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hτirr : ∀ U : Submodule ℂ W,
      (∀ g, ∀ x ∈ U, τ g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hρnt : ∃ g, ρ g ≠ 1) (hτnt : ∃ g, τ g ≠ 1)
    (Pρ Pτ R : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hPρ : ∀ v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v (Pρ v))
    (hPτ : ∀ v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor τ v (Pτ v))
    (hZ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
        (NumberField.dedekindZeta K s))
    (hR : ∀ v z, R v z = (1 - z) * Pρ v z * Pτ v z) :
    ∃ fρ fτ : ℂ → ℂ,
      Differentiable ℂ fρ ∧ Differentiable ℂ fτ ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (R v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (NumberField.dedekindZeta K s * fρ s * fτ s) := by
  obtain ⟨fρ, hfρ, heρ⟩ := artin_entire_euler hAH ρ hV hρirr hρnt Pρ hPρ
  obtain ⟨fτ, hfτ, heτ⟩ := artin_entire_euler hAH τ hW hτirr hτnt Pτ hPτ
  refine ⟨fρ, fτ, hfρ, hfτ, ?_⟩
  intro s hs
  simpa only [hR, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    ((hZ s hs).mul (heρ s hs)).mul (heτ s hs)

/-- Finite real Cauchy--Schwarz, proved using only a sum of squares. -/
theorem finite_cauchy_schwarz {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  let A : ℝ := ∑ i, a i ^ 2
  let B : ℝ := ∑ i, b i ^ 2
  let D : ℝ := ∑ i, a i * b i
  have hAnn : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  by_cases hA : A = 0
  · have ha : ∀ i, a i = 0 := by
      intro i
      have hi : a i ^ 2 ≤ A :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (a i)]
    simp [ha]
  · have hAp : 0 < A := by
      by_contra hp
      exact hA (le_antisymm (le_of_not_gt hp) hAnn)
    have hsum : 0 ≤ ∑ i, (A * b i - D * a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (A * b i - D * a i))
    have hid : (∑ i, (A * b i - D * a i) ^ 2) = A * (A * B - D ^ 2) := by
      calc
        (∑ i, (A * b i - D * a i) ^ 2) =
            ∑ i, (A ^ 2 * b i ^ 2 - (2 * A * D) * (a i * b i) + D ^ 2 * a i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = A ^ 2 * B - (2 * A * D) * D + D ^ 2 * A := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
        _ = A * (A * B - D ^ 2) := by ring
    rw [hid] at hsum
    change D ^ 2 ≤ A * B
    by_contra hbad
    have hneg : A * (A * B - D ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hAp (by linarith)
    linarith

/-- Explicit left inverses give a numerical lower bound for a finite real Gram energy. -/
theorem gram_inverse_bound {r m : ℕ}
    (v : Fin r → Fin m → ℝ) (B : Fin m → Fin r → ℝ)
    (w : Fin r → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hw : ∀ i, δ ≤ w i)
    (hleft : ∀ j k, (∑ i, B j i * v i k) = if j = k then 1 else 0)
    (c : Fin m → ℝ) :
    δ * (∑ j, c j ^ 2) ≤
      (∑ j, ∑ i, B j i ^ 2) *
        (∑ i, w i * (∑ j, v i j * c j) ^ 2) := by
  let y : Fin r → ℝ := fun i => ∑ j, v i j * c j
  let C : ℝ := ∑ j, ∑ i, B j i ^ 2
  have hC : 0 ≤ C :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg (B j i)))
  have hreconstruct : ∀ j, c j = ∑ i, B j i * y i := by
    intro j
    symm
    calc
      (∑ i, B j i * y i) = ∑ i, ∑ k, (B j i * v i k) * c k := by
        simp only [y, Finset.mul_sum, mul_assoc]
      _ = ∑ k, ∑ i, (B j i * v i k) * c k := Finset.sum_comm
      _ = ∑ k, (∑ i, B j i * v i k) * c k := by
        simp only [Finset.sum_mul]
      _ = c j := by simp [hleft, ite_mul]
  have hcs : (∑ j, c j ^ 2) ≤ C * (∑ i, y i ^ 2) := by
    calc
      (∑ j, c j ^ 2) ≤ ∑ j, (∑ i, B j i ^ 2) * (∑ i, y i ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hreconstruct j]
        exact finite_cauchy_schwarz (B j) y
      _ = C * (∑ i, y i ^ 2) := by simp only [C, Finset.sum_mul]
  have henergy : δ * (∑ i, y i ^ 2) ≤ ∑ i, w i * y i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (y i)))
  have h₁ := mul_le_mul_of_nonneg_left hcs hδ
  have h₂ := mul_le_mul_of_nonneg_left henergy hC
  change δ * (∑ j, c j ^ 2) ≤ C * (∑ i, w i * y i ^ 2)
  nlinarith

/-- A positive matrix witness: two independent coordinate rows. -/
def identityRows : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

theorem positive_gram_witness :
    Matrix.det (fun j k : Fin 2 => ∑ i : Fin 2, identityRows i j * identityRows i k) = 1 := by
  change Matrix.det (Matrix.of fun j k : Fin 2 => ∑ i : Fin 2, identityRows i j * identityRows i k) = 1
  rw [Matrix.det_fin_two]
  norm_num [identityRows, Fin.sum_univ_two]

/-- A negative witness: equal columns make a Gram matrix singular despite positive weights. -/
def duplicateRows : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

theorem singular_gram_witness :
    Matrix.det (fun j k : Fin 2 => ∑ i : Fin 2, duplicateRows i j * duplicateRows i k) = 0 := by
  change Matrix.det (Matrix.of fun j k : Fin 2 => ∑ i : Fin 2, duplicateRows i j * duplicateRows i k) = 0
  rw [Matrix.det_fin_two]
  norm_num [duplicateRows, Fin.sum_univ_two]

theorem singular_gram_kernel :
    (∑ i : Fin 2, (∑ j : Fin 2, duplicateRows i j * (![1, -1] : Fin 2 → ℝ) j) ^ 2) = 0 ∧
      (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
  constructor
  · norm_num [duplicateRows, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num at h0

end
end Wave6Analytic

namespace Wave6ConcreteGram

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

def twistModuli : Fin 12 → ℕ := ![3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
def samplePrimes : Fin 12 → ℕ := ![3, 13, 19, 23, 31, 37, 47, 53, 59, 61, 67, 73]

theorem twist_moduli_prime_and_coprime : ∀ j : Fin 12,
    Nat.Prime (twistModuli j) ∧ Nat.Coprime (twistModuli j) 40000 := by decide

theorem sample_primes_are_prime : ∀ i : Fin 12, Nat.Prime (samplePrimes i) := by decide

/-- Euler's criterion, including the zero value at a multiple of the modulus. -/
def quadraticValue (p q : ℕ) : ℤ :=
  if p % q = 0 then 0 else if p ^ ((q - 1) / 2) % q = 1 then 1 else -1

def twistRowsZ (i j : Fin 12) : ℤ :=
  quadraticValue (samplePrimes i) (twistModuli j)

def rowTable : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![0, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1],
    ![1, -1, -1, 0, 1, -1, 1, 1, -1, -1, -1, 1],
    ![1, -1, -1, -1, 1, 0, -1, -1, 1, -1, -1, -1],
    ![-1, 1, 1, 1, -1, 1, 0, 1, -1, -1, 1, 1],
    ![1, -1, 1, -1, -1, -1, 1, -1, 0, -1, 1, 1],
    ![1, 1, 1, -1, -1, -1, -1, -1, -1, 0, 1, -1],
    ![-1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1],
    ![-1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1],
    ![-1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1],
    ![1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1],
    ![1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1],
    ![1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1]]

def scaledInverse : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![0, 72, -112, -48, -64, 72, 64, -104, 0, 88, 52, -76],
    ![-30, 48, -88, -42, -46, 78, 46, -71, -30, 7, -17, -79],
    ![30, 36, -56, 6, -62, 66, 62, -67, 30, 59, 41, -53],
    ![0, 48, -128, -72, -56, 48, 56, -76, 0, 92, 8, -104],
    ![-30, 108, -168, -102, -126, 138, 126, -111, 30, 117, 3, -129],
    ![0, 24, -24, 24, -48, 24, 48, -48, 0, 36, 24, -12],
    ![0, 72, -112, -48, -64, 72, 64, -104, 0, 28, -8, -76],
    ![30, -24, 64, 66, -2, -54, -58, 23, 30, -31, 41, 67],
    ![0, -24, -16, -24, 8, -24, -8, -32, 0, 4, 16, -28],
    ![0, -24, -16, -24, 8, -24, -8, 28, 0, 4, 16, 32],
    ![-30, 24, -104, -66, -38, 54, 38, -43, 30, 71, -1, -47],
    ![-30, -24, 24, 6, 78, -54, -18, 63, -30, -21, -9, 27]]

/-- The exact row matrix is computed from the actual prime residue tests. -/
theorem rows_match_residue_tests : ∀ i j : Fin 12, twistRowsZ i j = rowTable i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem scaled_inverse_table : ∀ j k : Fin 12,
    (∑ i : Fin 12, scaledInverse j i * rowTable i k) =
      (120 : ℤ) * (if j = k then 1 else 0) := by decide

theorem scaled_inverse_twists (j k : Fin 12) :
    (∑ i : Fin 12, scaledInverse j i * twistRowsZ i k) =
      (120 : ℤ) * (if j = k then 1 else 0) := by
  simpa only [rows_match_residue_tests] using scaled_inverse_table j k

theorem scaled_inverse_square_sum :
    (∑ j : Fin 12, ∑ i : Fin 12, scaledInverse j i ^ 2) = (475104 : ℤ) := by decide

/-- Both zero and nonzero Dirichlet-character values occur in the selected rows. -/
theorem actual_residue_value_witnesses :
    twistRowsZ 0 0 = 0 ∧ twistRowsZ 0 1 = -1 ∧ twistRowsZ 0 2 = 1 := by decide

def corruptInverse (j i : Fin 12) : ℤ :=
  scaledInverse j i + if j = 0 ∧ i = 0 then 1 else 0

/-- A changed integer certificate is detected on an off-diagonal entry. -/
theorem corrupt_inverse_witness :
    (∑ i : Fin 12, corruptInverse 0 i * rowTable i 1) = -1 := by decide

noncomputable section

def twistRows (i j : Fin 12) : ℝ := (twistRowsZ i j : ℝ)
def inverseRows (j i : Fin 12) : ℝ := (scaledInverse j i : ℝ) / 120

theorem inverse_left (j k : Fin 12) :
    (∑ i : Fin 12, inverseRows j i * twistRows i k) =
      if j = k then 1 else 0 := by
  have hcast : (∑ i : Fin 12,
      (scaledInverse j i : ℝ) * (twistRowsZ i k : ℝ)) =
      (120 : ℝ) * (if j = k then 1 else 0) := by
    exact_mod_cast scaled_inverse_twists j k
  calc
    (∑ i : Fin 12, inverseRows j i * twistRows i k) =
        (1 / 120 : ℝ) * (∑ i : Fin 12,
          (scaledInverse j i : ℝ) * (twistRowsZ i k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [inverseRows, twistRows]
      ring
    _ = (1 / 120 : ℝ) * (120 * (if j = k then 1 else 0)) := by rw [hcast]
    _ = if j = k then 1 else 0 := by ring

theorem inverse_square_sum :
    (∑ j : Fin 12, ∑ i : Fin 12, inverseRows j i ^ 2) = (4949 / 150 : ℝ) := by
  have hcast : (∑ j : Fin 12, ∑ i : Fin 12,
      (scaledInverse j i : ℝ) ^ 2) = (475104 : ℝ) := by
    exact_mod_cast scaled_inverse_square_sum
  calc
    (∑ j : Fin 12, ∑ i : Fin 12, inverseRows j i ^ 2) =
        (1 / 14400 : ℝ) *
          (∑ j : Fin 12, ∑ i : Fin 12, (scaledInverse j i : ℝ) ^ 2) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [inverseRows]
      ring
    _ = (4949 / 150 : ℝ) := by rw [hcast]; norm_num

/-- The character-square values for the actual selected Frobenius classes:
    5B,5B,5B,2A,5A,2A,5A,5A,5A,5B,5A,5A.
    Their identification with the polynomial's Frobenius classes is independently
    checked over the finite fields by compute_frobenius_gram.py. -/
def selectedWeights : Fin 12 → ℝ :=
  ![((1 - Real.sqrt 5) / 2)^2, ((1 - Real.sqrt 5) / 2)^2,
    ((1 - Real.sqrt 5) / 2)^2, 1, ((1 + Real.sqrt 5) / 2)^2, 1,
    ((1 + Real.sqrt 5) / 2)^2, ((1 + Real.sqrt 5) / 2)^2,
    ((1 + Real.sqrt 5) / 2)^2, ((1 - Real.sqrt 5) / 2)^2,
    ((1 + Real.sqrt 5) / 2)^2, ((1 + Real.sqrt 5) / 2)^2]

theorem selected_weights_lower : ∀ i : Fin 12, (3 / 8 : ℝ) ≤ selectedWeights i := by
  have hs : (Real.sqrt (5 : ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  have hu : Real.sqrt (5 : ℝ) < 9 / 4 := by nlinarith
  have hm : (3 / 8 : ℝ) ≤ ((1 - Real.sqrt 5) / 2)^2 := by nlinarith
  have hp : (3 / 8 : ℝ) ≤ ((1 + Real.sqrt 5) / 2)^2 := by nlinarith
  intro i
  fin_cases i <;> dsimp [selectedWeights] <;>
    first | exact hm | exact hp | norm_num

def selectedGram (j k : Fin 12) : ℝ :=
  ∑ i : Fin 12, selectedWeights i * twistRows i j * twistRows i k

/-- Concrete prime-residue rows, an explicit rational inverse, and arbitrary
    weights above the certified minimum. -/
theorem concrete_gram_lower_bound
    (w : Fin 12 → ℝ) (hw : ∀ i, (3 / 8 : ℝ) ≤ w i)
    (c : Fin 12 → ℝ) :
    (225 / 19796 : ℝ) * (∑ j : Fin 12, c j ^ 2) ≤
      ∑ i : Fin 12, w i * (∑ j : Fin 12, twistRows i j * c j) ^ 2 := by
  have h := Wave6Analytic.gram_inverse_bound twistRows inverseRows w
    (3 / 8) (by norm_num) hw inverse_left c
  rw [inverse_square_sum] at h
  nlinarith

/-- The actual twelve selected character-square weights satisfy the bound. -/
theorem selected_gram_lower_bound (c : Fin 12 → ℝ) :
    (225 / 19796 : ℝ) * (∑ j : Fin 12, c j ^ 2) ≤
      ∑ i : Fin 12, selectedWeights i *
        (∑ j : Fin 12, twistRows i j * c j) ^ 2 := by
  exact concrete_gram_lower_bound selectedWeights selected_weights_lower c

/-- The explicit matrix and the weighted row energy are the same quadratic form. -/
theorem selected_gram_quadratic_form (c : Fin 12 → ℝ) :
    (∑ j : Fin 12, ∑ k : Fin 12, c j * selectedGram j k * c k) =
      ∑ i : Fin 12, selectedWeights i *
        (∑ j : Fin 12, twistRows i j * c j) ^ 2 := by
  calc
    (∑ j : Fin 12, ∑ k : Fin 12, c j * selectedGram j k * c k) =
        ∑ j : Fin 12, ∑ k : Fin 12, ∑ i : Fin 12,
          selectedWeights i * (twistRows i j * c j) * (twistRows i k * c k) := by
      simp only [selectedGram, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ j : Fin 12, ∑ i : Fin 12, ∑ k : Fin 12,
          selectedWeights i * (twistRows i j * c j) * (twistRows i k * c k) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
          selectedWeights i * (twistRows i j * c j) * (twistRows i k * c k) :=
      Finset.sum_comm
    _ = ∑ i : Fin 12, selectedWeights i *
          (∑ j : Fin 12, twistRows i j * c j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ j : Fin 12, ∑ k : Fin 12,
            selectedWeights i * (twistRows i j * c j) * (twistRows i k * c k)) =
            ∑ j : Fin 12, (selectedWeights i * (twistRows i j * c j)) *
              (∑ k : Fin 12, twistRows i k * c k) := by
          simp only [Finset.mul_sum]
        _ = (∑ j : Fin 12, selectedWeights i * (twistRows i j * c j)) *
              (∑ k : Fin 12, twistRows i k * c k) := by
          rw [Finset.sum_mul]
        _ = (selectedWeights i * (∑ j : Fin 12, twistRows i j * c j)) *
              (∑ k : Fin 12, twistRows i k * c k) := by
          congr 1
          rw [Finset.mul_sum]
        _ = selectedWeights i * (∑ j : Fin 12, twistRows i j * c j) ^ 2 := by ring

theorem selected_matrix_spectral_lower (c : Fin 12 → ℝ) :
    (225 / 19796 : ℝ) * (∑ j : Fin 12, c j ^ 2) ≤
      ∑ j : Fin 12, ∑ k : Fin 12, c j * selectedGram j k * c k := by
  rw [selected_gram_quadratic_form]
  exact selected_gram_lower_bound c

theorem selected_matrix_positive (c : Fin 12 → ℝ) (hc : c ≠ 0) :
    0 < ∑ j : Fin 12, ∑ k : Fin 12, c j * selectedGram j k * c k := by
  have hex : ∃ j : Fin 12, c j ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  obtain ⟨j, hj⟩ := hex
  have hsum : c j ^ 2 ≤ ∑ k : Fin 12, c k ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ j)
  have hjp : 0 < c j ^ 2 := sq_pos_of_ne_zero hj
  have hbound := selected_matrix_spectral_lower c
  nlinarith

/-- Negative witness: removing the weight lower bound permits zero energy. -/
theorem zero_weights_counterexample :
    (∑ i : Fin 12, (0 : ℝ) *
      (∑ j : Fin 12, twistRows i j *
        (![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) j) ^ 2) = 0 ∧
      ¬ (∀ _ : Fin 12, (3 / 8 : ℝ) ≤ (0 : ℝ)) := by
  constructor
  · simp
  · intro h
    have hh := h 0
    norm_num at hh

end
end Wave6ConcreteGram
