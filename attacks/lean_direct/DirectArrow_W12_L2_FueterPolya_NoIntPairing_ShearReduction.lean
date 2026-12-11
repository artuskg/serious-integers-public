import Mathlib
import FueterPolyaConjecture

/-
Live verification: Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52),
Mathlib v4.34.1 (d13f23b723b8a846827a245b89c10fc7d3f11612), using the local pinned source/cache.
Research pin: 0542c1887ec4a74b54991255230857f1ab32dc09.
Archive verified: 346624 bytes, 41 Lean members,
SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
FueterPolyaConjecture rebuilt unchanged, SHA-256
6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92;
its existing admitted endpoint produces the original archive's sole warning.
Seed verified: c393095c4f11f481f9af5f23ab18d504a73e91d70a9ac45ca1c1c89537d65b4c.
Wave12_Signed_Pairing_Shear_Reduction and
Wave12_Signed_Pairing_Shear_Reduction_Consumer: compile exit 0, zero errors and warnings.
leanchecker -v Wave12_Signed_Pairing_Shear_Reduction: replay exit 0.
All 75 stored declarations audited through 17322 transitive constants:
only propext, Classical.choice and Quot.sound; no sorryAx or archive lowercase statement dependency.
The three locked declarations and shear are retained byte-for-byte.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace W12Signed

open MvPolynomial
open FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues

def shear (t : ℤ) (f : BinaryPolynomial) : BinaryPolynomial :=
  aeval ![X (0 : Fin 2) + C (t : ℚ) * X 1, X 1] f

abbrev TargetCollision : Prop :=
  ∀ f : BinaryPolynomial, f.degreeOf 0 ≤ 1 ∨ f.degreeOf 1 ≤ 1 ∨ f.totalDegree ≤ 2 →
    ∃ p q : ℤ × ℤ, p ≠ q ∧ integerEvaluation f p = integerEvaluation f q

abbrev TargetShears : Prop :=
  ∀ f : BinaryPolynomial,
    Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)) →
    ∀ t : ℤ, 2 ≤ (shear t f).degreeOf 0 ∧ 2 ≤ (shear t f).degreeOf 1 ∧
      3 ≤ (shear t f).totalDegree

abbrev TargetFile : Prop :=
  FueterPolyaConjecture.Statement ↔
    (PairingUnique ∧ NotOntoNat ∧
      ∀ f : BinaryPolynomial,
        (∀ t : ℤ, 2 ≤ (shear t f).degreeOf 0 ∧ 2 ≤ (shear t f).degreeOf 1 ∧
          3 ≤ (shear t f).totalDegree) →
        ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))) ∧
    FueterPolyaConjecture.RationalCase

theorem linear_row_collision (A B : Polynomial ℤ) :
    ∃ p q : ℤ × ℤ, p ≠ q ∧
      A.eval p.2 * p.1 + B.eval p.2 = A.eval q.2 * q.1 + B.eval q.2 := by
  by_cases h : A.eval 0 = 0
  · exact ⟨(0, 0), (1, 0), by decide, by simp [h]⟩
  · obtain ⟨z, hz⟩ := Polynomial.sub_dvd_eval_sub (A.eval 0) 0 B
    refine ⟨(z, 0), (0, A.eval 0), ?_, ?_⟩
    · intro e
      exact h (congrArg Prod.snd e).symm
    · simp only [sub_zero] at hz
      change A.eval 0 * z + B.eval 0 = A.eval (A.eval 0) * 0 + B.eval (A.eval 0)
      rw [mul_zero, zero_add]
      linarith

theorem integer_collision_of_clearing (f : BinaryPolynomial)
    (D : ℤ) (hD : D ≠ 0) (A B : Polynomial ℤ)
    (hh : ∀ p : ℤ × ℤ, (D : ℚ) * integerEvaluation f p =
      ((A.eval p.2 * p.1 + B.eval p.2 : ℤ) : ℚ)) :
    ∃ p q : ℤ × ℤ, p ≠ q ∧ integerEvaluation f p = integerEvaluation f q := by
  obtain ⟨p, q, hpq, h⟩ := linear_row_collision A B
  refine ⟨p, q, hpq, ?_⟩
  have heq : (D : ℚ) * integerEvaluation f p = (D : ℚ) * integerEvaluation f q := by
    rw [hh p, hh q, h]
  exact mul_left_cancel₀ (by exact_mod_cast hD : (D : ℚ) ≠ 0) heq

theorem quadratic_collision_cleared (a b c d e h : ℤ) :
    ∃ p q : ℤ × ℤ, p ≠ q ∧
      (fun v : ℤ × ℤ => a*v.1^2 + b*v.1*v.2 + c*v.2^2 + d*v.1 + e*v.2 + h) p =
      (fun v : ℤ × ℤ => a*v.1^2 + b*v.1*v.2 + c*v.2^2 + d*v.1 + e*v.2 + h) q := by
  by_cases he : e = 0
  · by_cases hd : d = 0
    · exact ⟨(1, 0), (-1, 0), by decide, by simp [hd]⟩
    · exact ⟨(0, 1), (0, -1), by decide, by simp [he]⟩
  · refine ⟨(e, -d), (-e, d), ?_, ?_⟩
    · intro eq
      have hx : e = -e := congrArg Prod.fst eq
      omega
    · dsimp
      ring

def shearPoint (t : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + t * p.2, p.2)
  invFun p := (p.1 - t * p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem integer_shear_eval (t : ℤ) (f : BinaryPolynomial) (v : ℤ × ℤ) :
    integerEvaluation (shear t f) v = integerEvaluation f (shearPoint t v) := by
  unfold integerEvaluation evaluation shear
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, eval_X, hp]
    congr 1
    fin_cases i <;> simp [shearPoint]

theorem shears_of_collision (collision : TargetCollision) : TargetShears := by
  intro f hf t
  have h : ¬ ((shear t f).degreeOf 0 ≤ 1 ∨ (shear t f).degreeOf 1 ≤ 1 ∨
      (shear t f).totalDegree ≤ 2) := by
    intro hd
    obtain ⟨p, q, hne, he⟩ := collision _ hd
    apply hne
    apply (shearPoint t).injective
    apply hf.injOn (Set.mem_univ _) (Set.mem_univ _)
    simpa only [integer_shear_eval] using he
  omega

theorem file_of_shears (allShears : TargetShears) : TargetFile := by
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨⟨h₁, h₂, fun f _ => h₃ f⟩, h₄⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨⟨h₁, h₂, fun f hf => h₃ f (allShears f hf) hf⟩, h₄⟩


theorem common_integer_denominator (f : BinaryPolynomial) :
    ∃ (D : ℤ) (g : MvPolynomial (Fin 2) ℤ), D ≠ 0 ∧
      (∀ i : Fin 2, g.degreeOf i ≤ f.degreeOf i) ∧
      g.totalDegree ≤ f.totalDegree ∧
      ∀ p : ℤ × ℤ, (D : ℚ) * integerEvaluation f p =
        ((MvPolynomial.eval ![p.1, p.2] g : ℤ) : ℚ) := by
  classical
  let N : ℕ := ∏ m ∈ f.support, (f.coeff m).den
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => Rat.den_ne_zero _
  have hc : ∀ m : Fin 2 →₀ ℕ, ∃ c : ℤ, (c : ℚ) = (N : ℚ) * f.coeff m := by
    intro m
    by_cases hm : m ∈ f.support
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun m => (f.coeff m).den) hm
      refine ⟨(k : ℤ) * (f.coeff m).num, ?_⟩
      have hq : ((f.coeff m).den : ℚ) * f.coeff m = ((f.coeff m).num : ℚ) := by
        rw [mul_comm]
        exact (eq_div_iff (by exact_mod_cast Rat.den_ne_zero (f.coeff m))).mp
          (Rat.num_div_den (f.coeff m)).symm
      change N = (f.coeff m).den * k at hk
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hq]
      ring
    · refine ⟨0, ?_⟩
      rw [notMem_support_iff.mp hm]
      simp
  choose c hc using hc
  let g : MvPolynomial (Fin 2) ℤ := ∑ m ∈ f.support, monomial m (c m)
  have hmap : map (Int.castRingHom ℚ) g = C (N : ℚ) * f := by
    ext m
    simp only [coeff_map, Int.coe_castRingHom, g, coeff_sum, coeff_monomial,
      Finset.sum_ite_eq', coeff_C_mul]
    by_cases hm : m ∈ f.support
    · simp only [hm, ite_true, hc]
    · simp only [hm, ite_false, Int.cast_zero, notMem_support_iff.mp hm, mul_zero]
  have hs : g.support ⊆ f.support := by
    intro m hm
    by_contra hn
    have hz := congrArg (fun p : BinaryPolynomial => p.coeff m) hmap
    simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul,
      notMem_support_iff.mp hn, mul_zero, Int.cast_eq_zero] at hz
    exact (mem_support_iff.mp hm) hz
  refine ⟨(N : ℤ), g, by exact_mod_cast hN, ?_, ?_, ?_⟩
  · intro i
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono hs
  · exact Finset.sup_mono hs
  · intro p
    have he := congrArg (MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)]) hmap
    simp only [map_mul, eval_C, eval_map] at he
    rw [integerEvaluation, evaluation, Int.cast_natCast]
    rw [← he]
    have hc := MvPolynomial.eval₂_comp (Int.castRingHom ℚ) ![p.1, p.2] g
    have hvec : (Int.castRingHom ℚ) ∘ ![p.1, p.2] = ![(p.1 : ℚ), (p.2 : ℚ)] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec] at hc
    exact hc.symm


theorem integral_linear_decomposition (g : MvPolynomial (Fin 2) ℤ)
    (hg : g.degreeOf 0 ≤ 1) :
    ∃ A B : Polynomial ℤ, ∀ p : ℤ × ℤ,
      eval ![p.1, p.2] g = A.eval p.2 * p.1 + B.eval p.2 := by
  classical
  let A : Polynomial ℤ := ∑ m ∈ g.support,
    if m 0 = 1 then Polynomial.monomial (m 1) (g.coeff m) else 0
  let B : Polynomial ℤ := ∑ m ∈ g.support,
    if m 0 = 0 then Polynomial.monomial (m 1) (g.coeff m) else 0
  refine ⟨A, B, ?_⟩
  intro p
  simp only [A, B, Polynomial.eval_finsetSum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  rw [eval_eq']
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m 0 ≤ 1 := (monomial_le_degreeOf 0 hm).trans hg
  have hz : m 0 = 0 ∨ m 0 = 1 := by omega
  rcases hz with hz | hz
  all_goals simp [Fin.prod_univ_two, hz]
  all_goals ring

theorem integral_linear_decomposition_swap (g : MvPolynomial (Fin 2) ℤ)
    (hg : g.degreeOf 1 ≤ 1) :
    ∃ A B : Polynomial ℤ, ∀ p : ℤ × ℤ,
      eval ![p.2, p.1] g = A.eval p.2 * p.1 + B.eval p.2 := by
  classical
  let A : Polynomial ℤ := ∑ m ∈ g.support,
    if m 1 = 1 then Polynomial.monomial (m 0) (g.coeff m) else 0
  let B : Polynomial ℤ := ∑ m ∈ g.support,
    if m 1 = 0 then Polynomial.monomial (m 0) (g.coeff m) else 0
  refine ⟨A, B, ?_⟩
  intro p
  simp only [A, B, Polynomial.eval_finsetSum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  rw [eval_eq']
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m 1 ≤ 1 := (monomial_le_degreeOf 1 hm).trans hg
  have hz : m 1 = 0 ∨ m 1 = 1 := by omega
  rcases hz with hz | hz
  all_goals simp [Fin.prod_univ_two, hz]
  all_goals ring


lemma binary_eval_sum (g : MvPolynomial (Fin 2) ℤ) (p : ℤ × ℤ) :
    eval ![p.1, p.2] g = ∑ m ∈ g.support, g.coeff m * p.1 ^ m 0 * p.2 ^ m 1 := by
  rw [eval_eq']
  simp [Fin.prod_univ_two, mul_assoc]

lemma supported_bidegree_le_two (g : MvPolynomial (Fin 2) ℤ)
    (hg : g.totalDegree ≤ 2) (m : Fin 2 →₀ ℕ) (hm : m ∈ g.support) :
    m 0 + m 1 ≤ 2 := by
  have h := (le_totalDegree hm).trans hg
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h

lemma quadratic_support_decomposition (g : MvPolynomial (Fin 2) ℤ)
    (hg : g.totalDegree ≤ 2) :
    ∃ a b c d e h : ℤ, ∀ p : ℤ × ℤ,
      eval ![p.1, p.2] g =
        a*p.1^2 + b*p.1*p.2 + c*p.2^2 + d*p.1 + e*p.2 + h := by
  classical
  let c (i j : ℕ) : ℤ := ∑ m ∈ g.support, if m 0 = i ∧ m 1 = j then g.coeff m else 0
  refine ⟨c 2 0, c 1 1, c 0 2, c 1 0, c 0 1, c 0 0, ?_⟩
  intro p
  rw [binary_eval_sum]
  dsimp [c]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have h := supported_bidegree_le_two g hg m hm
  have cases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨
      (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 2 ∧ m 1 = 0) ∨
      (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
  rcases cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [h0, h1]


theorem collision_of_low_degree : TargetCollision := by
  intro f hf
  obtain ⟨D, g, hD, hdeg, htotal, heval⟩ := common_integer_denominator f
  rcases hf with hf | hf | hf
  · obtain ⟨A, B, hAB⟩ := integral_linear_decomposition g ((hdeg 0).trans hf)
    apply integer_collision_of_clearing f D hD A B
    intro p
    rw [heval, hAB]
  · obtain ⟨A, B, hAB⟩ := integral_linear_decomposition_swap g ((hdeg 1).trans hf)
    obtain ⟨p, q, hpq, hpqeval⟩ := linear_row_collision A B
    refine ⟨p.swap, q.swap, ?_, ?_⟩
    · intro h
      exact hpq (by simpa only [Prod.swap_swap] using congrArg Prod.swap h)
    · apply mul_left_cancel₀ (by exact_mod_cast hD : (D : ℚ) ≠ 0)
      rw [heval, heval]
      change ((eval ![p.2, p.1] g : ℤ) : ℚ) = ((eval ![q.2, q.1] g : ℤ) : ℚ)
      rw [hAB, hAB, hpqeval]
  · obtain ⟨a, b, c, d, e, h, hform⟩ := quadratic_support_decomposition g (htotal.trans hf)
    obtain ⟨p, q, hpq, hpqeval⟩ := quadratic_collision_cleared a b c d e h
    refine ⟨p, q, hpq, ?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast hD : (D : ℚ) ≠ 0)
    dsimp only at hpqeval
    rw [heval, heval, hform, hform, hpqeval]

theorem all_shears_of_bijOn : TargetShears :=
  shears_of_collision collision_of_low_degree

theorem statement_iff_shear_restricted : TargetFile :=
  file_of_shears all_shears_of_bijOn


theorem xy_y_squared_witness :
    ((3, 1) : ℤ × ℤ) ≠ (0, 2) ∧
    integerEvaluation (X 0 * X 1 + X 1 ^ 2) (3, 1) = 4 ∧
    integerEvaluation (X 0 * X 1 + X 1 ^ 2) (0, 2) = 4 := by
  norm_num [integerEvaluation, evaluation]

theorem cubic_shear_identity :
    aeval ![X (0 : Fin 2) + C (1 : ℚ) * X 1, X 1]
      (((X 0 - X 1)^3 + X 1) : BinaryPolynomial) = X 0 ^ 3 + X 1 := by
  simp

theorem cubic_shear_second_degree :
    (aeval ![X (0 : Fin 2) + C (1 : ℚ) * X 1, X 1]
      (((X 0 - X 1)^3 + X 1) : BinaryPolynomial)).degreeOf 1 = 1 := by
  rw [cubic_shear_identity, add_comm, degreeOf_add_eq_of_degreeOf_lt]
  · simp
  · rw [degreeOf_X_pow_of_ne 3 (by decide), degreeOf_X_self]
    omega

theorem cubic_collision_witness :
    ((1, 1) : ℤ × ℤ) ≠ (1, 0) ∧
    integerEvaluation ((X 0 - X 1)^3 + X 1) (1, 1) = 1 ∧
    integerEvaluation ((X 0 - X 1)^3 + X 1) (1, 0) = 1 := by
  norm_num [integerEvaluation, evaluation]

theorem exists_nontrivial_satisfier :
    ∃ f : BinaryPolynomial, f ≠ 0 ∧
      (f.degreeOf 0 ≤ 1 ∨ f.degreeOf 1 ≤ 1 ∨ f.totalDegree ≤ 2) ∧
      ∃ p q : ℤ × ℤ, p ≠ q ∧ integerEvaluation f p = integerEvaluation f q := by
  refine ⟨X 0 * X 1 + X 1 ^ 2, ?_, Or.inl ?_, (3, 1), (0, 2), ?_, ?_⟩
  · intro h
    have he := xy_y_squared_witness.2.1
    rw [h] at he
    norm_num [integerEvaluation, evaluation] at he
  · have hmul := degreeOf_mul_le 0 (X (0 : Fin 2) : BinaryPolynomial) (X 1)
    have hadd := degreeOf_add_le 0
      (X (0 : Fin 2) * X 1 : BinaryPolynomial) (X 1 ^ 2)
    have hp : (X (1 : Fin 2) ^ 2 : BinaryPolynomial).degreeOf 0 = 0 :=
      degreeOf_X_pow_of_ne 2 (by decide)
    norm_num [degreeOf_X, hp] at hmul hadd
    omega
  · exact xy_y_squared_witness.1
  · exact xy_y_squared_witness.2.1.trans xy_y_squared_witness.2.2.symm

theorem cubic_degrees :
    (((X 0 - X 1)^3 + X 1) : BinaryPolynomial).degreeOf 0 = 3 ∧
    (((X 0 - X 1)^3 + X 1) : BinaryPolynomial).degreeOf 1 = 3 ∧
    (((X 0 - X 1)^3 + X 1) : BinaryPolynomial).totalDegree = 3 := by
  have hx0 : ((X 0 - X 1) : BinaryPolynomial).degreeOf 0 = 1 := by
    rw [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · norm_num [degreeOf_X]
  have hx1 : ((X 0 - X 1) : BinaryPolynomial).degreeOf 1 = 1 := by
    rw [sub_eq_add_neg, add_comm, degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · norm_num [degreeOf_X]
  have hx : ((X 0 - X 1) : BinaryPolynomial) ≠ 0 := by
    intro h
    simp [h] at hx0
  have hp0 : (((X 0 - X 1)^3) : BinaryPolynomial).degreeOf 0 = 3 := by
    rw [degreeOf_pow_eq _ _ _ hx, hx0]
  have hp1 : (((X 0 - X 1)^3) : BinaryPolynomial).degreeOf 1 = 3 := by
    rw [degreeOf_pow_eq _ _ _ hx, hx1]
  have hf0 : (((X 0 - X 1)^3 + X 1) : BinaryPolynomial).degreeOf 0 = 3 := by
    rw [degreeOf_add_eq_of_degreeOf_lt, hp0]
    norm_num [degreeOf_X, hp0]
  have hf1 : (((X 0 - X 1)^3 + X 1) : BinaryPolynomial).degreeOf 1 = 3 := by
    rw [degreeOf_add_eq_of_degreeOf_lt, hp1]
    norm_num [degreeOf_X, hp1]
  refine ⟨hf0, hf1, le_antisymm ?_ ?_⟩
  · have hlin : ((X 0 - X 1) : BinaryPolynomial).totalDegree ≤ 1 := by
      simpa using totalDegree_sub (X (0 : Fin 2) : BinaryPolynomial) (X 1)
    have hpow := totalDegree_pow ((X 0 - X 1) : BinaryPolynomial) 3
    have hadd := totalDegree_add (((X 0 - X 1)^3) : BinaryPolynomial) (X 1)
    simp only [totalDegree_X] at hadd
    omega
  · have h := degreeOf_le_totalDegree
      (((X 0 - X 1)^3 + X 1) : BinaryPolynomial) 0
    rw [hf0] at h
    exact h

def integerFold (x : ℤ) : ℤ := 2*x^2+x

theorem integerFold_nonnegative (x : ℤ) : 0 ≤ integerFold x := by
  unfold integerFold
  have hx := sq_nonneg x
  by_cases h : 0 ≤ x
  · nlinarith
  · have h' : x ≤ -1 := by omega
    have hh : 0 ≤ (x+1)*x := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith

theorem integerFold_injective : Function.Injective integerFold := by
  intro x y h
  have he : (x-y)*(2*(x+y)+1) = 0 := by
    dsimp [integerFold] at h
    nlinarith [h]
  rcases mul_eq_zero.mp he with hxy | hn
  · omega
  · omega

theorem triangular_integer_injective (u v U V : ℤ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (he : (u+v)*(u+v+1)+2*v = (U+V)*(U+V+1)+2*V) :
    u = U ∧ v = V := by
  have hs : u+v = U+V := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hh : 0 ≤ (U+V-u-v-1)*(U+V+u+v+2) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    · have hh : 0 ≤ (u+v-U-V-1)*(u+v+U+V+2) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
  constructor <;> nlinarith

def foldedPairing : BinaryPolynomial :=
  let u := 2 * X 0 ^ 2 + X 0
  let v := 2 * X 1 ^ 2 + X 1
  C (1 / 2 : ℚ) * (u+v)*(u+v+1)+v

theorem foldedPairing_totalDegree : foldedPairing.totalDegree = 4 := by
  let u : BinaryPolynomial := C (2 : ℚ) * X 0 ^ 2 + X 0
  let v : BinaryPolynomial := C (2 : ℚ) * X 1 ^ 2 + X 1
  have hu0 : u.degreeOf 0 = 2 := by
    have h : (C (2 : ℚ) * X (0 : Fin 2) ^ 2).degreeOf 0 = 2 := by
      rw [degreeOf_mul_eq (by simp) (by simp)]
      simp
    dsimp [u]
    rw [degreeOf_add_eq_of_degreeOf_lt (by simp [h]), h]
  have hv0 : v.degreeOf 0 = 0 := by
    have hp : (X (1 : Fin 2) ^ 2 : BinaryPolynomial).degreeOf 0 = 0 :=
      degreeOf_X_pow_of_ne 2 (by decide)
    have hm := degreeOf_mul_le 0 (C (2 : ℚ) : BinaryPolynomial) (X 1 ^ 2)
    have ha := degreeOf_add_le 0
      (C (2 : ℚ) * X (1 : Fin 2) ^ 2 : BinaryPolynomial) (X 1)
    norm_num [degreeOf_X, hp] at hm ha
    dsimp [v]
    omega
  have hs0 : (u+v).degreeOf 0 = 2 := by
    rw [degreeOf_add_eq_of_degreeOf_lt (by omega), hu0]
  have hs10 : (u+v+1).degreeOf 0 = 2 := by
    rw [degreeOf_add_eq_of_degreeOf_lt (by simp [hs0]), hs0]
  have hs : u+v ≠ 0 := ne_zero_of_degreeOf_ne_zero (by omega : (u+v).degreeOf 0 ≠ 0)
  have hs1 : u+v+1 ≠ 0 :=
    ne_zero_of_degreeOf_ne_zero (by omega : (u+v+1).degreeOf 0 ≠ 0)
  have hq : (C (1/2 : ℚ) * (u+v) * (u+v+1)).degreeOf 0 = 4 := by
    rw [degreeOf_mul_eq (mul_ne_zero (by simp) hs) hs1,
      degreeOf_mul_eq (by simp) hs, degreeOf_C, hs0, hs10]
  have hf : foldedPairing = C (1/2 : ℚ) * (u+v) * (u+v+1) + v := by
    norm_num [foldedPairing, u, v, map_ofNat]
  have hf0 : foldedPairing.degreeOf 0 = 4 := by
    rw [hf, degreeOf_add_eq_of_degreeOf_lt (by omega), hq]
  apply le_antisymm
  · have hu : u.totalDegree ≤ 2 := by
      have hm := totalDegree_mul (C (2 : ℚ) : BinaryPolynomial) (X 0 ^ 2)
      have ha := totalDegree_add
        (C (2 : ℚ) * X (0 : Fin 2) ^ 2 : BinaryPolynomial) (X 0)
      norm_num at hm ha
      dsimp [u]
      omega
    have hv : v.totalDegree ≤ 2 := by
      have hm := totalDegree_mul (C (2 : ℚ) : BinaryPolynomial) (X 1 ^ 2)
      have ha := totalDegree_add
        (C (2 : ℚ) * X (1 : Fin 2) ^ 2 : BinaryPolynomial) (X 1)
      norm_num at hm ha
      dsimp [v]
      omega
    have hs := totalDegree_add u v
    have hs1 := totalDegree_add (u+v) (1 : BinaryPolynomial)
    have hc := totalDegree_mul (C (1/2 : ℚ) : BinaryPolynomial) (u+v)
    have hm := totalDegree_mul (C (1/2 : ℚ) * (u+v)) (u+v+1)
    have ha := totalDegree_add (C (1/2 : ℚ) * (u+v) * (u+v+1)) v
    simp only [totalDegree_one, totalDegree_C] at hs1 hc
    rw [hf]
    omega
  · simpa [hf0] using degreeOf_le_totalDegree foldedPairing 0

theorem foldedPairing_eval (p : ℤ × ℤ) :
    integerEvaluation foldedPairing p =
      (((integerFold p.1 + integerFold p.2 : ℤ) : ℚ) *
       ((integerFold p.1 + integerFold p.2 + 1 : ℤ) : ℚ))/2 +
      (integerFold p.2 : ℚ) := by
  simp [integerEvaluation, evaluation, foldedPairing, integerFold]
  ring

theorem foldedPairing_injective : Function.Injective (integerEvaluation foldedPairing) := by
  intro p q h
  rw [foldedPairing_eval, foldedPairing_eval] at h
  have hi :
      (integerFold p.1 + integerFold p.2)*(integerFold p.1+integerFold p.2+1)+
      2*integerFold p.2 =
      (integerFold q.1 + integerFold q.2)*(integerFold q.1+integerFold q.2+1)+
      2*integerFold q.2 := by
    have hh :
        (((integerFold p.1 + integerFold p.2)*(integerFold p.1+integerFold p.2+1)+
          2*integerFold p.2 : ℤ) : ℚ) =
        (((integerFold q.1 + integerFold q.2)*(integerFold q.1+integerFold q.2+1)+
          2*integerFold q.2 : ℤ) : ℚ) := by
      push_cast
      push_cast at h
      linarith
    exact_mod_cast hh
  obtain ⟨h₁, h₂⟩ := triangular_integer_injective _ _ _ _
    (integerFold_nonnegative _) (integerFold_nonnegative _)
    (integerFold_nonnegative _) (integerFold_nonnegative _) hi
  exact Prod.ext (integerFold_injective h₁) (integerFold_injective h₂)

theorem foldedPairing_nonnegative (p : ℤ × ℤ) :
    0 ≤ integerEvaluation foldedPairing p := by
  rw [foldedPairing_eval]
  have h₁ := integerFold_nonnegative p.1
  have h₂ := integerFold_nonnegative p.2
  positivity

theorem foldedPairing_misses_negative (p : ℤ × ℤ) :
    integerEvaluation foldedPairing p ≠ -1 := by
  have h := foldedPairing_nonnegative p
  linarith

theorem exists_counterexample_without_key_hyp :
    ∃ f : BinaryPolynomial, f.totalDegree = 4 ∧ Function.Injective (integerEvaluation f) ∧
      (-1 : ℚ) ∉ Set.range (integerEvaluation f) := by
  refine ⟨foldedPairing, foldedPairing_totalDegree, foldedPairing_injective, ?_⟩
  rintro ⟨p, hp⟩
  exact foldedPairing_misses_negative p hp


#print axioms linear_row_collision
#print axioms integer_collision_of_clearing
#print axioms quadratic_collision_cleared
#print axioms integer_shear_eval
#print axioms shears_of_collision
#print axioms file_of_shears
#print axioms common_integer_denominator
#print axioms integral_linear_decomposition
#print axioms integral_linear_decomposition_swap
#print axioms binary_eval_sum
#print axioms supported_bidegree_le_two
#print axioms quadratic_support_decomposition
#print axioms collision_of_low_degree
#print axioms all_shears_of_bijOn
#print axioms statement_iff_shear_restricted
#print axioms xy_y_squared_witness
#print axioms cubic_shear_identity
#print axioms cubic_shear_second_degree
#print axioms cubic_collision_witness
#print axioms exists_nontrivial_satisfier
#print axioms cubic_degrees
#print axioms integerFold_nonnegative
#print axioms integerFold_injective
#print axioms triangular_integer_injective
#print axioms foldedPairing_totalDegree
#print axioms foldedPairing_eval
#print axioms foldedPairing_injective
#print axioms foldedPairing_nonnegative
#print axioms foldedPairing_misses_negative
#print axioms exists_counterexample_without_key_hyp

end W12Signed
