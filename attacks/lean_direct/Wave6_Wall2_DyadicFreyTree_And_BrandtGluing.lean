import Mathlib
import SzpiroConjecture
import SzpiroConjectureSharp
import AbcInequalityRationals
import AbcInequalityRelative

set_option autoImplicit false
set_option maxHeartbeats 1600000

/- W6-02: concrete algebraic and finite-matrix results.
   Offline source; this file has not been compiled in this session.
   It does not claim the unresolved general Wall 2 bound, a full modular-degree
   theorem, or an identification with the archive's analytic localIndex. -/

namespace Wave6Wall2Frey

def freyCurve (A : ℚ) : WeierstrassCurve ℚ :=
  ⟨1, A ^ 2 / 4, 0, A ^ 2 / 16, 0⟩

def leafCurve (A : ℚ) : WeierstrassCurve ℚ :=
  ⟨1, -(A ^ 2) / 8, 0, A ^ 4 / 256, 0⟩

def curve32766 : WeierstrassCurve ℤ := ⟨1, 1, 1, -1224, 23865⟩

theorem frey_twoCubic_factorization (A x : ℚ) :
    SzpiroConjectureSharp.Corollaries.twoCubic (freyCurve A) x =
      x * (4 * x + 1) * (x + A ^ 2 / 4) := by
  simp only [SzpiroConjectureSharp.Corollaries.twoCubic, freyCurve,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

theorem frey_c4 (A : ℚ) : (freyCurve A).c₄ = A ^ 4 - A ^ 2 + 1 := by
  simp only [freyCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring

theorem frey_delta (A : ℚ) :
    (freyCurve A).Δ = A ^ 4 * (A ^ 2 - 1) ^ 2 / 256 := by
  simp only [freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem frey_kernel_point (A : ℚ) :
    (1 / 8 : ℚ) ^ 2 + (-1 / 4 : ℚ) * (1 / 8 : ℚ) =
      (-1 / 4 : ℚ) ^ 3 + A ^ 2 / 4 * (-1 / 4 : ℚ) ^ 2 +
        A ^ 2 / 16 * (-1 / 4 : ℚ) := by
  ring

theorem leaf_quadratic_discriminant (A : ℚ) :
    (leafCurve A).b₂ ^ 2 - 32 * (leafCurve A).b₄ = 1 - A ^ 2 := by
  simp only [leafCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem leaf_delta (A : ℚ) :
    (leafCurve A).Δ = A ^ 8 * (1 - A ^ 2) / 65536 := by
  simp only [leafCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem two_pow_ge_eight (k : ℕ) (hk : 3 ≤ k) : 8 ≤ 2 ^ k := by
  have he : k = 3 + (k - 3) := by omega
  have hp : 0 < (2 : ℕ) ^ (k - 3) := by positivity
  have heq : (2 : ℕ) ^ k = 8 * 2 ^ (k - 3) := by
    calc
      2 ^ k = 2 ^ (3 + (k - 3)) := congrArg (fun n : ℕ => 2 ^ n) he
      _ = 8 * 2 ^ (k - 3) := by rw [pow_add]; norm_num
  omega

theorem leaf_dyadic_discriminant_negative (k : ℕ) (hk : 3 ≤ k) :
    (leafCurve ((2 : ℚ) ^ k)).b₂ ^ 2 -
      32 * (leafCurve ((2 : ℚ) ^ k)).b₄ < 0 := by
  rw [leaf_quadratic_discriminant]
  have hA : (8 : ℚ) ≤ (2 : ℚ) ^ k := by
    exact_mod_cast two_pow_ge_eight k hk
  nlinarith [sq_nonneg ((2 : ℚ) ^ k - 1)]

theorem leaf_no_extra_rational_two_root (A x : ℚ) (hA : 1 < A) :
    4 * x ^ 2 + (1 - A ^ 2 / 2) * x + A ^ 4 / 64 > 0 := by
  have hs : 0 ≤ (8 * x + (1 - A ^ 2 / 2)) ^ 2 := sq_nonneg _
  have hi : 16 * (4 * x ^ 2 + (1 - A ^ 2 / 2) * x + A ^ 4 / 64) =
      (8 * x + (1 - A ^ 2 / 2)) ^ 2 + (A ^ 2 - 1) := by ring
  nlinarith [sq_nonneg (A - 1)]

-- This polynomial identity certifies the standard degree-two quotient map
-- away from x = 0; identifying the map as an elliptic-curve isogeny is separate.
theorem velu_cleared_identity (a b x y : ℚ) :
    y ^ 2 * (x ^ 2 - b) ^ 2 - x * (x ^ 2 + a * x + b) ^ 3 +
      2 * a * x ^ 2 * (x ^ 2 + a * x + b) ^ 2 -
      (a ^ 2 - 4 * b) * x ^ 3 * (x ^ 2 + a * x + b) =
    (x ^ 2 - b) ^ 2 * (y ^ 2 - x ^ 3 - a * x ^ 2 - b * x) := by ring

theorem first_branch_discriminants (A : ℚ) :
    (4 - 2 * A ^ 2) ^ 2 - 4 * A ^ 4 = 16 * (1 - A ^ 2) ∧
    (4 * A ^ 2 - 2) ^ 2 - 4 = 16 * A ^ 2 * (A ^ 2 - 1) ∧
    (-2 * (A ^ 2 - 6 * A + 1)) ^ 2 - 4 * (A + 1) ^ 4 =
      -64 * A * (A - 1) ^ 2 ∧
    (-2 * (A ^ 2 + 6 * A + 1)) ^ 2 - 4 * (A - 1) ^ 4 =
      64 * A * (A + 1) ^ 2 := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem even_branch_factorization (t x : ℚ) :
    x ^ 2 - 2 * (t ^ 4 + 6 * t ^ 2 + 1) * x + (t ^ 2 - 1) ^ 4 =
      (x - (t - 1) ^ 4) * (x - (t + 1) ^ 4) := by ring

theorem terminal_even_branch_discriminants (t : ℚ) :
    16 * (t - 1) ^ 4 * ((t - 1) ^ 4 - (t + 1) ^ 4) =
      -128 * t * (t ^ 2 + 1) * (t - 1) ^ 4 ∧
    16 * (t + 1) ^ 4 * ((t + 1) ^ 4 - (t - 1) ^ 4) =
      128 * t * (t ^ 2 + 1) * (t + 1) ^ 4 := by
  constructor <;> ring

theorem frey_positive_witness :
    (freyCurve 8).Δ = 63504 ∧ (leafCurve 8).Δ = -16128 := by
  rw [frey_delta, leaf_delta]
  norm_num

theorem leaf_negative_boundary_witness :
    (leafCurve 1).b₂ ^ 2 - 32 * (leafCurve 1).b₄ = 0 := by
  rw [leaf_quadratic_discriminant]
  norm_num

theorem curve32766_invariants :
    curve32766.b₂ = 5 ∧ curve32766.b₄ = -2447 ∧
    curve32766.b₆ = 95461 ∧ curve32766.b₈ = -1377626 ∧
    curve32766.c₄ = 58753 ∧ curve32766.c₆ = -21060161 ∧
    curve32766.Δ = -139305566448 := by
  norm_num [curve32766, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆, WeierstrassCurve.Δ]

theorem curve32766_discriminant_factorization :
    curve32766.Δ = -(2 : ℤ) ^ 4 * 3 ^ 13 * 43 * 127 := by
  norm_num [curve32766, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.Δ]

theorem curve32766_exact_three_adic_order :
    (3 : ℤ) ^ 13 ∣ curve32766.Δ ∧ ¬ (3 : ℤ) ^ 14 ∣ curve32766.Δ := by
  rw [curve32766_invariants.2.2.2.2.2.2]
  norm_num

theorem curve32766_multiplicative_certificate : ¬ (3 : ℤ) ∣ curve32766.c₄ := by
  rw [curve32766_invariants.2.2.2.2.1]
  norm_num

theorem nonsplit_residue_certificate : ¬ ∃ z : ZMod 3, z ^ 2 = 2 := by
  decide

theorem split_residue_positive_witness : ∃ z : ZMod 3, z ^ 2 = 1 := by
  exact ⟨1, by norm_num⟩

theorem node_tangent_certificate :
    ∀ u v : ZMod 3, v ^ 2 + u * v - u ^ 2 = 0 → u = 0 ∧ v = 0 := by
  decide

theorem curve32766_negative_c6_residue : (-curve32766.c₆) % 3 = 2 := by
  rw [curve32766_invariants.2.2.2.2.2.1]
  norm_num

-- Elementary prime-factor theorem used in the tame-weight exclusion.
theorem prime_two_mod_three_of_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    by_cases hpmod : p % 3 = 2
    · exact ⟨p, hp, hpn, hpmod⟩
    · have hpbound : p % 3 < 3 := Nat.mod_lt _ (by decide)
      have hmul : (n / p) * p = n := Nat.div_mul_cancel hpn
      have hmod : ((n / p) % 3) * (p % 3) % 3 = 2 := by
        rw [← Nat.mul_mod, hmul]
        exact hn
      have hpzero : p % 3 ≠ 0 := by
        intro hz
        simp [hz] at hmod
      have hpone : p % 3 = 1 := by omega
      have hquot : (n / p) % 3 = 2 := by simpa [hpone] using hmod
      have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨q, hq, hqd, hqm⟩ := ih (n / p) hlt hquot
      refine ⟨q, hq, dvd_trans hqd ?_, hqm⟩
      exact ⟨p, hmul.symm⟩

theorem pow_six_multiple_mod_nine (t : ℕ) : (2 : ℕ) ^ (6 * t) % 9 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

theorem dyadic_tame_prime (k : ℕ) (hk : 3 ≤ k) (hk3 : 3 ∣ k - 2) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2 ^ k + 1 ∧ q % 3 = 2 := by
  have hm3 : (k - 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hk3
  have hk6 : k % 6 = 2 ∨ k % 6 = 5 := by omega
  have hdecomp : k = 6 * (k / 6) + k % 6 := by omega
  have hodd : (2 ^ k + 1) % 2 = 1 := by
    simp [Nat.add_mod, Nat.pow_mod, show k ≠ 0 by omega]
  obtain ⟨q, hq, hqn, hqm⟩ :
      ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ k + 1 ∧ q % 3 = 2 := by
    rcases hk6 with htwo | hfive
    · have hm9 : (2 ^ k + 1) % 9 = 5 := by
        conv_lhs => rw [hdecomp, htwo, pow_add]
        norm_num [Nat.add_mod, Nat.mul_mod, pow_six_multiple_mod_nine]
      exact prime_two_mod_three_of_two_mod_three (2 ^ k + 1) (by omega)
    · have hm9 : (2 ^ k + 1) % 9 = 6 := by
        conv_lhs => rw [hdecomp, hfive, pow_add]
        norm_num [Nat.add_mod, Nat.mul_mod, pow_six_multiple_mod_nine]
      have hquot : ((2 ^ k + 1) / 3) % 3 = 2 := by omega
      obtain ⟨q, hq, hqd, hqm⟩ :=
        prime_two_mod_three_of_two_mod_three ((2 ^ k + 1) / 3) hquot
      refine ⟨q, hq, dvd_trans hqd ?_, hqm⟩
      have hdiv : 3 ∣ 2 ^ k + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact ⟨3, (Nat.div_mul_cancel hdiv).symm⟩
  have hqbig : 3 < q := by
    have hq2 := hq.two_le
    by_contra h
    have heq : q = 2 := by omega
    subst q
    have hz := Nat.mod_eq_zero_of_dvd hqn
    omega
  exact ⟨q, hq, hqbig, hqn, hqm⟩

theorem tame_prime_positive_witness :
    (11 : ℕ).Prime ∧ 11 ∣ 2 ^ 5 + 1 ∧ 11 % 3 = 2 := by norm_num

theorem tame_prime_negative_witness :
    ¬ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2 ^ 3 + 1 := by
  rintro ⟨q, hq, hgt, hd⟩
  change q ∣ 3 ^ 2 at hd
  have h3 : q ∣ 3 := hq.dvd_of_dvd_pow hd
  have hle : q ≤ 3 := Nat.le_of_dvd (by norm_num) h3
  omega

end Wave6Wall2Frey

namespace Wave6Wall2Graph

open scoped BigOperators Matrix

def bTwo : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]

def bThree : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]

def bFive : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![3, 1, 1, 1], ![1, 3, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 3]]

def bSeven : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 3, 1, 3], ![3, 1, 3, 1], ![1, 3, 1, 3], ![3, 1, 3, 1]]

def operator (t : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![bTwo, bThree, bFive, bSeven] t

def prime (t : Fin 4) : ℤ := ![2, 3, 5, 7] t

def basisMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]]

def eigenvalues (t : Fin 4) : Fin 4 → ℤ :=
  ![![3, -1, -1, -1], ![4, 0, 0, 0], ![6, 2, 2, 2], ![8, -4, 0, 0]] t

def target : Fin 4 → ℤ := ![1, -1, 1, -1]

theorem operator_nonnegative (t i j : Fin 4) : 0 ≤ operator t i j := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> decide

theorem operator_regular (t i : Fin 4) :
    ∑ j : Fin 4, operator t i j = prime t + 1 := by
  decide +revert

theorem operator_symmetric (t : Fin 4) : (operator t).transpose = operator t := by
  decide +revert

theorem operators_commute (s t : Fin 4) :
    operator s * operator t = operator t * operator s := by
  decide +revert

theorem basis_matrix_square :
    basisMatrix * basisMatrix = Matrix.diagonal (fun _ : Fin 4 => (4 : ℤ)) := by
  decide

theorem exact_eigenbasis (t : Fin 4) :
    operator t * basisMatrix = basisMatrix * Matrix.diagonal (eigenvalues t) := by
  decide +revert

theorem nonconstant_ramanujan_squares (t j : Fin 4) (hj : j ≠ 0) :
    (eigenvalues t j) ^ 2 ≤ 4 * prime t := by
  decide +revert

theorem target_degree_zero : ∑ i : Fin 4, target i = 0 := by
  norm_num [target, Fin.sum_univ_succ]

theorem target_norm : ∑ i : Fin 4, (target i) ^ 2 = 4 := by
  norm_num [target, Fin.sum_univ_succ]

theorem target_pairing_differences_even (i j : Fin 4) :
    (2 : ℤ) ∣ target i - target j := by
  fin_cases i <;> fin_cases j <;> norm_num [target]

theorem target_pairing_difference_two : target 0 - target 1 = 2 := by
  norm_num [target]

theorem target_eigenvector : bSeven *ᵥ target = fun i => -4 * target i := by
  funext i
  fin_cases i <;> norm_num [bSeven, target, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- Any integral vector on this eigenline is the integer multiple determined by x 0.
-- The same four linear equations over Q establish rational simplicity.
theorem target_simple_integral (x : Fin 4 → ℤ)
    (hx : bSeven *ᵥ x = fun i => -4 * x i) :
    x = fun i => x 0 * target i := by
  have h0 := congrFun hx (0 : Fin 4)
  have h1 := congrFun hx (1 : Fin 4)
  have h2 := congrFun hx (2 : Fin 4)
  have h3 := congrFun hx (3 : Fin 4)
  norm_num [bSeven, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [target] <;> omega

def bSevenQ : Matrix (Fin 4) (Fin 4) ℚ :=
  ![![1, 3, 1, 3], ![3, 1, 3, 1], ![1, 3, 1, 3], ![3, 1, 3, 1]]

def targetQ : Fin 4 → ℚ := ![1, -1, 1, -1]

theorem target_simple_rational (x : Fin 4 → ℚ)
    (hx : bSevenQ *ᵥ x = fun i => -4 * x i) :
    x = fun i => x 0 * targetQ i := by
  have h0 := congrFun hx (0 : Fin 4)
  have h1 := congrFun hx (1 : Fin 4)
  have h2 := congrFun hx (2 : Fin 4)
  have h3 := congrFun hx (3 : Fin 4)
  norm_num [bSevenQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [targetQ] <;> linarith

theorem finite_cutoff : (7 : ℕ) ≤ 2 * 4 := by norm_num

-- Negative witness: the same small-prime matrices, but no separating operator.
def blindSeven : Matrix (Fin 4) (Fin 4) ℤ := fun _ _ => 2

def blindOperator (t : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![bTwo, bThree, bFive, blindSeven] t

def blindEigenvalue (t : Fin 4) : ℤ := ![-1, 0, 2, 0] t

def blindVector (M : ℤ) : Fin 4 → ℤ := ![1, M, -M, -1]

theorem blind_nonnegative (t i j : Fin 4) : 0 ≤ blindOperator t i j := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> decide

theorem blind_regular (t i : Fin 4) :
    ∑ j : Fin 4, blindOperator t i j = prime t + 1 := by
  decide +revert

theorem blind_symmetric (t : Fin 4) :
    (blindOperator t).transpose = blindOperator t := by
  decide +revert

theorem blind_commute (s t : Fin 4) :
    blindOperator s * blindOperator t = blindOperator t * blindOperator s := by
  decide +revert

theorem blind_eigenbasis (t : Fin 4) :
    blindOperator t * basisMatrix =
      basisMatrix * Matrix.diagonal (fun j => if j = 0 then prime t + 1
        else blindEigenvalue t) := by
  decide +revert

theorem blind_ramanujan_squares (t : Fin 4) :
    (blindEigenvalue t) ^ 2 ≤ 4 * prime t := by
  decide +revert

theorem blind_eigenvectors (M : ℤ) (t : Fin 4) :
    blindOperator t *ᵥ blindVector M =
      fun i => blindEigenvalue t * blindVector M i := by
  funext i
  fin_cases t <;> fin_cases i <;>
    (dsimp [blindOperator, bTwo, bThree, bFive, blindSeven, blindEigenvalue,
      blindVector, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_four]; dsimp; ring)

theorem blind_degree_zero (M : ℤ) : ∑ i : Fin 4, blindVector M i = 0 := by
  simp [blindVector, Fin.sum_univ_succ]

theorem blind_norm (M : ℤ) :
    ∑ i : Fin 4, (blindVector M i) ^ 2 = 2 * (M ^ 2 + 1) := by
  simp [blindVector, Fin.sum_univ_succ]
  ring

theorem blind_coordinate_primitive (M d : ℤ)
    (hd : ∀ i : Fin 4, d ∣ blindVector M i) : d ∣ 1 := by
  simpa [blindVector] using hd 0

-- These differences are pairings with e_0-e_3 and e_1-e_0 in the degree-zero lattice.
theorem blind_pairing_bezout (M : ℤ) :
    M * (blindVector (2 * M) 0 - blindVector (2 * M) 3) -
      (blindVector (2 * M) 1 - blindVector (2 * M) 0) = 1 := by
  simp [blindVector]
  ring

theorem blind_pairing_primitive (M d : ℤ)
    (h03 : d ∣ blindVector (2 * M) 0 - blindVector (2 * M) 3)
    (h10 : d ∣ blindVector (2 * M) 1 - blindVector (2 * M) 0) : d ∣ 1 := by
  rcases h03 with ⟨s, hs⟩
  rcases h10 with ⟨t, ht⟩
  refine ⟨M * s - t, ?_⟩
  have h := blind_pairing_bezout M
  rw [hs, ht] at h
  calc
    1 = M * (d * s) - d * t := h.symm
    _ = d * (M * s - t) := by ring

theorem blind_distinct (M N : ℤ) (hMN : M ≠ N) : blindVector M ≠ blindVector N := by
  intro h
  have h1 := congrFun h (1 : Fin 4)
  exact hMN (by simpa [blindVector] using h1)

-- Scalar spectral certificates used for the delayed-selector obstruction.
theorem spectral_gap_square (a b p : ℝ)
    (ha : a ^ 2 ≤ 4 * p) (hb : b ^ 2 ≤ 4 * p) :
    (a - b) ^ 2 ≤ 16 * p := by
  nlinarith [sq_nonneg (a + b)]

theorem integral_coefficient_selector_square (a b c u p : ℝ)
    (ha : a ^ 2 ≤ 4 * p) (hb : b ^ 2 ≤ 4 * p)
    (hgap : a - b = c * u) (hc : 1 ≤ c) (hu : 0 ≤ u) :
    u ^ 2 ≤ 16 * p := by
  have hspec := spectral_gap_square a b p ha hb
  have hmul : u ≤ c * u := by nlinarith
  have hle : u ≤ a - b := by nlinarith
  have hdiff : 0 ≤ a - b - u := by linarith
  have hsum : 0 ≤ a - b + u := by linarith
  have hproduct := mul_nonneg hdiff hsum
  nlinarith

theorem balanced_selector_threshold (u p : ℝ)
    (h : (3 * u) ^ 2 ≤ 4 * p) : 9 * u ^ 2 ≤ 4 * p := by
  nlinarith

def delayedSelector (V : ℕ) (ν : Fin V → ℚ) (u p : ℚ) :
    Matrix (Fin V) (Fin V) ℚ :=
  fun i j => 6 * ν i * ν j + (if j = i then -3 * u else 0) + (u + (p + 1) / 3)

theorem delayed_selector_row_sum (V : ℕ) (ν : Fin V → ℚ) (u p : ℚ)
    (hν : ∑ j : Fin V, ν j = 0) (i : Fin V) :
    ∑ j : Fin V, delayedSelector V ν u p i j =
      ((V : ℚ) - 3) * u + (V : ℚ) * (p + 1) / 3 := by
  have hlin : ∑ j : Fin V, 6 * ν i * ν j = 0 := by
    rw [← Finset.mul_sum, hν]
    ring
  have hdiag : ∑ j : Fin V, (if j = i then -3 * u else 0) = -3 * u := by
    simp
  have hconst : ∑ _j : Fin V, (u + (p + 1) / 3) =
      (V : ℚ) * (u + (p + 1) / 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold delayedSelector
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlin, hdiag, hconst]
  ring

theorem delayed_selector_regular_forces_three
    (V : ℕ) (ν : Fin V → ℚ) (u p : ℚ)
    (hν : ∑ j : Fin V, ν j = 0) (hu : 0 < u) (hp : 0 ≤ p)
    (i : Fin V) (hregular : ∑ j : Fin V, delayedSelector V ν u p i j = p + 1) :
    V = 3 := by
  have hrow := delayed_selector_row_sum V ν u p hν i
  have hprod : ((V : ℚ) - 3) * (3 * u + p + 1) = 0 := by
    nlinarith
  have hpositive : 0 < 3 * u + p + 1 := by linarith
  have hV : (V : ℚ) = 3 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · linarith
  exact_mod_cast hV

theorem delayed_selector_wrong_dimension :
    ∑ j : Fin 4,
      delayedSelector 4 (![1, -1, 0, 0] : Fin 4 → ℚ) 2 5 0 j = 10 := by
  norm_num [delayedSelector, Fin.sum_univ_succ]

end Wave6Wall2Graph

namespace Wave6Wall2

open scoped BigOperators Matrix

/- Concrete pairing-content certificates. No assertion about an unspecified
   Hecke order or modular degree is introduced here. -/
theorem pairing_divisibility_certificate
    (V : ℕ) (B : Matrix (Fin V) (Fin V) ℤ)
    (t c : Fin V → ℤ) (d a g h r : ℤ)
    (hcol : ∀ i, ∑ j, B j i = d)
    (heig : ∀ i, ∑ j, B j i * t j = a * t i)
    (hdiff : ∀ i j, g ∣ t i - t j)
    (hbezout : ∑ i, c i * t i = h)
    (hgr : g = h * r) (hh : h ≠ 0) : r ∣ d - a := by
  have hi : ∀ i, g ∣ (d - a) * t i := by
    intro i
    have hsum : g ∣ ∑ j, B j i * (t i - t j) := by
      apply Finset.dvd_sum
      intro j _
      exact dvd_mul_of_dvd_right (hdiff i j) (B j i)
    have heq : (∑ j, B j i * (t i - t j)) = (d - a) * t i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hcol i, heig i]
      ring
    rwa [heq] at hsum
  have hsum : g ∣ ∑ i, c i * ((d - a) * t i) := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (hi i) (c i)
  have heq : (∑ i, c i * ((d - a) * t i)) = (d - a) * h := by
    calc
      (∑ i, c i * ((d - a) * t i)) =
          (d - a) * (∑ i, c i * t i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (d - a) * h := by rw [hbezout]
  rw [heq, hgr] at hsum
  obtain ⟨z, hz⟩ := hsum
  have hc : h * ((d - a) - r * z) = 0 := by nlinarith [hz]
  have hz' : d - a = r * z := by
    rcases mul_eq_zero.mp hc with he | he
    · exact False.elim (hh he)
    · exact sub_eq_zero.mp he
  exact ⟨z, hz'⟩

theorem pairing_positive_witness :
    (4 : ℤ) ∣ (6 - (-2)) ∧ (4 : ℤ) ∣ (1 - (-3)) := by norm_num

theorem zero_vector_negative_witness :
    (∀ _i : Fin 2, (0 : ℤ) * (0 : ℤ) = 17 * 0) ∧
      ¬ ((0 : ℤ) / 0 ∣ 3 - 17) := by norm_num

def extremalWeights (n : ℕ) : Fin 4 ⊕ Fin n → ℤ
  | .inl i => ![2, 2, 3, 3] i
  | .inr _ => 1

def extremalVector (n : ℕ) : Fin 4 ⊕ Fin n → ℤ
  | .inl i => ![3, -18 * (n : ℤ) - 27, 2, 12 * (n : ℤ) + 22] i
  | .inr _ => 6

theorem extremal_weight_range (n : ℕ) (i : Fin 4 ⊕ Fin n) :
    extremalWeights n i = 1 ∨ extremalWeights n i = 2 ∨
      extremalWeights n i = 3 := by
  rcases i with i | i
  · fin_cases i <;> norm_num [extremalWeights]
  · simp [extremalWeights]

theorem extremal_degree_zero (n : ℕ) :
    ∑ i : Fin 4 ⊕ Fin n, extremalVector n i = 0 := by
  simp [Fintype.sum_sum_type, extremalVector, Fin.sum_univ_succ]
  ring

theorem extremal_primitive (n : ℕ) (d : ℤ)
    (hd : ∀ i, d ∣ extremalVector n i) : d ∣ 1 := by
  have h3 : d ∣ 3 := by simpa [extremalVector] using hd (.inl 0)
  have h2 : d ∣ 2 := by simpa [extremalVector] using hd (.inl 2)
  have h := dvd_sub h3 h2
  norm_num at h
  exact h

theorem extremal_pairing_content (n : ℕ) (d : ℤ) :
    (∀ i : Fin 4 ⊕ Fin n,
      d ∣ extremalWeights n i * extremalVector n i - 6) ↔
        d ∣ 36 * (n : ℤ) + 60 := by
  constructor
  · intro h
    have hi := h (.inl 1)
    have he : extremalWeights n (.inl 1) * extremalVector n (.inl 1) - 6 =
        -(36 * (n : ℤ) + 60) := by
      simp [extremalWeights, extremalVector]
      ring
    rw [he] at hi
    exact dvd_neg.mp hi
  · intro h i
    rcases i with i | i
    · fin_cases i
      · simp [extremalWeights, extremalVector]
      · convert dvd_neg.mpr h using 1
        simp [extremalWeights, extremalVector]
        ring
      · simp [extremalWeights, extremalVector]
      · convert h using 1
        simp [extremalWeights, extremalVector]
        ring
    · simp [extremalWeights, extremalVector]

theorem extremal_norm (n : ℕ) :
    ∑ i : Fin 4 ⊕ Fin n,
      extremalWeights n i * (extremalVector n i) ^ 2 =
        1080 * (n : ℤ) ^ 2 + 3564 * (n : ℤ) + 2940 := by
  simp [Fintype.sum_sum_type, extremalWeights, extremalVector, Fin.sum_univ_succ]
  ring

theorem extremal_linear_value (n : ℕ) :
    36 * (n + 4) - 84 = 36 * n + 60 := by omega

theorem missing_degree_zero_negative_witness :
    (∑ i : Fin 4, (![1, 101, 201, 301] : Fin 4 → ℤ) i) = 604 ∧
      (100 : ℤ) > 36 * 4 - 84 := by
  norm_num [Fin.sum_univ_succ]

def orthogonalNumerator (M : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, M; M, M ^ 2]

def obliqueProjector (M : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; M, 0]

theorem orthogonal_numerator_square (M : ℤ) :
    orthogonalNumerator M * orthogonalNumerator M =
      (1 + M ^ 2) • orthogonalNumerator M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthogonalNumerator, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem orthogonal_numerator_symmetric (M : ℤ) :
    (orthogonalNumerator M).transpose = orthogonalNumerator M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthogonalNumerator, Matrix.transpose_apply]

theorem exact_projector_denominator (M d : ℤ) :
    (∃ C : Matrix (Fin 2) (Fin 2) ℤ,
      d • orthogonalNumerator M = (1 + M ^ 2) • C) ↔
        (1 + M ^ 2) ∣ d := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C 0 0, ?_⟩
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) hC
    simpa [orthogonalNumerator] using h
  · rintro ⟨z, rfl⟩
    refine ⟨z • orthogonalNumerator M, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

theorem projector_denominator_witnesses :
    (1 + (2 : ℤ) ^ 2) ∣ 5 ∧ ¬ (1 + (2 : ℤ) ^ 2) ∣ 1 := by norm_num

theorem oblique_idempotent (M : ℤ) :
    obliqueProjector M * obliqueProjector M = obliqueProjector M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [obliqueProjector, Matrix.mul_apply, Fin.sum_univ_succ]

theorem oblique_fixes_vector (M : ℤ) :
    obliqueProjector M *ᵥ ![1, M] = ![1, M] := by
  funext i
  fin_cases i <;>
    simp [obliqueProjector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem oblique_not_self_adjoint (M : ℤ) (hM : 1 ≤ M) :
    (obliqueProjector M).transpose ≠ obliqueProjector M := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 1) h
  simp [obliqueProjector, Matrix.transpose_apply] at he
  omega

theorem oblique_order_contains_projector (M : ℤ) :
    obliqueProjector M ∈
      Subring.closure ({obliqueProjector M} : Set (Matrix (Fin 2) (Fin 2) ℤ)) := by
  exact Subring.subset_closure (by simp)

theorem oblique_least_denominator (M : ℤ) :
    IsLeast {d : ℕ | 0 < d ∧
      d • obliqueProjector M ∈
        Subring.closure ({obliqueProjector M} : Set (Matrix (Fin 2) (Fin 2) ℤ))} 1 := by
  constructor
  · exact ⟨by norm_num, by simpa using oblique_order_contains_projector M⟩
  · intro d hd
    exact hd.1

theorem oblique_strict_spread (M : ℤ) (hM : 1 ≤ M) :
    (1 : ℤ) < 1 + M ^ 2 := by nlinarith

def brandt42 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 3, 3, 2; 1, 0, 0, 1; 1, 0, 0, 1; 2, 3, 3, 2]

def brandt42X : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 1; 0, -1, -1; 0, -1, -1]

def gram42X : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 1, 1; 1, 4, 1; 1, 1, 4]

def separator42X : Matrix (Fin 3) (Fin 3) ℤ :=
  !![4, 2, 2; 0, 2, -2; 0, -2, 2]

theorem brandt42_column_degree (j : Fin 4) : ∑ i, brandt42 i j = 6 := by
  fin_cases j <;> norm_num [brandt42, Fin.sum_univ_succ]

theorem brandt42_weighted_adjoint :
    Matrix.diagonal (![1, 3, 3, 1] : Fin 4 → ℤ) * brandt42 =
      brandt42.transpose * Matrix.diagonal (![1, 3, 3, 1] : Fin 4 → ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [brandt42, Matrix.mul_apply, Matrix.diagonal,
      Matrix.transpose_apply, Fin.sum_univ_succ]

theorem brandt42_frey_eigenvector :
    brandt42 *ᵥ ![1, -1, -1, 1] = ![-2, 2, 2, -2] := by
  funext i
  fin_cases i <;> norm_num [brandt42, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem brandt42X_relation : brandt42X * brandt42X = (-2 : ℤ) • brandt42X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [brandt42X, Matrix.mul_apply, Fin.sum_univ_succ]

theorem brandt42X_adjoint : gram42X * brandt42X = brandt42X.transpose * gram42X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram42X, brandt42X, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_succ]

theorem brandt42X_pairing : gram42X *ᵥ ![1, -1, -1] = ![0, -4, -4] := by
  funext i
  fin_cases i <;> norm_num [gram42X, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem separator42X_square :
    (brandt42X + (2 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ^ 2 = separator42X := by
  decide

theorem separator42X_adjugate :
    separator42X.adjugate = !![0, -8, -8; 0, 8, 8; 0, 8, 8] := by
  rw [separator42X, Matrix.adjugate_fin_three_of]
  norm_num

theorem separator42X_cofactor_content (d : ℤ) :
    (∀ i j : Fin 3, d ∣ separator42X.adjugate i j) ↔ d ∣ 8 := by
  constructor
  · intro h
    simpa [separator42X_adjugate] using h 1 1
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp [separator42X_adjugate, h]

theorem separator42X_cofactor_trace : separator42X.adjugate.trace = 16 := by
  rw [separator42X_adjugate]
  norm_num [Matrix.trace, Fin.sum_univ_succ]

theorem brandt42X_exact_denominator (d : ℤ) :
    (∃ C : Matrix (Fin 3) (Fin 3) ℤ,
      d • (-brandt42X) = (2 : ℤ) • C) ↔ (2 : ℤ) ∣ d := by
  constructor
  · rintro ⟨C, hC⟩
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 0 1) hC
    have he : d = 2 * (-C 0 1) := by
      norm_num [brandt42X] at h
      linarith
    exact ⟨-C 0 1, he⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z • (-brandt42X), ?_⟩
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

theorem brandt42X_order_certificate :
    -brandt42X ∈ Subring.closure ({brandt42X} : Set (Matrix (Fin 3) (Fin 3) ℤ)) := by
  apply Subring.neg_mem
  exact Subring.subset_closure (by simp)

theorem brandt42X_denominator_witnesses : (2 : ℤ) ∣ 2 ∧ ¬ (2 : ℤ) ∣ 1 := by
  norm_num

end Wave6Wall2

namespace Wall2Archive

theorem literal_constant_identity (d m : ℕ) :
    SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        (fun r n : ℕ => 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) d m =
      7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  unfold SzpiroConjecture.Corollaries.szpiroFieldSharpConst
    SzpiroConjecture.Corollaries.szpiroIndex
  rw [show 36 * m + 40 + 2 = 36 * m + 42 by omega]

theorem relative_archive_reindex
    (h : AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree)
    (d m : ℕ) :
    AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt d (36 * m + 40)
      (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2))
      (2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2)) := by
  have hh := h d (36 * m + 40)
  simpa only [show 36 * m + 40 + 2 = 36 * m + 42 by omega] using hh

theorem sharp_archive_constant_transport
    (h : SzpiroConjectureSharp.OverField) :
    SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith
      (SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        (fun r n : ℕ => 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))) := by
  exact (h _ (by funext d m; exact literal_constant_identity d m)).1

theorem wrong_constant_offset_rejected (d m : ℕ) :
    SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        (fun r n : ℕ => 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) d m ≠
      7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 71 := by
  rw [literal_constant_identity]
  omega

theorem sharp_archive_height_clause
    (h : SzpiroConjectureSharp.OverRationals)
    (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W)
    (B : ℝ)
    (hB : B = SzpiroConjectureSharp.Corollaries.sizeRoot
      (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ))) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B := by
  exact (h n W hΔ hW B hB).2.1


end Wall2Archive

#print axioms Wave6Wall2Frey.frey_twoCubic_factorization
#print axioms Wave6Wall2Frey.frey_c4
#print axioms Wave6Wall2Frey.frey_delta
#print axioms Wave6Wall2Frey.leaf_quadratic_discriminant
#print axioms Wave6Wall2Frey.leaf_dyadic_discriminant_negative
#print axioms Wave6Wall2Frey.leaf_no_extra_rational_two_root
#print axioms Wave6Wall2Frey.velu_cleared_identity
#print axioms Wave6Wall2Frey.first_branch_discriminants
#print axioms Wave6Wall2Frey.even_branch_factorization
#print axioms Wave6Wall2Frey.terminal_even_branch_discriminants
#print axioms Wave6Wall2Frey.curve32766_invariants
#print axioms Wave6Wall2Frey.curve32766_exact_three_adic_order
#print axioms Wave6Wall2Frey.node_tangent_certificate
#print axioms Wave6Wall2Frey.dyadic_tame_prime
#print axioms Wave6Wall2Graph.operator_nonnegative
#print axioms Wave6Wall2Graph.operator_regular
#print axioms Wave6Wall2Graph.operator_symmetric
#print axioms Wave6Wall2Graph.operators_commute
#print axioms Wave6Wall2Graph.basis_matrix_square
#print axioms Wave6Wall2Graph.exact_eigenbasis
#print axioms Wave6Wall2Graph.nonconstant_ramanujan_squares
#print axioms Wave6Wall2Graph.target_simple_rational
#print axioms Wave6Wall2Graph.blind_eigenvectors
#print axioms Wave6Wall2Graph.blind_pairing_primitive
#print axioms Wave6Wall2Graph.spectral_gap_square
#print axioms Wave6Wall2Graph.integral_coefficient_selector_square
#print axioms Wave6Wall2Graph.delayed_selector_row_sum
#print axioms Wave6Wall2Graph.delayed_selector_regular_forces_three
#print axioms Wave6Wall2.pairing_divisibility_certificate
#print axioms Wave6Wall2.extremal_degree_zero
#print axioms Wave6Wall2.extremal_primitive
#print axioms Wave6Wall2.extremal_pairing_content
#print axioms Wave6Wall2.extremal_norm
#print axioms Wave6Wall2.orthogonal_numerator_square
#print axioms Wave6Wall2.exact_projector_denominator
#print axioms Wave6Wall2.oblique_idempotent
#print axioms Wave6Wall2.oblique_fixes_vector
#print axioms Wave6Wall2.oblique_not_self_adjoint
#print axioms Wave6Wall2.oblique_least_denominator
#print axioms Wave6Wall2.oblique_strict_spread
#print axioms Wave6Wall2.brandt42_weighted_adjoint
#print axioms Wave6Wall2.brandt42_frey_eigenvector
#print axioms Wave6Wall2.brandt42X_relation
#print axioms Wave6Wall2.brandt42X_adjoint
#print axioms Wave6Wall2.brandt42X_pairing
#print axioms Wave6Wall2.separator42X_adjugate
#print axioms Wave6Wall2.separator42X_cofactor_content
#print axioms Wave6Wall2.separator42X_cofactor_trace
#print axioms Wave6Wall2.brandt42X_exact_denominator
#print axioms Wave6Wall2.brandt42X_order_certificate
#print axioms Wall2Archive.literal_constant_identity
#print axioms Wall2Archive.relative_archive_reindex
#print axioms Wall2Archive.sharp_archive_constant_transport
#print axioms Wall2Archive.wrong_constant_offset_rejected
#print axioms Wall2Archive.sharp_archive_height_clause
