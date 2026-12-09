import Mathlib

set_option autoImplicit false

open scoped BigOperators

/-!
# Wave 4L-e2: Artin/Selberg Converse, Ramified `41959` & GRH-Free Principal-Ideal Reciprocity (`B82–B84`)

Formalizes Front 3 Wave 4 verified building blocks in Lean 4.34.1 with explicit Gate-B
anti-vacuity repairs:
- **Part A (`B82`):** `NontrivialPrimeWeight` (strictly supported on primes with normalized mass `1`,
  ruling out zero weights and index-`0`-only weights), `weighted_euler_discrepancy_lower_bound`,
  `ProperMultiFactorEulerPresentation` (requiring `r ≥ 2` factors each of degree `≥ 2`, ruling out
  `L = f₁` and `L = 1 * f` and excluding degree-`3` irreducible Euler factors), and exact `A₅`
  Brauer–Hecke pole-transfer & multiplicity-`4` ERH chasm identities (`Θ`, `Ξ`, and `W4-04`
  sharpness witness `v = ![1, 1, 1, -1, 0]`).
- **Part B (`B83`):** Primality and congruence properties of the ramified quintic prime `41959`,
  and the exact tame cubic twist conductor-exponent theorem on `Fin 3 → ZMod 3` proving that
  twisting `χ₃|_{I_{41959}} = 1 ⊕ ω ⊕ ω⁻¹` by any character `c : ZMod 3` preserves fixed-space
  dimension `1` and Artin conductor exponent `3 - 1 = 2`.
- **Part C (`B84`):** GRH-free principal-ideal reciprocity obstruction on the divisor group
  `P →₀ ℤ`: if `(α) = 𝔭_p - 𝔭_q` vanishes under a modulus-`1` character `ψ`, then `ψ(𝔭_p) = ψ(𝔭_q)`,
  yielding an unconditional contradiction when a twin flips `p ∈ {419, 443}` from class `5B`
  (order `5`) to class `3A` (order dividing `3`) while keeping `q = 2` in `5B`.
-/

namespace Wave4Artin

/-! ## Part A: Anti-Vacuity Weighted Quotient Bound & Euler Product / Packet Algebra (`B82`) -/

/-- Anti-vacuity normalized prime test weight: supported on a nonempty finite set of primes `S`
with nonnegative weights summing to `1` (ruling out zero weights and index-`0`-only weights). -/
structure NontrivialPrimeWeight where
  S : Finset ℕ
  w : ℕ → ℝ
  h_primes : ∀ p ∈ S, Nat.Prime p
  h_nonneg : ∀ p ∈ S, 0 ≤ w p
  h_mass_one : ∑ p ∈ S, w p = 1
  h_nonempty : S.Nonempty

/-- Every `NontrivialPrimeWeight` assigns strictly positive (hence nonzero) weight to at least
one genuine prime `p ≥ 2` (and never includes index `0` in `S`). -/
theorem NontrivialPrimeWeight.exists_prime_pos_weight (W : NontrivialPrimeWeight) :
    0 ∉ W.S ∧ ∃ p ∈ W.S, Nat.Prime p ∧ 0 < W.w p ∧ W.w p ≠ 0 := by
  have h0 : 0 ∉ W.S := fun hmem => Nat.not_prime_zero (W.h_primes 0 hmem)
  refine ⟨h0, ?_⟩
  by_contra hnone
  have hzero : ∀ p ∈ W.S, W.w p = 0 := by
    intro p hp
    by_contra hne
    have hpos : 0 < W.w p := lt_of_le_of_ne (W.h_nonneg p hp) (Ne.symm hne)
    exact hnone ⟨p, hp, W.h_primes p hp, hpos, hne⟩
  have hsum : ∑ p ∈ W.S, W.w p = 0 := Finset.sum_eq_zero hzero
  linarith [W.h_mass_one]

/-- Anti-vacuity weighted Dirichlet-coefficient discrepancy lower bound (`B82`):
if `|a p - b p| ≥ δ > 0` on `T ⊆ W.S` with prime weight mass `∑ p ∈ T, W.w p ≥ η > 0`,
then `∑ p ∈ W.S, W.w p * |a p - b p| ≥ η * δ > 0`. -/
theorem weighted_euler_discrepancy_lower_bound
    (W : NontrivialPrimeWeight) (a b : ℕ → ℝ) (T : Finset ℕ) (δ η : ℝ)
    (hT : T ⊆ W.S) (hδ : 0 < δ) (hη : 0 < η)
    (h_disc : ∀ p ∈ T, δ ≤ |a p - b p|)
    (h_mass : η ≤ ∑ p ∈ T, W.w p) :
    0 < η * δ ∧ η * δ ≤ ∑ p ∈ W.S, W.w p * |a p - b p| := by
  refine ⟨mul_pos hη hδ, ?_⟩
  calc
    η * δ ≤ (∑ p ∈ T, W.w p) * δ := mul_le_mul_of_nonneg_right h_mass hδ.le
    _ = ∑ p ∈ T, W.w p * δ := Finset.sum_mul T W.w δ
    _ ≤ ∑ p ∈ T, W.w p * |a p - b p| := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (h_disc p hp) (W.h_nonneg p (hT hp))
    _ ≤ ∑ p ∈ W.S, W.w p * |a p - b p| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hT
      intro p hp _
      exact mul_nonneg (W.h_nonneg p hp) (abs_nonneg (a p - b p))

/-- Anti-vacuity multi-factor Euler polynomial decomposition (`B82`, fixing the `L = 1 * f` and
single-factor `n = 1` Gate-B leak): requires `r ≥ 2` local Euler factors each normalized by
`F_i(0) = 1` and of degree `≥ 2`. -/
structure ProperMultiFactorEulerPresentation (P : Polynomial ℂ) where
  r : ℕ
  factors : Fin r → Polynomial ℂ
  hr : 2 ≤ r
  h_norm : ∀ i : Fin r, (factors i).coeff 0 = 1
  h_deg : ∀ i : Fin r, 2 ≤ (factors i).natDegree
  h_prod : ∏ i : Fin r, factors i = P

private theorem finset_prod_ne_zero_of_coeff_zero_one
    {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℂ)
    (h1 : ∀ i ∈ S, (f i).coeff 0 = 1) :
    (∏ i ∈ S, f i) ≠ 0 ∧ (∏ i ∈ S, f i).natDegree = ∑ i ∈ S, (f i).natDegree := by
  classical
  have hne : ∀ i ∈ S, f i ≠ 0 := by
    intro i hi h0
    have hc := h1 i hi
    rw [h0, Polynomial.coeff_zero] at hc
    exact zero_ne_one hc
  refine ⟨Finset.prod_ne_zero_iff.mpr hne, Polynomial.natDegree_prod S f hne⟩

/-- Any `ProperMultiFactorEulerPresentation` into `r ≥ 2` Euler factors of degree `≥ 2` forces
total Euler-factor degree `≥ 4`; hence no degree-`3` `GL₃` local Euler factor admits one. -/
theorem proper_euler_presentation_degree_ge_four
    {P : Polynomial ℂ} (E : ProperMultiFactorEulerPresentation P) :
    4 ≤ P.natDegree := by
  have hprod := finset_prod_ne_zero_of_coeff_zero_one Finset.univ E.factors (fun i _ => E.h_norm i)
  rw [← E.h_prod, hprod.2]
  calc
    4 = 2 * 2 := by decide
    _ ≤ E.r * 2 := Nat.mul_le_mul_right 2 E.hr
    _ = ∑ _ : Fin E.r, 2 := by simp [Finset.sum_const]
    _ ≤ ∑ i : Fin E.r, (E.factors i).natDegree := Finset.sum_le_sum (fun i _ => E.h_deg i)

theorem degree_three_no_proper_euler_presentation
    {P : Polynomial ℂ} (hdeg : P.natDegree = 3) :
    IsEmpty (ProperMultiFactorEulerPresentation P) := by
  refine ⟨fun E => ?_⟩
  have h4 := proper_euler_presentation_degree_ge_four E
  omega

/-- Dimensions `![1, 3, 3, 4, 5]` of the five irreducible `A₅` representations `(χ₀, χ₃, χ₃', χ₄, χ₅)`. -/
def a5Dims : Fin 5 → ℤ := ![1, 3, 3, 4, 5]

/-- Permutation Brauer–Hecke packet orders `(P_perm, Q_perm, R_perm, J_perm)` on `A₅`. -/
def ordP (o : Fin 5 → ℤ) : ℤ := o 0 + o 3
def ordQ (o : Fin 5 → ℤ) : ℤ := o 0 + o 4
def ordR (o : Fin 5 → ℤ) : ℤ := o 0 + o 3 + o 4
def ordJ (o : Fin 5 → ℤ) : ℤ := o 0 + o 1 + o 2 + o 4

/-- Induced nontrivial monomial Hecke packet orders `(P_mon, Q_mon, R_mon, J_mon)` on `A₅`
(`P_mon = χ₃ + χ₃'`, `Q_mon = χ₃ + χ₄ + χ₅`, `R_mon = χ₃' + χ₄ + χ₅`, `J_mon = χ₃ + χ₃' + χ₄ + χ₅`). -/
def monP (o : Fin 5 → ℤ) : ℤ := o 1 + o 2
def monQ (o : Fin 5 → ℤ) : ℤ := o 1 + o 3 + o 4
def monR (o : Fin 5 → ℤ) : ℤ := o 2 + o 3 + o 4
def monJ (o : Fin 5 → ℤ) : ℤ := o 1 + o 2 + o 3 + o 4

/-- Splitting-field Dedekind zeta order `ord_{s₀} ζ_L = ∑ i, d_i * o_i`. -/
def ordZetaL (o : Fin 5 → ℤ) : ℤ := ∑ i : Fin 5, a5Dims i * o i

/-- Non-trivial `A₅` packet order assignment requiring holomorphy of the entire Hecke packets
and nontrivial activity on at least one representation of degree `≥ 2`. -/
structure NonTrivialPacketFactor where
  ord : Fin 5 → ℤ
  h_zeta0 : 0 ≤ ord 0
  h_monP : 0 ≤ monP ord
  h_monQ : 0 ≤ monQ ord
  h_monR : 0 ≤ monR ord
  h_monJ : 0 ≤ monJ ord
  h_chi5 : 0 ≤ ord 4
  h_nontrivial_deg_ge_2 : ∃ i : Fin 5, 2 ≤ a5Dims i ∧ ord i ≠ 0

theorem ordZetaL_expand (o : Fin 5 → ℤ) :
    ordZetaL o = o 0 + 3 * o 1 + 3 * o 2 + 4 * o 3 + 5 * o 4 := by
  simp only [ordZetaL, a5Dims, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Exact Brauer–Hecke pole-transfer identities for both permutation packets `(ordP..ordJ)`
and induced monomial Hecke packets `(monP..monJ)`. -/
theorem brauer_hecke_pole_transfer (o : Fin 5 → ℤ) :
    ordJ o - ordR o = o 1 + o 2 - o 3 ∧
    ordP o + ordQ o + ordR o = 2 * ordJ o + (o 0 + 2 * o 3 - 2 * o 1 - 2 * o 2) ∧
    ordP o + ordQ o + ordR o + o 4 = 2 * ordJ o + (o 0 + 2 * o 3 + o 4 - 2 * o 1 - 2 * o 2) ∧
    monJ o - monR o = o 1 ∧
    monP o + monQ o + monR o = 2 * monJ o := by
  simp only [ordP, ordQ, ordR, ordJ, monP, monQ, monR, monJ]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Exact multiplicity-`4` ERH chasm identity (`B83` / `W4-03` §B5):
`reg_{A₅} + 4 χ₃ = 1 + 3 P_mon + 4 Q_mon + χ₅` holds for ALL `o : Fin 5 → ℤ`. -/
theorem erh_multiplicity_four_identity (o : Fin 5 → ℤ) :
    ordZetaL o + 4 * o 1 = o 0 + 3 * monP o + 4 * monQ o + o 4 := by
  rw [ordZetaL_expand]
  simp only [monP, monQ]
  ring

/-- Multiplicity-`4` ERH lower bound: whenever `0 ≤ o 0`, `0 ≤ monP o`, `0 ≤ monQ o`, `0 ≤ o 4`,
and `o 1 ≤ -k`, the splitting-field zeta order satisfies `4 * k ≤ ordZetaL o`. -/
theorem erh_multiplicity_four_lower_bound (o : Fin 5 → ℤ) (k : ℤ)
    (h0 : 0 ≤ o 0) (hP : 0 ≤ monP o) (hQ : 0 ≤ monQ o) (h4 : 0 ≤ o 4)
    (hpole : o 1 ≤ -k) :
    4 * k ≤ ordZetaL o := by
  have hid := erh_multiplicity_four_identity o
  omega

/-- The twin virtual order vectors `Θ = ![0, -1, 1, 1, 0]` and `Ξ = ![0, -1, 1, 0, 1]`,
and the `W4-04` `χ₄`-pole sharpness witness `v = ![1, 1, 1, -1, 0]`. -/
def thetaOrd : Fin 5 → ℤ := ![0, -1, 1, 1, 0]
def xiOrd : Fin 5 → ℤ := ![0, -1, 1, 0, 1]
def chi4SharpnessOrd : Fin 5 → ℤ := ![1, 1, 1, -1, 0]

/-- Exact attainment by `Θ` (`ordZetaL Θ = 4`) and `Ξ` (`ordZetaL Ξ = 5`) with genuine
quotient pole `-1`, and `W4-04` sharpness counterexample `v` (`ordZetaL v = 3 < 4` for `χ₄`). -/
theorem theta_xi_and_chi4_sharpness_evaluations :
    (ordZetaL thetaOrd = 4 ∧ ordP thetaOrd = 1 ∧ ordQ thetaOrd = 0 ∧
      ordR thetaOrd = 1 ∧ ordJ thetaOrd = 0 ∧ ordJ thetaOrd - ordR thetaOrd = -1 ∧
      monP thetaOrd = 0 ∧ monQ thetaOrd = 0 ∧ monJ thetaOrd - monR thetaOrd = -1) ∧
    (ordZetaL xiOrd = 5 ∧ ordP xiOrd = 0 ∧ ordQ xiOrd = 1 ∧
      ordR xiOrd = 1 ∧ ordJ xiOrd = 1 ∧
      monP xiOrd = 0 ∧ monQ xiOrd = 0 ∧ monJ xiOrd - monR xiOrd = -1) ∧
    (ordZetaL chi4SharpnessOrd = 3 ∧ ordZetaL chi4SharpnessOrd < 4 ∧
      0 ≤ chi4SharpnessOrd 0 ∧ 0 ≤ monP chi4SharpnessOrd ∧ 0 ≤ monQ chi4SharpnessOrd ∧
      0 ≤ ordP chi4SharpnessOrd ∧ 0 ≤ ordQ chi4SharpnessOrd ∧ 0 ≤ ordR chi4SharpnessOrd ∧
      0 ≤ ordJ chi4SharpnessOrd ∧ chi4SharpnessOrd 3 = -1) := by
  simp only [ordZetaL_expand, ordP, ordQ, ordR, ordJ, monP, monQ, monR, monJ,
    thetaOrd, xiOrd, chi4SharpnessOrd]
  norm_num

/-- Layer-2 non-vacuity witness for `B82`: concrete normalized 2-prime weight on `{2, 3}`,
concrete `NonTrivialPacketFactor` (`Θ`), and concrete degree-`4` `ProperMultiFactorEulerPresentation`. -/
theorem b82_exists_nontrivial_satisfier :
    (∃ (W : NontrivialPrimeWeight) (a b : ℕ → ℝ) (T : Finset ℕ),
      T ⊆ W.S ∧ (∀ p ∈ T, (1 : ℝ) ≤ |a p - b p|) ∧ (1 / 2 : ℝ) ≤ ∑ p ∈ T, W.w p ∧
      (1 / 2 : ℝ) ≤ ∑ p ∈ W.S, W.w p * |a p - b p|) ∧
    (∃ F : NonTrivialPacketFactor, F.ord = thetaOrd ∧ ordZetaL F.ord = 4) ∧
    (∃ (P : Polynomial ℂ) (_ : ProperMultiFactorEulerPresentation P), P.natDegree = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · let W : NontrivialPrimeWeight :=
      { S := {2, 3}
        w := fun p => if p = 2 then (1 / 2 : ℝ) else if p = 3 then (1 / 2 : ℝ) else 0
        h_primes := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num
        h_nonneg := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num
        h_mass_one := by norm_num
        h_nonempty := ⟨2, by simp⟩ }
    let a : ℕ → ℝ := fun p => if p = 2 then 2 else 0
    let b : ℕ → ℝ := fun _ => 0
    let T : Finset ℕ := {2}
    have hT : T ⊆ W.S := by
      intro p hp
      simp only [T, W, Finset.mem_singleton, Finset.mem_insert] at hp ⊢
      exact Or.inl hp
    have hdisc : ∀ p ∈ T, (1 : ℝ) ≤ |a p - b p| := by
      intro p hp
      simp only [T, Finset.mem_singleton] at hp
      subst hp
      norm_num [a, b]
    have hmass : (1 / 2 : ℝ) ≤ ∑ p ∈ T, W.w p := by
      simp [T, W]
    have hbound := weighted_euler_discrepancy_lower_bound W a b T 1 (1 / 2) hT
      (by norm_num) (by norm_num) hdisc hmass
    exact ⟨W, a, b, T, hT, hdisc, hmass, by linarith [hbound.2]⟩
  · refine ⟨{ ord := thetaOrd
              h_zeta0 := by decide
              h_monP := by decide
              h_monQ := by decide
              h_monR := by decide
              h_monJ := by decide
              h_chi5 := by decide
              h_nontrivial_deg_ge_2 := ⟨1, by decide, by decide⟩ }, rfl, ?_⟩
    exact theta_xi_and_chi4_sharpness_evaluations.1.1
  · let Q : Polynomial ℂ := 1 - Polynomial.X ^ 2
    have hQ0 : Q.coeff 0 = 1 := by simp [Q]
    have hQdeg : Q.natDegree = 2 := by
      dsimp [Q]
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
      · simp
      · simp
    let E : ProperMultiFactorEulerPresentation (Q * Q) :=
      { r := 2
        factors := fun _ => Q
        hr := le_rfl
        h_norm := fun _ => hQ0
        h_deg := fun _ => by rw [hQdeg]
        h_prod := by simp [sq] }
    have hQQdeg : (Q * Q).natDegree = 4 := by
      have hQne : Q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.coeff_zero] at hQ0
        exact zero_ne_one hQ0
      rw [Polynomial.natDegree_mul hQne hQne, hQdeg]
    exact ⟨Q * Q, E, hQQdeg⟩

/-- Layer-2 falsifiability witness for `B82`: if a buggy weight `w` is supported solely at `0`
(`w 0 = 1`, `w p = 0` for all primes `p`), then even when `|a p - b p| = 2 ≥ 1` at EVERY prime `p`,
the weighted sum over `{0} ∪ primes` vanishes whenever `a 0 = b 0 = 0` (the exact `W4-03` leak!). -/
theorem b82_exists_counterexample_without_prime_mass :
    ∃ (S_bad : Finset ℕ) (w_bad a b : ℕ → ℝ),
      S_bad.Nonempty ∧
      (∀ n ∈ S_bad, 0 ≤ w_bad n) ∧
      ∑ n ∈ S_bad, w_bad n = 1 ∧
      (∀ p : ℕ, Nat.Prime p → (1 : ℝ) ≤ |a p - b p|) ∧
      ∑ n ∈ S_bad, w_bad n * |a n - b n| = 0 := by
  let S_bad : Finset ℕ := {0, 2, 3}
  let w_bad : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  let a : ℕ → ℝ := fun n => if Nat.Prime n then 2 else 0
  let b : ℕ → ℝ := fun _ => 0
  refine ⟨S_bad, w_bad, a, b, ⟨0, by simp [S_bad]⟩, ?_, ?_, ?_, ?_⟩
  · intro n _
    dsimp [w_bad]
    split_ifs <;> norm_num
  · simp [S_bad, w_bad]
  · intro p hp
    simp [a, b, hp]
  · simp [S_bad, w_bad, a, b, Nat.not_prime_zero]


/-! ## Part B: Ramified Prime `41959` & Tame Cubic Twist Conductor Exponent `2` (`B83`) -/

/-- Exact primality and arithmetic invariants of the ramified `A₅` quintic prime `41959`. -/
theorem b83_prime_41959_invariants :
    Nat.Prime 41959 ∧
    41959 % 3 = 1 ∧
    41959 = 3 * 13986 + 1 ∧
    41959 - 1 = 2 * 3 ^ 4 * 7 * 37 ∧
    41959 % 5 = 4 ∧
    41959 % 4 = 3 ∧
    41959 ^ 2 = 1760557681 ∧
    41959 ^ 2 * 3 ^ 3 = 47535057387 := by
  refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Dimension of the `I`-fixed subspace for a 3-dimensional tame `C₃`-representation with
inertia character exponents `eig : Fin 3 → ZMod 3`. -/
def tameFixedDim (eig : Fin 3 → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin 3 => eig i = 0)).card

/-- Tame Artin conductor exponent `dim V - dim V^I` (Swan conductor `= 0`) for `dim V = 3`. -/
def tameConductorExp (eig : Fin 3 → ZMod 3) : ℕ :=
  3 - tameFixedDim eig

/-- Inertia character exponents of `ρ ⊗ η` when twisting by a tame cubic character `c : ZMod 3`. -/
def twistEigenvalues (eig : Fin 3 → ZMod 3) (c : ZMod 3) : Fin 3 → ZMod 3 :=
  fun i => eig i + c

/-- Tame inertia eigenvalues `(0, 1, 2)` of `χ₃|_{I_{41959}} = 1 ⊕ ω ⊕ ω⁻¹`. -/
def chi3Inertia : Fin 3 → ZMod 3 := fun i => (i : ZMod 3)

/-- Exact tame cubic twist conductor-exponent theorem (`B83`): for EVERY `c : ZMod 3`
(both trivial `c = 0` and the two primitive ramified cubic twists `c = 1, 2`),
`#{i : Fin 3 | (i : ZMod 3) + c = 0} = 1`, so `dim (V ⊗ η)^I = 1` and the Artin conductor
exponent is ALWAYS `3 - 1 = 2` (never `3` or `5`). -/
theorem b83_tame_cubic_twist_conductor_exp_eq_two (c : ZMod 3) :
    tameFixedDim (twistEigenvalues chi3Inertia c) = 1 ∧
    tameConductorExp (twistEigenvalues chi3Inertia c) = 2 := by
  fin_cases c <;> decide

/-- General conceptual form of `B83`: for any 3-dimensional tame `C₃`-representation whose
three inertia characters permute `ZMod 3` bijectively, twisting by ANY `c : ZMod 3` keeps
fixed-space dimension `1` and conductor exponent `2`. -/
theorem b83_bijective_inertia_twist_conductor_exp_eq_two
    (eig : Fin 3 → ZMod 3) (hbij : Function.Bijective eig) (c : ZMod 3) :
    tameFixedDim (twistEigenvalues eig c) = 1 ∧
    tameConductorExp (twistEigenvalues eig c) = 2 := by
  obtain ⟨i₀, hi₀, huniq⟩ := hbij.existsUnique (-c)
  have hfilter : Finset.univ.filter (fun i : Fin 3 => eig i + c = 0) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact huniq i (eq_neg_of_add_eq_zero_left h)
    · rintro rfl
      rw [hi₀, neg_add_cancel]
  have hfix : tameFixedDim (twistEigenvalues eig c) = 1 := by
    unfold tameFixedDim twistEigenvalues
    rw [hfilter, Finset.card_singleton]
  exact ⟨hfix, by unfold tameConductorExp; rw [hfix]⟩

/-- Layer-2 non-vacuity witness for `B83`: nontrivial ramified cubic twist `c = 1 : ZMod 3`
(`c ≠ 0`) on `chi3Inertia` has `dim (V ⊗ η)^I = 1` and conductor exponent `2 ≠ 3`. -/
theorem b83_exists_nontrivial_satisfier :
    ∃ c : ZMod 3,
      c ≠ 0 ∧
      tameFixedDim chi3Inertia = 1 ∧
      tameConductorExp chi3Inertia = 2 ∧
      tameFixedDim (twistEigenvalues chi3Inertia c) = 1 ∧
      tameConductorExp (twistEigenvalues chi3Inertia c) = 2 ∧
      tameConductorExp (twistEigenvalues chi3Inertia c) ≠ 3 := by
  refine ⟨1, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · exact (b83_tame_cubic_twist_conductor_exp_eq_two 1).1
  · exact (b83_tame_cubic_twist_conductor_exp_eq_two 1).2

/-- Layer-2 falsifiability witness for `B83`: if `ρ` has trivial inertia `![0, 0, 0]` (unramified),
twisting by `c = 1 : ZMod 3` jumps the conductor exponent from `0` to `3 ≠ 2`. -/
theorem b83_exists_counterexample_for_trivial_inertia :
    ∃ (eig : Fin 3 → ZMod 3) (c : ZMod 3),
      eig = ![0, 0, 0] ∧
      c = 1 ∧
      tameConductorExp eig = 0 ∧
      tameConductorExp (twistEigenvalues eig c) = 3 ∧
      tameConductorExp (twistEigenvalues eig c) ≠ 2 := by
  exact ⟨![0, 0, 0], 1, rfl, rfl, by decide, by decide, by decide⟩


/-! ## Part C: GRH-Free Principal-Ideal Reciprocity Obstruction (`B84`) -/

/-- Fractional-ideal divisor `(α) = 𝔭_p - 𝔭_q` supported on two primes `p, q : P` with
valuation `+1` at `p`, `-1` at `q`, and `0` elsewhere. -/
noncomputable def twoPrimeDivisor {P : Type*} (p q : P) : P →₀ ℤ :=
  Finsupp.single p 1 - Finsupp.single q 1

theorem twoPrimeDivisor_valuations {P : Type*} [DecidableEq P] {p q : P} (hpq : p ≠ q) :
    twoPrimeDivisor p q p = 1 ∧
    twoPrimeDivisor p q q = -1 ∧
    ∀ r : P, r ≠ p → r ≠ q → twoPrimeDivisor p q r = 0 := by
  unfold twoPrimeDivisor
  refine ⟨by simp [hpq], by simp [hpq.symm], ?_⟩
  intro r hrp hrq
  simp [Finsupp.sub_apply, hrp.symm, hrq.symm]

/-- Additive homomorphism `ℤ →+ Additive G` sending `e ↦ g ^ e`. -/
def zpowAddHom {G : Type*} [CommGroup G] (g : G) : ℤ →+ Additive G where
  toFun e := Additive.ofMul (g ^ e)
  map_zero' := by simp
  map_add' a b := by simp [zpow_add]

/-- Multiplicative evaluation of a prime-ideal character `ψ : P → G` on a fractional-ideal
divisor `D : P →₀ ℤ`. -/
noncomputable def evalDivisor {P G : Type*} [CommGroup G] (ψ : P → G) (D : P →₀ ℤ) : G :=
  Additive.toMul (Finsupp.liftAddHom (fun 𝔭 : P => zpowAddHom (ψ 𝔭)) D)

theorem evalDivisor_twoPrimeDivisor {P G : Type*} [CommGroup G] (ψ : P → G) (p q : P) :
    evalDivisor ψ (twoPrimeDivisor p q) = ψ p * (ψ q)⁻¹ := by
  unfold evalDivisor twoPrimeDivisor
  rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
  simp [zpowAddHom, div_eq_mul_inv]

/-- Modulus-`1` principal-ideal equality (`B84`): if `ψ` vanishes on `(α) = 𝔭_p - 𝔭_q`
(`evalDivisor ψ (twoPrimeDivisor p q) = 1`), then `ψ p = ψ q`. -/
theorem modulus_one_principal_ideal_eq {P G : Type*} [CommGroup G]
    (ψ : P → G) (p q : P)
    (h_prin : evalDivisor ψ (twoPrimeDivisor p q) = 1) :
    ψ p = ψ q := by
  rw [evalDivisor_twoPrimeDivisor] at h_prin
  exact mul_inv_eq_one.mp h_prin

/-- Exact order-`5` (`5B`) vs order-`3` (`3A`) incompatibility in any monoid. -/
theorem order5_order3_incompatible_monoid {M : Type*} [Monoid M]
    (ζ : M) (h5 : ζ ^ 5 = 1) (hne : ζ ≠ 1) :
    ζ ^ 3 ≠ 1 := by
  intro h3
  have h6 : ζ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h3, one_pow]
  have h1 : ζ = 1 := by
    calc
      ζ = 1 * ζ := (one_mul ζ).symm
      _ = ζ ^ 5 * ζ := by rw [h5]
      _ = ζ ^ 6 := by rw [← pow_succ]
      _ = 1 := h6
  exact hne h1

/-- Exact order-`5` vs order-`3` incompatibility in `ℂ`. -/
theorem order5_order3_incompatible_complex (ζ : ℂ) (h5 : ζ ^ 5 = 1) (hne : ζ ≠ 1) :
    ζ ^ 3 ≠ 1 :=
  order5_order3_incompatible_monoid ζ h5 hne

/-- Unconditional GRH-free principal-ideal reciprocity obstruction (`B84`):
if a modulus-`1` character `ψ : P → ℂˣ` vanishes on the principal divisor `(α) = 𝔭_p - 𝔭_q`,
`q` stays in class `5B` (`(ψ q)^5 = 1` and `ψ q ≠ 1`), and a candidate twin flips `p` into
class `3A` (`(ψ p)^3 = 1`), then `False` follows unconditionally! -/
theorem b84_grh_free_principal_ideal_reciprocity_obstruction
    {P : Type*} (ψ : P → ℂˣ) (p q : P)
    (h_prin : evalDivisor ψ (twoPrimeDivisor p q) = 1)
    (hq_5B_pow : (ψ q : ℂ) ^ 5 = 1)
    (hq_5B_nontriv : (ψ q : ℂ) ≠ 1)
    (hp_3A_flip : (ψ p : ℂ) ^ 3 = 1) :
    False := by
  have hpq : ψ p = ψ q := modulus_one_principal_ideal_eq ψ p q h_prin
  have hpqC : (ψ p : ℂ) = (ψ q : ℂ) := congrArg Units.val hpq
  rw [hpqC] at hp_3A_flip
  exact order5_order3_incompatible_complex (ψ q : ℂ) hq_5B_pow hq_5B_nontriv hp_3A_flip

/-- Exact prime witnesses for `Fable_Theta` (`p = 419, q = 2`) and `Fable_Xi` (`p = 443, q = 2`). -/
theorem b84_fable_theta_xi_prime_witnesses :
    Nat.Prime 419 ∧ Nat.Prime 443 ∧ Nat.Prime 2 ∧ 419 ≠ 2 ∧ 443 ≠ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide⟩

/-- Layer-2 non-vacuity witness for `B84`: `ζ₅ = exp(2πi / 5) ∈ ℂ` satisfies `ζ₅ ^ 5 = 1`,
`ζ₅ ≠ 1`, and `ζ₅ ^ 3 ≠ 1`, and realizes a genuine order-`5` modulus-`1` character on
`(α_{419,2}) = 𝔭_{419} - 𝔭_2`. -/
theorem b84_exists_nontrivial_satisfier :
    ∃ (ζ : ℂ) (ψ : ℕ → ℂˣ),
      ζ = Complex.exp (2 * Real.pi * Complex.I / 5) ∧
      ζ ^ 5 = 1 ∧
      ζ ≠ 1 ∧
      ζ ^ 3 ≠ 1 ∧
      evalDivisor ψ (twoPrimeDivisor 419 2) = 1 ∧
      (ψ 2 : ℂ) = ζ ∧
      (ψ 419 : ℂ) ^ 3 ≠ 1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ5 : ζ ^ 5 = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    dsimp [ζ] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero (by norm_num)
        exact_mod_cast Real.pi_ne_zero
      · exact Complex.I_ne_zero
    have hdiv : (2 * (Real.pi : ℂ) * Complex.I) * (1 / 5 : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      calc
        (2 * (Real.pi : ℂ) * Complex.I) * (1 / 5 : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I / 5 := by ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := mul_comm _ _
    have hrat : (1 / 5 : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi_ne hdiv
    have h5nC : (1 : ℂ) = ((5 * n : ℤ) : ℂ) := by
      push_cast
      calc
        (1 : ℂ) = 5 * (1 / 5 : ℂ) := by norm_num
        _ = 5 * (n : ℂ) := by rw [hrat]
    have h5n : (1 : ℤ) = 5 * n := by exact_mod_cast h5nC
    omega
  have hζ3 : ζ ^ 3 ≠ 1 := order5_order3_incompatible_complex ζ hζ5 hζ_ne1
  have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let uζ : ℂˣ := Units.mk0 ζ hζ_ne0
  let ψ : ℕ → ℂˣ := fun _ => uζ
  have hprin : evalDivisor ψ (twoPrimeDivisor 419 2) = 1 := by
    rw [evalDivisor_twoPrimeDivisor]
    simp [ψ]
  exact ⟨ζ, ψ, rfl, hζ5, hζ_ne1, hζ3, hprin, rfl, hζ3⟩

/-- Layer-2 falsifiability witness for `B84`: dropping the nontriviality hypothesis `ζ ≠ 1`
allows `ζ = 1`, which satisfies both `ζ ^ 5 = 1` and `ζ ^ 3 = 1`. -/
theorem b84_exists_counterexample_when_trivial :
    ∃ ζ : ℂ, ζ = 1 ∧ ζ ^ 5 = 1 ∧ ζ ^ 3 = 1 :=
  ⟨1, rfl, by norm_num, by norm_num⟩

end Wave4Artin

#print axioms Wave4Artin.NontrivialPrimeWeight.exists_prime_pos_weight
#print axioms Wave4Artin.weighted_euler_discrepancy_lower_bound
#print axioms Wave4Artin.proper_euler_presentation_degree_ge_four
#print axioms Wave4Artin.degree_three_no_proper_euler_presentation
#print axioms Wave4Artin.ordZetaL_expand
#print axioms Wave4Artin.brauer_hecke_pole_transfer
#print axioms Wave4Artin.erh_multiplicity_four_identity
#print axioms Wave4Artin.erh_multiplicity_four_lower_bound
#print axioms Wave4Artin.theta_xi_and_chi4_sharpness_evaluations
#print axioms Wave4Artin.b82_exists_nontrivial_satisfier
#print axioms Wave4Artin.b82_exists_counterexample_without_prime_mass
#print axioms Wave4Artin.b83_prime_41959_invariants
#print axioms Wave4Artin.b83_tame_cubic_twist_conductor_exp_eq_two
#print axioms Wave4Artin.b83_bijective_inertia_twist_conductor_exp_eq_two
#print axioms Wave4Artin.b83_exists_nontrivial_satisfier
#print axioms Wave4Artin.b83_exists_counterexample_for_trivial_inertia
#print axioms Wave4Artin.twoPrimeDivisor_valuations
#print axioms Wave4Artin.evalDivisor_twoPrimeDivisor
#print axioms Wave4Artin.modulus_one_principal_ideal_eq
#print axioms Wave4Artin.order5_order3_incompatible_monoid
#print axioms Wave4Artin.order5_order3_incompatible_complex
#print axioms Wave4Artin.b84_grh_free_principal_ideal_reciprocity_obstruction
#print axioms Wave4Artin.b84_fable_theta_xi_prime_witnesses
#print axioms Wave4Artin.b84_exists_nontrivial_satisfier
#print axioms Wave4Artin.b84_exists_counterexample_when_trivial
