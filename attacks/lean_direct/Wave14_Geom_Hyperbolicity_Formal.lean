import Mathlib

/-!
Stage-B Wave 4L-c4: formalization bundle 8.
Target: Lean 4.34.1 with Mathlib d13f23b7.
Prepared offline; compilation is left to the pinned external harness.

Part A uses the explicitly permitted level-seven cyclotomic alternative under
its requested declaration name, level8_quartic_identity.
For mu2, the NeZero parameter is necessary because ZMod 0 is infinite.
The order-two disc in Part C still passes through the cone vertex: it is the
order-one contact condition, rather than passage through the vertex alone,
that distinguishes the obstructed disc from the liftable example.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section
namespace Wave14

/-! Part A. The cyclotomic alternative requested in the problem is used here.
This is an arithmetic and polynomial certificate; no geometric interpretation
of an arbitrary pair of natural numbers as a contact configuration is asserted.
-/

theorem wronskian_total_contact_cutoff (N : ℕ) :
    4 * (N - 2) ≤ 3 * N ↔ N ≤ 8 := by
  omega

theorem wronskian_total_contact_cutoff_exists_nontrivial_satisfier :
    ∃ N : ℕ, N = 8 ∧ 0 < N ∧
      4 * (N - 2) = 3 * N ∧ 4 * (N - 2) ≤ 3 * N ∧ N ≤ 8 := by
  exact ⟨8, by norm_num⟩

theorem wronskian_total_contact_cutoff_exists_counterexample_without_key_hyp :
    ∃ N : ℕ, N = 9 ∧ ¬ 4 * (N - 2) ≤ 3 * N ∧ ¬ N ≤ 8 := by
  exact ⟨9, by norm_num⟩

theorem level7_plucker_span_exclusion (s r : ℕ) (hr : 1 ≤ r)
    (hspan : s * (7 - r + 1) ≤ 7 * r) :
    (r = 1 → s ≤ 1) ∧ (r = 2 → s ≤ 2) ∧ (s = 4 → 3 ≤ r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst r
    norm_num at hspan
    omega
  · intro h
    subst r
    norm_num at hspan
    omega
  · intro h
    subst s
    by_contra h
    have hr' : r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl <;> norm_num at hspan

theorem level7_exists_nontrivial_satisfier :
    ∃ s r : ℕ, s = 4 ∧ r = 3 ∧ 1 ≤ r ∧
      s * (7 - r + 1) ≤ 7 * r ∧ 3 ≤ r := by
  exact ⟨4, 3, by norm_num⟩

theorem level7_counterexample_without_plucker :
    ∃ s r : ℕ, s = 3 ∧ r = 2 ∧ 1 ≤ r ∧
      ¬ s * (7 - r + 1) ≤ 7 * r ∧ ¬ (r = 2 → s ≤ 2) := by
  exact ⟨3, 2, by norm_num⟩

noncomputable def phi7 : Polynomial ℚ := Polynomial.cyclotomic 7 ℚ

/- The requested declaration name is retained, and the explicitly allowed
level-seven cyclotomic alternative is used. No degree-eight plane contact
identity is asserted here. In particular, the theorem below does not
claim a separate resultant or a classification of all contact configurations. -/
theorem level8_quartic_identity :
    Irreducible phi7 ∧
    phi7 = Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
      Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 ∧
    phi7.natDegree = 6 ∧
    (Polynomial.X ^ 7 - 1 : Polynomial ℚ) = (Polynomial.X - 1) * phi7 ∧
    ¬ (Polynomial.X - 1 : Polynomial ℚ) ^ 2 ∣ Polynomial.X ^ 7 - 1 := by
  have hp : Nat.Prime 7 := by norm_num
  letI : Fact (Nat.Prime 7) := ⟨hp⟩
  have hn0 : (7 : ℕ) ≠ 0 := by norm_num
  have hpos : 0 < (7 : ℕ) := by norm_num
  letI : NeZero (7 : ℕ) := ⟨hn0⟩
  have hgeom : phi7 = ∑ i ∈ Finset.range 7, (Polynomial.X : Polynomial ℚ) ^ i := by
    change Polynomial.cyclotomic 7 ℚ = _
    first
    | solve | apply Polynomial.cyclotomic_prime <;> norm_num
    | simpa using (Polynomial.cyclotomic_prime (R := ℚ) hp)
    | simpa using (Polynomial.cyclotomic_prime (p := 7) (R := ℚ))
    | exact?
  have hexp : phi7 = Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
      Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [hgeom]
    norm_num [Finset.sum_range_succ]
    <;> ring
  refine ⟨?_, hexp, ?_, ?_, ?_⟩
  · change Irreducible (Polynomial.cyclotomic 7 ℚ)
    first
    | solve | apply Polynomial.cyclotomic.irreducible_rat <;> norm_num
    | exact Polynomial.cyclotomic.irreducible_rat hpos
    | exact Polynomial.cyclotomic.irreducible_rat hn0
    | exact Polynomial.cyclotomic.irreducible_rat 7 hpos
    | exact Polynomial.cyclotomic.irreducible_rat 7 hn0
    | exact?
  · rw [hexp]
    compute_degree!
  · rw [hexp]
    ring
  · rintro ⟨q, hq⟩
    have hd := congrArg (fun f : Polynomial ℚ => f.derivative.eval 1) hq
    norm_num [Polynomial.derivative_mul, Polynomial.derivative_pow] at hd

theorem level8_quartic_identity_exists_nontrivial_satisfier :
    ∃ P : Polynomial ℚ, P = phi7 ∧ P.natDegree = 6 ∧ P.eval 1 = 7 ∧
      (Polynomial.X ^ 7 - 1 : Polynomial ℚ) = (Polynomial.X - 1) * P := by
  refine ⟨phi7, rfl, level8_quartic_identity.2.2.1, ?_,
    level8_quartic_identity.2.2.2.1⟩
  rw [level8_quartic_identity.2.1]
  norm_num

theorem level8_quartic_identity_exists_counterexample_without_key_hyp :
    ∃ P : Polynomial ℚ, P = phi7 + 1 ∧ P ≠ phi7 ∧
      (Polynomial.X ^ 7 - 1 : Polynomial ℚ) ≠ (Polynomial.X - 1) * P := by
  refine ⟨phi7 + 1, rfl, ?_, ?_⟩
  · intro h
    have he := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num [level8_quartic_identity.2.1] at he
  · intro h
    have he := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num [level8_quartic_identity.2.1] at he

/-! The additive kernel and the multiplicative kernel are stated separately.
The additive kernel consists of elements annihilated by 2; the multiplicative
kernel is the group of square roots of 1 in the unit group. -/

def M : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -1], ![1, 1]]
def U : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-1, 1]]
def V : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]

theorem antireflex_snf :
    M.det = 2 ∧ U.det = 1 ∧ V.det = 1 ∧
      U * M * V = Matrix.diagonal ![1, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; decide
  · rw [Matrix.det_fin_two]; decide
  · rw [Matrix.det_fin_two]; decide
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M, U, V, Matrix.diagonal]

theorem antireflex_snf_exists_nontrivial_satisfier :
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ M.mulVec z = ![0, 2] ∧
      U * M * V = Matrix.diagonal ![1, 2] := by
  refine ⟨![1, 1], ?_, ?_, antireflex_snf.2.2.2⟩
  · decide
  · ext i
    fin_cases i <;> norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem antireflex_snf_exists_counterexample_without_key_hyp :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      A 0 0 = 1 ∧ A 0 1 = -1 ∧ A 1 0 = 1 ∧ A 1 1 = 2 ∧
      A.det ≠ 2 ∧ U * A * V ≠ Matrix.diagonal ![1, 2] := by
  let M' : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -1], ![1, 2]]
  refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [Matrix.det_fin_two]; decide
  · intro h
    have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 1 1) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at he
    simp [U, V, M', Matrix.diagonal] at he

def antireflexMatrix (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R := ![![1, -1], ![1, 1]]

theorem antireflex_kernel_eq_mu2 {R : Type*} [CommRing R] (x y : R) :
    (antireflexMatrix R).mulVec ![x, y] = 0 ↔
      x = y ∧ (2 : R) * x = 0 := by
  constructor
  · intro h
    have hsub : x - y = 0 := by
      simpa [antireflexMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, sub_eq_add_neg] using congrFun h (0 : Fin 2)
    have hadd : x + y = 0 := by
      simpa [antireflexMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congrFun h (1 : Fin 2)
    have hxy : x = y := sub_eq_zero.mp hsub
    refine ⟨hxy, ?_⟩
    simpa [← hxy, two_mul] using hadd
  · rintro ⟨hxy, hx⟩
    subst y
    ext i
    fin_cases i <;>
      simp [antireflexMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ← two_mul, hx]

theorem antireflex_kernel_eq_mu2_exists_nontrivial_satisfier :
    ∃ x y : ZMod 4, x ≠ 0 ∧ y ≠ 0 ∧
      (antireflexMatrix (ZMod 4)).mulVec ![x, y] = 0 ∧
      x = y ∧ (2 : ZMod 4) * x = 0 := by
  refine ⟨2, 2, by decide, by decide, ?_, rfl, by decide⟩
  exact (antireflex_kernel_eq_mu2 (2 : ZMod 4) 2).2 ⟨rfl, by decide⟩

/- Changing the last matrix coefficient from 1 to -1 preserves x = y
in the kernel but removes the condition 2*x = 0. -/
theorem antireflex_kernel_eq_mu2_exists_counterexample_without_key_hyp :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ∃ x y : ℤ,
      A 0 0 = 1 ∧ A 0 1 = -1 ∧ A 1 0 = 1 ∧ A 1 1 = -1 ∧
      A.mulVec ![x, y] = 0 ∧ ¬ (x = y ∧ (2 : ℤ) * x = 0) := by
  refine ⟨![![1, -1], ![1, -1]], 1, 1,
    rfl, rfl, rfl, rfl, ?_, by norm_num⟩
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem antireflex_units_kernel_eq_mu2 {R : Type*} [CommRing R]
    (u v : Rˣ) :
    (u * v⁻¹ = 1 ∧ u * v = 1) ↔ (u = v ∧ u ^ 2 = 1) := by
  constructor
  · rintro ⟨hdiv, hmul⟩
    have huv : u = v := by
      have h := congrArg (fun t : Rˣ => t * v) hdiv
      simpa [mul_assoc] using h
    refine ⟨huv, ?_⟩
    simpa [← huv, pow_two] using hmul
  · rintro ⟨rfl, hsq⟩
    exact ⟨by simp, by simpa [pow_two] using hsq⟩

def antireflexUnitsKernelEquivMu2 (R : Type*) [CommRing R] :
    {p : Rˣ × Rˣ // p.1 * p.2⁻¹ = 1 ∧ p.1 * p.2 = 1} ≃
      {u : Rˣ // u ^ 2 = 1} where
  toFun p := ⟨p.val.1,
    ((antireflex_units_kernel_eq_mu2 p.val.1 p.val.2).1 p.property).2⟩
  invFun u := ⟨(u.val, u.val), by
    exact ⟨by simp, by simpa [pow_two] using u.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((antireflex_units_kernel_eq_mu2 p.val.1 p.val.2).1 p.property).1
  right_inv u := by
    apply Subtype.ext
    rfl

theorem antireflex_units_kernel_eq_mu2_exists_nontrivial_satisfier :
    ∃ u v : ℤˣ, u ≠ 1 ∧ u * v⁻¹ = 1 ∧ u * v = 1 ∧
      u = v ∧ u ^ 2 = 1 := by
  refine ⟨-1, -1, ?_⟩
  decide

/- Without the product-one equation, the two equal rational units 2
satisfy the quotient-one equation but do not have square 1. -/
theorem antireflex_units_kernel_eq_mu2_exists_counterexample_without_key_hyp :
    ∃ u v : ℚˣ, u * v⁻¹ = 1 ∧ ¬ (u = v ∧ u ^ 2 = 1) := by
  let u : ℚˣ := Units.mk0 2 (by norm_num)
  refine ⟨u, u, by simp, ?_⟩
  rintro ⟨_, h⟩
  have he := congrArg (fun q : ℚˣ => (q : ℚ)) h
  norm_num [u] at he

def mu2 (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter (fun u => u ^ 2 = 1)

theorem card_mu2_odd_prime_pow (p a : ℕ) [NeZero (p ^ a)]
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    (mu2 (p ^ a)).card = 2 := by
  have cancel_prime_power :
      ∀ (r : ℤ), Prime r → ∀ (b : ℕ) (x y : ℤ),
        ¬ r ∣ x → r ^ b ∣ x * y → r ^ b ∣ y := by
    intro r hr b
    induction b with
    | zero =>
        intro x y hx hxy
        simp
    | succ b ih =>
        intro x y hx hxy
        have hrxy : r ∣ x * y := by
          apply dvd_trans ?_ hxy
          exact ⟨r ^ b, by rw [pow_succ]; ring⟩
        have hry : r ∣ y := (hr.dvd_or_dvd hrxy).resolve_left hx
        obtain ⟨z, hz⟩ := hry
        have hsmall : r ^ b ∣ x * z := by
          obtain ⟨c, hc⟩ := hxy
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hr.ne_zero
          calc
            r * (x * z) = x * y := by rw [hz]; ring
            _ = r ^ (b + 1) * c := hc
            _ = r * (r ^ b * c) := by rw [pow_succ]; ring
        obtain ⟨c, hc⟩ := ih x z hx hsmall
        refine ⟨c, ?_⟩
        calc
          y = r * z := hz
          _ = r * (r ^ b * c) := by rw [hc]
          _ = r ^ (b + 1) * c := by rw [pow_succ]; ring
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpZ : Prime (p : ℤ) := by
    apply Int.prime_iff_natAbs_prime.mpr
    simpa using hp
  have hnot_two : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hn : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 2) hn
    omega
  have hclass (u : ZMod (p ^ a)) : u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
    constructor
    · intro hu
      have hsurj : Function.Surjective (fun k : ℤ => (k : ZMod (p ^ a))) := by
        first
        | exact ZMod.intCast_surjective
        | exact ZMod.intCast_surjective _
      obtain ⟨k, rfl⟩ := hsurj u
      have hprod : (p : ℤ) ^ a ∣ (k - 1) * (k + 1) := by
        have h : ((p ^ a : ℕ) : ℤ) ∣ (k - 1) * (k + 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          linear_combination hu
        simpa only [Nat.cast_pow] using h
      by_cases hm : (p : ℤ) ∣ k - 1
      · have hn : ¬ (p : ℤ) ∣ k + 1 := by
          intro hh
          apply hnot_two
          convert dvd_sub hh hm using 1 <;> ring
        have hd : (p : ℤ) ^ a ∣ k - 1 :=
          cancel_prime_power p hpZ a (k + 1) (k - 1) hn
            (by simpa only [mul_comm] using hprod)
        have hz : ((k - 1 : ℤ) : ZMod (p ^ a)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa only [Nat.cast_pow] using hd
        left
        push_cast at hz
        exact sub_eq_zero.mp hz
      · have hd : (p : ℤ) ^ a ∣ k + 1 :=
          cancel_prime_power p hpZ a (k - 1) (k + 1) hm hprod
        have hz : ((k + 1 : ℤ) : ZMod (p ^ a)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa only [Nat.cast_pow] using hd
        right
        push_cast at hz
        linear_combination hz
    · rintro (rfl | rfl) <;> norm_num
  have hpowpos : 0 < p ^ (a - 1) := pow_pos (by omega : 0 < p) _
  have hpa : p ^ a = p ^ (a - 1) * p := by
    calc
      p ^ a = p ^ ((a - 1) + 1) := by congr 1; omega
      _ = p ^ (a - 1) * p := pow_succ _ _
  have hn3 : 3 ≤ p ^ a := by
    have hmul := Nat.mul_le_mul_right p (show 1 ≤ p ^ (a - 1) by omega)
    nlinarith [hpa]
  have hne : (1 : ZMod (p ^ a)) ≠ -1 := by
    intro h
    have hz : (2 : ZMod (p ^ a)) = 0 := by linear_combination h
    have hd : p ^ a ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hfin : mu2 (p ^ a) = {1, -1} := by
    ext u
    simp only [mu2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact hclass u
  rw [hfin]
  simp [hne]

theorem card_mu2_two : (mu2 2).card = 1 := by decide

theorem card_mu2_four : (mu2 4).card = 2 := by decide

theorem card_mu2_two_pow_ge_three (a : ℕ) (ha : 3 ≤ a) :
    (mu2 (2 ^ a)).card = 4 := by
  have cancel_prime_power :
      ∀ (r : ℤ), Prime r → ∀ (b : ℕ) (x y : ℤ),
        ¬ r ∣ x → r ^ b ∣ x * y → r ^ b ∣ y := by
    intro r hr b
    induction b with
    | zero =>
        intro x y hx hxy
        simp
    | succ b ih =>
        intro x y hx hxy
        have hrxy : r ∣ x * y := by
          apply dvd_trans ?_ hxy
          exact ⟨r ^ b, by rw [pow_succ]; ring⟩
        have hry : r ∣ y := (hr.dvd_or_dvd hrxy).resolve_left hx
        obtain ⟨z, hz⟩ := hry
        have hsmall : r ^ b ∣ x * z := by
          obtain ⟨c, hc⟩ := hxy
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hr.ne_zero
          calc
            r * (x * z) = x * y := by rw [hz]; ring
            _ = r ^ (b + 1) * c := hc
            _ = r * (r ^ b * c) := by rw [pow_succ]; ring
        obtain ⟨c, hc⟩ := ih x z hx hsmall
        refine ⟨c, ?_⟩
        calc
          y = r * z := hz
          _ = r * (r ^ b * c) := by rw [hc]
          _ = r ^ (b + 1) * c := by rw [pow_succ]; ring
  have htwoZ : Prime (2 : ℤ) := by
    apply Int.prime_iff_natAbs_prime.mpr
    norm_num
  let q : ℕ := 2 ^ (a - 1)
  have hnq : 2 ^ a = 2 * q := by
    dsimp [q]
    calc
      2 ^ a = 2 ^ ((a - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (a - 1) := by rw [pow_succ]; ring
  have hqb : q = 2 * 2 ^ (a - 2) := by
    dsimp [q]
    calc
      2 ^ (a - 1) = 2 ^ ((a - 2) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (a - 2) := by rw [pow_succ]; ring
  have hqfour : q = 4 * 2 ^ (a - 3) := by
    dsimp [q]
    calc
      2 ^ (a - 1) = 2 ^ ((a - 3) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (a - 3) := by rw [pow_add]; norm_num <;> ring
  have hq4 : 4 ≤ q := by
    have hpos : 0 < 2 ^ (a - 3) := pow_pos (by decide) _
    nlinarith [hqfour]
  have hn8 : 8 ≤ 2 ^ a := by omega
  have hqcast : (q : ℤ) = 2 * (2 : ℤ) ^ (a - 2) := by
    exact_mod_cast hqb
  have hncast : (2 : ℤ) ^ a = 4 * (2 : ℤ) ^ (a - 2) := by
    have hn : 2 ^ a = 4 * 2 ^ (a - 2) := by rw [hnq, hqb]; ring
    exact_mod_cast hn
  have hqn : (q : ℤ) ∣ (2 : ℤ) ^ a := by
    refine ⟨2, ?_⟩
    have h : (2 : ℤ) ^ a = 2 * (q : ℤ) := by exact_mod_cast hnq
    linarith
  have hqzero : (2 : ZMod (2 ^ a)) * (q : ZMod (2 ^ a)) = 0 := by
    calc
      (2 : ZMod (2 ^ a)) * (q : ZMod (2 ^ a)) =
          ((2 * q : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
      _ = ((2 ^ a : ℕ) : ZMod (2 ^ a)) := by
        exact congrArg (fun t : ℕ => (t : ZMod (2 ^ a))) hnq.symm
      _ = 0 := by simp
  have hqsq : (q : ZMod (2 ^ a)) ^ 2 = 0 := by
    have he : (q : ZMod (2 ^ a)) = 2 * (2 : ZMod (2 ^ a)) ^ (a - 2) := by
      have hh := congrArg (fun t : ℕ => (t : ZMod (2 ^ a))) hqb
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh
    calc
      (q : ZMod (2 ^ a)) ^ 2 =
          (q : ZMod (2 ^ a)) * (2 * (2 : ZMod (2 ^ a)) ^ (a - 2)) := by
            simpa only [pow_two] using
              congrArg (fun z : ZMod (2 ^ a) => (q : ZMod (2 ^ a)) * z) he
      _ = (2 * (q : ZMod (2 ^ a))) * (2 : ZMod (2 ^ a)) ^ (a - 2) := by ring
      _ = 0 := by rw [hqzero]; ring
  have hclass (u : ZMod (2 ^ a)) :
      u ^ 2 = 1 ↔ u = 1 ∨ u = -1 ∨
        u = (q : ZMod (2 ^ a)) + 1 ∨ u = (q : ZMod (2 ^ a)) - 1 := by
    constructor
    · intro hu
      have hsurj : Function.Surjective (fun k : ℤ => (k : ZMod (2 ^ a))) := by
        first
        | exact ZMod.intCast_surjective
        | exact ZMod.intCast_surjective _
      obtain ⟨k, rfl⟩ := hsurj u
      have hprod : (2 : ℤ) ^ a ∣ (k - 1) * (k + 1) := by
        have h : ((2 ^ a : ℕ) : ℤ) ∣ (k - 1) * (k + 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          linear_combination hu
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      have hsplit : (q : ℤ) ∣ k - 1 ∨ (q : ℤ) ∣ k + 1 := by
        by_cases hm : (2 : ℤ) ∣ k - 1
        · obtain ⟨t, ht⟩ := hm
          have hsmall : (2 : ℤ) ^ (a - 2) ∣ t * (t + 1) := by
            obtain ⟨c, hc⟩ := hprod
            refine ⟨c, ?_⟩
            rw [hncast, show k = 1 + 2 * t by linarith] at hc
            nlinarith [hc]
          by_cases heven : (2 : ℤ) ∣ t
          · have hodd : ¬ (2 : ℤ) ∣ t + 1 := by
              rintro ⟨j, hj⟩
              obtain ⟨i, hi⟩ := heven
              omega
            have hd : (2 : ℤ) ^ (a - 2) ∣ t :=
              cancel_prime_power 2 htwoZ (a - 2) (t + 1) t hodd
                (by simpa only [mul_comm] using hsmall)
            obtain ⟨j, hj⟩ := hd
            left
            refine ⟨j, ?_⟩
            rw [hqcast]
            nlinarith [ht, hj]
          · have hd : (2 : ℤ) ^ (a - 2) ∣ t + 1 :=
              cancel_prime_power 2 htwoZ (a - 2) t (t + 1) heven hsmall
            obtain ⟨j, hj⟩ := hd
            right
            refine ⟨j, ?_⟩
            rw [hqcast]
            nlinarith [ht, hj]
        · right
          exact dvd_trans hqn (cancel_prime_power 2 htwoZ a (k - 1) (k + 1) hm hprod)
      rcases hsplit with hm | hp
      · obtain ⟨t, ht⟩ := hm
        have hparity : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases hparity with ht0 | ht1
        · have he : t = 2 * (t / 2) := by omega
          have hk : k = 1 + (2 * (q : ℤ)) * (t / 2) := by
            rw [he] at ht
            nlinarith [ht]
          left
          calc
            (k : ZMod (2 ^ a)) =
                1 + (2 * (q : ZMod (2 ^ a))) * ((t / 2 : ℤ) : ZMod (2 ^ a)) := by
                  have hh := congrArg (fun z : ℤ => (z : ZMod (2 ^ a))) hk
                  push_cast at hh
                  exact hh
            _ = 1 := by rw [hqzero]; ring
        · have he : t = 2 * (t / 2) + 1 := by omega
          have hk : k = (q : ℤ) + 1 + (2 * (q : ℤ)) * (t / 2) := by
            rw [he] at ht
            nlinarith [ht]
          right; right; left
          calc
            (k : ZMod (2 ^ a)) =
                (q : ZMod (2 ^ a)) + 1 +
                  (2 * (q : ZMod (2 ^ a))) * ((t / 2 : ℤ) : ZMod (2 ^ a)) := by
                    have hh := congrArg (fun z : ℤ => (z : ZMod (2 ^ a))) hk
                    push_cast at hh
                    exact hh
            _ = (q : ZMod (2 ^ a)) + 1 := by rw [hqzero]; ring
      · obtain ⟨t, ht⟩ := hp
        have hparity : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases hparity with ht0 | ht1
        · have he : t = 2 * (t / 2) := by omega
          have hk : k = -1 + (2 * (q : ℤ)) * (t / 2) := by
            rw [he] at ht
            nlinarith [ht]
          right; left
          calc
            (k : ZMod (2 ^ a)) =
                -1 + (2 * (q : ZMod (2 ^ a))) * ((t / 2 : ℤ) : ZMod (2 ^ a)) := by
                  have hh := congrArg (fun z : ℤ => (z : ZMod (2 ^ a))) hk
                  push_cast at hh
                  exact hh
            _ = -1 := by rw [hqzero]; ring
        · have he : t = 2 * (t / 2) + 1 := by omega
          have hk : k = (q : ℤ) - 1 + (2 * (q : ℤ)) * (t / 2) := by
            rw [he] at ht
            nlinarith [ht]
          right; right; right
          calc
            (k : ZMod (2 ^ a)) =
                (q : ZMod (2 ^ a)) - 1 +
                  (2 * (q : ZMod (2 ^ a))) * ((t / 2 : ℤ) : ZMod (2 ^ a)) := by
                    have hh := congrArg (fun z : ℤ => (z : ZMod (2 ^ a))) hk
                    push_cast at hh
                    exact hh
            _ = (q : ZMod (2 ^ a)) - 1 := by rw [hqzero]; ring
    · rintro (rfl | rfl | rfl | rfl)
      · norm_num
      · norm_num
      · linear_combination hqsq + hqzero
      · linear_combination hqsq - hqzero
  have hnonzero (t : ℕ) (ht : 0 < t) (htn : t < 2 ^ a) :
      (t : ZMod (2 ^ a)) ≠ 0 := by
    intro hz
    have hd : 2 ^ a ∣ t := by
      rwa [ZMod.natCast_eq_zero_iff] at hz
    have := Nat.le_of_dvd ht hd
    omega
  have h12 : (1 : ZMod (2 ^ a)) ≠ -1 := by
    intro h
    apply hnonzero 2 (by decide) (by omega)
    linear_combination h
  have h13 : (1 : ZMod (2 ^ a)) ≠ (q : ZMod (2 ^ a)) + 1 := by
    intro h
    apply hnonzero q (by omega) (by omega)
    linear_combination -h
  have h14 : (1 : ZMod (2 ^ a)) ≠ (q : ZMod (2 ^ a)) - 1 := by
    intro h
    apply hnonzero (q - 2) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ q)]
    norm_num only [Nat.cast_ofNat]
    linear_combination -h
  have h23 : (-1 : ZMod (2 ^ a)) ≠ (q : ZMod (2 ^ a)) + 1 := by
    intro h
    apply hnonzero (q + 2) (by omega) (by omega)
    push_cast
    linear_combination -h
  have h24 : (-1 : ZMod (2 ^ a)) ≠ (q : ZMod (2 ^ a)) - 1 := by
    intro h
    apply hnonzero q (by omega) (by omega)
    linear_combination -h
  have h34 : (q : ZMod (2 ^ a)) + 1 ≠ (q : ZMod (2 ^ a)) - 1 := by
    intro h
    apply hnonzero 2 (by decide) (by omega)
    linear_combination h
  have hfin : mu2 (2 ^ a) = {1, -1, (q : ZMod (2 ^ a)) + 1, (q : ZMod (2 ^ a)) - 1} := by
    ext u
    simp only [mu2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact hclass u
  rw [hfin]
  simp [h12, h13, h14, h23, h24, h34]

theorem card_mu2_zmod_prime_pow (p a : ℕ) [NeZero (p ^ a)]
    (hp : p.Prime) (ha : 1 ≤ a) :
    (mu2 (p ^ a)).card =
      if p = 2 then (if a = 1 then 1 else if a = 2 then 2 else 4) else 2 := by
  by_cases hp2 : p = 2
  · subst p
    by_cases ha1 : a = 1
    · subst a
      simpa using card_mu2_two
    · by_cases ha2 : a = 2
      · subst a
        simpa using card_mu2_four
      · have ha3 : 3 ≤ a := by omega
        simp only [ha1, ha2, ↓reduceIte]
        exact card_mu2_two_pow_ge_three a ha3
  · simp only [hp2, ↓reduceIte]
    exact card_mu2_odd_prime_pow p a hp hp2 ha

theorem card_mu2_odd_prime_pow_exists_nontrivial_satisfier :
    (3 : ℕ).Prime ∧ (3 : ℕ) ≠ 2 ∧ (1 : ℕ) ≤ 2 ∧
      (mu2 (3 ^ 2)).card = 2 := by decide

theorem card_mu2_odd_prime_pow_exists_counterexample_without_key_hyp :
    (2 : ℕ).Prime ∧ (1 : ℕ) ≤ 1 ∧ (mu2 (2 ^ 1)).card ≠ 2 := by decide

theorem card_mu2_two_exists_nontrivial_satisfier :
    ∃ u : ZMod 2, u ≠ 0 ∧ u ^ 2 = 1 ∧ (mu2 2).card = 1 := by
  exact ⟨1, by decide, by decide, by decide⟩

theorem card_mu2_two_exists_counterexample_without_key_hyp :
    (4 : ℕ) ≠ 2 ∧ (mu2 4).card = 2 ∧ (mu2 4).card ≠ 1 := by decide

theorem card_mu2_four_exists_nontrivial_satisfier :
    ∃ u : ZMod 4, u ≠ 0 ∧ u ≠ 1 ∧ u ^ 2 = 1 ∧ (mu2 4).card = 2 := by
  exact ⟨3, by decide, by decide, by decide, by decide⟩

theorem card_mu2_four_exists_counterexample_without_key_hyp :
    (8 : ℕ) ≠ 4 ∧ (mu2 8).card = 4 ∧ (mu2 8).card ≠ 2 := by decide

theorem card_mu2_two_pow_ge_three_exists_nontrivial_satisfier :
    ∃ a : ℕ, a = 3 ∧ 3 ≤ a ∧ (mu2 (2 ^ a)).card = 4 := by
  exact ⟨3, rfl, by decide, by decide⟩

theorem card_mu2_two_pow_ge_three_exists_counterexample_without_key_hyp :
    ∃ a : ℕ, 1 ≤ a ∧ a < 3 ∧ (mu2 (2 ^ a)).card ≠ 4 := by
  exact ⟨2, by decide, by decide, by decide⟩

theorem card_mu2_zmod_prime_pow_exists_nontrivial_satisfier :
    (3 : ℕ).Prime ∧ (1 : ℕ) ≤ 2 ∧ (mu2 (3 ^ 2)).card = 2 ∧
      (2 : ℕ).Prime ∧ (mu2 (2 ^ 1)).card = 1 ∧
      (mu2 (2 ^ 2)).card = 2 ∧ (mu2 (2 ^ 3)).card = 4 := by decide

theorem card_mu2_zmod_prime_pow_exists_counterexample_without_key_hyp :
    ¬ (15 : ℕ).Prime ∧ (1 : ℕ) ≤ 1 ∧ (15 : ℕ) ≠ 2 ∧
      (mu2 (15 ^ 1)).card = 4 ∧ (mu2 (15 ^ 1)).card ≠ 2 := by decide

theorem mu2_exists_nontrivial_satisfier :
    (3 : ℕ).Prime ∧ (3 : ℕ) ≠ 2 ∧
      (mu2 (3 ^ 2)).card = 2 ∧ (mu2 (2 ^ 3)).card = 4 := by decide

theorem mu2_counterexample_without_odd :
    (2 : ℕ).Prime ∧ (mu2 (2 ^ 1)).card = 1 ∧
      (mu2 (2 ^ 1)).card ≠ 2 ∧ (mu2 (2 ^ 3)).card = 4 ∧
      (mu2 (2 ^ 3)).card ≠ 2 := by decide

theorem mu2_member_isUnit {n : ℕ} [NeZero n] {u : ZMod n}
    (hu : u ∈ mu2 n) : IsUnit u := by
  have hsq : u ^ 2 = 1 := (Finset.mem_filter.mp hu).2
  have hmul : u * u = 1 := by simpa only [pow_two] using hsq
  exact ⟨⟨u, u, hmul, hmul⟩, rfl⟩

theorem mu2_member_isUnit_exists_nontrivial_satisfier :
    ∃ u : ZMod 9, u ≠ 0 ∧ u ≠ 1 ∧ u ∈ mu2 9 ∧ IsUnit u := by
  have hmem : (8 : ZMod 9) ∈ mu2 9 := by decide
  exact ⟨8, by decide, by decide, hmem, mu2_member_isUnit hmem⟩

theorem mu2_member_isUnit_exists_counterexample_without_key_hyp :
    ∃ u : ZMod 9, u ∉ mu2 9 ∧ ¬ IsUnit u := by
  refine ⟨0, by decide, ?_⟩
  rw [isUnit_zero_iff]
  decide

def a1Projection (p : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1 ^ 2, p.1 * p.2, p.2 ^ 2)

def a1Cone : Set (ℂ × ℂ × ℂ) :=
  {p | p.1 * p.2.2 = p.2.1 ^ 2}

def a1Disc (s : ℂ) : ℂ × ℂ × ℂ := (s, 0, 0)

def a1EvenDisc (s : ℂ) : ℂ × ℂ × ℂ := (s ^ 2, 0, 0)

def a1PerturbedProjection (p : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1 ^ 2, 2 * p.1 * p.2, p.2 ^ 2)

theorem a1_quotient_invariant_relation :
    (∀ z w : ℂ,
      a1Projection (-z, -w) = a1Projection (z, w)) ∧
    (∀ z₁ w₁ z₂ w₂ : ℂ,
      a1Projection (z₁, w₁) = a1Projection (z₂, w₂) ↔
        (z₁, w₁) = (z₂, w₂) ∨ (z₁, w₁) = (-z₂, -w₂)) ∧
    (∀ z w : ℂ,
      (a1Projection (z, w)).1 * (a1Projection (z, w)).2.2 =
        (a1Projection (z, w)).2.1 ^ 2) ∧
    (∀ u t v : ℂ, u * v = t ^ 2 →
      ∃ z w : ℂ, a1Projection (z, w) = (u, t, v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w
    simp [a1Projection]
  · intro z₁ w₁ z₂ w₂
    constructor
    · intro h
      have hz : z₁ ^ 2 = z₂ ^ 2 :=
        congrArg (fun p : ℂ × ℂ × ℂ => p.1) h
      have hzw : z₁ * w₁ = z₂ * w₂ :=
        congrArg (fun p : ℂ × ℂ × ℂ => p.2.1) h
      have hw : w₁ ^ 2 = w₂ ^ 2 :=
        congrArg (fun p : ℂ × ℂ × ℂ => p.2.2) h
      by_cases hz₂ : z₂ = 0
      · have hz₁ : z₁ = 0 := by
          have hzz : z₁ * z₁ = 0 := by
            simpa [pow_two, hz₂] using hz
          rcases mul_eq_zero.mp hzz with hzero | hzero <;> exact hzero
        have hww : (w₁ - w₂) * (w₁ + w₂) = 0 := by
          linear_combination hw
        rcases mul_eq_zero.mp hww with hminus | hplus
        · left
          exact Prod.ext (by simp [hz₁, hz₂]) (sub_eq_zero.mp hminus)
        · right
          apply Prod.ext
          · simp [hz₁, hz₂]
          · linear_combination hplus
      · have hzz : (z₁ - z₂) * (z₁ + z₂) = 0 := by
          linear_combination hz
        rcases mul_eq_zero.mp hzz with hminus | hplus
        · have hzsame : z₁ = z₂ := sub_eq_zero.mp hminus
          have hww : z₂ * (w₁ - w₂) = 0 := by
            rw [hzsame] at hzw
            linear_combination hzw
          rcases mul_eq_zero.mp hww with hzero | hwminus
          · exact False.elim (hz₂ hzero)
          · exact Or.inl (Prod.ext hzsame (sub_eq_zero.mp hwminus))
        · have hzneg : z₁ = -z₂ := by linear_combination hplus
          have hww : z₂ * (w₁ + w₂) = 0 := by
            rw [hzneg] at hzw
            linear_combination -hzw
          rcases mul_eq_zero.mp hww with hzero | hwplus
          · exact False.elim (hz₂ hzero)
          · right
            apply Prod.ext hzneg
            linear_combination hwplus
    · rintro (h | h)
      · exact congrArg a1Projection h
      · simpa [a1Projection] using congrArg a1Projection h
  · intro z w
    dsimp [a1Projection]
    ring
  · intro u t v hcone
    by_cases hu : u = 0
    · have htt : t * t = 0 := by
        simpa [hu, pow_two] using hcone.symm
      have ht : t = 0 := by
        rcases mul_eq_zero.mp htt with hzero | hzero <;> exact hzero
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq v (by norm_num : 0 < 2)
      refine ⟨0, w, ?_⟩
      simp [a1Projection, hu, ht, hw]
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
      have hz0 : z ≠ 0 := by
        intro hzero
        apply hu
        rw [← hz, hzero]
        norm_num
      refine ⟨z, t / z, ?_⟩
      apply Prod.ext
      · exact hz
      · apply Prod.ext
        · change z * (t / z) = t
          field_simp [hz0]
        · change (t / z) ^ 2 = v
          field_simp [hz0]
          linear_combination -hcone - v * hz

theorem a1_quotient_invariant_relation_exists_nontrivial_satisfier :
    ∃ z w : ℂ,
      z ≠ 0 ∧ w ≠ 0 ∧
      (z, w) ≠ (-z, -w) ∧
      a1Projection (z, w) = (1, 2, 4) ∧
      a1Projection (-z, -w) = (1, 2, 4) ∧
      a1Projection (z, w) ∈ a1Cone := by
  refine ⟨1, 2, ?_⟩
  norm_num [a1Projection, a1Cone, Prod.mk.injEq]

theorem a1_quotient_invariant_relation_exists_counterexample_without_key_hyp :
    ∃ z w : ℂ,
      z ≠ 0 ∧ w ≠ 0 ∧
      (a1PerturbedProjection (z, w)).1 *
          (a1PerturbedProjection (z, w)).2.2 ≠
        (a1PerturbedProjection (z, w)).2.1 ^ 2 := by
  refine ⟨1, 1, ?_⟩
  norm_num [a1PerturbedProjection]

theorem a1_quotient_disc_lift_obstruction :
    ¬ ∃ f : ℂ → ℂ × ℂ,
      Differentiable ℂ f ∧
        ∀ s : ℂ, a1Projection (f s) = a1Disc s := by
  rintro ⟨f, hf, hlift⟩
  let g : ℂ → ℂ := fun s => (f s).1
  have hg : Differentiable ℂ g := hf.fst
  have hsq : ∀ s : ℂ, g s ^ 2 = s := by
    intro s
    exact congrArg (fun p : ℂ × ℂ × ℂ => p.1) (hlift s)
  have hg0 : g 0 = 0 := by
    have hgg : g 0 * g 0 = 0 := by simpa [pow_two] using hsq 0
    rcases mul_eq_zero.mp hgg with hzero | hzero <;> exact hzero
  have hd0 : HasDerivAt (fun s : ℂ => g s ^ 2) 0 0 := by
    have hmul : HasDerivAt (fun s : ℂ => g s * g s) (deriv g 0 * g 0 + g 0 * deriv g 0) 0 :=
      (hg 0).hasDerivAt.mul (hg 0).hasDerivAt
    have hpow : (fun s : ℂ => g s * g s) = (fun s : ℂ => g s ^ 2) := by
      funext s; rw [pow_two]
    rw [hpow, hg0, mul_zero, zero_mul, add_zero] at hmul
    exact hmul
  have hid0 : HasDerivAt (fun s : ℂ => s) 0 0 := by
    simpa only [hsq] using hd0
  have hzeroone : (0 : ℂ) = 1 := hid0.unique (hasDerivAt_id (0 : ℂ))
  exact zero_ne_one hzeroone

theorem a1_exists_nontrivial_satisfier :
    (∀ s : ℂ, a1Disc s ∈ a1Cone) ∧
    a1Disc 0 = (0, 0, 0) ∧
    a1Disc 1 = (1, 0, 0) ∧
    a1Disc 0 ≠ a1Disc 1 ∧
    ¬ ∃ f : ℂ → ℂ × ℂ,
      Differentiable ℂ f ∧
        ∀ s : ℂ, a1Projection (f s) = a1Disc s := by
  refine ⟨?_, rfl, rfl, ?_, a1_quotient_disc_lift_obstruction⟩
  · intro s
    simp [a1Disc, a1Cone]
  · norm_num [a1Disc, Prod.mk.injEq]

theorem a1_quotient_disc_lift_obstruction_exists_counterexample_without_key_hyp :
    ∃ f : ℂ → ℂ × ℂ,
      (∀ s : ℂ, a1Projection (f s) = a1Disc s) ∧
        ¬ Differentiable ℂ f := by
  let rt : ℂ → ℂ := fun s => Classical.choose (IsAlgClosed.exists_pow_nat_eq s (by norm_num : 0 < 2))
  have hrt : ∀ s : ℂ, rt s ^ 2 = s := fun s =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq s (by norm_num : 0 < 2))
  refine ⟨fun s => (rt s, 0), ?_, ?_⟩
  · intro s
    simp [a1Projection, a1Disc, hrt]
  · intro hf
    apply a1_quotient_disc_lift_obstruction
    refine ⟨fun s => (rt s, 0), hf, ?_⟩
    intro s
    simp [a1Projection, a1Disc, hrt]

/-
The historical name below is retained, but its mathematical meaning is precise:
the simple order-one parametrization is removed.  The even curve still meets
the singular point, so this does not claim that every curve through that point
fails to lift.
-/
theorem a1_counterexample_without_singularity :
    ∃ f : ℂ → ℂ × ℂ,
      Differentiable ℂ f ∧
      (∀ s : ℂ, a1Projection (f s) = a1EvenDisc s) ∧
      a1EvenDisc 0 = (0, 0, 0) ∧
      a1EvenDisc 1 ≠ a1EvenDisc 0 := by
  refine ⟨fun s => (s, 0), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro s
    simp [a1Projection, a1EvenDisc]
  · simp [a1EvenDisc]
  · norm_num [a1EvenDisc, Prod.mk.injEq]


/- The following aliases make the Layer-2 pairing explicit by main name. -/
theorem level7_plucker_span_exclusion_exists_nontrivial_satisfier :
    ∃ s r : ℕ, s = 4 ∧ r = 3 ∧ 1 ≤ r ∧
      s * (7 - r + 1) ≤ 7 * r ∧ 3 ≤ r :=
  level7_exists_nontrivial_satisfier

theorem level7_plucker_span_exclusion_exists_counterexample_without_key_hyp :
    ∃ s r : ℕ, s = 3 ∧ r = 2 ∧ 1 ≤ r ∧
      ¬ s * (7 - r + 1) ≤ 7 * r ∧ ¬ (r = 2 → s ≤ 2) :=
  level7_counterexample_without_plucker

theorem a1_quotient_disc_lift_obstruction_exists_nontrivial_satisfier :
    ∃ s : ℂ, s ≠ 0 ∧ a1Disc s ∈ a1Cone ∧
      ¬ ∃ f : ℂ → ℂ × ℂ,
        Differentiable ℂ f ∧
          ∀ t : ℂ, a1Projection (f t) = a1Disc t := by
  exact ⟨1, one_ne_zero, a1_exists_nontrivial_satisfier.1 1,
    a1_quotient_disc_lift_obstruction⟩

end Wave14
end

/- Dependency reports for every theorem and every Layer-2 witness. -/
#print axioms Wave14.wronskian_total_contact_cutoff
#print axioms Wave14.wronskian_total_contact_cutoff_exists_nontrivial_satisfier
#print axioms Wave14.wronskian_total_contact_cutoff_exists_counterexample_without_key_hyp
#print axioms Wave14.level7_plucker_span_exclusion
#print axioms Wave14.level7_exists_nontrivial_satisfier
#print axioms Wave14.level7_counterexample_without_plucker
#print axioms Wave14.level8_quartic_identity
#print axioms Wave14.level8_quartic_identity_exists_nontrivial_satisfier
#print axioms Wave14.level8_quartic_identity_exists_counterexample_without_key_hyp
#print axioms Wave14.antireflex_snf
#print axioms Wave14.antireflex_snf_exists_nontrivial_satisfier
#print axioms Wave14.antireflex_snf_exists_counterexample_without_key_hyp
#print axioms Wave14.antireflex_kernel_eq_mu2
#print axioms Wave14.antireflex_kernel_eq_mu2_exists_nontrivial_satisfier
#print axioms Wave14.antireflex_kernel_eq_mu2_exists_counterexample_without_key_hyp
#print axioms Wave14.antireflex_units_kernel_eq_mu2
#print axioms Wave14.antireflex_units_kernel_eq_mu2_exists_nontrivial_satisfier
#print axioms Wave14.antireflex_units_kernel_eq_mu2_exists_counterexample_without_key_hyp
#print axioms Wave14.card_mu2_odd_prime_pow
#print axioms Wave14.card_mu2_two
#print axioms Wave14.card_mu2_four
#print axioms Wave14.card_mu2_two_pow_ge_three
#print axioms Wave14.card_mu2_zmod_prime_pow
#print axioms Wave14.card_mu2_odd_prime_pow_exists_nontrivial_satisfier
#print axioms Wave14.card_mu2_odd_prime_pow_exists_counterexample_without_key_hyp
#print axioms Wave14.card_mu2_two_exists_nontrivial_satisfier
#print axioms Wave14.card_mu2_two_exists_counterexample_without_key_hyp
#print axioms Wave14.card_mu2_four_exists_nontrivial_satisfier
#print axioms Wave14.card_mu2_four_exists_counterexample_without_key_hyp
#print axioms Wave14.card_mu2_two_pow_ge_three_exists_nontrivial_satisfier
#print axioms Wave14.card_mu2_two_pow_ge_three_exists_counterexample_without_key_hyp
#print axioms Wave14.card_mu2_zmod_prime_pow_exists_nontrivial_satisfier
#print axioms Wave14.card_mu2_zmod_prime_pow_exists_counterexample_without_key_hyp
#print axioms Wave14.mu2_exists_nontrivial_satisfier
#print axioms Wave14.mu2_counterexample_without_odd
#print axioms Wave14.mu2_member_isUnit
#print axioms Wave14.mu2_member_isUnit_exists_nontrivial_satisfier
#print axioms Wave14.mu2_member_isUnit_exists_counterexample_without_key_hyp
#print axioms Wave14.a1_quotient_invariant_relation
#print axioms Wave14.a1_quotient_invariant_relation_exists_nontrivial_satisfier
#print axioms Wave14.a1_quotient_invariant_relation_exists_counterexample_without_key_hyp
#print axioms Wave14.a1_quotient_disc_lift_obstruction
#print axioms Wave14.a1_exists_nontrivial_satisfier
#print axioms Wave14.a1_quotient_disc_lift_obstruction_exists_counterexample_without_key_hyp
#print axioms Wave14.a1_counterexample_without_singularity
#print axioms Wave14.level7_plucker_span_exclusion_exists_nontrivial_satisfier
#print axioms Wave14.level7_plucker_span_exclusion_exists_counterexample_without_key_hyp
#print axioms Wave14.a1_quotient_disc_lift_obstruction_exists_nontrivial_satisfier
#print axioms Wave14.antireflexUnitsKernelEquivMu2
