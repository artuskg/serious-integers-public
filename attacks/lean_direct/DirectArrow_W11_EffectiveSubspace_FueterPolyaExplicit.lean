import Mathlib
import EffectiveSubspace
import FueterPolyaExplicit

/-
W11-01. Complete implication, checked 2026-12-11 (Asia/Bangkok).
Live Lean 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52.
Mathlib v4.34.1; pinned source provenance d13f23b7.
Input TAR SHA-256:
  fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8
All 41 Lean members verified byte-for-byte. Both original endpoint modules
were built unchanged; their lowercase assertions are never used.
Compile: lean -j1 -E warning -o build/W11_01_Subspace_To_Power.olean
  W11_01_Subspace_To_Power.lean
  exit 0; zero errors and zero warnings.
Replay: leanchecker -v W11_01_Subspace_To_Power
  exit 0; "replaying W11_01_Subspace_To_Power".
Every public result is audited below; each transitive axiom set is contained
in {propext, Classical.choice, Quot.sound}. No remaining proof obligation.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 768

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace
attribute [local irreducible] EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound

set_option exponentiation.threshold 768 in
theorem budget_exponents :
    (16 * (3 + 4 + 1)) ^ (3 * 3 + 70) *
        ((1 + 1)^7 * (0 + 1)^6 * (Nat.log 2 ((1+1)*(0+1))+1)^7) = (2 : ℕ)^567 ∧
    (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) *
        ((1 + 1)^7 * (0 + 1)^6 * (Nat.log 2 ((1+1)*(0+1))+1)^7) = (96 : ℕ)^76 * 2^14 := by
  norm_num [Nat.log]

theorem singleBound_three_eq : singleBound 3 4 1 0 = 2 ^ (2 ^ 567) := by
  rw [singleBound, budget_exponents.1]

theorem singleBound_two_eq : singleBound 2 3 1 0 = 2 ^ (96 ^ 76 * 2 ^ 14) := by
  rw [singleBound, budget_exponents.2]

theorem ternary_exponent_lt : (96 : ℕ) ^ 76 * 2 ^ 14 < 2 ^ 567 := by
  calc
    (96 : ℕ) ^ 76 * 2 ^ 14 < (2 ^ 7) ^ 76 * 2 ^ 14 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by norm_num) (by decide))
        (by positivity)
    _ = 2 ^ 546 := by rw [← pow_mul, ← pow_add]
    _ < 2 ^ 567 := Nat.pow_lt_pow_right (by decide) (by decide)

theorem singleBound_lt_of_exponent_lt (r R d t r' R' d' t' : ℕ)
    (h : (16 * (r + R + 1)) ^ (3 * r + 70) *
        ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7) <
      (16 * (r' + R' + 1)) ^ (3 * r' + 70) *
        ((d' + 1) ^ 7 * (t' + 1) ^ 6 * (Nat.log 2 ((d' + 1) * (t' + 1)) + 1) ^ 7)) :
    singleBound r R d t < singleBound r' R' d' t' := by
  unfold singleBound
  exact Nat.pow_lt_pow_right (by decide) h

theorem singleBound_two_lt_three : singleBound 2 3 1 0 < singleBound 3 4 1 0 := by
  apply singleBound_lt_of_exponent_lt
  rw [budget_exponents.1, budget_exponents.2]
  exact ternary_exponent_lt

theorem singleBound_pos (r R d t : ℕ) : 0 < singleBound r R d t := by
  rw [singleBound]
  positivity

theorem tower_three_eq (b : ℕ) :
    (fun x : ℕ => 2 ^ x)^[3] b = (2 : ℕ) ^ (2 ^ (2 ^ b)) := by
  rfl

theorem exponent_gap {a b c : ℕ} (hc : c < 2 ^ a) (ha : a + 1 ≤ 2 ^ b) :
    2 ^ a + c < 2 ^ (2 ^ b) := by
  calc
    2 ^ a + c < 2 ^ a + 2 ^ a := Nat.add_lt_add_left hc _
    _ = 2 ^ (a + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by decide) ha

theorem large_exponent_lt : (2 : ℕ) ^ 567 + 16 < 2 ^ (2 ^ 421) := by
  apply exponent_gap
  · calc
      16 < (2 : ℕ) ^ 5 := by norm_num
      _ ≤ 2 ^ 567 := Nat.pow_le_pow_right (by decide) (by decide)
  · calc
      567 + 1 ≤ (2 : ℕ) ^ 10 := by norm_num
      _ ≤ 2 ^ 421 := Nat.pow_le_pow_right (by decide) (by decide)

theorem scaled_two_pow_lt_tower {A S e c b : ℕ}
    (hS : S = 2 ^ e) (hA : A < 2 ^ c) (he : e + c < 2 ^ (2 ^ b)) :
    A * S < (fun x : ℕ => 2 ^ x)^[3] b := by
  rw [hS, tower_three_eq]
  calc
    A * (2 : ℕ) ^ e < 2 ^ c * 2 ^ e :=
      Nat.mul_lt_mul_of_pos_right hA (by positivity)
    _ = 2 ^ (e + c) := by rw [← pow_add, Nat.add_comm]
    _ < 2 ^ (2 ^ (2 ^ b)) := Nat.pow_lt_pow_right (by decide) he

theorem tower_budget_at_three :
    50000 * singleBound 3 4 1 0 < (fun x : ℕ => 2 ^ x)^[3] 421 :=
  scaled_two_pow_lt_tower singleBound_three_eq (by norm_num : 50000 < (2 : ℕ) ^ 16)
    large_exponent_lt

theorem tower_budget {n : ℕ} (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) :
    50000 * singleBound 3 4 1 0 < n := by
  have hmono : Monotone (fun k : ℕ => (fun x : ℕ => 2 ^ x)^[k] 421) := by
    intro i j hij
    exact Function.monotone_iterate_of_id_le
      (f := fun x : ℕ => 2 ^ x) (fun x => (Nat.lt_two_pow_self (n := x)).le) hij 421
  exact tower_budget_at_three.trans_le ((hmono (by decide : 3 ≤ 6)).trans hn)

theorem tower_budget_real {n : ℕ} (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) :
    50000 * (singleBound 3 4 1 0 : ℝ) < (n : ℝ) := by
  exact_mod_cast tower_budget hn

theorem ternary_numeric_budget {n : ℕ}
    (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) :
    2 * (3 * (3000 : ℝ) + 145 + (singleBound 2 3 1 0 : ℝ) * (1 + 3 * 3000)) +
      3 * (singleBound 2 3 1 0 : ℝ) < (n : ℝ) := by
  have hS : (1 : ℝ) ≤ singleBound 3 4 1 0 := by
    exact_mod_cast singleBound_pos 3 4 1 0
  have hs : (singleBound 2 3 1 0 : ℝ) < singleBound 3 4 1 0 := by
    exact_mod_cast singleBound_two_lt_three
  have hb := tower_budget_real hn
  nlinarith only [hS, hs, hb]

theorem four_term_numeric_threshold {n : ℕ}
    (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) {h : ℝ} (hh : 1 / 2 ≤ h) :
    (singleBound 3 4 1 0 : ℝ) * (1 + Real.log 3 + 4 * h) <
      (n : ℝ) * h - Real.log 9 := by
  have hS : (1 : ℝ) ≤ singleBound 3 4 1 0 := by
    exact_mod_cast singleBound_pos 3 4 1 0
  have hlog3 : Real.log 3 ≤ 2 := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hlog9 : Real.log 9 ≤ 8 := by
    simpa only [show (9 : ℝ) - 1 = 8 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
  have hb := mul_lt_mul_of_pos_right (tower_budget_real hn) (by linarith : 0 < h)
  have hproduct := mul_nonneg (by linarith : (0 : ℝ) ≤ singleBound 3 4 1 0)
    (sub_nonneg.mpr hh)
  have hlogproduct := mul_le_mul_of_nonneg_left hlog3
    (by linarith : (0 : ℝ) ≤ singleBound 3 4 1 0)
  nlinarith only [hS, hlog3, hlog9, hb, hproduct, hlogproduct]

theorem tower_gt_three_thousand {n : ℕ}
    (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) : 3000 < n := by
  have hS : 1 ≤ singleBound 3 4 1 0 := singleBound_pos 3 4 1 0
  have h50000 : 50000 ≤ 50000 * singleBound 3 4 1 0 := by
    simpa only [mul_one] using Nat.mul_le_mul_left 50000 hS
  exact (by decide : 3000 < 50000).trans (h50000.trans_lt (tower_budget hn))

theorem tower_four_le {n : ℕ}
    (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) : 4 ≤ n :=
  (by decide : 3 ≤ 3000).trans_lt (tower_gt_three_thousand hn)

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  simpa only [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] using
    Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)

theorem half_le_log_nat {M : ℕ} (hM : 2 ≤ M) : (1 : ℝ) / 2 ≤ Real.log M :=
  half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hM))

theorem normal_budget (t : ℝ) (ht : t ≤ 1024) : 6 * Real.exp t < (2 : ℝ) ^ 3000 := by
  have hlog6 : Real.log 6 ≤ 5 := by
    simpa only [show (6 : ℝ) - 1 = 5 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero t), Real.log_exp, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [ht, hlog6, half_le_log_two]

theorem normal_difference_budget {A e t : ℝ}
    (hA : |A| ≤ 3) (he : |e| ≤ Real.exp 1024) (ht : |t| ≤ Real.exp 1024) :
    |A * (e - t)| < (2 : ℝ) ^ 3000 := by
  have hd : |e - t| ≤ 2 * Real.exp 1024 := by
    have hab := abs_sub e t
    linarith
  calc
    |A * (e - t)| = |A| * |e - t| := abs_mul A (e - t)
    _ ≤ 3 * (2 * Real.exp 1024) :=
      mul_le_mul hA hd (abs_nonneg _) (by norm_num)
    _ = 6 * Real.exp 1024 := by ring
    _ < (2 : ℝ) ^ 3000 := normal_budget 1024 le_rfl

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open NumberField

theorem finitePlace_int_le_one (v : FinitePlace ℚ) (z : ℤ) : v (z : ℚ) ≤ 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

theorem finitePlace_norm_mul_le_one (v : FinitePlace ℚ) {z : ℤ}
    (hz : z ≠ 0) (hv : v (z : ℚ) ≠ 1) :
    v (z : ℚ) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ 1 := by
  have hzo : (z : 𝓞 ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have heq := FinitePlace.apply_mul_absNorm_pow_eq_one v hzo
  have heq' : v (z : ℚ) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
      multiplicity v.maximalIdeal.asIdeal (Ideal.span {(z : 𝓞 ℚ)}) = 1 := by
    simpa only [map_intCast] using heq
  have hk : multiplicity v.maximalIdeal.asIdeal (Ideal.span {(z : 𝓞 ℚ)}) ≠ 0 := by
    intro hk
    apply hv
    simpa only [hk, pow_zero, mul_one] using heq'
  have hnorm : (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hpow : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (Ideal.span {(z : 𝓞 ℚ)}) := by
    simpa only [pow_one] using pow_le_pow_right₀ hnorm (Nat.one_le_iff_ne_zero.mpr hk)
  exact (mul_le_mul_of_nonneg_left hpow (apply_nonneg v _)).trans_eq heq'

theorem finitePlace_log_norm_le (v : FinitePlace ℚ) {z : ℤ}
    (hz : z ≠ 0) (hv : v (z : ℚ) ≠ 1) :
    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ -Real.log (v (z : ℚ)) := by
  have hzq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hp : 0 < v (z : ℚ) := FinitePlace.pos_iff.mpr hzq
  have hnorm : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).trans_le'
      (by decide : 0 ≤ 1)
  have hlog := Real.log_nonpos (mul_pos hp hnorm).le (finitePlace_norm_mul_le_one v hz hv)
  rw [Real.log_mul hp.ne' hnorm.ne'] at hlog
  linarith

theorem exists_integral_support (z : ℤ) (hz : z ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ),
      (∀ v : FinitePlace ℚ, v ∈ T ↔ v (z : ℚ) ≠ 1) ∧
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        Real.log |(z : ℝ)| := by
  classical
  have hzq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  let T : Finset (FinitePlace ℚ) := (FinitePlace.hasFiniteMulSupport hzq).toFinset
  have hT (v : FinitePlace ℚ) : v ∈ T ↔ v (z : ℚ) ≠ 1 := by
    simp [T, Function.mulSupport]
  refine ⟨T, hT, ?_⟩
  have hp : ∀ v : FinitePlace ℚ, 0 < v (z : ℚ) := fun v => FinitePlace.pos_iff.mpr hzq
  have hprod : (∏ v ∈ T, v (z : ℚ)) = |(z : ℝ)|⁻¹ := by
    calc
      (∏ v ∈ T, v (z : ℚ)) = ∏ᶠ v : FinitePlace ℚ, v (z : ℚ) := by
        symm
        apply finprod_eq_prod_of_mulSupport_subset
        intro v hv
        exact (hT v).mpr hv
      _ = |(z : ℝ)|⁻¹ := by
        simpa only [Algebra.norm_self, MonoidHom.id_apply, Rat.cast_abs, Rat.cast_inv, Rat.cast_intCast] using
          FinitePlace.prod_eq_inv_abs_norm hzq
  calc
    (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        ∑ v ∈ T, -Real.log (v (z : ℚ)) :=
      Finset.sum_le_sum fun v hv => finitePlace_log_norm_le v hz ((hT v).mp hv)
    _ = -Real.log (∏ v ∈ T, v (z : ℚ)) := by
      rw [Real.log_prod (fun v _ => (hp v).ne'), Finset.sum_neg_distrib]
    _ = Real.log |(z : ℝ)| := by rw [hprod, Real.log_inv, neg_neg]

theorem exists_integral_collection_support {ι : Type*} [Fintype ι]
    (z : ι → ℤ) (hz : ∀ i, z i ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ),
      (∀ v : FinitePlace ℚ, v ∉ T → ∀ i, v (z i : ℚ) = 1) ∧
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        ∑ i, Real.log |(z i : ℝ)| := by
  classical
  obtain ⟨T, hT, hbound⟩ := exists_integral_support (∏ i, z i)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hz i)
  refine ⟨T, ?_, ?_⟩
  · intro v hv i
    have hp : v ((∏ i, z i : ℤ) : ℚ) = 1 := not_not.mp <| mt ((hT v).mpr) hv
    have hprod : (∏ i, v (z i : ℚ)) = 1 := by
      simpa only [Int.cast_prod, map_prod] using hp
    have hle : (∏ j, v (z j : ℚ)) ≤ v (z i : ℚ) := by
      simpa only [Finset.prod_singleton] using
        Finset.prod_le_prod_of_subset_of_le_one₀
          (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
          (fun j _ => apply_nonneg v (z j : ℚ))
          (fun j _ _ => finitePlace_int_le_one v (z j))
    exact le_antisymm (finitePlace_int_le_one v (z i)) (hprod ▸ hle)
  · convert hbound using 1
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod]
    intro i _
    exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (hz i))

theorem exists_weighted_power_support {ι : Type*} [Fintype ι]
    (A z : ι → ℤ) (hA : ∀ i, A i ≠ 0) (hz : ∀ i, z i ≠ 0) (n : ℕ) :
    ∃ T : Finset (FinitePlace ℚ),
      (∀ v : FinitePlace ℚ, v ∉ T → ∀ i, v ((A i : ℚ) * (z i : ℚ) ^ n) = 1) ∧
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (∑ i, Real.log |(A i : ℝ)|) + ∑ i, Real.log |(z i : ℝ)| := by
  classical
  obtain ⟨T, hT, hb⟩ := exists_integral_collection_support
    (Sum.elim A z) (Sum.rec hA hz)
  refine ⟨T, ?_, ?_⟩
  · intro v hv i
    have hvA : v (A i : ℚ) = 1 := by
      simpa only [Sum.elim_inl] using hT v hv (Sum.inl i)
    have hvz : v (z i : ℚ) = 1 := by
      simpa only [Sum.elim_inr] using hT v hv (Sum.inr i)
    rw [map_mul, map_pow, hvA, hvz, one_pow, one_mul]
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hb

theorem exists_weighted_power_support_bounded {ι : Type*} [Fintype ι]
    (A z : ι → ℤ) (hA : ∀ i, A i ≠ 0) (hz : ∀ i, z i ≠ 0) (n : ℕ)
    (C h : ℝ) (hAC : ∀ i, Real.log |(A i : ℝ)| ≤ C)
    (hzh : ∀ i, Real.log |(z i : ℝ)| ≤ h) :
    ∃ T : Finset (FinitePlace ℚ),
      (∀ v : FinitePlace ℚ, v ∉ T → ∀ i, v ((A i : ℚ) * (z i : ℚ) ^ n) = 1) ∧
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (Fintype.card ι : ℝ) * (C + h) := by
  obtain ⟨T, hT, hb⟩ := exists_weighted_power_support A z hA hz n
  refine ⟨T, hT, hb.trans ?_⟩
  calc
    (∑ i, Real.log |(A i : ℝ)|) + ∑ i, Real.log |(z i : ℝ)| ≤
        (∑ _i : ι, C) + ∑ _i : ι, h :=
      add_le_add (Finset.sum_le_sum fun i _ => hAC i) (Finset.sum_le_sum fun i _ => hzh i)
    _ = (Fintype.card ι : ℝ) * (C + h) := by simp [mul_add]

theorem coefficient_log_bound (C : ℕ) (A : ℤ) (hA : A ≠ 0) (hB : |A| ≤ (2 : ℤ) ^ C) :
    Real.log |(A : ℝ)| ≤ (C : ℝ) := by
  have hcast : |(A : ℝ)| ≤ (2 : ℝ) ^ C := by exact_mod_cast hB
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  calc
    Real.log |(A : ℝ)| ≤ Real.log ((2 : ℝ) ^ C) :=
      Real.log_le_log (abs_pos.mpr <| Int.cast_ne_zero.mpr hA) hcast
    _ = (C : ℝ) * Real.log 2 := Real.log_pow 2 C
    _ ≤ (C : ℝ) := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg C)

theorem exists_weighted_power_support_exp_bound (k C M : ℕ) (A z : Fin k → ℤ)
    (hA : ∀ i, A i ≠ 0) (hz : ∀ i, z i ≠ 0) (n : ℕ)
    (hAC : ∀ i, |A i| ≤ (2 : ℤ) ^ C) (hzM : ∀ i, |z i| ≤ (M : ℤ)) :
    ∃ T : Finset (FinitePlace ℚ),
      (∀ v : FinitePlace ℚ, v ∉ T → ∀ i, v ((A i : ℚ) * (z i : ℚ) ^ n) = 1) ∧
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (k : ℝ) * C + (k : ℝ) * Real.log M := by
  have hlogz (i : Fin k) : Real.log |(z i : ℝ)| ≤ Real.log M := by
    apply Real.log_le_log (abs_pos.mpr <| Int.cast_ne_zero.mpr (hz i))
    exact_mod_cast hzM i
  obtain ⟨T, hT, hb⟩ := exists_weighted_power_support_bounded A z hA hz n
    (C : ℝ) (Real.log M) (fun i => coefficient_log_bound C (A i) (hA i) (hAC i)) hlogz
  exact ⟨T, hT, by simpa only [Fintype.card_fin, mul_add] using hb⟩

theorem exists_four_base_support (M : ℕ) (z : Fin 4 → ℤ)
    (hz : ∀ i, z i ≠ 0) (hzM : ∀ i, |z i| ≤ (M : ℤ)) :
    ∃ T : Finset (FinitePlace ℚ),
      (∀ v : FinitePlace ℚ, v ∉ T → v (3 : ℚ) = 1 ∧ ∀ i, v (z i : ℚ) = 1) ∧
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        Real.log 3 + 4 * Real.log M := by
  obtain ⟨T, hT, hb⟩ := exists_integral_collection_support (Fin.cons (3 : ℤ) z)
    (Fin.cases (by norm_num) hz)
  refine ⟨T, ?_, ?_⟩
  · intro v hv
    refine ⟨?_, ?_⟩
    · simpa only [Fin.cons_zero, Int.cast_ofNat] using hT v hv 0
    · intro i
      simpa only [Fin.cons_succ] using hT v hv i.succ
  · have hb' : (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        Real.log 3 + ∑ i : Fin 4, Real.log |(z i : ℝ)| := by
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Int.cast_ofNat, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] using hb
    apply hb'.trans
    apply add_le_add le_rfl
    calc
      (∑ i : Fin 4, Real.log |(z i : ℝ)|) ≤ ∑ _i : Fin 4, Real.log (M : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Real.log_le_log (abs_pos.mpr <| Int.cast_ne_zero.mpr (hz i))
        exact_mod_cast hzM i
      _ = 4 * Real.log (M : ℝ) := by simp

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace NumberField Matrix

theorem relativeLogHeight_eq_mulHeight {K : Type} [Field K] [NumberField K]
    {r : ℕ} (x : Fin r → K) (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  exact (NumberField.mulHeight_eq hx).symm

theorem affineHeight_eq_logHeight {r : ℕ} (x : Fin r → ℚ) (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x := by
  rw [affineHeight, relativeLogHeight_eq_mulHeight x hx]
  simp [Height.logHeight, Module.finrank_self]

theorem relativeLogHeight_pos {r : ℕ} (x : Fin r → ℚ) (hx : x ≠ 0) :
    0 < relativeLogHeight x := by
  rw [relativeLogHeight_eq_mulHeight x hx]
  exact Height.mulHeight_pos x

theorem affineHeight_projective {r : ℕ} (x : Fin r → ℚ) (hx : x ≠ 0)
    (q : ℚ) (hq : q ≠ 0) : affineHeight (q • x) = affineHeight x := by
  rw [affineHeight_eq_logHeight x hx,
    affineHeight_eq_logHeight (q • x) (smul_ne_zero hq hx)]
  exact Height.logHeight_smul_eq_logHeight x hq

theorem primitive_affineHeight {r : ℕ} [NeZero r] (z : Fin r → ℤ)
    (hz : Finset.univ.gcd z = 1) :
    affineHeight (fun i => (z i : ℚ)) = Real.log (↑(⨆ i, |z i|) : ℝ) := by
  have hne : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    have hzero : z = 0 := by
      ext i
      have hi : (z i : ℚ) = 0 := congrFun h i
      change z i = 0
      exact_mod_cast hi
    rw [hzero, Finset.gcd_eq_zero_iff.mpr (by simp)] at hz
    norm_num at hz
  rw [affineHeight_eq_logHeight _ hne]
  exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hz

theorem primitive_relativeLogHeight {r : ℕ} [NeZero r] (z : Fin r → ℤ)
    (hz : Finset.univ.gcd z = 1) :
    relativeLogHeight (fun i => (z i : ℚ)) = (↑(⨆ i, |z i|) : ℝ) := by
  have hne : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    have hzero : z = 0 := by
      ext i
      have hi : (z i : ℚ) = 0 := congrFun h i
      change z i = 0
      exact_mod_cast hi
    rw [hzero, Finset.gcd_eq_zero_iff.mpr (by simp)] at hz
    norm_num at hz
  rw [relativeLogHeight_eq_mulHeight _ hne]
  exact Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz

theorem formHeight_zero_of_signed_unit_entries {r : ℕ} (l : Fin r → ℚ)
    (hl : ∀ i, l i = 0 ∨ l i = 1 ∨ l i = -1) : formHeight l = 0 := by
  have hn : (Fin.cons 1 l : Fin (r + 1) → ℚ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hnorm (v : AbsoluteValue ℚ ℝ) :
      (⨆ i : Fin (r + 1), v ((Fin.cons 1 l : Fin (r + 1) → ℚ) i)) = 1 := by
    refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le 0 ?_)
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rcases hl j with h | h | h <;> simp [h]
    · simp
  rw [formHeight, affineHeight_eq_logHeight _ hn, Height.logHeight,
    NumberField.mulHeight_eq hn]
  have hi (w : InfinitePlace ℚ) : (⨆ i : Fin (r + 1), w ((Fin.cons 1 l : Fin (r + 1) → ℚ) i)) = 1 := hnorm w.val
  have hf (v : FinitePlace ℚ) : (⨆ i : Fin (r + 1), v ((Fin.cons 1 l : Fin (r + 1) → ℚ) i)) = 1 := hnorm v.val
  simp_rw [hi, hf]
  simp

theorem listHeight_zero_of_signed_unit_entries {r R : ℕ} [NeZero R]
    (L : Fin R → Fin r → ℚ)
    (hL : ∀ i j, L i j = 0 ∨ L i j = 1 ∨ L i j = -1) : listHeight L = 0 := by
  unfold listHeight
  simp_rw [formHeight_zero_of_signed_unit_entries _ (hL _)]
  simp

theorem place_sup_pos {r : ℕ} (x : Fin r → ℚ) (hx : x ≠ 0)
    (v : AbsoluteValue ℚ ℝ) : 0 < ⨆ i, v (x i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (v.pos hi) (Finite.le_ciSup (fun j => v (x j)) i)

theorem local_omission_product {r : ℕ} (x : Fin r → ℚ) (hx : x ≠ 0)
    (u : Fin (r + 1) → ℚ) (hu : ∀ i, u i ≠ 0)
    (v : AbsoluteValue ℚ ℝ) (j : Fin (r + 1))
    (hj : v (u j) = ⨆ k, v (u k)) :
    (∏ i : Fin r, v (u (j.succAbove i)) / (⨆ k, v (x k))) =
      (∏ i, v (u i)) / ((⨆ k, v (u k)) * (⨆ k, v (x k)) ^ r) := by
  have hnx := (place_sup_pos x hx v).ne'
  have hnu : (⨆ k, v (u k)) ≠ 0 := by
    rw [← hj]
    exact (v.pos (hu j)).ne'
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succAbove (fun i => v (u i)) j, hj]
  field_simp

theorem finprod_eq_prod_off {α : Type*} (f : α → ℝ) (T : Finset α)
    (h : ∀ v, v ∉ T → f v = 1) : ∏ᶠ v, f v = ∏ v ∈ T, f v := by
  classical
  refine finprod_eq_prod_of_mulSupport_subset f ?_
  intro v hv
  by_contra hvt
  exact hv (h v hvt)

theorem truncated_product_formula (q : ℚ) (hq : q ≠ 0)
    (T : Finset (FinitePlace ℚ)) (hT : ∀ v, v ∉ T → v q = 1) :
    (∏ w : InfinitePlace ℚ, w q ^ w.mult) * ∏ v ∈ T, v q = 1 := by
  rw [← finprod_eq_prod_off (fun v : FinitePlace ℚ => v q) T hT]
  exact NumberField.prod_abs_eq_one hq

theorem perpendicular_affineHeight_eq (x y : Fin 2 → ℚ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : y ⬝ᵥ x = 0) :
    affineHeight y = affineHeight x := by
  have hdot : y 0 * x 0 + y 1 * x 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hxy
  have hr : y 0 / y 1 = -(x 1 / x 0) := by
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro hx1
        apply hx
        ext i
        fin_cases i <;> simp [hx0, hx1]
      have hy1 : y 1 = 0 := by
        apply (mul_eq_zero.mp (show y 1 * x 1 = 0 by simpa [hx0] using hdot)).resolve_right
        exact hx1
      simp [hx0, hy1]
    · have hy1 : y 1 ≠ 0 := by
        intro hy1
        have hy0 : y 0 = 0 := by
          apply (mul_eq_zero.mp (show y 0 * x 0 = 0 by simpa [hy1] using hdot)).resolve_right
          exact hx0
        apply hy
        ext i
        fin_cases i <;> simp [hy0, hy1]
      field_simp
      linarith
  rw [affineHeight_eq_logHeight y hy, affineHeight_eq_logHeight x hx]
  have hxv : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hyv : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
  calc
    Height.logHeight y = Height.logHeight₁ (y 0 / y 1) := by
      rw [Height.logHeight₁_div_eq_logHeight, ← hyv]
    _ = Height.logHeight₁ (-(x 1 / x 0)) := congrArg Height.logHeight₁ hr
    _ = Height.logHeight₁ (x 1 / x 0) := Height.logHeight₁_neg _
    _ = Height.logHeight ![x 1, x 0] := Height.logHeight₁_div_eq_logHeight _ _
    _ = Height.logHeight ![x 0, x 1] := Height.logHeight_swap _ _
    _ = Height.logHeight x := by rw [← hxv]

theorem integral_relativeLogHeight {r : ℕ} [NeZero r] (z : Fin r → ℤ)
    (hz : z ≠ 0) :
    relativeLogHeight (fun i => (z i : ℚ)) =
      (↑(⨆ i, |z i|) : ℝ) / (↑(Finset.univ.gcd z) : ℝ) := by
  classical
  let g := Finset.univ.gcd z
  have hg : g ≠ 0 := by
    intro h
    apply hz
    ext i
    exact Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ i)
  have hgpos : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd ..)
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg
  obtain ⟨w, hw, hwg⟩ := Finset.extract_gcd z (Finset.univ_nonempty : (Finset.univ : Finset (Fin r)).Nonempty)
  have hw' (i : Fin r) : z i = g * w i := hw i (Finset.mem_univ i)
  have hwne : (fun i => (w i : ℚ)) ≠ 0 := by
    intro h
    have hwzero : w = 0 := by
      ext i
      have hi : (w i : ℚ) = 0 := congrFun h i
      change w i = 0
      exact_mod_cast hi
    rw [hwzero, Finset.gcd_eq_zero_iff.mpr (by simp)] at hwg
    norm_num at hwg
  have hscale : (fun i => (z i : ℚ)) = (g : ℚ) • (fun i => (w i : ℚ)) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, hw', Int.cast_mul]
  have hmax : (⨆ i, |z i|) = g * (⨆ i, |w i|) := by
    simp_rw [hw', abs_mul, abs_of_nonneg hgpos]
    exact (Finite.map_iSup_of_monotone (fun i : Fin r => |w i|)
      (fun _ _ h => mul_le_mul_of_nonneg_left h hgpos)).symm
  rw [hscale, relativeLogHeight_eq_mulHeight _ (smul_ne_zero hgq hwne),
    Height.mulHeight_smul_eq_mulHeight _ hgq,
    ← relativeLogHeight_eq_mulHeight _ hwne, primitive_relativeLogHeight w hwg,
    hmax, Int.cast_mul]
  change _ = (g : ℝ) * _ / (g : ℝ)
  rw [mul_div_cancel_left₀ _ hgr]

theorem primitive_power_gcd {r : ℕ} [NeZero r] (z : Fin r → ℤ)
    (hz : Finset.univ.gcd z = 1) (n : ℕ) :
    Finset.univ.gcd (fun i => z i ^ n) = 1 := by
  classical
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Finset.gcd_eq_zero_iff.mpr (by simp)] at hz
    norm_num at hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
  let g := Finset.univ.gcd (fun j => z j ^ n)
  have hg0 : g ≠ 0 := by
    intro hg
    exact pow_ne_zero n hi (Finset.gcd_eq_zero_iff.mp hg i (Finset.mem_univ i))
  have hgu : IsUnit g := by
    by_contra hgu
    obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hpd : p ∣ Finset.univ.gcd z := by
      apply Finset.dvd_gcd
      intro j hj
      exact hpp.dvd_of_dvd_pow (hpg.trans (Finset.gcd_dvd hj))
    rw [hz] at hpd
    exact hpp.not_isUnit (isUnit_of_dvd_one hpd)
  exact (Finset.normalize_gcd ..).symm.trans (normalize_eq_one.mpr hgu)

theorem weighted_gcd_dvd_common_multiple {r : ℕ} [NeZero r]
    (A z : Fin r → ℤ) (hz : Finset.univ.gcd z = 1) (n : ℕ)
    (D : ℤ) (hD : ∀ i, A i ∣ D) :
    Finset.univ.gcd (fun i => A i * z i ^ n) ∣ D := by
  have hd : Finset.univ.gcd (fun i => A i * z i ^ n) ∣
      Finset.univ.gcd (fun i => D * z i ^ n) := by
    apply Finset.dvd_gcd
    intro i hi
    exact (Finset.gcd_dvd hi).trans (mul_dvd_mul_right (hD i) (z i ^ n))
  rw [Finset.gcd_mul_left, primitive_power_gcd z hz n, mul_one] at hd
  exact dvd_normalize_iff.mp hd

theorem weighted_gcd_dvd_coefficient_product {r : ℕ} [NeZero r]
    (A z : Fin r → ℤ) (hz : Finset.univ.gcd z = 1) (n : ℕ) :
    Finset.univ.gcd (fun i => A i * z i ^ n) ∣ ∏ i, A i := by
  apply weighted_gcd_dvd_common_multiple A z hz n
  intro i
  exact Finset.dvd_prod_of_mem A (Finset.mem_univ i)

theorem zero_sum_last {r : ℕ} (u : Fin (r + 1) → ℚ)
    (hu : ∑ j, u j = 0) : u (Fin.last r) = -∑ i : Fin r, u i.castSucc := by
  rw [Fin.sum_univ_castSucc] at hu
  linarith

theorem finiteNorm_zero_sum {r : ℕ} [NeZero r] (u : Fin (r + 1) → ℚ)
    (hu : ∑ j, u j = 0) (v : FinitePlace ℚ) :
    finiteNorm v u = finiteNorm v (fun i : Fin r => u i.castSucc) := by
  unfold finiteNorm
  refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun i => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [zero_sum_last u hu, map_neg_eq_map]
      have hv : IsNonarchimedean v.val := FinitePlace.add_le v
      exact hv.apply_sum_univ_le
    · exact Finite.le_ciSup (fun i : Fin r => v (u i.castSucc)) i
  · exact Finite.le_ciSup (fun j => v (u j)) i.castSucc

theorem infiniteNorm_zero_sum_le {r : ℕ} [NeZero r] (u : Fin (r + 1) → ℚ)
    (hu : ∑ j, u j = 0) (w : InfinitePlace ℚ) :
    infiniteNorm w u ≤ (r : ℝ) * infiniteNorm w (fun i : Fin r => u i.castSucc) := by
  have hn : 0 ≤ infiniteNorm w (fun i : Fin r => u i.castSucc) :=
    Real.iSup_nonneg_of_nonnegHomClass w.val _
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (NeZero.pos r)
  apply ciSup_le
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change w.val (u (Fin.last r)) ≤ _
    rw [zero_sum_last u hu, map_neg_eq_map]
    calc
      w (∑ i : Fin r, u i.castSucc) ≤ ∑ i : Fin r, w (u i.castSucc) :=
        w.val.sum_le Finset.univ (fun i : Fin r => u i.castSucc)
      _ ≤ ∑ _i : Fin r, infiniteNorm w (fun i : Fin r => u i.castSucc) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finite.le_ciSup (fun i : Fin r => w (u i.castSucc)) i
      _ = (r : ℝ) * infiniteNorm w (fun i : Fin r => u i.castSucc) := by simp
  · exact (Finite.le_ciSup (fun i : Fin r => w (u i.castSucc)) i).trans
      (le_mul_of_one_le_left hn hr)

theorem relativeLogHeight_zero_sum_le {r : ℕ} [NeZero r]
    (u : Fin (r + 1) → ℚ) (hu : ∑ j, u j = 0) :
    relativeLogHeight u ≤ (r : ℝ) * relativeLogHeight (fun i : Fin r => u i.castSucc) := by
  unfold relativeLogHeight
  simp only [Fintype.prod_unique, IsTotallyReal.mult_eq, pow_one]
  simp_rw [finiteNorm_zero_sum u hu]
  have hf : 0 ≤ ∏ᶠ v : FinitePlace ℚ, finiteNorm v (fun i : Fin r => u i.castSucc) := by
    exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  calc
    _ ≤ ((r : ℝ) * infiniteNorm default (fun i : Fin r => u i.castSucc)) *
        ∏ᶠ v : FinitePlace ℚ, finiteNorm v (fun i : Fin r => u i.castSucc) :=
      mul_le_mul_of_nonneg_right (infiniteNorm_zero_sum_le u hu default) hf
    _ = _ := by ring

theorem affineHeight_zero_sum_le {r : ℕ} [NeZero r]
    (u : Fin (r + 1) → ℚ) (hu : ∑ j, u j = 0)
    (hx : (fun i : Fin r => u i.castSucc) ≠ 0) :
    affineHeight u ≤ Real.log (r : ℝ) + affineHeight (fun i : Fin r => u i.castSucc) := by
  have hune : u ≠ 0 := by
    intro h
    apply hx
    exact funext fun i => congrFun h i.castSucc
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have h := Real.log_le_log (relativeLogHeight_pos u hune) (relativeLogHeight_zero_sum_le u hu)
  rw [Real.log_mul hr (relativeLogHeight_pos _ hx).ne'] at h
  simpa only [affineHeight, Module.finrank_self, Nat.cast_one, div_one] using h

theorem weighted_relativeLogHeight_lower {r : ℕ} [NeZero r]
    (A z : Fin r → ℤ) (hz : Finset.univ.gcd z = 1)
    (hA : ∀ i, A i ≠ 0) (n : ℕ) (D : ℤ) (hDpos : 0 < D)
    (hD : ∀ i, A i ∣ D) :
    (↑(⨆ i, |z i|) : ℝ) ^ n / (D : ℝ) ≤
      relativeLogHeight (fun i => ((A i * z i ^ n : ℤ) : ℚ)) := by
  classical
  let u : Fin r → ℤ := fun i => A i * z i ^ n
  let g : ℤ := Finset.univ.gcd u
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Finset.gcd_eq_zero_iff.mpr (by simp)] at hz
    norm_num at hz
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz0
  have huj : u j ≠ 0 := mul_ne_zero (hA j) (pow_ne_zero n hj)
  have hu : u ≠ 0 := Function.ne_iff.mpr ⟨j, huj⟩
  have hg0 : g ≠ 0 := by
    intro h
    exact huj (Finset.gcd_eq_zero_iff.mp h j (Finset.mem_univ j))
  have hgnonneg : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd ..)
  have hgpos : 0 < g := lt_of_le_of_ne hgnonneg (Ne.symm hg0)
  have hgd : g ≤ D := Int.le_of_dvd hDpos (weighted_gcd_dvd_common_multiple A z hz n D hD)
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin r => |z i|)
  have hmax : (⨆ i, |z i|) ^ n ≤ ⨆ i, |u i| := by
    rw [← hi]
    have hAi : 1 ≤ |A i| := by have := abs_pos.mpr (hA i); omega
    calc
      |z i| ^ n ≤ |A i| * |z i| ^ n := le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) hAi
      _ = |u i| := by simp only [u, abs_mul, abs_pow]
      _ ≤ ⨆ i, |u i| := Finite.le_ciSup (fun i => |u i|) i
  have hnr : 0 ≤ (↑(⨆ i, |u i|) : ℝ) := by
    have h : 0 ≤ ⨆ i, |u i| := (abs_nonneg (u i)).trans (Finite.le_ciSup (fun i => |u i|) i)
    exact_mod_cast h
  have hmaxr : (↑(⨆ i, |z i|) : ℝ) ^ n ≤ (↑(⨆ i, |u i|) : ℝ) := by
    exact_mod_cast hmax
  have hgdR : (g : ℝ) ≤ D := by exact_mod_cast hgd
  have hgpR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hDpR : (0 : ℝ) < D := by exact_mod_cast hDpos
  rw [integral_relativeLogHeight u hu]
  exact (div_le_div_iff₀ hDpR hgpR).mpr (mul_le_mul hmaxr hgdR hgpR.le hnr)

theorem weighted_affineHeight_lower {r : ℕ} [NeZero r]
    (A z : Fin r → ℤ) (hz : Finset.univ.gcd z = 1)
    (hA : ∀ i, A i ≠ 0) (n : ℕ) (D : ℤ) (hDpos : 0 < D)
    (hD : ∀ i, A i ∣ D) :
    (n : ℝ) * Real.log (↑(⨆ i, |z i|) : ℝ) - Real.log (D : ℝ) ≤
      affineHeight (fun i => ((A i * z i ^ n : ℤ) : ℚ)) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Finset.gcd_eq_zero_iff.mpr (by simp)] at hz
    norm_num at hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
  have hmZ : 0 < ⨆ i, |z i| := lt_of_lt_of_le (abs_pos.mpr hi) (Finite.le_ciSup (fun i => |z i|) i)
  have hm : (0 : ℝ) < ↑(⨆ i, |z i|) := by exact_mod_cast hmZ
  have hDp : (0 : ℝ) < D := by exact_mod_cast hDpos
  have h := Real.log_le_log (div_pos (pow_pos hm n) hDp)
    (weighted_relativeLogHeight_lower A z hz hA n D hDpos hD)
  rw [Real.log_div (pow_ne_zero n hm.ne') hDp.ne', Real.log_pow] at h
  simpa only [affineHeight, Module.finrank_self, Nat.cast_one, div_one] using h

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace
open NumberField Matrix

theorem omitted_product {r : ℕ} (a : Fin (r + 1) → ℝ)
    (j : Fin (r + 1)) (h : a j ≠ 0) (N : ℝ) :
    (∏ i : Fin r, a (j.succAbove i) / N) =
      (∏ i : Fin (r + 1), a i) / (a j * N ^ r) := by
  rw [Finset.prod_div_distrib, Fin.prod_univ_succAbove a j]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_div_mul_left _ _ h]

theorem finite_product_formula (T : Finset (FinitePlace ℚ))
    (q : ℚ) (hq : q ≠ 0) (hT : ∀ v, v ∉ T → v q = 1) :
    (∏ w : InfinitePlace ℚ, w q ^ w.mult) * (∏ v ∈ T, v q) = 1 := by
  rw [← NumberField.prod_abs_eq_one hq]
  congr 1
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hn
  exact hv (hT v hn)

theorem finiteNorm_outside {r : ℕ} [Nonempty (Fin r)]
    (x : Fin r → ℚ) (v : FinitePlace ℚ) (h : ∀ i, v (x i) = 1) :
    finiteNorm v x = 1 := by
  simp [finiteNorm, h]

theorem height_finite_support {r : ℕ} [Nonempty (Fin r)]
    (x : Fin r → ℚ) (T : Finset (FinitePlace ℚ))
    (hT : ∀ v, v ∉ T → ∀ i, v (x i) = 1) :
    relativeLogHeight x =
      (∏ w : InfinitePlace ℚ, infiniteNorm w x ^ w.mult) *
        (∏ v ∈ T, finiteNorm v x) := by
  unfold relativeLogHeight
  congr 1
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hn
  exact hv (finiteNorm_outside x v (hT v hn))

theorem selected_product_identity {r : ℕ} [Nonempty (Fin r)]
    (L : Fin (r + 1) → Fin r → ℚ) (u : Fin (r + 1) → ℚ)
    (T : Finset (FinitePlace ℚ)) (jI : InfinitePlace ℚ → Fin (r + 1))
    (jF : FinitePlace ℚ → Fin (r + 1))
    (hu : ∀ j, u j ≠ 0)
    (he : ∀ j, L j ⬝ᵥ (fun i => u i.castSucc) = u j)
    (hT : ∀ v, v ∉ T → ∀ j, v (u j) = 1)
    (hI : ∀ w, w (u (jI w)) = infiniteNorm w u)
    (hF : ∀ v ∈ T, v (u (jF v)) = finiteNorm v u) :
    leftHandSide L T (fun w => (jI w).succAbove) (fun v => (jF v).succAbove)
      (fun i => u i.castSucc) =
      1 / (relativeLogHeight u * relativeLogHeight (fun i => u i.castSucc) ^ r) := by
  classical
  let x : Fin r → ℚ := fun i => u i.castSucc
  have hi (w : InfinitePlace ℚ) :
      (∏ i : Fin r, (w (L ((jI w).succAbove i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) =
        (∏ j, w (u j) ^ w.mult) /
          (infiniteNorm w u ^ w.mult * (infiniteNorm w x ^ w.mult) ^ r) := by
    simp_rw [show ∀ j, L j ⬝ᵥ x = u j from he]
    rw [Finset.prod_pow, omitted_product (fun j => w (u j)) (jI w)
      (w.val.ne_zero_iff.mpr (hu (jI w))), div_pow, mul_pow,
      ← Finset.prod_pow, hI w, pow_right_comm]
  have hf (v : FinitePlace ℚ) (hv : v ∈ T) :
      (∏ i : Fin r, v (L ((jF v).succAbove i) ⬝ᵥ x) / finiteNorm v x) =
        (∏ j, v (u j)) / (finiteNorm v u * finiteNorm v x ^ r) := by
    simp_rw [show ∀ j, L j ⬝ᵥ x = u j from he]
    rw [omitted_product (fun j => v (u j)) (jF v)
      (v.val.ne_zero_iff.mpr (hu (jF v))), hF v hv]
  have hp :
      (∏ w : InfinitePlace ℚ, ∏ j, w (u j) ^ w.mult) *
        (∏ v ∈ T, ∏ j, v (u j)) = 1 := by
    rw [Finset.prod_comm (s := (Finset.univ : Finset (InfinitePlace ℚ))),
      Finset.prod_comm (s := T), ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    exact finite_product_formula T (u j) (hu j) (fun v hv => hT v hv j)
  simp only [Finset.prod_pow] at hp
  change leftHandSide L T (fun w => (jI w).succAbove) (fun v => (jF v).succAbove) x =
    1 / (relativeLogHeight u * relativeLogHeight x ^ r)
  unfold leftHandSide
  simp_rw [hi]
  rw [Finset.prod_congr rfl hf]
  simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [div_mul_div_comm, hp, height_finite_support u T hT,
    height_finite_support x T (fun v hv i => hT v hv i.castSucc), mul_pow]
  congr 1
  ring

theorem selected_product_bound {r : ℕ} [Nonempty (Fin r)]
    (L : Fin (r + 1) → Fin r → ℚ) (u : Fin (r + 1) → ℚ)
    (T : Finset (FinitePlace ℚ)) (jI : InfinitePlace ℚ → Fin (r + 1))
    (jF : FinitePlace ℚ → Fin (r + 1))
    (hu : ∀ j, u j ≠ 0)
    (he : ∀ j, L j ⬝ᵥ (fun i => u i.castSucc) = u j)
    (hT : ∀ v, v ∉ T → ∀ j, v (u j) = 1)
    (hI : ∀ w, w (u (jI w)) = infiniteNorm w u)
    (hF : ∀ v ∈ T, v (u (jF v)) = finiteNorm v u) :
    leftHandSide L T (fun w => (jI w).succAbove) (fun v => (jF v).succAbove)
      (fun i => u i.castSucc) ≤
      Real.exp (-((r : ℝ) + 1) * affineHeight (fun i => u i.castSucc)) := by
  classical
  let x : Fin r → ℚ := fun i => u i.castSucc
  have hx : x ≠ 0 := Function.ne_iff.mpr ⟨Classical.ofNonempty, hu _⟩
  have hu' : u ≠ 0 := Function.ne_iff.mpr ⟨0, hu 0⟩
  have hpos : 0 < relativeLogHeight x := by
    rw [show relativeLogHeight x = Height.mulHeight x from (NumberField.mulHeight_eq hx).symm]
    exact Height.mulHeight_pos x
  have hcomp : relativeLogHeight x ≤ relativeLogHeight u := by
    rw [show relativeLogHeight x = Height.mulHeight x from (NumberField.mulHeight_eq hx).symm,
      show relativeLogHeight u = Height.mulHeight u from (NumberField.mulHeight_eq hu').symm]
    exact Height.mulHeight_comp_le Fin.castSucc u
  have hexp : Real.exp (-((r : ℝ) + 1) * affineHeight x) =
      1 / (relativeLogHeight x * relativeLogHeight x ^ r) := by
    rw [affineHeight]
    simp only [Module.finrank_self, Nat.cast_one, div_one]
    rw [neg_mul, Real.exp_neg, show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by simp,
      Real.exp_nat_mul, Real.exp_log hpos, pow_succ]
    simp only [one_div, mul_comm]
  rw [selected_product_identity L u T jI jF hu he hT hI hF]
  change 1 / (relativeLogHeight u * relativeLogHeight x ^ r) ≤ _
  rw [hexp]
  exact one_div_le_one_div_of_le (mul_pos hpos (pow_pos hpos _))
    (mul_le_mul_of_nonneg_right hcomp (pow_nonneg hpos.le _))

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace NumberField Matrix
attribute [local irreducible] EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound

def rows₃ : Fin 4 → Fin 3 → ℚ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![-1,-1,-1]]

def rows₂ : Fin 3 → Fin 2 → ℚ := ![![1,0], ![0,1], ![-1,-1]]

theorem omit_three (j : Fin 4) :
    (Matrix.of (fun i : Fin 3 => rows₃ (j.succAbove i))).det = 1 ∨
    (Matrix.of (fun i : Fin 3 => rows₃ (j.succAbove i))).det = -1 := by
  fin_cases j <;> norm_num [rows₃, Matrix.det_fin_three, Fin.succAbove, Matrix.of_apply]

theorem omit_two (j : Fin 3) :
    (Matrix.of (fun i : Fin 2 => rows₂ (j.succAbove i))).det = 1 ∨
    (Matrix.of (fun i : Fin 2 => rows₂ (j.succAbove i))).det = -1 := by
  fin_cases j <;> norm_num [rows₂, Matrix.det_fin_two, Fin.succAbove, Matrix.of_apply]

theorem frames₃ (T : Finset (FinitePlace ℚ)) (vI : InfinitePlace ℚ → Fin 4)
    (vF : FinitePlace ℚ → Fin 4) :
    Frames rows₃ T (fun w => (vI w).succAbove) (fun v => (vF v).succAbove) := by
  have hi (j : Fin 4) : LinearIndependent ℚ (fun i : Fin 3 => rows₃ (j.succAbove i)) := by
    apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (fun i => rows₃ (j.succAbove i)))
    rcases omit_three j with h | h <;> rw [h] <;> norm_num
  exact ⟨fun w => hi (vI w), fun v _ => hi (vF v)⟩

theorem frames₂ (T : Finset (FinitePlace ℚ)) (vI : InfinitePlace ℚ → Fin 3)
    (vF : FinitePlace ℚ → Fin 3) :
    Frames rows₂ T (fun w => (vI w).succAbove) (fun v => (vF v).succAbove) := by
  have hi (j : Fin 3) : LinearIndependent ℚ (fun i : Fin 2 => rows₂ (j.succAbove i)) := by
    apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (fun i => rows₂ (j.succAbove i)))
    rcases omit_two j with h | h <;> rw [h] <;> norm_num
  exact ⟨fun w => hi (vI w), fun v _ => hi (vF v)⟩

theorem rows₂_listHeight : listHeight rows₂ = 0 := by
  apply listHeight_zero_of_signed_unit_entries
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [rows₂]

theorem rows₃_listHeight : listHeight rows₃ = 0 := by
  apply listHeight_zero_of_signed_unit_entries
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [rows₃]

theorem rows₂_eval (u : Fin 3 → ℚ) (hu : ∑ i, u i = 0) (j : Fin 3) :
    rows₂ j ⬝ᵥ (fun i => u i.castSucc) = u j := by
  have hs : u 0 + u 1 + u 2 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hu
  fin_cases j <;> simp [rows₂, dotProduct, Fin.sum_univ_succ]
  linarith

theorem rows₃_eval (u : Fin 4 → ℚ) (hu : ∑ i, u i = 0) (j : Fin 4) :
    rows₃ j ⬝ᵥ (fun i => u i.castSucc) = u j := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hu
  fin_cases j <;> simp [rows₃, dotProduct, Fin.sum_univ_succ]
  linarith

theorem exists_maximal_selectors {r : ℕ} (u : Fin (r + 1) → ℚ) :
    ∃ (jI : InfinitePlace ℚ → Fin (r + 1)) (jF : FinitePlace ℚ → Fin (r + 1)),
      (∀ w, w (u (jI w)) = infiniteNorm w u) ∧
      ∀ v, v (u (jF v)) = finiteNorm v u := by
  classical
  have h (v : AbsoluteValue ℚ ℝ) : ∃ j, v (u j) = ⨆ i, v (u i) :=
    exists_eq_ciSup_of_finite
  choose jI hi using fun w : InfinitePlace ℚ => h w.val
  choose jF hf using fun v : FinitePlace ℚ => h v.val
  exact ⟨jI, jF, hi, hf⟩

theorem ternary_height_bound (h : EffectiveSubspace.Statement)
    (u : Fin 3 → ℚ) (hu : ∀ j, u j ≠ 0) (hsum : ∑ j, u j = 0)
    (T : Finset (FinitePlace ℚ))
    (hT : ∀ v, v ∉ T → ∀ j, v (u j) = 1) :
    affineHeight (fun i : Fin 2 => u i.castSucc) ≤
      max 144 ((singleBound 2 3 1 0 : ℝ) *
        (1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))) := by
  classical
  let x : Fin 2 → ℚ := fun i => u i.castSucc
  have hx : x ≠ 0 := Function.ne_iff.mpr ⟨0, hu 0⟩
  obtain ⟨jI, jF, hI, hF⟩ := exists_maximal_selectors u
  have hle := selected_product_bound rows₂ u T jI jF hu (rows₂_eval u hsum) hT hI
    (fun v _ => hF v)
  by_cases ht : (singleBound 2 3 1 0 : ℝ) *
      (1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x
  · obtain ⟨y, hy, hxy, hb⟩ := h 2 3 0 ℚ rows₂ T
      (fun w => (jI w).succAbove) (fun v => (jF v).succAbove)
      (by decide) (frames₂ T jI jF) x hx
      (by simpa only [Nat.cast_ofNat, Nat.cast_zero, zero_add, div_one,
        Module.finrank_self, Nat.cast_one, mul_one] using hle)
      (by simpa [Module.finrank_self, rows₂_listHeight] using ht)
    have hb' : affineHeight y ≤ 144 := by norm_num [rows₂_listHeight] at hb ⊢; exact hb
    rw [perpendicular_affineHeight_eq x y hx hy hxy] at hb'
    exact hb'.trans (le_max_left _ _)
  · exact (le_of_not_gt ht).trans (le_max_right _ _)

theorem quaternary_small_normal (h : EffectiveSubspace.Statement)
    (u : Fin 4 → ℚ) (hu : ∀ j, u j ≠ 0) (hsum : ∑ j, u j = 0)
    (T : Finset (FinitePlace ℚ))
    (hT : ∀ v, v ∉ T → ∀ j, v (u j) = 1)
    (ht : (singleBound 3 4 1 0 : ℝ) *
      (1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) <
      affineHeight (fun i : Fin 3 => u i.castSucc)) :
    ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ (fun i => u i.castSucc) = 0 ∧
      affineHeight y ≤ 1024 := by
  classical
  let x : Fin 3 → ℚ := fun i => u i.castSucc
  have hx : x ≠ 0 := Function.ne_iff.mpr ⟨0, hu 0⟩
  obtain ⟨jI, jF, hI, hF⟩ := exists_maximal_selectors u
  have hle := selected_product_bound rows₃ u T jI jF hu (rows₃_eval u hsum) hT hI
    (fun v _ => hF v)
  obtain ⟨y, hy, hxy, hb⟩ := h 3 4 0 ℚ rows₃ T
    (fun w => (jI w).succAbove) (fun v => (jF v).succAbove)
    (by decide) (frames₃ T jI jF) x hx
    (by simpa only [Nat.cast_ofNat, Nat.cast_zero, zero_add, div_one,
      Module.finrank_self, Nat.cast_one, mul_one] using hle)
    (by simpa [Module.finrank_self, rows₃_listHeight] using ht)
  refine ⟨y, hy, hxy, ?_⟩
  norm_num [rows₃_listHeight] at hb ⊢
  exact hb

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace NumberField Matrix

theorem exists_primitive_integer_rep {r : ℕ} [NeZero r]
    (x : Fin r → ℚ) (hx : x ≠ 0) :
    ∃ z : Fin r → ℤ, Finset.univ.gcd z = 1 ∧
      ∃ c : ℚ, c ≠ 0 ∧ x = c • (fun i => (z i : ℚ)) := by
  classical
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) x
  have hm' (i : Fin r) : ∃ z : ℤ, (z : ℚ) = (m.1 : ℚ) * x i := by
    simpa [IsLocalization.IsInteger, zsmul_eq_mul] using hm i
  choose z hz using hm'
  have hmq : (m.1 : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
  have hzn : z ≠ 0 := by
    intro hzero
    apply hx
    ext i
    have hzi := hz i
    rw [hzero] at hzi
    simpa only [Pi.zero_apply, Int.cast_zero, eq_comm, mul_eq_zero, hmq, false_or] using hzi
  let g : ℤ := Finset.univ.gcd z
  have hg : g ≠ 0 := by
    intro h
    apply hzn
    ext i
    exact Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ i)
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  obtain ⟨w, hw, hwg⟩ := Finset.extract_gcd z
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin r)).Nonempty)
  refine ⟨w, hwg, (g : ℚ) / (m.1 : ℚ), div_ne_zero hgq hmq, ?_⟩
  ext i
  have hwi : z i = g * w i := hw i (Finset.mem_univ i)
  have hi : (g : ℚ) * (w i : ℚ) = (m.1 : ℚ) * x i := by
    simpa only [hwi, Int.cast_mul] using hz i
  change x i = ((g : ℚ) / (m.1 : ℚ)) * (w i : ℚ)
  field_simp
  linear_combination -hi

theorem small_height_integer_rep {r : ℕ} [NeZero r]
    (x : Fin r → ℚ) (hx : x ≠ 0) (B : ℝ) (hb : affineHeight x ≤ B) :
    ∃ z : Fin r → ℤ, Finset.univ.gcd z = 1 ∧
      (∀ i, |(z i : ℝ)| ≤ Real.exp B) ∧
      ∃ c : ℚ, c ≠ 0 ∧ x = c • (fun i => (z i : ℚ)) := by
  obtain ⟨z, hz, c, hc, hrep⟩ := exists_primitive_integer_rep x hx
  have hzn : (fun i => (z i : ℚ)) ≠ 0 := by
    intro he
    apply hx
    rw [hrep, he, smul_zero]
  have hlog : Real.log (↑(⨆ i, |z i|) : ℝ) ≤ B := by
    rw [hrep, affineHeight_projective _ hzn c hc, primitive_affineHeight z hz] at hb
    exact hb
  have hpos : (0 : ℝ) < ↑(⨆ i, |z i|) := by
    rw [← primitive_relativeLogHeight z hz]
    exact relativeLogHeight_pos _ hzn
  have hmax : (↑(⨆ i, |z i|) : ℝ) ≤ Real.exp B := by
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog
  refine ⟨z, hz, ?_, c, hc, hrep⟩
  intro i
  apply le_trans _ hmax
  have hi : |z i| ≤ ⨆ j, |z j| := Finite.le_ciSup (fun j => |z j|) i
  exact_mod_cast hi

theorem small_normal_integer_rep (x y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hxy : y ⬝ᵥ x = 0) (hb : affineHeight y ≤ 1024) :
    ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      (fun i => (z i : ℚ)) ⬝ᵥ x = 0 ∧
      ∀ i, |(z i : ℝ)| ≤ Real.exp 1024 := by
  obtain ⟨z, hz, hbz, c, hc, he⟩ := small_height_integer_rep y hy 1024 hb
  have hzn : z ≠ 0 := by
    intro hz0
    apply hy
    rw [he]
    ext i
    simp [hz0]
  refine ⟨z, hzn, hz, ?_, hbz⟩
  rw [he, smul_dotProduct, smul_eq_mul] at hxy
  exact (mul_eq_zero.mp hxy).resolve_left hc

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace NumberField Matrix
attribute [local irreducible] EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound

theorem normalize_weighted_relation {r : ℕ} [NeZero r]
    (A z : Fin r → ℤ) (n : ℕ) (hz : ∀ i, z i ≠ 0)
    (hsum : (∑ i, A i * z i ^ n) = 0) :
    ∃ (g : ℤ) (w : Fin r → ℤ), g ≠ 0 ∧ Finset.univ.gcd w = 1 ∧
      (∀ i, z i = g * w i) ∧ (∀ i, w i ≠ 0) ∧ (∑ i, A i * w i ^ n) = 0 := by
  classical
  let g : ℤ := Finset.univ.gcd z
  have hg : g ≠ 0 := by
    intro h
    exact hz 0 (Finset.gcd_eq_zero_iff.mp h 0 (Finset.mem_univ 0))
  obtain ⟨w, hw, hwg⟩ := Finset.extract_gcd z
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin r)).Nonempty)
  have hzw (i : Fin r) : z i = g * w i := hw i (Finset.mem_univ i)
  have hwne (i : Fin r) : w i ≠ 0 := by
    intro hwi
    apply hz i
    rw [hzw i, hwi, mul_zero]
  have hrel : g ^ n * (∑ i, A i * w i ^ n) = 0 := by
    calc
      _ = ∑ i, A i * z i ^ n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hzw i, mul_pow]
        ring
      _ = 0 := hsum
  exact ⟨g, w, hg, hwg, hzw, hwne, (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero n hg)⟩

theorem ternary_height_absorption {n s C h : ℝ}
    (hs : 1 ≤ s) (hc : 0 ≤ C) (hh : 1 / 2 ≤ h)
    (hbound : n * h ≤ 3*C + 145 + s*(1 + 3*C + 3*h))
    (hn : 2*(3*C + 145 + s*(1 + 3*C)) + 3*s < n) : False := by
  have hpos : 0 < h := by linarith
  have ha : 0 ≤ 3*C + 145 + s*(1 + 3*C) := by positivity
  nlinarith [mul_lt_mul_of_pos_right hn hpos,
    mul_nonneg ha (sub_nonneg.mpr hh)]

theorem primitive_ternary_abs_eq (hsub : EffectiveSubspace.Statement)
    (n : ℕ) (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n)
    (A z : Fin 3 → ℤ) (hA : ∀ i, A i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hprim : Finset.univ.gcd z = 1) (hB : ∀ i, |A i| ≤ (2 : ℤ)^3000)
    (hsum : (∑ i, A i * z i ^ n) = 0) : ∀ i j, |z i| = |z j| := by
  classical
  let M : ℤ := ⨆ i, |z i|
  have hzM (i : Fin 3) : |z i| ≤ M := Finite.le_ciSup (fun j => |z j|) i
  by_cases hM : 2 ≤ M
  · have hMreal : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hh : (1 : ℝ) / 2 ≤ Real.log (M : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hMreal)
    have hlogz (i : Fin 3) : Real.log |(z i : ℝ)| ≤ Real.log (M : ℝ) := by
      apply Real.log_le_log (abs_pos.mpr <| Int.cast_ne_zero.mpr (hz i))
      exact_mod_cast hzM i
    have hlogA (i : Fin 3) : Real.log |(A i : ℝ)| ≤ 3000 :=
      coefficient_log_bound 3000 (A i) (hA i) (hB i)
    obtain ⟨T, hT, hTb⟩ := exists_weighted_power_support_bounded A z hA hz n
      3000 (Real.log (M : ℝ)) hlogA hlogz
    have hTb' : (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        3 * 3000 + 3 * Real.log (M : ℝ) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat, mul_add] using hTb
    let u : Fin 3 → ℚ := fun i => ((A i * z i ^ n : ℤ) : ℚ)
    have hun : ∀ i, u i ≠ 0 := by
      intro i
      dsimp [u]
      exact_mod_cast mul_ne_zero (hA i) (pow_ne_zero n (hz i))
    have hus : ∑ i, u i = 0 := by
      dsimp [u]
      exact_mod_cast hsum
    have hTu : ∀ v : FinitePlace ℚ, v ∉ T → ∀ i, v (u i) = 1 := by
      simpa only [u, Int.cast_mul, Int.cast_pow] using hT
    have hupper := ternary_height_bound hsub u hun hus T hTu
    have hs : (1 : ℝ) ≤ singleBound 2 3 1 0 := by
      exact_mod_cast singleBound_pos 2 3 1 0
    have hupper' : affineHeight (fun i : Fin 2 => u i.castSucc) ≤
        max 144 ((singleBound 2 3 1 0 : ℝ) *
          (1 + 3 * 3000 + 3 * Real.log (M : ℝ))) := by
      apply hupper.trans
      apply max_le_max le_rfl
      apply mul_le_mul_of_nonneg_left _ (by linarith : (0 : ℝ) ≤ singleBound 2 3 1 0)
      linarith
    let D : ℤ := |∏ i, A i|
    have hDpos : 0 < D := abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hA i)
    have hAD (i : Fin 3) : A i ∣ D :=
      (dvd_abs _ _).mpr (Finset.dvd_prod_of_mem A (Finset.mem_univ i))
    have hDlog : Real.log (D : ℝ) ≤ 3 * 3000 := by
      dsimp [D]
      rw [Int.cast_abs, Int.cast_prod, Finset.abs_prod,
        Real.log_prod (fun i _ => abs_ne_zero.mpr <| Int.cast_ne_zero.mpr (hA i))]
      calc
        (∑ i, Real.log |(A i : ℝ)|) ≤ ∑ _i : Fin 3, (3000 : ℝ) :=
          Finset.sum_le_sum fun i _ => hlogA i
        _ = 3 * 3000 := by norm_num
    have hlower := weighted_affineHeight_lower A z hprim hA n D hDpos hAD
    have hx : (fun i : Fin 2 => u i.castSucc) ≠ 0 := Function.ne_iff.mpr ⟨0, hun 0⟩
    have hdrop := affineHeight_zero_sum_le u hus hx
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnonneg : 0 ≤ (singleBound 2 3 1 0 : ℝ) *
        (1 + 3 * 3000 + 3 * Real.log (M : ℝ)) := by
      have : 0 ≤ Real.log (M : ℝ) := by linarith
      positivity
    have hmax : max 144 ((singleBound 2 3 1 0 : ℝ) *
        (1 + 3 * 3000 + 3 * Real.log (M : ℝ))) ≤
        144 + (singleBound 2 3 1 0 : ℝ) *
        (1 + 3 * 3000 + 3 * Real.log (M : ℝ)) := by
      exact max_le (by linarith) (by linarith)
    have hbound : (n : ℝ) * Real.log (M : ℝ) ≤ 3 * 3000 + 145 +
        (singleBound 2 3 1 0 : ℝ) * (1 + 3 * 3000 + 3 * Real.log (M : ℝ)) := by
      change (n : ℝ) * Real.log (M : ℝ) - Real.log (D : ℝ) ≤ affineHeight u at hlower
      norm_num only [Nat.cast_ofNat] at hdrop
      linarith
    exact (ternary_height_absorption hs (by norm_num) hh hbound (ternary_numeric_budget hn)).elim
  · have hones (i : Fin 3) : |z i| = 1 := by
      have hp := abs_pos.mpr (hz i)
      have hm := hzM i
      omega
    intro i j
    rw [hones i, hones j]

theorem variable_coefficient_three_term (hsub : EffectiveSubspace.Statement)
    (n : ℕ) (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n)
    (A z : Fin 3 → ℤ) (hA : ∀ i, A i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hB : ∀ i, |A i| ≤ (2 : ℤ)^3000)
    (hsum : (∑ i, A i * z i ^ n) = 0) : ∀ i j, |z i| = |z j| := by
  obtain ⟨g, w, _, hwprim, hw, hwn, hwsum⟩ := normalize_weighted_relation A z n hz hsum
  have heq := primitive_ternary_abs_eq hsub n hn A w hA hwn hwprim hB hwsum
  intro i j
  rw [hw i, hw j, abs_mul, abs_mul, heq i j]

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power

/-- Signed indicator of an integral coordinate at a fixed absolute magnitude. -/
def signedAt (m z : ℤ) : ℤ := if |z| = m then z.sign else 0

private theorem sign_bounds (z : ℤ) : -1 ≤ z.sign ∧ z.sign ≤ 1 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Int.sign_eq_neg_one_of_neg hz]
    norm_num
  · norm_num
  · rw [Int.sign_eq_one_of_pos hz]
    norm_num

private theorem signedAt_bounds (m z : ℤ) : -1 ≤ signedAt m z ∧ signedAt m z ≤ 1 := by
  unfold signedAt
  split_ifs
  · exact sign_bounds z
  · norm_num

private theorem odd_power_sign (n : ℕ) (hn : Odd n) (z : ℤ) :
    z ^ n = z.sign * |z| ^ n := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [Int.sign_eq_neg_one_of_neg hz, abs_of_neg hz, hn.neg_pow]
  · simp [hn0]
  · simp [Int.sign_eq_one_of_pos hz, abs_of_pos hz]

/-- An odd power separates into its two signed magnitude components, including zero. -/
theorem odd_power_two_magnitudes (n : ℕ) (hn : Odd n) (U V z : ℤ)
    (hUV : U ≠ V) (hz : z = 0 ∨ |z| = U ∨ |z| = V) :
    z ^ n = signedAt U z * U ^ n + signedAt V z * V ^ n := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  rcases hz with rfl | hz | hz
  · simp [signedAt, hn0]
  · rw [odd_power_sign n hn z]
    simp [signedAt, hz, hUV]
  · rw [odd_power_sign n hn z]
    simp [signedAt, hz, Ne.symm hUV]

/-- The signed coefficient of either magnitude in the original four-term relation is at most 8. -/
theorem signed_coefficient_bound (U a b c d : ℤ) :
    |signedAt U a - signedAt U c + 3 * (signedAt U b - signedAt U d)| ≤ 8 := by
  have ha := signedAt_bounds U a
  have hb := signedAt_bounds U b
  have hc := signedAt_bounds U c
  have hd := signedAt_bounds U d
  rw [abs_le]
  omega

/-- Digit balance at every magnitude recovers each ordered coordinate. -/
theorem signed_balance_recovers_pair (a b c d : ℤ)
    (h : ∀ U : ℤ, signedAt U a - signedAt U c +
      3 * (signedAt U b - signedAt U d) = 0) : a = c ∧ b = d := by
  have hdigit (U : ℤ) : signedAt U a = signedAt U c ∧ signedAt U b = signedAt U d := by
    have ha := signedAt_bounds U a
    have hc := signedAt_bounds U c
    have he := h U
    omega
  have hcoord (z w : ℤ) (hzw : ∀ U, signedAt U z = signedAt U w) : z = w := by
    by_cases hz : z = 0
    · subst z
      by_contra hw
      have he := hzw |w|
      simp [signedAt] at he
      exact hw (Int.sign_eq_zero_iff_zero.mp he.symm).symm
    · have he := hzw |z|
      have ha : |w| = |z| := by
        by_contra hne
        simp [signedAt, hne] at he
        exact hz he
      have he' : z.sign = w.sign := by simpa [signedAt, ha] using he
      calc
        z = z.sign * |z| := (Int.sign_mul_abs z).symm
        _ = w.sign * |w| := by rw [he', ha]
        _ = w := Int.sign_mul_abs w
  exact ⟨hcoord a c (fun U => (hdigit U).1), hcoord b d (fun U => (hdigit U).2)⟩

/-- Coprime reduction of a two-term equation forces equality once every coefficient
    is smaller than the least possible nontrivial reduced power. -/
theorem two_term_nat_eq_of_coeff_lt_pow (n a b u v : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (haB : a < 2 ^ n) (hbB : b < 2 ^ n)
    (he : a * u ^ n = b * v ^ n) : u = v := by
  obtain ⟨g, p, q, hg, hpq, hup, hvq⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left v hu)
  have he' : a * p ^ n = b * q ^ n := by
    apply mul_right_cancel₀ (pow_ne_zero n (ne_of_gt hg))
    simpa only [hup, hvq, mul_pow, mul_assoc] using he
  have hpdiv : p ^ n ∣ b := by
    apply (hpq.pow n n).dvd_of_dvd_mul_right
    rw [← he']
    exact dvd_mul_left _ _
  have hqdiv : q ^ n ∣ a := by
    apply (hpq.symm.pow n n).dvd_of_dvd_mul_right
    rw [he']
    exact dvd_mul_left _ _
  have hp1 : p = 1 := by
    have hp0 : p ≠ 0 := by intro hp; simp [hp] at hup; omega
    have hp2 : p < 2 := by
      by_contra hh
      have hp2' : 2 ≤ p := by omega
      have := (Nat.pow_le_pow_left hp2' n).trans (Nat.le_of_dvd hb hpdiv)
      omega
    omega
  have hq1 : q = 1 := by
    have hq0 : q ≠ 0 := by intro hq; simp [hq] at hvq; omega
    have hq2 : q < 2 := by
      by_contra hh
      have hq2' : 2 ≤ q := by omega
      have := (Nat.pow_le_pow_left hq2' n).trans (Nat.le_of_dvd ha hqdiv)
      omega
    omega
  rw [hp1, one_mul] at hup
  rw [hq1, one_mul] at hvq
  exact hup.trans hvq.symm

/-- The two-term variable-coefficient lemma is elementary and does not require
    the effective subspace hypothesis. -/
theorem two_term_abs_eq_of_coeff_lt_pow (n : ℕ) (A B U V : ℤ)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : U ≠ 0) (hv : V ≠ 0)
    (haB : |A| < (2 : ℤ) ^ n) (hbB : |B| < (2 : ℤ) ^ n)
    (he : A * U ^ n + B * V ^ n = 0) : |U| = |V| := by
  have hnateq : A.natAbs * U.natAbs ^ n = B.natAbs * V.natAbs ^ n := by
    have he' : A * U ^ n = -(B * V ^ n) := by omega
    have := congrArg Int.natAbs he'
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] using this
  have haB' : A.natAbs < 2 ^ n := by
    exact_mod_cast (show (A.natAbs : ℤ) < (2 : ℤ) ^ n by
      simpa only [Int.natCast_natAbs] using haB)
  have hbB' : B.natAbs < 2 ^ n := by
    exact_mod_cast (show (B.natAbs : ℤ) < (2 : ℤ) ^ n by
      simpa only [Int.natCast_natAbs] using hbB)
  have heq := two_term_nat_eq_of_coeff_lt_pow n A.natAbs B.natAbs U.natAbs V.natAbs
    (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb)
    (Int.natAbs_pos.mpr hu) (Int.natAbs_pos.mpr hv) haB' hbB' hnateq
  simpa only [Int.natCast_natAbs] using congrArg (fun x : ℕ => (x : ℤ)) heq

/-- Step 5 of the collision argument. The only analytic input is the stated two-term
    conclusion for coefficients of magnitude at most 8. This lemma includes zero coordinates. -/
theorem collision_eq_of_two_magnitudes (n : ℕ) (hn : Odd n)
    (h₂ : ∀ A B U V : ℤ, A ≠ 0 → B ≠ 0 → |A| ≤ 8 → |B| ≤ 8 →
      U ≠ 0 → V ≠ 0 → A * U ^ n + B * V ^ n = 0 → |U| = |V|)
    (a b c d U V : ℤ) (hU : 0 < U) (hV : 0 < V) (hUV : U ≠ V)
    (ha : a = 0 ∨ |a| = U ∨ |a| = V)
    (hb : b = 0 ∨ |b| = U ∨ |b| = V)
    (hc : c = 0 ∨ |c| = U ∨ |c| = V)
    (hd : d = 0 ∨ |d| = U ∨ |d| = V)
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) : a = c ∧ b = d := by
  let A := signedAt U a - signedAt U c + 3 * (signedAt U b - signedAt U d)
  let B := signedAt V a - signedAt V c + 3 * (signedAt V b - signedAt V d)
  have he' : A * U ^ n + B * V ^ n = 0 := by
    dsimp [A, B]
    linear_combination he - odd_power_two_magnitudes n hn U V a hUV ha -
      3 * odd_power_two_magnitudes n hn U V b hUV hb +
      odd_power_two_magnitudes n hn U V c hUV hc +
      3 * odd_power_two_magnitudes n hn U V d hUV hd
  have hA : A = 0 := by
    by_contra hA
    have hB : B ≠ 0 := by
      intro hB
      rw [hB, zero_mul, add_zero] at he'
      exact (mul_ne_zero hA (pow_ne_zero n (ne_of_gt hU))) he'
    have hh := h₂ A B U V hA hB (signed_coefficient_bound U a b c d)
      (signed_coefficient_bound V a b c d) (ne_of_gt hU) (ne_of_gt hV) he'
    exact hUV (by simpa only [abs_of_pos hU, abs_of_pos hV] using hh)
  have hB : B = 0 := by
    rw [hA, zero_mul, zero_add] at he'
    exact (mul_eq_zero.mp he').resolve_right (pow_ne_zero n (ne_of_gt hV))
  have hAu : signedAt U a = signedAt U c ∧ signedAt U b = signedAt U d := by
    have h1 := signedAt_bounds U a
    have h2 := signedAt_bounds U c
    dsimp [A] at hA
    omega
  have hBv : signedAt V a = signedAt V c ∧ signedAt V b = signedAt V d := by
    have h1 := signedAt_bounds V a
    have h2 := signedAt_bounds V c
    dsimp [B] at hB
    omega
  have hp1 : Odd (1 : ℕ) := by decide
  constructor
  · have h1 := odd_power_two_magnitudes 1 hp1 U V a hUV ha
    have h2 := odd_power_two_magnitudes 1 hp1 U V c hUV hc
    rw [hAu.1, hBv.1] at h1
    simpa only [pow_one] using h1.trans h2.symm
  · have h1 := odd_power_two_magnitudes 1 hp1 U V b hUV hb
    have h2 := odd_power_two_magnitudes 1 hp1 U V d hUV hd
    rw [hAu.2, hBv.2] at h1
    simpa only [pow_one] using h1.trans h2.symm

/-- The binary conclusion for coefficients bounded by a power of two. -/
theorem two_term_abs_eq_of_coeff_le_pow (n C : ℕ) (hCn : C < n) (A B U V : ℤ)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : U ≠ 0) (hv : V ≠ 0)
    (haB : |A| ≤ (2 : ℤ) ^ C) (hbB : |B| ≤ (2 : ℤ) ^ C)
    (he : A * U ^ n + B * V ^ n = 0) : |U| = |V| := by
  have hpow : (2 : ℤ) ^ C < 2 ^ n := pow_lt_pow_right₀ (by norm_num) hCn
  exact two_term_abs_eq_of_coeff_lt_pow n A B U V ha hb hu hv
    (haB.trans_lt hpow) (hbB.trans_lt hpow) he

/-- Complement classes need no partition-by-partition case analysis: if the complement
    of every coefficient class has constant magnitude, there are at most two magnitudes. -/
theorem at_most_two_of_complement_const {ι α β : Type*} (e : ι → α) (m : ι → β)
    (he : ∃ i j, e i ≠ e j)
    (hc : ∀ t i j, e i ≠ t → e j ≠ t → m i = m j) :
    ∃ i j, ∀ k, m k = m i ∨ m k = m j := by
  obtain ⟨i, j, hij⟩ := he
  refine ⟨i, j, fun k => ?_⟩
  by_cases hk : e k = e i
  · exact Or.inl (hc (e j) k i (by simpa only [hk] using hij) hij)
  · exact Or.inr (hc (e i) k j hk hij.symm)

/-- Once a collision has at most two positive absolute magnitudes, coefficient 3
    and any exponent at least 4 force equality of the ordered inputs. -/
theorem collision_eq_of_two_magnitudes_unconditional (n : ℕ) (hn : Odd n) (hn4 : 4 ≤ n)
    (a b c d U V : ℤ) (hU : 0 < U) (hV : 0 < V) (hUV : U ≠ V)
    (ha : a = 0 ∨ |a| = U ∨ |a| = V)
    (hb : b = 0 ∨ |b| = U ∨ |b| = V)
    (hc : c = 0 ∨ |c| = U ∨ |c| = V)
    (hd : d = 0 ∨ |d| = U ∨ |d| = V)
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) : a = c ∧ b = d := by
  apply collision_eq_of_two_magnitudes n hn ?_ a b c d U V hU hV hUV ha hb hc hd he
  intro A B U V hA hB hAB hBB hU hV hrel
  apply two_term_abs_eq_of_coeff_le_pow n 3 (by omega) A B U V hA hB hU hV
  · simpa using hAB
  · simpa using hBB
  · exact hrel

/-- The small odd exponent in the problem is a genuine negative control. -/
theorem cubic_negative_control :
    ((-6 : ℤ), (-1 : ℤ)) ≠ ((-3 : ℤ), (-4 : ℤ)) ∧
    (-6 : ℤ)^3 + 3 * (-1 : ℤ)^3 = -219 ∧
    (-3 : ℤ)^3 + 3 * (-4 : ℤ)^3 = -219 := by norm_num

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace W11Power

section SparseRelations

variable (n C : ℕ) (hCn : C < n)
variable (h3 : ∀ A z : Fin 3 → ℤ,
  (∀ i, A i ≠ 0) → (∀ i, z i ≠ 0) → (∀ i, |A i| ≤ (2 : ℤ)^C) →
  (∑ i, A i * z i ^ n) = 0 → ∀ i j, |z i| = |z j|)

include hCn h3

/-- The nonzero coefficients in a three-slot relation tie their absolute bases;
    zero coefficients are discarded before applying the three-term hypothesis. -/
theorem sparse_ternary_abs (A z : Fin 3 → ℤ)
    (hz : ∀ i, z i ≠ 0) (hB : ∀ i, |A i| ≤ (2 : ℤ)^C)
    (he : (∑ i, A i * z i ^ n) = 0)
    (i j : Fin 3) (hi : A i ≠ 0) (hj : A j ≠ 0) : |z i| = |z j| := by
  classical
  by_cases hall : ∀ k, A k ≠ 0
  · exact h3 A z hall hz hB he i j
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  have hik : i ≠ k := by intro hik; exact hi (hik ▸ hk)
  have hjk : j ≠ k := by intro hjk; exact hj (hjk ▸ hk)
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
  have he' : (∑ l : Fin 2, A (k.succAbove l) * z (k.succAbove l) ^ n) = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hk, zero_mul, zero_add] at he
    exact he
  have hpair (h0 : A (k.succAbove 0) ≠ 0) (h1 : A (k.succAbove 1) ≠ 0) :
      |z (k.succAbove 0)| = |z (k.succAbove 1)| := by
    apply two_term_abs_eq_of_coeff_le_pow n C hCn
      (A (k.succAbove 0)) (A (k.succAbove 1))
      (z (k.succAbove 0)) (z (k.succAbove 1)) h0 h1
      (hz _) (hz _) (hB _) (hB _)
    simpa only [Fin.sum_univ_two] using he'
  fin_cases i' <;> fin_cases j'
  · rfl
  · exact hpair hi hj
  · exact (hpair hj hi).symm
  · rfl

/-- Omitting a zero coefficient turns a four-slot relation into the sparse
    three-slot lemma, without including zero terms in a product of units. -/
theorem sparse_four_abs (A z : Fin 4 → ℤ) (k : Fin 4) (hk : A k = 0)
    (hz : ∀ i, z i ≠ 0) (hB : ∀ i, |A i| ≤ (2 : ℤ)^C)
    (he : (∑ i, A i * z i ^ n) = 0)
    (i j : Fin 4) (hi : A i ≠ 0) (hj : A j ≠ 0) : |z i| = |z j| := by
  have hik : i ≠ k := by intro hik; exact hi (hik ▸ hk)
  have hjk : j ≠ k := by intro hjk; exact hj (hjk ▸ hk)
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
  have he' : (∑ l : Fin 3, A (k.succAbove l) * z (k.succAbove l) ^ n) = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hk, zero_mul, zero_add] at he
    exact he
  exact sparse_ternary_abs n C hCn h3 (fun l => A (k.succAbove l))
    (fun l => z (k.succAbove l)) (fun l => hz _) (fun l => hB _) he' i' j' hi hj

/-- A nonconstant bounded normal and the three-term conclusion suffice for at most
    two magnitudes. The proof uses overlapping complements directly. -/
theorem nonconstant_normal_two_magnitudes (e w z : Fin 4 → ℤ)
    (hw : ∀ i, w i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hB : ∀ k i, |(e i - e k) * w i| ≤ (2 : ℤ)^C)
    (hzero : (∑ i, w i * z i ^ n) = 0)
    (hnormal : (∑ i, e i * w i * z i ^ n) = 0)
    (hnonconstant : ∃ i j, e i ≠ e j) :
    ∃ i j : Fin 4, ∀ k, |z k| = |z i| ∨ |z k| = |z j| := by
  have hc (k i j : Fin 4) (hik : e i ≠ e k) (hjk : e j ≠ e k) : |z i| = |z j| := by
    let A : Fin 4 → ℤ := fun l => (e l - e k) * w l
    have hk : A k = 0 := by simp [A]
    have hrel : (∑ l, A l * z l ^ n) = 0 := by
      calc
        _ = (∑ l, e l * w l * z l ^ n) - e k * (∑ l, w l * z l ^ n) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro l _
          dsimp [A]
          ring
        _ = 0 := by rw [hnormal, hzero]; ring
    exact sparse_four_abs n C hCn h3 A z k hk hz (hB k) hrel i j
      (mul_ne_zero (sub_ne_zero.mpr hik) (hw i))
      (mul_ne_zero (sub_ne_zero.mpr hjk) (hw j))
  obtain ⟨i, j, hij⟩ := hnonconstant
  refine ⟨i, j, fun k => ?_⟩
  by_cases hk : e k = e i
  · exact Or.inl (hc j k i (by simpa only [hk] using hij) hij)
  · exact Or.inr (hc i k j hk hij.symm)

end SparseRelations
end W11Power
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace W11Power

/-- The two magnitudes may coincide; zero entries are allowed. -/
theorem collision_eq_of_at_most_two_magnitudes (n : ℕ) (hn : Odd n) (hn4 : 4 ≤ n)
    (a b c d U V : ℤ) (hU : 0 < U) (hV : 0 < V)
    (ha : a = 0 ∨ |a| = U ∨ |a| = V)
    (hb : b = 0 ∨ |b| = U ∨ |b| = V)
    (hc : c = 0 ∨ |c| = U ∨ |c| = V)
    (hd : d = 0 ∨ |d| = U ∨ |d| = V)
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) : a = c ∧ b = d := by
  by_cases hUV : U = V
  · subst V
    exact collision_eq_of_two_magnitudes_unconditional n hn hn4 a b c d U (U + 1)
      hU (by omega) (by omega) (by tauto) (by tauto) (by tauto) (by tauto) he
  · exact collision_eq_of_two_magnitudes_unconditional n hn hn4 a b c d U V
      hU hV hUV ha hb hc hd he

section Assembly

variable (n C : ℕ) (hCn : C < n)
variable (h3 : ∀ A z : Fin 3 → ℤ,
  (∀ i, A i ≠ 0) → (∀ i, z i ≠ 0) → (∀ i, |A i| ≤ (2 : ℤ)^C) →
  (∑ i, A i * z i ^ n) = 0 → ∀ i j, |z i| = |z j|)
include hCn h3

/-- With at least one zero base, remove zero terms and tie all surviving magnitudes.
    The replacement base 1 is attached only to coefficient 0. -/
theorem zero_base_relation_ties (w z : Fin 4 → ℤ)
    (hw : ∀ i, w i ≠ 0) (hB : ∀ i, |w i| ≤ (2 : ℤ)^C)
    (he : (∑ i, w i * z i ^ n) = 0)
    (k : Fin 4) (hk : z k = 0) (i j : Fin 4) (hi : z i ≠ 0) (hj : z j ≠ 0) :
    |z i| = |z j| := by
  classical
  let A : Fin 4 → ℤ := fun l => if z l = 0 then 0 else w l
  let Z : Fin 4 → ℤ := fun l => if z l = 0 then 1 else z l
  have hn0 : n ≠ 0 := by omega
  have hZ : ∀ l, Z l ≠ 0 := by
    intro l
    by_cases hl : z l = 0 <;> simp [Z, hl]
  have hA : ∀ l, |A l| ≤ (2 : ℤ)^C := by
    intro l
    by_cases hl : z l = 0
    · simp [A, hl]
    · simpa [A, hl] using hB l
  have hrel : (∑ l, A l * Z l ^ n) = 0 := by
    convert he using 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : z l = 0 <;> simp [A, Z, hl, hn0]
  have habs := sparse_four_abs n C hCn h3 A Z k (by simp [A, hk]) hZ hA hrel i j
    (by simpa [A, hi] using hw i) (by simpa [A, hj] using hw j)
  simpa [Z, hi, hj] using habs

/-- Pure algebraic assembly. The normal is needed only when all four bases survive
    and there are already two unequal magnitudes. -/
theorem relation_has_at_most_two_magnitudes (w z : Fin 4 → ℤ)
    (hw : ∀ i, w i ≠ 0) (hB : ∀ i, |w i| ≤ (2 : ℤ)^C)
    (he : (∑ i, w i * z i ^ n) = 0)
    (hnorm : (∀ i, z i ≠ 0) → (∃ i j, |z i| ≠ |z j|) →
      ∃ e : Fin 4 → ℤ, (∃ i j, e i ≠ e j) ∧
        (∑ i, e i * w i * z i ^ n) = 0 ∧
        (∀ k i, |(e i - e k) * w i| ≤ (2 : ℤ)^C)) :
    ∃ U V : ℤ, 0 < U ∧ 0 < V ∧ ∀ i, z i = 0 ∨ |z i| = U ∨ |z i| = V := by
  classical
  by_cases hallzero : ∀ i, z i = 0
  · exact ⟨1, 1, by norm_num, by norm_num, fun i => Or.inl (hallzero i)⟩
  push Not at hallzero
  obtain ⟨i, hi⟩ := hallzero
  by_cases hnonzero : ∀ j, z j ≠ 0
  · by_cases hequal : ∀ j, |z j| = |z i|
    · exact ⟨|z i|, |z i|, abs_pos.mpr hi, abs_pos.mpr hi,
        fun j => Or.inr (Or.inl (hequal j))⟩
    · have hdiffer : ∃ i j, |z i| ≠ |z j| := by
        push Not at hequal
        obtain ⟨j, hj⟩ := hequal
        exact ⟨j, i, hj⟩
      obtain ⟨e, henc, hen, heB⟩ := hnorm hnonzero hdiffer
      obtain ⟨p, q, hpq⟩ := nonconstant_normal_two_magnitudes n C hCn h3
        e w z hw hnonzero heB he hen henc
      exact ⟨|z p|, |z q|, abs_pos.mpr (hnonzero p), abs_pos.mpr (hnonzero q),
        fun j => Or.inr (hpq j)⟩
  · push Not at hnonzero
    obtain ⟨k, hk⟩ := hnonzero
    refine ⟨|z i|, |z i|, abs_pos.mpr hi, abs_pos.mpr hi, fun j => ?_⟩
    by_cases hj : z j = 0
    · exact Or.inl hj
    · exact Or.inr (Or.inl (zero_base_relation_ties n C hCn h3 w z hw hB he k hk j i hj hi))

/-- The complete ordered-pair algebraic reduction. The two analytic assumptions are discharged below from
    EffectiveSubspace.Statement. -/
theorem integer_injective_of_ternary_and_normal (hn : Odd n) (hn4 : 4 ≤ n)
    (hC : 2 ≤ C)
    (hnorm : ∀ z : Fin 4 → ℤ, (∀ i, z i ≠ 0) →
      z 0 ^ n + 3 * z 1 ^ n - z 2 ^ n - 3 * z 3 ^ n = 0 →
      (∃ i j, |z i| ≠ |z j|) →
      ∃ e : Fin 4 → ℤ, (∃ i j, e i ≠ e j) ∧
        e 0 * z 0 ^ n + 3 * e 1 * z 1 ^ n - e 2 * z 2 ^ n -
          3 * e 3 * z 3 ^ n = 0 ∧
        (∀ k i, |(e i - e k) * (![1, 3, -1, -3] : Fin 4 → ℤ) i| ≤ (2 : ℤ)^C)) :
    Function.Injective (fun p : ℤ × ℤ => p.1 ^ n + 3 * p.2 ^ n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  change a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n at he
  let w : Fin 4 → ℤ := ![1, 3, -1, -3]
  let z : Fin 4 → ℤ := ![a, b, c, d]
  have hw : ∀ i, w i ≠ 0 := by intro i; fin_cases i <;> norm_num [w]
  have hpow : (4 : ℤ) ≤ 2 ^ C := by
    calc
      4 = (2 : ℤ)^2 := by norm_num
      _ ≤ 2 ^ C := pow_le_pow_right₀ (by norm_num) hC
  have hB : ∀ i, |w i| ≤ (2 : ℤ)^C := by
    intro i
    fin_cases i <;> norm_num [w] <;> omega
  have hrel : (∑ i, w i * z i ^ n) = 0 := by
    rw [Fin.sum_univ_four]
    change 1 * a ^ n + 3 * b ^ n + (-1) * c ^ n + (-3) * d ^ n = 0
    linear_combination he
  have hnormal : (∀ i, z i ≠ 0) → (∃ i j, |z i| ≠ |z j|) →
      ∃ e : Fin 4 → ℤ, (∃ i j, e i ≠ e j) ∧
        (∑ i, e i * w i * z i ^ n) = 0 ∧
        (∀ k i, |(e i - e k) * w i| ≤ (2 : ℤ)^C) := by
    intro hz hdif
    obtain ⟨e, henc, hen, heB⟩ := hnorm z hz (by dsimp [z]; linear_combination he) hdif
    refine ⟨e, henc, ?_, heB⟩
    rw [Fin.sum_univ_four]
    change e 0 * 1 * z 0 ^ n + e 1 * 3 * z 1 ^ n + e 2 * (-1) * z 2 ^ n +
      e 3 * (-3) * z 3 ^ n = 0
    linear_combination hen
  obtain ⟨U, V, hU, hV, hs⟩ := relation_has_at_most_two_magnitudes n C hCn h3
    w z hw hB hrel hnormal
  have hresult := collision_eq_of_at_most_two_magnitudes n hn hn4 a b c d U V hU hV
    (hs 0) (hs 1) (hs 2) (hs 3) he
  exact Prod.ext hresult.1 hresult.2

end Assembly
end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace W11Power

/-- Appending zero to a nonzero integral normal gives a nonconstant four-term normal.
    The factor 6 includes a difference of two bounded entries and the weight 3. -/
theorem int_normal_to_full_coefficients (n C : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hbudget : 6 * H ≤ (2 : ℝ)^C) (a b c d : ℤ)
    (y : Fin 3 → ℤ) (hy : y ≠ 0) (hY : ∀ i, |(y i : ℝ)| ≤ H)
    (hperp : y 0 * a ^ n + 3 * y 1 * b ^ n - y 2 * c ^ n = 0) :
    ∃ e : Fin 4 → ℤ, (∃ i j, e i ≠ e j) ∧
      e 0 * a ^ n + 3 * e 1 * b ^ n - e 2 * c ^ n - 3 * e 3 * d ^ n = 0 ∧
      (∀ k i, |(e i - e k) * (![1, 3, -1, -3] : Fin 4 → ℤ) i| ≤ (2 : ℤ)^C) := by
  let e : Fin 4 → ℤ := ![y 0, y 1, y 2, 0]
  have hnonzero : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  have henc : ∃ i j, e i ≠ e j := by
    obtain ⟨i, hi⟩ := hnonzero
    fin_cases i
    · exact ⟨0, 3, hi⟩
    · exact ⟨1, 3, hi⟩
    · exact ⟨2, 3, hi⟩
  have hE : ∀ i : Fin 4, |(e i : ℝ)| ≤ H := by
    intro i
    fin_cases i
    · exact hY 0
    · exact hY 1
    · exact hY 2
    · simpa [e] using hH
  have hW : ∀ i : Fin 4, |((![1, 3, -1, -3] : Fin 4 → ℤ) i : ℝ)| ≤ 3 := by
    intro i
    fin_cases i <;> norm_num
  refine ⟨e, henc, ?_, ?_⟩
  · change y 0 * a ^ n + 3 * y 1 * b ^ n - y 2 * c ^ n - 3 * 0 * d ^ n = 0
    simpa using hperp
  · intro k i
    have hdiff : |(e i : ℝ) - (e k : ℝ)| ≤ H + H := by
      calc
        _ ≤ |(e i : ℝ)| + |(e k : ℝ)| := by
          simpa using abs_sub_le (e i : ℝ) 0 (e k : ℝ)
        _ ≤ H + H := add_le_add (hE i) (hE k)
    have hbound : |(((e i - e k) * (![1, 3, -1, -3] : Fin 4 → ℤ) i : ℤ) : ℝ)| ≤
        (2 : ℝ)^C := by
      calc
        _ = |(e i : ℝ) - (e k : ℝ)| *
            |((![1, 3, -1, -3] : Fin 4 → ℤ) i : ℝ)| := by
          push_cast
          rw [abs_mul]
        _ ≤ (H + H) * 3 := mul_le_mul hdiff (hW i) (abs_nonneg _) (by linarith)
        _ ≤ (2 : ℝ)^C := by nlinarith [hbudget]
    exact_mod_cast hbound

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace NumberField Matrix
attribute [local irreducible] EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound

theorem primitive_quaternary_integer_normal (h : EffectiveSubspace.Statement)
    (n : ℕ) (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n)
    (z : Fin 4 → ℤ) (hz : Finset.univ.gcd z = 1) (hz0 : ∀ i, z i ≠ 0)
    (he : z 0 ^ n + 3 * z 1 ^ n - z 2 ^ n - 3 * z 3 ^ n = 0)
    (hdif : ∃ i j, |z i| ≠ |z j|) :
    ∃ y : Fin 3 → ℤ, y ≠ 0 ∧
      y 0 * z 0 ^ n + 3 * y 1 * z 1 ^ n - y 2 * z 2 ^ n = 0 ∧
      ∀ i, |(y i : ℝ)| ≤ Real.exp 1024 := by
  classical
  let A : Fin 4 → ℤ := ![1, 3, -1, -3]
  let u : Fin 4 → ℚ := fun i => ((A i * z i ^ n : ℤ) : ℚ)
  let M : ℕ := (⨆ i, |z i|).toNat
  have hm0 : 0 ≤ ⨆ i, |z i| :=
    (abs_nonneg (z 0)).trans (Finite.le_ciSup (fun i => |z i|) 0)
  have hMcast : (M : ℤ) = ⨆ i, |z i| := Int.toNat_of_nonneg hm0
  have hzM (i : Fin 4) : |z i| ≤ (M : ℤ) := by
    rw [hMcast]
    exact Finite.le_ciSup (fun i => |z i|) i
  have hM2 : 2 ≤ M := by
    by_contra hM2
    have hM1 : (M : ℤ) ≤ 1 := by exact_mod_cast (show M ≤ 1 by omega)
    have habs (i : Fin 4) : |z i| = 1 := by
      have hip : 0 < |z i| := abs_pos.mpr (hz0 i)
      have hiM := hzM i
      omega
    obtain ⟨i, j, hij⟩ := hdif
    exact hij ((habs i).trans (habs j).symm)
  have hA (i : Fin 4) : A i ≠ 0 := by fin_cases i <;> norm_num [A]
  have hAD (i : Fin 4) : A i ∣ (3 : ℤ) := by fin_cases i <;> norm_num [A]
  have hu (i : Fin 4) : u i ≠ 0 := by
    dsimp [u]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (hA i) (pow_ne_zero n (hz0 i)))
  have hsum : ∑ i, u i = 0 := by
    have heZ : ∑ i, A i * z i ^ n = 0 := by
      rw [Fin.sum_univ_four]
      change 1 * z 0 ^ n + 3 * z 1 ^ n + (-1) * z 2 ^ n + (-3) * z 3 ^ n = 0
      linear_combination he
    change (∑ i, ((A i * z i ^ n : ℤ) : ℚ)) = 0
    exact_mod_cast heZ
  have hx : (fun i : Fin 3 => u i.castSucc) ≠ 0 := Function.ne_iff.mpr ⟨0, hu 0⟩
  obtain ⟨T, hT, hbT⟩ := exists_four_base_support M z hz0 hzM
  have hTu : ∀ v : FinitePlace ℚ, v ∉ T → ∀ i, v (u i) = 1 := by
    intro v hv i
    obtain ⟨hv3, hvz⟩ := hT v hv
    simp only [u, Int.cast_mul, Int.cast_pow, map_mul, map_pow, hvz i, one_pow, mul_one]
    fin_cases i <;> simp [A, hv3]
  have hlower := weighted_affineHeight_lower A z hz hA n 3 (by norm_num) hAD
  have hMreal : (↑(⨆ i, |z i|) : ℝ) = (M : ℝ) := by exact_mod_cast hMcast.symm
  rw [hMreal] at hlower
  have hdrop := affineHeight_zero_sum_le u hsum hx
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    calc
      Real.log 9 = Real.log ((3 : ℝ) ^ 2) := by norm_num
      _ = 2 * Real.log 3 := by rw [Real.log_pow]; norm_num
  have hlower' : (n : ℝ) * Real.log M - Real.log 9 ≤
      affineHeight (fun i : Fin 3 => u i.castSucc) := by
    change (n : ℝ) * Real.log M - Real.log 3 ≤ affineHeight u at hlower
    norm_num only [Nat.cast_ofNat] at hdrop
    linarith
  have ht : (singleBound 3 4 1 0 : ℝ) *
      (1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) <
        affineHeight (fun i : Fin 3 => u i.castSucc) := by
    calc
      _ ≤ (singleBound 3 4 1 0 : ℝ) * (1 + Real.log 3 + 4 * Real.log M) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ < (n : ℝ) * Real.log M - Real.log 9 :=
        four_term_numeric_threshold hn (half_le_log_nat hM2)
      _ ≤ _ := hlower'
  obtain ⟨y, hy, hperp, hbound⟩ := quaternary_small_normal h u hu hsum T hTu ht
  obtain ⟨Y, hY, _, hYperp, hYbound⟩ := small_normal_integer_rep _ y hy hperp hbound
  refine ⟨Y, hY, ?_, hYbound⟩
  have hYperpZ : ∑ i : Fin 3, Y i * (A i.castSucc * z i.castSucc ^ n) = 0 := by
    change (∑ i : Fin 3, (Y i : ℚ) * ((A i.castSucc * z i.castSucc ^ n : ℤ) : ℚ)) = 0 at hYperp
    exact_mod_cast hYperp
  rw [Fin.sum_univ_three] at hYperpZ
  norm_num [A] at hYperpZ
  linear_combination hYperpZ

end W11Power

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace NumberField Matrix
attribute [local irreducible] EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound

theorem quaternary_bounded_normal (hsub : EffectiveSubspace.Statement)
    (n : ℕ) (hn : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n)
    (z : Fin 4 → ℤ) (hz : ∀ i, z i ≠ 0)
    (he : z 0 ^ n + 3 * z 1 ^ n - z 2 ^ n - 3 * z 3 ^ n = 0)
    (hdif : ∃ i j, |z i| ≠ |z j|) :
    ∃ e : Fin 4 → ℤ, (∃ i j, e i ≠ e j) ∧
      e 0 * z 0 ^ n + 3 * e 1 * z 1 ^ n - e 2 * z 2 ^ n -
        3 * e 3 * z 3 ^ n = 0 ∧
      (∀ k i, |(e i - e k) * (![1, 3, -1, -3] : Fin 4 → ℤ) i| ≤ (2 : ℤ)^3000) := by
  let A : Fin 4 → ℤ := ![1, 3, -1, -3]
  have hsum : (∑ i, A i * z i ^ n) = 0 := by
    rw [Fin.sum_univ_four]
    dsimp [A]
    linear_combination he
  obtain ⟨g, w, _, hwprim, hw, hwn, hwsum⟩ := normalize_weighted_relation A z n hz hsum
  have hew : w 0 ^ n + 3 * w 1 ^ n - w 2 ^ n - 3 * w 3 ^ n = 0 := by
    rw [Fin.sum_univ_four] at hwsum
    dsimp [A] at hwsum
    linear_combination hwsum
  have hdifw : ∃ i j, |w i| ≠ |w j| := by
    obtain ⟨i, j, hij⟩ := hdif
    refine ⟨i, j, fun h => hij ?_⟩
    rw [hw i, hw j, abs_mul, abs_mul, h]
  obtain ⟨y, hy, hperp, hY⟩ :=
    primitive_quaternary_integer_normal hsub n hn w hwprim hwn hew hdifw
  obtain ⟨e, henc, hnormal, heB⟩ := int_normal_to_full_coefficients n 3000 (Real.exp 1024)
    (Real.exp_pos _).le (normal_budget 1024 le_rfl).le
    (w 0) (w 1) (w 2) (w 3) y hy hY hperp
  refine ⟨e, henc, ?_, heB⟩
  simp_rw [hw, mul_pow]
  linear_combination g ^ n * hnormal

theorem integer_injective_from_subspace (hsub : EffectiveSubspace.Statement)
    (n : ℕ) (hn : Odd n) (ht : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) :
    Function.Injective (fun p : ℤ × ℤ => p.1 ^ n + 3 * p.2 ^ n) := by
  exact integer_injective_of_ternary_and_normal n 3000 (tower_gt_three_thousand ht)
    (variable_coefficient_three_term hsub n ht) hn (tower_four_le ht) (by decide)
    (quaternary_bounded_normal hsub n ht)

theorem integer_to_rational (n : ℕ)
    (h : Function.Injective (fun p : ℤ × ℤ => p.1 ^ n + 3 * p.2 ^ n)) :
    Function.Injective (fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change a^n + 3*b^n = c^n + 3*d^n at he
  let v : Fin 4 → ℚ := ![a,b,c,d]
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) v
  have hmul (i : Fin 4) : ∃ z : ℤ, (z : ℚ) = (m.1 : ℚ) * v i := by
    simpa [IsLocalization.IsInteger, zsmul_eq_mul] using hm i
  obtain ⟨A,hA⟩ := hmul 0
  obtain ⟨B,hB⟩ := hmul 1
  obtain ⟨C,hC⟩ := hmul 2
  obtain ⟨D,hD⟩ := hmul 3
  change (A : ℚ) = (m.1 : ℚ)*a at hA
  change (B : ℚ) = (m.1 : ℚ)*b at hB
  change (C : ℚ) = (m.1 : ℚ)*c at hC
  change (D : ℚ) = (m.1 : ℚ)*d at hD
  have he' : (A : ℚ)^n + 3*(B : ℚ)^n = (C : ℚ)^n + 3*(D : ℚ)^n := by
    rw [hA, hB, hC, hD, mul_pow, mul_pow, mul_pow, mul_pow]
    linear_combination (m.1 : ℚ)^n * he
  have hi : (A,B) = (C,D) := h (by exact_mod_cast he')
  have hnz : (m.1 : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
  apply Prod.ext
  · apply mul_left_cancel₀ hnz
    simpa only [← hA, ← hC] using congrArg (fun p : ℤ × ℤ => (p.1 : ℚ)) hi
  · apply mul_left_cancel₀ hnz
    simpa only [← hB, ← hD] using congrArg (fun p : ℤ × ℤ => (p.2 : ℚ)) hi

theorem subspace_to_power :
    EffectiveSubspace.Statement → FueterPolyaExplicit.Statement := by
  intro h n hn ht
  exact integer_to_rational n (integer_injective_from_subspace h n hn ht)

end W11Power

#print axioms W11Power.budget_exponents
#print axioms W11Power.singleBound_three_eq
#print axioms W11Power.singleBound_two_eq
#print axioms W11Power.ternary_exponent_lt
#print axioms W11Power.singleBound_lt_of_exponent_lt
#print axioms W11Power.singleBound_two_lt_three
#print axioms W11Power.singleBound_pos
#print axioms W11Power.tower_three_eq
#print axioms W11Power.exponent_gap
#print axioms W11Power.large_exponent_lt
#print axioms W11Power.scaled_two_pow_lt_tower
#print axioms W11Power.tower_budget_at_three
#print axioms W11Power.tower_budget
#print axioms W11Power.tower_budget_real
#print axioms W11Power.ternary_numeric_budget
#print axioms W11Power.four_term_numeric_threshold
#print axioms W11Power.tower_gt_three_thousand
#print axioms W11Power.tower_four_le
#print axioms W11Power.half_le_log_two
#print axioms W11Power.half_le_log_nat
#print axioms W11Power.normal_budget
#print axioms W11Power.normal_difference_budget
#print axioms W11Power.finitePlace_int_le_one
#print axioms W11Power.finitePlace_norm_mul_le_one
#print axioms W11Power.finitePlace_log_norm_le
#print axioms W11Power.exists_integral_support
#print axioms W11Power.exists_integral_collection_support
#print axioms W11Power.exists_weighted_power_support
#print axioms W11Power.exists_weighted_power_support_bounded
#print axioms W11Power.coefficient_log_bound
#print axioms W11Power.exists_weighted_power_support_exp_bound
#print axioms W11Power.exists_four_base_support
#print axioms W11Power.relativeLogHeight_eq_mulHeight
#print axioms W11Power.affineHeight_eq_logHeight
#print axioms W11Power.relativeLogHeight_pos
#print axioms W11Power.affineHeight_projective
#print axioms W11Power.primitive_affineHeight
#print axioms W11Power.primitive_relativeLogHeight
#print axioms W11Power.formHeight_zero_of_signed_unit_entries
#print axioms W11Power.listHeight_zero_of_signed_unit_entries
#print axioms W11Power.place_sup_pos
#print axioms W11Power.local_omission_product
#print axioms W11Power.finprod_eq_prod_off
#print axioms W11Power.truncated_product_formula
#print axioms W11Power.perpendicular_affineHeight_eq
#print axioms W11Power.integral_relativeLogHeight
#print axioms W11Power.primitive_power_gcd
#print axioms W11Power.weighted_gcd_dvd_common_multiple
#print axioms W11Power.weighted_gcd_dvd_coefficient_product
#print axioms W11Power.zero_sum_last
#print axioms W11Power.finiteNorm_zero_sum
#print axioms W11Power.infiniteNorm_zero_sum_le
#print axioms W11Power.relativeLogHeight_zero_sum_le
#print axioms W11Power.affineHeight_zero_sum_le
#print axioms W11Power.weighted_relativeLogHeight_lower
#print axioms W11Power.weighted_affineHeight_lower
#print axioms W11Power.omitted_product
#print axioms W11Power.finite_product_formula
#print axioms W11Power.finiteNorm_outside
#print axioms W11Power.height_finite_support
#print axioms W11Power.selected_product_identity
#print axioms W11Power.selected_product_bound
#print axioms W11Power.rows₃
#print axioms W11Power.rows₂
#print axioms W11Power.omit_three
#print axioms W11Power.omit_two
#print axioms W11Power.frames₃
#print axioms W11Power.frames₂
#print axioms W11Power.rows₂_listHeight
#print axioms W11Power.rows₃_listHeight
#print axioms W11Power.rows₂_eval
#print axioms W11Power.rows₃_eval
#print axioms W11Power.exists_maximal_selectors
#print axioms W11Power.ternary_height_bound
#print axioms W11Power.quaternary_small_normal
#print axioms W11Power.exists_primitive_integer_rep
#print axioms W11Power.small_height_integer_rep
#print axioms W11Power.small_normal_integer_rep
#print axioms W11Power.normalize_weighted_relation
#print axioms W11Power.ternary_height_absorption
#print axioms W11Power.primitive_ternary_abs_eq
#print axioms W11Power.variable_coefficient_three_term
#print axioms W11Power.signedAt
#print axioms W11Power.odd_power_two_magnitudes
#print axioms W11Power.signed_coefficient_bound
#print axioms W11Power.signed_balance_recovers_pair
#print axioms W11Power.two_term_nat_eq_of_coeff_lt_pow
#print axioms W11Power.two_term_abs_eq_of_coeff_lt_pow
#print axioms W11Power.collision_eq_of_two_magnitudes
#print axioms W11Power.two_term_abs_eq_of_coeff_le_pow
#print axioms W11Power.at_most_two_of_complement_const
#print axioms W11Power.collision_eq_of_two_magnitudes_unconditional
#print axioms W11Power.cubic_negative_control
#print axioms W11Power.sparse_ternary_abs
#print axioms W11Power.sparse_four_abs
#print axioms W11Power.nonconstant_normal_two_magnitudes
#print axioms W11Power.collision_eq_of_at_most_two_magnitudes
#print axioms W11Power.zero_base_relation_ties
#print axioms W11Power.relation_has_at_most_two_magnitudes
#print axioms W11Power.integer_injective_of_ternary_and_normal
#print axioms W11Power.int_normal_to_full_coefficients
#print axioms W11Power.primitive_quaternary_integer_normal
#print axioms W11Power.quaternary_bounded_normal
#print axioms W11Power.integer_injective_from_subspace
#print axioms W11Power.integer_to_rational
#print axioms W11Power.subspace_to_power
