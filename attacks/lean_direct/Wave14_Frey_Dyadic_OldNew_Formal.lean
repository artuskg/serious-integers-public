import Mathlib

namespace Wave14

theorem frey_odd_part_lower_bound (q a b N m_f A : ℕ) (C : ℝ)
    (_hC : 0 < C) (hq : 5 ≤ q) (hN0 : 2 ≤ N)
    (hm : m_f = 2 ^ a * b) (ha : a ≤ 2 * q + A)
    (hlower : C * N * (4 : ℝ)^q / (q * Real.log (2 * N)) ≤ m_f)
    (_hN : 6 * (2 * q + 1)^2 ≤ N) :
    C * N / ((2 : ℝ)^A * q * Real.log (2 * N)) ≤ b := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hN0
  have hl : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hp : (2 : ℝ)^a ≤ 2^(2*q+A) := by
    gcongr
    norm_num
  rw [pow_add, pow_mul] at hp
  norm_num at hp
  have hu : (m_f : ℝ) ≤ (4 : ℝ)^q * 2^A * b := by
    rw [hm]
    push_cast
    exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg b)
  have hh := (div_le_iff₀ (mul_pos hq' hl)).mp (hlower.trans hu)
  apply (div_le_iff₀ (mul_pos (mul_pos (by positivity) hq') hl)).2
  have hf : 0 < (4 : ℝ)^q := by positivity
  apply le_of_mul_le_mul_left _ hf
  convert hh using 1 <;> ring

theorem frey_log_bounds : 1 < Real.log (1452 : ℝ) ∧ Real.log (1452 : ℝ) ≤ 1451 := by
  constructor
  · rw [← Real.log_exp 1]
    apply Real.log_lt_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_d9]
  · linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1452 by norm_num)]

theorem frey_dichotomy_exists_nontrivial_satisfier :
    ∃ q a b N m A : ℕ, ∃ C : ℝ,
      q = 5 ∧ a = 10 ∧ b = 1000 ∧ N = 726 ∧ A = 0 ∧ C = 1 ∧
      0 < C ∧ 5 ≤ q ∧ 2 ≤ N ∧ m = 2^a*b ∧ a ≤ 2*q+A ∧
      C*N*(4:ℝ)^q/(q*Real.log (2*N)) ≤ m ∧ 6*(2*q+1)^2 ≤ N := by
  refine ⟨5,10,1000,726,1024000,0,1, ?_⟩
  norm_num
  apply (div_le_iff₀ (by positivity : 0 < 5 * Real.log (1452 : ℝ))).2
  nlinarith [frey_log_bounds.1]

theorem frey_dichotomy_counterexample_without_dyadic_cap :
    ∃ a m : ℕ, a = 110 ∧ m = 2^a * 1 ∧
      (726 : ℝ)*4^5/(5*Real.log 1452) ≤ m ∧
      ¬ ((726 : ℝ)/(5*Real.log 1452) ≤ 1) := by
  -- The requested numerical counterexample needs a sharper logarithm bound.
  refine ⟨110,2^110,rfl,by simp, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 5 * Real.log (1452 : ℝ))).2
    norm_num
    nlinarith [frey_log_bounds.1]
  · have h : Real.log (1452 : ℝ) < 100 := by
      rw [← Real.log_exp 100]
      apply Real.log_lt_log (by norm_num)
      have he := Real.add_one_le_exp (50 : ℝ)
      rw [show (100 : ℝ) = 50 + 50 by norm_num, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp 50 - 51)]
    intro hh
    have := (div_le_iff₀ (by positivity : 0 < 5 * Real.log (1452 : ℝ))).mp hh
    linarith

def smithMap (d e : ℕ) : (ℤ × ℤ) →+ ZMod d × ZMod e where
  toFun x := (x.1, x.2)
  map_zero' := by simp
  map_add' x y := by simp

def lattice (d e : ℕ) : AddSubgroup (ℤ × ℤ) := (smithMap d e).ker

theorem smithMap_surjective (d e : ℕ) : Function.Surjective (smithMap d e) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective y
  exact ⟨(a,b), Prod.ext ha hb⟩

noncomputable def old_quotient_equiv (d e : ℕ) :
    (ℤ × ℤ) ⧸ lattice d e ≃+ ZMod d × ZMod e :=
  QuotientAddGroup.quotientKerEquivOfSurjective (smithMap d e) (smithMap_surjective d e)

theorem old_quotient_card (d e : ℕ) [NeZero d] [NeZero e] :
    Nat.card ((ℤ × ℤ) ⧸ lattice d e) = d*e := by
  rw [Nat.card_congr (old_quotient_equiv d e).toEquiv, Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

theorem oldNew_product (m d e : ℕ) (hd : d ∣ e) (he : e ∣ m) :
    (d*e)*((m/e)*(m/d)) = m^2 := by
  have h1 := Nat.div_mul_cancel (dvd_trans hd he)
  have h2 := Nat.div_mul_cancel he
  calc
    _ = (m/d*d)*(m/e*e) := by ring
    _ = _ := by rw [h1,h2]; ring

theorem oldNew_smith_frey_fixtures :
    128/64 = 2 ∧ 128/32 = 4 ∧ 32*64*2*4 = 128^2 ∧
    368640/640 = 576 ∧ 368640/160 = 2304 ∧
    160*640*576*2304 = 368640^2 := by decide

theorem oldNew_exists_nontrivial_satisfier :
    ∃ m d e : ℕ, 1 < d ∧ d < e ∧ e < m ∧ d ∣ e ∧ e ∣ m := by
  exact ⟨128,32,64,by decide⟩

theorem oldNew_counterexample_without_divisibility :
    ∃ m d e : ℕ, 0 < m ∧ 0 < d ∧ 0 < e ∧ d ∣ e ∧ ¬ e ∣ m ∧
      (d*e)*((m/e)*(m/d)) ≠ m^2 := by
  exact ⟨12,2,8,by decide⟩

theorem marked_det_dyadic_charge (D E h v w C gap : ℝ)
    (hc : D+E ≥ h+(v-w)*Real.log 2-C-gap)
    (hr : gap < -Real.log 2) :
    D+E > h+(1+v-w)*Real.log 2-C := by
  linarith

theorem marked_det_exists_nontrivial_satisfier :
    ∃ D E h v w C gap : ℝ, D ≠ 0 ∧ E ≠ 0 ∧
      D+E ≥ h+(v-w)*Real.log 2-C-gap ∧ gap < -Real.log 2 := by
  have hl : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * Real.log 2,Real.log 2,1,2,1,1,-(Real.log 2)-Real.log 2, ?_⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem marked_det_counterexample_without_rad_gap :
    ∃ D E h v w C gap : ℝ,
      D+E ≥ h+(v-w)*Real.log 2-C-gap ∧
      ¬ (D+E > h+(1+v-w)*Real.log 2-C) := by
  refine ⟨1,1,3,1,1,1,0, ?_⟩
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  constructor
  · norm_num
  · linarith

def detTau {R : Type*} [CommRing R] (r : R) : R := 6*(r^2-r+1)^2

theorem quartic_equal_depth_detector : detTau (2:ℤ) = 54 ∧ detTau (3:ℤ) = 294 := by
  norm_num [detTau]

theorem quartic_real_lower_bound (r : ℝ) : (27:ℝ)/8 ≤ detTau r := by
  have h : 3/4 ≤ r^2-r+1 := by nlinarith [sq_nonneg (r-1/2)]
  have hs := mul_le_mul h h (by norm_num) (by linarith)
  unfold detTau
  nlinarith

theorem quartic_exists_nontrivial_satisfier : ∃ r : ℝ, r ≠ 0 ∧ detTau r = 54 := by
  exact ⟨2,by norm_num,by norm_num [detTau]⟩

theorem quartic_counterexample_without_order :
    detTau (3:ZMod 7) = 0 ∧ detTau (5:ZMod 7) = 0 := by decide

#print axioms frey_odd_part_lower_bound
#print axioms frey_log_bounds
#print axioms frey_dichotomy_exists_nontrivial_satisfier
#print axioms frey_dichotomy_counterexample_without_dyadic_cap
#print axioms smithMap_surjective
#print axioms old_quotient_equiv
#print axioms old_quotient_card
#print axioms oldNew_product
#print axioms oldNew_smith_frey_fixtures
#print axioms oldNew_exists_nontrivial_satisfier
#print axioms oldNew_counterexample_without_divisibility
#print axioms marked_det_dyadic_charge
#print axioms marked_det_exists_nontrivial_satisfier
#print axioms marked_det_counterexample_without_rad_gap
#print axioms quartic_equal_depth_detector
#print axioms quartic_real_lower_bound
#print axioms quartic_exists_nontrivial_satisfier
#print axioms quartic_counterexample_without_order

end Wave14
