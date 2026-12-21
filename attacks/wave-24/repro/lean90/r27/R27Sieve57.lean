import R27

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

noncomputable section
namespace R27Sieve57
open Finset Real
open scoped Classical

/-- A Dirichlet character on odd arguments, with the even arguments suppressed. -/
def chi (d : ℤ) (n : ℕ) : ℝ := if Odd n then jacobiSym d n else 0
def period (d : ℤ) : ℕ := 4*d.natAbs
def inert (d : ℤ) : Set ℕ := {p | Nat.Prime p ∧ Odd p ∧ jacobiSym d p = -1}
def Witness (d : ℤ) : Prop := d ≠ 0 ∧ ∃ b : ℕ, Odd b ∧ jacobiSym d b = -1

lemma chi_mul (d : ℤ) (a b : ℕ) : chi d (a*b) = chi d a * chi d b := by
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · have ha' : a ≠ 0 := by rintro rfl; simp at ha
      have hb' : b ≠ 0 := by rintro rfl; simp at hb
      simp [chi, ha, hb, jacobiSym.mul_right' d ha' hb']
    · simp [chi, Nat.odd_mul, hb]
  · simp [chi, Nat.odd_mul, ha]

lemma chi_mod (d : ℤ) (n : ℕ) : chi d (n % period d) = chi d n := by
  have h : Odd (n % period d) ↔ Odd n := by
    rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod_of_dvd n
      (show 2 ∣ period d from dvd_mul_of_dvd_left (by decide) _)]
  unfold chi
  simp only [h]
  split
  · rename_i hn
    exact congrArg Int.cast (jacobiSym.mod_right d hn).symm
  · rfl

lemma chi_trichotomy (d : ℤ) (n : ℕ) :
    chi d n = 0 ∨ chi d n = 1 ∨ chi d n = -1 := by
  unfold chi
  split
  · rcases jacobiSym.trichotomy d n with h|h|h <;> simp [h]
  · simp

lemma witness_unit {d : ℤ} {b : ℕ} (hb : Odd b) (h : jacobiSym d b = -1) :
    (period d).Coprime b := by
  let _ : NeZero b := ⟨by rintro rfl; simp at hb⟩
  have hg := not_not.mp (mt (jacobiSym.eq_zero_iff_not_coprime (a := d) (b := b)).mpr
    (by simp [h]))
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hg
  exact ((Nat.coprime_two_left.mpr hb).pow_left 2).mul_left hg

lemma zero_block {d : ℤ} (w : Witness d) :
    ∑ n ∈ range (period d), chi d n = 0 := by
  obtain ⟨hd,b,hb,h⟩ := w
  have hq : 0 < period d := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd)
  let g := fun n => b*n % period d
  have hi : Set.InjOn g ↑(range (period d)) := by
    intro i hi j hj he
    exact (Nat.ModEq.cancel_left_of_coprime (witness_unit hb h) he).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hs : (range (period d)).image g = range (period d) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => mem_range.mpr
      (Nat.mod_lt _ hq))) ?_
    rw [card_image_of_injOn hi]
  have he := sum_image (f := chi d) hi
  rw [hs] at he
  have hv : chi d b = -1 := by simp [chi, hb, h]
  simp only [g, chi_mod, chi_mul, hv, neg_one_mul, sum_neg_distrib] at he
  linarith

lemma prefix_bound {d : ℤ} (w : Witness d) (n : ℕ) :
    ∑ i ∈ range n, chi d i ≤ (period d : ℝ) := by
  have hp : 0 < period d := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr w.1)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < period d
    · calc
        _ ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum fun i _ => by
          rcases chi_trichotomy d i with h|h|h <;> linarith
        _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hn.le
    have hper (i : ℕ) : chi d (period d+i) = chi d i := by
      rw [← chi_mod d (period d+i), Nat.add_mod_left, chi_mod]
    have hl := ih (n-period d) (by omega)
    conv_lhs => rw [show n = period d + (n-period d) by omega, sum_range_add, zero_block w]
    simpa only [hper, zero_add] using hl

lemma char_harmonic {d : ℤ} (w : Witness d) (N : ℕ) :
    ∑ i ∈ Icc 1 N, chi d i / i ≤ (period d : ℝ) := by
  let B := (period d : ℝ)
  let S := fun n => ∑ i ∈ range (n+1), chi d i
  have h (n : ℕ) :
      ∑ i ∈ Icc 1 n, chi d i / i + (B-S n)/(n+1:ℝ) ≤ B := by
    induction n with
    | zero => simp [S,chi]
    | succ n ih =>
      have hb : S (n+1) ≤ B := prefix_bound w _
      have he : S (n+1) = S n + chi d (n+1) := sum_range_succ _ _
      rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
      have hl := div_le_div_of_nonneg_left (sub_nonneg.mpr hb)
        (by positivity : (0:ℝ) < n+1) (by linarith : (n:ℝ)+1 ≤ n+1+1)
      conv_rhs at hl => rw [he, sub_add_eq_sub_sub, sub_div]
      linarith
  exact le_trans (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (prefix_bound w (N+1))) (by positivity))) (h N)

/-- Transpose the finite multiplication table, keeping the hyperbola cutoff. -/
lemma table (N : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N/a), F (a,b) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.1,x.2.2⟩) (fun x _ => ⟨x.1*x.2,(x.1,x.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,a,b⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hn,hN⟩,rfl,_⟩ := hx
    have ha : 0 < a := Nat.pos_of_mul_pos_right hn
    exact ⟨⟨ha,(Nat.le_of_dvd hn (dvd_mul_right _ _)).trans hN⟩,
      Nat.pos_of_mul_pos_left hn, (Nat.le_div_iff_mul_le ha).mpr (by rwa [mul_comm])⟩
  · rintro ⟨a,b⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨ha,_⟩,hb,hle⟩ := hx
    have hab : 0 < a*b := Nat.mul_pos ha hb
    exact ⟨⟨hab,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp hle⟩,trivial,hab.ne'⟩
  · rintro ⟨n,a,b⟩ hx
    obtain ⟨_,he,_⟩ := (show _ ∧ a*b=n ∧ n ≠ 0 by
      simpa only [mem_sigma, Nat.mem_divisorsAntidiagonal] using hx)
    subst n
    rfl
  · intros; rfl
  · intros; rfl


lemma div_nonneg_sum (d : ℤ) (n : ℕ) :
    0 ≤ ∑ i ∈ n.divisors, chi d i := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    rw [Nat.divisors_prime_pow hp, sum_map]
    change 0 ≤ ∑ i ∈ range (n+1), chi d (p^i)
    have pw (i : ℕ) : chi d (p^i) = (chi d p)^i := by
      induction i with
      | zero => simp [chi, jacobiSym.one_right]
      | succ i ih => rw [pow_succ, chi_mul, ih, pow_succ]
    simp only [pw]
    rcases chi_trichotomy d p with h|h|h
    · rw [h]; exact sum_nonneg fun _ _ => by positivity
    · rw [h]; exact sum_nonneg fun _ _ => by positivity
    · rw [h]
      have aux (k : ℕ) : 0 ≤ ∑ i ∈ range k, (-1:ℝ)^i := by
        induction k using Nat.twoStepInduction with
        | zero => simp
        | one => simp
        | more k ih _ =>
          rw [sum_range_succ, sum_range_succ, pow_succ]
          linarith
      exact aux _
  | coprime a b _ _ hc ha hb =>
    rw [hc.divisors_mul, sum_map]
    change 0 ≤ ∑ i ∈ (a.divisors ×ˢ b.divisors).attach, chi d (i.val.1*i.val.2)
    rw [sum_attach _ (fun x : ℕ × ℕ => chi d (x.1*x.2)), sum_product]
    simp only [chi_mul, ← mul_sum, ← sum_mul]
    exact mul_nonneg ha hb

def avoid (S : Set ℕ) (n : ℕ) : Prop := ∀ p ∈ S, ¬ p ∣ n
def free (S : Set ℕ) (N : ℕ) := (Icc 1 N).filter (avoid S)
def H (S : Set ℕ) (N : ℕ) := ∑ n ∈ free S N, (n:ℝ)⁻¹
def bad (d : ℤ) : Set ℕ := {p | Nat.Prime p ∧ chi d p ≠ 1}

lemma avoid_dvd {S : Set ℕ} {m n : ℕ} (h : avoid S n) (hm : m ∣ n) :
    avoid S m := fun p hp hd => h p hp (hd.trans hm)

lemma avoid_mul {S : Set ℕ} (hs : ∀ p ∈ S, Nat.Prime p) {m n : ℕ}
    (hm : avoid S m) (hn : avoid S n) : avoid S (m*n) := by
  intro p hp hd
  exact ((hs p hp).dvd_mul.mp hd).elim (hm p hp) (hn p hp)

lemma chi_one {d : ℤ} {n : ℕ} (hn : n ≠ 0) (h : avoid (bad d) n) : chi d n = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp [chi,jacobiSym.one_right]
  | prime p hp => exact by_contra fun he => h p ⟨hp,he⟩ dvd_rfl
  | mul a b ha hb =>
    rw [chi_mul,ha (left_ne_zero_of_mul hn) (avoid_dvd h (dvd_mul_right _ _)),
      hb (right_ne_zero_of_mul hn) (avoid_dvd h (dvd_mul_left _ _)), one_mul]

lemma harmonic_square (d : ℤ) (N : ℕ) :
    H (bad d) N ^ 2 ≤ ∑ n ∈ Icc 1 (N*N), (∑ i ∈ n.divisors, chi d i) / (n:ℝ) := by
  let F := fun x : ℕ × ℕ => if avoid (bad d) (x.1*x.2) then
    ((x.1:ℝ)*(x.2:ℝ))⁻¹ else 0
  have hF (x : ℕ × ℕ) : 0 ≤ F x := by unfold F; split <;> positivity
  apply le_trans (b := ∑ n ∈ Icc 1 (N*N), ∑ x ∈ n.divisorsAntidiagonal, F x)
  · rw [table, H, sq, sum_mul_sum]
    have hsub : free (bad d) N ⊆ Icc 1 (N*N) := by
      intro i hi
      obtain ⟨⟨hi,hN⟩,_⟩ := (show (_ ∧ _) ∧ _ by simpa only [free,mem_filter,mem_Icc] using hi)
      exact mem_Icc.mpr ⟨hi,hN.trans (Nat.le_mul_of_pos_right _ (hi.trans hN))⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => sum_nonneg fun j _ => hF (i,j)))
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    obtain ⟨hi,hN⟩ := mem_Icc.mp hi
    have ht : free (bad d) N ⊆ Icc 1 (N*N/i) := by
      intro j hj
      obtain ⟨hj,hjN⟩ := mem_Icc.mp (mem_filter.mp hj).1
      exact mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hi).mpr (Nat.mul_le_mul hjN hN)⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun j _ _ => hF (i,j)))
    exact sum_le_sum fun j hj => by
      have h := avoid_mul (S := bad d) (fun _ hp => hp.1) hf (mem_filter.mp hj).2
      simp [F,h,mul_comm]
  · apply sum_le_sum
    intro n hn
    have hn' : n ≠ 0 := (show 0 < n from (mem_Icc.mp hn).1).ne'
    rw [Nat.sum_divisorsAntidiagonal (fun a b => F (a,b))]
    by_cases h : avoid (bad d) n
    · rw [sum_div]
      apply sum_le_sum
      intro i hi
      have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)
      have hc := chi_one (Nat.pos_of_mem_divisors hi).ne'
        (avoid_dvd h (Nat.dvd_of_mem_divisors hi))
      simp only [F,he,h,ite_true,← Nat.cast_mul,hc,one_div,le_refl]
    · apply le_trans _ (div_nonneg (div_nonneg_sum d n) (by positivity))
      exact sum_nonpos fun i hi => by
        simp [F,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi),h]

lemma divisor_bound {d : ℤ} (w : Witness d) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (∑ i ∈ n.divisors, chi d i) / (n:ℝ)) ≤
      (period d:ℝ) * (1 + Real.log N) := by
  let F := fun x : ℕ × ℕ => (x.1:ℝ)⁻¹ * (chi d x.2 / x.2)
  have he : (∑ n ∈ Icc 1 N, (∑ i ∈ n.divisors, chi d i) / (n:ℝ)) =
      ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x := by
    apply sum_congr rfl
    intro n _
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => F (a,b)),sum_div]
    apply sum_congr rfl
    intro i hi
    have hh : ((n/i:ℕ):ℝ)*(i:ℝ) = (n:ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi)
    change _ = ((n/i:ℕ):ℝ)⁻¹ * (chi d i / i)
    rw [← hh, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [he, table]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity))
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simp only [F, ← mul_sum]
  rw [mul_comm (period d:ℝ)]
  exact mul_le_mul_of_nonneg_left (char_harmonic w _) (by positivity)


lemma peel (S : Set ℕ) (N p : ℕ) (hp : Nat.Prime p) :
    H S N ≤ 2 * H (insert p S) N := by
  let U := free S N
  let V := U.filter (fun i => p ∣ i)
  have hi : Set.InjOn (fun i => i / p) ↑V := by
    intro a ha b hb he
    change a / p = b / p at he
    rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2,
      ← Nat.mul_div_cancel' (mem_filter.mp hb).2,he]
  have ht : V.image (fun i => i / p) ⊆ U := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    obtain ⟨hi,hN⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi hd) hp.pos,
      (Nat.div_le_self _ _).trans hN⟩,avoid_dvd hf (Nat.div_dvd_of_dvd hd)⟩
  have hh : ∑ i ∈ V, 2 * (i:ℝ)⁻¹ ≤ H S N := by
    apply sum_le_sum_of_injOn (fun i => i/p) hi ht _ (by intros; positivity)
    intro i hi
    rw [Nat.cast_div (mem_filter.mp hi).2 (by exact_mod_cast hp.ne_zero),inv_div,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.two_le) (by positivity)
  have he : U.filter (fun i => ¬p ∣ i) = free (insert p S) N := by
    ext i
    simp only [U,free,mem_filter,avoid,Set.forall_mem_insert]
    tauto
  have h1 := sum_filter_add_sum_filter_not U (fun i => p ∣ i) (fun i => (i:ℝ)⁻¹)
  rw [he] at h1
  rw [← mul_sum] at hh
  unfold H at *
  unfold V U at *
  linarith

lemma ramified (S : Set ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    H S N ≤ 2^P.card * H (S ∪ (P : Set ℕ)) N := by
  induction P using Finset.induction_on generalizing S with
  | empty => simp
  | @insert p P hp ih =>
    apply (peel S N p (hP p (mem_insert_self _ _))).trans
    rw [card_insert_of_notMem hp,pow_succ',mul_assoc,coe_insert,Set.union_insert]
    have he : insert p (S ∪ (P : Set ℕ)) = (insert p S) ∪ (P : Set ℕ) := by
      ext x; simp; tauto
    rw [he]
    exact mul_le_mul_of_nonneg_left (ih _ (fun x hx => hP x (mem_insert_of_mem hx))) (by norm_num)

lemma bad_subset {d : ℤ} (w : Witness d) :
    bad d ⊆ inert d ∪ ((period d).primeFactors : Set ℕ) := by
  rintro p ⟨hp,hc⟩
  by_cases h : p ∣ period d
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp,h,by unfold period; simp [w.1]⟩)
  have hu := (hp.coprime_iff_not_dvd.mpr h).symm
  have ho : Odd p := hp.odd_of_ne_two (by
    rintro rfl
    exact h (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _))
  have hg : d.gcd (p:ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact (Nat.coprime_mul_iff_left.mp hu).2
  rcases jacobiSym.eq_one_or_neg_one hg with he|he
  · exact (hc (by simp [chi,ho,he])).elim
  · exact Or.inl ⟨hp,ho,he⟩

def harmonicCost (d : ℤ) : ℝ :=
  2^(period d).primeFactors.card * Real.sqrt (4 * (period d:ℝ))

theorem H_bound {d : ℤ} (w : Witness d) {X : ℝ} (hx : 2 ≤ X) :
    H (inert d) ⌊X⌋₊ ≤ harmonicCost d * Real.sqrt (Real.log X) := by
  let N := ⌊X⌋₊
  have hx' : 0 < X := by linarith
  have hl : 1/2 ≤ Real.log X := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<2) hx]
  have hn : (1:ℝ) ≤ N := by
    exact_mod_cast (Nat.le_floor (n := 1) (a := X) (by norm_num; linarith))
  have hlog := Real.log_le_log (by linarith : (0:ℝ) < N) (Nat.floor_le hx'.le)
  have ht := (harmonic_square d N).trans (divisor_bound w _)
  rw [Nat.cast_mul, Real.log_mul (by linarith : (N:ℝ) ≠ 0) (by linarith)] at ht
  have hb : H (bad d) N ≤ Real.sqrt (4*(period d:ℝ)) * Real.sqrt (Real.log X) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    exact ht.trans (by
      rw [mul_assoc, mul_comm (4:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  unfold harmonicCost
  rw [mul_assoc]
  apply (ramified (inert d) (period d).primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) N).trans
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hb) (by positivity)
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro n hn
  obtain ⟨hm,hf⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hm,fun p hp => hf p (bad_subset w hp)⟩


open ArithmeticFunction

/-- Evaluate the von Mangoldt weight before dropping the inner restriction. -/
theorem weighted (S : Set ℕ) {X : ℝ} (hx : 2 ≤ X) :
    ∑ n ∈ free S ⌊X⌋₊, Real.log n ≤ (Real.log 4 + 4) * X * H S ⌊X⌋₊ := by
  let N := ⌊X⌋₊
  let F := fun x : ℕ × ℕ => if avoid S (x.1*x.2) then vonMangoldt x.2 else 0
  have he : ∑ n ∈ free S N, Real.log n =
      ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x := by
    rw [free,sum_filter]
    apply sum_congr rfl
    intro n _
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => F (a,b)), ← vonMangoldt_sum]
    by_cases hn : avoid S n
    · rw [ite_eq_left hn]
      exact sum_congr rfl fun i hi => by simp [F,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi),hn]
    · rw [ite_eq_right hn]
      exact (sum_eq_zero fun i hi => by
        simp [F,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi),hn]).symm
  change ∑ n ∈ free S N, Real.log n ≤ _
  rw [he,table,H,free,sum_filter,mul_sum]
  apply sum_le_sum
  intro a ha
  obtain ⟨ha,hN⟩ := mem_Icc.mp ha
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a from ha)
  by_cases hf : avoid S a
  · rw [ite_eq_left hf]
    have hy : 0 ≤ X/(a:ℝ) := div_nonneg (by linarith) ha'.le
    have ht : Icc 1 (N/a) ⊆ Icc 0 ⌊X/(a:ℝ)⌋₊ := by
      intro j hj
      have hm := (Nat.le_div_iff_mul_le ha).mp (mem_Icc.mp hj).2
      refine mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff hy).mpr
        ((le_div_iff₀ ha').mpr ?_)⟩
      exact (show (j:ℝ)*a ≤ N by exact_mod_cast hm).trans (Nat.floor_le (by linarith))
    calc
      _ ≤ ∑ j ∈ Icc 1 (N/a), vonMangoldt j := sum_le_sum fun j _ => by
        unfold F; split
        · exact le_rfl
        · exact vonMangoldt_nonneg
      _ ≤ Chebyshev.psi (X/a) := by
        rw [Chebyshev.psi_eq_sum_Icc]
        exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ _ := (Chebyshev.psi_le_const_mul_self hy).trans_eq (by ring)
  · rw [ite_eq_right hf,mul_zero]
    exact sum_nonpos fun j _ => by
      have h : ¬avoid S (a*j) := fun he => hf (avoid_dvd he (dvd_mul_right _ _))
      simp [F,h]

def sieveCost (d : ℤ) : ℝ := 1 + 2 * (Real.log 4 + 4) * harmonicCost d

lemma cost_nonneg (d : ℤ) : 0 ≤ sieveCost d := by
  unfold sieveCost harmonicCost
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

lemma card_bound {d : ℤ} (w : Witness d) {X : ℝ} (hx : 2 ≤ X) :
    ((free (inert d) ⌊X⌋₊).card:ℝ) ≤ sieveCost d * X / Real.sqrt (Real.log X) := by
  let U := free (inert d) ⌊X⌋₊
  let V := U.filter (fun n : ℕ => (n:ℝ) ≤ Real.sqrt X)
  let W := U.filter (fun n : ℕ => ¬(n:ℝ) ≤ Real.sqrt X)
  have hx' : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hs := Real.sqrt_pos.mpr hl
  have hv : (V.card:ℝ) ≤ Real.sqrt X := by
    have ht : V ⊆ Icc 1 ⌊Real.sqrt X⌋₊ := by
      intro i hi
      obtain ⟨hi,hle⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,Nat.le_floor hle⟩
    have hc := card_le_card ht
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hv' : (V.card:ℝ)*Real.sqrt (Real.log X) ≤ X := by
    refine (mul_le_mul hv (Real.sqrt_le_sqrt (show Real.log X ≤ X by
      linarith [Real.log_le_sub_one_of_pos hx'])) hs.le (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt hx'.le
  have hw : (W.card:ℝ) * (Real.log X/2) ≤
      (Real.log 4 + 4)*X*(harmonicCost d * Real.sqrt (Real.log X)) := by
    calc
      _ = ∑ _i ∈ W, Real.log X/2 := by simp
      _ ≤ ∑ i ∈ W, Real.log i := sum_le_sum fun i hi => by
        rw [← Real.log_sqrt hx'.le]
        exact Real.log_le_log (Real.sqrt_pos.mpr hx') (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ U, Real.log i := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun i hi _ => Real.log_nonneg (by
          exact_mod_cast (mem_Icc.mp (mem_filter.mp hi).1).1)
      _ ≤ _ := (weighted _ hx).trans (mul_le_mul_of_nonneg_left (H_bound w hx)
        (mul_nonneg (by linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]) hx'.le))
  have hw' : (W.card:ℝ)*Real.sqrt (Real.log X) ≤
      2*(Real.log 4+4)*harmonicCost d*X := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc,Real.mul_self_sqrt hl.le]
    linarith
  have hc : V.card + W.card = U.card := card_filter_add_card_filter_not _
  change (U.card:ℝ) ≤ _
  rw [← hc,Nat.cast_add,le_div_iff₀ hs,sieveCost]
  linarith


lemma norm_div {d : ℤ} {p : ℕ} (hp : p ∈ inert d) {x y : ℤ}
    (h : (p:ℤ) ∣ x^2 - d*y^2) :
    ∃ a b : ℤ, x^2 - d*y^2 = (p:ℤ)^2 * (a^2 - d*b^2) := by
  let _ : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one hp.2.2 h
  exact ⟨a,b,by ring⟩

theorem norm_even {d : ℤ} {p : ℕ} (hp : p ∈ inert d) (x y : ℤ)
    (hn : x^2 - d*y^2 ≠ 0) : Even ((x^2 - d*y^2).natAbs.factorization p) := by
  generalize he : (x^2 - d*y^2).natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hd : p ∣ n
    · have hd' : (p:ℤ) ∣ x^2 - d*y^2 := by
        apply Int.natAbs_dvd_natAbs.mp
        rwa [Int.natAbs_natCast,he]
      obtain ⟨a,b,hab⟩ := norm_div hp hd'
      have hn' : a^2 - d*b^2 ≠ 0 := right_ne_zero_of_mul (hab ▸ hn)
      rw [hab,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at he
      have hpos := Int.natAbs_pos.mpr hn'
      have hl : (a^2-d*b^2).natAbs < n := by
        rw [← he]
        exact lt_mul_of_one_lt_left hpos (one_lt_pow₀ hp.1.one_lt (by decide : 2 ≠ 0))
      obtain ⟨k,hk⟩ := ih _ hl a b hn' rfl
      rw [← he,Nat.factorization_mul (pow_ne_zero 2 hp.1.ne_zero) hpos.ne',
        Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
        hp.1.factorization_self,hk]
      exact ⟨k+1,by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact ⟨0,rfl⟩

theorem inert_away {d : ℤ} (w : Witness d) {D : ℕ} (hD : D ≠ 0) :
    ∃ p ∈ inert d, ¬p ∣ D := by
  obtain ⟨_,b,hb,he⟩ := w
  let T := D.primeFactors.filter (fun p => ¬p ∣ period d)
  have co : (period d).Coprime (∏ p ∈ T, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hm).coprime_iff_not_dvd.mpr hd).symm
  obtain ⟨n,h1,h2⟩ := Nat.chineseRemainder co b 1
  have ho : Odd n := by
    exact Nat.odd_iff.mpr (Eq.trans (show n%2=b%2 from
      h1.of_dvd (show 2 ∣ period d from dvd_mul_of_dvd_left (by decide) _)) (Nat.odd_iff.mp hb))
  have hj : jacobiSym d n = -1 := by
    rw [jacobiSym.mod_right d ho,show n % (4*d.natAbs) = b % (4*d.natAbs) from h1,
      ← jacobiSym.mod_right d hb,he]
  obtain ⟨p,hp,hpn,hp'⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hodd : Odd p := by
    obtain ⟨k,hk⟩ := hpn
    rw [hk] at ho
    exact (Nat.odd_mul.mp ho).1
  refine ⟨p,⟨hp,hodd,hp'⟩,?_⟩
  intro hd
  have hq : ¬p ∣ period d := fun h =>
    hp.not_dvd_one ((witness_unit hb he).gcd_eq_one ▸
      Nat.dvd_gcd h ((h1.dvd_iff h).mp hpn))
  have ht : p ∈ T := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hD⟩,hq⟩
  exact hp.not_dvd_one ((h2.dvd_iff (dvd_prod_of_mem (fun i => i) ht)).mp hpn)

lemma order_one {p h : ℕ} (hp : Nat.Prime p) (hh : ¬p ∣ h) (b : ℤ) :
    ∃ n : ℕ, (p:ℤ) ∣ (h:ℤ)*n-b ∧ ¬ (p:ℤ)^2 ∣ (h:ℤ)*n-b := by
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let n := ((h:ZMod (p^2))⁻¹ * (b+(p:ZMod (p^2)))).val
  have he : ((h:ℤ)*n-b:ℤ) ≡ (p:ℤ) [ZMOD ((p^2:ℕ):ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    unfold n
    rw [ZMod.natCast_zmod_val,← mul_assoc,
      ZMod.coe_mul_inv_eq_one h ((hp.coprime_iff_not_dvd.mpr hh).symm.pow_right 2)]
    ring
  have hl : (p:ℤ) ∣ ((p^2:ℕ):ℤ) := by
    push_cast
    exact dvd_pow_self _ (by decide : 2 ≠ 0)
  have hd := (he.of_dvd hl).dvd_iff.mpr (dvd_refl _)
  refine ⟨n,hd,fun hw => ?_⟩
  have hbad : (p^2:ℕ) ∣ p :=
    Int.natCast_dvd_natCast.mp (he.dvd_iff.mp (by push_cast; exact hw))
  exact (Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le])) hbad


lemma not_level {d : ℤ} (w : Witness d) (β r : ℚ) (hr : r ≠ 0) {D : ℕ} (hD : D ≠ 0) :
    ∃ p ∈ inert d, ¬p ∣ D ∧ ¬p ∣ β.den ∧ ¬p ∣ r.den ∧ ¬p ∣ r.num.natAbs ∧
    ∃ n : ℕ, (p:ℤ) ∣ (β.den:ℤ)*n-β.num ∧ ¬(p:ℤ)^2 ∣ (β.den:ℤ)*n-β.num ∧
      ∀ x y : ℤ, (n:ℚ) ≠ β + r * ((x^2-d*y^2:ℤ):ℚ) := by
  obtain ⟨p,hp,ha⟩ := inert_away w
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hD β.den_ne_zero) r.den_ne_zero)
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr)))
  simp only [hp.1.dvd_mul,not_or] at ha
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hn⟩ := ha
  obtain ⟨n,hd,h2⟩ := order_one hp.1 hb β.num
  refine ⟨p,hp,ha,hb,hc,hn,n,hd,h2,?_⟩
  intro x y h
  have eq : (r.den:ℤ)*((β.den:ℤ)*n-β.num) = (β.den:ℤ)*r.num*(x^2-d*y^2) := by
    have e : (n:ℚ) = (β.num:ℚ)/β.den + (r.num:ℚ)/r.den * ((x^2-d*y^2:ℤ):ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den, h]
    have hq : (β.den:ℚ) ≠ 0 := by exact_mod_cast β.den_ne_zero
    have hr' : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    field_simp at e
    apply Int.cast_injective (α := ℚ)
    push_cast at e ⊢
    linarith
  have hprime := Nat.prime_iff_prime_int.mp hp.1
  have hpx : (p:ℤ) ∣ x^2-d*y^2 := by
    have hv := dvd_mul_of_dvd_right hd (r.den:ℤ)
    rw [eq] at hv
    refine (hprime.dvd_or_dvd hv).resolve_left ?_
    intro hmul
    rcases hprime.dvd_or_dvd hmul with h1|h1
    · exact hb (Int.natCast_dvd_natCast.mp h1)
    · exact hn (by simpa using Int.natAbs_dvd_natAbs.mpr h1)
  obtain ⟨a,b,he⟩ := norm_div hp hpx
  have hv : (p:ℤ)^2 ∣ (r.den:ℤ)*((β.den:ℤ)*n-β.num) := by
    rw [eq,he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hco := ((hp.1.coprime_iff_not_dvd.mpr hc).pow_left 2)
  apply h2
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  apply hco.dvd_of_dvd_mul_left
  simpa only [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] using
    Int.natAbs_dvd_natAbs.mpr hv

lemma size_bound (β r : ℚ) (hr : r ≠ 0) (m : ℤ) :
    (m.natAbs:ℝ) ≤ max 1 ((1+|(β:ℝ)|)/|(r:ℝ)|) *
      max 1 |((β + r*m : ℚ):ℝ)| := by
  have hp : 0 < |(r:ℝ)| := abs_pos.mpr (by exact_mod_cast hr)
  let L := max 1 |((β + r*m : ℚ):ℝ)|
  have hl : 1 ≤ L := le_max_left _ _
  have hs : |((β + r*m : ℚ):ℝ)| ≤ L := le_max_right _ _
  have h : (m.natAbs:ℝ) = |(m:ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
  rw [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right (1:ℝ) ((1+|(β:ℝ)|)/|(r:ℝ)|)) (show 0 ≤ L by linarith))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm,← abs_mul]
  have he : (r:ℝ)*m = ((β+r*m:ℚ):ℝ) - (β:ℝ) := by push_cast; ring
  rw [he]
  exact (abs_sub _ _).trans (by nlinarith [abs_nonneg (β:ℝ)])

lemma neg_example : Witness (-1) := by
  refine ⟨by decide,3,by decide,?_⟩
  norm_num


open Row27 PolynomialValues.Arithmetic.Deduction.BinaryValues

theorem core {d : ℤ} (w : Witness d) : CoreSieve (inert d) (sieveCost d) := by
  intro X hx U hu
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (card_bound w hx)
  intro i hi
  obtain ⟨hpos,hle,hf⟩ := hu i hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,Nat.le_floor hle⟩,hf⟩

/-- Rational and radical coordinates use the same positive denominator. -/
theorem clear_pair (U V : BinaryPolynomial) :
    ∃ h : ℕ, 0 < h ∧ ∀ z, ∃ x y : ℤ,
      (h:ℚ)*integerEvaluation U z = x ∧ (h:ℚ)*integerEvaluation V z = y := by
  obtain ⟨a,ha,hU⟩ := Seat54.clearBinary U
  obtain ⟨b,hb,hV⟩ := Seat54.clearBinary V
  refine ⟨a*b,Nat.mul_pos ha hb,fun z => ?_⟩
  obtain ⟨x,hx⟩ := hU z
  obtain ⟨y,hy⟩ := hV z
  refine ⟨b*x,a*y,?_,?_⟩
  · push_cast; rw [← hx]; ring
  · push_cast; rw [← hy]; ring

def normForm (d : ℤ) (β c : ℚ) (U V : BinaryPolynomial) : BinaryPolynomial :=
  MvPolynomial.C β + MvPolynomial.C c * (U^2 - MvPolynomial.C (d:ℚ) * V^2)

theorem scaled (d : ℤ) (β c : ℚ) (U V : BinaryPolynomial) :
    ∃ h : ℕ, 0 < h ∧ ∀ z, ∃ x y : ℤ,
      integerEvaluation (normForm d β c U V) z =
        β + c/(h:ℚ)^2 * ((x^2-d*y^2:ℤ):ℚ) := by
  obtain ⟨h,hh,H⟩ := clear_pair U V
  refine ⟨h,hh,fun z => ?_⟩
  obtain ⟨x,y,hx,hy⟩ := H z
  refine ⟨x,y,?_⟩
  push_cast
  rw [← hx,← hy]
  simp only [normForm,integerEvaluation,evaluation,map_add,map_mul,map_pow,map_sub,
    MvPolynomial.eval_C]
  field_simp

theorem parity_of_scaled {d : ℤ} (w : Witness d) {β r : ℚ} (hr : r ≠ 0)
    {f : BinaryPolynomial} (h : ∀ z, ∃ x y : ℤ,
      integerEvaluation f z = β + r * ((x^2-d*y^2:ℤ):ℚ)) : ParityLevels f := by
  let A := max 1 ((1+|(β:ℝ)|)/|(r:ℝ)|)
  have ha : 1 ≤ A := le_max_left _ _
  refine ⟨inert d,sieveCost d,A,3,fun _ => β,![r,-r,0],
    fun _ hp => hp.1,cost_nonneg d,core w,ha,?_⟩
  intro z
  obtain ⟨x,y,he⟩ := h z
  rw [he]
  by_cases hm : x^2 - d*y^2 = 0
  · refine ⟨2,1,by decide,?_,?_,?_⟩
    · simp [hm]
    · rw [Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le ha (le_max_left _ _)
    · intro p _
      simp
  have hn := Int.natAbs_pos.mpr hm
  have hs := size_bound β r hr (x^2-d*y^2)
  have hp := fun p (hp : p ∈ inert d) => norm_even hp x y hm
  rcases Int.natAbs_eq_iff.mp (rfl : (x^2-d*y^2).natAbs = _) with h1|h1
  · refine ⟨0,_,hn,?_,hs,hp⟩
    change β + r * ((x^2-d*y^2:ℤ):ℚ) = β + r * (x^2-d*y^2).natAbs
    exact congrArg (fun t : ℚ => β + r*t) (by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) h1)
  · refine ⟨1,_,hn,?_,hs,hp⟩
    change β + r * ((x^2-d*y^2:ℤ):ℚ) = β + -r * (x^2-d*y^2).natAbs
    have h2 : ((x^2-d*y^2:ℤ):ℚ) = -((x^2-d*y^2).natAbs:ℚ) := by exact_mod_cast h1
    rw [h2,mul_neg,neg_mul]

theorem parity {d : ℤ} (w : Witness d) (β : ℚ) {c : ℚ} (hc : c ≠ 0)
    (U V : BinaryPolynomial) : ParityLevels (normForm d β c U V) := by
  obtain ⟨h,hh,H⟩ := scaled d β c U V
  exact parity_of_scaled w (div_ne_zero hc (by positivity)) H

theorem branch {d : ℤ} (w : Witness d) (β : ℚ) {c : ℚ} (hc : c ≠ 0)
    (U V : BinaryPolynomial) :
    ParityLevels (normForm d β c U V) ∨ ResidueLevels (normForm d β c U V) :=
  Or.inl (parity w β hc U V)

theorem few {d : ℤ} (w : Witness d) (β : ℚ) {c : ℚ} (hc : c ≠ 0)
    (U V : BinaryPolynomial) : LandauFew (normForm d β c U V) :=
  parity_few (parity w β hc U V)

theorem no_arc {d : ℤ} (w : Witness d) (β : ℚ) {c : ℚ} (hc : c ≠ 0)
    (U V : BinaryPolynomial) (s t : ℝ) : ¬ ArcPair s t (liftRat (normForm d β c U V)) := by
  obtain ⟨h,hh,H⟩ := scaled d β c U V
  obtain ⟨_,_,_,_,_,_,n,_,_,hn⟩ :=
    not_level w β (c/(h:ℚ)^2) (div_ne_zero hc (by positivity))
      (mul_ne_zero (mul_ne_zero hh.ne' c.den_ne_zero) (Int.natAbs_ne_zero.mpr
        (Rat.num_ne_zero.mpr hc)))
  intro pair
  obtain ⟨z,_,hz⟩ := pair.2.2 (show (n:ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨n,rfl⟩)
  obtain ⟨x,y,he⟩ := H z
  apply hn x y
  rw [← he]
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_natCast,← lifted_value]
  exact hz.symm

theorem sums_of_two_squares (U V : BinaryPolynomial) : ParityLevels (U^2+V^2) := by
  simpa [normForm] using parity neg_example 0 (c := 1) (by decide) U V


lemma odd_part_test {a : ℕ} (ha : Odd a) (hs : Squarefree a) (hn : a ≠ 1) :
    ∃ b : ℕ, b % 8 = 1 ∧ jacobiSym (a:ℤ) b = -1 := by
  obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd hn
  subst a
  have hpm := Nat.coprime_of_squarefree_mul hs
  have ho := (Nat.odd_mul.mp ha).1
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬Odd (2:ℕ)) ho
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ringChar.eq _ p]; exact hp2)
  have hc : p.Coprime (8*m) := ((Nat.coprime_two_right.mpr ho).pow_right 3).mul_right hpm
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hc u.val 1
  have h8 : b%8 = 1 := hb'.of_dvd (dvd_mul_right _ _)
  have h4 : b%4 = 1 := by omega
  have hpu : jacobiSym (b:ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hb,ZMod.natCast_zmod_val]
    exact hu
  have hm' : b ≡ 1 [MOD m] := hb'.of_dvd (dvd_mul_left _ _)
  have hmu : jacobiSym (b:ℤ) m = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1) (by
      simpa only [Int.natCast_emod, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ℤ) (show b%m = 1%m from hm')), jacobiSym.one_left]
  have hm0 : m ≠ 0 := by rintro rfl; simp at ha
  exact ⟨b,h8,by rw [jacobiSym.quadratic_reciprocity_one_mod_four' ha h4,
    jacobiSym.mul_right' _ hp.ne_zero hm0,hpu,hmu,mul_one]⟩

theorem squarefree_witness {d : ℤ} (hs : Squarefree d) (hn : d ≠ 1) : Witness d := by
  have hsf := Int.squarefree_natAbs.mpr hs
  have hzero : d ≠ 0 := hs.ne_zero
  by_cases he : d.natAbs = 1
  · rcases Int.natAbs_eq_iff.mp he with h|h
    · exact (hn (by simpa using h)).elim
    · rw [h]; exact neg_example
  by_cases ht : d.natAbs = 2
  · rcases Int.natAbs_eq_iff.mp ht with h|h
    · rw [h]; exact ⟨by decide,3,by decide,by norm_num⟩
    · rw [h]; exact ⟨by decide,5,by decide,by norm_num⟩
  have hh : ∃ b : ℕ, b % 8 = 1 ∧ jacobiSym (d.natAbs:ℤ) b = -1 := by
    by_cases ho : Odd d.natAbs
    · exact odd_part_test ho hsf he
    obtain ⟨m,hm⟩ := (Nat.dvd_iff_mod_eq_zero.mpr
      (Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)) : 2 ∣ d.natAbs)
    rw [hm] at hsf
    have hm1 : m ≠ 1 := by intro e; simp [e] at hm; contradiction
    have hm2 : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
      Nat.squarefree_iff_prime_squarefree.mp hsf p hp (dvd_mul_of_dvd_right hd _)
    obtain ⟨b,h8,hb⟩ := odd_part_test
      (Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hsf)) hm2 hm1
    have hbo : Odd b := Nat.odd_iff.mpr (by omega)
    have hb8 : (b:ZMod 8) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff' b 1 8).mpr h8
    refine ⟨b,h8,?_⟩
    rw [hm,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,hb,jacobiSym.at_two hbo,hb8,
      map_one,one_mul]
  obtain ⟨b,h8,hb⟩ := hh
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  refine ⟨hzero,b,ho,?_⟩
  rcases Int.natAbs_eq_iff.mp (rfl : d.natAbs = _) with h|h
  · exact (congrArg (fun a => jacobiSym a b) h).trans hb
  · have hb4 : (b:ZMod 4) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff' b 1 4).mpr (by omega)
    exact (congrArg (fun a => jacobiSym a b) h).trans
      (by rw [jacobiSym.neg _ ho,hb4,map_one,one_mul,hb])

theorem conjugate {d : ℤ} (hs : Squarefree d) (hn : d ≠ 1)
    (β : ℚ) {c : ℚ} (hc : c ≠ 0) (U V : BinaryPolynomial) :
    ParityLevels (normForm d β c U V) ∧
      LandauFew (normForm d β c U V) ∧
      ∀ s t : ℝ, ¬ArcPair s t (liftRat (normForm d β c U V)) :=
  let w := squarefree_witness hs hn
  ⟨parity w β hc U V, few w β hc U V, no_arc w β hc U V⟩


/-- A polynomial inverse with one lattice anchor suffices. -/
def Chart (f : BinaryPolynomial) (F : ℚ → ℚ → ℚ) : Prop :=
  ∃ (P Q : BinaryPolynomial) (a b : ℚ),
    evaluation P (a,b) = 0 ∧ evaluation Q (a,b) = 0 ∧
    ∀ v u : ℚ, evaluation f (evaluation P (v,u),evaluation Q (v,u)) = F v u

open MvPolynomial in
lemma step_zero (P : BinaryPolynomial) :
    ∃ D : ℤ, 0 < D ∧ ∀ i j : ℤ, ∃ k : ℤ,
      integerEvaluation P (D*i,D*j) = integerEvaluation P (0,0) + k := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1,by decide,fun i j => ⟨0,by simp [integerEvaluation,evaluation]⟩⟩
  | add p q h g =>
    obtain ⟨D,hD,H⟩ := h
    obtain ⟨E,hE,G⟩ := g
    refine ⟨D*E,by positivity,fun i j => ?_⟩
    obtain ⟨a,ha⟩ := H (E*i) (E*j)
    obtain ⟨b,hb⟩ := G (D*i) (D*j)
    rw [← mul_assoc,← mul_assoc] at ha
    rw [← mul_assoc,← mul_assoc,mul_comm E D] at hb
    refine ⟨a+b,?_⟩
    simp only [integerEvaluation,evaluation,map_add] at ha hb ⊢
    rw [ha,hb,Int.cast_add]
    ring
  | mul_X p t _ =>
    obtain ⟨D,hD,H⟩ := Seat54.clearBinary p
    refine ⟨D,by positivity,fun i j => ?_⟩
    obtain ⟨a,ha⟩ := H (D*i,D*j)
    refine ⟨a * ![i,j] t,?_⟩
    rw [Int.cast_mul a,← ha]
    unfold integerEvaluation evaluation at *
    rw [map_mul,map_mul,eval_X,eval_X]
    fin_cases t <;> simp <;> ring

open MvPolynomial in
lemma step (P : BinaryPolynomial) (a b : ℚ) (h : evaluation P (a,b) = 0) :
    ∃ D : ℤ, 0 < D ∧ ∀ i j : ℤ, ∃ k : ℤ,
      evaluation P (a+D*i,b+D*j) = k := by
  let g := fun i : Fin 2 => (C (![a,b] i) + X i : BinaryPolynomial)
  have he (R : BinaryPolynomial) (i j : ℤ) :
      integerEvaluation (bind₁ g R) (i,j) = evaluation R (a+i,b+j) := by
    induction R using MvPolynomial.induction_on with
    | C c => simp [integerEvaluation,evaluation]
    | add p q hp hq =>
      simp only [integerEvaluation,evaluation,map_add] at *
      rw [hp,hq]
    | mul_X p t hp =>
      unfold integerEvaluation evaluation at *
      rw [map_mul,map_mul,map_mul,bind₁_X_right,hp,eval_X]
      fin_cases t <;> simp [g]
  obtain ⟨D,hD,H⟩ := step_zero (bind₁ g P)
  refine ⟨D,hD,fun i j => ?_⟩
  obtain ⟨k,hk⟩ := H i j
  refine ⟨k,?_⟩
  rw [he,he] at hk
  simpa [h] using hk

theorem grid {f : BinaryPolynomial} {F : ℚ → ℚ → ℚ} (h : Chart f F) :
    ∃ a b D : ℚ, 0 < D ∧ ∀ i j : ℤ, ∃ z, integerEvaluation f z = F (a+D*i) (b+D*j) := by
  obtain ⟨P,Q,a,b,hp,hq,hf⟩ := h
  obtain ⟨D,hD,H⟩ := step P a b hp
  obtain ⟨E,hE,G⟩ := step Q a b hq
  refine ⟨a,b,(D:ℚ)*E,by positivity,fun i j => ?_⟩
  obtain ⟨x,hx⟩ := H (E*i) (E*j)
  obtain ⟨y,hy⟩ := G (D*i) (D*j)
  rw [Int.cast_mul,Int.cast_mul,← mul_assoc,← mul_assoc] at hx hy
  rw [mul_comm (E:ℚ) D] at hy
  refine ⟨(x,y),?_⟩
  rw [← hf,hx,hy]
  rfl

lemma high (a : ℚ) {D : ℚ} (hd : D ≠ 0) (B : ℚ) :
    ∃ i : ℤ, B < a+D*i := by
  rcases lt_or_gt_of_ne hd with h|h
  · obtain ⟨i,hi⟩ := exists_int_lt ((B-a)/D)
    exact ⟨i,by linarith [(lt_div_iff_of_neg h).mp hi]⟩
  · obtain ⟨i,hi⟩ := exists_int_gt ((B-a)/D)
    exact ⟨i,by linarith [(div_lt_iff₀ h).mp hi]⟩

lemma low (a : ℚ) {D : ℚ} (hd : D ≠ 0) (B : ℚ) :
    ∃ i : ℤ, a+D*i < B := by
  obtain ⟨i,hi⟩ := high (-a) (neg_ne_zero.mpr hd) (-B)
  exact ⟨i,by linarith⟩

lemma choose_v (a : ℚ) {D : ℚ} (hd : D ≠ 0) {A : Polynomial ℚ} (ha : A ≠ 0) :
    (∃ i : ℤ, 0 < a+D*i ∧ A.eval (a+D*i) ≠ 0) ∧
    (∃ i : ℤ, a+D*i < 0 ∧ A.eval (a+D*i) ≠ 0) := by
  obtain ⟨M,hM⟩ := (Polynomial.finite_setOfPred_isRoot ha).bddAbove
  obtain ⟨m,hm⟩ := (Polynomial.finite_setOfPred_isRoot ha).bddBelow
  obtain ⟨i,hi⟩ := high a hd (max 0 M)
  obtain ⟨j,hj⟩ := low a hd (min 0 m)
  exact ⟨⟨i,(lt_of_le_of_lt (le_max_left _ _) hi),fun h =>
    not_lt_of_ge (hM (show A.IsRoot (a+D*i) from h)) ((le_max_right _ _).trans_lt hi)⟩,
    ⟨j,(lt_of_lt_of_le hj (min_le_left _ _)),fun h =>
    not_lt_of_ge (hm (show A.IsRoot (a+D*j) from h)) (hj.trans_le (min_le_right _ _))⟩⟩

theorem affine_unbounded {f : BinaryPolynomial} {A : Polynomial ℚ} (ha : A ≠ 0)
    (B : Polynomial ℚ) (h : Chart f (fun v u => A.eval v * u + B.eval v)) :
    ¬BddBelow (Set.range (integerEvaluation f)) := by
  obtain ⟨a,b,D,hd,H⟩ := grid h
  obtain ⟨i,_,hi⟩ := (choose_v a hd.ne' ha).1
  rintro ⟨L,hL⟩
  obtain ⟨j,hj⟩ := low (A.eval (a+D*i)*b+B.eval (a+D*i)) (mul_ne_zero hi hd.ne') L
  obtain ⟨z,hz⟩ := H i j
  have hv := hL (show integerEvaluation f z ∈ Set.range (integerEvaluation f) from ⟨z,rfl⟩)
  rw [hz] at hv
  linarith

lemma power_low {c D : ℚ} (hc : c ≠ 0) (hd : D ≠ 0) {n : ℕ} (hn : 0 < n)
    (hs : c < 0 ∨ Odd n) (a L : ℚ) : ∃ j : ℤ, c * (a+D*j)^n < L := by
  rcases lt_or_gt_of_ne hc with h|h
  · obtain ⟨j,hj⟩ := high a hd (max 1 (L/c))
    refine ⟨j,?_⟩
    rw [mul_comm]
    exact (div_lt_iff_of_neg h).mp (((le_max_right _ _).trans_lt hj).trans_le
      (le_self_pow₀ ((le_max_left _ _).trans hj.le) hn.ne'))
  · have ho := hs.resolve_left h.not_gt
    obtain ⟨j,hj⟩ := high (-a) (neg_ne_zero.mpr hd) (max 1 (-L/c))
    have h1 := (div_lt_iff₀ h).mp (((le_max_right _ _).trans_lt hj).trans_le
      (le_self_pow₀ ((le_max_left _ _).trans hj.le) hn.ne'))
    rw [show -a + -D*j = -(a+D*j) by ring,ho.neg_pow] at h1
    exact ⟨j,by linarith⟩

theorem split_unbounded {f : BinaryPolynomial} {A : Polynomial ℚ} (ha : A ≠ 0)
    (B : Polynomial ℚ) (β : ℚ) {c : ℚ} (hc : c ≠ 0) (i j : ℕ) (hj : 0 < j)
    (hij : Nat.Coprime i j)
    (h : Chart f (fun v u => β + c*v^i * (A.eval v * u + B.eval v)^j)) :
    ¬BddBelow (Set.range (integerEvaluation f)) := by
  obtain ⟨a,b,D,hd,H⟩ := grid h
  obtain ⟨⟨k,hk,hk'⟩,⟨l,hl,hl'⟩⟩ := choose_v a hd.ne' ha
  have hw : ∃ t : ℤ, A.eval (a+D*t) ≠ 0 ∧ c*(a+D*t)^i ≠ 0 ∧
      (c*(a+D*t)^i < 0 ∨ Odd j) := by
    by_cases ho : Odd j
    · exact ⟨k,hk',mul_ne_zero hc (pow_ne_zero _ hk.ne'),Or.inr ho⟩
    have h2 : 2 ∣ j := Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho))
    have hi := Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right h2 hij)
    rcases lt_or_gt_of_ne hc with hneg|hpos
    · have hz := mul_neg_of_neg_of_pos hneg (pow_pos hk i)
      exact ⟨k,hk',hz.ne,Or.inl hz⟩
    · have hz := mul_neg_of_pos_of_neg hpos (hi.pow_neg hl)
      exact ⟨l,hl',hz.ne,Or.inl hz⟩
  obtain ⟨t,ht,ht',hs⟩ := hw
  rintro ⟨L,hL⟩
  obtain ⟨r,hr⟩ := power_low ht' (mul_ne_zero ht hd.ne') hj hs
    (A.eval (a+D*t)*b+B.eval (a+D*t)) (L-β)
  obtain ⟨z,hz⟩ := H t r
  have hv := hL (show integerEvaluation f z ∈ Set.range (integerEvaluation f) from ⟨z,rfl⟩)
  rw [hz,mul_add (A.eval _),← mul_assoc (A.eval _),add_right_comm (A.eval _ * b)] at hv
  linarith

end R27Sieve57
end
