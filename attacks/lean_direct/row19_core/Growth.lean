import row19_core.Specialize
import row19_core.Trim

/-! Real prices for the integer Gram theorem, strict growth, covers, and the rank-model budget. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19
variable {F : Type} [Field F] {A C : Finset F}

theorem energy_le {p U : ℕ} {Y : ℝ} (ha : 0 ∉ A) (hc : 0 ∉ C)
    (hp : 0 < p) (hu : FibreBound A p U) (hy : 0 ≤ Y) (price : (#C : ℝ) * U ≤ Y^p) :
    (energy A C : ℝ) ≤ (#A : ℝ) * #C * Y := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hp.ne').mp
  calc
    _ ≤ (#A : ℝ)^p * (#C : ℝ)^(p+1) * U := by
      exact_mod_cast energy_pow (regular_field ha) (regular_field hc) hp hu
    _ = ((#A : ℝ) * #C)^p * ((#C : ℝ) * U) := by rw [mul_pow,pow_succ]; ring
    _ ≤ ((#A : ℝ) * #C)^p * Y^p := mul_le_mul_of_nonneg_left price (by positivity)
    _ = _ := (mul_pow _ _ _).symm

theorem growth {Y : ℝ} (ha : A.Nonempty) (hc : C.Nonempty)
    (he : (energy A C : ℝ) ≤ (#A : ℝ) * #C * Y) :
    (#A : ℝ) * #C ≤ #(A*C) * Y := by
  have ha' := card_pos.mpr ha
  have hc' := card_pos.mpr hc
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (#A : ℝ) * #C by positivity)
  calc
    _ = ((#A : ℝ) * #C)^2 := (sq _).symm
    _ ≤ (#(A*C) : ℝ) * energy A C := by exact_mod_cast energy_cs A C
    _ ≤ (#(A*C) : ℝ) * ((#A : ℝ) * #C * Y) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem strict_growth {N t : ℕ} {Y : ℝ} (ha : A.Nonempty) (hc : C.Nonempty)
    (hn : 1 < N) (hy : Y < (N : ℝ) ^ (1 / (t : ℝ))) (he : (#A : ℝ) * #C ≤ #(A*C) * Y) :
    (#A * #C : ℝ) * (N : ℝ)^(-(1 / (t : ℝ))) < #(A*C) := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast hn
  have hpos := card_pos.mpr (ha.mul hc)
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  exact he.trans_lt (mul_lt_mul_of_pos_left hy (by positivity))

omit [Field F] in
theorem price_pow {N t p U : ℕ} {α β : ℝ} (hn : 1 < N) (hc : #C ≤ N)
    (hu : (U : ℝ) ≤ (N : ℝ)^α) (hex : 1 + α ≤ 1 / (t : ℝ) * β * p) :
    (#C : ℝ) * U ≤ (((N : ℝ) ^ (1 / (t : ℝ))) ^ β)^p := by
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  calc
    _ ≤ (N : ℝ) * (N : ℝ)^α := mul_le_mul (by exact_mod_cast hc) hu (by positivity) (by positivity)
    _ = (N : ℝ) ^ (1 + α) := by rw [Real.rpow_add (by positivity),Real.rpow_one]
    _ ≤ (N : ℝ) ^ (1 / (t : ℝ) * β * p) := Real.rpow_le_rpow_of_exponent_le hN.le hex
    _ = _ := by rw [Real.rpow_mul_natCast (by positivity), Real.rpow_mul (by positivity)]

theorem progression_gain {N t U : ℕ} (ha : A.Nonempty) (hc : C.Nonempty)
    (za : 0 ∉ A) (zc : 0 ∉ C) (hn : 1 < N) (ht : 0 < t) (hcN : #C ≤ N)
    (hf : FibreBound A (2*t) U) (hu : (U : ℝ) ≤ (N : ℝ)^(37 / 100 : ℝ)) :
    (#A * #C : ℝ) * (N : ℝ)^(-(1 / (t : ℝ))) < #(A*C) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  let X := (N : ℝ) ^ (1 / (t : ℝ))
  have hx : 1 < X := Real.one_lt_rpow hN (by positivity)
  have pr := price_pow (β := 137/200) (p := 2*t) hn hcN hu (by
    push_cast; field_simp; norm_num)
  apply strict_growth ha hc hn (Y := X^(137/200 : ℝ))
  · exact Real.rpow_lt_self_of_one_lt hx (by norm_num)
  · exact growth ha hc (energy_le za zc (by positivity) hf (by unfold X; positivity) pr)

theorem cover_gain {ι : Type} {N t : ℕ} (ha : A.Nonempty) (hc : C.Nonempty)
    (za : 0 ∉ A) (zc : 0 ∉ C) (hn : 1 < N) (ht : 0 < t) (hcN : #C ≤ N)
    (J : Finset ι) (S : ι → Finset F) (cover : A ⊆ J.biUnion S)
    (sub : ∀ i ∈ J, S i ⊆ A) (cost : (#J : ℝ) ≤ ((N : ℝ)^(1 / (t : ℝ)))^(1/2 : ℝ))
    (hf : ∀ i ∈ J, ∃ U, FibreBound (S i) (4*t) U ∧ (U : ℝ) ≤ (N : ℝ)^(37/100 : ℝ)) :
    (#A * #C : ℝ) * (N : ℝ)^(-(1 / (t : ℝ))) < #(A*C) := by
  let X := (N : ℝ)^(1 / (t : ℝ))
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have hx : 1 < X := Real.one_lt_rpow hN (by positivity)
  have hj : J.Nonempty := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp (cover hx)
    exact ⟨i,hi⟩
  obtain ⟨i,hi,hmax⟩ := J.exists_mem_eq_sup hj (fun j => #(S j))
  have hcard : #A ≤ #J * #(S i) := by
    apply le_trans (card_le_card cover)
    apply card_biUnion_le.trans
    rw [← sum_const_nat (s := J) (m := #(S i)) (f := fun _ => #(S i)) (fun _ _ => rfl)]
    exact sum_le_sum (fun j hj => (le_sup (f := fun k => #(S k)) hj).trans hmax.le)
  have hsi : (S i).Nonempty := by
    by_contra! he
    simp [he] at hcard
    exact ha.ne_empty hcard
  obtain ⟨U,hf',hu⟩ := hf i hi
  have pr := price_pow (β := 137/400) (p := 4*t) hn hcN hu (by
    push_cast; field_simp; norm_num)
  have eq := growth hsi hc (energy_le (fun h => za (sub i hi h)) zc (by positivity) hf'
    (by positivity) pr)
  have ha' : (#A : ℝ) ≤ #J * (#(S i) : ℝ) := by exact_mod_cast hcard
  have him : (#(S i * C) : ℝ) ≤ #(A * C) := by
    exact_mod_cast card_le_card (mul_subset_mul (sub i hi) (Subset.refl C))
  apply strict_growth ha hc hn (Y := X^(337/400 : ℝ))
  · exact Real.rpow_lt_self_of_one_lt hx (by norm_num)
  calc
    _ ≤ (#J : ℝ) * (#(S i) * (#C : ℝ)) := by rw [← mul_assoc]; gcongr
    _ ≤ X^(1/2 : ℝ) * (#(S i * C) * X^(137/400 : ℝ)) :=
      mul_le_mul cost eq (by positivity) (by unfold X; positivity)
    _ ≤ X^(1/2 : ℝ) * (#(A*C) * X^(137/400 : ℝ)) := by unfold X; gcongr
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add (by linarith : 0 < X)]
      norm_num

theorem rank_energy {N t U : ℕ} (za : 0 ∉ A) (zc : 0 ∉ C) (hn : 1 < N)
    (ht : 0 < t) (hcN : #C ≤ N) {g : F → Alg} (hi : Set.InjOn g ↑A)
    (hp : Preserves A (4*t) g) (hf : FibreBound (A.image g) (4*t) U)
    (hu : (U : ℝ) ≤ (N : ℝ)^(1/4 : ℝ)) :
    (energy A C : ℝ) ≤ (#A : ℝ) * #C * ((N : ℝ)^(1 / (t : ℝ)))^(5/16 : ℝ) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  exact energy_le za zc (by positivity) (transfer_fibres hi hp hf) (by positivity)
    (price_pow hn hcN hu (by push_cast; field_simp; norm_num))

theorem energy_comm (A C : Finset F) : energy A C = energy C A := by
  rw [energy,energy,mul_comm A]
  apply sum_congr rfl
  intro x _
  have e : reps A C x = reps C A x := by
    unfold reps liftCount
    rw [sum_comm]
    simp only [mul_comm]
  rw [e]

theorem rank_consequences {N t k : ℕ} (ha : A.Nonempty) (hc : C.Nonempty)
    (hn : 1 < N) (ht : 0 < t)
    (he : (energy A C : ℝ) ≤ (#A : ℝ) * #C * ((N : ℝ)^(1 / (t : ℝ)))^(5/16 : ℝ))
    (large : 2 ≤ ((N : ℝ)^(1 / (t : ℝ)))^(3/16 : ℝ))
    (hk : ((N : ℝ)^(1 / (t : ℝ)))^(1/2 : ℝ) ≤ k) :
    (#A * #C : ℝ) * (N : ℝ)^(-(1 / (t : ℝ))) < #(A*C) ∧
      8 * tail (A ×ˢ C) (fun q => q.1*q.2) k ≤ #A * #C := by
  let X := (N : ℝ)^(1 / (t : ℝ))
  have hx : 1 < X := Real.one_lt_rpow (by exact_mod_cast hn) (by positivity)
  have hp : 0 < X := by linarith
  refine ⟨strict_growth ha hc hn (Real.rpow_lt_self_of_one_lt hx (by norm_num)) (growth ha hc he), ?_⟩
  have hprice : 2 * X^(5/16 : ℝ) ≤ (k : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ X^(5/16 : ℝ)))
    change X^(3/16 : ℝ) * X^(5/16 : ℝ) ≤ _
    rw [← Real.rpow_add hp, show (3/16 + 5/16 : ℝ) = 1/2 by norm_num]
    exact hk
  have hkp : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hprice
  let T := tail (A ×ˢ C) (fun q => q.1*q.2) k
  have hl : 4 * (k : ℝ) * T ≤ energy A C := by exact_mod_cast tail_energy A C k
  have hT : 8 * (T : ℝ) ≤ (#A : ℝ) * #C := by
    apply le_of_mul_le_mul_left _ hkp
    calc
      _ = 2 * (4 * (k : ℝ) * T) := by ring
      _ ≤ 2 * ((#A : ℝ) * #C * X^(5/16 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hl.trans he) (by norm_num)
      _ = 2 * X^(5/16 : ℝ) * ((#A : ℝ) * #C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprice (by positivity)
  exact_mod_cast hT
end Row19
