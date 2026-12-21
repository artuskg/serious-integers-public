import R09Quartic88Freeze

open scoped NumberField Matrix BigOperators
open NumberField R09Trace80
namespace R09Quartic88

theorem fourSums (A : Fin 3 → ℝ) :
    (∑ j, V A j) = 0 ∧
    (∏ j, V A j) = (A 2 ^ 2 - A 0 ^ 2 - A 1 ^ 2) ^ 2 - 4 * A 0 ^ 2 * A 1 ^ 2 := by
  constructor
  · simp [V,Fin.sum_univ_succ]
    ring
  · simp [V,Fin.prod_univ_succ]
    ring

theorem polynomial : PolynomialGoal := by
  intro p q A hp hq ha
  simp [Fin.sum_univ_succ] at hp hq
  have p2 : p 2 = -p 0 - p 1 := by linarith
  have q2 : q 2 = -q 0 - q 1 := by linarith
  refine ⟨(fourSums A).1, ?_⟩
  rw [(fourSums A).2, ha 2, ha 0, ha 1, p2, q2]
  ring

/- A pair of products with the same sign allows eight strict sign patterns.
The two constant patterns contradict the sum. -/
set_option maxHeartbeats 1000000 in
theorem balance : BalanceGoal := by
  intro x _ hz hp
  simp [Fin.sum_univ_succ] at hz
  simp [Fin.prod_univ_succ] at hp
  rw [← mul_assoc, mul_pos_iff] at hp
  simp only [mul_pos_iff, mul_neg_iff] at hp
  simp only [Counts, Finset.card_filter, Fin.sum_univ_succ]
  rcases hp with
    ⟨⟨a,b⟩ | ⟨a,b⟩, ⟨c,d⟩ | ⟨c,d⟩⟩ | ⟨⟨a,b⟩ | ⟨a,b⟩, ⟨c,d⟩ | ⟨c,d⟩⟩ <;>
    simp [a,b,c,d,lt_asymm a,lt_asymm b,lt_asymm c,lt_asymm d] <;> linarith

theorem transport {ι : Type} [Fintype ι] (e : Fin 4 ≃ ι) (x : Fin 4 → ℝ) (y : ι → ℝ)
    (c : ℝ) (hc : 0 < c) (he : ∀ j, y (e j) = c * x j) (hx : Counts x) : Counts y := by
  unfold Counts at hx ⊢
  simp only [Finset.card_filter] at hx ⊢
  constructor
  · refine Eq.trans (Fintype.sum_equiv e (fun j => if 0 < x j then 1 else 0)
      (fun i => if 0 < y i then 1 else 0) ?_).symm hx.1
    intro j
    simp only [he, mul_pos_iff_of_pos_left hc]
  · refine Eq.trans (Fintype.sum_equiv e (fun j => if x j < 0 then 1 else 0)
      (fun i => if y i < 0 then 1 else 0) ?_).symm hx.2
    intro j
    simp [he, mul_neg_iff, hc, lt_asymm hc]

theorem signCard {K : Type} [Field K] [NumberField K] (z : K) (hn : z ≠ 0) :
    sig (negatives z) =
      ((Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => 0 < τ z).card : ℤ) -
      ((Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => τ z < 0).card : ℤ) ∧
    (Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => 0 < τ z).card +
      (Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => τ z < 0).card = Fintype.card (K →ₐ[ℚ] ℝ) := by
  constructor
  · rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rcases lt_or_gt_of_ne ((map_ne_zero_iff τ τ.injective).mpr hn) with h | h <;>
      simp [negatives,line,h,lt_asymm h]
  · rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : K →ₐ[ℚ] ℝ, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro τ _
        rcases lt_or_gt_of_ne ((map_ne_zero_iff τ τ.injective).mpr hn) with h | h <;>
          simp [h,lt_asymm h]
      _ = _ := by simp

theorem strictIff {K : Type} [Field K] [NumberField K] (e : Fin 4 ≃ (K →ₐ[ℚ] ℝ))
    (z : K) (hn : z ≠ 0) :
    sig (negatives z) = 0 ↔ Counts (fun τ : K →ₐ[ℚ] ℝ => τ z) := by
  obtain ⟨hd,ht⟩ := signCard z hn
  rw [← Fintype.card_congr e, Fintype.card_fin] at ht
  simp only [Counts]
  omega

theorem marked : MarkedGoal := by
  intro K _ _ hd e β I hb hi p q A c hp hq ha hc he
  obtain ⟨hz,hprod⟩ := polynomial p q A hp hq ha
  have hn : ∀ j, V A j ≠ 0 := by
    intro j hj
    have h := (map_ne_zero_iff (e j) (e j).injective).mpr hb
    rw [he, hj, mul_zero] at h
    exact h rfl
  have hp0 : (∏ j, V A j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hn j
  have hpos : 0 < (∏ j, V A j) :=
    lt_of_le_of_ne (hprod.symm ▸ sq_nonneg (p 0 * q 1 - p 1 * q 0)) (Ne.symm hp0)
  have hdet : p 0 * q 1 - p 1 * q 0 ≠ 0 := by
    intro h
    rw [hprod,h] at hp0
    exact hp0 (by norm_num)
  have hv := balance (V A) hn hz hpos
  have hcounts := transport e (V A) (fun τ => τ β) c hc he hv
  have hbase := (strictIff e β hb).mpr hcounts
  refine ⟨hn,hpos,hdet,hv,hcounts,hbase,?_⟩
  intro σ hs
  have hs0 : σ ≠ 0 := hs.1
  obtain ⟨hsq,ht,hsum⟩ := R09Field85.atDegree K hd.le σ β I hs hb hi hbase
  exact ⟨hs0,hsq,hsum,ht,(strictIff e (β * σ) (mul_ne_zero hb hs0)).mp ht⟩

theorem result : Target := ⟨polynomial,balance,marked⟩

end R09Quartic88
