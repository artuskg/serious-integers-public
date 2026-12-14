import row19_core.Shells

/-! The triangular tail bound is a telescoping difference of squares. -/
open Finset
open scoped Classical
noncomputable section
namespace Row19.Recip

theorem packed {S : Finset (ℤ × ℤ)} {m s : ℕ} (hs : 0 < s)
    (f : ℤ × ℤ → ℤ) (hf : ∀ p ∈ S, f p ∈ Icc (1 : ℤ) m)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → s ≤ (f p-f q).natAbs) :
    #S ≤ (m-1)/s + 1 := by
  let bin := fun p => ((f p - 1).toNat)/s
  rw [← card_range ((m-1)/s+1)]
  apply card_le_card_of_injOn bin
  · intro p hp
    have := mem_Icc.mp (hf p hp)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (f p-1).toNat ≤ m-1)))
  · intro p hp q hq h
    by_contra hne
    have he := hsep p hp q hq hne
    have xp := mem_Icc.mp (hf p hp)
    have xq := mem_Icc.mp (hf q hq)
    have h₁ := Nat.mod_lt (f p-1).toNat hs
    have h₂ := Nat.mod_lt (f q-1).toNat hs
    have e₁ := Nat.div_add_mod (f p-1).toNat s
    have e₂ := Nat.div_add_mod (f q-1).toNat s
    unfold bin at h
    rw [h] at e₁
    omega

theorem triangle (u k n : ℕ) :
    2*k * (∑ s ∈ range n, (u-k*(s+1))) + (u-k*n)^2 ≤ u^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    by_cases h : k*(n+1) ≤ u
    · have he : u-k*n = (u-k*(n+1)) + k := by rw [mul_add,mul_one] at h ⊢; omega
      rw [he]
      nlinarith
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

variable {F : Type} [Field F] [CharZero F] {α : F} {m : ℕ}

theorem shell_cost (hz : Valid α m) (k s : ℕ) (T : Finset F)
    (ht : ∀ r ∈ T, height r = s+1) :
    ∑ r ∈ T, (load (box m) (ratio α) r - (k+1)) ≤ 4*((m-1)-k*(s+1)) := by
  have hcard : #T ≤ 4 * (s+1) := by
    apply le_trans _ (shell_card (F := F) _)
    apply card_le_card
    intro r hr
    rw [← ht r hr]
    exact height_spec (by rw [ht r hr]; omega)
  calc
    _ ≤ ∑ _r ∈ T, ((m-1)/(s+1)-k) := by
      apply sum_le_sum
      intro r hr
      have he := ht r hr
      obtain ⟨f,hf,hsep⟩ := dominant hz (show 0 < height r by omega)
      rw [he] at hsep
      have hh : load (box m) (ratio α) r ≤ (m-1)/(s+1)+1 :=
        packed (Nat.succ_pos s) f hf hsep
      omega
    _ ≤ 4*(s+1) * ((m-1)/(s+1)-k) := by
      rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard
    _ ≤ _ := by
      rw [mul_assoc, Nat.mul_sub, mul_comm (s+1) k]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_div_le _ _) _)

/-- Valid over every characteristic-zero field, also for a nonrational shift. -/
theorem reciprocal_tail (hz : Valid α m) (k : ℕ) :
    k * tail (box m) (ratio α) (k+1) ≤ 2*(m-1)^2 := by
  let S := (box m).image (ratio α)
  let T := S.filter fun r => 0 < height r
  let g := fun r => load (box m) (ratio α) r - (k+1)
  have he : (∑ r ∈ T, g r) = tail (box m) (ratio α) (k+1) := by
    apply sum_subset (filter_subset _ _)
    intro r hr h
    have hle : load (box m) (ratio α) r ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      by_contra hne
      exact h (mem_filter.mpr ⟨hr,(gap hz hp hq hne).1⟩)
    exact Nat.sub_eq_zero_of_le (by omega)
  let L := T.sup height
  have hm : ∀ r ∈ T, height r - 1 ∈ range L := by
    intro r hr
    have h₁ := (mem_filter.mp hr).2
    have h₂ : height r ≤ L := le_sup (f := height) hr
    exact mem_range.mpr (by omega)
  rw [← he, ← sum_fiberwise_of_maps_to (g := fun r => height r-1) hm g]
  calc
    _ ≤ k * ∑ s ∈ range L, 4*((m-1)-k*(s+1)) := by
      apply Nat.mul_le_mul_left
      refine sum_le_sum fun s _ => shell_cost hz k s _ ?_
      intro r hr
      obtain ⟨ht,he'⟩ := mem_filter.mp hr
      have := (mem_filter.mp ht).2
      omega
    _ ≤ _ := by
      rw [← mul_sum]
      have h := (Nat.le_add_right _ _).trans (triangle (m-1) k L)
      exact le_trans (by apply le_of_eq; ring) (Nat.mul_le_mul_left 2 h)

theorem box_size (m : ℕ) : #(box m) = m^2 := by
  simp [box,Int.card_Icc,sq]

theorem reciprocal_bounds (hm : 0 < m) (hz : Valid α m) :
    8 * tail (box m) (ratio α) 17 < m^2 ∧ m^2 < 10 * #((box m).image (ratio α)) := by
  have h₁ := reciprocal_tail hz 16
  have h₂ := reciprocal_tail hz 4
  have hs : (m-1)^2 < m^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h₃ : m^2 ≤ tail (box m) (ratio α) 5 + 5 * #((box m).image (ratio α)) := by
    rw [← box_size, ← sum_load (Subset.refl (box m)) (ratio α), tail, mul_comm 5,
      ← sum_const_nat (s := (box m).image (ratio α)) (m := 5) (f := fun _ => 5)
      (fun _ _ => rfl), ← sum_add_distrib]
    exact sum_le_sum fun _ _ => by omega
  norm_num at h₁ h₂
  omega
end Row19.Recip
