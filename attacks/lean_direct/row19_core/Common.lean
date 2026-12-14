import row19_core.Transport

/-! A common retained subset pays for all its reciprocals at the very same output. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19

variable {F : Type} [Field F]

theorem common_trim {A B : Finset F} (hz : 0 ∉ A) (hs : B ⊆ A) {k : ℕ}
    (h : Fits (B ×ˢ A⁻¹) (fun p => p.1*p.2) k) : #B ≤ k := by
  apply le_trans _ (h 1)
  apply card_le_card_of_injOn (fun x => (x,x⁻¹))
  · intro x hx
    have hn : x ≠ 0 := fun e => hz (e ▸ hs hx)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,by simpa using hs hx⟩,mul_inv_cancel₀ hn⟩
  · exact fun _ _ _ _ he => congrArg Prod.fst he

namespace Recip
variable [CharZero F] {m : ℕ} {a : ℤ}

theorem large_valid (ha : (m : ℤ)^2 < a) : Valid (a : F) m := by
  intro i hi
  have := mem_Icc.mp hi
  have hp : 0 < a+i := by nlinarith
  exact_mod_cast hp.ne'

theorem only_diagonal (ha : (m : ℤ)^2 < a) {r : F} (hr : r ≠ 1) :
    #(line (a : F) m r) ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp',ep⟩ := mem_filter.mp hp
  obtain ⟨hq',eq⟩ := mem_filter.mp hq
  obtain ⟨hi,hj⟩ := mem_product.mp hp'
  obtain ⟨hk,hl⟩ := mem_product.mp hq'
  have hv : Valid (a : F) m := large_valid ha
  have he := (div_eq_div_iff (hv _ hj) (hv _ hl)).mp (ep.trans eq.symm)
  have h : (a+p.1)*(a+q.2) = (a+q.1)*(a+p.2) := by exact_mod_cast he
  have hnr : p.1 ≠ p.2 := by
    intro e
    exact hr (ep.symm.trans (by unfold ratio; rw [e, div_self (hv _ hj)]))
  simp only [mem_Icc] at hi hj hk hl
  have h₁ : 0 ≤ p.1*q.2 := by nlinarith
  have h₂ : p.1*q.2 ≤ (m : ℤ)^2 := by rw [sq]; exact mul_le_mul hi.2 hl.2 (by omega) (by omega)
  have h₃ : 0 ≤ q.1*p.2 := by nlinarith
  have h₄ : q.1*p.2 ≤ (m : ℤ)^2 := by rw [sq]; exact mul_le_mul hk.2 hj.2 (by omega) (by omega)
  have hs : p.1 + q.2 = q.1 + p.2 := by
    rcases lt_trichotomy (p.1+q.2) (q.1+p.2) with lt | e | gt
    · have := mul_le_mul_of_nonneg_left (show p.1+q.2+1 ≤ q.1+p.2 by omega)
        (show 0 ≤ a by linarith)
      linarith
    · exact e
    · have := mul_le_mul_of_nonneg_left (show q.1+p.2+1 ≤ p.1+q.2 by omega)
        (show 0 ≤ a by linarith)
      linarith
  have hm : (p.1-p.2)*(p.1-q.1) = 0 := by
    linear_combination (p.1+a)*hs - h
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hnr))
  exact Prod.ext heq (by omega)

theorem diagonal (hz : Valid (a : F) m) :
    #(line (a : F) m 1) = m := by
  have he : line (a : F) m 1 = (Icc (1 : ℤ) m).image (fun i => (i,i)) := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨hp,hh⟩ := mem_filter.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      have hij : i = j := Int.cast_injective (add_left_cancel ((div_eq_one_iff_eq (hz _ hj)).mp hh))
      exact mem_image.mpr ⟨i,hi,by simp [hij]⟩
    · intro h
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      rw [← he]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,div_self (hz _ hx)⟩
  rw [he, card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
  simp [Int.card_Icc]

theorem large_tail (F : Type) [Field F] [CharZero F] (hm : 0 < m) (ha : (m : ℤ)^2 < a) :
    tail (interval (a : F) m ×ˢ (interval (a : F) m)⁻¹) (fun q => q.1*q.2) 1 = m-1 := by
  rw [← interval_tail, tail, sum_eq_single 1]
  · exact congrArg (·-1) (diagonal (large_valid ha : Valid (a : F) m))
  · exact fun r _ hr => Nat.sub_eq_zero_of_le (only_diagonal ha hr)
  · intro hn
    have he := diagonal (large_valid ha : Valid (a : F) m)
    obtain ⟨q,hq⟩ := card_pos.mp (he.symm ▸ hm : 0 < #(line (a : F) m 1))
    exact False.elim (hn (mem_image.mpr ⟨q,mem_filter.mp hq⟩))
end Recip
end Row19
