import row19_core.Trim

/-! Repeated affine ratios admit an integer direction. Choose its least sup norm.
Neither rationality of the shift nor a height estimate is needed. -/
open Finset
open scoped Classical
noncomputable section
namespace Row19.Recip
variable {F : Type} [Field F] [CharZero F]

def shell (F : Type) [Field F] (s : ℕ) : Finset F :=
  let I := Icc 1 s
  ((I.image fun i : ℕ => (s : F)/i) ∪ (I.image fun i : ℕ => -(s : F)/i)) ∪
    ((I.image fun i : ℕ => (i : F)/s) ∪ (I.image fun i : ℕ => -(i : F)/s))

omit [CharZero F] in
theorem shell_card (s : ℕ) : #(shell F s) ≤ 4*s := by
  have h (f : ℕ → F) : #((Icc 1 s).image f) ≤ s :=
    card_image_le.trans (by simp [Nat.card_Icc])
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (h _) (h _)))
    ((card_union_le _ _).trans (Nat.add_le_add (h _) (h _))))
  omega

variable {r : F} {s : ℕ}

theorem signed_ratio {a b : ℤ} (hb : b ≠ 0) (he : (a : F) = r*b) :
    r = (a.natAbs : F)/b.natAbs ∨ r = -(a.natAbs : F)/b.natAbs := by
  have hn : (b.natAbs : F) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hb
  rw [eq_div_iff hn,eq_div_iff hn]
  rcases Int.natAbs_eq a with ha|ha <;> rcases Int.natAbs_eq b with hb'|hb' <;>
    have h₁ := congrArg (fun i : ℤ => (i : F)) ha <;>
    have h₂ := congrArg (fun i : ℤ => (i : F)) hb' <;>
    simp only [Int.cast_neg, Int.cast_natCast] at h₁ h₂ <;> rw [h₁,h₂] at he
  · exact Or.inl he.symm
  · rw [mul_neg] at he
    exact Or.inr (neg_eq_iff_eq_neg.mp he.symm)
  · exact Or.inr he.symm
  · rw [mul_neg,neg_inj] at he
    exact Or.inl he.symm

theorem in_shell {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (he : (a : F) = r*b) :
    r ∈ shell F (max a.natAbs b.natAbs) := by
  have h₁ := Int.natAbs_pos.mpr ha
  have h₂ := Int.natAbs_pos.mpr hb
  rcases le_total b.natAbs a.natAbs with h|h
  · rw [max_eq_left h]
    apply mem_union_left
    rcases signed_ratio hb he with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_Icc.mpr ⟨h₂,h⟩,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_Icc.mpr ⟨h₂,h⟩,e.symm⟩)
  · rw [max_eq_right h]
    apply mem_union_right
    rcases signed_ratio hb he with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_Icc.mpr ⟨h₁,h⟩,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_Icc.mpr ⟨h₁,h⟩,e.symm⟩)

def height (r : F) := if h : ∃ s, 0 < s ∧ r ∈ shell F s then Nat.find h else 0

omit [CharZero F] in
theorem height_spec (hr : 0 < height r) : r ∈ shell F (height r) := by
  unfold height at *
  split at hr
  · rename_i h; rw [dite_eq_left h]; exact (Nat.find_spec h).2
  · omega

omit [CharZero F] in
theorem height_le (hs : 0 < s) (hr : r ∈ shell F s) : 0 < height r ∧ height r ≤ s := by
  have h : ∃ k, 0 < k ∧ r ∈ shell F k := ⟨s,hs,hr⟩
  rw [height, dite_eq_left h]
  exact ⟨(Nat.find_spec h).1,Nat.find_min' h ⟨hs,hr⟩⟩

def box (m : ℕ) := Icc (1 : ℤ) m ×ˢ Icc (1 : ℤ) m
def ratio (α : F) (q : ℤ × ℤ) := (α + q.1) / (α + q.2)
def line (α : F) (m : ℕ) (r : F) := (box m).filter fun q => ratio α q = r
def Valid (α : F) (m : ℕ) := ∀ i ∈ Icc (1 : ℤ) m, α + i ≠ 0

variable {α : F} {m : ℕ} {p q : ℤ × ℤ}

omit [CharZero F] in
theorem slope (hz : Valid α m) (hp : p ∈ line α m r) (hq : q ∈ line α m r) :
    ((p.1 - q.1 : ℤ) : F) = r * ((p.2 - q.2 : ℤ) : F) := by
  have eval (u : ℤ × ℤ) (h : u ∈ line α m r) : α + u.1 = r * (α + u.2) :=
    (div_eq_iff (hz u.2 (mem_product.mp (mem_filter.mp h).1).2)).mp (mem_filter.mp h).2
  rw [Int.cast_sub,Int.cast_sub]
  linear_combination eval p hp - eval q hq

theorem gap (hz : Valid α m) (hp : p ∈ line α m r) (hq : q ∈ line α m r) (hne : p ≠ q) :
    0 < height r ∧ height r ≤ max (p.1-q.1).natAbs (p.2-q.2).natAbs := by
  have hr : r ≠ 0 := by
    rw [← (mem_filter.mp hp).2]
    exact div_ne_zero (hz _ (mem_product.mp (mem_filter.mp hp).1).1)
      (hz _ (mem_product.mp (mem_filter.mp hp).1).2)
  have he := slope hz hp hq
  have hb : p.2-q.2 ≠ 0 := by
    intro e
    rw [e,Int.cast_zero,mul_zero,Int.cast_eq_zero] at he
    exact hne (Prod.ext (sub_eq_zero.mp he) (sub_eq_zero.mp e))
  have ha : p.1-q.1 ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at he
    exact (mul_ne_zero hr (by exact_mod_cast hb)) he.symm
  exact height_le ((Int.natAbs_pos.mpr ha).trans_le (le_max_left _ _)) (in_shell ha hb he)

theorem dominant (hz : Valid α m) (hr : 0 < height r) :
    ∃ f : ℤ × ℤ → ℤ, (∀ p ∈ line α m r, f p ∈ Icc (1 : ℤ) m) ∧
      ∀ p ∈ line α m r, ∀ q ∈ line α m r, p ≠ q → height r ≤ (f p - f q).natAbs := by
  have rel {a b : ℕ} (e : r = (a : F)/b ∨ r = -(a : F)/b) (hb : 0 < b)
      (p : ℤ × ℤ) (hp : p ∈ line α m r) (q : ℤ × ℤ) (hq : q ∈ line α m r) :
      (p.1-q.1).natAbs * b = (p.2-q.2).natAbs * a := by
    have hh := slope hz hp hq
    have hn : (b : F) ≠ 0 := by exact_mod_cast hb.ne'
    rcases e with e|e
    · rw [e,div_mul_eq_mul_div,eq_div_iff hn] at hh
      have hi : (p.1-q.1) * b = (a : ℤ) * (p.2-q.2) := by exact_mod_cast hh
      simpa [Int.natAbs_mul,mul_comm] using congrArg Int.natAbs hi
    · rw [e,div_mul_eq_mul_div,eq_div_iff hn] at hh
      have hi : (p.1-q.1) * b = -(a : ℤ) * (p.2-q.2) := by exact_mod_cast hh
      simpa [Int.natAbs_mul,mul_comm] using congrArg Int.natAbs hi
  have hs := height_spec hr
  simp only [shell,mem_union,mem_image,mem_Icc] at hs
  rcases hs with h|h
  · refine ⟨Prod.fst,fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1,?_⟩
    intro p hp q hq he
    have hle : (p.2-q.2).natAbs ≤ (p.1-q.1).natAbs := by
      apply Nat.le_of_mul_le_mul_right _ hr
      rcases h with ⟨i,hi,e⟩|⟨i,hi,e⟩
      · rw [← rel (Or.inl e.symm) hi.1 p hp q hq]; exact Nat.mul_le_mul_left _ hi.2
      · rw [← rel (Or.inr e.symm) hi.1 p hp q hq]; exact Nat.mul_le_mul_left _ hi.2
    exact (gap hz hp hq he).2.trans (max_le le_rfl hle)
  · refine ⟨Prod.snd,fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2,?_⟩
    intro p hp q hq he
    have hle : (p.1-q.1).natAbs ≤ (p.2-q.2).natAbs := by
      apply Nat.le_of_mul_le_mul_right _ hr
      rcases h with ⟨i,hi,e⟩|⟨i,hi,e⟩
      · rw [rel (Or.inl e.symm) hr p hp q hq]; exact Nat.mul_le_mul_left _ hi.2
      · rw [rel (Or.inr e.symm) hr p hp q hq]; exact Nat.mul_le_mul_left _ hi.2
    exact (gap hz hp hq he).2.trans (max_le hle le_rfl)
end Row19.Recip
