import row19_core.GridData

/-! Correctness of the finite tally via permutation, sortedness and run lengths. -/
open Finset
namespace Row19.Grid

def excess (l : List ℕ) := ∑ x ∈ l.toFinset, (l.count x - 2)

theorem merge_perm (n : ℕ) (l r : List ℕ) : (merge n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => simp [merge]
    | cons x xs =>
      cases r with
      | nil => simp [merge]
      | cons y ys =>
        rw [merge]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons _).trans (List.perm_middle.symm)

theorem merge_sorted (n : ℕ) {l r : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hr : r.Pairwise (· ≤ ·)) (hn : l.length + r.length ≤ n) :
    (merge n l r).Pairwise (· ≤ ·) := by
  induction n generalizing l r with
  | zero =>
    have : l = [] := by simpa using (show l.length = 0 by omega)
    simp [this, merge, hr]
  | succ n ih =>
    cases l with
    | nil => simpa [merge] using hr
    | cons x xs =>
      cases r with
      | nil => simpa [merge] using hl
      | cons y ys =>
        simp only [List.length_cons] at hn
        rw [merge]
        split
        · rename_i he
          rw [Nat.ble_eq] at he
          refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp hl).2 hr (by simp; omega)⟩
          intro a ha
          have := (merge_perm n xs (y::ys)).mem_iff.mp ha
          simp only [List.mem_append, List.mem_cons] at this
          rcases this with hx | rfl | hy
          · exact (List.pairwise_cons.mp hl).1 _ hx
          · exact he
          · exact he.trans ((List.pairwise_cons.mp hr).1 _ hy)
        · rename_i he
          rw [Nat.ble_eq] at he
          have hyx := le_of_not_ge he
          refine List.pairwise_cons.mpr ⟨?_, ih hl (List.pairwise_cons.mp hr).2 (by simp; omega)⟩
          intro a ha
          have := (merge_perm n (x::xs) ys).mem_iff.mp ha
          simp only [List.mem_append, List.mem_cons] at this
          rcases this with (rfl | hx) | hy
          · exact hyx
          · exact hyx.trans ((List.pairwise_cons.mp hl).1 _ hx)
          · exact (List.pairwise_cons.mp hr).1 _ hy

theorem sort_perm (n : ℕ) (l : List ℕ) : (sort n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [sort]
    apply (merge_perm _ _ _).trans
    exact ((ih _).append (ih _)).trans (List.Perm.of_eq (List.take_append_drop _ _))

theorem sort_sorted (n : ℕ) (l : List ℕ) (hn : l.length ≤ 2^n) :
    (sort n l).Pairwise (· ≤ ·) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [sort]
    | cons x xs =>
      have : xs = [] := by simpa using hn
      simp [sort, this]
  | succ n ih =>
    rw [sort]
    apply merge_sorted _ (ih _ (List.length_take_le _ _)) (ih _ ?_)
    · rw [(sort_perm _ _).length_eq, (sort_perm _ _).length_eq,
        ← List.length_append, List.take_append_drop]
      exact hn
    · rw [List.length_drop]
      rw [pow_succ] at hn
      omega

theorem excess_cons (x : ℕ) (l : List ℕ) :
    excess (x::l) = (if 2 ≤ l.count x then 1 else 0) + excess l := by
  let S := (x::l).toFinset
  have hx : x ∈ S := by simp [S]
  have same : excess l = ∑ a ∈ S, (l.count a - 2) := by
    apply sum_subset (by simp [S])
    intro a _ ha
    simp at ha
    simp [List.count_eq_zero_of_not_mem ha]
  rw [same]
  change (∑ a ∈ S, ((x::l).count a - 2)) = _
  rw [← add_sum_erase S _ hx, ← add_sum_erase S (fun a => l.count a - 2) hx]
  have eq : ∑ a ∈ S.erase x, ((x::l).count a - 2) = ∑ a ∈ S.erase x, (l.count a - 2) := by
    refine sum_congr rfl fun a ha => ?_
    rw [List.count_cons_of_ne (mem_erase.mp ha).1.symm]
  rw [eq, List.count_cons]
  simp only [beq_self_eq_true, ↓reduceIte]
  split <;> omega

theorem lookahead {x : ℕ} {l : List ℕ} (h : (x::l).Pairwise (· ≤ ·)) :
    l[1]? = some x ↔ 2 ≤ l.count x := by
  match l with
  | [] => simp
  | [a] => simp [List.count_cons]; split <;> omega
  | a::b::l =>
    have hxa := (List.pairwise_cons.mp h).1 a (by simp)
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp h).2
    have hab := ha b (by simp)
    by_cases e : b = x
    · have : a = x := le_antisymm (hab.trans e.le) hxa
      simp [e, this]
    · have hn : x ∉ l := fun hx => e (le_antisymm ((List.pairwise_cons.mp hb).1 x hx)
          (hxa.trans hab))
      simp [e, List.count_cons, List.count_eq_zero_of_not_mem hn]
      split <;> omega

theorem tally_excess {l : List ℕ} (h : l.Pairwise (· ≤ ·)) : tally l = excess l := by
  induction l with
  | nil => simp [tally, excess]
  | cons x xs ih =>
    rw [tally, excess_cons, ih (List.pairwise_cons.mp h).2]
    simp only [lookahead h]

theorem exact_excess : excess keys = 2362 := by
  have hl : keys.length ≤ 2^14 := by
    simp [keys, List.length_product, points_ok.2.1]
  have hp := sort_perm 14 keys
  have he : (sort 14 keys).toFinset = keys.toFinset := by
    ext x
    simp only [List.mem_toFinset, hp.mem_iff]
  have H := grid_compute
  rw [tally_excess (sort_sorted _ _ hl), excess, he] at H
  simpa only [hp.count_eq, excess] using H
end Row19.Grid
