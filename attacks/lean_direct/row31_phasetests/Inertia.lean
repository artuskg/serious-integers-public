import row31_phasetests.Schur

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {M : Type} [AddCommGroup M] [Module ℝ M]
variable {v : ℕ → ℝ} {A : Mat} {n i j : ℕ} {x : ℕ → M} {B : LinearMap.BilinForm ℝ M}

/-- Testing membership in arbitrary submodules simultaneously preserves span
and lets the induction stay in the orthogonal complement of each old pivot. -/
def SameSpan (x : ℕ → M) (y : Fin n → M) : Prop :=
  ∀ S : Submodule ℝ M, (∀ k < n, x k ∈ S) ↔ ∀ k, y k ∈ S

def prepend (w : M) (y : Fin n → M) : Fin (n+1) → M := Fin.cases w y

lemma prepend_span {y : Fin n → M} (hi : i < n+1) (hj : j < n+1)
    (hy : SameSpan (nextFamily B x (n+1) i j) y) :
    SameSpan x (prepend (axis x i j) y) := by
  intro S
  have hl : (rest (n+1) i).length = n := len_rest hi
  constructor
  · intro h
    have hw : axis x i j ∈ S := by
      unfold axis
      split
      · exact h _ hi
      · exact S.add_mem (h _ hi) (h _ hj)
    intro k
    cases k using Fin.cases with
    | zero => exact hw
    | succ k =>
      apply (hy S).mp _ k
      intro l hln
      have hm := index_mem (l := rest (n+1) i) (i := l) (by omega)
      exact S.sub_mem (h _ ((mem_rest _).mp hm).1) (S.smul_mem _ hw)
  · intro h
    have hw : axis x i j ∈ S := h 0
    have hn := (hy S).mpr fun k => h k.succ
    have back (l : ℕ) (hl' : l < n+1) (hne : l ≠ i) : x l ∈ S := by
      obtain ⟨k,hk,he⟩ := index_onto ((mem_rest (n := n+1) (i := i) l).mpr ⟨hl',hne⟩)
      have hm := hn k (by omega)
      rw [nextFamily,he,removeAlong] at hm
      exact (S.sub_mem_iff_left (S.smul_mem _ hw)).mp hm
    intro k hk
    by_cases he : k = i
    · subst k
      unfold axis at hw
      split at hw
      · exact hw
      next hne => exact (S.add_mem_iff_left (back j hj (Ne.symm hne))).mp hw
    · exact back k hk he

def Orthogonal (B : LinearMap.BilinForm ℝ M) (y : Fin n → M) : Prop :=
  ∀ a b, a ≠ b → B (y a) (y b) = 0

lemma prepend_ortho {y : Fin n → M} (hs : ∀ a b, B a b = B b a)
    (hw : B (axis x i j) (axis x i j) ≠ 0) (hy : SameSpan (nextFamily B x (n+1) i j) y)
    (ho : Orthogonal B y) : Orthogonal B (prepend (axis x i j) y) := by
  have hperp : ∀ a, B (axis x i j) (y a) = 0 :=
    (hy (LinearMap.ker (B (axis x i j)))).mp fun _ _ => remove_ortho hs hw _
  intro a b hab
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact (hab rfl).elim
  · exact hperp _
  · rw [hs]; exact hperp _
  · exact ho _ _ fun he => hab (congrArg Fin.succ he)

def signs (B : LinearMap.BilinForm ℝ M) (y : Fin n → M) : ℤ :=
  ∑ i, node (signOf (B (y i) (y i)))

lemma signs_cons (B : LinearMap.BilinForm ℝ M) (w : M) (y : Fin n → M) :
    signs B (prepend w y) = node (signOf (B w w)) + signs B y := by
  rw [signs,Fin.sum_univ_succ]
  rfl

lemma zero_case (hz : ∀ i < n, ∀ j < n, B (x i) (x j) = 0) :
    ∃ y : Fin n → M, SameSpan x y ∧ Orthogonal B y ∧ signs B y = 0 := by
  refine ⟨fun i => x i,fun _ => ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩,
    fun i j _ => hz _ i.isLt _ j.isLt,Finset.sum_eq_zero fun i _ => ?_⟩
  rw [hz _ i.isLt _ i.isLt]
  norm_num [node,signOf]

theorem inertia_spec (hs : ∀ a b, B a b = B b a) (h : Gram v A B x n) (k : ℤ → QF) :
    ∃ y : Fin n → M, SameSpan x y ∧ Orthogonal B y ∧
      (inertia n A k).eval v = (k (signs B y)).eval v := by
  induction n generalizing A x k with
  | zero =>
    obtain ⟨y,hy,ho,he⟩ := zero_case (B := B) (x := x) (n := 0) (by simp)
    exact ⟨y,hy,ho,by rw [he]; rfl⟩
  | succ n ih =>
    rw [inertia_step,h.len]
    rcases pick_spec (nextPivot A n k) h.valid with ⟨ha,he⟩|⟨i,j,hit,he⟩
    · have hz (a : ℕ) (ha' : a < n+1) (b : ℕ) (hb : b < n+1) : B (x a) (x b) = 0 :=
        (h.entry a ha' b hb).symm.trans (ha _ ha' _ hb)
      obtain ⟨y,hy,ho,hyz⟩ := zero_case hz
      exact ⟨y,hy,ho,by rw [hyz]; exact he⟩
    · obtain ⟨hv,ha,hn⟩ := pivot_spec hs h hit
      let s := node (signOf (B (axis x i j) (axis x i j)))
      have sn : s ≠ 0 := by
        rcases lt_or_gt_of_ne hn with ht|ht
        · norm_num [s,node,signOf,ht]
        · norm_num [s,node,signOf,ht.not_gt,ht.ne']
      obtain ⟨y,hy,ho,hk⟩ := ih (gram_step hs h hit) (fun r => k (s+r))
      refine ⟨prepend (axis x i j) y,prepend_span hit.1 hit.2.1 hy,prepend_ortho hs hn hy ho,?_⟩
      rw [he,nextPivot,fsign_eval v _ hv,ha,signs_cons]
      simp only [show node (signOf (B (axis x i j) (axis x i j))) = s from rfl,
        sn,↓reduceIte,h.len]
      exact hk

end Row31.Hermite.Sym
end
