import row31_phasetests.Pivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {M : Type} [AddCommGroup M] [Module ℝ M]
variable {v : ℕ → ℝ} {A : Mat} {n i j : ℕ} {x : ℕ → M} {B : LinearMap.BilinForm ℝ M}

/-- A family in a fixed ambient space. Independence is needed only at the end. -/
structure Gram (v : ℕ → ℝ) (A : Mat) (B : LinearMap.BilinForm ℝ M)
    (x : ℕ → M) (n : ℕ) : Prop where
  len : A.length = n
  valid : ∀ i < n, ∀ j < n, Valid v (atIJ A i j)
  entry : ∀ i < n, ∀ j < n, (atIJ A i j).val v = B (x i) (x j)

def axis (x : ℕ → M) (i j : ℕ) := if i = j then x i else x i + x j
def removeAlong (B : LinearMap.BilinForm ℝ M) (w z : M) := z - (B z w / B w w) • w

lemma col_spec (h : Gram v A B x n) (hi : i < n) (hj : j < n) {k : ℕ} (hk : k < n) :
    Valid v (column A i j k) ∧ (column A i j k).val v = B (x k) (axis x i j) := by
  unfold column axis
  split
  · exact ⟨h.valid _ hk _ hi,h.entry _ hk _ hi⟩
  · exact ⟨(h.valid _ hk _ hi).add (h.valid _ hk _ hj),by
      rw [val_add (h.valid _ hk _ hi) (h.valid _ hk _ hj),h.entry _ hk _ hi,
        h.entry _ hk _ hj,map_add]⟩

lemma pivot_spec (hs : ∀ a b, B a b = B b a) (h : Gram v A B x n) (hit : Hit v A n i j) :
    Valid v (pivot A i j) ∧ (pivot A i j).val v = B (axis x i j) (axis x i j) ∧
      B (axis x i j) (axis x i j) ≠ 0 := by
  obtain ⟨hi,hj,hn,hd⟩ := hit
  rw [h.entry _ hi _ hj] at hn
  obtain ⟨vi,ei⟩ := col_spec h hi hj hi
  obtain ⟨vj,ej⟩ := col_spec h hi hj hj
  by_cases he : i = j
  · subst j
    simpa [pivot,axis,column] using And.intro (h.valid _ hi _ hi)
      (And.intro (h.entry _ hi _ hi) hn)
  · have h₁ := hd he i hi
    have h₂ := hd he j hj
    rw [h.entry _ hi _ hi] at h₁
    rw [h.entry _ hj _ hj] at h₂
    simp only [pivot,he,↓reduceIte]
    refine ⟨vi.add vj,?_,?_⟩
    · rw [val_add vi vj,ei,ej]
      simp [axis,he,map_add]
      ring
    · simp only [axis,he,↓reduceIte,map_add,LinearMap.add_apply,h₁,h₂,hs (x j) (x i)]
      simpa [add_assoc] using off_diagonal hn

variable {w : M}

lemma remove_ortho (hs : ∀ a b, B a b = B b a) (hw : B w w ≠ 0) (z : M) :
    B w (removeAlong B w z) = 0 := by
  rw [removeAlong,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hw,hs,sub_self]

lemma remove_pair (hs : ∀ a b, B a b = B b a) (hw : B w w ≠ 0) (z t : M) :
    B (removeAlong B w z) (removeAlong B w t) = B z t - B z w * B t w / B w w := by
  conv_lhs => arg 1; unfold removeAlong
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,remove_ortho hs hw,smul_zero,
    sub_zero,removeAlong,map_sub,map_smul,smul_eq_mul]
  ring

lemma schur_spec (hs : ∀ a b, B a b = B b a) (h : Gram v A B x n) (hit : Hit v A n i j)
    {k m : ℕ} (hk : k < n) (hm : m < n) :
    let w := axis x i j
    Valid v (schur A i j k m) ∧ (schur A i j k m).val v =
      B (removeAlong B w (x k)) (removeAlong B w (x m)) := by
  obtain ⟨_,he,hn⟩ := pivot_spec hs h hit
  obtain ⟨vk,ek⟩ := col_spec h hit.1 hit.2.1 hk
  obtain ⟨vm,em⟩ := col_spec h hit.1 hit.2.1 hm
  have vr := ((vk.mul vm).mul (valid_inv (he.trans_ne hn))).neg
  have va := h.valid _ hk _ hm
  refine ⟨va.add vr,?_⟩
  rw [schur,val_add va vr,h.entry _ hk _ hm,val_neg,val_mul,val_mul,val_inv,ek,em,he,
    remove_pair hs hn,div_eq_mul_inv,sub_eq_add_neg]

def nextFamily (B : LinearMap.BilinForm ℝ M) (x : ℕ → M) (n i j k : ℕ) :=
  removeAlong B (axis x i j) (x (index (rest n i) k))

lemma gram_step (hs : ∀ a b, B a b = B b a) (h : Gram v A B x (n+1))
    (hit : Hit v A (n+1) i j) :
    Gram v (tableOf (rest (n+1) i) (schur A i j)) B (nextFamily B x (n+1) i j) n := by
  have hl : (rest (n+1) i).length = n := len_rest hit.1
  have aux {k m : ℕ} (hk : k < n) (hm : m < n) := schur_spec hs h hit
    ((mem_rest _).mp (index_mem (l := rest (n+1) i) (hl.symm ▸ hk))).1
    ((mem_rest _).mp (index_mem (l := rest (n+1) i) (hl.symm ▸ hm))).1
  refine ⟨by simp [tableOf,hl],?_,?_⟩
  · intro k hk m hm
    rw [at_table _ (hl.symm ▸ hk) (hl.symm ▸ hm)]
    exact (aux hk hm).1
  · intro k hk m hm
    rw [at_table _ (hl.symm ▸ hk) (hl.symm ▸ hm)]
    exact (aux hk hm).2

end Row31.Hermite.Sym
end
