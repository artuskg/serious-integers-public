import ErdosSzemeredi

/-! Ordered tuples with repetitions, using exactly the domain of the archive images. -/
open Finset ErdosSzemeredi.Corollaries.SumProduct
open scoped Classical Pointwise
noncomputable section
namespace Row19
variable {F : Type}

def tuples (A : Finset F) (n : ℕ) := Fintype.piFinset fun _ : Fin n => A

theorem card_tuples (A : Finset F) (n : ℕ) : #(tuples A n) = #A ^ n := by
  simp [tuples, Fintype.card_piFinset]

theorem tuples_succ (A : Finset F) (n : ℕ) :
    tuples A (n+1) = (A ×ˢ tuples A n).image (Fin.consEquiv fun _ => F) := by
  ext x
  let e := Fin.consEquiv (n := n) fun _ => F
  rw [mem_image]
  constructor
  · intro hx
    refine ⟨e.symm x, mem_product.mpr ⟨Fintype.mem_piFinset.mp hx 0, ?_⟩, e.apply_symm_apply x⟩
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx i.succ
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    obtain ⟨ha,ht⟩ := mem_product.mp ht
    exact Fintype.mem_piFinset.mpr (Fin.forall_fin_succ.mpr
      ⟨ha, fun i => by simpa [Fin.consEquiv] using Fintype.mem_piFinset.mp ht i⟩)

theorem sum_cons (A : Finset F) (n : ℕ) (f : (Fin (n+1) → F) → ℕ) :
    ∑ x ∈ tuples A (n+1), f x = ∑ a ∈ A, ∑ x ∈ tuples A n, f (Fin.cons a x) := by
  rw [tuples_succ, sum_image (Fin.consEquiv fun _ => F).injective.injOn, sum_product]
  rfl

section Field
variable [Field F]

theorem sum_step (A : Finset F) (n : ℕ) : sums (n+1) A = A + sums n A := by
  change (tuples A (n+1)).image _ = _
  rw [tuples_succ, image_image]
  ext x
  simp [mem_add, sums, tuples, Fin.sum_univ_succ, Fin.consEquiv, Function.comp_def]
  grind

theorem prod_step (A : Finset F) (n : ℕ) : prods (n+1) A = A * prods n A := by
  change (tuples A (n+1)).image _ = _
  rw [tuples_succ, image_image]
  ext x
  simp [mem_mul, prods, tuples, Fin.prod_univ_succ, Fin.consEquiv, Function.comp_def]
  grind

theorem sums_one (A : Finset F) : sums 1 A = A := by
  ext x
  simp [sums, Fintype.mem_piFinset, Fin.forall_fin_one]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨fun _ => x, h, rfl⟩⟩

theorem prods_one (A : Finset F) : prods 1 A = A := by
  ext x
  simp [prods, Fintype.mem_piFinset, Fin.forall_fin_one]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨fun _ => x, h, rfl⟩⟩

theorem sums_nonempty {A : Finset F} (ha : A.Nonempty) (n : ℕ) : (sums n A).Nonempty := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨_, mem_image.mpr ⟨fun _ => x, Fintype.mem_piFinset.mpr (fun _ => hx), rfl⟩⟩

theorem prods_nonempty {A : Finset F} (ha : A.Nonempty) (n : ℕ) : (prods n A).Nonempty := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨_, mem_image.mpr ⟨fun _ => x, Fintype.mem_piFinset.mpr (fun _ => hx), rfl⟩⟩

theorem prods_ne_zero {A : Finset F} (ha : 0 ∉ A) (n : ℕ) : 0 ∉ prods n A := by
  intro h
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  exact prod_ne_zero_iff.mpr (fun i _ e => ha (e ▸ Fintype.mem_piFinset.mp hx i)) he

theorem sums_mono {A B : Finset F} (hab : A ⊆ B) (n : ℕ) : sums n A ⊆ sums n B :=
  image_mono _ (fun _ hx => Fintype.mem_piFinset.mpr fun i => hab (Fintype.mem_piFinset.mp hx i))

theorem prods_mono {A B : Finset F} (hab : A ⊆ B) (n : ℕ) : prods n A ⊆ prods n B :=
  image_mono _ (fun _ hx => Fintype.mem_piFinset.mpr fun i => hab (Fintype.mem_piFinset.mp hx i))

theorem card_sums (A : Finset F) (n : ℕ) : #(sums n A) ≤ #A ^ n :=
  card_image_le.trans (card_tuples A n).le

theorem card_prods (A : Finset F) (n : ℕ) : #(prods n A) ≤ #A ^ n :=
  card_image_le.trans (card_tuples A n).le
end Field
end Row19
