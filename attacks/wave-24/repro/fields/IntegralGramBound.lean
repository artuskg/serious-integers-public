import CubicEmbeddingIndex

noncomputable section
namespace EmbeddingIndex
open Matrix Equiv.Perm ClassGroupsAndFields.CountingFields
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem lift_unit {p : ℕ} [Fact p.Prime] (V : Matrix ι ι (ZMod p)) (hv : IsUnit V) :
    ∃ B : Matrix ι ι ℤ, (Int.castRingHom (ZMod p)).mapMatrix B = V ∧ ¬(p : ℤ) ∣ B.det := by
  choose b hb using fun i j => ZMod.intCast_surjective (V i j)
  let B := Matrix.of b
  have he : (Int.castRingHom (ZMod p)).mapMatrix B = V := by
    ext i j
    exact hb i j
  refine ⟨B, he, fun h => ?_⟩
  have hz : (Int.castRingHom (ZMod p)) B.det = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [RingHom.map_det, he] at hz
  exact ((Matrix.isUnit_iff_isUnit_det V).mp hv).ne_zero hz

private theorem cols_dvd {r n : ℕ} (A : Matrix ι ι ℤ) (e : ι ≃ Fin r ⊕ Fin n)
    (p : ℕ) (h : ∀ i j, (p : ℤ) ∣ A i (e.symm (.inr j))) :
    (p : ℤ) ^ n ∣ A.det := by
  rw [← Matrix.det_submatrix_equiv_self e.symm A, Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  simpa only [Matrix.submatrix_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ : Fin n => (p : ℤ))
      (fun j => A (e.symm (σ (.inr j))) (e.symm (.inr j))) (fun j _ => h _ j))

theorem rank_defect_dvd (A : Matrix ι ι ℤ) (p : ℕ) [hp : Fact p.Prime] :
    (p : ℤ) ^ (Fintype.card ι - ((Int.castRingHom (ZMod p)).mapMatrix A).rank) ∣ A.det := by
  let f := Int.castRingHom (ZMod p)
  obtain ⟨V,U,e,hv,hu,hn⟩ := Matrix.exists_rank_normal_form (f.mapMatrix A)
  obtain ⟨B,hB,hb⟩ := lift_unit V hv
  obtain ⟨C,hC,hc⟩ := lift_unit U hu
  have hpri := Nat.prime_iff_prime_int.mp hp.out
  apply hpri.pow_dvd_of_dvd_mul_left _ hb
  apply hpri.pow_dvd_of_dvd_mul_right _ hc
  rw [← Matrix.det_mul, ← Matrix.det_mul]
  apply cols_dvd _ e
  intro i j
  have he : f.mapMatrix (B * A * C) = (fromBlocks 1 0 0 0).submatrix e e := by
    rw [map_mul, map_mul, show f.mapMatrix B = V from hB, show f.mapMatrix C = U from hC]
    exact hn
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change f.mapMatrix (B * A * C) i (e.symm (.inr j)) = 0
  rw [he, submatrix_apply, Equiv.apply_symm_apply]
  cases e i <;> rfl

theorem rank_base_change_le {k L : Type} [Field k] [Field L] (f : k →+* L)
    (A : Matrix ι ι k) : A.rank ≤ (f.mapMatrix A).rank := by
  obtain ⟨V,U,e,_,_,hn⟩ := Matrix.exists_rank_normal_form A
  let g := fun i : Fin A.rank => e.symm (.inl i)
  have hid : (f.mapMatrix (V * A * U)).submatrix g g = 1 := by
    ext i j
    simp [hn, RingHom.mapMatrix_apply, g, Matrix.one_apply, apply_ite f]
  have hle := (f.mapMatrix (V * A * U)).rank_submatrix_le g g
  rw [hid, Matrix.rank_one, Fintype.card_fin, map_mul, map_mul] at hle
  exact hle.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

theorem integral_defect {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Matrix ι ι ℤ) :
    (p : ℤ) ^ (Fintype.card ι - ((Int.castRingHom k).mapMatrix A).rank) ∣ A.det := by
  let f : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have he : f.mapMatrix ((Int.castRingHom (ZMod p)).mapMatrix A) =
      (Int.castRingHom k).mapMatrix A := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  have hle := rank_base_change_le f ((Int.castRingHom (ZMod p)).mapMatrix A)
  rw [he] at hle
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hle _)).trans (rank_defect_dvd A p)

private theorem moved_images {α : Type} [DecidableEq α] (f : Equiv.Perm ι)
    (v : ι → α) (h : ∀ i, v (f i) = v i) :
    (f.support.image v).card ≤ f.cycleType.card := by
  let S := f.support.image v
  have hex (x : S) : ∃ i ∈ f.support, v i = x.val := Finset.mem_image.mp x.property
  choose a ha hva using hex
  let b : S → f.cycleFactorsFinset := fun x =>
    ⟨f.cycleOf (a x), cycleOf_mem_cycleFactorsFinset_iff.mpr (ha x)⟩
  have hinj : Function.Injective b := by
    intro x y hxy
    have hsame := (sameCycle_iff_cycleOf_eq_of_mem_support (ha x) (ha y)).mpr
      (congrArg Subtype.val hxy)
    obtain ⟨n,_,_,hn⟩ := hsame.exists_pow_eq f
    have hpow (m : ℕ) : v ((f ^ m) (a x)) = v (a x) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    apply Subtype.ext
    rw [← hva x, ← hva y, ← hn, hpow]
  have hc := Fintype.card_le_of_injective b hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  rw [cycleType_def, Multiset.card_map]
  exact hc

theorem index_rank {k : Type} [Field k] (K : Subfields) (σ : Aut)
    (V : Matrix (Emb K) (Emb K) k) (h : ∀ s, V.row (action K σ s) = V.row s) :
    index K σ ≤ Fintype.card (Emb K) - (Vᵀ * V).rank := by
  let f := action K σ
  have hu : (Set.range V.row).toFinset ⊆
      f.support.image V.row ∪ f.supportᶜ.image V.row := by
    intro w hw
    obtain ⟨s, rfl⟩ := Set.mem_toFinset.mp hw
    by_cases hs : s ∈ f.support
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hs))
  have hr := rank_mul_le_right Vᵀ V
  rw [rank_eq_finrank_span_row V] at hr
  have hi := (((hr.trans (finrank_span_le_card _)).trans (Finset.card_le_card hu)).trans
    (Finset.card_union_le _ _)).trans (Nat.add_le_add (moved_images f V.row h) Finset.card_image_le)
  rw [Finset.card_compl] at hi
  have hl := f.support.card_le_univ
  rw [index_support]
  change f.support.card - f.cycleType.card ≤ _
  omega
end EmbeddingIndex
