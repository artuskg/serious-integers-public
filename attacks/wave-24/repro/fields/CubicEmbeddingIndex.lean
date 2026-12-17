import Frozen

noncomputable section
namespace EmbeddingIndex
open ClassGroupsAndFields.CountingFields Module Equiv Equiv.Perm
open scoped Classical

abbrev Ω := AlgebraicClosure ℚ
abbrev Aut := Ω ≃ₐ[ℚ] Ω
abbrev Emb (K : Subfields) := K.1 →ₐ[ℚ] Ω
abbrev action (K : Subfields) (σ : Aut) : Perm (Emb K) :=
  AlgEquiv.arrowCongr AlgEquiv.refl σ

theorem emb_count (K : Subfields) : Fintype.card (Emb K) = finrank ℚ K.1 :=
  AlgHom.card ℚ K.1 Ω

theorem extend (K : Subfields) (s : Emb K) : ∃ σ : Aut, action K σ K.1.val = s := by
  refine ⟨AlgEquiv.ofBijective (s.liftNormal Ω)
    (AlgHom.normal_bijective ℚ Ω Ω _), ?_⟩
  ext x
  exact s.liftNormal_commutes Ω x

theorem index_support (K : Subfields) (σ : Aut) :
    index K σ = (action K σ).support.card - (action K σ).cycleType.card := by
  let f := action K σ
  change (f.cycleType.map (fun n => n - 1)).sum = _
  rw [Multiset.sum_map_tsub (f := fun n => n) (g := fun _ => 1) f.cycleType
    (fun _ h => (Nat.le_succ 1).trans (two_le_of_mem_cycleType h))]
  simp [sum_cycleType, f]

theorem index_bounds (K : Subfields) (σ : Aut) (h : action K σ ≠ 1) :
    0 < index K σ ∧ index K σ < (action K σ).support.card := by
  rw [index_support]
  have h₁ := card_cycleType_pos.mpr h
  have h₂ : (action K σ).cycleType.card • (2 : ℕ) ≤ (action K σ).cycleType.sum :=
    Multiset.card_nsmul_le_sum (fun _ hx => two_le_of_mem_cycleType hx)
  rw [sum_cycleType, smul_eq_mul] at h₂
  omega

theorem positive_below_degree (K : Subfields) (hd : 1 < finrank ℚ K.1) :
    ∃ σ : Aut, 0 < index K σ ∧ index K σ < finrank ℚ K.1 := by
  rw [← emb_count] at hd ⊢
  obtain ⟨s, hs⟩ := Fintype.exists_ne_of_one_lt_card hd K.1.val
  obtain ⟨σ, hσ⟩ := extend K s
  have hn : action K σ ≠ 1 := fun he => hs (by rw [← hσ, he]; rfl)
  obtain ⟨hp, hu⟩ := index_bounds K σ hn
  exact ⟨σ, hp, hu.trans_le (Finset.card_le_univ _)⟩

theorem cubic_range (K : Subfields) (hd : finrank ℚ K.1 = 3)
    (σ : Aut) (h : action K σ ≠ 1) : index K σ = 1 ∨ index K σ = 2 := by
  obtain ⟨hp, hu⟩ := index_bounds K σ h
  have hc := (action K σ).support.card_le_univ
  rw [emb_count, hd] at hc
  omega

theorem indexed_empty (X : ℝ) (a : ℕ) (ha : 3 ≤ a) : Frozen.indexed X a = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro K hm
  have hd : finrank ℚ K.1 = 3 := hm.1.1
  obtain ⟨σ, hp, hu⟩ := positive_below_degree K (by omega)
  have := hm.2 σ
  omega

theorem cubic_empty (X : ℝ) : Frozen.indexed X 3 = ∅ := indexed_empty X 3 le_rfl

theorem cubic_tail (X : ℝ) : (Frozen.indexed X 3).ncard = 0 := by
  rw [cubic_empty, Set.ncard_empty]

theorem cubic_two_normal (K : Subfields) (hd : finrank ℚ K.1 = 3) :
    (∀ σ, index K σ = 0 ∨ 2 ≤ index K σ) ↔ Normal ℚ K.1 := by
  have hc : Fintype.card (Emb K) = 3 := (emb_count K).trans hd
  constructor
  · intro h
    apply IntermediateField.normal_iff_forall_fieldRange_le.mpr
    intro s y hy
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hy
    apply (show IntermediateField.fixedField K.1.fixingSubgroup ≤ K.1 from
      (InfiniteGalois.fixedField_fixingSubgroup K.1).le)
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    have hv : action K σ K.1.val = K.1.val := by
      ext z
      exact (K.1.mem_fixingSubgroup_iff σ).mp hσ _ z.property
    have he : action K σ = 1 := by
      by_contra hn
      have hlt : (action K σ).support.card < Fintype.card (Emb K) := by
        apply (Finset.card_lt_iff_ne_univ _).mpr
        intro hu
        exact (mem_support.mp (show K.1.val ∈ (action K σ).support by
          rw [hu]; exact Finset.mem_univ _)) hv
      have := h σ
      have hb := index_bounds K σ hn
      omega
    exact DFunLike.congr_fun (Equiv.Perm.ext_iff.mp he s) x
  · intro h σ
    by_cases he : action K σ = 1
    · left
      rw [index_support, he, support_one, Finset.card_empty, Nat.zero_sub]
    right
    have hu : (action K σ).support = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro s
      apply mem_support.mpr
      intro hs
      apply he
      apply Equiv.Perm.ext
      intro t
      ext x
      have ht : t x ∈ s.fieldRange := by
        apply (t.fieldRange_of_normal.trans s.fieldRange_of_normal.symm).le
        exact AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.mp ht
      change σ (t x) = t x
      rw [← hz]
      exact DFunLike.congr_fun hs z
    have h₂ : (action K σ).cycleType.card • (2 : ℕ) ≤ (action K σ).cycleType.sum :=
      Multiset.card_nsmul_le_sum (fun _ hx => two_le_of_mem_cycleType hx)
    rw [sum_cycleType, smul_eq_mul, hu, Finset.card_univ, hc] at h₂
    rw [index_support, hu, Finset.card_univ, hc]
    omega

theorem cubic_two (X : ℝ) :
    Frozen.indexed X 2 =
      {K | K ∈ Frozen.cubic X ∧ IsGalois ℚ K.1 ∧ IsCyclic (K.1 ≃ₐ[ℚ] K.1)} := by
  ext K
  constructor
  · intro h
    have hd : finrank ℚ K.1 = 3 := h.1.1
    have hn := (cubic_two_normal K hd).mp h.2
    have hg : IsGalois ℚ K.1 := IsGalois.mk
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact ⟨h.1, hg, isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank ℚ K.1).trans hd)⟩
  · rintro ⟨h, hg, _⟩
    exact ⟨h, (cubic_two_normal K h.1).mpr hg.to_normal⟩
end EmbeddingIndex
