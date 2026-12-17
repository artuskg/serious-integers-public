import DiscriminantWitness

noncomputable section
namespace EmbeddingIndex
open ClassGroupsAndFields ClassGroupsAndFields.CountingFields NumberField Module
open scoped Classical

def supportProduct (K : Subfields) : ℕ := ∏ p ∈ (discr K.1).natAbs.primeFactors, p

theorem support_spec (K : Subfields) (a : ℕ)
    (h : ∀ σ, index K σ = 0 ∨ a ≤ index K σ) :
    0 < supportProduct K ∧ supportProduct K ^ a ∣ (discr K.1).natAbs ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ supportProduct K := by
  let D := (discr K.1).natAbs
  have hn : D ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K.1)
  refine ⟨Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp), ?_, ?_⟩
  · unfold supportProduct
    rw [← Finset.prod_pow]
    apply dvd_trans _ (Nat.prod_primeFactors_pow_factorization hn).symm.dvd
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨σ,hp₁,hp₂⟩ := discriminant_witness K p (Nat.prime_of_mem_primeFactors hp)
      (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    exact pow_dvd_pow _ (((h σ).resolve_left hp₁.ne').trans hp₂)
  · intro p hp hd
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q)
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd, hn⟩)

theorem sharp_count (d a : ℕ) (ha : 0 < a) (X : ℝ) (hX : 1 ≤ X)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hU : ∀ m : ℕ, 0 < m →
      AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
        (c * (m : ℝ) ^ δ)) :
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
      (c * X ^ ((1 + δ) / (a : ℝ))) := by
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  let Y := X ^ (1 / (a : ℝ))
  have hy : 0 ≤ Y := Real.rpow_nonneg hx.le _
  let I := Finset.Icc 1 ⌊Y⌋₊
  let S : I → Set Subfields := fun m => {K | finrank ℚ K.1 = d ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m.val}
  have hu (m : I) : AtMost (S m) (c * (m.val : ℝ) ^ δ) :=
    hU _ (Finset.mem_Icc.mp m.property).1
  have hf := Set.finite_iUnion (f := S) (fun m => (hu m).1)
  have hs : {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ} ⊆ ⋃ i, S i := by
    rintro K ⟨hdeg,hb,hσ⟩
    obtain ⟨hm,hd,hp⟩ := support_spec K a hσ
    have hd0 := Int.natAbs_pos.mpr (discr_ne_zero K.1)
    have hle : (supportProduct K : ℝ) ≤ Y := by
      unfold Y
      rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hx.le ha',
        Real.rpow_natCast, ← Nat.cast_pow]
      rw [← Frozen.cast_discr] at hb
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hd0 hd)).trans hb
    exact Set.mem_iUnion.mpr ⟨⟨supportProduct K, Finset.mem_Icc.mpr ⟨hm, Nat.le_floor hle⟩⟩,
      hdeg,hp⟩
  refine ⟨hf.subset hs, ?_⟩
  apply (Nat.cast_le.mpr ((Set.ncard_le_ncard hs hf).trans
    (Set.ncard_iUnion_le_of_fintype S))).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : I, c * Y ^ δ := by
      apply Finset.sum_le_sum
      intro m _
      have hm : (m.val : ℝ) ≤ Y :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp m.property).2).trans (Nat.floor_le hy)
      exact (hu m).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hm hδ) hc)
    _ = (⌊Y⌋₊ : ℝ) * (c * Y ^ δ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      simp [I, Nat.card_Icc]
    _ ≤ Y * (c * Y ^ δ) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le hy) (mul_nonneg hc (Real.rpow_nonneg hy _))
    _ = c * X ^ ((1 + δ) / (a : ℝ)) := by
      rw [mul_left_comm, show (1 + δ) / (a : ℝ) = 1 / (a : ℝ) * (1 + δ) by ring,
        Real.rpow_mul hx.le, Real.rpow_add (Real.rpow_pos_of_pos hx _), Real.rpow_one]

theorem count (d a : ℕ) (ha : 0 < a) (X : ℝ) (hX : 1 ≤ X)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hU : ∀ m : ℕ, 0 < m →
      AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
        (c * (m : ℝ) ^ δ)) :
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
      (c * X ^ (1 / (a : ℝ) + δ)) := by
  obtain ⟨hf,hn⟩ := sharp_count d a ha X hX c δ hc hδ hU
  refine ⟨hf, hn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX ?_) hc)⟩
  rw [add_div]
  exact add_le_add_right (div_le_self hδ (by exact_mod_cast ha : (1 : ℝ) ≤ a)) _

open Arithmetic.Variants.ExplicitInequalities in
theorem universal (C : ℕ → ℕ → ℕ) (hU : Torsion.UnramifiedOutsideWith C) :
    Torsion.MalleUpperWith C := by
  intro d a g ha X hX
  exact count d a ha X hX (C d g) (1 / (g + 1 : ℝ)) (Nat.cast_nonneg _) (by positivity) (hU d g)

theorem bounded_degree (C : ℕ → ℕ) (hU : CountingFields.UnramifiedOutsideWith C) :
    CountingFields.MalleUpperWith C := by
  intro g d a hd ha X hX
  exact count d a ha X hX (C g) (1 / (g + 1 : ℝ)) (Nat.cast_nonneg _) (by positivity) (hU g d hd)

end EmbeddingIndex
