import Frozen

open NumberField Module ClassGroupsAndFields.CountingFields

namespace CubicFields

theorem finite_cubic (X : ℝ) : (Frozen.cubic X).Finite := by
  have hf := NumberField.finite_of_discr_bdd (AlgebraicClosure ℚ) ⌊X⌋₊
  apply hf.subset
  intro K hK
  have hn : (discr K.1).natAbs ≤ ⌊X⌋₊ := Nat.le_floor hK.2
  change |discr K.1| ≤ (⌊X⌋₊ : ℤ)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

theorem finite_indexed (X : ℝ) (a : ℕ) : (Frozen.indexed X a).Finite :=
  (finite_cubic X).subset (Frozen.indexed_subset X a)

theorem empty_below_three (X : ℝ) (h : X < 3) : Frozen.cubic X = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro K hK
  have hd : finrank ℚ K.1 = 3 := hK.1
  have ha : (3 : ℤ) ≤ |discr K.1| := NumberField.abs_discr_gt_two (by rw [hd]; decide)
  have hb : (3 : ℝ) ≤ |(discr K.1 : ℝ)| := by exact_mod_cast ha
  rw [← Frozen.cast_discr K] at hb
  exact (not_le_of_gt h) (hb.trans hK.2)

end CubicFields
