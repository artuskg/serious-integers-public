import Mathlib
import statements_only.ClassGroupsAndFields

namespace Frozen

open NumberField Module
open ClassGroupsAndFields.CountingFields
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

noncomputable section

-- The arithmetic problem has no field or finiteness assumptions.
structure Input where
  X : ℝ
  g : ℕ
  a : ℕ
  N : ℕ
  n : ℕ → ℕ

def Hyp (p : Input) : Prop :=
  1 ≤ p.X ∧ 0 < p.a ∧
  (p.N : ℝ) ≤ 2 ^ 19 * p.X ∧
  p.n 1 = p.N ∧
  (p.n 2 : ℝ) ≤ 3 * Real.sqrt p.X * (1 + Real.log (Real.sqrt p.X)) ∧
  ∀ k : ℕ, 3 ≤ k → p.n k = 0

def Statement : Prop :=
  ∀ (X : ℝ) (g a N : ℕ) (n : ℕ → ℕ), Hyp ⟨X, g, a, N, n⟩ →
    (N : ℝ) ≤ (fiveExponentialsConstant 3 g : ℝ) * X ^ (1 + 1 / (g + 1 : ℝ)) ∧
    (n a : ℝ) ≤ (fiveExponentialsConstant 3 g : ℝ) *
      X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ))

def profile (N b k : ℕ) : ℕ := if k = 1 then N else if k = 2 then b else 0

theorem profile_tail (N b k : ℕ) (hk : 3 ≤ k) : profile N b k = 0 := by
  simp [profile, show k ≠ 1 by omega, show k ≠ 2 by omega]

def NontrivialCase (p : Input) : Prop :=
  1 < p.X ∧ p.g = 0 ∧ p.a = 2 ∧ 0 < p.n p.a ∧ p.n p.a < p.N

def good : Input := ⟨4, 0, 2, 2, profile 2 1⟩

def bad : Input := { good with a := 3, n := fun k => if k = 3 then 1 else good.n k }

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨by norm_num [NontrivialCase, good, profile], ?_⟩
  refine ⟨by norm_num [good], by norm_num [good], by norm_num [good], rfl, ?_,
    profile_tail 2 1⟩
  have hs : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  change ((1 : ℕ) : ℝ) ≤ 3 * Real.sqrt 4 * (1 + Real.log (Real.sqrt 4))
  rw [hs, Nat.cast_one]
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro h
  have h3 := h.2.2.2.2.2 3 le_rfl
  exact Nat.one_ne_zero h3

example : ¬ Hyp bad := excluded

def edge (a : ℕ) : Input := ⟨1, 0, a, 2 ^ 19, profile (2 ^ 19) 3⟩

theorem boundary : Hyp (edge 1) ∧ Hyp (edge 2) ∧ Hyp (edge 3) ∧ ¬ Hyp (edge 0) ∧
    ((edge 1).N : ℝ) = 2 ^ 19 * (edge 1).X ∧
    ((edge 2).n 2 : ℝ) = 3 * Real.sqrt (edge 2).X * (1 + Real.log (Real.sqrt (edge 2).X)) := by
  have hN : ((2 ^ 19 : ℕ) : ℝ) = 2 ^ 19 * 1 := by norm_num
  have h2 : ((profile (2 ^ 19) 3 2 : ℕ) : ℝ) =
      3 * Real.sqrt 1 * (1 + Real.log (Real.sqrt 1)) := by norm_num [profile]
  have h (a : ℕ) (ha : 0 < a) : Hyp (edge a) :=
    ⟨le_rfl, ha, hN.le, rfl, h2.le, profile_tail _ _⟩
  exact ⟨h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    fun h0 => (lt_irrefl 0) h0.2.1, hN, h2⟩

example : Hyp (edge 1) ∧ Hyp (edge 2) ∧ Hyp (edge 3) ∧ ¬ Hyp (edge 0) ∧
    ((edge 1).N : ℝ) = 2 ^ 19 * (edge 1).X ∧
    ((edge 2).n 2 : ℝ) = 3 * Real.sqrt (edge 2).X * (1 + Real.log (Real.sqrt (edge 2).X)) :=
  boundary

-- Actual embedded subfields. The supplier uses the paper's natural absolute discriminant.
def cubic (X : ℝ) : Set Subfields :=
  {K | finrank ℚ K.1 = 3 ∧ ((discr K.1).natAbs : ℝ) ≤ X}

def indexed (X : ℝ) (a : ℕ) : Set Subfields :=
  {K | K ∈ cubic X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}

def FieldEstimates : Prop :=
  ∀ X : ℝ, 1 ≤ X →
    (cubic X).Finite ∧ ((cubic X).ncard : ℝ) ≤ 2 ^ 19 * X ∧
    ((indexed X 2).ncard : ℝ) ≤ 3 * Real.sqrt X * (1 + Real.log (Real.sqrt X)) ∧
    (indexed X 3).ncard = 0

def Consumer : Prop :=
  FieldEstimates →
    (∀ (g : ℕ) (X : ℝ), 1 ≤ X →
      AtMost {K | finrank ℚ K.1 = 3 ∧ |(discr K.1 : ℝ)| ≤ X}
        (fiveExponentialsConstant 3 g * X ^ (1 + 1 / (g + 1 : ℝ)))) ∧
    (∀ a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
      AtMost {K | finrank ℚ K.1 = 3 ∧ |(discr K.1 : ℝ)| ≤ X ∧
          ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
        (fiveExponentialsConstant 3 g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ))))

theorem cast_discr (K : Subfields) : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem cubic_archive (X : ℝ) :
    cubic X = {K : Subfields | finrank ℚ K.1 = 3 ∧ |(discr K.1 : ℝ)| ≤ X} := by
  ext K
  simp only [cubic, Set.mem_ofPred_eq, cast_discr]

theorem indexed_archive (X : ℝ) (a : ℕ) :
    indexed X a = {K : Subfields | finrank ℚ K.1 = 3 ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ} := by
  ext K
  simp only [indexed, cubic_archive, Set.mem_ofPred_eq, and_assoc]

theorem indexed_subset (X : ℝ) (a : ℕ) : indexed X a ⊆ cubic X :=
  fun _ h => h.1

theorem indexed_one (X : ℝ) : indexed X 1 = cubic X := by
  refine Set.Subset.antisymm (indexed_subset X 1) ?_
  intro K hK
  refine ⟨hK, fun σ => ?_⟩
  exact or_iff_not_imp_left.mpr Nat.one_le_iff_ne_zero.mpr

theorem indexed_anti (X : ℝ) {a b : ℕ} (hab : a ≤ b) : indexed X b ⊆ indexed X a := by
  intro K hK
  exact ⟨hK.1, fun σ => (hK.2 σ).imp_right (le_trans hab)⟩

theorem field_input (s : FieldEstimates) (X : ℝ) (hX : 1 ≤ X) (g a : ℕ) (ha : 0 < a) :
    Hyp ⟨X, g, a, (cubic X).ncard, fun k => (indexed X k).ncard⟩ := by
  obtain ⟨hf, hN, h2, h3⟩ := s X hX
  refine ⟨hX, ha, hN, congrArg Set.ncard (indexed_one X), h2, ?_⟩
  intro k hk
  have hf3 := hf.subset (indexed_subset X 3)
  exact Nat.eq_zero_of_le_zero ((Set.ncard_le_ncard (indexed_anti X hk) hf3).trans h3.le)

theorem adapter : Statement → Consumer := by
  intro arith s
  constructor
  · intro g X hX
    rw [← cubic_archive]
    exact ⟨(s X hX).1, (arith X g 1 _ _ (field_input s X hX g 1 Nat.one_pos)).1⟩
  · intro a g ha X hX
    rw [← indexed_archive]
    exact ⟨(s X hX).1.subset (indexed_subset X a),
      (arith X g a _ _ (field_input s X hX g a ha)).2⟩

end

end Frozen
