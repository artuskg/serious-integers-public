import Mathlib
import statements_only.ClassGroupsAndFields

namespace Tower09

open ClassGroupsAndFields.CountingFields (Subfields AtMost)
open ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants
  (fiveExponentialsConstant towerConst)

def Statement : Prop :=
  ∀ g e : ℕ, e + 4 ≤ (g + 2) ^ 2 → fiveExponentialsConstant e g ≤ towerConst g

def Consumer : Prop :=
  (UnramifiedOutsideWith fiveExponentialsConstant ∧
    MalleUpperWith fiveExponentialsConstant ∧
    ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)) →
  ClassGroupsAndFields.Statement

def Hyp (p : ℕ × ℕ) : Prop := p.2 + 4 ≤ (p.1 + 2) ^ 2

def NontrivialCase (p : ℕ × ℕ) : Prop :=
  1 < p.1 ∧ p.1 < p.2 ∧
    (∃ d l : ℕ, d ≤ p.1 ∧ 0 < l ∧ l ≤ p.1 ∧ p.2 = (d + 1) * l) ∧
    ∀ d l : ℕ, d ≤ p.1 → l ≤ p.1 → (d + 1) * l ≤ p.2

def good : ℕ × ℕ := (3, 12)

def bad : ℕ × ℕ := (3, 22)

theorem argumentBound {g d l : ℕ} (hd : d ≤ g) (hlg : l ≤ g) :
    (d + 1) * l ≤ (g + 1) * g :=
  Nat.mul_le_mul (Nat.add_le_add_right hd 1) hlg

theorem belowMax {g e : ℕ} (he : e ≤ (g + 1) * g) : Hyp (g, e) := by
  change e + 4 ≤ (g + 2) ^ 2
  calc
    e + 4 ≤ (g + 1) * g + 4 := Nat.add_le_add_right he 4
    _ ≤ (g + 1) * g + 4 + 3 * g := Nat.le_add_right _ _
    _ = (g + 2) ^ 2 := by ring

theorem degreeGuard {g d : ℕ} (hd : d ≤ g) : Hyp (g, d) := by
  apply belowMax
  calc
    d = (0 + 1) * d := (one_mul d).symm
    _ ≤ (g + 1) * g := argumentBound (Nat.zero_le g) hd

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨by decide, by decide, ⟨3, 3, by decide, by decide, by decide, rfl⟩, ?_⟩, ?_⟩
  · intro d l hd hl
    exact argumentBound hd hl
  · exact belowMax (g := 3) (e := 12) (by decide)

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  change ¬ (22 + 4 ≤ (3 + 2) ^ 2)
  decide

example : ¬ Hyp bad := excluded

theorem boundary : Hyp (0, 0) ∧ (∀ e : ℕ, Hyp (0, e) → e = 0) ∧
    ¬ ∃ l : ℕ, 0 < l ∧ l ≤ 0 := by
  refine ⟨degreeGuard (Nat.le_refl 0), ?_, ?_⟩
  · intro e he
    change e + 4 ≤ 4 at he
    omega
  · rintro ⟨l, hl, hlg⟩
    exact (not_lt_of_ge hlg) hl

example : Hyp (0, 0) ∧ (∀ e : ℕ, Hyp (0, e) → e = 0) ∧
    ¬ ∃ l : ℕ, 0 < l ∧ l ≤ 0 := boundary

theorem restrictCount {S T : Set Subfields} {x : ℝ}
    (ht : AtMost T x) (hst : S ⊆ T) : AtMost S x := by
  have hf : S.Finite := ht.1.subset hst
  have hn : S.ncard ≤ T.ncard := Set.ncard_le_ncard hst ht.1
  exact ⟨hf, le_trans (Nat.cast_le.mpr hn) ht.2⟩

theorem dvdNatAbs {p : ℕ} {z : ℤ} (hp : (p : ℤ) ∣ z) : p ∣ z.natAbs := by
  obtain ⟨k, hk⟩ := hp
  refine ⟨k.natAbs, ?_⟩
  change z.natAbs = (p : ℤ).natAbs * k.natAbs
  rw [hk, Int.natAbs_mul]

theorem deriveMultiplicity {C : ℕ → ℕ → ℕ} (hu : UnramifiedOutsideWith C) :
    DiscriminantMultiplicityWith C := by
  intro d g D hD
  refine restrictCount (hu d g D hD) ?_
  rintro K ⟨hd, hdisc⟩
  refine ⟨hd, ?_⟩
  intro p _ hp
  rw [← hdisc]
  exact dvdNatAbs hp

theorem deriveNearlyLinear {C : ℕ → ℕ → ℕ} (hm : MalleUpperWith C) :
    NearlyLinearWith C := by
  intro d g X hX
  have hm₁ := hm d 1 g Nat.zero_lt_one X hX
  rw [Nat.cast_one, div_one] at hm₁
  refine restrictCount hm₁ ?_
  rintro K ⟨hd, hx⟩
  exact ⟨hd, hx, fun σ => Nat.eq_zero_or_pos (ClassGroupsAndFields.CountingFields.index K σ)⟩

theorem increaseFactor (h : Statement) {g e : ℕ} (he : Hyp (g, e))
    {x r : ℝ} (hx : 0 ≤ x) :
    (fiveExponentialsConstant e g : ℝ) * x ^ r ≤ (towerConst g : ℝ) * x ^ r := by
  have hc : (fiveExponentialsConstant e g : ℝ) ≤ (towerConst g : ℝ) :=
    Nat.cast_le.mpr (h g e he)
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx r)

theorem liftCount (h : Statement) {g d : ℕ} (hd : d ≤ g)
    {S : Set Subfields} {x r : ℝ} (hx : 0 ≤ x)
    (hs : AtMost S ((fiveExponentialsConstant d g : ℝ) * x ^ r)) :
    AtMost S ((towerConst g : ℝ) * x ^ r) :=
  ⟨hs.1, le_trans hs.2 (increaseFactor h (degreeGuard hd) hx)⟩

theorem adapter : Statement → Consumer := by
  intro h
  rintro ⟨hu, hm, ht⟩
  have hmultiplicity := deriveMultiplicity hu
  have hlinear := deriveNearlyLinear hm
  refine ⟨⟨hu, hmultiplicity, hlinear, hm, ht⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g d hd m hpos
    exact liftCount h hd (Nat.cast_nonneg m) (hu d g m hpos)
  · intro g d hd D hpos
    exact liftCount h hd (Nat.cast_nonneg D) (hmultiplicity d g D hpos)
  · intro g d hd X hX
    exact liftCount h hd (le_trans zero_le_one hX) (hlinear d g X hX)
  · intro g d a hd ha X hX
    exact liftCount h hd (le_trans zero_le_one hX) (hm d a g ha X hX)
  · intro g l hl hlg K _ _ hd
    have hb := ht (Module.finrank ℚ K) l g hl K rfl
    have he := belowMax (argumentBound hd hlg)
    exact le_trans hb (increaseFactor h he (abs_nonneg _))

end Tower09
