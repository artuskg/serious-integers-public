import Mathlib
import SzpiroConjectureSharp
import AbcInequalityRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
W9-04 audit against the unchanged December 8 statements archive.
Uncompiled source: the local environment has no Lean installation.
The requested type-II ceilings are refuted below. This module does not
assert closure of the remaining E09-Joint implications.
-/

namespace DirectArrowW9E09

open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem two_sq_not_dvd_two :
    ¬ (2 : ℤ_[2]) ^ 2 ∣ (2 : ℤ_[2]) := by
  intro h
  obtain ⟨z, hz⟩ := h
  have hzle : ‖z‖ ≤ (1 : ℝ) := PadicInt.norm_le_one z
  have hp : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 2))
  have hn := congrArg (fun t : ℤ_[2] => ‖t‖) hz
  rw [norm_mul, norm_pow, hp] at hn
  norm_num at hn
  nlinarith

private theorem three_sq_not_dvd_three :
    ¬ (3 : ℤ_[3]) ^ 2 ∣ (3 : ℤ_[3]) := by
  intro h
  obtain ⟨z, hz⟩ := h
  have hzle : ‖z‖ ≤ (1 : ℝ) := PadicInt.norm_le_one z
  have hp : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 3))
  have hn := congrArg (fun t : ℤ_[3] => ‖t‖) hz
  rw [norm_mul, norm_pow, hp] at hn
  norm_num at hn
  nlinarith

private theorem two_not_dvd_one : ¬ (2 : ℤ_[2]) ∣ 1 := by
  rintro ⟨z, hz⟩
  apply two_sq_not_dvd_two
  refine ⟨z, ?_⟩
  linear_combination (2 : ℤ_[2]) * hz

private theorem three_not_dvd_one : ¬ (3 : ℤ_[3]) ∣ 1 := by
  rintro ⟨z, hz⟩
  apply three_sq_not_dvd_three
  refine ⟨z, ?_⟩
  linear_combination (3 : ℤ_[3]) * hz

noncomputable def typeIITwo : WeierstrassCurve ℤ_[2] := ⟨0, 1, 0, 2, 2⟩
noncomputable def typeIIThree : WeierstrassCurve ℤ_[3] := ⟨0, 0, 0, 0, 3⟩

theorem typeIITwo_isTateForm : IsTateForm typeIITwo .typeII := by
  change HasCuspAtOrigin typeIITwo ∧ ¬ (2 : ℤ_[2]) ^ 2 ∣ (2 : ℤ_[2])
  refine ⟨?_, two_sq_not_dvd_two⟩
  change (2 : ℤ_[2]) ∣ 0 ∧ (2 : ℤ_[2]) ∣ 2 ∧
    (2 : ℤ_[2]) ∣ 2 ∧ (2 : ℤ_[2]) ∣ (0 ^ 2 + 4 * 1)
  refine ⟨dvd_zero _, dvd_rfl, dvd_rfl, 2, ?_⟩
  norm_num

theorem typeIIThree_isTateForm : IsTateForm typeIIThree .typeII := by
  change HasCuspAtOrigin typeIIThree ∧ ¬ (3 : ℤ_[3]) ^ 2 ∣ (3 : ℤ_[3])
  refine ⟨?_, three_sq_not_dvd_three⟩
  change (3 : ℤ_[3]) ∣ 0 ∧ (3 : ℤ_[3]) ∣ 0 ∧
    (3 : ℤ_[3]) ∣ 3 ∧ (3 : ℤ_[3]) ∣ (0 ^ 2 + 4 * 0)
  refine ⟨dvd_zero _, dvd_zero _, dvd_rfl, 0, ?_⟩
  norm_num

theorem typeIITwo_disc : typeIITwo.Δ = -(1152 : ℤ_[2]) := by
  norm_num [typeIITwo, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem typeIIThree_disc : typeIIThree.Δ = -(3888 : ℤ_[3]) := by
  norm_num [typeIIThree, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem typeIITwo_disc_ne_zero : typeIITwo.Δ ≠ 0 := by
  rw [typeIITwo_disc]
  norm_num

theorem typeIIThree_disc_ne_zero : typeIIThree.Δ ≠ 0 := by
  rw [typeIIThree_disc]
  norm_num

theorem typeIITwo_seventh_power_dvd : (2 : ℤ_[2]) ^ 7 ∣ typeIITwo.Δ := by
  refine ⟨-9, ?_⟩
  rw [typeIITwo_disc]
  norm_num

theorem typeIIThree_fifth_power_dvd : (3 : ℤ_[3]) ^ 5 ∣ typeIIThree.Δ := by
  refine ⟨-16, ?_⟩
  rw [typeIIThree_disc]
  norm_num

theorem typeIITwo_eighth_power_not_dvd :
    ¬ (2 : ℤ_[2]) ^ 8 ∣ typeIITwo.Δ := by
  rintro ⟨z, hz⟩
  rw [typeIITwo_disc] at hz
  have hmul : (128 : ℤ_[2]) * (2 * z + 9) = 0 := by
    linear_combination -hz
  have hlin : 2 * z + 9 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  apply two_not_dvd_one
  refine ⟨-z - 4, ?_⟩
  linear_combination hlin

theorem typeIIThree_sixth_power_not_dvd :
    ¬ (3 : ℤ_[3]) ^ 6 ∣ typeIIThree.Δ := by
  rintro ⟨z, hz⟩
  rw [typeIIThree_disc] at hz
  have hmul : (243 : ℤ_[3]) * (3 * z + 16) = 0 := by
    linear_combination -hz
  have hlin : 3 * z + 16 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  apply three_not_dvd_one
  refine ⟨-z - 5, ?_⟩
  linear_combination hlin

theorem typeII_two_requested_ceiling_false :
    ¬ (∀ W : WeierstrassCurve ℤ_[2], IsTateForm W .typeII →
      ¬ (2 : ℤ_[2]) ^ 5 ∣ W.Δ) := by
  intro h
  apply h typeIITwo typeIITwo_isTateForm
  refine ⟨-36, ?_⟩
  rw [typeIITwo_disc]
  norm_num

theorem typeII_three_requested_ceiling_false :
    ¬ (∀ W : WeierstrassCurve ℤ_[3], IsTateForm W .typeII →
      ¬ (3 : ℤ_[3]) ^ 4 ∣ W.Δ) := by
  intro h
  apply h typeIIThree typeIIThree_isTateForm
  refine ⟨-48, ?_⟩
  rw [typeIIThree_disc]
  norm_num

theorem isTateForm_typeI_disc_ne_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (h : IsTateForm W (.typeI n)) : W.Δ ≠ 0 := by
  intro hz
  apply h.2.1
  rw [hz]
  exact dvd_zero _

/-- The exact power-divisibility order is part of the literal type-I branch. -/
theorem isTateForm_typeI_disc_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (h : IsTateForm W (.typeI n)) :
    (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ := by
  exact ⟨h.1, h.2.1⟩

/-- A witness gives the Ogg upper inequality once its component count fits. -/
theorem conductorExponent_add_components_le_of_tateForm
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol)
    (hmodel : IsModelOf W E) (htate : IsTateForm W κ)
    (hcount : κ.componentCount ≤ W.Δ.valuation + 1) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 := by
  have hmem : W.Δ.valuation + 1 - κ.componentCount ∈ oggValues E := by
    refine ⟨W, κ, hmodel, htate, ?_⟩
    omega
  have hle : conductorExponent E ≤ W.Δ.valuation + 1 - κ.componentCount :=
    Nat.sInf_le hmem
  omega

/-- Type II always supplies a literal Ogg witness for any model of that type. -/
theorem oggValues_nonempty_of_typeII
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p])
    (hmodel : IsModelOf W E) (htate : IsTateForm W .typeII) :
    (oggValues E).Nonempty := by
  refine ⟨W.Δ.valuation, W, .typeII, hmodel, htate, ?_⟩
  rfl

/-- This is the tame arithmetic step; the geometric hypotheses are separate. -/
theorem tame_exponent_arithmetic (A B r f : ℕ)
    (hminimal : A < 4 ∨ B < 6) (hr : r ≤ 1) (hf : 2 ≤ f) :
    min (3 * A) (2 * B) + r ≤ A + B + f := by
  omega

/-- Covers all natural exponent pairs, not a bounded enumeration. -/
theorem wild_two_exponent_arithmetic (A B r f : ℕ)
    (hg : min (3 * A) (2 * B) ≤ 21) (hr : r ≤ 1) (hf : 2 ≤ f) :
    min (3 * A) (2 * B) + r ≤ A + B + f + 2 := by
  omega

/-- At 3 the stated ceiling needs only a positive conductor exponent. -/
theorem wild_three_exponent_arithmetic (A B r f : ℕ)
    (hg : min (3 * A) (2 * B) ≤ 16) (hr : r ≤ 1) (hf : 1 ≤ f) :
    min (3 * A) (2 * B) + r ≤ A + B + f + 2 := by
  omega

/-- Exactly these pairs need more than f = 1 when r = 1 at p = 2. -/
theorem wild_two_pairs_requiring_two (A B : ℕ)
    (hg : min (3 * A) (2 * B) ≤ 21) :
    (A + B + 3 < min (3 * A) (2 * B) + 1) ↔
      (A = 6 ∧ B = 9) ∨ (A = 7 ∧ B = 10) ∨ (A = 7 ∧ B = 11) := by
  omega

/-- Exactly these pairs need a positive f when r = 1 at p = 3. -/
theorem wild_three_pairs_requiring_positive (A B : ℕ)
    (hg : min (3 * A) (2 * B) ≤ 16) :
    (A + B + 2 < min (3 * A) (2 * B) + 1) ↔
      (A = 4 ∧ B = 6) ∨ (A = 5 ∧ B = 7) ∨
      (A = 5 ∧ B = 8) ∨ (A = 6 ∧ B = 8) := by
  omega

/-- The exact exceptional identity; no minimality or abc is needed. -/
theorem exceptional_c4_identity (W : WeierstrassCurve ℤ)
    (h4 : W.c₄ = 0) : 1728 * |W.Δ| = W.c₆ ^ 2 := by
  have hrel := W.c_relation
  rw [h4] at hrel
  have hnonpos : W.Δ ≤ 0 := by
    nlinarith [sq_nonneg W.c₆]
  rw [abs_of_nonpos hnonpos]
  nlinarith

/-- The other exact exceptional identity. -/
theorem exceptional_c6_identity (W : WeierstrassCurve ℤ)
    (h6 : W.c₆ = 0) : 1728 * |W.Δ| = |W.c₄| ^ 3 := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 := by
    simpa only [h6, zero_pow (by decide : 2 ≠ 0), sub_zero] using W.c_relation
  calc
    1728 * |W.Δ| = |1728 * W.Δ| := by
      rw [abs_mul]
      norm_num
    _ = |W.c₄ ^ 3| := congrArg abs hrel
    _ = |W.c₄| ^ 3 := abs_pow _ _

theorem exceptional_c4_max (W : WeierstrassCurve ℤ)
    (h4 : W.c₄ = 0) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) = W.c₆ ^ 2 := by
  rw [exceptional_c4_identity W h4, h4]
  simp only [abs_zero, zero_pow (by decide : 3 ≠ 0),
    max_eq_right (sq_nonneg W.c₆), max_self]

theorem exceptional_c6_max (W : WeierstrassCurve ℤ)
    (h6 : W.c₆ = 0) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) = |W.c₄| ^ 3 := by
  rw [exceptional_c6_identity W h6, h6]
  simp only [zero_pow (by decide : 2 ≠ 0),
    max_eq_left (pow_nonneg (abs_nonneg W.c₄) 3), max_self]

/-- The literal infimum has an empty-set branch. -/
theorem conductorExponent_eq_zero_iff {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) :
    conductorExponent E = 0 ↔ 0 ∈ oggValues E ∨ oggValues E = ∅ := by
  exact Nat.sInf_eq_zero

theorem conductorExponent_eq_zero_of_empty {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (h : oggValues E = ∅) :
    conductorExponent E = 0 := by
  simp only [conductorExponent, h, Nat.sInf_empty]

/-- Nonemptiness is a necessary part of every positive lower bound. -/
theorem conductorExponent_lower_bound_iff {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (m : ℕ) (hm : 0 < m) :
    m ≤ conductorExponent E ↔
      (oggValues E).Nonempty ∧ ∀ f ∈ oggValues E, m ≤ f := by
  constructor
  · intro h
    refine ⟨Nat.nonempty_of_pos_sInf (lt_of_lt_of_le hm h), ?_⟩
    intro f hf
    exact le_trans h (Nat.sInf_le hf)
  · rintro ⟨hne, hbound⟩
    exact hbound _ (Nat.sInf_mem hne)

theorem conductorExponent_lower_bound_of_tate_witnesses {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (m : ℕ)
    (hne : (oggValues E).Nonempty)
    (hbound : ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol) (f : ℕ),
      IsModelOf W E → IsTateForm W κ →
      f + κ.componentCount = W.Δ.valuation + 1 → m ≤ f) :
    m ≤ conductorExponent E := by
  obtain ⟨W, κ, hmodel, htate, heq⟩ := Nat.sInf_mem hne
  exact hbound W κ _ hmodel htate heq

/-- An algebraic certificate for the good-reduction and I₁ arguments.
The affine equation is explicit, so this lemma does not assume any reduction API. -/
theorem square_dvd_disc_of_singular_affine_point_mod
    {R : Type*} [CommRing R] (W : WeierstrassCurve R) (q x y : R)
    (hcurve : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    (hy : q ∣ 2 * y + W.a₁ * x + W.a₃)
    (hx : q ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) :
    q ^ 2 ∣ W.Δ := by
  rcases hy with ⟨u, hu⟩
  rcases hx with ⟨v, hv⟩
  have ha₆ : W.a₆ = y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      x ^ 3 - W.a₂ * x ^ 2 - W.a₄ * x := by
    linear_combination -hcurve
  have ha₃ : W.a₃ = q * u - 2 * y - W.a₁ * x := by
    linear_combination hu
  have ha₄ : W.a₄ = W.a₁ * y - 3 * x ^ 2 - 2 * W.a₂ * x - q * v := by
    linear_combination -hv
  refine ⟨-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 2 *
      ((W.a₂ + 3 * x) * u ^ 2 + W.a₁ * u * v - v ^ 2) -
      8 * q * (W.a₁ * u - 2 * v) ^ 3 - 27 * q ^ 2 * u ^ 4 +
      9 * q * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) *
        (W.a₁ * u - 2 * v) * u ^ 2, ?_⟩
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [ha₆, ha₃, ha₄]
  ring

theorem no_singular_affine_point_mod_of_square_not_dvd_disc
    {R : Type*} [CommRing R] (W : WeierstrassCurve R) (q x y : R)
    (hcurve : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    (hdisc : ¬ q ^ 2 ∣ W.Δ) :
    ¬ (q ∣ 2 * y + W.a₁ * x + W.a₃ ∧
      q ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by
  rintro ⟨hy, hx⟩
  exact hdisc (square_dvd_disc_of_singular_affine_point_mod W q x y hcurve hy hx)

theorem localIndex_eq_one_of_nonsingularPoints_eq_univ
    {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (h : nonsingularPoints W = Set.univ) : localIndex W = 1 := by
  classical
  unfold localIndex
  rw [h]
  simp

theorem localIndex_le_max_of_nonsingularPoints_eq_univ
    {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (h : nonsingularPoints W = Set.univ) : localIndex W ≤ max 1 n := by
  rw [localIndex_eq_one_of_nonsingularPoints_eq_univ W h]
  exact le_max_left _ _

end DirectArrowW9E09

#print axioms DirectArrowW9E09.typeIITwo_isTateForm
#print axioms DirectArrowW9E09.typeIIThree_isTateForm
#print axioms DirectArrowW9E09.typeIITwo_disc
#print axioms DirectArrowW9E09.typeIIThree_disc
#print axioms DirectArrowW9E09.typeIITwo_disc_ne_zero
#print axioms DirectArrowW9E09.typeIIThree_disc_ne_zero
#print axioms DirectArrowW9E09.typeIITwo_seventh_power_dvd
#print axioms DirectArrowW9E09.typeIIThree_fifth_power_dvd
#print axioms DirectArrowW9E09.typeIITwo_eighth_power_not_dvd
#print axioms DirectArrowW9E09.typeIIThree_sixth_power_not_dvd
#print axioms DirectArrowW9E09.typeII_two_requested_ceiling_false
#print axioms DirectArrowW9E09.typeII_three_requested_ceiling_false
#print axioms DirectArrowW9E09.isTateForm_typeI_disc_ne_zero
#print axioms DirectArrowW9E09.isTateForm_typeI_disc_order
#print axioms DirectArrowW9E09.conductorExponent_add_components_le_of_tateForm
#print axioms DirectArrowW9E09.oggValues_nonempty_of_typeII
#print axioms DirectArrowW9E09.tame_exponent_arithmetic
#print axioms DirectArrowW9E09.wild_two_exponent_arithmetic
#print axioms DirectArrowW9E09.wild_three_exponent_arithmetic
#print axioms DirectArrowW9E09.wild_two_pairs_requiring_two
#print axioms DirectArrowW9E09.wild_three_pairs_requiring_positive
#print axioms DirectArrowW9E09.exceptional_c4_identity
#print axioms DirectArrowW9E09.exceptional_c6_identity
#print axioms DirectArrowW9E09.exceptional_c4_max
#print axioms DirectArrowW9E09.exceptional_c6_max
#print axioms DirectArrowW9E09.conductorExponent_eq_zero_iff
#print axioms DirectArrowW9E09.conductorExponent_eq_zero_of_empty
#print axioms DirectArrowW9E09.conductorExponent_lower_bound_iff
#print axioms DirectArrowW9E09.conductorExponent_lower_bound_of_tate_witnesses
#print axioms DirectArrowW9E09.square_dvd_disc_of_singular_affine_point_mod
#print axioms DirectArrowW9E09.no_singular_affine_point_mod_of_square_not_dvd_disc
#print axioms DirectArrowW9E09.localIndex_eq_one_of_nonsingularPoints_eq_univ
#print axioms DirectArrowW9E09.localIndex_le_max_of_nonsingularPoints_eq_univ
