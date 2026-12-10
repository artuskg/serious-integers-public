import Mathlib
import SzpiroConjectureSharp
import SzpiroConjecture
import AbcInequalityFields
import AbcInequalityRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-
Obstruction certificate for the W8-04 specification as written.
Status: uncompiled; no Lean executable was available during authoring.
This file establishes a singular counterexample to the wild bounds when
the hypothesis W.Δ ≠ 0 is omitted. It does not establish the requested R10
reduction, integrability theorem, or Tamagawa divisor theorem.
-/

namespace W8_04_Obstruction

def singularWitness : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -3888
  a₆ := 93312

def invariantGcd (W : WeierstrassCurve ℤ) : ℕ :=
  Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)

theorem singularWitness_invariants :
    singularWitness.Δ = 0 ∧
    singularWitness.c₄ = 186624 ∧
    singularWitness.c₆ = -80621568 := by
  decide

theorem singularWitness_globallyMinimal :
    SzpiroConjectureSharp.Corollaries.IsGloballyMinimal singularWitness := by
  unfold SzpiroConjectureSharp.Corollaries.IsGloballyMinimal
  intro C W' hmodel
  have hd : singularWitness.Δ = 0 := singularWitness_invariants.1
  simpa only [hd, abs_zero] using (abs_nonneg W'.Δ)

theorem singularWitness_gcd :
    invariantGcd singularWitness = 2 ^ 24 * 3 ^ 18 := by
  decide

theorem singularWitness_exact_prime_powers :
    (2 ^ 24 ∣ invariantGcd singularWitness) ∧
    ¬ (2 ^ 25 ∣ invariantGcd singularWitness) ∧
    (3 ^ 18 ∣ invariantGcd singularWitness) ∧
    ¬ (3 ^ 19 ∣ invariantGcd singularWitness) := by
  decide

theorem no_uniform_two_bound_without_disc :
    ¬ (∀ W : WeierstrassCurve ℤ,
      SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W →
      W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      ¬ (2 ^ 22 ∣ invariantGcd W)) := by
  intro h
  exact h singularWitness singularWitness_globallyMinimal
    (by decide) (by decide) (by decide)

theorem no_uniform_three_bound_without_disc :
    ¬ (∀ W : WeierstrassCurve ℤ,
      SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W →
      W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      ¬ (3 ^ 17 ∣ invariantGcd W)) := by
  intro h
  exact h singularWitness singularWitness_globallyMinimal
    (by decide) (by decide) (by decide)

theorem squarefree_k1_extremum_lt_constant :
    (4 : ℚ) / 2 * (4 / 3) < 4 := by
  norm_num

theorem squarefree_k2_squared_extremum_lt_constant :
    (4 : ℕ) ^ 12 < 256 ^ 2 * (2 * 3 * 5 * 7 * 11 * 13) := by
  norm_num

#print axioms singularWitness_invariants
#print axioms singularWitness_globallyMinimal
#print axioms singularWitness_gcd
#print axioms singularWitness_exact_prime_powers
#print axioms no_uniform_two_bound_without_disc
#print axioms no_uniform_three_bound_without_disc
#print axioms squarefree_k1_extremum_lt_constant
#print axioms squarefree_k2_squared_extremum_lt_constant

end W8_04_Obstruction
