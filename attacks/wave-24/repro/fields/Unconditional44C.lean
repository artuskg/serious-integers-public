import Proof
import CubicIntegralReduction

namespace Row09Unconditional44C
open ClassGroupsAndFields.CountingFields
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem cubic_nearly_linear_and_malle :
    (∀ (g : ℕ) (X : ℝ), 1 ≤ X →
      AtMost {K : Subfields | Module.finrank ℚ K.1 = 3 ∧ |(NumberField.discr K.1 : ℝ)| ≤ X}
        ((fiveExponentialsConstant 3 g : ℝ) * X ^ ((1 : ℝ) + 1 / ((g : ℝ) + 1)))) ∧
    (∀ (a g : ℕ), 0 < a → ∀ (X : ℝ), 1 ≤ X →
      AtMost {K : Subfields | Module.finrank ℚ K.1 = 3 ∧ |(NumberField.discr K.1 : ℝ)| ≤ X ∧
          ∀ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), index K σ = 0 ∨ a ≤ index K σ}
        ((fiveExponentialsConstant 3 g : ℝ) * X ^ ((1 : ℝ) / (a : ℝ) + 1 / ((g : ℝ) + 1)))) :=
  Frozen.adapter frozenCore CubicReduction.field_estimates

end Row09Unconditional44C
