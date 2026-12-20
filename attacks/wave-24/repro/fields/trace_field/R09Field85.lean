import R09Field85Freeze
import R09Chart83
import R09Pairing83Apply
import R09Blij83Apply

open scoped NumberField BigOperators
open NumberField R09Trace80
namespace R09Field85

/-- Abstract use of the interface, with the two Chart hypotheses separate. -/
theorem components (d : R09Chart83.DyadicPair) (n : R09Chart83.NormParity)
    (p : R09Pairing83.PairingTrace) (v : VanDerBlij) : FieldGoal :=
  R09Pairing83.composition d n p v

/-- The same implication with exactly one input per branch. -/
theorem conditional : AbstractGoal :=
  fun chart pairing blij => components chart.1 chart.2 pairing blij

/-- These terms share the three component results. -/
theorem viaPairing : R09Trace80.FieldGoal :=
  R09Pairing83.delivery R09Chart83.result.1 R09Chart83.result.2 R09Blij83.vanDerBlij

theorem viaBlij : R09Trace80.FieldGoal :=
  R09Blij83.signed R09Chart83.result.1 R09Chart83.result.2 R09Pairing83.pairingTrace

theorem assembled : ClosedGoal := ⟨viaPairing, viaBlij⟩

theorem balanced : R09Pairing83.Balanced := guardedConsumer viaPairing

theorem absSigLeCard {ι : Type} [Fintype ι] (b : ι → Bool) :
    |sig b| ≤ (Fintype.card ι : ℤ) := by
  have h (v : Bool) : |line v| = 1 := by cases v <;> decide
  unfold sig
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [h])

theorem realCount (F : Type) [Field F] [NumberField F] :
    Fintype.card (F →ₐ[ℚ] ℝ) ≤ Module.finrank ℚ F := by
  simpa only [Nat.card_eq_fintype_card] using card_algHom_le_finrank ℚ F ℝ

theorem absSigLeDegree (F : Type) [Field F] [NumberField F] (a : F) :
    |sig (negatives a)| ≤ (Module.finrank ℚ F : ℤ) :=
  (absSigLeCard (negatives a)).trans (Int.ofNat_le.mpr (realCount F))

theorem boundTwist (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F ≤ 4)
    (σ β : F) : |sig (negatives (β * σ))| ≤ 4 :=
  (absSigLeDegree F (β * σ)).trans (Int.ofNat_le.mpr hF)

theorem degreeFour : DegreeGoal := by
  intro F _ _ hF σ β I hs hb hi hz
  exact balanced F σ β I hs hb hi hz (boundTwist F hF σ β)

end R09Field85

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.maxSteps 1000000
#check @R09Field85.components
#print R09Field85.components
#print axioms R09Field85.components
#check @R09Field85.conditional
#print R09Field85.conditional
#print axioms R09Field85.conditional
#check @R09Field85.viaPairing
#print R09Field85.viaPairing
#print axioms R09Field85.viaPairing
#check @R09Field85.viaBlij
#print R09Field85.viaBlij
#print axioms R09Field85.viaBlij
#check @R09Field85.assembled
#print R09Field85.assembled
#print axioms R09Field85.assembled
#check @R09Field85.balanced
#print R09Field85.balanced
#print axioms R09Field85.balanced
#check @R09Field85.absSigLeCard
#print R09Field85.absSigLeCard
#print axioms R09Field85.absSigLeCard
#check @R09Field85.realCount
#print R09Field85.realCount
#print axioms R09Field85.realCount
#check @R09Field85.absSigLeDegree
#print R09Field85.absSigLeDegree
#print axioms R09Field85.absSigLeDegree
#check @R09Field85.boundTwist
#print R09Field85.boundTwist
#print axioms R09Field85.boundTwist
#check @R09Field85.degreeFour
#print R09Field85.degreeFour
#print axioms R09Field85.degreeFour
