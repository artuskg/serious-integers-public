import R09Field85Apply

open scoped NumberField
open NumberField R09Trace80
namespace R09Field85.Audit

theorem exactAbstract :
    R09Chart83.Target → R09Pairing83.PairingTrace → R09Blij83.Target83 → FieldGoal :=
  conditional

theorem actualArguments : FieldGoal :=
  conditional R09Chart83.result R09Pairing83.pairingTrace R09Blij83.vanDerBlij

theorem exactPairing :
    ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
      IsSquare (Algebra.norm ℚ σ) ∧
      ∀ (β : F) (I : FI F), β ≠ 0 → principal β * delta F = I ^ 2 →
        8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
        4 ∣ negativeSum (negatives β) (negatives σ) := viaPairing

theorem exactBlij :
    ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
      IsSquare (Algebra.norm ℚ σ) ∧
      ∀ (β : F) (I : FI F), β ≠ 0 → principal β * delta F = I ^ 2 →
        8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
        4 ∣ negativeSum (negatives β) (negatives σ) := viaBlij

theorem norms : NormGoal ∧ NormGoal := ⟨normPairing, normBlij⟩

theorem projections : ProjectionGoal ∧ ProjectionGoal := ⟨atPairing, atBlij⟩

theorem guards : R09Pairing83.Balanced ∧ GuardedGoal ∧ R09Blij83.Guarded :=
  ⟨balanced, guarded, guardedConsumer viaBlij⟩

theorem exactDegree :
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ 4 →
      ∀ (σ β : F) (I : FI F), FiniteUnramified σ → β ≠ 0 →
        principal β * delta F = I ^ 2 → sig (negatives β) = 0 →
        sig (negatives (β * σ)) = 0 := degreeFour

theorem applied (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F ≤ 4)
    (σ β : F) (I : FI F) (hs : FiniteUnramified σ) (hb : β ≠ 0)
    (hi : principal β * delta F = I ^ 2) (hz : sig (negatives β) = 0) :
    IsSquare (Algebra.norm ℚ σ) ∧ sig (negatives (β * σ)) = 0 :=
  ⟨(atDegree F hF σ β I hs hb hi hz).1, (atDegree F hF σ β I hs hb hi hz).2.1⟩

end R09Field85.Audit

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.maxSteps 1000000
#check @R09Field85.Audit.exactAbstract
#print R09Field85.Audit.exactAbstract
#print axioms R09Field85.Audit.exactAbstract
#check @R09Field85.Audit.actualArguments
#print R09Field85.Audit.actualArguments
#print axioms R09Field85.Audit.actualArguments
#check @R09Field85.Audit.exactPairing
#print R09Field85.Audit.exactPairing
#print axioms R09Field85.Audit.exactPairing
#check @R09Field85.Audit.exactBlij
#print R09Field85.Audit.exactBlij
#print axioms R09Field85.Audit.exactBlij
#check @R09Field85.Audit.norms
#print R09Field85.Audit.norms
#print axioms R09Field85.Audit.norms
#check @R09Field85.Audit.projections
#print R09Field85.Audit.projections
#print axioms R09Field85.Audit.projections
#check @R09Field85.Audit.guards
#print R09Field85.Audit.guards
#print axioms R09Field85.Audit.guards
#check @R09Field85.Audit.exactDegree
#print R09Field85.Audit.exactDegree
#print axioms R09Field85.Audit.exactDegree
#check @R09Field85.Audit.applied
#print R09Field85.Audit.applied
#print axioms R09Field85.Audit.applied
