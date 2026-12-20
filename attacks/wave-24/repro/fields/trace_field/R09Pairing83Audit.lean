import R09Pairing83Apply

open scoped NumberField nonZeroDivisors BigOperators
open NumberField R09Trace80

namespace R09Pairing83.Audit

theorem closed :
    ∀ (F : Type) [Field F] [NumberField F] (t : 𝓞 F →+ ℤ),
      Decomposition.Perfect t →
      ∃ w : 𝓞 F,
        (∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) ∧
        ∀ k : 𝓞 F, parity (t (k*w^2) : Oct) =
          ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) := pairingTrace

theorem assembly : DyadicPair → NormParity → PairingTrace → VanDerBlij → FieldGoal :=
  composition

theorem specialized : DyadicPair → NormParity → VanDerBlij →
    ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
      IsSquare (Algebra.norm ℚ σ) ∧
      ∀ (β : F) (I : FI F), β ≠ 0 → principal β * delta F = I ^ 2 →
        8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
        4 ∣ negativeSum (negatives β) (negatives σ) := delivery

theorem quartic : DyadicPair → NormParity → VanDerBlij →
    ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F),
      FiniteUnramified σ → β ≠ 0 → principal β * delta F = I^2 →
      sig (negatives β) = 0 → |sig (negatives (β*σ))| ≤ 4 →
      sig (negatives (β*σ)) = 0 := R09Pairing83.fieldQuartic

theorem pointwise : NormParity → SingleCorrection := compareSingle pairingTrace

end R09Pairing83.Audit
#check R09Pairing83.Audit.closed
#print R09Pairing83.Audit.closed
#print axioms R09Pairing83.Audit.closed
#check R09Pairing83.Audit.assembly
#print R09Pairing83.Audit.assembly
#print axioms R09Pairing83.Audit.assembly
#check R09Pairing83.Audit.specialized
#print R09Pairing83.Audit.specialized
#print axioms R09Pairing83.Audit.specialized
#check R09Pairing83.Audit.quartic
#print R09Pairing83.Audit.quartic
#print axioms R09Pairing83.Audit.quartic
#check R09Pairing83.Audit.pointwise
#print R09Pairing83.Audit.pointwise
#print axioms R09Pairing83.Audit.pointwise
#check R09Pairing83.pairingTrace
#print R09Pairing83.pairingTrace
#print axioms R09Pairing83.pairingTrace
#check R09Pairing83.composition
#print R09Pairing83.composition
#print axioms R09Pairing83.composition
#check R09Pairing83.delivery
#print R09Pairing83.delivery
#print axioms R09Pairing83.delivery
#check R09Pairing83.fieldQuartic
#print R09Pairing83.fieldQuartic
#print axioms R09Pairing83.fieldQuartic
#check R09Pairing83.consume
#print R09Pairing83.consume
#print axioms R09Pairing83.consume
#check R09Pairing83.consumeBalanced
#print R09Pairing83.consumeBalanced
#print axioms R09Pairing83.consumeBalanced
#check R09Pairing83.compareSingle
#print R09Pairing83.compareSingle
#print axioms R09Pairing83.compareSingle
#check R09Pairing83.singleIff
#print R09Pairing83.singleIff
#print axioms R09Pairing83.singleIff
#check R09Trace80.signs_mul
#print R09Trace80.signs_mul
#print axioms R09Trace80.signs_mul
#check R09Trace80.signatureDifference
#print R09Trace80.signatureDifference
#print axioms R09Trace80.signatureDifference
#check R09Trace80.signEquivalence
#print R09Trace80.signEquivalence
#print axioms R09Trace80.signEquivalence
#check R09Trace80.FieldGoal
#print R09Trace80.FieldGoal
#print axioms R09Trace80.FieldGoal
#check R09Trace80.VanDerBlij
#print R09Trace80.VanDerBlij
#print axioms R09Trace80.VanDerBlij
