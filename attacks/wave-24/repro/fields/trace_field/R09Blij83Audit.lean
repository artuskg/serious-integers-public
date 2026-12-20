import R09Blij83Apply

open scoped NumberField Matrix BigOperators nonZeroDivisors
open NumberField R09Trace80
namespace R09Blij83

theorem exactTrace :
    ∀ (F : Type) [Field F] [NumberField F] (γ : F) (L : FI F), γ ≠ 0 → SelfDual γ L →
    ∀ w ∈ L, (∀ x ∈ L, ∃ z : ℤ, Algebra.trace ℚ F (γ*x*x) - Algebra.trace ℚ F (γ*x*w) = 2*(z : ℚ)) →
    ∀ m : ℤ, Algebra.trace ℚ F (γ*w*w) = (m : ℚ) → (sig (negatives γ) : Oct) = (m : Oct) :=
  vanDerBlij

theorem exactMatrix :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ),
      G.IsSymm → IsUnit G.det → ∀ w, CharVec G w →
      ∀ (κ : Type) [Fintype κ] (s : κ → Bool), Congruent G s →
        (inertia s : Oct) = (form G w w : Oct) := matrixLaw

theorem exactConsumers :
    (ArithmeticFactors → FieldGoal) ∧ (ArithmeticFactors → Guarded) ∧
    (DyadicPair → NormParity → PairingTrace → FieldGoal) ∧
    (DyadicPair → NormParity → PairingTrace → Guarded) :=
  ⟨factors,quartic,signed,signedQuartic⟩

end R09Blij83
#check R09Blij83.exactTrace
#print R09Blij83.exactTrace
#print axioms R09Blij83.exactTrace
#check R09Blij83.exactMatrix
#print R09Blij83.exactMatrix
#print axioms R09Blij83.exactMatrix
#check R09Blij83.exactConsumers
#print R09Blij83.exactConsumers
#print axioms R09Blij83.exactConsumers
#check R09Blij83.vanDerBlij
#print R09Blij83.vanDerBlij
#print axioms R09Blij83.vanDerBlij
#check R09Blij83.matrixLaw
#print R09Blij83.matrixLaw
#print axioms R09Blij83.matrixLaw
#check R09Blij83.comparison
#print R09Blij83.comparison
#print axioms R09Blij83.comparison
#check R09Blij83.compose
#print R09Blij83.compose
#print axioms R09Blij83.compose
#check R09Blij83.consumer
#print R09Blij83.consumer
#print axioms R09Blij83.consumer
#check R09Blij83.factors
#print R09Blij83.factors
#print axioms R09Blij83.factors
#check R09Blij83.quartic
#print R09Blij83.quartic
#print axioms R09Blij83.quartic
#check R09Blij83.signed
#print R09Blij83.signed
#print axioms R09Blij83.signed
#check R09Blij83.signedQuartic
#print R09Blij83.signedQuartic
#print axioms R09Blij83.signedQuartic
#check R09Trace80.FieldGoal
#print R09Trace80.FieldGoal
#print axioms R09Trace80.FieldGoal
#check R09Trace80.VanDerBlij
#print R09Trace80.VanDerBlij
#print axioms R09Trace80.VanDerBlij
#check R09Trace80.SelfDual
#print R09Trace80.SelfDual
#print axioms R09Trace80.SelfDual
#check R09Trace80.ArithmeticFactors
#print R09Trace80.ArithmeticFactors
#print axioms R09Trace80.ArithmeticFactors
