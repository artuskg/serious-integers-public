import R27Orbits63

noncomputable section
namespace LogCharts64Targets
open Count62 Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
set_option maxHeartbeats 2200000

def Criterion : Prop := ∀ (S : Surface) (L : Family),
  Nonempty (LogCharts S L) ↔
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Plane, ∀ P, member L P → ∀ Q, member L Q →
      |ev z (jac P Q)| * S.omega.W z ≤ C * bracket (ev z P) * bracket (ev z Q)

def Legal : Prop := ∀ (S : Surface) (L : Family),
  (∀ P, member L P → ∀ Q, member L Q → jac P Q = 0) → Nonempty (LogCharts S L)

def Crossing : Prop := ∀ (S : Surface) (P Q : Pol) (L : Family),
  jac P Q = 1 → (∀ z, ev z P ≠ 0 ∧ ev z Q ≠ 0) →
  (∀ R, member L R → ∃ m n : ℕ, R = P^m * Q^n) →
  (∃ C : ℝ, 1 ≤ C ∧ ∀ z, S.omega.W z ≤ |ev z P * ev z Q| * C) →
  Nonempty (LogCharts S L)

def Near : Prop := Capture → ∀ S : Surface,
  {k : ℕ | 1 ≤ k ∧ Nonempty (LogCharts S [(x^2 - (k:Pol)^2 * y^3,y)])}.Finite

def Consumer : Prop := Capture →
  (∀ L : Family, ∃ S : Surface, ∃ C : ℝ, 1 ≤ C ∧
    ∀ z : Plane, ∀ P, member L P → ∀ Q, member L Q →
      |ev z (jac P Q)| * S.omega.W z ≤ C * bracket (ev z P) * bracket (ev z Q)) →
  Simultaneous

def Endgame (r : Orbits63.Realization) : Prop := ∀ L T o x,
  (r L T o).2.valid x → x.free →
    ∃ S : Surface, S.base = x.G ∧ S.projectivePlane = Origin62.model.X ∧
      HEq S.projection x.projection ∧ ∃ C : ℝ, 1 ≤ C ∧
        ∀ z : Plane, ∀ P, member L P → ∀ Q, member L Q →
          |ev z (jac P Q)| * S.omega.W z ≤ C * bracket (ev z P) * bracket (ev z Q)

def WithHistory : Prop := Capture → ∀ r : Orbits63.Realization, Endgame r → Simultaneous
def Application : Prop := TVSpec → Seat54.Geometry → ∀ r : Orbits63.Realization,
  Endgame r → ArithmeticTail → PolynomialValues.Statement

def Boundary : Prop := LineOf (bd Origin62.model) (Origin62.Twist.L 1)
def Split : Prop := ∀ n : ℕ, let M := Origin62.Twist.L (2*n)
  letI := globals (Origin62.groundMap ℚ) M
  Module.Finite ℚ Γ(M,⊤) ∧ ∃ (s : Seat58.Box n →ₗ[ℚ] Γ(M,⊤))
    (r : Γ(M,⊤) →ₗ[ℚ] BinaryPolynomial), ∀ p, r (s p) = p.val

#check Count62.LogCharts.mk
#check Count62.Surface.mk
#check Count62.simultaneous
#check Count62.application
#check Orbits63.construct
end LogCharts64Targets
