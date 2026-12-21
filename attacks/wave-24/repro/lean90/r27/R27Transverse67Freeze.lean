import R27Initial66Driver
import R27Step66Application
import R27Real66Driver
import R27Sector66Driver

noncomputable section
namespace R27Transverse67.Frozen
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Smooth62 R27Terminal63 R27Canonical64 R27Sector65 R27Sector66
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

def AtTerminal (tails : Tails) (Q : ℝ → ℝ → (f : R) → Seat59.Fixed f → Prop) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Q s t f z.fixed

def Goal (tails : Tails) : Prop :=
  AtTerminal tails (fun _ _ f Y => ¬Composed Y → Ruled f)

def Other (tails : Tails) : Prop :=
  AtTerminal tails (fun _ _ f Y => Composed Y → Ruled f)

def Shear (tails : Tails) : Prop :=
  AtTerminal tails (fun s t f _ => PlaneCoordinate f → LastStep s t f)

def Legal : Prop :=
  doubleSupport R27Sector66.Driver.cubic (0 : L) 2 1 ∧
  (∀ a : L, a ≠ 0 → Prime (level R27Sector66.Driver.cubic a)) ∧
  Coordinate (MvPolynomial.X 0) (MvPolynomial.X 1)

def Near : Prop :=
  ∃ a : L, a ^ 2 = -1 ∧ a ≠ -a ∧
    (∀ b : L, b ^ 2 + 1 = 0 ↔ b = a ∨ b = -a) ∧
    (∀ b : ℚ, b ^ 2 + 1 ≠ 0) ∧ (∃ σ : L ≃ₐ[ℚ] L, σ a = -a) ∧
    (∀ ord : L → ℤ, (∀ σ : L ≃ₐ[ℚ] L, ord (σ a) = ord a) →
      ord a + ord (-a) = 0 → ord a = 0)

def Consumer : Prop :=
  ∀ tails : Tails, Goal tails → Other tails → Shear tails →
    Frontier tails ∧ (Row27.TVSpec → R27Real66.Residual tails → PolynomialValues.Statement)

set_option pp.universes true
#check AtTerminal
#check Goal
#check Legal
#check Near
#check Consumer
#print AtTerminal
#print Goal
#print Other
#print Shear
#print Legal
#print Near
#print Consumer
#print axioms AtTerminal
#print axioms Goal
#print axioms Other
#print axioms Shear
#print axioms Legal
#print axioms Near
#print axioms Consumer
end R27Transverse67.Frozen
end
