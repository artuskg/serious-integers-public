import R27Sector66Places
import R27Initial66
import R27Step66
import R27Real66

noncomputable section
namespace R27Composed67.Frozen
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

def Last (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      PlaneCoordinate f → LastStep s t f

def ComposedRuling (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Composed z.fixed → Ruled f

def Transverse (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      ¬ Composed z.fixed → Ruled f

def Goal (tails : Tails) : Prop := Last tails ∧ ComposedRuling tails

def Consumer : Prop := ∀ tails : Tails, Goal tails → Transverse tails →
    Frontier tails ∧ (Row27.TVSpec → R27Real66.Residual tails → PolynomialValues.Statement)

abbrev x : R := MvPolynomial.X 0
abbrev y : R := MvPolynomial.X 1
def triangle : R := MvPolynomial.C (1/2 : ℚ) * x * (x+1) + y
def cube : R := y + x^3
abbrev t₀ : ℝ := Real.arctan 1

def Legal : Prop :=
  0 < t₀ ∧ ((1,0) : Plane) ∈ cone 0 t₀ ∧ ((1,1) : Plane) ∈ cone 0 t₀ ∧
    triangle.totalDegree = 2 ∧ PlaneCoordinate triangle ∧ ArcPair 0 t₀ (liftRat triangle) ∧
    ¬ LastStep 0 t₀ triangle

def Near : Prop :=
  2 < cube.totalDegree ∧ PlaneCoordinate cube ∧ LastStep 0 t₀ cube ∧
    ¬ ArcPair 0 t₀ (liftRat cube)

def SelectedConsumer : Prop :=
  let tails := R27Tail65.tails (R27Line65.exactReduction.mpr
    (R27Initial66.descend (@R27Step66.successor)))
  Goal tails → Transverse tails → Row27.TVSpec → R27Real66.Residual tails → PolynomialValues.Statement

#check Last
#check ComposedRuling
#check Transverse
#check Goal
#check Consumer
#check SelectedConsumer
#check Legal
#check Near
set_option pp.universes true in
#print Goal
#print Last
#print ComposedRuling
#print Transverse
#print Legal
#print Near
#print Consumer
#print SelectedConsumer
#print axioms Goal
#print axioms SelectedConsumer
end R27Composed67.Frozen
