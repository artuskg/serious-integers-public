import R27Sector65

noncomputable section
namespace R27Sector66.Frozen
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Smooth62 R27Terminal63 R27Canonical64 R27Sector65
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

def Goal : Prop :=
  ∀ (tails : Tails) (s t : ℝ) (f : R) (hst : s < t) (hd : 2 < f.totalDegree)
    (hi : ∀ z : Plane, ∃ a : ℤ, Row27.value (liftRat f) z = (a:ℝ))
    (hu : ¬BddBelow (Set.range (integerEvaluation f)))
    (ns : ¬SingleParameter (cone s t) (Row27.value (liftRat f)))
    (arc : ArcPair s t (liftRat f)),
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → RigidPole z.fixed ∨ Composed z.fixed →
      Vertical f ∨ (Ruled f ∧ (PlaneCoordinate f → LastStep s t f))

def triangle : R :=
  MvPolynomial.C (1/2 : ℚ) * MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) + MvPolynomial.X 1

def Legal : Prop :=
  let t := Real.arctan 1
  0 < t ∧ ((1,0) : Plane) ∈ cone 0 t ∧ ((1,1) : Plane) ∈ cone 0 t ∧
    triangle.totalDegree = 2 ∧ Generates (MvPolynomial.X 0) triangle 1 ∧
    ArcPair 0 t (liftRat triangle)

def Near : Prop :=
  let f : R := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  Exchange f 1 ∧ ∀ s t : ℝ, s < t → ¬ArcPair s t (liftRat f)

def Consumer : Prop :=
  Goal → Row27.TVSpec → ∀ tails : Tails,
    R27Smooth62.PlaneWork target (planeT further (endGoal tails)) → PolynomialValues.Statement

def Direct : Prop :=
  Row27.TVSpec → ∀ tails : Tails,
    R27Smooth62.PlaneWork target (planeT further (endGoal tails)) → PolynomialValues.Statement

theorem consume : Consumer :=
  fun goal tv tails planes => R27Sector65.application tv tails (goal tails) planes

#check (id : Goal → (∀ tails : Tails, R27Sector65.Remaining tails))
#check (id : (∀ tails : Tails, R27Sector65.Remaining tails) → Goal)
#check (consume : Goal → Direct)
#print Goal
#print Legal
#print Near
#print Consumer
#print axioms consume
end R27Sector66.Frozen
