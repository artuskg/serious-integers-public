import R27Growth68
import R27Intersection68

import Growth68Apply

noncomputable section
namespace Adjoint69Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting Surface Leaves)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 5000

/-- Twice the number of scalar conditions. Costs include every residue conjugate. -/
def bill (r n : ℕ) := r * (n * (n+1))

/-- Both totals follow one and the same sequence of actual modifications. -/
def stepCosts {f : R} (p q : State f × ℕ × ℕ) : Prop :=
  ∃ (a : Centre p.1) (m : Modification a q.1) (_ : Nonempty (Presentation a m))
    (b : ℕ), EndCharts64.Incident a b ∧
      q.2.1 = p.2.1 + bill (Module.finrank ℚ a.K) (a.k-1) ∧
      q.2.2 = p.2.2 + bill (Module.finrank ℚ a.K) (b+a.k-2)

def CostPath {f : R} (hd : 0 < f.totalDegree) (y : State f) (j l : ℕ) : Prop :=
  Relation.ReflTransGen stepCosts ((Origin62.projective61 f hd).1,0,0) (y,j,l)

def ordSize (d : ℕ) := (d-1)*(d-2)
def logSize (d : ℕ) := d*(d-1)

/-- Regularity of one normalized rational reading in every stalk. -/
def Fits {f : R} (y : State f) (M : y.G.X.Modules) (n cost : ℕ) : Prop :=
  ∃ W : Submodule ℚ R, W ≤ Bideg n ∧ (n+1)*(n+2) ≤ 2 * Module.finrank ℚ W + cost ∧
    ∃ (c : StalkCoordinates M) (h : Seat58.Kxy), h ≠ 0 ∧
      ∀ P ∈ W, ∀ z : y.G.X, ∃ u : O z,
        EndCharts64.atField y z u * R27Step66.vol y c z = Seat58.inc P * h

def NextPowers {B A : Type} [CommRing B] [CommRing A] (φ : B →+* A) (t : A) : Prop :=
  ∃ n : ℕ, t^n ∈ Set.range φ ∧ t^(n+1) ∈ Set.range φ

def AffinePowers (f : R) : Prop :=
  ∃ φ : FibreRing f →ₐ[E f] Polynomial (E f),
    Function.Injective φ ∧ NextPowers φ.toRingHom Polynomial.X

def UnitPowers (f : R) : Prop :=
  ∃ φ : R27Sector66.generic f →+* LP, Function.Injective φ ∧
    (∀ p : Polynomial L, φ (R27Sector66.embed f (pol f p)) =
      LaurentPolynomial.C (algebraMap (Polynomial L) Kt p)) ∧
    NextPowers φ (LaurentPolynomial.T 1) ∧ NextPowers φ (LaurentPolynomial.T (-1))

/-- The connected map and affine chart remain geometric inputs. -/
def Link69 {f : R} {Y : Seat59.Fixed f} (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, ∃ h : R27Intersection68.Numerical p,
    (∀ x, R27Transverse67.PrincipalPair p (R27Intersection68.realized p h).frame x) →
    ∀ g : Y.G.X ⟶ P.T, R27Intersection68.Ratio.Presents p P g →
      ∃ S : R27Transverse67.Stein P (R27Intersection68.realized p h),
        R27Intersection68.Comparison.GenericSquare p S g ∧ S.LineChart

def Remainder69 (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      ¬AdjSection z.y →
      (∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j) →
      (let A := Meeting.A z t m
       (Composed A → (∀ j l, CostPath hd z.y j l → logSize f.totalDegree ≤ l + 2) →
          AffinePowers f ∨ UnitPowers f ∨ R27Composed67.Alternatives A) ∧
       (GenericPair A → RigidPole A → Link69 (onMeeting z t m P)))

def Target : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal R27Tails67.tails67) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      AdjSection z.y ∨ R27Composed67.Alternatives (Meeting.A z t m) ∧ Composed (Meeting.A z t m) ∨
      R27Composed67.OneMark f ∨ R27Composed67.SplitMarks f ∨
      R27Composed67.QuadraticModel Kt (R27Sector66.generic f) ∨
      (GenericPair (Meeting.A z t m) ∧ Surface (onMeeting z t m P))

def Final : Prop :=
  Target → TVSpec → Frontier R27Tails67.tails67 → Lists R27Tails67.tails67 →
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement

def Counted : Prop :=
  ∀ {f : R} (hd : 0 < f.totalDegree) (y : State f), Origin62.Successor.valid f hd y →
    (∃ j l, CostPath hd y j l) ∧ ∀ j l, CostPath hd y j l →
      (∀ n : ℕ, f.totalDegree = n+3 → Fits y (tensor (R27Canonical64.K y) y.L) n j) ∧
      (∀ n : ℕ, f.totalDegree = n+2 → Fits y (R27Line65.fixed y) n l)

def Section : Prop :=
  ∀ {f : R} (hd : 0 < f.totalDegree) (y : State f) (j l : ℕ), CostPath hd y j l →
    j < ordSize f.totalDegree → AdjSection y

def PairTest : Prop :=
  ∀ {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (hd : 0 < f.totalDegree)
    (m : Meeting z t) (j l : ℕ), CostPath hd z.y j l →
    l + 2 < logSize f.totalDegree → GenericPair (Meeting.A z t m)

def Exclusion : Prop :=
  ∀ {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (hd : 0 < f.totalDegree)
    (_path : Origin62.Successor.valid f hd z.y) (m : Meeting z t) (j l : ℕ),
    CostPath hd z.y j l → j < ordSize f.totalDegree → ¬ ∃ i, FixedOrder (Meeting.A z t m) i

def Marks : Prop :=
  ∀ f : R, (AffinePowers f → R27Composed67.OneMark f) ∧
    (UnitPowers f → R27Composed67.SplitMarks f)

def Leaf : Prop := ∀ v f : R, Coordinate v f → Leaves f

def Bridge : Prop :=
  ∀ {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t),
    let P := onMeeting z t m (pencil target z)
    Link69 P → Surface P

def Reduce : Prop := ∀ tails, Remainder69 tails → R27Growth68.Inputs tails

def Applied : Prop :=
  Remainder69 R27Tails67.tails67 → TVSpec → Frontier R27Tails67.tails67 → Lists R27Tails67.tails67 →
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement

def Legal : Prop :=
  let f : R := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2
  f.totalDegree = 3 ∧ ∃ hd : 0 < f.totalDegree,
    let T := assemble further (endGoal R27Tails67.tails67) f hd
    let z := select T
    let t := Classical.choice (Trace.history hd z.valid)
    (∃ l, CostPath hd z.y 0 l) ∧ AdjSection z.y ∧
    ∀ m : Meeting z t, ¬ ∃ i, FixedOrder (Meeting.A z t m) i

def Near : Prop :=
  let f : R := MvPolynomial.X 0
  let T := assemble further (endGoal R27Tails67.tails67) f Origin62.legal
  ordSize f.totalDegree = 0 ∧ (¬ ∃ n : ℕ, f.totalDegree = n+3) ∧
  (¬ ∀ z, 0 ≤ integerEvaluation f z) ∧
  ∃ z : Reached T, (∃ l, CostPath Origin62.legal z.y 0 l) ∧ LinearGrowth z ∧ ¬AdjSection z.y

#check (R27Growth68.application : Final)
#check (id : Target → R27Growth68.Inputs R27Tails67.tails67)
#check (id : R27Growth68.Inputs R27Tails67.tails67 → Target)
#check R27Step66.determinantStep
#check R27Step66.fixedStep
#check R27Initial66.oriented
#check R27Initial66.localProduct
#check R27Growth68.sectionBound
#check R27Growth68.supply
#check R27Tails67.escapeOfAlternatives
#check R27Tails67.consumer
#check R27Real66.meetings
#check R27Intersection68.Ratio.glue
#check R27Intersection68.Ratio.onPlane
#check R27Intersection68.Marks.comparison
#check R27Transverse67.AffineChart.companion
set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
#check Adjoint69Freeze.bill
#print Adjoint69Freeze.bill
#print axioms Adjoint69Freeze.bill
#check Adjoint69Freeze.stepCosts
#print Adjoint69Freeze.stepCosts
#print axioms Adjoint69Freeze.stepCosts
#check Adjoint69Freeze.CostPath
#print Adjoint69Freeze.CostPath
#print axioms Adjoint69Freeze.CostPath
#check Adjoint69Freeze.ordSize
#print Adjoint69Freeze.ordSize
#print axioms Adjoint69Freeze.ordSize
#check Adjoint69Freeze.logSize
#print Adjoint69Freeze.logSize
#print axioms Adjoint69Freeze.logSize
#check Adjoint69Freeze.Fits
#print Adjoint69Freeze.Fits
#print axioms Adjoint69Freeze.Fits
#check Adjoint69Freeze.NextPowers
#print Adjoint69Freeze.NextPowers
#print axioms Adjoint69Freeze.NextPowers
#check Adjoint69Freeze.AffinePowers
#print Adjoint69Freeze.AffinePowers
#print axioms Adjoint69Freeze.AffinePowers
#check Adjoint69Freeze.UnitPowers
#print Adjoint69Freeze.UnitPowers
#print axioms Adjoint69Freeze.UnitPowers
#check Adjoint69Freeze.Link69
#print Adjoint69Freeze.Link69
#print axioms Adjoint69Freeze.Link69
#check Adjoint69Freeze.Remainder69
#print Adjoint69Freeze.Remainder69
#print axioms Adjoint69Freeze.Remainder69
#check Adjoint69Freeze.Target
#print Adjoint69Freeze.Target
#print axioms Adjoint69Freeze.Target
#check Adjoint69Freeze.Final
#print Adjoint69Freeze.Final
#print axioms Adjoint69Freeze.Final
#check Adjoint69Freeze.Counted
#print Adjoint69Freeze.Counted
#print axioms Adjoint69Freeze.Counted
#check Adjoint69Freeze.Section
#print Adjoint69Freeze.Section
#print axioms Adjoint69Freeze.Section
#check Adjoint69Freeze.PairTest
#print Adjoint69Freeze.PairTest
#print axioms Adjoint69Freeze.PairTest
#check Adjoint69Freeze.Exclusion
#print Adjoint69Freeze.Exclusion
#print axioms Adjoint69Freeze.Exclusion
#check Adjoint69Freeze.Marks
#print Adjoint69Freeze.Marks
#print axioms Adjoint69Freeze.Marks
#check Adjoint69Freeze.Leaf
#print Adjoint69Freeze.Leaf
#print axioms Adjoint69Freeze.Leaf
#check Adjoint69Freeze.Bridge
#print Adjoint69Freeze.Bridge
#print axioms Adjoint69Freeze.Bridge
#check Adjoint69Freeze.Reduce
#print Adjoint69Freeze.Reduce
#print axioms Adjoint69Freeze.Reduce
#check Adjoint69Freeze.Applied
#print Adjoint69Freeze.Applied
#print axioms Adjoint69Freeze.Applied
#check Adjoint69Freeze.Legal
#print Adjoint69Freeze.Legal
#print axioms Adjoint69Freeze.Legal
#check Adjoint69Freeze.Near
#print Adjoint69Freeze.Near
#print axioms Adjoint69Freeze.Near
end Adjoint69Freeze
end
