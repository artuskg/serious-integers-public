import R27Log68Local
import R27Log68Driver

noncomputable section
namespace Marks69Freeze
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

open Polynomial
open R27Terminal63.Components

def Target (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    Composed z.fixed → LocalComparison P (nonconstant (domainRegular f _ ns).1)

def Consumer : Prop :=
  Target R27Composed67.tails67 →
    GeometricInput R27Composed67.tails67 ∧
    (TransverseInput R27Composed67.tails67 → Row27.TVSpec →
      R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement)

def Geometry : Prop :=
  ∀ {f : R} {T : Blowup60.Tower f} (z : Reached T) (t : Trace z.y)
    (P : Extension z.fixed) (tr : Transcendental ℚ f),
    0 < f.totalDegree →
    ∃ (C : EndCharts64.Net z.y.G.X) (h : EndCharts64.planeU z.y ≤ C.U C.o)
      (p : EndCharts64.Powers z.y C z.fixed.bundle) (d : LocalMarks P tr),
      (∀ m (u : Sec z.fixed m), EndCharts64.readLog z.y C h p m u = read z.fixed m u) ∧
      (∀ x, (d.v x).R = (EndCharts64.atField z.y (P.q x.val)).range ∧
         d.a x = EndCharts64.b z.y C (EndCharts64.indexAt z.y C (P.q x.val))) ∧
      (∀ m Q, Q ∈ z.fixed.adj.W m → ∀ x, inc Q * d.a x ^ m ∈ (d.v x).R) ∧
      (∀ i : Branch z.y, (∀ c : E f, c.val ∈ ((boundary z.y t).v i).R) →
         ∃ x : Mark P, P.q x.val = eta z.y i ∧ (d.v x).R = ((boundary z.y t).v i).R ∧
           d.a x = EndCharts64.readings z.y C t i) ∧
      (¬RigidPole z.fixed → d.LocalTest ∧ PatchPair z.fixed)

def PoleBound : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (P : Extension Y) (tr : Transcendental ℚ f)
    (d : LocalMarks P tr) [Fintype (Mark P)], 0 < f.totalDegree →
    (∀ x y, (d.v x).R ≤ (d.v y).R → x = y) →
      (∑ x, poleSize (d.v x) * weight P x) ≤ f.totalDegree

def Positive : Prop :=
  ∀ {f : R} (Y : Seat59.Fixed f), 0 < f.totalDegree → Composed Y →
    (PatchPair Y ↔ ¬RigidPole Y)

def Opens : Prop :=
  ∀ {f : R}, 2 < f.totalDegree → Regular f →
    (OneMark f ↔ RationalOpen f) ∧ (SplitMarks f ↔ TwoOpen f)

def Legal : Prop :=
  let q := R27Log68.Lock.conjugate
  let w := 1 / intoRat (q^2)
  Irreducible q ∧ q.natDegree = 2 ∧ FiniteOK q w ∧ ¬FiniteOK 1 w ∧
    w.intDegree = -4 ∧ (∀ (p : Kt[X]) (n : ℕ), w = intoRat p / intoRat (q^n) → 2 ≤ n) ∧
    (intoRat (X^2 : Kt[X])).intDegree = 2

def Near : Prop :=
  let q := R27Log68.Lock.conjugate
  let u := intoRat (X^4 : Kt[X]) / intoRat (q^2)
  let v := intoRat (X^5 : Kt[X]) / intoRat (q^2)
  FiniteOK q u ∧ u.intDegree = 0 ∧ FiniteOK q v ∧ v.intDegree = 1 ∧
    ¬ (∃ (p : Kt[X]) (n : ℕ), p.natDegree ≤ 2*n ∧ v = intoRat p / intoRat (q^n))

set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
#check LocalMarks
#print LocalMarks
#print axioms LocalMarks
#check LocalMarks.LocalTest
#print LocalMarks.LocalTest
#print axioms LocalMarks.LocalTest
#check LocalMarks.degree
#print LocalMarks.degree
#print axioms LocalMarks.degree
#check LocalComparison
#print LocalComparison
#print axioms LocalComparison
#check LocalInput
#print LocalInput
#print axioms LocalInput
#check comparisonOfLocal
#print comparisonOfLocal
#print axioms comparisonOfLocal
#check inputOfLocal
#print inputOfLocal
#print axioms inputOfLocal
#check GeometricInput
#print GeometricInput
#print axioms GeometricInput
#check Target
#print Target
#print axioms Target
#check Consumer
#print Consumer
#print axioms Consumer
#check Geometry
#print Geometry
#print axioms Geometry
#check PoleBound
#print PoleBound
#print axioms PoleBound
#check Positive
#print Positive
#print axioms Positive
#check Opens
#print Opens
#print axioms Opens
#check Legal
#print Legal
#print axioms Legal
#check Near
#print Near
#print axioms Near
end Marks69Freeze
end
