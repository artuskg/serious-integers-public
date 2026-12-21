import R27Composed67
import R27Composed67Freeze

noncomputable section
namespace R27Log68
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67
open Polynomial
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000

namespace Lock

def Target (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Composed z.fixed → R27Composed67.Alternatives z.fixed

def Consumer : Prop :=
  ∀ tails : Tails, R27Composed67.GeometricInput tails →
    R27Composed67.Frozen.Last tails ∧ R27Composed67.Frozen.ComposedRuling tails ∧
    (R27Composed67.TransverseInput tails → Frontier tails ∧
      (Row27.TVSpec → R27Real66.Residual tails → PolynomialValues.Statement))

def Application : Prop :=
  R27Composed67.GeometricInput R27Composed67.tails67 →
    R27Composed67.TransverseInput R27Composed67.tails67 → Row27.TVSpec →
    R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement

abbrev x : R := MvPolynomial.X 0
abbrev y : R := MvPolynomial.X 1
abbrev parameter : Kt := intoRat (X : L[X])
def conjugate : Kt[X] := X^2 + C (-parameter)

/-- A composed two-section pencil with a common factor. The old
divisorial order sees the entire multiplicity after any power. -/
def Legal : Prop :=
  OneMark x ∧ y ≠ 0 ∧ (∀ a b : ℚ, MvPolynomial.C a * y + MvPolynomial.C b * (x*y) =
    atBase x (C a + C b*X) * y) ∧
  inc (x*y) / inc y = inc x ∧
  (∀ n : ℕ, Seat59.Old.line.v ((inc (x*y) / inc y)^n) = -(n : ℤ)) ∧
  (∀ a : ℚ, (X - C a : ℚ[X]).eval a = 0 ∧
    (1 / intoRat (X - C a : ℚ[X])).intDegree = -1)

/-- A quadratic closed mark need not split over the field with t fixed.
The finite-place test alone would incorrectly admit the coordinate. -/
def Near : Prop :=
  Irreducible conjugate ∧ conjugate.natDegree = 2 ∧
  (∀ u : Kt, u^2 ≠ parameter) ∧
  (∃ u : AlgebraicClosure Kt, u ≠ -u ∧ u^2 = algebraMap Kt _ parameter ∧
    (-u)^2 = algebraMap Kt _ parameter) ∧
  (∃ (p : Kt[X]) (n : ℕ), intoRat (X : Kt[X]) = intoRat p / intoRat (conjugate^n)) ∧
  ¬ (∃ (p : Kt[X]) (n : ℕ), p.natDegree ≤ 2*n ∧
    intoRat (X : Kt[X]) = intoRat p / intoRat (conjugate^n))

def Normalized : Prop :=
  ∀ {f : R} (Y : Seat59.Fixed f) (i : (chartOrders Y).I),
    ∃ h : K, h ≠ 0 ∧ ((chartOrders Y).v i).v h = 1

def Infinity : Prop :=
  ∀ {f : R} (Y : Seat59.Fixed f), 0 < f.totalDegree → Composed Y → Moving Y →
    ∃ (m : ℕ) (Q : R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ Y.adj.W m ∧
      g0 Y * Q ∈ Y.adj.W m ∧ ClearsAll Y m Q ∧
      inc (g0 Y * Q) / inc Q = inc (g0 Y) ∧
      ∀ (D : SectionOrders Y) (i : D.I), D.a i ≠ 0 →
        ∀ b : ℕ, (b : ℤ) * (-(D.v i).v (inc (g0 Y))) ≤
          (D.v i).v (inc (Q^b) * D.a i^(m*b))

set_option pp.universes true
set_option pp.proofs true
#check R27Composed67.GeometricInput
#print R27Composed67.GeometricInput
#print R27Composed67.Alternatives
#check Target
#print Target
#print axioms Target
#check Consumer
#print Consumer
#print axioms Consumer
#check Application
#print Application
#print axioms Application
#check Legal
#print Legal
#print axioms Legal
#check Near
#print Near
#print axioms Near
#check Normalized
#print Normalized
#print axioms Normalized
#check Infinity
#print Infinity
#print axioms Infinity
end Lock
end R27Log68
end
