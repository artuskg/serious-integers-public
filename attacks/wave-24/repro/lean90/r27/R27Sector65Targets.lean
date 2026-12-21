import R27Canonical64

noncomputable section
namespace R27Sector65.Frozen
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Terminal63 R27Canonical64 R27Smooth62 AlgebraicGeometry
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

def Goal : Prop :=
  ∀ tails : Tails, SectorWork target (sectorT further (endGoal tails))

def Consumer : Prop :=
  ∀ (_tv : TVSpec) (tails : Tails),
    PlaneWork target (planeT further (endGoal tails)) → PolynomialValues.Statement

def RationalLevels : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → ArcPair s t (liftRat f) →
    ∀ b : ℚ, Prime (f - MvPolynomial.C b)

def NonSplit : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → ArcPair s t (liftRat f) →
    ¬ ∃ (v w : R) (β c : ℚ), c ≠ 0 ∧ f = product β c v w 1 1 ∧
      Prime (extend (AlgebraicClosure ℚ) v) ∧ Prime (extend (AlgebraicClosure ℚ) w) ∧
      ¬Associated (extend (AlgebraicClosure ℚ) v) (extend (AlgebraicClosure ℚ) w)

abbrev x : R := MvPolynomial.X 0
abbrev y : R := MvPolynomial.X 1
def triangle : R := MvPolynomial.C (1/2) * x * (x+1) + y
def Legal : Prop :=
  0 < Real.arctan 1 ∧ (1,0) ∈ cone 0 (Real.arctan 1) ∧
  ArcPair 0 (Real.arctan 1) (liftRat triangle) ∧
  triangle.totalDegree = 2 ∧ ∀ b : ℚ, Prime (triangle - MvPolynomial.C b)

def Near : Prop :=
  doubleSupport (x*y) (0 : AlgebraicClosure ℚ) 1 1 ∧
  (∀ s t : ℝ, s < t → ¬ ArcPair s t (liftRat (x*y))) ∧
  Exchange (x^2+y^2) 1 ∧ ∀ s t : ℝ, ¬ ArcPair s t (liftRat (x^2+y^2))

def Fallback : Prop :=
  ∀ (_tv : TVSpec) (tails : Tails),
    SectorWork target (sectorT further (endGoal tails)) →
    PlaneWork target (planeT further (endGoal tails)) → PolynomialValues.Statement
end R27Sector65.Frozen
