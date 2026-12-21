import R27Canonical64
import R27LogCharts64

noncomputable section
namespace R27Plane65.Frozen
open Filter Row27 Seat54 Area58 Faces59 R27Terminal63 R27Canonical64
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Topology
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

def Goal : Prop := ∀ tails : Tails, R27Smooth62.PlaneWork target (planeT further (endGoal tails))
def Consumer : Prop :=
  TVSpec → ∀ tails : Tails,
    R27Smooth62.SectorWork target (sectorT further (endGoal tails)) →
    PolynomialValues.Statement

def axes (z : Plane) : XY := ((z.1:ℝ)+1/2, (z.2:ℝ)+1/2)
def mon (m n : ℕ) (x : XY) := x.1^m * x.2^n
def Legal : Prop :=
  Count62.jac LogCharts64.u LogCharts64.w = 1 ∧
  ∀ (m n : ℕ) (V : Set XY), V ∈ 𝓝 ((1,1) : XY) →
    ∃ c : ℝ, 0 < c ∧ ∀ z : Plane, let p := axes z
      Nonempty (Patch |p.1*p.2| c
        {q | |mon m n q| ≤ 2*|mon m n p| ∧ ∃ l ∈ V, q = (p.1*l.1,p.2*l.2)})
def box : BinaryPolynomial := MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4
def Near : Prop := (∀ z, 0 ≤ integerEvaluation box z) ∧ Split55.BoxesOnly box
def Ceiling : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f),
  ¬ Y.big → ∀ j : ℕ, Module.finrank ℚ (Y.adj.W j) ≤ Y.adj.D*j + 1

#check R27Smooth62.PlaneWork
#check R27Canonical64.application
#check Goal
#check Consumer
#check Legal
#check Near
#check Ceiling
end R27Plane65.Frozen
