import R27EndCharts64
import R27Canonical64

noncomputable section
namespace R27Line65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

namespace Freeze
def Exact : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (path : Successor.valid f hn y),
    let t := Classical.choice (Trace.history hn path)
    let A := (realized y hn path).choose
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
      IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) →
      Nonempty (Geometric A r)
def Legal : Prop :=
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f Origin62.legal).1
  ∃ (y : State f) (hy : free y) (p : Successor.valid f Origin62.legal y),
    step x y 1 1 ∧ mass y = 0 ∧
    let t := Classical.choice (Trace.history Origin62.legal p)
    t.pt = eta y (oldIndex y t) ∧ ∀ n, ∃ r > n, (∀ i, r ∉ exceptions y hy t i) ∧
      f-r ≠ 0 ∧ Nonempty (TensorLaws (logLine y.G f r))
def Miss : Prop :=
  (∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree), ¬ free (projective61 f hn).1) ∧
  (∃ u v t s : ℤ, u ∈ (ℤ)⁰ ∧ ¬ IsUnit u ∧ t*s = 1 ∧ t ≠ 1 ∧ u*t = v ∧
    v*s = u ∧ u ≠ v ∧ ¬ IsUnit v)
def Uniform : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (p : Successor.valid f hn y),
    let A := (realized y hn p).choose
    let t := Classical.choice (Trace.history hn p)
    t.pt = eta y (oldIndex y t) ∧ A.a t (boundary y t).old ≠ 0 ∧
      ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
        Nonempty (pb y.G.j A.D.L ≅ logLine y.G f r) ∧
        Nonempty (ChartSystem y.G.π (logLine y.G f r) (boundary y t) (A.a t))
def Consumer : Prop :=
  Row27.TVSpec → ∀ w : ChartWork,
    R27Smooth62.SectorWork target (sectorT R27Canonical64.further (endFromData w)) →
    R27Smooth62.PlaneWork target (planeT R27Canonical64.further (endFromData w)) →
      PolynomialValues.Statement
#check EndCharts64.geometricWork
#check R27Canonical64.further
#check Successor63.produce
#check Geometric.matched
#check EndCharts64.history
#check applicationAtLine
end Freeze
end R27Line65
