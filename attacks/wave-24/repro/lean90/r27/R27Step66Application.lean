import R27Step66Targets
import R27Step66

noncomputable section
namespace R27Step66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64 R27Line65
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper IntegralPlane.op Seat58.Base.openPlane
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

namespace Application

theorem typedStep : Frozen.Step := @R27Step66.successor
theorem typedLegal : Frozen.Legal := R27Step66.legalCase
theorem typedNear : Frozen.Near := R27Step66.nearMiss

theorem consumer : Frozen.Consumer := by
  intro step f hn x y a m pres D E b prior hb he plane hist ih
  have test := step m pres prior hb he plane ih
  exact ⟨hist,test,(diagramIff _ _ (fixedLine y)).mp
    ((localTestIff y _ (fixedLine y) _).mp test)⟩

theorem finalApplication :
  ∀ {f : BinaryPolynomial} {hn : 0 < f.totalDegree}
    {x y : State f} {a : Centre x} (m : Modification a y) (pres : Nonempty (Presentation a m))
    {D : Net x.G.Y} {E : Net y.G.Y} {b : ℕ} (prior : Built hn x D) (hb : Incident a b)
    (he : Represents m E) (plane : y.G.u.opensRange ≤ E.U E.o),
    let _next := Built.next m pres prior hb he plane
    LocalTest x (fixed x) (D.back x.G.j) →
    Built hn y (advance m D E b) ∧
    LocalTest y (fixed y) ((advance m D E b).back y.G.j) ∧
    Nonempty (fixed y ≅ ((advance m D E b).back y.G.j).L) := by
  exact consumer typedStep

end Application
end R27Step66
end
