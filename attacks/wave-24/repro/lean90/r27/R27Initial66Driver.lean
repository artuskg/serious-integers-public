import R27Initial66Targets
import R27Initial66
noncomputable section
namespace R27Initial66.Driver
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64 R27Line65
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5000

theorem proof : Freeze.Target :=
  ⟨normalized,initial,integralOverlap,infinityData,propagate,projection,descend,endpoint⟩

theorem legalCase : Freeze.Legal := by
  unfold Freeze.Legal
  intro f x D
  obtain ⟨_,ob,_,⟨a⟩,next⟩ := R27Canonical64.linear
  obtain ⟨y,m,pres,_,_,freeY,_⟩ := next a
  obtain ⟨b,hb⟩ := incident a
  obtain ⟨E,he,plane⟩ := plusExists m
  exact ⟨by simp [f],ob,.start,initial f Origin62.legal,a,y,m,pres,freeY,E,b,hb,he,plane,
    .next m pres .start hb he plane⟩

theorem nearMiss : Freeze.Miss := by
  refine ⟨origin_obstruction,2,1/2,?_⟩
  norm_num

theorem consumer : Freeze.Consumer :=
  fun goal s tv sector plane => goal.2.2.2.2.2.2.choose_spec s tv sector plane

theorem fromDescent : Freeze.Projection := projection

theorem fromStep : Freeze.Endpoint descend := endpoint

theorem finalApplication (s : Freeze.Step) (tv : Row27.TVSpec)
    (sector : R27Sector65.Remaining (R27Tail65.tails (exactReduction.mpr (descend s))))
    (plane : R27Plane65.Remaining (R27Tail65.tails (exactReduction.mpr (descend s)))) :
    PolynomialValues.Statement :=
  consumer proof s tv sector plane

theorem uniformHistory (s : Freeze.Step) (f : BinaryPolynomial) (hn : 0 < f.totalDegree)
    (y : State f) (hy : free y) (p : Successor.valid f hn y) :
    let A := (realized y hn p).choose
    let t := Classical.choice (Trace.history hn p)
    t.pt = eta y (oldIndex y t) ∧ A.a t (boundary y t).old ≠ 0 ∧
      ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
        Nonempty (pb y.G.j A.D.L ≅ logLine y.G f r) ∧
        Nonempty (ChartSystem y.G.π (logLine y.G f r) (boundary y t) (A.a t)) :=
  R27Line65.uniform y hy p (descend s)

end R27Initial66.Driver
end
