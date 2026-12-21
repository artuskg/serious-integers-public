import R27Line62
import R27Successor62

noncomputable section
namespace R27Terminal63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

def EndGoal : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree)
    (y : State f), free y →
    Relation.ReflTransGen (fun v w => ∃ d k, step v w d k)
      (projective61 f hn).1 y → Nonempty (Terminal y)

def Legal : Prop :=
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f legal).1
  Successor.valid f legal x ∧ ¬ free x ∧ mass x = 1

def Near : Prop := ¬ Nonempty (Σ x : State 0, Origin x)

def Consumer : Prop :=
  Row27.TVSpec → ∀ U : SectorTowers, R27Smooth62.SectorWork R27Line62.line U →
    ∀ V : PlaneTowers, R27Smooth62.PlaneWork R27Line62.line V →
      PolynomialValues.Statement

#check Tower.endCharts
#check Successor.valid
#check R27Line62.assembled
#check Seat59.Charts.mk
#check R27Smooth62.SectorWork
#check R27Smooth62.PlaneWork
end R27Terminal63
