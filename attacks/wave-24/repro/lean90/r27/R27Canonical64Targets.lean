import R27Terminal63Critical
import R27Successor63
noncomputable section
namespace R27Canonical64.Frozen
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

def Goal : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (_hy : free y)
    (_path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y),
    ∃ K M : y.G.X.Modules, Canonical y.G.π K ∧
      IsKaehlerDifferentialSheaf y.G.π M ∧ IsLocallyFreeOfRank M 2 ∧ IsExteriorPower M K 2

def AtLevels : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y),
    let t := Classical.choice (Trace.history hn path)
    ∃ K : y.G.X.Modules, Canonical y.G.π K ∧ t.pt = eta y (oldIndex y t) ∧
      (∀ i, (exceptions y hy t i).Finite) ∧
      ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
        IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) ∧
        ∃ F : LocalFrames (logLine y.G f r), ∀ x, Nonempty
          (SheafOfModules.over (logLine y.G f r) (F.U x) ≅ SheafOfModules.unit _)

def Legal : Prop :=
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f Origin62.legal).1
  Nonempty (Trace x) ∧ ¬ free x ∧ mass x = 1 ∧ Nonempty (Centre x) ∧
  ∀ a : Centre x, ∃ (y : State f) (m : Modification a y), Nonempty (Presentation a m) ∧
    step x y 1 1 ∧ mass y = 0 ∧ free y ∧
    ∃ p : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) x y,
      let t := Classical.choice (Trace.history Origin62.legal p)
      t.pt = eta y (oldIndex y t)

def Near : Prop :=
  (¬ Nonempty (Σ x : State 0, Origin x)) ∧
    ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree), ¬ free (projective61 f hn).1

def Consumer : Prop :=
  Row27.TVSpec → ∀ (s : Further) (w : ChartWork),
    R27Smooth62.SectorWork target (sectorT s (endFromData w)) →
    R27Smooth62.PlaneWork target (planeT s (endFromData w)) → PolynomialValues.Statement

#check Canonical
#check IsKaehlerDifferentialSheaf
#check IsLocallyFreeOfRank
#check IsExteriorPower
#check selectedLog
#check restIff
#check endFromData
#check applicationAtLine
#check Successor63.atCentre
#check Origin62.Rees.clears
#check Origin62.Rees.two
end R27Canonical64.Frozen
