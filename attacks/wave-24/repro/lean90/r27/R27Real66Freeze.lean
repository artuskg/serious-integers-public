import R27Plane65
import R27Sector65
import R27Tail65
import R27Line65

noncomputable section
namespace R27Real66.Frozen
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 Area58 R27Plane65 Filter
open scoped Topology
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

def Goal : Prop :=
  ∀ tails : Tails, ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    (∀ h : Y.big, LogFrame (Y.surface h) → RealModels Y) ∧
    (¬Y.big → Low Y → OnePower z)

def StaticGoal : Prop :=
  ∀ tails : Tails, ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ∀ h : Y.big, LogFrame (Y.surface h) → ChartsAt Y

def Consumer : Prop :=
  ∀ (_ : TVSpec) (tails : Tails)
    (_ : R27Smooth62.SectorWork target (sectorT further (endGoal tails))),
    Goal → PolynomialValues.Statement

def diagPt (z : Plane) : XY := ((z.1:ℝ)^2+1,(z.1:ℝ)^2+1)
def cancel (u : XY) : ℝ := (u.2-u.1)^2
def Legal : Prop :=
  Atlas diagPt (fun z => (diagPt z).1) (axesTests cancel) ∧
  ∀ r : ℝ, Atlas (fun z => ((diagPt z).1-r,(diagPt z).2)) (fun z => (diagPt z).1)
    (productTests (fun u => (u.2-(u.1+r))^2))

def Near : Prop :=
  (∀ x : ℝ, HasFDerivAt cancel (0 : XY →L[ℝ] ℝ) (x,x)) ∧
  ∀ ε M : ℝ, 0 < ε → ∃ z : Plane, ∃ t : ℝ, 0 < t ∧ t < ε ∧
    M < cancel ((diagPt z).1*(1+t),(diagPt z).2)

def SplitTest : Prop :=
  ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f), Regular f → 0 < f.totalDegree →
    (Y.big ↔ R27Sector65.PoleSupply Y ∧ R27Sector65.GenericPair Y)

def Common : Prop :=
  ∀ {f : BinaryPolynomial} {T : Blowup60.Tower f} (z : Reached T),
    Regular f → 0 < f.totalDegree →
    (OnePower z ↔ ∃ (r : ℕ) (_ : ∀ i, r ∉ z.t.bad i) (h : f - r ≠ 0)
      (u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R)
      (C : Seat59.Charts z.y.G z.t.D f r),
      let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
      R27Sector65.PoleSupply A ∧ R27Sector65.GenericPair A ∧ RealModels A)

#check Goal
#print Goal
#check Consumer
#print Consumer
#print Legal
#print Near
#print StaticGoal
#print SplitTest
#print Common
end R27Real66.Frozen
