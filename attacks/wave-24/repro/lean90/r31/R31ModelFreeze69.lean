import R31ModelData69
import R31ImageControl68
import R31Plane68
import R31Arrangement68
import R31NewtonJoin68

/-! Frozen interface. All geometry is before taking the kernel of the Segre map. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Model69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68

def Final : Prop := OnRoots @AtModification → OnChildren @AtModification →
  R31Plane68.Outside → R31Arrangement68.Remaining → solveSpec →
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

def Legal : Prop := Strict ℚ 1 (quad^2) ∧
  ReducedChart (RingHom.ker (AlgHom.id ℚ (Small ℚ 1)).toRingHom) 1 (quad^2) ∧ DoublePoint
def Near : Prop := ZeroPivot ∧
  ¬ Restricts (RingHom.id ℚ) (fun _ => 1) 0 (⊥ : Ideal (Small ℚ 1)) ∧
  ¬ Free (d := 1) (B := ℚ) (k := ℚ) [(1,fun _ => 1),(1,fun _ => 1)]

namespace Freeze
theorem useGoal (h : Goal) (p : R31Plane68.Outside) (s : R31Arrangement68.Remaining)
    (hs : solveSpec) : SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let f := R31Image68.application (R31Faces66.criterion R31NewtonJoin68.newton)
    (R31Plane68.planeIff.mp p) (R31Arrangement68.ofTail s).2 h.1 h.2 hs
  ⟨f.1.2.2.2,f⟩

theorem useTarget (h : Target) : Final :=
  fun r c => useGoal (h.2.2.2.2.2 r c)

#check (useTarget : Target → Final)
#check (R31Image68.Control.doublePoint : DoublePoint)
#check (R31Image68.Control.zeroPivot : ZeroPivot)
#check (fun h : OnRoots @AtModification => (h : R31Image68.Freeze.RootsLiteral @AtModification))
#check (fun h : OnChildren @AtModification => (h : R31Image68.Freeze.ChildrenLiteral @AtModification))
#check (fun h : R31Image68.Freeze.RootsLiteral @AtModel => (h : OnRoots @AtModel))
#check (fun h : R31Image68.Freeze.ChildrenLiteral @AtModel => (h : OnChildren @AtModel))
set_option pp.universes true
set_option pp.explicit true
#print Target
#print Legal
#print Near
#print Goal
#print Final
#print Modification
#print RegularTuple
#print Strict
#print Cotangent
#print Branches
#print DerivAt
#print Normalize
#print PairChart
#print Restriction
#print FiniteSurjection
#print SmoothTransfer
#print Realization
#print Transport
#print useGoal
#print useTarget
#print axioms useGoal
#print axioms useTarget
end Freeze
end R31Model69
end
