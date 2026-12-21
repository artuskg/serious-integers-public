import R31Model69
import R31ModelFreeze69
set_option autoImplicit false
noncomputable section
namespace R31Model69.Apply
open R31Image68
open OAI.NumberTheory.EffectiveVojta.Solvers

theorem combined (r : OnRoots @AtModification) (c : OnChildren @AtModification)
    (p : R31Plane68.Outside) (h : R31Arrangement68.Remaining) (hs : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let models := transport r c
  let full := R31Image68.application (R31Faces66.criterion R31NewtonJoin68.newton)
    (R31Plane68.planeIff.mp p) (R31Arrangement68.ofTail h).2 models.1 models.2 hs
  ⟨full.1.2.2.2,full⟩

theorem statement (r : OnRoots @AtModification) (c : OnChildren @AtModification)
    (p : R31Plane68.Outside) (h : R31Arrangement68.Remaining) (hs : solveSpec) :
    SkolemPositivity.Statement := (combined r c p h hs).1

#check (combined : Final)
#check (R31Model69.Freeze.useTarget R31Model69.target : Final)
end R31Model69.Apply
end
