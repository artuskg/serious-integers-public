import R31NewtonFreeze67
import R31Faces66
import R31Nine66
import R31Shift66
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Endpoint67
open R31Newton67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Join65 (Roots Children Result)
open R31Faces66
open R31Disc57


theorem controls : Controls :=
  ⟨observeFixed, observeZero, observeOffGrid, squareFace 1 one_ne_zero⟩

theorem endpoint (geom : NewtonStep) (rr : ResidualRoots) (rc : ResidualChildren)
    (solver : solveSpec) : SkolemPositivity.Statement := by
  obtain ⟨r,c,_⟩ := residual (criterion geom)
  exact R31Shift66.endpoint (r.mpr rr) (c.mpr rc) solver

theorem application (geom : NewtonStep) (rr : ResidualRoots) (rc : ResidualChildren)
    (solver : solveSpec) : R31ShiftFreeze66.Full :=
  applyStrong geom R31Nine66.nine_input R31Shift66.otherMoving rr rc solver

theorem alternative (geom : NewtonStep) (fallback : Fallback) (solver : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full := by
  obtain ⟨_,r,c⟩ := R31Faces66.full geom fallback
  exact ⟨R31Shift66.endpoint r c solver, R31Shift66.application r c solver⟩

theorem ofTable (chart : ChartTarget) (data : Supply) : NewtonStep := by
  intro f a away stuck req good
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨W,hw,tab⟩ := data f a away stuck req good
  exact ⟨W,hw,chart r.input good W hw tab⟩

theorem consume (chart : ChartTarget) (data : Supply) (rr : ResidualRoots)
    (rc : ResidualChildren) (solver : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  ⟨endpoint (ofTable chart data) rr rc solver, application (ofTable chart data) rr rc solver⟩

#check (endpoint : Joint)
#check (application : Strong)
#check (alternative : Alternative)
#check (consume : Consumer)
end R31Endpoint67
end
