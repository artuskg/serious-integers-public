import R31Children72

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
namespace R31Children72.Apply
open OAI.NumberTheory.EffectiveVojta.Solvers R31Image68 R31Histories70
open R31Resolve71 (Elsewhere)

def Final : Prop :=
  OnRoots @Elsewhere → Residual → R31Seven70.Guarded @R31Incidence71.Supply →
    R31Bridge71.Frames → solveSpec →
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem strongest (roots : OnRoots @Elsewhere) (rest : Residual)
    (supply : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (hs : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  Freeze.consume (reduceChildren rest) roots supply frames hs

/-- Same external hypotheses and conclusion via the modification route. -/
theorem direct (roots : OnRoots @Elsewhere) (rest : Residual)
    (supply : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (hs : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let h := both roots rest
  R31Incidence71.Apply.fullUse supply (R31Histories70.roots h.1)
    (R31Histories70.children h.2) (R31Bridge71.application frames).1 hs

theorem original (roots : OnRoots @Elsewhere) (child : OnChildren @Elsewhere)
    (supply : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (hs : solveSpec) :
    R31Resolve71.Freeze.Result :=
  strongest roots (R31Children72.split.mpr child) supply frames hs

#check (strongest : Final)
#check (direct : Final)
#check (Freeze.consume : Freeze.Consumer)
#check (R31Children72.split : Residual ↔ R31Image68.Freeze.ChildrenLiteral @Elsewhere)
#check (both : OnRoots @Elsewhere → Residual → R31Resolve71.Freeze.Target)
#check (R31Incidence71.Apply.original :
  R31Seven70.Guarded @R31Incidence71.Supply → R31Seven70.Guarded @R31Seven70.Incidence)
#check (R31Bridge71.toBridge : R31Bridge71.Frames → R31Refine70.Bridge)
#check (R31Walk57.positive_iff :
  solveSpec ↔ ∃ f : R31Walk57.Solver, Partrec f ∧ R31Walk57.Positive f)
end R31Children72.Apply
