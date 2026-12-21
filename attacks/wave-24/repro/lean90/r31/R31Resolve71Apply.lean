import R31Resolve71

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
namespace R31Resolve71.Apply
open OAI.NumberTheory.EffectiveVojta.Solvers R31Image68 R31Histories70

def Final : Prop :=
  OnRoots @Elsewhere → OnChildren @Elsewhere →
  R31Seven70.Guarded @R31Seven70.Incidence → R31Refine70.Bridge → solveSpec →
  R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
    R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

/-- Both literal paths still carry the original Required evidence. -/
theorem joint (roots : OnRoots @Elsewhere) (children : OnChildren @Elsewhere) :
    OnRoots @R31Model69.AtModification ∧ OnChildren @R31Model69.AtModification :=
  ⟨R31Histories70.roots (reduceRoots roots),R31Histories70.children (reduceChildren children)⟩

/-- The fixed consumer is applied to the *two* reduced histories together. -/
theorem strongest (roots : OnRoots @Elsewhere) (children : OnChildren @Elsewhere)
    (guarded : R31Seven70.Guarded @R31Seven70.Incidence)
    (bridge : R31Refine70.Bridge) (spec : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Resolve71.Freeze.consume (reduction roots children) guarded bridge spec

theorem direct (roots : OnRoots @Elsewhere) (children : OnChildren @Elsewhere)
    (guarded : R31Seven70.Guarded @R31Seven70.Incidence)
    (bridge : R31Refine70.Bridge) (spec : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Histories70.Apply.strongest (reduceRoots roots) (reduceChildren children)
    (R31Seven70.compression guarded).2 (R31Refine70.supplyOfBridge bridge) spec

#check (strongest : Final)
#check (strongest : R31Image68.Freeze.RootsLiteral @Elsewhere →
  R31Image68.Freeze.ChildrenLiteral @Elsewhere →
  R31Seven70.Guarded @R31Seven70.Incidence → R31Refine70.Bridge → solveSpec →
  R31Resolve71.Freeze.Result)
#check (R31Resolve71.Freeze.consume : R31Resolve71.Freeze.Consumer)
#check (reduction : OnRoots @Elsewhere → OnChildren @Elsewhere → R31Resolve71.Freeze.Target)
#check (trial : Trial)
#check (R31Walk57.positive_iff :
  solveSpec ↔ ∃ f : R31Walk57.Solver, Partrec f ∧ R31Walk57.Positive f)
end R31Resolve71.Apply
