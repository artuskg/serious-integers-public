import R31Installed76
import R31Supply72Apply
import R31Frames72Apply

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
namespace R31Installed76.Apply
open OAI.NumberTheory.EffectiveVojta.Solvers R31Image68 R31Histories70
open R31Resolve71 (Elsewhere)
open R31Walk57 (Solver Positive)

theorem childIff : Outstanding ↔ OnChildren @Elsewhere :=
  exactSplit.symm.trans R31Children72.split

theorem child (h : Outstanding) : OnChildren @Elsewhere :=
  Freeze.children (discharge h)

theorem original (roots : OnRoots @Elsewhere) (rest : R31Children72.Residual)
    (supply : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (spec : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  Freeze.consume rest roots supply frames spec

/-- Instantiate the frozen consumer exactly once with the two remaining
branches. The other geometry and external solver arguments are unchanged. -/
theorem strongest (roots : OnRoots @Elsewhere) (rest : Outstanding)
    (supply : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (spec : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  Freeze.consume (discharge rest) roots supply frames spec

/-- Four T72 internal hypotheses at the complete endpoint. Apart enters
via the equivalence with Tail.Supply, without manufacturing Frames. -/
theorem four (piv : R31Seven70.Guarded @R31Supply72.Apply.Pivots)
    (apart : R31Frames72.Apply.Apart) (roots : OnRoots @R31Roots72.Apply.Remaining)
    (rest : R31Children72.Residual) (spec : solveSpec) :
    R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
      R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
      SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Frames72.Apply.viaApart apart (R31Roots72.Apply.roots roots)
    (R31Children72.split.mp rest) (R31Supply72.Apply.characterization.mp piv) spec

theorem viaSplit (piv : R31Seven70.Guarded @R31Supply72.Apply.Pivots)
    (apart : R31Frames72.Apply.Apart) (roots : OnRoots @R31Roots72.Apply.Remaining)
    (rest : Outstanding) (spec : solveSpec) :
    R31Tail69.Supply ∧ R31Resolve71.Freeze.Result :=
  four piv apart roots (discharge rest) spec

theorem viaPositive (piv : R31Seven70.Guarded @R31Supply72.Apply.Pivots)
    (apart : R31Frames72.Apply.Apart) (roots : OnRoots @R31Roots72.Apply.Remaining)
    (rest : Outstanding) (f : Solver) (hr : Partrec f) (hp : Positive f) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  (viaSplit piv apart roots rest (R31Walk57.positive_iff.mpr ⟨f,hr,hp⟩)).2.2.2.2.2

#check (Freeze.consume : Freeze.Consumer)
#check (discharge : Outstanding → R31Children72.Residual)
#check (child : Outstanding → R31Image68.Freeze.ChildrenLiteral @Elsewhere)
#check (original : R31Children72.Apply.Final)
#check (R31Children72.Apply.strongest : R31Children72.Apply.Final)
#check (R31Roots72.Apply.iffOriginal : OnRoots @R31Roots72.Apply.Remaining ↔ OnRoots @Elsewhere)
#check (R31Supply72.Apply.characterization :
  R31Seven70.Guarded @R31Supply72.Apply.Pivots ↔ R31Seven70.Guarded @R31Incidence71.Supply)
#check (R31Frames72.Apply.reduced : R31Tail69.Supply ↔ R31Frames72.Apply.Apart)
#check (R31Walk57.positive_iff : solveSpec ↔ ∃ f : Solver, Partrec f ∧ Positive f)
end R31Installed76.Apply
