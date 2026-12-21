import R31PlaneData68
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace Plane68Private
open R31Plane68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion Singular)
open R31Centres67
open R31Repair67 (Sq)
variable {K F : Type} [Field K] [Field F] {α p r z : K} {σ : K →+* ℂ} {q u : Request}
  {s t : Spec} {v : Pivot} {f : Solver} {a : State} {H G : Rows K q}

def Objective : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)
def Control : Prop := LegalCase ∧ NearCase ∧ R31Centres67.Cusp ∧ ClosedCentre
def Conditional : Prop := (Supplier → Target) ∧ (Outside ↔ Target) ∧ Joint
def Application : Prop := Objective → SplitFallback → Criterion → HighRoots →
  HighChildren → solveSpec → R31ShiftFreeze66.Full
def Final : Prop := Objective → SplitFallback → R31Faces66.NewtonStep → HighRoots →
  HighChildren → solveSpec → SkolemPositivity.Statement
#check (towerLaw : TowerLaw)
#check (R31Centres67.projectionIff : Projection ↔ PlaneFallback ∧ SplitFallback)
#check (R31Centres67.consume : FullTarget → R31Centres67.Application)
#check R31Repair67.sqHere
#check R31Shift66.normalizedMenu
#check R31Repair67.frameEquiv
#check R31Repair67.general
#check R31Faces66.requiredPair
#check R31Faces66.descend
#check R31Faces66.squareFace
#check R31Centres67.endpoint
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
#print Objective
#print R31Plane68.Target
#print R31Plane68.Supplier
#print R31Plane68.Outside
#print PlaneFallback
#print R31Plane68.SmallBox
#print R31Plane68.InBox
#print R31Plane68.box
#print R31Plane68.node
#print R31Plane68.baseRows
#print R31Plane68.pencil
#print R31Plane68.lastRows
#print R31Plane68.AllEnc
#print R31Plane68.Realized
#print R31Plane68.BoxLaw
#print R31Plane68.silent
#print R31Plane68.sample
#print R31Plane68.LiveCase
#print R31Plane68.LegalCase
#print R31Plane68.NearCase
#print Control
#print Conditional
#print R31Plane68.Joint
#print R31Plane68.Consumer
#print Application
#print R31Plane68.EndUse
#print Final
#print R31ShiftFreeze66.Full
end Plane68Private
end
