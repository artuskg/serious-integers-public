import R31ArrangementTypes68
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Arrangement68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion)
open R31Centres67
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : R31Query57.Request}
  {H G : Rows K q} {v : Pivot} {f : Solver} {a : State}

def Repeated : Prop :=
  let p : RingP ℚ := X 0 - 1
  let r : RingP ℚ := X 1 - 1
  marked 3 [p,p,r] [p,r] ∧
    (∀ e t u v : ℚ, e*t + ((1+e*u)-1)^2*((1+e*v)-1) = e*(t+e^2*u^2*v)) ∧
    (∀ x y : ℚ, x=1 → y=1 → (x-1)^2*(y-1) = 0)

def Coordinate : Prop := Schedule 3 [(X 0 : RingP ℚ), X 0, X 1] []

def NearMiss : Prop :=
  ¬ ∃ L : List (RingP ℚ), X 0 ^ 2 + 1 = L.prod ∧ ∀ p ∈ L, p.totalDegree ≤ 1

def Evidence : Prop :=
  PrefixLaw ∧ KernelLaw ∧ FactorLaw ∧ InverseLaw ∧ Separation ∧ Lifted ∧ Padding ∧ Repeated ∧ Coordinate ∧ NearMiss ∧
    (Remaining → Strong ∧ SplitFallback) ∧ FinalUse

namespace Freeze
def Objective : Prop := ∀ (g : Solver) a, Away a →
  (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
  ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)

def Controls : Prop := Repeated ∧ Coordinate ∧ NearMiss
def Consumer : Prop := Objective → PlaneFallback → Criterion → HighRoots →
  HighChildren → solveSpec → R31ShiftFreeze66.Full
def WithTail : Prop := Evidence → Remaining → Strong ∧ SplitFallback
def Endpoint : Prop := Evidence → Remaining → PlaneFallback → Criterion → HighRoots →
  HighChildren → solveSpec → R31ShiftFreeze66.Full
#check (R31Centres67.projectionLaw : ProjectionLaw)
#check (R31Centres67.towerLaw : TowerLaw)
#check (R31Centres67.application : Reduction → Application)
#check (R31Centres67.roots : PlaneFallback → Objective → (R31Faces66.ResidualRoots ↔ HighRoots))
#check (R31Centres67.children : PlaneFallback → Objective → (R31Faces66.ResidualChildren ↔ HighChildren))
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.letVarTypes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#print Objective
#print SplitFallback
#print Strong
#print Split
#print Arrangement
#print ProjectRows
#print OnImages
#print Ratio
#print ImageIdeal
#print ProjectiveData
#print Schedule
#print marked
#print locus
#print lin
#print axes
#print splitList
#print shrink
#print wordsOf
#print raw
#print packet
#print startRows
#print atRow
#print Reads
#print ChartsFor
#print crossSlot
#print joined
#print sliceHom
#print numer
#print relations
#print Saturated
#print Transform
#print SequenceLaw
#print Tail
#print PrefixResult
#print PrefixLaw
#print Remaining
#print KernelLaw
#print FactorLaw
#print InverseLaw
#print Separation
#print Lifted
#print Padding
#print Repeated
#print Coordinate
#print NearMiss
#print Controls
#print Consumer
#print FinalUse
#print Evidence
#print WithTail
#print Endpoint
#print R31ShiftFreeze66.Full
end Freeze

end R31Arrangement68
end
