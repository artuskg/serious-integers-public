import R31CentresTypes67
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Centres67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData ResidualRoots ResidualChildren Criterion)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {f : Solver} {a : State}

namespace Freeze
def Objective : Prop := FullTarget
def PartialTarget : Prop := Milestone
def Control : Prop := Legal ∧ Near
def Consumer : Prop := FullTarget → Criterion → HighRoots → HighChildren →
  solveSpec → R31ShiftFreeze66.Full
def ConditionalConsumer : Prop := Milestone → Projection → Criterion → HighRoots →
  HighChildren → solveSpec → R31ShiftFreeze66.Full
def Final : Prop := FullTarget → R31Faces66.NewtonStep → HighRoots →
  HighChildren → solveSpec → SkolemPositivity.Statement
#check (R31Faces66.observeOffGrid : R31Faces66.Miss)
#check (R31Faces66.observeFixed :
  R31Faces66.GoodSeed R31Faces66.fixed R31Faces66.List12 12 false)
#check (R31Shift66.application : Roots → Children → solveSpec → R31ShiftFreeze66.Full)
#check (R31Faces66.projective : ∀ {L : Type} [Field L] {β : L} {ι : L →+* ℂ}
  {u : Request} [NumberField L], InputData ι β u → ProjectiveData β u → LocalProblem β u)
#print Objective
#print FullTarget
#print Projection
#print ProjectRows
#print Ratio
#print OnImages
#print Actual
#print Split
#print Arrangement
#print PlaneFallback
#print SplitFallback
#print Legal
#print Near
#print HighRoots
#print HighChildren
#print Reduction
#print Application
#print R31ShiftFreeze66.Full
#print Milestone
#print LocalLaws
#print Substitution
#print Overlap
#print TorusInverse
#print Transverse
#print Orders
#print Stage
#print Move
#print Descent
#print Cusp
#print Misses
#print ClosedCentre
#print Tower
#print Correction
#print TowerLaw
#print ProjectionLaw
#print Consumer
#print ConditionalConsumer
#print Final
end Freeze
end R31Centres67
end
