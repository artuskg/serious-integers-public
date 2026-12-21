import R31RefineData70
import Tail69Use
import R31ModelApply69
import R31Rows69
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Refine70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Star gap peak dropPeak)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Repair67 (SmallInc)
open R31Image68 (trim)
open R31Centres67 (entry)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
  {q : R31Query57.Request} {H G : Rows K q} {τ : RingP K →+* F}
def Target : Prop := R31Tail69.Supply
def Combined : Prop :=
  R31Image68.OnRoots @R31Model69.AtModification →
  R31Image68.OnChildren @R31Model69.AtModification → R31Rows69.Need →
  solveSpec → SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full
def Legal : Prop :=
  (∃ (c u d a : ℚ), locusUnit c u d a ≠ 0 ∧ c = 0 ∧ opp 0 0 c u d = -1 ∧
    opp 0 1 c u d = -1) ∧
  (∀ n, ∃ S, Schedule 3 (repeatP ℚ n) S)
def Near : Prop :=
  (∃ (c u d w : ℚ), c*(w-u*d) = 0 ∧ w ≠ u*d) ∧
  ¬ FrameAt (Ideal.span {node ℚ}) 4 1 0
theorem consume (h : Target) :
    R31Arrangement68.Remaining ∧ R31Centres67.SplitFallback ∧ Freeze69.EndType ∧ Combined :=
  ⟨remaining h,R31Tail69.splitFallback h,Check69.finalApplication h,
    fun r c o => R31Model69.Apply.combined r c (R31Rows69.assemble o).2 (remaining h)⟩
#check (consume : Supply → Remaining ∧ SplitFallback ∧ Freeze69.EndType ∧ Combined)
#check (R31NewtonJoin68.newton : R31Faces66.NewtonStep)
#check (R31Nine66.nine_input : R31Join65.NineInput)
#check (R31Shift66.otherMoving : R31Join65.OtherMoving)
#check (R31Walk57.positive_iff : solveSpec ↔ ∃ g : Solver, Partrec g ∧ Positive g)
#print LocalGoal
#print Contract
#print Chart
#print Test
#print Simultaneous
#print Bridge
#print Target
#print Supply
#print ReadyFrames
#print EndFrames
#print FrameAt
#print Legal
#print Near
#print consume
#print axioms consume
end R31Refine70
end
