import R31Join65
import R31SeedA65
import R31SeedB65
import R31Lift65
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31ShiftFreeze66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Join65 (Here Start OtherMoving Roots Children NineInput Result)

def Target : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ M : ℕ, 1 < M → ∀ req : Required f (Start M), Here req

def AllPositive : Prop := ∀ (f : Solver) (M : ℕ), 0 < M →
  ∀ req : Required f (Start M), Here req

def Full : Prop := Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      R31Assembly64.Assembly f ∧ R31Join65.AllAt f ∧ R31Assembly64.Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r)

theorem legal (f : Solver) : Required f (Start 2) ∧ Start 2 ≠ Start 1 :=
  ⟨(R31Join65.controls f).1,(R31Join65.controls f).2.1⟩

theorem near :
    (R31Join65.Triple (2:ℚ) 3 1 0)[2]? = some 0 ∧
    (R31Join65.diagonalRows (2:ℚ) 3 1 0)[2]? = some (-3 : ℚ) :=
  R31Join65.distinct_rows

theorem useTwo (m : Target) (f : Solver) (hr : Partrec f) (hp : Positive f) :
    Here (legal f).1 := m f hr hp 2 (by decide) (legal f).1

theorem consume (m : Target) (r : Roots) (c : Children) :
    R31Assembly64.OtherRequests := R31Join65.split_requests m r c

theorem application (m : OtherMoving) (n : NineInput) (r : Roots) (c : Children)
    (hs : solveSpec) : Full := R31Join65.apply_original n (consume m r c) hs

#check (consume : OtherMoving → Roots → Children → R31Assembly64.OtherRequests)
#check (application : Target → NineInput → Roots → Children → solveSpec → Full)
#check (R31Join65.apply_reduced : NineInput → Target → Roots → Children → solveSpec → Result)
#check (R31Join65.controls : R31Join65.Controls)
#print R31Join65.OtherMoving
#print R31Join65.Here
#print R31Glue63.LocalProblem
#print Target
#print AllPositive
#print Full
#print axioms legal
#print axioms near
#print axioms useTwo
#print axioms consume
#print axioms application
end R31ShiftFreeze66
end
