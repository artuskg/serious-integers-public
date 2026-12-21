import R31SeedA65
import R31SeedB65
import R31Join65
import R31Lift65

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31NineFreeze66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31General64 (AllFrames FramesOnly)
open R31Transport64 (NineProblem Seed Outside Guard)
open R31Assembly64 (MovingInputs Remaining OtherRequests Assembly ServiceResult)
open R31Join65 (One NineInput AllAt Start Here OtherMoving Roots Children Result)

/- Statements only. All geometry below uses the imported predicates. -/
def LocalAt (f : Solver) : Prop :=
    let r := observed (live_request f 1)
    letI := r.fld
    LocalProblem r.α (movingQ 1) ∧ FramesOnly r.α (movingQ 1) ∧ Relative r.α (movingQ 1)

def Reuse : Prop :=
  ∀ (f : Solver) (req : Required f (Start 1)),
    let r := observed req
    letI := r.fld
    r = observed (live_request f 1) ∧ NineProblem r.α (ask (Start 1)) ∧
      Here req ∧ FramesOnly r.α (ask (Start 1)) ∧ Relative r.α (ask (Start 1))

def Outcome : Prop :=
    Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      Assembly f ∧ AllAt f ∧ Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r)

def FinalConsumer : Prop :=
  ∀ (_joined : ∀ f : Solver, One f), OtherRequests → solveSpec → Outcome

def Legal {K : Type} [Field K] (α : K) (q : Request) (s : Spec) : Prop :=
  (7,1) ∈ pivots q s ∧ slot q (7,1) = 29 ∧
  ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s (7,1)) ≤ Q ∧ Outside Q ∧
    Guard Q (slot q (7,1)) ∧ X 5 ∈ Q ∧ X 41 ∈ Q ∧ X 31 ∈ Q ∧
    readP α (boundary q (7,1)) ∈ Q ∧
    ∃ l, Seed α q s (7,1) l ∧ readP α l.1.1 ∉ Q

def Miss {K : Type} [Field K] (α : K) (q : Request) (s : Spec) : Prop :=
  (11,1) ∈ pivots q s ∧ slot q (11,1) = 45 ∧
  ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s (11,1)) ≤ Q ∧ Outside Q ∧
    (24 ≤ slot q (11,1) → X (slot q (11,1)-24) ∈ Q) ∧
    X 33 ∉ Q ∧ ¬ Guard Q (slot q (11,1)) ∧
    X 33 + 1 ∈ Q ∧ X 46 ∈ Q ∧ X 47 ∈ Q ∧
    X 33*X 47+C (Moving.P : K)*(1-X 33*X 46)*(1+X 33) ∈ Q

/-- Even the legal and invalid examples use one and the same closure.
The universal clause also tests every compatible presentation. -/
def Trials : Prop :=
  ∀ f : Solver, let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    (∃ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
      s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) ∧ Closure r.α q s ∧
      Legal r.α q s ∧ Miss r.α q s) ∧
    (∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
      s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) → Closure r.α q s →
      Legal r.α q s ∧ Miss r.α q s)

def Target : Prop :=
  (∀ f : Solver, One f) ∧ NineInput ∧ R31Transport64.Full ∧
  (∀ f : Solver, LocalAt f) ∧ Reuse ∧
  (∀ f : Solver, AllAt f) ∧ (∀ f : Solver, Remaining f) ∧ MovingInputs ∧
  (Uniform ↔ OtherRequests) ∧ (AllFrames ↔ OtherRequests) ∧
  (AllFrames ↔ OtherMoving ∧ Roots ∧ Children) ∧
  (OtherRequests → solveSpec → Outcome) ∧
  (OtherMoving → Roots → Children → solveSpec → Result) ∧
  (OtherRequests → solveSpec → SkolemPositivity.Statement) ∧
  Trials ∧ R31Join65.Controls ∧ FinalConsumer

#check LocalAt
#check Reuse
#check Outcome
#check FinalConsumer
#check Legal
#check Miss
#check Trials
#check Target
#check (R31Join65.apply_original : NineInput → OtherRequests → solveSpec → Outcome)
#check (R31Join65.apply_reduced : NineInput → OtherMoving → Roots → Children → solveSpec → Result)
#check (R31Lift65.equivalence : AllFrames ↔ Uniform)
#check (R31Assembly64.complete_uniform : MovingInputs → OtherRequests → Uniform)
#check R31SeedA65.seedsA
#check R31SeedB65.seedsB
#check R31Lift65.local_iff
#check R31Transport64.observedNine
#check R31Join65.all_at
#check R31Join65.moving_inputs
end R31NineFreeze66
end
