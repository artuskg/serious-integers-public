import R31General64
import R31Assembly64
import R31Transport64
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Join65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Assembly64 (Remaining MovingInputs OtherRequests Assembly AtEncoding Rest ServiceResult)
open R31Transport64 (NineProblem Strong)

open R31Roots57 R31Disc57 R31Expand56.Ready

def One (f : Solver) : Prop :=
  let r := observed (live_request f 1)
  letI := r.fld
  NineProblem r.α (movingQ 1)

def NineInput := ∀ f : Solver, Partrec f → Positive f → One f

def Here {f : Solver} {a : State} (h : Required f a) :=
  @LocalProblem (observed h).K (observed h).fld (observed h).α (ask a)

def Start (M : ℕ) := seedState (Moving.datum M) 0

def Away (a : State) := ∀ M : ℕ, 0 < M → a ≠ Start M

def OtherMoving : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ M : ℕ, 1 < M → ∀ req : Required f (Start M), Here req

def Roots : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Here req

def Children : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ a ∈ openState (install (payload (false,i))),
    Away a → (¬ ∃ j', j' ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Here req

def Recovered : Prop := ∀ (f : Solver) a (req : Required f a),
    (∃ j, j ∈ execute f (serve service) discriminant a) → Here req

def Equivalence : Prop := ∀ (f : Solver) a (req : Required f a),
  Here req ↔ Certified (ask a)

def Controls : Prop := ∀ f : Solver,
  Required f (Start 2) ∧ Start 2 ≠ Start 1 ∧
  (let r := observed (live_request f 2)
   letI := r.fld
   readP r.α (graphP (movingQ 2)) = C (Moving.P : r.K) * (X 0 - C 2) * (1 + X 1) + X 2 ∧
   readP r.α (graphP (movingQ 2)) ≠ C (Moving.P : r.K) * (X 0 - 1) * (1 + X 1) + X 2 ∧
   R31General64.Trial r.α (movingQ 2) 2)

def Result := R31Glue63.Uniform ∧ ServiceResult ∧ Frozen.Statement ∧ SkolemPositivity.Statement
def Consumer := NineInput → OtherRequests → solveSpec → Result
def Reduced := NineInput → OtherMoving → Roots → Children → solveSpec → Result

def Triple {A : Type} [CommRing A] (m x y t : A) : List A :=
  let b := x-m
  [x*t,b*x*(y-1),(m+1)*t+(m+1)*b^2*(y-1)+3*m*b*(b-1)]

def Twelve (f : Solver) (M : ℕ) : Prop :=
  let r := observed (live_request f M)
  letI := r.fld
  let q := movingQ M
  ∃ H : List (Small r.K (dimQ q+1)), H.length = 3 ∧
    H.map inc = Triple (C (M : r.K)) (X 0) (X 1) (X 2) ∧ R31General64.spanOne r.α q H ∧
    ∃ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) ∧ h.map (readP r.α) = H.map inc ∧
      ∃ e : Polys, let s : Spec := ((h,e),[],0)
      Closure r.α q s ∧ widthQ q s = 12 ∧ (pivots q s).length = 12 ∧
      ∀ v ∈ pivots q s, Avoid r.α (baseI q s v) (Test r.α q s v)

#check R31Assembly64.OtherRequests
#check (∀ f, One f → Remaining f)
#check (∀ (f : Solver) (M : ℕ), 0 < M → Twelve f M)
#check (∀ f, Required f (Start 2))
#check (Start 2 ≠ Start 1)
#check (OtherMoving → Roots → Children → OtherRequests)
#check Recovered
#check Controls
#check Consumer
#check Reduced
#check R31Glue63.endpoint
end R31Join65
end
