import R31Frames72
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Frames72.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Refine70 (repeatP familyQ framesIff)
open R31Image68 (OnRoots OnChildren)
open R31Resolve71 (Elsewhere)
open scoped Classical

theorem target (h : Construction) : Freeze.Target := frames h

theorem bridge (h : Construction) : R31Refine70.Bridge :=
  R31Bridge71.toBridge (target h)

theorem supply (h : Construction) : R31Tail69.Supply :=
  R31Refine70.supplyOfBridge (bridge h)

/-- Here Construction remains a hypothesis. The other three geometric
inputs and the external positive solver are literal inherited types. -/
theorem strongest (h : Construction)
    (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (spec : solveSpec) :
    R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
    R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  Freeze.consume (target h) r c g spec

theorem atPositive (h : Construction)
    (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply)
    (f : Solver) (hr : Partrec f) (hp : R31Walk57.Positive f) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  (strongest h r c g (R31Walk57.positive_iff.mpr ⟨f,hr,hp⟩)).2.2.2.2.2

/-- The separate square result applies directly to the original existential
tail. It makes no assertion about the exact Built list. -/
def SquareCase {K : Type} [Field K] (α : K) (q : Request) : Prop :=
  dimQ q = 4 ∧ degreeP (graphP q) = 2 ∧ splitList α q (repeatP K 0)

def Witness {K : Type} [Field K] (α : K) (q : Request) : Prop :=
  ∃ L S, splitList α q L ∧ Schedule (dimQ q-1) L S ∧
    ReadyFrames α q (grow q (startRows q L) (S.map (packet q))) L

theorem atSquare {K : Type} [Field K] {σ : K →+* ℂ} {α : K} {q : Request}
    (iso : Isolates (fieldQ q) (σ α)) (hit : SquareCase α q) : Witness α q := by
  obtain ⟨hd,deg,sl⟩ := hit
  obtain ⟨F,fld,t,ker⟩ := torus_field iso
  obtain ⟨S,sch⟩ := schedule 3 (repeatP K 0)
  have fr := Square.terminal iso hd deg sl sch ker
  refine ⟨_,S,sl,by rw [hd];exact sch,Square.fixes K q,Square.powers K hd,?_⟩
  change EndFrames α q (grow q (Square.stageRows q S) (strips q (repeatP K 0) ++ Square.fixes K q))
    (repeatP K 0).prod
  rw [Square.sameList]
  exact (framesIff ker _ _).mpr fr

theorem forSource {K : Type} [Field K] {σ : K →+* ℂ} {α : K} {source : Request}
    (iso : Isolates (fieldQ source) (σ α)) :
    let q := familyQ source 0
    SquareCase α q ∧ Witness α q ∧ Square.Realized α q := by
  intro q
  have real := Square.realized iso
  have test : SquareCase α q := ⟨rfl,R31Refine70.syntaxDegree source 0,real.2.1⟩
  exact ⟨test,atSquare (q := q) (σ := σ) iso test,real⟩

theorem actualSquare :
    let r := observed (live_request (fun _ => Part.none) 1)
    letI := r.fld
    let q := familyQ (movingQ 1) 0
    SquareCase r.α q ∧ Witness r.α q ∧ Square.Realized r.α q := by
  intro r
  let := r.fld
  let := r.nf
  exact forSource (source := movingQ 1) (σ := r.σ) r.input.isolated

def Apart : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ¬ SquareCase r.α (ask a) → Witness r.α (ask a)

theorem reduced : R31Tail69.Supply ↔ Apart := by
  constructor
  · intro h g a aw st req bad large sp r
    let := r.fld
    exact fun _ => h g a aw st req bad large sp
  intro h g a aw st req bad large sp r
  let := r.fld
  let := r.nf
  by_cases hit : SquareCase r.α (ask a)
  · exact atSquare r.input.isolated hit
  exact h g a aw st req bad large sp hit

theorem viaApart (h : Apart)
    (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (spec : solveSpec) :
    R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
    R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let both := R31Resolve71.Apply.joint r c
  let tail := reduced.mpr h
  ⟨tail,R31Seven70.Apply.fullUse (R31Incidence71.Apply.original g) both.1 both.2 tail spec⟩

#check (Freeze.consume : Freeze.Consumer)
#check (target : Construction → R31Bridge71.Frames)
#check (R31Bridge71.toBridge : R31Bridge71.Frames → R31Refine70.Bridge)
#check (R31Refine70.supplyOfBridge : R31Refine70.Bridge → R31Tail69.Supply)
#check (R31Resolve71.Apply.strongest : R31Resolve71.Apply.Final)
#check (R31Walk57.positive_iff : solveSpec ↔ ∃ f : Solver, Partrec f ∧ R31Walk57.Positive f)
#check (strongest : Construction → R31Image68.Freeze.RootsLiteral @Elsewhere →
  R31Image68.Freeze.ChildrenLiteral @Elsewhere →
  R31Seven70.Guarded @R31Incidence71.Supply → solveSpec →
  R31Tail69.Supply ∧ R31Resolve71.Freeze.Result)
#check (viaApart : Apart → R31Image68.Freeze.RootsLiteral @Elsewhere →
  R31Image68.Freeze.ChildrenLiteral @Elsewhere →
  R31Seven70.Guarded @R31Incidence71.Supply → solveSpec →
  R31Tail69.Supply ∧ R31Resolve71.Freeze.Result)
end R31Frames72.Apply
end
