import R31RootMoment76

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31RootMoment76.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69 R31Histories70
open R31Resolve71 (Matches Elsewhere)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Roots72 (Reflected PowerCase RectCase Display)
open R31Roots72.Apply (Obstruction Remaining)

/-- Only guarded roots whose entire base is coefficient-paired remain.
Strong is derived uniformly from the absence of a display. It is not a
request for a choice of passing views. -/
def Residual : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Bad req → ¬ Sq req →
      4 ≤ dimQ (ask (seedState d k)) → ¬ Split req → ¬ Matches req →
      Reflected req → ¬ PowerCase req → ¬ RectCase req → ¬ Display req →
      Obstruction req → Restrictions d k req → Strong req → AtResolution req

/-- Exclusion also works directly at the frozen root binders. -/
theorem removed :
    ∀ f : Solver, Partrec f → Positive f →
    ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
      (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
      ∀ req : Required f (seedState d k), Bad req → ¬ Sq req →
        4 ≤ dimQ (ask (seedState d k)) → ¬ Split req → ¬ Matches req →
        Reflected req → ¬ PowerCase req → ¬ RectCase req → ¬ Display req →
        Obstruction req → Incompatible d k req → AtResolution req := by
  intro f _ _ d k hl _ _ _ req _ _ _ _ _ _ _ _ _ _ hit
  exact (excludeLive hl req hit).elim

theorem reduce (h : Residual) : OnRoots @Remaining := by
  intro f hr hp d k hl ph aw stuck req bad sq high sp mt refl pw rect dis ob
  exact h f hr hp d k hl ph aw stuck req bad sq high sp mt refl pw rect dis ob
    (restrictLive hl req rect) (blocked req dis)

theorem equivalent : Residual ↔ OnRoots @Remaining := by
  refine ⟨reduce,?_⟩
  intro h f hr hp d k hl ph aw stuck req bad sq high sp mt refl pw rect dis ob _ _
  exact h f hr hp d k hl ph aw stuck req bad sq high sp mt refl pw rect dis ob

theorem frozen (h : Residual) : R31RootMoment76.Freeze.Target :=
  R31RootMoment76.Freeze.locked.mpr (reduce h)

theorem atOriginal (h : Residual) : R31Roots72.Freeze.Target :=
  R31Roots72.Apply.iffOriginal.mp (reduce h)

theorem exactRoot : Residual ↔ R31Roots72.Freeze.Target :=
  equivalent.trans R31Roots72.Apply.iffOriginal

/-- The contrapositive in this direction uses actual success of execution
from AtResolution. It never infers failure from a moment obstruction. -/
def Exclusion : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Bad req → ¬ Sq req →
      4 ≤ dimQ (ask (seedState d k)) → ¬ Split req → ¬ Matches req →
      Reflected req → ¬ PowerCase req → ¬ RectCase req → ¬ Display req →
      Restrictions d k req → Strong req → False

theorem canExclude : Exclusion ↔ Residual := by
  constructor
  · intro h f hr hp d k hl ph aw stuck req bad sq high sp mt refl pw rect dis _ limits strong
    exact (h f hr hp d k hl ph aw stuck req bad sq high sp mt refl pw rect dis limits strong).elim
  intro h f hr hp d k hl ph aw stuck req bad sq high sp mt refl pw rect dis limits strong
  exact stuck (R31Children72.succeeds hr hp req (h f hr hp d k hl ph aw stuck req
    bad sq high sp mt refl pw rect dis (obstruction req strong) limits strong))

def Final : Prop :=
  Residual → R31Children72.Residual → R31Seven70.Guarded @R31Supply72.Apply.Pivots →
    R31Frames72.Construction → solveSpec → R31RootMoment76.Freeze.Result

theorem strongest (r : Residual) (c : R31Children72.Residual)
    (p : R31Seven70.Guarded @R31Supply72.Apply.Pivots) (h : R31Frames72.Construction)
    (s : solveSpec) : R31RootMoment76.Freeze.Result :=
  R31RootMoment76.Freeze.consume (frozen r) c p h s

theorem direct (r : Residual) (c : R31Children72.Residual)
    (p : R31Seven70.Guarded @R31Supply72.Apply.Pivots) (h : R31Frames72.Construction)
    (s : solveSpec) : R31RootMoment76.Freeze.Result :=
  ⟨R31Frames72.Apply.supply h,R31Children72.Apply.direct (atOriginal r) c
    (R31Supply72.Apply.characterization.mp p) (R31Frames72.frames h) s⟩

theorem inherited (r : Residual) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (b : R31Bridge71.Frames)
    (s : solveSpec) : R31Roots72.Freeze.Result :=
  R31RootMoment76.Freeze.original (frozen r) c g b s

theorem positive (r : Residual) (c : R31Children72.Residual)
    (p : R31Seven70.Guarded @R31Supply72.Apply.Pivots) (h : R31Frames72.Construction)
    (f : Solver) (hr : Partrec f) (hp : Positive f) : R31RootMoment76.Freeze.Result :=
  strongest r c p h (R31Walk57.positive_iff.mpr ⟨f,hr,hp⟩)

#check (strongest : Final)
#check (direct : Final)
#check (reduce : Residual → R31Image68.Freeze.RootsLiteral @Remaining)
#check (atOriginal : Residual → OnRoots @Elsewhere)
#check (R31RootMoment76.Freeze.consume : R31RootMoment76.Freeze.Consumer)
#check (R31Walk57.positive_iff : solveSpec ↔ ∃ f : Solver, Partrec f ∧ Positive f)
end R31RootMoment76.Apply
end
