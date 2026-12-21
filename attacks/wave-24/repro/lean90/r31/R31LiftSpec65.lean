import R31General64
import R31Assembly64

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Lift65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site} {τ : RingP K →+* F} {i : Patch F}

open R31General64

def SameSite : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ρ : L →+* ℂ} {u : Request}
    {b : Spec} {w : Pivot} {z : Site}, InputData ρ β u →
    (∀ p ∈ b.1.1, Fits (dimQ u+1) p) → Closure β u b → w ∈ pivots u b →
    ∀ J : Ideal (RingP L), J.IsPrime → ideal β (baseI u b w) ≤ J →
    readP β z.1.1 ∉ J → Frame β u b w z → Test β u b w z

def Corner : Prop :=
  ∀ f : Solver, let r := observed (live_request f 1)
    letI := r.fld
    let u := movingQ 1
    ∃ (b : Spec) (z : Site) (J : Ideal (RingP r.K)),
      Closure r.α u b ∧ (1,0) ∈ pivots u b ∧ J.IsPrime ∧
      ideal r.α (siteI u b (1,0) z) ≤ J ∧ readP r.α z.1.1 ∉ J ∧
      X 5 ∈ J ∧ X 6 ∈ J ∧ X 0 ∈ J ∧ X 49 ∈ J ∧ Test r.α u b (1,0) z

def Two : Prop :=
  ∀ f : Solver, let r := observed (live_request f 2)
    letI := r.fld
    Trial r.α (movingQ 2) (2 : r.K) ∧
      readP r.α (graphP (movingQ 2)) ≠
        C (Moving.P : r.K) * (X 0 - 1) * (1 + X 1) + X 2

def EndUse : Prop :=
  AllFrames → solveSpec → Uniform ∧ R31Assembly64.ServiceResult ∧
    Frozen.Statement ∧ SkolemPositivity.Statement

def Target65 : Prop :=
  SameSite ∧ (AllFrames ↔ Uniform) ∧ Corner ∧ Two ∧ EndUse ∧
    (AllFrames → solveSpec → SkolemPositivity.Statement)

#check SameSite
#check Corner
#check Two
#check EndUse
#check Target65
end R31Lift65
end
