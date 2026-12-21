import R31FanFreeze67
import R31Fan67
import R31Newton67
import R31Centres67
import R31Repair67
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66
open R31Repair67 (AtRoots AtChildren AtImage Sq)
namespace JoinFreeze68

def Transfer : Prop :=
  ∀ {K : Type} [Field K] (α : K) (q : Request) (W : List Words),
    R31Fan67.Data q (readP α (graphP q)).support W → R31Newton67.Table α q W

def Join : Prop :=
  Transfer ∧ R31Newton67.Supply ∧ R31Fan67.Clearing ∧ NewtonStep ∧ NewtonStep ∧
    R31Fan67.Tests ∧ R31Fan67.FinalConsumer

def LegalCase := R31Fan67.LegalTest ∧ R31Fan67.SeedTest fixed False ∧
  R31Fan67.SeedTest zeroD False
def NearCase := R31Fan67.NearMiss ∧ R31Repair67.Repaired

def ResultType := SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full
def ImageUse := AtRoots @AtImage → AtChildren @AtImage → solveSpec → ResultType
def HereUse := AtRoots @Here → AtChildren @Here → solveSpec → ResultType

def Box {K : Type} [Field K] (g : RingP K) : Prop :=
  ∃ a b c d : K, g = C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) + X 2

def InBox {f : Solver} {a : State} (req : Required f a) : Prop :=
  let r := observed req
  letI := r.fld
  dimQ (ask a) = 3 ∧ Box (readP r.α (graphP (ask a)))

def neighbor := dataOf Moving.coeffs (Moving.seq 1 2) 0

def Plane {f : Solver} {a : State} (req : Required f a) : Prop :=
  dimQ (ask a) = 3 → Here req
def SplitHigh {f : Solver} {a : State} (req : Required f a) : Prop :=
  4 ≤ dimQ (ask a) → R31Centres67.Split req → Here req
def OtherHigh {f : Solver} {a : State} (req : Required f a) : Prop :=
  4 ≤ dimQ (ask a) → ¬ R31Centres67.Split req → Here req
def Beyond {f : Solver} {a : State} (req : Required f a) : Prop :=
  ¬ InBox req → Here req

def Branches : Prop :=
  (Roots ↔ AtRoots @Plane ∧ AtRoots @SplitHigh ∧ AtRoots @OtherHigh) ∧
  (Children ↔ AtChildren @Plane ∧ AtChildren @SplitHigh ∧ AtChildren @OtherHigh) ∧
  (R31Centres67.Projection ↔ R31Centres67.PlaneFallback ∧ R31Centres67.SplitFallback)

def Translate : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K} {a : State}
    (k p y : K), InputData σ α (ask a) → dimQ (ask a) = 3 →
    k ≠ 0 → p ≠ 0 → y ≠ 0 →
    readP α (graphP (ask a)) = C k * (C p * X 0 - 1) * (1 + C y * X 1) + X 2 →
    ProjectiveData α (ask a) ∧ LocalProblem α (ask a)

def BoxUse : Prop :=
  ∀ {f : Solver} {a : State} (req : Required f a), Bad req → InBox req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a) ∧ Here req

def NeighborTest : Prop :=
  live neighbor = true ∧ ∀ (f : Solver) (k : ℕ), k < period56 neighbor →
    Required f (seedState neighbor k) ∧ Away (seedState neighbor k) ∧
    ∀ req : Required f (seedState neighbor k),
      Bad req ∧ ¬ Sq req ∧ InBox req ∧ Here req

def Sharp := AtRoots @Beyond → AtChildren @Beyond → solveSpec → ResultType
def Target := Join ∧ LegalCase ∧ NearCase ∧ ImageUse ∧ HereUse ∧ Branches ∧
  Translate ∧ BoxUse ∧ NeighborTest ∧ Sharp

theorem consumeNewton (target : NewtonStep) (rr : AtRoots @AtImage)
    (rc : AtChildren @AtImage) (hs : solveSpec) : ResultType :=
  let h := R31Repair67.application target rr rc hs
  ⟨h.1.2.2.2,h⟩

theorem consume (target : Target) (rr : AtRoots @Beyond) (rc : AtChildren @Beyond)
    (hs : solveSpec) : SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  target.2.2.2.2.2.2.2.2.2 rr rc hs

#check (consumeNewton : NewtonStep → ImageUse)
#check (consume : Target → Sharp)
#check (R31Fan67.to_newton : R31Fan67.Realize → R31Fan67.Clearing → NewtonStep)
#check (R31Newton67.newton : R31Newton67.Supply → NewtonStep)
#check (R31Endpoint67.consume : R31Newton67.Consumer)
#check (R31Repair67.application : R31Repair67.Application)
#check (R31Centres67.projectionIff :
  R31Centres67.Projection ↔ R31Centres67.PlaneFallback ∧ R31Centres67.SplitFallback)
set_option pp.universes true
set_option pp.explicit true
#print Target
#print Join
#print Transfer
#print NewtonStep
#print R31Fan67.LegalTest
#print R31Fan67.Tests
#print R31Fan67.NearMiss
#print R31Fan67.FinalConsumer
#print R31Newton67.Supply
#print R31Fan67.Clearing
#print AtRoots
#print AtChildren
#print R31Repair67.Remainder
#print R31Repair67.Sq
#print R31Repair67.AtImage
#print R31Join65.Here
#print R31ShiftFreeze66.Full
#print solveSpec
#print SkolemPositivity.Statement
#print Translate
#print Branches
#print InBox
#print BoxUse
#print NeighborTest
#print Sharp
#print consumeNewton
#print consume
#print axioms consumeNewton
#print axioms consume

end JoinFreeze68
end
