import R31Faces66
import R31Nine66
import R31Shift66
import R31ShiftFreeze66
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Newton67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Join65 (Roots Children Result)
open R31Faces66
open R31Disc57

abbrev Lat (d : ℕ) := Fin d → ℤ
def cutExp (d : ℕ) (a : R31Faces66.Power) : Lat d := fun i => a i.val
def beta (d : ℕ) (V : List Words) (j : Fin V.length) : Lat d :=
  cutExp d (expo (V.get j))

/-- All slots are indexed by position. Integer nonnegative counts use the canonical
    embedding of natural numbers. No geometric conclusion is part of these data. -/
structure Fan {K : Type} [Field K] {m d : ℕ} (g : RingP K)
    (B : Fin m → Lat d) (w : Fin m) where
  v : Fin m
  e : Fin d ↪ Fin m
  sep : ∀ i, e i ≠ v
  N : Lat d ≃ₗ[ℤ] Lat d
  b : R31Faces66.Power
  mem : b ∈ g.support
  slots : ∀ j, 0 ≤ N (B j - B v)
  axes : ∀ i, N (B (e i) - B v) = Pi.single i 1
  graph : ∀ a ∈ g.support, 0 ≤ N (cutExp d a - cutExp d b)
  n : ℕ
  pos : 0 < n
  u : Fin m → ℕ
  total : ∑ j, u j = n
  used : 0 < u v
  balance : ∑ j, (u j : ℤ) • B j = (n : ℤ) • B w

def Table {K : Type} [Field K] (α : K) (q : Request) (W : List Words) : Prop :=
  ∀ w, Nonempty (Fan (readP α (graphP q)) (beta (dimQ q) (columns q W)) w)

def ChartTarget : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K} {q : Request},
    InputData σ α q → ¬ Singular (readP α (graphP q)) →
    ∀ W, Legal q W → Table α q W →
    ∀ h e : Polys, let s : Spec := ((h,e),[],0)
      Pack α q W s → ∀ v ∈ pivots q s,
        LocalData (ideal α (baseI q s v)) (widthQ q s) (dimQ q) (readP α (boundary q v))

def Supply : Prop :=
  ∀ (f : Solver) a, R31Join65.Away a →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, ¬ Bad req →
      let r := observed req
      letI := r.fld
      ∃ W, Legal (ask a) W ∧ Table r.α (ask a) W

def Joint : Prop := NewtonStep → ResidualRoots → ResidualChildren → solveSpec →
  SkolemPositivity.Statement
def Strong : Prop := NewtonStep → ResidualRoots → ResidualChildren → solveSpec →
  R31ShiftFreeze66.Full
def Alternative : Prop := NewtonStep → Fallback → solveSpec →
  SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full
def Controls : Prop := GoodSeed fixed List12 12 false ∧ GoodSeed zeroD List24 24 true ∧
  Miss ∧ Singular ((C (1 : ℚ) * X 0 - 1) * (1 + X 1) + X 2 : RingP ℚ)
def Consumer : Prop := ChartTarget → Supply → ResidualRoots → ResidualChildren →
  solveSpec → SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

#check (R31Faces66.observeFixed : GoodSeed fixed List12 12 false)
#check (R31Faces66.observeZero : GoodSeed zeroD List24 24 true)
#check (R31Faces66.observeOffGrid : Miss)
#check (R31Faces66.squareFace (1 : ℚ) : (1 : ℚ) ≠ 0 →
  Singular ((C (1 : ℚ) * X 0 - 1) * (1 + X 1) + X 2 : RingP ℚ))
#check (R31Shift66.endpoint : Roots → Children → solveSpec → SkolemPositivity.Statement)
#check (R31Faces66.applyStrong : StrongUse)
#check fun (finish : Joint) (geom : NewtonStep) (rr : ResidualRoots)
  (rc : ResidualChildren) (solver : solveSpec) => finish geom rr rc solver
#check fun (useChart : Consumer) (chart : ChartTarget) (data : Supply)
  (rr : ResidualRoots) (rc : ResidualChildren) (solver : solveSpec) =>
    useChart chart data rr rc solver
#print Fan
#print ChartTarget
#print Table
#print Supply
#print Joint
#print Strong
#print Alternative
#print Consumer
#print Controls
#print R31ShiftFreeze66.Full
#print R31Faces66.NewtonStep
#print R31Faces66.ResidualRoots
#print R31Faces66.ResidualChildren
end R31Newton67
end
