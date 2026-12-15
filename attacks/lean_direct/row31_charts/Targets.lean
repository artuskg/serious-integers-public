import DirectArrow_Tier1_SkolemPositivity_Row31_Charts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 1000

/-! Independent full types for the replay driver. -/
namespace Row31.Ladder.Target
open Phase Phase.Encode Machine
open OAI.NumberTheory.EffectiveVojta

def initial : Prop :=
  SeedSpec seed (fun n => live (readData n) = true) (fun n => Small (readData n))

def generate : Prop := Computable seed
def decideTest : Prop := Computable₂ test
def decideLive : Prop := Computable live
def point : Prop := Realization pointRequest pointProblem pointPrimitive pointPatch
def request : Prop := Partrec pointAsk
def program : Prop := ∀ e : ℕ, Partrec (ask e)
def steps : Prop := ∀ B : Budget, Partrec₂ (respond B)
def total : Prop := ∀ (B : Budget) (n : ℕ) (r : Poly × ℤ),
  ∃ t ∈ respond B n r, (∀ j ∈ t.2, rank j < rank n) ∧ 0 < t.1
def charts : Prop := ∀ A : Atlas, A.Effective →
  Charts A.valid rank A.hit (ask A.program) (respond A.budget)
def residual : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧
    ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false
def sharp : Prop := ArithmeticCharts ↔ residual
def all : Prop := ArithmeticCharts ↔ Last
def geometry : Prop := ArithmeticCharts ↔ PersistentCover

end Row31.Ladder.Target
