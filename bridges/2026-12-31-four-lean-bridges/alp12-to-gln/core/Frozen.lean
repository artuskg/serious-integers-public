import Mathlib
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.Main
import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound

namespace Frozen

-- Both propositions are the original definitions at d4095ece and 9924a353.
def Statement : Prop :=
  ArithmeticProofFramework.DyadicCycleLowerBound → GaussianFoundations.Seed.Claim

def Consumer : Prop := GaussianFoundations.Cost.SwapArrayLowerBound

-- The hypothesis supplies the bridge. Only the adapter uses the native ALP12 proof.
theorem adapter : Statement → Consumer := fun bridge =>
  GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim
    (bridge ArithmeticProofFramework.DyadicCycleBound.dyadicCycleLowerBound)

-- The B1 controls at N = C = J = 1, using the imported table and predicate.
open ArithmeticProofFramework

abbrev Point (n : ℕ) := Fin 4 → Fin (2 ^ n)

def edgeTable : DyadicFourCycleTable 1 where
  p := 0
  hp := Nat.zero_le _
  h := 4
  table := fun a _ _ _ => if a = 0 then -1 else 1

def good : Point 1 → ℤ := oppositePairIndicator 1
def bad : Point 1 → ℤ := fun _ => 0

def NontrivialCase (Z : Point 1 → ℤ) : Prop :=
  Z (fun _ => 0) = 1 ∧ Z ![0, 0, 1, 0] = 0 ∧ edgeTable.contract (fun _ => 0) < 0

def Hyp (Z : Point 1 → ℤ) : Prop :=
  ∀ x, |(1 : ℝ) / 2 * oppositePairIndicator 1 x - edgeTable.contract x - Z x| ≤ 1 / 4

lemma edgeValue (x : Point 1) : edgeTable.contract x = -1 / 4 := by
  unfold DyadicFourCycleTable.contract edgeTable
  norm_num [Fin.sum_univ_one, Fin.sum_univ_two]

lemma tight (x : Point 1) :
    |(1 : ℝ) / 2 * oppositePairIndicator 1 x - edgeTable.contract x - good x| = 1 / 4 := by
  rw [edgeValue]
  unfold good oppositePairIndicator
  split <;> norm_num

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨rfl, rfl, ?_⟩, fun x => (tight x).le⟩
  rw [edgeValue]
  norm_num
example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro h
  have e := h (fun _ => 0)
  rw [edgeValue] at e
  norm_num [bad, oppositePairIndicator] at e
example : ¬ Hyp bad := excluded

theorem boundary : HasDyadicCycleApproximation 1 1 (1 / 2) (1 / 4) := by
  refine ⟨fun _ => edgeTable, good, fun x => ?_⟩
  simpa only [Fin.sum_univ_one] using satisfier.2 x
example : HasDyadicCycleApproximation 1 1 (1 / 2 ^ (1 * 1 : ℕ)) (1 / 2 ^ (2 * 1 * 1 : ℕ)) := by
  norm_num
  exact boundary

end Frozen
