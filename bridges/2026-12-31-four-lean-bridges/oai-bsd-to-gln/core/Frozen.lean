import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.DimFinal
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.Main

namespace Frozen
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

def Statement : Prop :=
  HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ → GaussianFoundations.Seed.Claim

def Consumer : Prop := GaussianFoundations.Cost.SwapArrayLowerBound

theorem adapter : Statement → Consumer := fun h =>
  GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim
    (h (Dim.final_hasFlat 2))

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Hyp (F : TF Plane ℚ) : Prop := F.Modular ∧ F.dist = dist

example : HasFlat Plane ℚ ↔ ∃ F : TF Plane ℚ, Hyp F := Iff.rfl

def origin : Plane := WithLp.toLp 2 ![(0 : ℝ), 0]
def east : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
def north : Plane := WithLp.toLp 2 ![(0 : ℝ), 1]

def NontrivialCase (F : TF Plane ℚ) : Prop :=
  F.dist origin east = 1 ∧ F.dist origin north = 1 ∧ F.dist east north = Real.sqrt 2

def good : TF Plane ℚ := Classical.choose (Dim.final_hasFlat 2)

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  have hg : Hyp good := Classical.choose_spec (Dim.final_hasFlat 2)
  refine ⟨?_, hg⟩
  unfold NontrivialCase
  rw [hg.2]
  norm_num [origin, east, north, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

example : NontrivialCase good ∧ Hyp good := satisfier
example : HasFlat Plane ℚ := ⟨good, satisfier.2⟩

-- Projection onto the first axis preserves modularity and one unit segment.
def project (x : Plane) : Plane := WithLp.toLp 2 ![x 0, (0 : ℝ)]
def bad : TF Plane ℚ := good.pull project

theorem projected : bad.Modular ∧ bad.dist origin east = 1 ∧ bad.dist origin north = 0 := by
  refine ⟨satisfier.2.1.pull project, ?_, ?_⟩
  · rw [bad, TF.pull_dist]
    exact satisfier.1.1
  · rw [bad, TF.pull_dist, satisfier.2.2]
    exact dist_self origin

theorem excluded : ¬ Hyp bad := by
  intro h
  have he := projected.2.2
  rw [h.2, ← satisfier.2.2, satisfier.1.2.1] at he
  exact one_ne_zero he

example : ¬ Hyp bad := excluded

end

open GaussianFoundations.Seed

-- At one bit both diagonal alphabets attain the cap at slack one.
theorem oneBitSquare : IsSquare 1 1 1 1 2 2 (crossing 2) := by
  refine ⟨fun a _ _ p => decide (a = p), fun b _ _ q => decide (b = q),
    fun c _ _ p => decide (c = p), fun d _ _ q => decide (d = q), fun x => ?_⟩
  simp only [crossing, Fin.sum_univ_one, Fin.sum_univ_two, decide_eq_true_eq]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  generalize x 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem boundary (C : ℝ) :
    ∃ S : Finset ((Fin 4 → Fin (2 ^ 1)) → ℤ),
      (S.card : ℝ) ≤ 2 ^ ((1 : ℝ) * (1 : ℕ)) ∧ (∀ F ∈ S, IsThin 1 1 F) ∧
      ofInt ℚ (crossing (2 ^ 1)) ∈ nearSpan ℚ (2 ^ (-(C * (1 : ℕ)))) S := by
  refine ⟨{crossing (2 ^ 1)}, ?_, ?_, ?_⟩
  · norm_num
  · intro F hF
    obtain rfl := Finset.mem_singleton.mp hF
    refine ⟨0, 1, 1, 1, 1, 2, 2, le_rfl, zero_le_one, oneBitSquare, ?_⟩
    norm_num [Real.rpow_two]
  · exact mem_nearSpan (K := ℚ) (by positivity) (Finset.mem_singleton_self _)

example : ∃ S : Finset ((Fin 4 → Fin 2) → ℤ),
    (S.card : ℝ) ≤ 2 ∧ (∀ F ∈ S, IsThin 1 1 F) ∧
    ofInt ℚ (crossing 2) ∈ nearSpan ℚ (1 / 2) S := by
  simpa [Real.rpow_neg, one_div] using boundary 1

end Frozen
