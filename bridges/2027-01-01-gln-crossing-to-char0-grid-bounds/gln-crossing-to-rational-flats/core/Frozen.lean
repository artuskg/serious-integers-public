import Mathlib
import GaussianModel.Foundations.PlanarCrossing.Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.ClassTF.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Mesh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Planner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Bid.Stress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Init.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.ReadShrink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Material.Protocol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Planner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Stock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.MomentImpl.MomentImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Front
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.RadixAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.ReflAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice.SpliceAPI

namespace Frozen

def Statement : Prop :=
  GaussianFoundations.Seed.Claim → ∀ N : ℕ,
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin N)) ℚ

def Consumer : Prop :=
  ∀ N : ℕ, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin N)) ℚ

theorem adapter : Statement → Consumer := fun h => h GaussianFoundations.Seed.claim

open GaussianFoundations.Seed

abbrev Demand := ∀ k : ℕ, (Fin 4 → Fin (2 ^ k)) → ℤ

def good : Demand := fun k => crossing (2 ^ k)

def bad : Demand := fun _ x => if x 0 = x 1 ∧ x 2 = x 3 then 1 else 0

def NontrivialCase (D : Demand) : Prop :=
  D 1 (fun _ => 0) = 1 ∧ D 1 (fun _ => 1) = 1 ∧ D 1 ![0, 0, 1, 0] = 0

def Fits (D : Demand) (δ C : ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (S.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ S, IsThin δ k F) ∧
    ofInt ℚ (D k) ∈ nearSpan ℚ (2 ^ (-(C * k))) S

def Hyp (D : Demand) : Prop :=
  ¬ ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, Fits D δ C k

example : Hyp good = GaussianFoundations.Seed.Claim := rfl
example : Statement = (Hyp good → Consumer) := rfl

theorem satisfier : NontrivialCase good ∧ Hyp good :=
  ⟨⟨rfl, rfl, rfl⟩, GaussianFoundations.Seed.claim⟩

example : NontrivialCase good ∧ Hyp good := satisfier
example : NontrivialCase bad := ⟨rfl, rfl, rfl⟩
example : good 1 ![0, 1, 0, 1] = 1 ∧ bad 1 ![0, 1, 0, 1] = 0 := ⟨rfl, rfl⟩

theorem fits_singleton (D : Demand) (δ C : ℝ) (k : ℕ)
    (hδ : 0 ≤ δ) (h : IsThin δ k (D k)) : Fits D δ C k := by
  refine ⟨{D k}, ?_, ?_, ?_⟩
  · rw [Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_rpow one_le_two (by positivity)
  · intro F hF
    rw [Finset.mem_singleton.mp hF]
    exact h
  · exact mem_nearSpan (by positivity) (Finset.mem_singleton_self _)

theorem adjacentSquare (k : ℕ) : IsSquare (2 ^ k) 1 (2 ^ k) 1 1 1 (bad k) := by
  refine ⟨fun a _ i _ => decide (a = i), fun b i _ _ => decide (b = i),
    fun c _ j _ => decide (c = j), fun d j _ _ => decide (d = j), fun x => ?_⟩
  simp only [bad, Fin.sum_univ_one, decide_eq_true_eq]
  rw [Fintype.sum_eq_single (x 0)]
  · rw [Fintype.sum_eq_single (x 2)]
    · simp [eq_comm]
    · intro j hj
      simp [Ne.symm hj]
  · intro i hi
    simp [Ne.symm hi]

theorem excluded : ¬ Hyp bad := by
  intro h
  apply h
  intro δ hδ C
  refine Filter.Eventually.of_forall fun k => fits_singleton bad δ C k hδ.le ?_
  have small : (1 : ℝ) ≤ 2 ^ (δ * k) := Real.one_le_rpow one_le_two (by positivity)
  have large : ((2 ^ k : ℕ) : ℝ) ≤ 2 ^ ((1 + δ) * k) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨1, 2 ^ k, 1, 2 ^ k, 1, 1, 1, zero_le_one, le_rfl, adjacentSquare k, large, large, ?_⟩
  simp only [Nat.cast_one, sub_self, zero_add]
  exact ⟨small, small, small, small⟩

example : ¬ Hyp bad := excluded

theorem diagonalSquare (k : ℕ) : IsSquare 1 1 1 1 (2 ^ k) (2 ^ k) (good k) := by
  refine ⟨fun a _ _ p => decide (a = p), fun b _ _ q => decide (b = q),
    fun c _ _ p => decide (c = p), fun d _ _ q => decide (d = q), fun x => ?_⟩
  simp only [good, crossing, Fin.sum_univ_one, decide_eq_true_eq]
  rw [Fintype.sum_eq_single (x 0)]
  · rw [Fintype.sum_eq_single (x 1)]
    · simp [eq_comm]
    · intro q hq
      simp [Ne.symm hq]
  · intro p hp
    simp [Ne.symm hp]

theorem diagonalBoundary (C : ℝ) (k : ℕ) : Fits good 1 C k := by
  apply fits_singleton good 1 C k zero_le_one
  refine ⟨0, 1, 1, 1, 1, 2 ^ k, 2 ^ k, le_rfl, zero_le_one, diagonalSquare k, ?_⟩
  have hor : (1 : ℝ) ≤ 2 ^ (((0 : ℝ) + 1) * k) := Real.one_le_rpow one_le_two (by positivity)
  have ver : (1 : ℝ) ≤ 2 ^ (((1 : ℝ) - 0 + 1) * k) :=
    Real.one_le_rpow one_le_two (by rw [sub_zero]; positivity)
  have diag : ((2 ^ k : ℕ) : ℝ) ≤ 2 ^ ((1 : ℝ) * k) := by simp
  simp only [Nat.cast_one]
  exact ⟨hor, hor, ver, ver, diag, diag⟩

example : ∃ S : Finset ((Fin 4 → Fin 2) → ℤ),
    (S.card : ℝ) ≤ 2 ∧ (∀ F ∈ S, IsThin 1 1 F) ∧
    ofInt ℚ (crossing 2) ∈ nearSpan ℚ (1 / 2) S := by
  simpa [Fits, good, Real.rpow_neg, one_div] using diagonalBoundary 1 1

open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

theorem boundary : HasFlat (EuclideanSpace ℝ (Fin 0)) ℚ := by
  obtain ⟨F, hF, _⟩ := exists_modular_bool
  refine ⟨_, hF.pull (fun _ : EuclideanSpace ℝ (Fin 0) => true), ?_⟩
  funext x y
  rw [TF.pull_dist, TF.dist_self, Subsingleton.elim x y, dist_self]

example : HasFlat (EuclideanSpace ℝ (Fin 0)) ℚ := boundary

example : Consumer ↔ ∀ N : ℕ, ∃ F : TF (EuclideanSpace ℝ (Fin N)) ℚ,
    F.Modular ∧ F.dist = dist := Iff.rfl

example (h : Consumer) (N : ℕ) :
    Dim.Allowed (dist : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) :=
  (Dim.allowed_iff _).mpr (h N)

theorem atBase (h : Consumer) : HasFlat H.Base ℚ := h 4

example (h : Statement) : HasFlat (EuclideanSpace ℝ (Fin 4)) ℚ := atBase (adapter h)

example (h : Consumer) (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧
      (∀ z, F.Invariant (fun x => x + z)) ∧ F.Homogeneous (fun r x => r • x) ∧
      F.GlobalCondition :=
  Lift.flat_global h E K

example (h : Consumer) (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧ F.HeightCondition :=
  Lift.flat_height h E K

end Frozen
