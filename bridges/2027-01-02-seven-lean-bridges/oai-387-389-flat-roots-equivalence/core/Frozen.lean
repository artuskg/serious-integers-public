import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.DirectSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Modular
import OAI.NumberTheory.Langlands.Tensor.Flats
import OAI.NumberTheory.Langlands.Tensor.Limit
import OAI.NumberTheory.Langlands.Tensor.Modular.Boolean
import OAI.NumberTheory.Langlands.Tensor.Modular.Normal
import OAI.NumberTheory.Langlands.Tensor.Full
import OAI.NumberTheory.Langlands.Tensor.HeightProofFinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl

namespace Frozen

open OAI.NumberTheory.Langlands.Tensor
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat (HasFlat TF)

def Converse : Prop :=
  Comparisons.Flats (Modular (K := ℚ)) →
    ∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ

def Statement : Prop :=
  (∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ) →
    Comparisons.Flats (Modular (K := ℚ))

def Consumer : Prop :=
  ∀ [SpectrumAPI] [ModularAPI] [PoweringAPI] [ExtensionAPI] [ModularExtensionAPI]
    [CurvatureAPI] [PlacementAPI] [ModularMinimalAPI] [FlatsAPI],
    (∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ) → EuclideanHeight

theorem adapter : Statement → Consumer := by
  intro h
  unfold Consumer
  intro spectrum modular powering extension modExt curvature placement minimal flats hFlat
  exact @euclideanHeight_of_rational spectrum modular powering extension modExt curvature
    placement minimal flats (h hFlat)

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

def Hyp {n : ℕ} (F : TF (EuclideanSpace ℝ (Fin n)) ℚ) : Prop :=
  F.Modular ∧ F.dist = dist

def NontrivialCase {n : ℕ} (F : TF (EuclideanSpace ℝ (Fin n)) ℚ) : Prop :=
  ∃ x y, 0 < F.dist x y

theorem lineFlat : HasFlat (EuclideanSpace ℝ (Fin 1)) ℚ := by
  obtain ⟨F, hm, hd⟩ := Lift.seed
  have realLine := Dim.GeomImpl.base hm hd
  change ∃ G : TF (EuclideanSpace ℝ (Fin 1)) ℚ, G.Modular ∧ G.dist = dist
  apply (Dim.allowed_iff _).mp
  simpa using Dim.GeomImpl.pull realLine Dim.Plane.emb.symm

noncomputable def good : TF (EuclideanSpace ℝ (Fin 1)) ℚ :=
  Classical.choose lineFlat

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  have hg : Hyp good := Classical.choose_spec lineFlat
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin 1))
  refine ⟨⟨x, y, ?_⟩, hg⟩
  rw [hg.2]
  exact dist_pos.mpr hxy

example : NontrivialCase good ∧ Hyp good := satisfier

noncomputable def bad : TF (EuclideanSpace ℝ (Fin 1)) ℚ :=
  good.pull (fun _ => 0)

theorem badModular : bad.Modular :=
  satisfier.2.1.pull (fun _ => 0)

theorem excluded : ¬ Hyp bad := by
  intro h
  obtain ⟨x, y, hxy⟩ := satisfier.1
  rw [satisfier.2.2, ← h.2] at hxy
  simp [bad] at hxy

example : ¬ Hyp bad := excluded

theorem boundary : HasFlat (EuclideanSpace ℝ (Fin 0)) ℚ := by
  apply lineFlat.pull (fun _ => 0)
  intro x y
  rw [Subsingleton.elim x y, dist_self, dist_self]

example : HasFlat (EuclideanSpace ℝ (Fin 0)) ℚ := boundary

end Frozen
