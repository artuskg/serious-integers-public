import R09Radical86

noncomputable section
open Module
universe u v
namespace Radical86
namespace Applied
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (R : Form V)

theorem consume (C : Mark V → Type v) [∀ w, AddCommGroup (C w)] [∀ w, Module k (C w)]
    (e : ∀ w, C w ≃ₗ[k] K R w.val) :
    4 * total C = h V * ((h V - 1) + L R) ∧
    total C ≤ h V * (h V - 1) / 2 ∧
    (total C = h V * (h V - 1) / 2 ↔ Symmetric R) :=
  (solve.{u,v} V R).summed C e

theorem byRank (C : Mark V → Type v) [∀ w, AddCommGroup (C w)] [∀ w, Module k (C w)]
    (e : ∀ w, C w ≃ₗ[k] K R w.val) :
    4 * total C = h V * ((h V - 1) + (2 ^ (d V - s R) - 1)) := by
  have le := (solve.{u,v} V R).leDim
  have hn := (solve.{u,v} V R).rankNull
  have he : d V - s R = finrank k (rad R) := by omega
  have main := (consume R C e).1
  rw [(solve.{u,v} V R).count, he] at main
  rw [he]
  exact main

theorem identityFamily :
    4 * total (kernels R) = h V * ((h V - 1) + L R) ∧
    total (kernels R) ≤ h V * (h V - 1) / 2 ∧
    (total (kernels R) = h V * (h V - 1) / 2 ↔ Symmetric R) := by
  unfold kernels
  exact consume R (fun w => ↥(K R w.val)) (fun _ => LinearEquiv.refl k _)

open Controls

theorem suppliedPlane (C : Mark P → Type v) [∀ w, AddCommGroup (C w)] [∀ w, Module k (C w)]
    (e : ∀ w, C w ≃ₗ[k] K cross w.val) : total C = 3 :=
  supplied solve C e

theorem plane : total (kernels cross) = 3 := by
  unfold kernels
  exact suppliedPlane (fun w => ↥(K cross w.val)) (fun _ => LinearEquiv.refl k _)

theorem symmetricPlane : total (kernels dot) = 6 := by
  have he := (identityFamily dot).2.2.mpr modelDimensions.2.2.1
  rw [he, h, modelDimensions.1]
  decide

theorem cubeCount : L extCross = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨lastMark,(cubeRad lastMark).mpr rfl⟩, fun w => ?_⟩
  exact Subtype.ext ((cubeRad w.val).mp w.property)

theorem cube : total (kernels extCross) = 16 := by
  have hn := (identityFamily extCross).1
  rw [h, modelDimensions.2.1, cubeCount] at hn
  omega

theorem emptyEquality (B : Form Z) :
    total (kernels B) = 0 ∧ Symmetric B := by
  obtain ⟨_,hz,_,ht⟩ := zeroDim (kernels B)
  exact ⟨ht,(identityFamily B).2.2.mp (by rw [ht, hz])⟩
end Applied
end Radical86
