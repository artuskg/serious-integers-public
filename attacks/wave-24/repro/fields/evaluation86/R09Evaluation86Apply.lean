import R09Evaluation86

noncomputable section
namespace Eval86
open Module
universe u
variable {G : Type u} [AddCommGroup G] [Finite G]

theorem applied (G : Type u) [AddCommGroup G] [Finite G] : Contract G := solution G

theorem twoMaps (j₁ j₂ : J G) :
    R j₁ = R j₂ ↔ ∀ x, (j₁ x).val - (j₂ x).val ∈ D G := consume solution j₁ j₂

theorem changeRepresentative (j₁ j₂ : J G)
    (δ : ∀ x, (j₁ x).val - (j₂ x).val ∈ D G) :
    ∀ x (y : X G), y (j₁ x).val = y (j₂ x).val :=
  ((applied G).compare j₁ j₂).mpr δ

theorem recoverCongruence (j₁ j₂ : J G)
    (e : ∀ x (y : X G), y (j₁ x).val = y (j₂ x).val) :
    ∀ x, (j₁ x).val - (j₂ x).val ∈ D G :=
  ((applied G).compare j₁ j₂).mp e

theorem useDeficit (j : J G) :
    rk (R j) ≤ rk (ev G) ∧
    rk (ev G) - rk (R j) =
      finrank k (T G ⧸ (LinearMap.range j ⊔ LinearMap.ker (ev G))) ∧
    (rk (R j) = rk (ev G) ↔ LinearMap.range j ⊔ LinearMap.ker (ev G) = ⊤) :=
  ⟨(applied G).bound j, (applied G).deficit j, (applied G).sharp j⟩

theorem useMark (j : J G) (w : X G) (hw : j w = 0) :
    (∀ x, R j w x + R j x w = 0) ↔ ∀ x, w (j x).val = 0 :=
  (applied G).radical j w hw

theorem practical : line v ≠ line v + line h ∧ R (line v) ≠ 0 ∧
    R (line v) = R (line v + line h) ∧ Covered (line v) = ⊤ ∧
    ¬ Function.Surjective (line v) ∧ Covered (line h) ≠ ⊤ :=
  ⟨distinctVisible.1, distinctVisible.2.2.2, concreteConsumer solution,
    ((applied B).sharp _).mp (visibleMap.1.trans smallRank.symm),
    visibleMap.2, fun e => dropWitness.ne (((applied B).sharp _).mpr e)⟩

theorem atBoundaries : Contract U ∧ Contract (ZMod 3) ∧ Contract B ∧ Contract P :=
  ⟨applied _, applied _, applied _, applied _⟩
end Eval86
