import EVDefinitions
set_option synthInstance.maxSize 1000
namespace OAI.NumberTheory.EffectiveVojta.Solvers
def solveSpec : Prop :=
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C
end OAI.NumberTheory.EffectiveVojta.Solvers
namespace Row31
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
def EVSpec : Prop :=
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C

theorem aligned : solveSpec = EVSpec := rfl
end Row31
