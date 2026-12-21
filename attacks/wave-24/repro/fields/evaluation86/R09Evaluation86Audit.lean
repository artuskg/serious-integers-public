import R09Evaluation86Apply

noncomputable section
namespace Eval86
open Module
universe u

theorem exactGoal : ∀ (G : Type u) [AddCommGroup G] [Finite G], Contract G :=
  solution.{u}

theorem exactConsumer : ∀ {G : Type u} [AddCommGroup G] [Finite G] (j₁ j₂ : J G),
    R j₁ = R j₂ ↔ Same j₁ j₂ := @twoMaps.{u}

theorem exactFrozenConsumer : Goal.{u} → ∀ {G : Type u} [AddCommGroup G] [Finite G]
    (j₁ j₂ : J G), R j₁ = R j₂ ↔ Same j₁ j₂ :=
  fun result _ _ _ j₁ j₂ => consume result j₁ j₂

theorem projectionCheck (G : Type u) [AddCommGroup G] [Finite G] : Contract G :=
  let c := applied G
  ⟨c.descent, c.separate, c.kernel, c.counts, c.mass, c.hidden, c.evaluation,
    c.bound, c.deficit, c.sharp, c.zero, c.radical, c.compare⟩

theorem controlCheck : rk (ev B) = 1 ∧
    rk (R (line h)) < rk (ev B) ∧ R (line v) = R (line v + line h) ∧
    (rk jI = rk jS ∧ A jI ≠ A jS) ∧ (Rad jI f₁ ∧ ¬ (∀ x, f₁ (jI x).val = 0)) :=
  ⟨smallRank, dropWitness, concreteConsumer exactGoal, excludeRankOnly, guardNecessary⟩
end Eval86

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  for owner in [`R09Evaluation86Freeze,`R09Evaluation86,`R09Evaluation86Apply] do
    let some i := env.getModuleIdx? owner | throwError "missing owner {owner}"
    let data := env.header.moduleData[i.toNat]!
    if data.constants.isEmpty then throwError "empty owner {owner}"
    for c in data.constants do
      if seen.contains c.name || env.getModuleIdxFor? c.name != some i then
        throwError "duplicate or shadow {c.name}"
      seen := seen.insert c.name
      if c.isUnsafe then throwError "unsafe {c.name}"
      for d in c.getUsedConstantsAsSet do
        if (env.find? d).isNone then throwError "unresolved {d}"
      let axs ← collectAxioms c.name
      for ax in axs do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "forbidden axiom {ax} via {c.name}"
      IO.println s!"{owner} {c.name} {axs}"
  IO.println s!"checked imports: {seen.size}"
