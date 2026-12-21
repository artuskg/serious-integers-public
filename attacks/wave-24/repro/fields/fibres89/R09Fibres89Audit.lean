import R09Fibres89Apply
open Fibres89 Eval86
universe u v
#check (@Fibres89.useOrdinary.{u,v} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G], Fibres89.Goal.{u,v} →
    ∀ (j : J G) (C : Labels.{u,v} G) [∀ w, Finite (C w)] (F : Rel C), Valid j F → Price j F)
#check (@Fibres89.useExact.{u,v} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G], Fibres89.Goal.{u,v} →
    ∀ (j : J G) (C : Labels.{u,v} G) [∀ w, Finite (C w)] (q : ∀ w, Up j w → C w),
     ExactMap j q → Valid j (graphOf j q) ∧ Complete j (graphOf j q) ∧
       Price j (graphOf j q) ∧ 4 * N C = ceiling4 j)
#check (@Fibres89.Laws.ordinary.{u,v} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G] {j : J G}, Laws.{u,v} j →
    ∀ (C : Labels.{u,v} G) [∀ w, Finite (C w)] (F : Rel C), Valid j F → Price j F)
#check (@Fibres89.Test.concrete : Fibres89.Goal.{0,0} →
    4 * N Test.kept < ceiling4 Test.downJ ∧ 4 * N Test.one = ceiling4 Test.downJ ∧
    2 * N Test.idLabels = coarse P ∧ Invariant (line v) (line v + line h))
#check (@Fibres89.solution.{u,v} : Fibres89.Goal.{u,v})
#check (@Fibres89.solution.{u,v} :
  ∀ (G : Type u) [AddCommGroup G] [Finite G] (j : J G), Laws.{u,v} j)
#check (@Fibres89.Applied.incompleteAllowed.{u,v} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (j : J G)
    (C : Labels.{u,v} G) [∀ w, Finite (C w)] (F : Fibres89.Rel C), Valid j F → Price j F)
#check (@Fibres89.Applied.completeMap.{u,v} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (j : J G)
    (C : Labels.{u,v} G) [∀ w, Finite (C w)] (q : ∀ w, Up j w → C w),
    ExactMap j q → Valid j (graphOf j q) ∧ Complete j (graphOf j q) ∧
      Price j (graphOf j q) ∧ 4 * N C = ceiling4 j)
#check (@Fibres89.Applied.shift.{u} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (j j' : J G),
    (∀ x, (j x).val - (j' x).val ∈ D G) → Invariant j j' ∧ R j = R j')
#check (@Fibres89.Applied.mark.{u} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (j : J G) (w : W G), Canonical j w)
#check (@Fibres89.Applied.byRepresentatives.{u,v} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (j : J G)
    (C : Labels.{u,v} G) [∀ w, Finite (C w)] (F : Fibres89.Rel C), Valid j F →
    (∀ w, Identify j F w) ∧
    4 * (N C + M j F) = sizeX G * ((sizeX G - 1) +
      (2 ^ (dimX G - Radical86.s (R j)) - 1)) ∧
    4 * N C ≤ ceiling4 j ∧ (4 * N C = ceiling4 j ↔ Complete j F) ∧
    2 * N C ≤ sizeX G * (sizeX G - 1) ∧
    (2 * N C = sizeX G * (sizeX G - 1) ↔ Complete j F ∧ Radical86.Symmetric (R j)))
#check (@Fibres89.Applied.byDeficit.{u,v} :
  ∀ {G : Type u} [AddCommGroup G] [Finite G] (j : J G)
    (C : Labels.{u,v} G) [∀ w, Finite (C w)] (F : Fibres89.Rel C), Valid j F →
    rk (R j) + Module.finrank k (T G ⧸ Covered j) + r₄ G = dimX G ∧
    Radical86.s (R j) + 2 * (Fibres89.deficit j + r₄ G) ≤ 2 * dimX G ∧
    2 * (Fibres89.deficit j + r₄ G) - dimX G ≤ dimX G - Radical86.s (R j) ∧
    (0 < low j → (∃ w : W G, w.val ∈ Radical86.rad (R j) ∧ Rad j w.val) ∧
      (Complete j F → sizeX G * ((sizeX G - 1) + (2 ^ low j - 1)) ≤ 4 * N C)))
namespace Fibres89
namespace Audit
theorem exact : Goal.{u,v} := solution
theorem joint : Price Test.downJ Test.reduced ∧
    N Test.kept = 2 ∧ M Test.downJ Test.reduced = 1 ∧
    4 * N Test.kept < ceiling4 Test.downJ ∧ 2 * N Test.kept < coarse P :=
  Applied.afterDeletion
end Audit
end Fibres89

open Lean in
set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let env ← getEnv
  let ok : Std.HashSet Name := ([`propext,`Classical.choice,`Quot.sound]).foldl (·.insert ·) {}
  let mods : Array Name := #[`R09Evaluation86Freeze,`R09Evaluation86,`R09Evaluation86Apply,
    `R09Radical86Freeze,`R09Radical86,`R09Radical86Apply,
    `R09Fibres89Freeze,`R09Fibres89,`R09Fibres89Apply]
  let mut seen : Std.HashSet Name := {}
  for m in mods do
    let some i := env.getModuleIdx? m | throwError s!"MISSING_OWNER {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError s!"EMPTY_OWNER {m}"
    for n in ns do
      if seen.contains n || env.getModuleIdxFor? n != some i then throwError s!"OWNER_ERROR {m} {n}"
      seen := seen.insert n
      for a in ← Lean.collectAxioms n do
        if !ok.contains a then throwError s!"FORBIDDEN_AXIOM {n} -> {a}"
  IO.println s!"IMPORTED_AUDIT owners={mods.size} roots={seen.size} UNEXPECTED_AXIOMS=0"
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#check @Fibres89.W
#print Fibres89.W
#print axioms Fibres89.W
#check @Fibres89.spanW
#print Fibres89.spanW
#print axioms Fibres89.spanW
#check @Fibres89.D₀
#print Fibres89.D₀
#print axioms Fibres89.D₀
#check @Fibres89.sign
#print Fibres89.sign
#print axioms Fibres89.sign
#check @Fibres89.Up
#print Fibres89.Up
#print axioms Fibres89.Up
#check @Fibres89.Canonical
#print Fibres89.Canonical
#print axioms Fibres89.Canonical
#check @Fibres89.Labels
#print Fibres89.Labels
#print axioms Fibres89.Labels
#check @Fibres89.Rel
#print Fibres89.Rel
#print axioms Fibres89.Rel
#check @Fibres89.Valid
#print Fibres89.Valid
#print axioms Fibres89.Valid
#check @Fibres89.Valid.mk
#print Fibres89.Valid.mk
#print axioms Fibres89.Valid.mk
#check @Fibres89.Valid.existsRep
#print Fibres89.Valid.existsRep
#print axioms Fibres89.Valid.existsRep
#check @Fibres89.Valid.inside
#print Fibres89.Valid.inside
#print axioms Fibres89.Valid.inside
#check @Fibres89.Valid.exactPair
#print Fibres89.Valid.exactPair
#print axioms Fibres89.Valid.exactPair
#check @Fibres89.Full
#print Fibres89.Full
#print axioms Fibres89.Full
#check @Fibres89.Complete
#print Fibres89.Complete
#print axioms Fibres89.Complete
#check @Fibres89.Hit
#print Fibres89.Hit
#print axioms Fibres89.Hit
#check @Fibres89.Miss
#print Fibres89.Miss
#print axioms Fibres89.Miss
#check @Fibres89.Identify
#print Fibres89.Identify
#print axioms Fibres89.Identify
#check @Fibres89.ExactMap
#print Fibres89.ExactMap
#print axioms Fibres89.ExactMap
#check @Fibres89.graphOf
#print Fibres89.graphOf
#print axioms Fibres89.graphOf
#check @Fibres89.finiteChars
#print Fibres89.finiteChars
#print axioms Fibres89.finiteChars
#check @Fibres89.dimX
#print Fibres89.dimX
#print axioms Fibres89.dimX
#check @Fibres89.sizeX
#print Fibres89.sizeX
#print axioms Fibres89.sizeX
#check @Fibres89.deficit
#print Fibres89.deficit
#print axioms Fibres89.deficit
#check @Fibres89.low
#print Fibres89.low
#print axioms Fibres89.low
#check @Fibres89.largeN
#print Fibres89.largeN
#print axioms Fibres89.largeN
#check @Fibres89.ceiling4
#print Fibres89.ceiling4
#print axioms Fibres89.ceiling4
#check @Fibres89.coarse
#print Fibres89.coarse
#print axioms Fibres89.coarse
#check @Fibres89.N
#print Fibres89.N
#print axioms Fibres89.N
#check @Fibres89.M
#print Fibres89.M
#print axioms Fibres89.M
#check @Fibres89.Bounds
#print Fibres89.Bounds
#print axioms Fibres89.Bounds
#check @Fibres89.Bounds.mk
#print Fibres89.Bounds.mk
#print axioms Fibres89.Bounds.mk
#check @Fibres89.Bounds.size
#print Fibres89.Bounds.size
#print axioms Fibres89.Bounds.size
#check @Fibres89.Bounds.rank
#print Fibres89.Bounds.rank
#print axioms Fibres89.Bounds.rank
#check @Fibres89.Bounds.symRank
#print Fibres89.Bounds.symRank
#print axioms Fibres89.Bounds.symRank
#check @Fibres89.Bounds.nullity
#print Fibres89.Bounds.nullity
#print axioms Fibres89.Bounds.nullity
#check @Fibres89.Bounds.forced
#print Fibres89.Bounds.forced
#print axioms Fibres89.Bounds.forced
#check @Fibres89.Bounds.marks
#print Fibres89.Bounds.marks
#print axioms Fibres89.Bounds.marks
#check @Fibres89.Bounds.positive
#print Fibres89.Bounds.positive
#print axioms Fibres89.Bounds.positive
#check @Fibres89.Price
#print Fibres89.Price
#print axioms Fibres89.Price
#check @Fibres89.Price.mk
#print Fibres89.Price.mk
#print axioms Fibres89.Price.mk
#check @Fibres89.Price.identify
#print Fibres89.Price.identify
#print axioms Fibres89.Price.identify
#check @Fibres89.Price.localCount
#print Fibres89.Price.localCount
#print axioms Fibres89.Price.localCount
#check @Fibres89.Price.split
#print Fibres89.Price.split
#print axioms Fibres89.Price.split
#check @Fibres89.Price.nothingMissing
#print Fibres89.Price.nothingMissing
#print axioms Fibres89.Price.nothingMissing
#check @Fibres89.Price.identity
#print Fibres89.Price.identity
#print axioms Fibres89.Price.identity
#check @Fibres89.Price.sharp
#print Fibres89.Price.sharp
#print axioms Fibres89.Price.sharp
#check @Fibres89.Price.sharpIff
#print Fibres89.Price.sharpIff
#print axioms Fibres89.Price.sharpIff
#check @Fibres89.Price.uniform
#print Fibres89.Price.uniform
#print axioms Fibres89.Price.uniform
#check @Fibres89.Price.uniformIff
#print Fibres89.Price.uniformIff
#print axioms Fibres89.Price.uniformIff
#check @Fibres89.Price.lower
#print Fibres89.Price.lower
#print axioms Fibres89.Price.lower
#check @Fibres89.Invariant
#print Fibres89.Invariant
#print axioms Fibres89.Invariant
#check @Fibres89.Laws
#print Fibres89.Laws
#print axioms Fibres89.Laws
#check @Fibres89.Laws.mk
#print Fibres89.Laws.mk
#print axioms Fibres89.Laws.mk
#check @Fibres89.Laws.classes
#print Fibres89.Laws.classes
#print axioms Fibres89.Laws.classes
#check @Fibres89.Laws.bounds
#print Fibres89.Laws.bounds
#print axioms Fibres89.Laws.bounds
#check @Fibres89.Laws.change
#print Fibres89.Laws.change
#print axioms Fibres89.Laws.change
#check @Fibres89.Laws.ordinary
#print Fibres89.Laws.ordinary
#print axioms Fibres89.Laws.ordinary
#check @Fibres89.Laws.converse
#print Fibres89.Laws.converse
#print axioms Fibres89.Laws.converse
#check @Fibres89.Goal
#print Fibres89.Goal
#print axioms Fibres89.Goal
#check @Fibres89.useOrdinary
#print Fibres89.useOrdinary
#print axioms Fibres89.useOrdinary
#check @Fibres89.useExact
#print Fibres89.useExact
#print axioms Fibres89.useExact
#check @Fibres89.Test.downJ
#print Fibres89.Test.downJ
#print axioms Fibres89.Test.downJ
#check @Fibres89.Test.flatJ
#print Fibres89.Test.flatJ
#print axioms Fibres89.Test.flatJ
#check @Fibres89.Test.coordinates
#print Fibres89.Test.coordinates
#print axioms Fibres89.Test.coordinates
#check @Fibres89.Test.forms
#print Fibres89.Test.forms
#print axioms Fibres89.Test.forms
#check @Fibres89.Test.downRank
#print Fibres89.Test.downRank
#print axioms Fibres89.Test.downRank
#check @Fibres89.Test.flatRank
#print Fibres89.Test.flatRank
#print axioms Fibres89.Test.flatRank
#check @Fibres89.Test.rankTrap
#print Fibres89.Test.rankTrap
#print axioms Fibres89.Test.rankTrap
#check @Fibres89.Test.nonsingular
#print Fibres89.Test.nonsingular
#print axioms Fibres89.Test.nonsingular
#check @Fibres89.Test.fourChars
#print Fibres89.Test.fourChars
#print axioms Fibres89.Test.fourChars
#check @Fibres89.Test.planeH
#print Fibres89.Test.planeH
#print axioms Fibres89.Test.planeH
#check @Fibres89.Test.each
#print Fibres89.Test.each
#print axioms Fibres89.Test.each
#check @Fibres89.Test.three
#print Fibres89.Test.three
#print axioms Fibres89.Test.three
#check @Fibres89.Test.allThree
#print Fibres89.Test.allThree
#print axioms Fibres89.Test.allThree
#check @Fibres89.Test.one
#print Fibres89.Test.one
#print axioms Fibres89.Test.one
#check @Fibres89.Test.label
#print Fibres89.Test.label
#print axioms Fibres89.Test.label
#check @Fibres89.Test.exactOne
#print Fibres89.Test.exactOne
#print axioms Fibres89.Test.exactOne
#check @Fibres89.Test.threeLabels
#print Fibres89.Test.threeLabels
#print axioms Fibres89.Test.threeLabels
#check @Fibres89.Test.first
#print Fibres89.Test.first
#print axioms Fibres89.Test.first
#check @Fibres89.Test.kept
#print Fibres89.Test.kept
#print axioms Fibres89.Test.kept
#check @Fibres89.Test.reduced
#print Fibres89.Test.reduced
#print axioms Fibres89.Test.reduced
#check @Fibres89.Test.validReduced
#print Fibres89.Test.validReduced
#print axioms Fibres89.Test.validReduced
#check @Fibres89.Test.incomplete
#print Fibres89.Test.incomplete
#print axioms Fibres89.Test.incomplete
#check @Fibres89.Test.deleted
#print Fibres89.Test.deleted
#print axioms Fibres89.Test.deleted
#check @Fibres89.Test.dup
#print Fibres89.Test.dup
#print axioms Fibres89.Test.dup
#check @Fibres89.Test.duplicate
#print Fibres89.Test.duplicate
#print axioms Fibres89.Test.duplicate
#check @Fibres89.Test.inputRanks
#print Fibres89.Test.inputRanks
#print axioms Fibres89.Test.inputRanks
#check @Fibres89.Test.identitySix
#print Fibres89.Test.identitySix
#print axioms Fibres89.Test.identitySix
#check @Fibres89.Test.idLabels
#print Fibres89.Test.idLabels
#print axioms Fibres89.Test.idLabels
#check @Fibres89.Test.idMap
#print Fibres89.Test.idMap
#print axioms Fibres89.Test.idMap
#check @Fibres89.Test.exactIdentity
#print Fibres89.Test.exactIdentity
#print axioms Fibres89.Test.exactIdentity
#check @Fibres89.Test.emptyMarks
#print Fibres89.Test.emptyMarks
#print axioms Fibres89.Test.emptyMarks
#check @Fibres89.Test.invisible
#print Fibres89.Test.invisible
#print axioms Fibres89.Test.invisible
#check @Fibres89.Test.concrete
#print Fibres89.Test.concrete
#print axioms Fibres89.Test.concrete
#check @Fibres89.project
#print Fibres89.project
#print axioms Fibres89.project
#check @Fibres89.project_onto
#print Fibres89.project_onto
#print axioms Fibres89.project_onto
#check @Fibres89.project_eq
#print Fibres89.project_eq
#print axioms Fibres89.project_eq
#check @Fibres89.classes
#print Fibres89.classes
#print axioms Fibres89.classes
#check @Fibres89.selected
#print Fibres89.selected
#print axioms Fibres89.selected
#check @Fibres89.selectedRep
#print Fibres89.selectedRep
#print axioms Fibres89.selectedRep
#check @Fibres89.embed
#print Fibres89.embed
#print axioms Fibres89.embed
#check @Fibres89.represented
#print Fibres89.represented
#print axioms Fibres89.represented
#check @Fibres89.image
#print Fibres89.image
#print axioms Fibres89.image
#check @Fibres89.onto_iff
#print Fibres89.onto_iff
#print axioms Fibres89.onto_iff
#check @Fibres89.identify
#print Fibres89.identify
#print axioms Fibres89.identify
#check @Fibres89.converseData
#print Fibres89.converseData
#print axioms Fibres89.converseData
#check @Fibres89.partition
#print Fibres89.partition
#print axioms Fibres89.partition
#check @Fibres89.nothing
#print Fibres89.nothing
#print axioms Fibres89.nothing
#check @Fibres89.sumPartition
#print Fibres89.sumPartition
#print axioms Fibres89.sumPartition
#check @Fibres89.noLoss
#print Fibres89.noLoss
#print axioms Fibres89.noLoss
#check @Fibres89.doubleRank
#print Fibres89.doubleRank
#print axioms Fibres89.doubleRank
#check @Fibres89.balance
#print Fibres89.balance
#print axioms Fibres89.balance
#check @Fibres89.bounds
#print Fibres89.bounds
#print axioms Fibres89.bounds
#check @Fibres89.hidden
#print Fibres89.hidden
#print axioms Fibres89.hidden
#check @Fibres89.ordinary
#print Fibres89.ordinary
#print axioms Fibres89.ordinary
#check @Fibres89.solution
#print Fibres89.solution
#print axioms Fibres89.solution
#check @Fibres89.Applied.mark
#print Fibres89.Applied.mark
#print axioms Fibres89.Applied.mark
#check @Fibres89.Applied.incompleteAllowed
#print Fibres89.Applied.incompleteAllowed
#print axioms Fibres89.Applied.incompleteAllowed
#check @Fibres89.Applied.completeMap
#print Fibres89.Applied.completeMap
#print axioms Fibres89.Applied.completeMap
#check @Fibres89.Applied.byRepresentatives
#print Fibres89.Applied.byRepresentatives
#print axioms Fibres89.Applied.byRepresentatives
#check @Fibres89.Applied.byDeficit
#print Fibres89.Applied.byDeficit
#print axioms Fibres89.Applied.byDeficit
#check @Fibres89.Applied.bothPackages
#print Fibres89.Applied.bothPackages
#print axioms Fibres89.Applied.bothPackages
#check @Fibres89.Applied.shift
#print Fibres89.Applied.shift
#print axioms Fibres89.Applied.shift
#check @Fibres89.Applied.afterDeletion
#print Fibres89.Applied.afterDeletion
#print axioms Fibres89.Applied.afterDeletion
#check @Fibres89.Applied.completePlane
#print Fibres89.Applied.completePlane
#print axioms Fibres89.Applied.completePlane
#check @Fibres89.Applied.symmetricPlane
#print Fibres89.Applied.symmetricPlane
#print axioms Fibres89.Applied.symmetricPlane
#check @Fibres89.Applied.visibleShift
#print Fibres89.Applied.visibleShift
#print axioms Fibres89.Applied.visibleShift
#check @Fibres89.Applied.emptyCase
#print Fibres89.Applied.emptyCase
#print axioms Fibres89.Applied.emptyCase
#check @Fibres89.Applied.positiveExample
#print Fibres89.Applied.positiveExample
#print axioms Fibres89.Applied.positiveExample
#check @Fibres89.Applied.frozenUse
#print Fibres89.Applied.frozenUse
#print axioms Fibres89.Applied.frozenUse
#check @Fibres89.Audit.exact
#print Fibres89.Audit.exact
#print axioms Fibres89.Audit.exact
#check @Fibres89.Audit.joint
#print Fibres89.Audit.joint
#print axioms Fibres89.Audit.joint
