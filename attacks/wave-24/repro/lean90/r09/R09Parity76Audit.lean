import R09Parity76Freeze
import R09Parity76
import R09Parity76Apply

#check (R09Parity76.algebra : R09Parity76.Algebra)
#check (R09Parity76.localParity : R09Parity76.LocalParity)
#check (R09Parity76.uniqueParity : R09Parity76.UniqueParity)
#check (R09Parity76.correction : R09Parity76.Correction)
#check (R09Parity76.target : R09Parity76.Target)
#check (R09Parity76.consumer : R09Parity76.Target → R09Parity76.Application)
#check (R09Parity76.application : R09Parity76.Application)

namespace R09Parity76
theorem checkedTarget : Target := target
theorem checkedApplication : Application := consumer checkedTarget
theorem checkedSix :
    (∃! m, Solution {2, 3} (Controls.table {2, 3}) m) ∧
    Solution {2, 3} (Controls.table {2, 3}) 6 := appliedSix
theorem checkedRoot {R : Type} [CommRing R] [IsDedekindDomain R] [Infinite R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (rank : Module.finrank ℤ R = 4) (S : Finset ℕ) (D : Data) [∀ p, Fintype (D.J p)]
    (hi : IntegralOn S D)
    (hp : ∀ p ∈ S, Presented p (D.a p) (D.δ p) (D.e p))
    (P : (p : ℕ) → D.J p → Ideal R) (A : Ideal R) (Δ : ℤ)
    (ha : A = ∏ p ∈ S, ∏ j, P p j ^ (D.a p j + D.δ p j).toNat)
    (hr : ∀ p ∈ S, Ideal.span {(p : R)} = ∏ j, P p j ^ D.e p j)
    (hn : Ideal.absNorm A = Δ.natAbs ^ 2) :
    ∃! m, Solution S D m ∧ ∃ I : Ideal R, Ideal.span {(m : R)} * A = I ^ 2 ∧
      Ideal.absNorm I = m ^ 2 * Δ.natAbs := by
  exact quarticRoot rank S D hi hp P A Δ ha hr hn
end R09Parity76
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let expected : List Name := [`R09Parity76Freeze, `R09Parity76, `R09Parity76Apply]
  let entries : List (Name × List Name) := [
    (`R09Parity76Freeze, [`R09Parity76.Row, `R09Parity76.Row.b, `R09Parity76.Row.yi, `R09Parity76.Row.y, `R09Parity76.Row.U, `R09Parity76.Row.df, `R09Parity76.Row.disc, `R09Parity76.Row.w, `R09Parity76.Row.z, `R09Parity76.Row.Good, `R09Parity76.Row.Descent, `R09Parity76.Row.SignedIndex, `R09Parity76.Normalized, `R09Parity76.Transport, `R09Parity76.Algebra, `R09Parity76.LocalParity, `R09Parity76.Presented, `R09Parity76.Bit, `R09Parity76.UniqueParity, `R09Parity76.Data, `R09Parity76.IntegralOn, `R09Parity76.Halves, `R09Parity76.Solution, `R09Parity76.Correction, `R09Parity76.Target, `R09Parity76.Application, `R09Parity76.consumer, `R09Parity76.Controls.split, `R09Parity76.Controls.traces, `R09Parity76.Controls.swapped, `R09Parity76.Controls.indexed, `R09Parity76.Controls.indexedGood, `R09Parity76.Controls.normalizedRat, `R09Parity76.Controls.value3, `R09Parity76.Controls.legal, `R09Parity76.Controls.table, `R09Parity76.Controls.unramified, `R09Parity76.Controls.near, `R09Parity76.Controls.pin, `R09Parity76.Controls.empty, `R09Parity76.Controls.singleton, `R09Parity76.Controls.endToEnd3, `R09Parity76.Controls.dyadic, `R09Parity76.Controls.wildBoundary]),
    (`R09Parity76, [`R09Parity76.Row.twoTraces, `R09Parity76.Row.difference, `R09Parity76.Row.derivativeAt, `R09Parity76.Row.vandermonde, `R09Parity76.Row.descendCleared, `R09Parity76.Row.descend, `R09Parity76.Row.signedSquare, `R09Parity76.algebra, `R09Parity76.evenVal, `R09Parity76.exactValuation, `R09Parity76.localParity, `R09Parity76.uniqueParity, `R09Parity76.productExponent, `R09Parity76.halve, `R09Parity76.correction, `R09Parity76.target]),
    (`R09Parity76Apply, [`R09Parity76.application, `R09Parity76.appliedThree, `R09Parity76.appliedTwo, `R09Parity76.appliedSix, `R09Parity76.Row.cubic, `R09Parity76.Row.cubicDiscr, `R09Parity76.Row.cubicDerivative, `R09Parity76.Row.cubicSplit, `R09Parity76.Row.polynomialDescent, `R09Parity76.scalarIdeal, `R09Parity76.supportedProduct, `R09Parity76.idealSquare, `R09Parity76.quarticRoot])]
  unless (env.getModuleIdx? `Mathlib).isSome do throwError "MISSING_MATHLIB"
  if expected.isEmpty || expected.eraseDups != expected ||
      entries.map Prod.fst != expected then throwError "MODULE_LIST_MISMATCH"
  let declared := env.header.imports.toList.map (·.module)
  let active := env.header.moduleNames.toList.filter fun m => m.toString.startsWith "R09Parity76"
  if active.length != expected.length || active.any (fun m => !expected.contains m) then
    throwError s!"UNEXPECTED_IMPORTS {active}"
  let mut roots : Array Name := #[]
  let mut allHeads : Std.HashSet Name := {}
  let mut resolved := 0
  let mut allAxs : Std.HashSet Name := {}
  for (m, hs) in entries do
    unless (declared.filter (· == m)).length == 1 do throwError s!"DIRECT_IMPORT {m}"
    let some idx := env.getModuleIdx? m | throwError s!"UNRESOLVED_MODULE {m}"
    unless env.header.moduleNames[idx.toNat]? == some m do throwError s!"INDEX_MISMATCH {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError s!"NO_MODULE_DATA {m}"
    if data.constNames.isEmpty || hs.isEmpty then throwError s!"EMPTY_OWNER {m}"
    let mut owned : Std.HashSet Name := {}
    let mut moduleAxs : Std.HashSet Name := {}
    let mut thms := 0
    for n in data.constNames do
      if owned.contains n then throwError s!"DUPLICATE_STORED {n}"
      owned := owned.insert n
      let some owner := env.getModuleIdxFor? n | throwError s!"NO_OWNER {n}"
      if owner != idx then throwError s!"WRONG_OWNER {m} {n}"
      let some ci := env.find? n | throwError s!"MISSING_DECL {n}"
      if ci.isUnsafe then throwError s!"UNSAFE_DECL {n}"
      if let .axiomInfo _ := ci then throwError s!"NEW_AXIOM {n}"
      if let .thmInfo _ := ci then thms := thms + 1
      roots := roots.push n
      let axs ← Lean.collectAxioms n
      for ax in axs do
        unless allowed.contains ax do throwError s!"BAD_AXIOM {n} {ax}"
        moduleAxs := moduleAxs.insert ax
        allAxs := allAxs.insert ax
      IO.println s!"STORED {m} {n} AXIOMS={axs}"
    for n in hs do
      if allHeads.contains n then throwError s!"DUPLICATE_HEAD {n}"
      allHeads := allHeads.insert n
      unless owned.contains n do throwError s!"MISSING_HEAD {m} {n}"
      let axs ← Lean.collectAxioms n
      IO.println s!"HEAD {m} {n} AXIOMS={axs}"
    IO.println s!"MODULE {m} INDEX={idx.toNat} STORED={owned.size} THEOREMS={thms} HEADS={hs.length} AXIOMS={moduleAxs.toList}"
    resolved := resolved + 1
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut bases : Std.HashSet Name := {}
  let mut graphAxs : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError s!"UNRESOLVED_TRANSITIVE {n}"
    let some idx := env.getModuleIdxFor? n | throwError s!"NO_TRANSITIVE_OWNER {n}"
    let some mod := env.header.moduleNames[idx.toNat]? | throwError s!"NO_TRANSITIVE_MODULE {n}"
    bases := bases.insert mod
    if n == `statement || n.toString.endsWith ".statement" ||
        [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
         `Lean.reduceBool, `Lean.reduceNat].contains n then throwError s!"FORBIDDEN {n}"
    if let .axiomInfo _ := ci then
      unless allowed.contains n do throwError s!"BAD_TRANSITIVE_AXIOM {n}"
      graphAxs := graphAxs.insert n
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  if allAxs.size != graphAxs.size || allAxs.toList.any (fun n => !graphAxs.contains n) then
    throwError "AXIOM_UNION_MISMATCH"
  if resolved != expected.length then throwError "RESOLUTION_COUNT"
  for m in bases.toList do IO.println s!"BASE {m}"
  IO.println s!"ALLOWED_AXIOMS={allowed} ACTUAL_AXIOMS={graphAxs.toList}"
  IO.println s!"RESOLVED_CORE=0/0 RESOLVED_NEW={resolved}/{expected.length} STORED={roots.size} HEADS={allHeads.size} REACHABLE={seen.size} BASES={bases.size} BAD_AXIOMS=0"
