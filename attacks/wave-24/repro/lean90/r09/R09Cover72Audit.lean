import R09Cover72Freeze
import R09Cover72
import R09Cover72Apply

namespace R09Cover72
open Real Finset

example : Target := target
example : Conclusion := consume target
example : Conclusion := application

theorem audited (A B C : ℝ) (d : ℕ) (h : ordered A B C)
    (hd : divisorBound (cut A B C) d) :
    ∃ F : Finset Vec, certificate A B C d F ∧ (F.card : ℝ) ≤ 108 * √(vol A B C) ∧
      (incidences (box A B C) F : ℝ) ≤ 539 * vol A B C * (d:ℝ)^3 ∧
      cost (box A B C) F ≤ 242 * (d:ℝ)^((3:ℝ)/2) * (vol A B C)^((3:ℝ)/4) := by
  obtain ⟨F,⟨hF,hc,hi⟩,hs⟩ := strongest A B C d h hd
  exact ⟨F,hF,hc,hi,hs⟩
end R09Cover72

open Lean in
#eval show CoreM Unit from do
  let mods : List Name := [`R09Cover72Freeze, `R09Cover72, `R09Cover72Apply]
  let heads : List (Name × Name) := [(`R09Cover72Freeze, `R09Cover72.side_iff), (`R09Cover72Freeze, `R09Cover72.box_iff), (`R09Cover72Freeze, `R09Cover72.unit_primitive), (`R09Cover72Freeze, `R09Cover72.boundary), (`R09Cover72Freeze, `R09Cover72.satisfier), (`R09Cover72Freeze, `R09Cover72.excluded), (`R09Cover72Freeze, `R09Cover72.multiple), (`R09Cover72Freeze, `R09Cover72.just_over), (`R09Cover72Freeze, `R09Cover72.fractional), (`R09Cover72Freeze, `R09Cover72.cauchy), (`R09Cover72Freeze, `R09Cover72.consume), (`R09Cover72, `R09Cover72.balanced), (`R09Cover72, `R09Cover72.unbalanced), (`R09Cover72, `R09Cover72.improved), (`R09Cover72, `R09Cover72.target), (`R09Cover72Apply, `R09Cover72.application), (`R09Cover72Apply, `R09Cover72.powers), (`R09Cover72Apply, `R09Cover72.strongest)]
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  IO.println s!"ALLOWED_AXIOMS={allowed}"
  if mods.eraseDups.length != mods.length || (heads.map Prod.snd).eraseDups.length != heads.length then
    throwError "DUPLICATE_EXPECTATION"
  let mut roots : Array Name := #[]
  for m in env.header.moduleNames do
    if m.toString.startsWith "R09Cover72" && !mods.contains m then
      throwError s!"OMITTED_MODULE {m}"
  let mut resolved := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError s!"MISSING_MODULE {m}"
    let mut hc := 0
    for (owner, name) in heads do
      if owner == m then
        unless env.getModuleIdxFor? name == some idx do throwError s!"BAD_OWNER {name}"
        let some (.thmInfo _) := env.find? name | throwError s!"NOT_THEOREM {name}"
        IO.println s!"HEAD {m} {name}"
        hc := hc + 1
    if hc == 0 then throwError s!"NO_HEAD {m}"
    resolved := resolved + hc
    let before := roots.size
    let some data := env.header.moduleData[idx]? | throwError s!"UNRESOLVED_INDEX {m}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name == some idx) && (env.find? name).isSome do
        throwError s!"UNRESOLVED_DECL {m} {name}"
      if roots.contains name then throwError s!"DUPLICATE_DECL {m} {name}"
      roots := roots.push name
    for (_, name) in heads.filter (fun h => h.1 == m) do
      unless data.constNames.contains name do throwError s!"ABSENT_HEAD {m} {name}"
    let mut count := 0
    for (name, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? name == some idx then
        count := count + 1
        unless data.constNames.contains name do throwError s!"SKIPPED_DECL {m} {name}"
    unless count == roots.size - before do throwError s!"COUNT_MISMATCH {m}"
    if before == roots.size then throwError s!"EMPTY_MODULE {m}"
    IO.println s!"MODULE {m} INDEX={idx} ROOTS={roots.size - before} HEADS={hc}"
  if resolved != heads.length then throwError "MISSING_HEAD"

  let mut bad := 0
  let mut union : Std.HashSet Name := {}
  for n in roots do
    let axs ← Lean.collectAxioms n
    IO.println s!"ROOT {n} AXIOMS={axs}"
    for ax in axs do
      union := union.insert ax
      if !allowed.contains ax then
        IO.println s!"UNEXPECTED_AXIOM {n} {ax}"
        bad := bad + 1
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut bases : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError s!"UNRESOLVED {n}"
    if n == `SkolemPositivity.statement || n == `sorryAx || n == `Lean.ofReduceBool ||
       n == `Lean.ofReduceNat || n == `Lean.trustCompiler || ci.isUnsafe then
      throwError s!"FORBIDDEN {n}"
    if let .axiomInfo _ := ci then
      bases := bases.insert n
      if !allowed.contains n then bad := bad + 1
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  for ax in allowed do
    if union.contains ax != bases.contains ax then throwError s!"AXIOM_DISAGREEMENT {ax}"
  IO.println s!"RESOLVED_CORE=0/0 RESOLVED_NEW={mods.length}/{mods.length} HEADS={resolved}/{heads.length} ROOTS={roots.size} CLOSURE={seen.size} AXIOMS={union.toList} BASES={bases.toList} BAD_AXIOMS={bad}"
  unless bad == 0 do throwError "BAD_AXIOMS"
