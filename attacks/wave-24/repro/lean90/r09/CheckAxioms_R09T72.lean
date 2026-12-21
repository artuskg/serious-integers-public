import Lean
import R09Cover72Freeze
import R09Cover72
import R09Cover72Apply
import R09Cover72Audit
import R09Strip72Freeze
import R09Strip72
import R09Strip72Apply
import R09Strip72Audit

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ([`propext, `Classical.choice, `Quot.sound]).foldl (·.insert ·) {}
  let targetMods : List Name := [`R09Cover72Freeze, `R09Cover72, `R09Cover72Apply, `R09Cover72Audit, `R09Strip72Freeze, `R09Strip72, `R09Strip72Apply, `R09Strip72Audit]
  let mut modIdxs : List Nat := []
  let mut missing : List Name := []
  for m in targetMods do
    if let some idx := env.getModuleIdx? m then
      modIdxs := idx :: modIdxs
    else
      missing := m :: missing
  if !missing.isEmpty then
    throwError s!"MISSING_MODULES: {missing}"
  let mut checked := 0
  let mut unexpected : List String := []
  for (name, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modIdxs.contains idx then
        checked := checked + 1
        let axs ← Lean.collectAxioms name
        for ax in axs do
          if !allowed.contains ax then
            unexpected := s!"{name} -> {ax}" :: unexpected
            IO.println s!"UNEXPECTED_AXIOM {name} -> {ax}"
  if !unexpected.isEmpty then
    throwError s!"UNEXPECTED_AXIOMS: {unexpected}"
  IO.println s!"AXIOM_CHECK: RESOLVED_MODS={modIdxs.length}/{targetMods.length} CHECKED_DECLS={checked} KNOWN_LEGACY=0 UNEXPECTED_AXIOMS=0"
