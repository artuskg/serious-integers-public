import Lean
import R09Evaluation86Freeze
import R09Evaluation86
import R09Evaluation86Apply
import R09Evaluation86Audit
import R09Radical86Freeze
import R09Radical86
import R09Radical86Apply
import R09Radical86Audit
import R09Fibres89Freeze
import R09Fibres89
import R09Fibres89Apply
import R09Fibres89Audit

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ([`propext, `Classical.choice, `Quot.sound]).foldl (·.insert ·) {}
  let targetMods : List Name := [`R09Evaluation86Freeze, `R09Evaluation86, `R09Evaluation86Apply, `R09Evaluation86Audit, `R09Radical86Freeze, `R09Radical86, `R09Radical86Apply, `R09Radical86Audit, `R09Fibres89Freeze, `R09Fibres89, `R09Fibres89Apply, `R09Fibres89Audit]
  let newMods : List Name := [`R09Fibres89Freeze, `R09Fibres89, `R09Fibres89Apply, `R09Fibres89Audit]
  let mut modIdxs : List Nat := []
  let mut newIdxs : List Nat := []
  let mut missing : List Name := []
  for m in targetMods do
    if let some idx := env.getModuleIdx? m then
      modIdxs := idx :: modIdxs
      if newMods.contains m then newIdxs := idx :: newIdxs
    else missing := m :: missing
  if !missing.isEmpty then throwError s!"MISSING_MODULES: {missing}"
  let mut checked := 0
  let mut newCnt := 0
  let mut unexpected : List String := []
  for (name, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modIdxs.contains idx then
        checked := checked + 1
        if newIdxs.contains idx then newCnt := newCnt + 1
        let axs ← Lean.collectAxioms name
        for ax in axs do
          if !allowed.contains ax then
            unexpected := s!"{name} -> {ax}" :: unexpected
            IO.println s!"UNEXPECTED_AXIOM {name} -> {ax}"
  if !unexpected.isEmpty then throwError s!"UNEXPECTED_AXIOMS: {unexpected}"
  IO.println s!"AXIOM_CHECK: RESOLVED_MODS={modIdxs.length}/{targetMods.length} RESOLVED_NEW={newIdxs.length}/{newMods.length} CHECKED_DECLS={checked} NEW_DECLS={newCnt} KNOWN_LEGACY=0 UNEXPECTED_AXIOMS=0"
