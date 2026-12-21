import Lean
import R09Trace80Freeze
import R09Trace80
import R09Trace80Apply
import R09Trace80Audit
import R09Chart83Freeze
import R09Chart83
import R09Chart83Apply
import R09Chart83Audit
import R09Pairing83Freeze
import R09Pairing83
import R09Pairing83Apply
import R09Pairing83Audit
import R09Blij83Freeze
import R09Blij83
import R09Blij83Apply
import R09Blij83Audit
import R09Field85Freeze
import R09Field85
import R09Field85Apply
import R09Field85Audit
import R09CubicSig88Freeze
import R09CubicSig88
import R09CubicSig88Apply
import R09CubicSig88Audit

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ([`propext, `Classical.choice, `Quot.sound]).foldl (·.insert ·) {}
  let targetMods : List Name := [`R09Trace80Freeze, `R09Trace80, `R09Trace80Apply, `R09Trace80Audit, `R09Chart83Freeze, `R09Chart83, `R09Chart83Apply, `R09Chart83Audit, `R09Pairing83Freeze, `R09Pairing83, `R09Pairing83Apply, `R09Pairing83Audit, `R09Blij83Freeze, `R09Blij83, `R09Blij83Apply, `R09Blij83Audit, `R09Field85Freeze, `R09Field85, `R09Field85Apply, `R09Field85Audit, `R09CubicSig88Freeze, `R09CubicSig88, `R09CubicSig88Apply, `R09CubicSig88Audit]
  let newMods : List Name := [`R09CubicSig88Freeze, `R09CubicSig88, `R09CubicSig88Apply, `R09CubicSig88Audit]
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
