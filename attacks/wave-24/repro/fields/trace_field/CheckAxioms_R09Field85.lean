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
open Lean in #eval show CoreM Unit from do
  let env ← getEnv
  let ok : Std.HashSet Name := ([`propext,`Classical.choice,`Quot.sound]).foldl (·.insert ·) {}
  let mods : List Name := [`R09Trace80Freeze,`R09Trace80,`R09Trace80Apply,`R09Trace80Audit,`R09Chart83Freeze,`R09Chart83,`R09Chart83Apply,`R09Chart83Audit,`R09Pairing83Freeze,`R09Pairing83,`R09Pairing83Apply,`R09Pairing83Audit,`R09Blij83Freeze,`R09Blij83,`R09Blij83Apply,`R09Blij83Audit,`R09Field85Freeze,`R09Field85,`R09Field85Apply,`R09Field85Audit]
  let nmods : List Name := [`R09Field85Freeze,`R09Field85,`R09Field85Apply,`R09Field85Audit]
  let mut idxs := []; let mut nidxs := []
  for m in mods do
    match env.getModuleIdx? m with
    | some i => idxs := i :: idxs; if nmods.contains m then nidxs := i :: nidxs
    | none => throwError s!"MISSING {m}"
  let mut c := 0; let mut nc := 0; let mut bad : List String := []
  for (nm, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? nm then
      if idxs.contains i then
        c := c + 1; if nidxs.contains i then nc := nc + 1
        for ax in ← Lean.collectAxioms nm do
          if !ok.contains ax then bad := s!"{nm}->{ax}" :: bad
  if !bad.isEmpty then throwError s!"BAD {bad}"
  IO.println s!"AXIOM_CHECK: RESOLVED={idxs.length}/{mods.length} NEW={nidxs.length}/{nmods.length} CHECKED={c} NEW_DECLS={nc} KNOWN_LEGACY=0 UNEXPECTED_AXIOMS=0"
