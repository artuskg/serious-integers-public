import Lean
import R09Swap80Freeze
import R09Swap80
import R09Swap80Apply
import R09Swap80Audit
import R09Descent84Freeze
import R09Descent84
import R09Descent84Apply
import R09Descent84Audit
open Lean in #eval show CoreM Unit from do
  let env ← getEnv
  let ok : Std.HashSet Name := ([`propext,`Classical.choice,`Quot.sound]).foldl (·.insert ·) {}
  let mods : List Name := [`R09Swap80Freeze,`R09Swap80,`R09Swap80Apply,`R09Swap80Audit,`R09Descent84Freeze,`R09Descent84,`R09Descent84Apply,`R09Descent84Audit]
  let nmods : List Name := [`R09Descent84Freeze,`R09Descent84,`R09Descent84Apply,`R09Descent84Audit]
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
  IO.println s!"AXIOM_CHECK: RESOLVED={idxs.length}/{mods.length} NEW={nidxs.length}/{nmods.length} CHECKED={c} NEW_DECLS={nc} UNEXPECTED_AXIOMS=0"
