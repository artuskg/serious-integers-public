import Lean
import R09Evaluation86Freeze
import R09Evaluation86
import R09Evaluation86Apply
import R09Evaluation86Audit
open Lean in #eval show CoreM Unit from do
  let env ← getEnv
  let ok : Std.HashSet Name := ([`propext,`Classical.choice,`Quot.sound]).foldl (·.insert ·) {}
  let ms : List Name := [`R09Evaluation86Freeze,`R09Evaluation86,`R09Evaluation86Apply,`R09Evaluation86Audit]
  let mut idxs := []
  for m in ms do
    match env.getModuleIdx? m with
    | some i => idxs := i :: idxs
    | none => throwError s!"MISSING {m}"
  let mut c := 0; let mut bad : List String := []
  for (nm, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? nm then
      if idxs.contains i then
        c := c + 1
        for ax in ← Lean.collectAxioms nm do
          if !ok.contains ax then bad := s!"{nm}->{ax}" :: bad
  if !bad.isEmpty then throwError s!"BAD {bad}"
  IO.println s!"AXIOM_CHECK: RESOLVED={idxs.length}/{ms.length} CHECKED={c} KNOWN_LEGACY=0 UNEXPECTED_AXIOMS=0"
