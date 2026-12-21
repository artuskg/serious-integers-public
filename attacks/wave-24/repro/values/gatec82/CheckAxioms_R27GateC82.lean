import Lean
import PolynomialValues
import OAI.NumberTheory.Vojta.Statements
import OAI.NumberTheory.Vojta.Main
import R27GateC82Freeze
import R27GateC82Bind
import R27GateC82Apply

-- Definitional type checks against unchanged PolynomialValues.Statement
example : PolynomialValues.Statement := viaHeight82
example : PolynomialValues.Statement := viaFibre82
example : Row27.TVSpec := bound82
example : OAI.NumberTheory.Vojta.TruncatedHeightInequality := exactCommon82

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ([`propext, `Classical.choice, `Quot.sound]).foldl (·.insert ·) {}
  let keyRoots : List Name := [
    `OAI.NumberTheory.Vojta.truncated_height_inequality,
    `exactComparator82,
    `exactCommon82,
    `bound82,
    `viaHeight82,
    `viaFibre82,
    `heightFew82,
    `heightDegree82,
    `heightPacking82,
    `fibreFew82,
    `fibreDegree82,
    `fibrePacking82
  ]
  for r in keyRoots do
    if !env.contains r then
      throwError s!"MISSING_KEY_ROOT: {r}"
    let axs ← Lean.collectAxioms r
    for ax in axs do
      if !allowed.contains ax then
        throwError s!"UNEXPECTED_KEY_AXIOM: {r} -> {ax}"
    IO.println s!"KEY_ROOT_OK {r} axioms={axs.toList}"
  -- Check all declarations owned by our 3 SI binding modules
  let siMods : List Name := [`R27GateC82Freeze, `R27GateC82Bind, `R27GateC82Apply]
  let mut siIdxs : List Nat := []
  for m in siMods do
    match env.getModuleIdx? m with
    | some idx => siIdxs := idx :: siIdxs
    | none => throwError s!"MISSING_SI_MOD: {m}"
  let mut siDeclCount := 0
  for (name, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if siIdxs.contains idx then
        siDeclCount := siDeclCount + 1
        let axs ← Lean.collectAxioms name
        for ax in axs do
          if !allowed.contains ax then
            throwError s!"UNEXPECTED_SI_AXIOM: {name} -> {ax}"
  IO.println s!"AXIOM_CHECK_R27GATEC82: KEY_ROOTS={keyRoots.length}/12 SI_MODS=3/3 SI_DECLS={siDeclCount} UNEXPECTED_AXIOMS=0 SORRY_AX=0"
