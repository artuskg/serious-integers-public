import Lean
import Lean.Replay
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Lean

def must (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
  return ci

def checkType (env : Environment) (n : Name) (label : String) (expected : Expr)
    (want : Bool := true) : IO Unit := do
  let ci ← must env n
  unless ci matches .thmInfo _ do throw <| IO.userError s!"not theorem {n}"
  unless ci.levelParams.isEmpty do throw <| IO.userError s!"unexpected levels {n}"
  match Kernel.isDefEq env {} ci.type expected with
  | .ok b =>
    IO.println s!"full defeq {n} vs {label} {b}"
    unless b == want do throw <| IO.userError s!"wrong type {n}"
  | .error _ => throw <| IO.userError s!"kernel comparison failed {n}"

def solver : Name := `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
def phase : Name := `Row31.phaseTests_proved
def charts : Name := `Row31.fromChartsOnly
def assembly : Name := `DirectArrow_Tier1_SkolemPositivity_Row31_Charts
def finalRoot : Name := `Row31.fromPersistentLast
def reduction : Name := `Row31.arithmeticCharts_iff_persistent
def sufficiency : Name := `Row31.arithmeticCharts_of_persistentLast
def geometry : Name := `Row31.fromPersistentCover
abbrev Decls := Std.HashMap Name ConstantInfo

def closure (env : Environment) (roots : List Name) (initial : Decls := {}) : IO Decls := do
  let mut todo := roots
  let mut queued : NameSet := .empty
  for n in roots do queued := queued.insert n
  let mut seen := initial
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let ci ← must env n
    seen := seen.insert n ci
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo ind := ci then
      for dep in ind.all do deps := deps.insert dep
    for dep in deps do
      unless seen.contains dep || queued.contains dep do
        queued := queued.insert dep
        todo := dep :: todo
  return seen

def inspect (tag : String) (seen : Decls) (ev : Bool) : IO Unit := do
  let mut bad := 0
  let mut axioms := 0
  let mut uns := 0
  let mut part := 0
  let mut banned := 0
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  for (n, ci) in seen do
    if let .axiomInfo _ := ci then
      IO.println s!"{tag} axiom {n}"
      axioms := axioms+1
      unless allowed.contains n do bad := bad+1
    if ci.isUnsafe then uns := uns+1
    if ci.isPartial then part := part+1
    if [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler,
        `SkolemPositivity.statement].contains n then
      IO.println s!"banned {n}"
      banned := banned+1
  IO.println s!"{tag} closure={seen.size} axioms={axioms} custom={bad} unsafe={uns} partial={part} banned={banned}"
  IO.println s!"{tag} solver={seen.contains solver} archiveProof={seen.contains `SkolemPositivity.statement}"
  unless bad + uns + part + banned == 0 && seen.contains solver == ev do
    throw <| IO.userError s!"bad dependencies {tag}"
  unless axioms == allowed.length do throw <| IO.userError "missing axiom"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `row31_charts.Targets}] {} 0 (loadExts := false) (level := .private)
  IO.println s!"Lean {Lean.versionString} imports {env.header.moduleNames.size}"
  unless Lean.versionString == "4.34.1" do throw <| IO.userError "version"
  let archive := `SkolemPositivity.statement
  let tp := (← must env archive).type
  let names := ["ClassFormExists","ClassFormCount","SignThresholdEffective","PositivityStableOrOscillating",
    "PositivityTame","PositivitySimpleDominant","PositivityOrderFive","simpleListDominant","positivitySimple"]
  let atom := fun x => mkConst ("SkolemPositivity.Arithmetic.Roth.Positivity." ++ x).toName
  let literal := fun (xs : List String) =>
    xs.foldr (fun a r => mkApp2 (mkConst `And) (atom a) r) (atom "ultimatePositivitySimple")
  checkType env archive "SkolemPositivity.Statement" (mkConst `SkolemPositivity.Statement)
  checkType env archive "literal ten" (literal names)
  checkType env archive "reversed first nine" (literal names.reverse) false
  let specs := [
    ("seed_spec","initial"),("seed_comp","generate"),("test_comp","decideTest"),
    ("live_comp","decideLive"),("point_spec","point"),("pointAsk_partrec","request"),
    ("ask_partrec","program"),("respond_partrec","steps"),("respond_total","total"),
    ("Atlas.charts","charts")]
  let expected := fun t => mkConst ("Row31.Ladder.Target." ++ t).toName
  for (n,t) in specs do
    checkType env ("Row31.Ladder." ++ n).toName t (expected t)
  checkType env phase "PhaseTests" (mkConst `Row31.PhaseTests)
  checkType env solver "EVSpec" (mkConst `Row31.EVSpec)
  checkType env reduction "ArithmeticCharts iff literal residual" (expected "sharp")
  checkType env `Row31.arithmeticCharts_iff_last "ArithmeticCharts iff Last" (expected "all")
  checkType env `Row31.arithmeticCharts_iff_cover "ArithmeticCharts iff PersistentCover" (expected "geometry")
  let arrow := fun a b => mkForall `premise .default a b
  let ac := mkConst `Row31.ArithmeticCharts
  checkType env charts "ArithmeticCharts -> archive" (arrow ac tp)
  checkType env sufficiency "literal residual -> ArithmeticCharts" (arrow (expected "residual") ac)
  checkType env finalRoot "literal residual -> archive" (arrow (expected "residual") tp)
  checkType env geometry "PersistentCover -> archive" (arrow (mkConst `Row31.Ladder.PersistentCover) tp)
  checkType env sufficiency "ArithmeticCharts" ac false
  checkType env finalRoot "bare archive" tp false
  checkType env geometry "bare archive" tp false
  for n in [`Row31.arithmeticCharts_proved,`Row31.skolemPositivity_proved] do
    if (env.toKernelEnv.find? n).isSome then throw <| IO.userError s!"unexpected root {n}"
    IO.println s!"absent {n}"
  let mut localNames : Array Name := #[]
  let mut modules := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if m == assembly || m.toString.startsWith "row31_charts." then
      modules := modules + 1
      let mut thms := 0
      for n in md.constNames, ci in md.constants do
        if ci matches .thmInfo _ then thms := thms+1
        if ci.isUnsafe || ci.isPartial then IO.println s!"generated? {n}"
        localNames := localNames.push n
      IO.println s!"logical {m} constants={md.constNames.size} theorems={thms}"
  IO.println s!"new modules={modules} local={localNames.size}"
  unless modules == 36 do throw <| IO.userError "incomplete module set"
  let bare ← closure env [finalRoot]
  inspect "conditional" bare true
  for n in [phase,solver,charts,sufficiency,reduction,`Row31.Ladder.Atlas.charts,
      `Row31.Ladder.narrow_gap,`Row31.Ladder.test_iff,`Row31.Ladder.point_spec] do
    unless bare.contains n do throw <| IO.userError s!"missing proof edge {n}"
  let seen ← closure env localNames.toList bare
  inspect "union" seen true
  for n in [`Row31.Ladder.Moving.no_uniform,`Row31.Ladder.pair_clear,
      `Row31.Ladder.regularCut_comp,`Row31.Ladder.homogeneous_margin,`Row31.Ladder.Affine.no_uniform,
      `Row31.Ladder.Example.nonempty,`Row31.Ladder.branch_control,`Row31.Ladder.seed_spec,
      `Row31.Ladder.seed_comp,`Row31.Ladder.projective_requests,`Row31.Ladder.test_comp] do
    unless seen.contains n do throw <| IO.userError s!"missing module {n}"
  for (n,ci) in seen do
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do throw <| IO.userError s!"missing dependency {n} -> {dep}"
  IO.println "all dependency edges accounted for"
  (← IO.getStdout).flush
  let rebuilt ← (← mkEmptyEnvironment).toKernelEnv.replay seen
  for (n,original) in seen do
    let some ci := rebuilt.find? n | throw <| IO.userError s!"missing after replay {n}"
    unless ci.type == original.type do throw <| IO.userError s!"type changed {n}"
  if (rebuilt.find? archive).isSome then throw <| IO.userError "archive proof replayed"
  IO.println s!"fresh kernel replay passed {seen.size} declarations, {localNames.size} local, all types unchanged"
