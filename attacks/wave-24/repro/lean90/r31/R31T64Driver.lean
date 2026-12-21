import R31Transport64
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.letVarTypes true
set_option pp.proofs true
set_option pp.maxSteps 4000000
set_option pp.deepTerms true
open R31Transport64
#check (R31Transport64.application : R31Transport64.Consumer)
#check (R31Transport64.controls : R31Transport64.Controls)
#check R31Transport64.LinearAr.observedExact
#check R31Transport64.observedWide
#check R31Pivots63.Inc.twelve
#check R31Construct62.fifth_row
#check R31Pivots63.thick
#check R31Pivots63.nonclosed
#print R31Transport64.Consumer
#print R31Transport64.Applied
#print R31Transport64.Wider
#print R31Transport64.Move
#print R31Transport64.Seed
#print R31Transport64.Strong
#print R31Transport64.Four
#print R31Transport64.Lift
#print R31Transport64.LinearAr.pres
#print R31Transport64.LinearAr.Canon
#print R31Transport64.LinearAr.Exact
#print R31Transport64.LinearAr.Result
#print R31Transport64.Controls
#print R31Transport64.Full
#print R31Transport64.Nine
#print R31Transport64.NineProblem
#print R31Transport64.Guard
#print R31Transport64.Outside
#check @R31Transport64.rebaseEq
#print R31Transport64.rebaseEq
#print axioms R31Transport64.rebaseEq
#check @R31Transport64.frame
#print R31Transport64.frame
#print axioms R31Transport64.frame
#check @R31Transport64.expansion
#print R31Transport64.expansion
#print axioms R31Transport64.expansion
#check @R31Transport64.nonsing
#print R31Transport64.nonsing
#print axioms R31Transport64.nonsing
#check @R31Transport64.select
#print R31Transport64.select
#print axioms R31Transport64.select
#check @R31Transport64.prepareAt
#print R31Transport64.prepareAt
#print axioms R31Transport64.prepareAt
#check @R31Transport64.sections
#print R31Transport64.sections
#print axioms R31Transport64.sections
#check @R31Transport64.inverseTag
#print R31Transport64.inverseTag
#print axioms R31Transport64.inverseTag
#check @R31Transport64.transport
#print R31Transport64.transport
#print axioms R31Transport64.transport
#check @R31Transport64.forced
#print axioms R31Transport64.forced
#check @R31Transport64.fromTwelve
#print R31Transport64.fromTwelve
#print axioms R31Transport64.fromTwelve
#check @R31Transport64.wide
#print R31Transport64.wide
#print axioms R31Transport64.wide
#check @R31Transport64.observedWide
#print R31Transport64.observedWide
#print axioms R31Transport64.observedWide
#check @R31Transport64.consume
#print R31Transport64.consume
#print axioms R31Transport64.consume
#check @R31Transport64.application
#print R31Transport64.application
#print axioms R31Transport64.application
#check @R31Transport64.controls
#print R31Transport64.controls
#print axioms R31Transport64.controls
#check @R31Transport64.LinearAr.sameIdeal
#print R31Transport64.LinearAr.sameIdeal
#print axioms R31Transport64.LinearAr.sameIdeal
#check @R31Transport64.LinearAr.triangular
#print R31Transport64.LinearAr.triangular
#print axioms R31Transport64.LinearAr.triangular
#check @R31Transport64.LinearAr.canonical
#print R31Transport64.LinearAr.canonical
#print axioms R31Transport64.LinearAr.canonical
#check @R31Transport64.LinearAr.atPrime
#print R31Transport64.LinearAr.atPrime
#print axioms R31Transport64.LinearAr.atPrime
#check @R31Transport64.LinearAr.open4
#print axioms R31Transport64.LinearAr.open4
#check @R31Transport64.LinearAr.deliver
#print R31Transport64.LinearAr.deliver
#print axioms R31Transport64.LinearAr.deliver
#check @R31Transport64.LinearAr.observedExact
#print R31Transport64.LinearAr.observedExact
#print axioms R31Transport64.LinearAr.observedExact
#check @R31Transport64.modified
#print R31Transport64.modified
#print axioms R31Transport64.modified
#check @R31Transport64.i11unit
#print R31Transport64.i11unit
#print axioms R31Transport64.i11unit
#check @R31Transport64.i11miss
#print R31Transport64.i11miss
#print axioms R31Transport64.i11miss
#check @R31Transport64.plane
#print R31Transport64.plane
#print axioms R31Transport64.plane
#check @R31Transport64.guarded
#print R31Transport64.guarded
#print axioms R31Transport64.guarded
#check @R31Transport64.suffice
#print R31Transport64.suffice
#print axioms R31Transport64.suffice
#check @R31Transport64.nineReduce
#print R31Transport64.nineReduce
#print axioms R31Transport64.nineReduce
#check @R31Transport64.observedNine
#print R31Transport64.observedNine
#print axioms R31Transport64.observedNine
set_option pp.explicit false
set_option pp.universes false
open Lean in
run_cmd do
  let env ← getEnv
  let bases : Array Name := #[`SkolemPositivity,`Persistence,`Frozen,`EVDefinitions,`EVInterface,`R31Effective,`R31Expand56,`R31Plane56,`R31Bounds56,`R31Graph57,`R31Producer57,`R31Relations57,`R31Places57,`R31Gaps57,`R31Finite57,`R31Pullback57,`R31Successors57,`R31Walk57,`R31Roots57,`R31Disc57,`R31Query57,`R31Target57,`R31Recipes58,`R31Realize58,`R31Atlas59,`R31Model59,`R31Packet59,`R31Resolve60,`R31Proj60,`R31Lines60,`R31Application60,`R31Differentials61,`R31Dim62,`R31Finsect62,`R31Construct62,`R31CornerJoin63,`R31Corner63,`R31Pivots63,`R31Glue63,`R31T64Freeze,`R31Transport64]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut bad : Array (Name × Name) := #[]
  let mut ax : NameSet := {}
  let mut total := 0
  for (n,_) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless bases.contains m do continue
    counts := counts.insert m (counts.getD m 0 + 1)
    total := total + 1
    let used ← collectAxioms n
    for a in used do
      ax := ax.insert a
      if !allowed.contains a then bad := bad.push (n,a)
    if m == `R31Transport64 || m == `R31T64Freeze then
      IO.println s!"DECL {m} {n} AXIOMS {used}"
  for m in bases do
    IO.println s!"MODULE {m} COUNT {counts.getD m 0}"
  IO.println s!"TOTAL {total} ALLOWED_AXIOMS {allowed} OBSERVED {ax.toArray} BAD_AXIOMS {bad}"
  for pair in bad do
    unless pair.1 == `SkolemPositivity.statement && pair.2 == `sorryAx do
      throwError "forbidden transitive dependency"
  let roots : Array Name := #[`R31Transport64.rebaseEq,`R31Transport64.frame,`R31Transport64.expansion,`R31Transport64.nonsing,`R31Transport64.select,`R31Transport64.prepareAt,`R31Transport64.sections,`R31Transport64.inverseTag,`R31Transport64.transport,`R31Transport64.forced,`R31Transport64.fromTwelve,`R31Transport64.wide,`R31Transport64.observedWide,`R31Transport64.consume,`R31Transport64.application,`R31Transport64.controls,`R31Transport64.LinearAr.sameIdeal,`R31Transport64.LinearAr.triangular,`R31Transport64.LinearAr.canonical,`R31Transport64.LinearAr.atPrime,`R31Transport64.LinearAr.open4,`R31Transport64.LinearAr.deliver,`R31Transport64.LinearAr.observedExact,`R31Transport64.modified,`R31Transport64.i11unit,`R31Transport64.i11miss,`R31Transport64.plane,`R31Transport64.guarded,`R31Transport64.suffice,`R31Transport64.nineReduce,`R31Transport64.observedNine]
  for n in roots do
    let used ← collectAxioms n
    unless used.all (fun a => allowed.contains a) do throwError "headline failed"
    IO.println s!"ROOT {n} AXIOMS {used} BAD_AXIOMS []"
