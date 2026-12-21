import R09Lift89Apply

namespace R09
universe u v

theorem auditExact : Goal.{u,v} := applied
theorem auditConsumer {G : Type u} [AddCommGroup G]
    {S : Type v} [AddCommGroup S] [Module K S] [Finite G] [Finite S]
    (π : S →ₗ[K] T G) (i : X G →ₗ[K] S) (b : X G) :
    (Nonempty (Lift b) → ∀ s, L π b s = 0) ∧
    (Function.Surjective π → (∀ s, L π b s = 0) → Nonempty (Lift b)) ∧
    (Q π i b = 1 → ¬ Nonempty (Lift b)) := appliedConsumer π i b

end R09

open Lean in
run_cmd do
  for name in [``R09.result, ``R09.applied, ``R09.auditExact] do
    let ci ← getConstInfo name
    let goal := mkConst ``R09.Goal (ci.levelParams.map Level.param)
    unless ci.levelParams.length == 2 && ci.type == goal do
      throwError "incorrect frozen type {name}"
    IO.println s!"EXACT\t{name}\tR09.Goal"
  let contract ← getConstInfo ``R09.consume
  let use ← getConstInfo ``R09.auditConsumer
  let mut a := contract.type
  let mut b := use.type
  for _ in [:5] do
    unless a.isForall && b.isForall && a.binderInfo == b.binderInfo &&
        a.bindingDomain! == b.bindingDomain! do throwError "domain mismatch"
    a := a.bindingBody!
    b := b.bindingBody!
  unless a.isForall && a.bindingDomain! == mkConst ``R09.Goal
      (contract.levelParams.map Level.param) do throwError "missing Goal argument"
  unless a.bindingBody!.instantiate1 (mkConst ``R09.result
      (contract.levelParams.map Level.param)) == b do throwError "consumer mismatch"
  IO.println "EXACT\tR09.auditConsumer\tR09.consume specialized to R09.result"

#check @R09.auditExact
#print R09.auditExact
#print axioms R09.auditExact
#check @R09.auditConsumer
#print R09.auditConsumer
#print axioms R09.auditConsumer
set_option pp.proofs true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @R09.K
#print R09.K
#print axioms R09.K
#check @R09.W
#print R09.W
#print axioms R09.W
#check @R09.red
#print R09.red
#print axioms R09.red
#check @R09.dbl
#print R09.dbl
#print axioms R09.dbl
#check @R09.X
#print R09.X
#print axioms R09.X
#check @R09.twice
#print R09.twice
#print axioms R09.twice
#check @R09.T
#print R09.T
#print axioms R09.T
#check @R09.doubles
#print R09.doubles
#print axioms R09.doubles
#check @R09.binaryT
#print R09.binaryT
#print axioms R09.binaryT
#check @R09.Lift
#print R09.Lift
#print axioms R09.Lift
#check @R09.vanishes
#print R09.vanishes
#print axioms R09.vanishes
#check @R09.kernels
#print R09.kernels
#print axioms R09.kernels
#check @R09.liftable
#print R09.liftable
#print axioms R09.liftable
#check @R09.L
#print R09.L
#print axioms R09.L
#check @R09.Q
#print R09.Q
#print axioms R09.Q
#check @R09.A
#print R09.A
#print axioms R09.A
#check @R09.rad
#print R09.rad
#print axioms R09.rad
#check @R09.GroupLaw
#print R09.GroupLaw
#print axioms R09.GroupLaw
#check @R09.GroupLaw.criterion
#print R09.GroupLaw.criterion
#print axioms R09.GroupLaw.criterion
#check @R09.GroupLaw.stable
#print R09.GroupLaw.stable
#print axioms R09.GroupLaw.stable
#check @R09.GroupLaw.actionZero
#print R09.GroupLaw.actionZero
#print axioms R09.GroupLaw.actionZero
#check @R09.GroupLaw.actionAdd
#print R09.GroupLaw.actionAdd
#print axioms R09.GroupLaw.actionAdd
#check @R09.GroupLaw.regular
#print R09.GroupLaw.regular
#print axioms R09.GroupLaw.regular
#check @R09.GroupLaw.onto
#print R09.GroupLaw.onto
#print axioms R09.GroupLaw.onto
#check @R09.GroupLaw.zeroNotOnto
#print R09.GroupLaw.zeroNotOnto
#print axioms R09.GroupLaw.zeroNotOnto
#check @R09.GroupLaw.sameKernel
#print R09.GroupLaw.sameKernel
#print axioms R09.GroupLaw.sameKernel
#check @R09.GroupLaw.pairCount
#print R09.GroupLaw.pairCount
#print axioms R09.GroupLaw.pairCount
#check @R09.GroupLaw.obstructed
#print R09.GroupLaw.obstructed
#print axioms R09.GroupLaw.obstructed
#check @R09.GroupLaw.total
#print R09.GroupLaw.total
#print axioms R09.GroupLaw.total
#check @R09.SpaceLaw
#print R09.SpaceLaw
#print axioms R09.SpaceLaw
#check @R09.SpaceLaw.forward
#print R09.SpaceLaw.forward
#print axioms R09.SpaceLaw.forward
#check @R09.SpaceLaw.reverse
#print R09.SpaceLaw.reverse
#print axioms R09.SpaceLaw.reverse
#check @R09.SpaceLaw.full
#print R09.SpaceLaw.full
#print axioms R09.SpaceLaw.full
#check @R09.SpaceLaw.radicalZero
#print R09.SpaceLaw.radicalZero
#print axioms R09.SpaceLaw.radicalZero
#check @R09.SpaceLaw.radicalAdd
#print R09.SpaceLaw.radicalAdd
#print axioms R09.SpaceLaw.radicalAdd
#check @R09.SpaceLaw.character
#print R09.SpaceLaw.character
#print axioms R09.SpaceLaw.character
#check @R09.SpaceLaw.detects
#print R09.SpaceLaw.detects
#print axioms R09.SpaceLaw.detects
#check @R09.Goal
#print R09.Goal
#print axioms R09.Goal
#check @R09.consume
#print R09.consume
#print axioms R09.consume
#check @R09.Control.Plane
#print R09.Control.Plane
#print axioms R09.Control.Plane
#check @R09.Control.bit
#print R09.Control.bit
#print axioms R09.Control.bit
#check @R09.Control.piTwo
#print R09.Control.piTwo
#print axioms R09.Control.piTwo
#check @R09.Control.piFour
#print R09.Control.piFour
#print axioms R09.Control.piFour
#check @R09.Control.mark
#print R09.Control.mark
#print axioms R09.Control.mark
#check @R09.Control.diag
#print R09.Control.diag
#print axioms R09.Control.diag
#check @R09.Control.bits
#print R09.Control.bits
#print axioms R09.Control.bits
#check @R09.Control.coordinates
#print R09.Control.coordinates
#print axioms R09.Control.coordinates
#check @R09.Control.surjTwo
#print R09.Control.surjTwo
#print axioms R09.Control.surjTwo
#check @R09.Control.surjFour
#print R09.Control.surjFour
#print axioms R09.Control.surjFour
#check @R09.Control.twoPolar
#print R09.Control.twoPolar
#print axioms R09.Control.twoPolar
#check @R09.Control.fourPolar
#print R09.Control.fourPolar
#print axioms R09.Control.fourPolar
#check @R09.Control.noTwo
#print R09.Control.noTwo
#print axioms R09.Control.noTwo
#check @R09.Control.idFour
#print R09.Control.idFour
#print axioms R09.Control.idFour
#check @R09.Control.yesFour
#print R09.Control.yesFour
#print axioms R09.Control.yesFour
#check @R09.Control.falsePositive
#print R09.Control.falsePositive
#print axioms R09.Control.falsePositive
#check @R09.Control.positiveRadical
#print R09.Control.positiveRadical
#print axioms R09.Control.positiveRadical
#check @R09.Control.Product
#print R09.Control.Product
#print axioms R09.Control.Product
#check @R09.Control.first
#print R09.Control.first
#print axioms R09.Control.first
#check @R09.Control.second
#print R09.Control.second
#print axioms R09.Control.second
#check @R09.Control.proj
#print R09.Control.proj
#print axioms R09.Control.proj
#check @R09.Control.twist
#print R09.Control.twist
#print axioms R09.Control.twist
#check @R09.Control.secondFails
#print R09.Control.secondFails
#print axioms R09.Control.secondFails
#check @R09.Control.productKernels
#print R09.Control.productKernels
#print axioms R09.Control.productKernels
#check @R09.Control.Trivial
#print R09.Control.Trivial
#print axioms R09.Control.Trivial
#check @R09.Control.only
#print R09.Control.only
#print axioms R09.Control.only
#check @R09.Control.boundary
#print R09.Control.boundary
#print axioms R09.Control.boundary
#check @R09.twice_eval
#print R09.twice_eval
#print axioms R09.twice_eval
#check @R09.binary
#print R09.binary
#print axioms R09.binary
#check @R09.parity
#print R09.parity
#print axioms R09.parity
#check @R09.reduce
#print R09.reduce
#print axioms R09.reduce
#check @R09.necessary
#print R09.necessary
#print axioms R09.necessary
#check @R09.cyclic_ext
#print R09.cyclic_ext
#print axioms R09.cyclic_ext
#check @R09.cyclic
#print R09.cyclic
#print axioms R09.cyclic
#check @R09.criterion
#print R09.criterion
#print axioms R09.criterion
#check @R09.stable
#print R09.stable
#print axioms R09.stable
#check @R09.shift
#print R09.shift
#print axioms R09.shift
#check @R09.dbl_inj
#print R09.dbl_inj
#print axioms R09.dbl_inj
#check @R09.regular
#print R09.regular
#print axioms R09.regular
#check @R09.has_one
#print R09.has_one
#print axioms R09.has_one
#check @R09.onto
#print R09.onto
#print axioms R09.onto
#check @R09.zeroNotOnto
#print R09.zeroNotOnto
#print axioms R09.zeroNotOnto
#check @R09.binary_factor
#print R09.binary_factor
#print axioms R09.binary_factor
#check @R09.sameKernel
#print R09.sameKernel
#print axioms R09.sameKernel
#check @R09.color
#print R09.color
#print axioms R09.color
#check @R09.paired
#print R09.paired
#print axioms R09.paired
#check @R09.pairCount
#print R09.pairCount
#print axioms R09.pairCount
#check @R09.obstructed
#print R09.obstructed
#print axioms R09.obstructed
#check @R09.characterCount
#print R09.characterCount
#print axioms R09.characterCount
#check @R09.intersection
#print R09.intersection
#print axioms R09.intersection
#check @R09.total
#print R09.total
#print axioms R09.total
#check @R09.groupLaw
#print R09.groupLaw
#print axioms R09.groupLaw
#check @R09.forward
#print R09.forward
#print axioms R09.forward
#check @R09.reverse
#print R09.reverse
#print axioms R09.reverse
#check @R09.translation
#print R09.translation
#print axioms R09.translation
#check @R09.spaceLaw
#print R09.spaceLaw
#print axioms R09.spaceLaw
#check @R09.result
#print R09.result
#print axioms R09.result
#check @R09.applied
#print R09.applied
#print axioms R09.applied
#check @R09.appliedGroup
#print R09.appliedGroup
#print axioms R09.appliedGroup
#check @R09.appliedSpace
#print R09.appliedSpace
#print axioms R09.appliedSpace
#check @R09.appliedConsumer
#print R09.appliedConsumer
#print axioms R09.appliedConsumer
#check @R09.appliedTwo
#print R09.appliedTwo
#print axioms R09.appliedTwo
#check @R09.appliedFour
#print R09.appliedFour
#print axioms R09.appliedFour
#check @R09.appliedDiag
#print R09.appliedDiag
#print axioms R09.appliedDiag
#check @R09.appliedProduct
#print R09.appliedProduct
#print axioms R09.appliedProduct
#check @R09.appliedBoundary
#print R09.appliedBoundary
#print axioms R09.appliedBoundary

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let owners : Array Name := #[`R09Lift89Freeze, `R09Lift89, `R09Lift89Apply]
  let mut roots : NameSet := {}
  let mut todo : Array Name := #[]
  for owner in owners do
    let some idx := env.getModuleIdx? owner | throwError "missing dependency {owner}"
    let md := env.header.moduleData[idx]!
    if md.constants.isEmpty then throwError "empty owner {owner}"
    for ci in md.constants do
      let n := ci.name
      if roots.contains n then throwError "duplicate owner of {n}"
      unless env.getModuleIdxFor? n == some idx do throwError "owner mismatch {n}"
      roots := roots.insert n
      todo := todo.push n
      let axs ← collectAxioms n
      IO.println s!"ROOT\t{owner}\t{n}\t{axs}"
      for a in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "forbidden transitive axiom {a} in {n}"
    for n in md.extraConstNames do
      IO.println s!"CODEGEN\t{owner}\t{n}"
  for imp in env.header.modules, md in env.header.moduleData do
    let file ← findOLean imp.module
    let children := md.imports.map (·.module)
    IO.println s!"MOD\t{imp.module}\t{file}\t{children}"
    unless owners.contains imp.module do
      for n in md.constNames do
        if roots.contains n then throwError "shadowed {n} in {imp.module}"
  let mut seen : NameSet := {}
  let mut pos := 0
  while pos < todo.size do
    let n := todo[pos]!
    pos := pos + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "unresolved constant {n}"
    let some idx := env.getModuleIdxFor? n | throwError "no owner {n}"
    let owner := env.header.modules[idx]!.module
    if ci.isUnsafe then throwError "unsafe dependency {n}"
    let kind := match ci with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "def"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .ctorInfo _ => "ctor"
      | .inductInfo _ => "inductive"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quot"
    if kind == "axiom" && !([`propext, `Classical.choice, `Quot.sound].contains n) then
      throwError "forbidden primitive {n}"
    let ty := ci.type.getUsedConstants
    let val := ((ci.value? true).map (·.getUsedConstants)).getD #[]
    let deps := ci.getUsedConstantsAsSet.toList
    IO.println s!"DECL\t{n}\t{owner}\t{kind}\t{ty}\t{val}\t{deps}"
    for d in deps do
      unless seen.contains d do todo := todo.push d
  IO.println s!"CLOSED\t{pos}\t{env.header.modules.size}"
