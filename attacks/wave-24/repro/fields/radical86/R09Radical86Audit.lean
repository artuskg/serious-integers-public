import R09Radical86Apply

open Lean Elab Command
universe u v
namespace Radical86
namespace Audit

theorem checked : Contract.{u,v} := solve.{u,v}

theorem rebuilt (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (R : Form V) : Laws.{u,v} R where
  symmetric := swap R
  alternating := diag R
  evenRank := parity R
  rankNull := nullity R
  leDim := rankBound R
  eval := evaluate R
  inclusion := included R
  comparison := fun w => ⟨kernelEquiv R w,kernelEquiv_mk R w⟩
  criterion := balanced R
  vanishes := downZero R
  lineSize := priceLine
  large := largePrice R
  small := smallPrice R
  count := largeCount R
  odd := oddLarge R
  allLarge := allIff R
  summed := Applied.consume R

theorem specializations :
    total (kernels Controls.cross) = 3 ∧ total (kernels Controls.dot) = 6 ∧
    total (kernels Controls.extCross) = 16 :=
  ⟨Applied.plane,Applied.symmetricPlane,Applied.cube⟩

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut seen : NameSet := {}
  for owner in #[`R09Radical86Freeze,`R09Radical86,`R09Radical86Apply] do
    let some i := modules.idxOf? owner | throwError "missing {owner}"
    let data := env.header.moduleData[i]!
    if data.constants.isEmpty then throwError "empty owner {owner}"
    for ci in data.constants do
      if seen.contains ci.name then throwError "duplicate {ci.name}"
      seen := seen.insert ci.name
      let some j := env.getModuleIdxFor? ci.name | throwError "unresolved {ci.name}"
      if j.toNat != i || ci.isUnsafe then throwError "owner or safety {ci.name}"
      let ax ← Lean.collectAxioms ci.name
      for a in ax do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected {a} via {ci.name}"
    logInfo m!"{owner} declarations {data.constants.size}"
  let cs ← getConstInfo ``solve
  let ct := mkConst ``Contract (cs.levelParams.map Level.param)
  unless cs.type == ct do throwError "solve target differs from Contract"
  let cp ← getConstInfo ``priceSum
  let ca ← getConstInfo ``Applied.consume
  let cf ← getConstInfo ``Controls.supplied
  let cn ← getConstInfo ``Applied.suppliedPlane
  let .forallE _ arg rest _ := cf.type | throwError "no result argument"
  unless arg.isConstOf ``Contract && !rest.hasLooseBVars do throwError "invalid specialization"
  liftTermElabM do
    unless ← Meta.isDefEq cp.type ca.type do throwError "sum type changed"
    unless ← Meta.isDefEq rest cn.type do throwError "supplied family type changed"
  logInfo "exact Contract, sum and supplied types checked"
end Audit
end Radical86

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.explicit true
set_option pp.maxSteps 4000000
set_option maxRecDepth 8192
#check @Radical86.k
#print Radical86.k
#print axioms Radical86.k
#check @Radical86.Form
#print Radical86.Form
#print axioms Radical86.Form
#check @Radical86.Mark
#print Radical86.Mark
#print axioms Radical86.Mark
#check @Radical86.A
#print Radical86.A
#print axioms Radical86.A
#check @Radical86.rad
#print Radical86.rad
#print axioms Radical86.rad
#check @Radical86.s
#print Radical86.s
#print axioms Radical86.s
#check @Radical86.Symmetric
#print Radical86.Symmetric
#print axioms Radical86.Symmetric
#check @Radical86.line
#print Radical86.line
#print axioms Radical86.line
#check @Radical86.Q
#print Radical86.Q
#print axioms Radical86.Q
#check @Radical86.col
#print Radical86.col
#print axioms Radical86.col
#check @Radical86.upstairs
#print Radical86.upstairs
#print axioms Radical86.upstairs
#check @Radical86.inside
#print Radical86.inside
#print axioms Radical86.inside
#check @Radical86.down
#print Radical86.down
#print axioms Radical86.down
#check @Radical86.K
#print Radical86.K
#print axioms Radical86.K
#check @Radical86.Large
#print Radical86.Large
#print axioms Radical86.Large
#check @Radical86.L
#print Radical86.L
#print axioms Radical86.L
#check @Radical86.d
#print Radical86.d
#print axioms Radical86.d
#check @Radical86.h
#print Radical86.h
#print axioms Radical86.h
#check @Radical86.marks
#print Radical86.marks
#print axioms Radical86.marks
#check @Radical86.total
#print Radical86.total
#print axioms Radical86.total
#check @Radical86.kernels
#print Radical86.kernels
#print axioms Radical86.kernels
#check @Radical86.Laws
#print Radical86.Laws
#print axioms Radical86.Laws
#check @Radical86.Laws.symmetric
#print Radical86.Laws.symmetric
#print axioms Radical86.Laws.symmetric
#check @Radical86.Laws.alternating
#print Radical86.Laws.alternating
#print axioms Radical86.Laws.alternating
#check @Radical86.Laws.evenRank
#print Radical86.Laws.evenRank
#print axioms Radical86.Laws.evenRank
#check @Radical86.Laws.rankNull
#print Radical86.Laws.rankNull
#print axioms Radical86.Laws.rankNull
#check @Radical86.Laws.leDim
#print Radical86.Laws.leDim
#print axioms Radical86.Laws.leDim
#check @Radical86.Laws.eval
#print Radical86.Laws.eval
#print axioms Radical86.Laws.eval
#check @Radical86.Laws.inclusion
#print Radical86.Laws.inclusion
#print axioms Radical86.Laws.inclusion
#check @Radical86.Laws.comparison
#print Radical86.Laws.comparison
#print axioms Radical86.Laws.comparison
#check @Radical86.Laws.criterion
#print Radical86.Laws.criterion
#print axioms Radical86.Laws.criterion
#check @Radical86.Laws.vanishes
#print Radical86.Laws.vanishes
#print axioms Radical86.Laws.vanishes
#check @Radical86.Laws.lineSize
#print Radical86.Laws.lineSize
#print axioms Radical86.Laws.lineSize
#check @Radical86.Laws.large
#print Radical86.Laws.large
#print axioms Radical86.Laws.large
#check @Radical86.Laws.small
#print Radical86.Laws.small
#print axioms Radical86.Laws.small
#check @Radical86.Laws.count
#print Radical86.Laws.count
#print axioms Radical86.Laws.count
#check @Radical86.Laws.odd
#print Radical86.Laws.odd
#print axioms Radical86.Laws.odd
#check @Radical86.Laws.allLarge
#print Radical86.Laws.allLarge
#print axioms Radical86.Laws.allLarge
#check @Radical86.Laws.summed
#print Radical86.Laws.summed
#print axioms Radical86.Laws.summed
#check @Radical86.Contract
#print Radical86.Contract
#print axioms Radical86.Contract
#check @Radical86.Controls.P
#print Radical86.Controls.P
#print axioms Radical86.Controls.P
#check @Radical86.Controls.T
#print Radical86.Controls.T
#print axioms Radical86.Controls.T
#check @Radical86.Controls.Z
#print Radical86.Controls.Z
#print axioms Radical86.Controls.Z
#check @Radical86.Controls.cross
#print Radical86.Controls.cross
#print axioms Radical86.Controls.cross
#check @Radical86.Controls.dot
#print Radical86.Controls.dot
#print axioms Radical86.Controls.dot
#check @Radical86.Controls.extCross
#print Radical86.Controls.extCross
#print axioms Radical86.Controls.extCross
#check @Radical86.Controls.last
#print Radical86.Controls.last
#print axioms Radical86.Controls.last
#check @Radical86.Controls.lastMark
#print Radical86.Controls.lastMark
#print axioms Radical86.Controls.lastMark
#check @Radical86.Controls.chart
#print Radical86.Controls.chart
#print axioms Radical86.Controls.chart
#check @Radical86.Controls.full
#print Radical86.Controls.full
#print axioms Radical86.Controls.full
#check @Radical86.Controls.zeroDim
#print Radical86.Controls.zeroDim
#print axioms Radical86.Controls.zeroDim
#check @Radical86.Controls.oneDim
#print Radical86.Controls.oneDim
#print axioms Radical86.Controls.oneDim
#check @Radical86.Controls.zeroExcluded
#print Radical86.Controls.zeroExcluded
#print axioms Radical86.Controls.zeroExcluded
#check @Radical86.Controls.planeEach
#print Radical86.Controls.planeEach
#print axioms Radical86.Controls.planeEach
#check @Radical86.Controls.transverse
#print Radical86.Controls.transverse
#print axioms Radical86.Controls.transverse
#check @Radical86.Controls.dotEach
#print Radical86.Controls.dotEach
#print axioms Radical86.Controls.dotEach
#check @Radical86.Controls.planeSum
#print Radical86.Controls.planeSum
#print axioms Radical86.Controls.planeSum
#check @Radical86.Controls.dotSum
#print Radical86.Controls.dotSum
#print axioms Radical86.Controls.dotSum
#check @Radical86.Controls.distinctFails
#print Radical86.Controls.distinctFails
#print axioms Radical86.Controls.distinctFails
#check @Radical86.Controls.rawFails
#print Radical86.Controls.rawFails
#print axioms Radical86.Controls.rawFails
#check @Radical86.Controls.cubeRad
#print Radical86.Controls.cubeRad
#print axioms Radical86.Controls.cubeRad
#check @Radical86.Controls.axis
#print Radical86.Controls.axis
#print axioms Radical86.Controls.axis
#check @Radical86.Controls.slice
#print Radical86.Controls.slice
#print axioms Radical86.Controls.slice
#check @Radical86.Controls.cubeEach
#print Radical86.Controls.cubeEach
#print axioms Radical86.Controls.cubeEach
#check @Radical86.Controls.cubeSum
#print Radical86.Controls.cubeSum
#print axioms Radical86.Controls.cubeSum
#check @Radical86.Controls.planeLarge
#print Radical86.Controls.planeLarge
#print axioms Radical86.Controls.planeLarge
#check @Radical86.Controls.modelDimensions
#print Radical86.Controls.modelDimensions
#print axioms Radical86.Controls.modelDimensions
#check @Radical86.Controls.supplied
#print Radical86.Controls.supplied
#print axioms Radical86.Controls.supplied
#check @Radical86.swap
#print Radical86.swap
#print axioms Radical86.swap
#check @Radical86.diag
#print Radical86.diag
#print axioms Radical86.diag
#check @Radical86.evaluate
#print Radical86.evaluate
#print axioms Radical86.evaluate
#check @Radical86.included
#print Radical86.included
#print axioms Radical86.included
#check @Radical86.columnZero
#print Radical86.columnZero
#print axioms Radical86.columnZero
#check @Radical86.balanced
#print Radical86.balanced
#print axioms Radical86.balanced
#check @Radical86.downZero
#print Radical86.downZero
#print axioms Radical86.downZero
#check @Radical86.allIff
#print Radical86.allIff
#print axioms Radical86.allIff
#check @Radical86.projectKernel
#print Radical86.projectKernel
#print axioms Radical86.projectKernel
#check @Radical86.projectKer
#print Radical86.projectKer
#print axioms Radical86.projectKer
#check @Radical86.compareMap
#print Radical86.compareMap
#print axioms Radical86.compareMap
#check @Radical86.compareBijective
#print Radical86.compareBijective
#print axioms Radical86.compareBijective
#check @Radical86.kernelEquiv
#print Radical86.kernelEquiv
#print axioms Radical86.kernelEquiv
#check @Radical86.kernelEquiv_mk
#print Radical86.kernelEquiv_mk
#print axioms Radical86.kernelEquiv_mk
#check @Radical86.hyper
#print Radical86.hyper
#print axioms Radical86.hyper
#check @Radical86.cut
#print Radical86.cut
#print axioms Radical86.cut
#check @Radical86.cutRad
#print Radical86.cutRad
#print axioms Radical86.cutRad
#check @Radical86.nullity
#print Radical86.nullity
#print axioms Radical86.nullity
#check @Radical86.rankBound
#print Radical86.rankBound
#print axioms Radical86.rankBound
#check @Radical86.cutLoss
#print Radical86.cutLoss
#print axioms Radical86.cutLoss
#check @Radical86.parityAt
#print Radical86.parityAt
#print axioms Radical86.parityAt
#check @Radical86.parity
#print Radical86.parity
#print axioms Radical86.parity
#check @Radical86.bits
#print Radical86.bits
#print axioms Radical86.bits
#check @Radical86.priceLine
#print Radical86.priceLine
#print axioms Radical86.priceLine
#check @Radical86.quotientDim
#print Radical86.quotientDim
#print axioms Radical86.quotientDim
#check @Radical86.largePrice
#print Radical86.largePrice
#print axioms Radical86.largePrice
#check @Radical86.smallPrice
#print Radical86.smallPrice
#print axioms Radical86.smallPrice
#check @Radical86.numMarks
#print Radical86.numMarks
#print axioms Radical86.numMarks
#check @Radical86.largeEquiv
#print Radical86.largeEquiv
#print axioms Radical86.largeEquiv
#check @Radical86.largeCount
#print Radical86.largeCount
#print axioms Radical86.largeCount
#check @Radical86.oddLarge
#print Radical86.oddLarge
#print axioms Radical86.oddLarge
#check @Radical86.marksCard
#print Radical86.marksCard
#print axioms Radical86.marksCard
#check @Radical86.priceSum
#print Radical86.priceSum
#print axioms Radical86.priceSum
#check @Radical86.solve
#print Radical86.solve
#print axioms Radical86.solve
#check @Radical86.Applied.consume
#print Radical86.Applied.consume
#print axioms Radical86.Applied.consume
#check @Radical86.Applied.byRank
#print Radical86.Applied.byRank
#print axioms Radical86.Applied.byRank
#check @Radical86.Applied.identityFamily
#print Radical86.Applied.identityFamily
#print axioms Radical86.Applied.identityFamily
#check @Radical86.Applied.suppliedPlane
#print Radical86.Applied.suppliedPlane
#print axioms Radical86.Applied.suppliedPlane
#check @Radical86.Applied.plane
#print Radical86.Applied.plane
#print axioms Radical86.Applied.plane
#check @Radical86.Applied.symmetricPlane
#print Radical86.Applied.symmetricPlane
#print axioms Radical86.Applied.symmetricPlane
#check @Radical86.Applied.cubeCount
#print Radical86.Applied.cubeCount
#print axioms Radical86.Applied.cubeCount
#check @Radical86.Applied.cube
#print Radical86.Applied.cube
#print axioms Radical86.Applied.cube
#check @Radical86.Applied.emptyEquality
#print Radical86.Applied.emptyEquality
#print axioms Radical86.Applied.emptyEquality
#check @Radical86.Audit.checked
#print Radical86.Audit.checked
#print axioms Radical86.Audit.checked
#check @Radical86.Audit.rebuilt
#print Radical86.Audit.rebuilt
#print axioms Radical86.Audit.rebuilt
#check @Radical86.Audit.specializations
#print Radical86.Audit.specializations
#print axioms Radical86.Audit.specializations
