import R09Lattice74Freeze
import R09Lattice74
import R09Lattice74Apply

namespace R09

theorem auditSeal : FullTarget ∧ Bridge ∧ Target ∧ Conclusion ∧ Final ∧
    Result stdL grid stdB nine trial ∧ PlaneCosts stdL grid stdB nine trial := by
  exact ⟨fullTransfer,bridge,byMinima,applyByMinima,application,cubeResult⟩

end R09

set_option pp.universes true
set_option pp.proofs true
set_option pp.explicit true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check (R09.consumer : R09.Target → R09.Conclusion)
#check (R09.fullTransfer : R09.FullTarget)
#check (R09.bridge : R09.Bridge)
#check (R09.application : R09.Final)
#check R09.applyFull
#check R09.auditSeal
#print R09.FullTarget
#print R09.Final
#print R09.auditSeal
#print axioms R09.auditSeal

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let expected : List (Name × List Name) := [
    (`R09Lattice74Freeze, [`R09.liftZ, `R09.u, `R09.unitVec, `R09.Δ, `R09.Body, `R09.Points, `R09.Full, `R09.Frame, `R09.axes, `R09.Gauge, `R09.Ordered, `R09.Minima, `R09.weight, `R09.cut, `R09.BasisBound, `R09.VolumeBound, `R09.Estimates, `R09.side, `R09.box, `R09.orderedBox, `R09.dot, `R09.primitive, `R09.sectionSize, `R09.form, `R09.plane, `R09.planeSize, `R09.PlaneLaw, `R09.Transfer, `R09.inner, `R09.Bridge, `R09.Target, `R09.GeometricInput, `R09.FullTarget, `R09.dStar, `R09.NormalCover, `R09.Incidence, `R09.cost, `R09.Result, `R09.Conclusion, `R09.sqrtScale, `R09.costSq, `R09.costTransfer, `R09.transferCover, `R09.consumer, `R09.completeConsumer, `R09.pullback, `R09.planeLaw, `R09.primitivePlane, `R09.stdL, `R09.stdB, `R09.cube, `R09.grid, `R09.unitApply, `R09.cubeBody, `R09.cubePoints, `R09.gridUnit, `R09.fullGrid, `R09.noShort, `R09.endpoint, `R09.detCube, `R09.legal, `R09.thin, `R09.flatGrid, `R09.thinBody, `R09.rankTwo, `R09.fractional, `R09.permutation, `R09.translated]),
    (`R09Lattice74, [`R09.memSide, `R09.memBox, `R09.sideBound, `R09.boxCount, `R09.weightMono, `R09.boxLower, `R09.reverseCount, `R09.sectionCount, `R09.makeTransfer, `R09.lin3, `R09.mapLin, `R09.linStd, `R09.recon, `R09.posAxes, `R09.innerPositive, `R09.innerIn, `R09.replace, `R09.cramer, `R09.lpos, `R09.cutOrder, `R09.outerDet, `R09.volumeRatio, `R09.bridge, `R09.byMinima, `R09.coords, `R09.solve, `R09.tri, `R09.MaximalTriple, `R09.maximal, `R09.dp, `R09.sq, `R09.tax, `R09.rows, `R09.energy, `R09.widths, `R09.invAgree, `R09.rowEval, `R09.rowPos, `R09.energyNat, `R09.MinimalRows, `R09.minimumRows, `R09.permFrame, `R09.sortedMinimum, `R09.pivot, `R09.pivotEquiv, `R09.pivotFrame, `R09.Reduced, `R09.reduced, `R09.dpSymm, `R09.pairCut, `R09.tripleCut, `R09.gramIdentity, `R09.crossBound, `R09.gramArithmetic, `R09.gram, `R09.cp, `R09.cof, `R09.cofactor, `R09.taxNN, `R09.taxBound, `R09.cpBound, `R09.minorBound, `R09.allMinors, `R09.taxTri, `R09.taxScale, `R09.back, `R09.dpLinear, `R09.inverseRows, `R09.backSmall, `R09.bodyConvex, `R09.dpBound, `R09.outerDirect, `R09.small, `R09.innerDirect, `R09.widthCount, `R09.simultaneous, `R09.fullTransfer]),
    (`R09Lattice74Apply, [`R09.applyByMinima, `R09.applyFull, `R09.basisInverse, `R09.basisLaw, `R09.finitePoints, `R09.realCount, `R09.planes, `R09.PlaneCosts, `R09.chargeImage, `R09.deduplicate, `R09.atFixedBasis, `R09.Final, `R09.application, `R09.nine, `R09.pairs, `R09.trial, `R09.trialSize, `R09.trialMem, `R09.quotientSide, `R09.trialCovers, `R09.divisorGuard, `R09.trialCover, `R09.cubeResult, `R09.costPower, `R09.fullFromIndependent, `R09.fromBody])]
  let required : List Name := [`R09Lattice74Freeze, `R09Lattice74, `R09Lattice74Apply]
  let allowed : List Name := [`propext,`Classical.choice,`Quot.sound]
  IO.println s!"ALLOWED_AXIOMS={allowed}"
  let mut seen : List Name := []
  let mut owners : List Name := []
  let mut count := 0
  let mut bad := 0
  let mut roots : Array Name := #[]
  for (m, headlines) in expected do
    if seen.contains m then throwError s!"DUPLICATE_MODULE {m}"
    seen := m :: seen
    let some idx := env.getModuleIdx? m | throwError s!"MISSING_MODULE {m}"
    if headlines.isEmpty then throwError s!"EMPTY_HEADLINES {m}"
    for n in headlines do
      if owners.contains n then throwError s!"DUPLICATE_HEADLINE {n}"
      owners := n :: owners
      let some mid := env.getModuleIdxFor? n | throwError s!"MISSING_OWNER {n}"
      unless mid == idx do throwError s!"WRONG_OWNER {n} {m}"
    let mut k := 0
    let mut found : List Name := []
    for (n, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx then
        k := k+1
        roots := roots.push n
        if headlines.contains n then found := n :: found
        let axs ← Lean.collectAxioms n
        IO.println s!"BASE {m} {n} AXIOMS {axs}"
        for ax in axs do
          unless allowed.contains ax do
            bad := bad+1
            IO.println s!"BAD {n} {ax}"
    if k == 0 || found.length != headlines.length then throwError s!"MISSING_DECLS {m}"
    IO.println s!"MODULE {m} INDEX {idx} DECLS {k} HEADLINES {found.length}/{headlines.length}"
    count := count + k
  for m in required do
    unless seen.contains m do throwError s!"OMITTED_MODULE {m}"
  unless seen.length == required.length do throwError "BAD_MODULE_COUNT"
  let mut deps : Std.HashSet Name := {}
  let mut work := roots
  let mut axioms : List Name := []
  while let some n := work.back? do
    work := work.pop
    unless deps.contains n do
      deps := deps.insert n
      let some ci := env.find? n | throwError s!"MISSING_DEP {n}"
      if let .axiomInfo _ := ci then
        axioms := n :: axioms
        unless allowed.contains n do throwError s!"UNEXPECTED_AXIOMS {n}"
      let ds := ci.getUsedConstantsAsSet.toList
      IO.println s!"DEP {n} {ds}"
      for child in ds do
        unless deps.contains child do work := work.push child
  IO.println s!"CLOSURE={deps.size} AXIOM_LEAVES={axioms}"
  IO.println s!"CORE=0/0 NEW={seen.length}/{required.length} CHECKED={count} BAD_AXIOMS={bad}"
  if bad != 0 then throwError "UNEXPECTED_AXIOMS"
