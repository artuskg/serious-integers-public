import R09Incidence81Apply

namespace R09Incidence81

theorem settlement : R09.Incidence ∧ Strong ∧ ClosedFinal ∧ ClosedBody ∧ EndToEnd ∧ BodyEnd :=
  ⟨incidence,simultaneousCover,closedFinal,closedBody,application,fromBody⟩

end R09Incidence81

open R09 R09Incidence81 Finset
open scoped Classical
#check (R09Incidence81.incidence : R09.Incidence)
#check (R09Incidence81.incidence : ∀ (A : E) (D : ℕ), orderedBox A →
  (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * Real.sqrt (weight A) → m.divisors.card ≤ D) →
  ∃ N, NormalCover A D N)
#check (R09Incidence81.simultaneousCover : Strong)
#check (R09Incidence81.fixed : ∀ (L : Chart) (S : Finset Z) (b : Frame) (A : E),
  Transfer L S b A → ∃ N, Result L S b A N ∧ PlaneCosts L S b A N ∧ Family A (dStar S.card) N)
#check (R09Incidence81.application : EndToEnd)
#check (R09Incidence81.fromBody : BodyEnd)
#check (R09Incidence81.closedFinal : ∀ (K : Set E) (L : Chart) (S : Finset Z),
  Body K → Points K L S → Full S →
  ∃ b A, Transfer L S b A ∧ weight A ≤ 19683 * S.card ∧
    (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
    ∃ N, Result L S b A N ∧ PlaneCosts L S b A N)
#check (R09Incidence81.closedBody : ∀ (K : Set E) (L : Chart),
  Body K → ∀ v : I → Z, (∀ i, L (liftZ (v i)) ∈ K) →
  LinearIndependent ℝ (fun i => L (liftZ (v i))) →
  ∃ (S : Finset Z) (b : Frame) (A : E), Points K L S ∧ Transfer L S b A ∧
    weight A ≤ 19683 * S.card ∧
    (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
    ∃ N, Result L S b A N ∧ PlaneCosts L S b A N)
#check (R09Incidence81.adapterApplied : ClosedBody)

set_option pp.proofs true
set_option pp.explicit true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
#print R09Incidence81.incidence
#print axioms R09Incidence81.incidence
#print R09Incidence81.simultaneousCover
#print axioms R09Incidence81.simultaneousCover
#print R09Incidence81.application
#print axioms R09Incidence81.application
#print R09Incidence81.fromBody
#print axioms R09Incidence81.fromBody
#print R09Incidence81.closedFinal
#print axioms R09Incidence81.closedFinal
#print R09Incidence81.closedBody
#print axioms R09Incidence81.closedBody
#print R09Incidence81.adapterApplied
#print axioms R09Incidence81.adapterApplied
#print R09Incidence81.settlement
#print axioms R09Incidence81.settlement

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let required : List Name := [`R09Cover72Freeze, `R09Cover72, `R09Cover72Apply, `R09Lattice74Freeze, `R09Lattice74, `R09Lattice74Apply, `R09Incidence81Freeze, `R09Incidence81, `R09Incidence81Apply]
  let expected : List (Name × List Name) := [
    (`R09Cover72Freeze, [`R09Cover72.Vec, `R09Cover72.dot, `R09Cover72.vol, `R09Cover72.cut, `R09Cover72.side, `R09Cover72.box, `R09Cover72.inside, `R09Cover72.primitive, `R09Cover72.ranges, `R09Cover72.legal, `R09Cover72.plane, `R09Cover72.incidences, `R09Cover72.cost, `R09Cover72.ordered, `R09Cover72.divisorBound, `R09Cover72.certificate, `R09Cover72.Target, `R09Cover72.Conclusion, `R09Cover72.side_iff, `R09Cover72.box_iff, `R09Cover72.unit_primitive, `R09Cover72.boundary, `R09Cover72.satisfier, `R09Cover72.excluded, `R09Cover72.multiple, `R09Cover72.just_over, `R09Cover72.fractional, `R09Cover72.cauchy, `R09Cover72.consume]),
    (`R09Cover72, [`R09Cover72.interval_card, `R09Cover72.side_card, `R09Cover72.box_card, `R09Cover72.coords_ne, `R09Cover72.reduce_normal, `R09Cover72.grid, `R09Cover72.low, `R09Cover72.high, `R09Cover72.width, `R09Cover72.between, `R09Cover72.diff_grid, `R09Cover72.grid_card, `R09Cover72.collision, `R09Cover72.Cell, `R09Cover72.Triple, `R09Cover72.val, `R09Cover72.nz, `R09Cover72.signs, `R09Cover72.factors, `R09Cover72.rightFree, `R09Cover72.leftFree, `R09Cover72.units, `R09Cover72.zeros, `R09Cover72.dense, `R09Cover72.special, `R09Cover72.cycle3, `R09Cover72.pool, `R09Cover72.nz_mem, `R09Cover72.nz_card, `R09Cover72.factors_mem, `R09Cover72.factors_card, `R09Cover72.fits, `R09Cover72.nz_val, `R09Cover72.right_mem, `R09Cover72.left_mem, `R09Cover72.prim3, `R09Cover72.prim_cycle, `R09Cover72.special_mem, `R09Cover72.pool_mem, `R09Cover72.pack, `R09Cover72.count_pool, `R09Cover72.union_bound, `R09Cover72.product_bound, `R09Cover72.family_bound, `R09Cover72.dense_bound, `R09Cover72.right_card, `R09Cover72.left_card, `R09Cover72.units_card, `R09Cover72.d_one, `R09Cover72.special_bound, `R09Cover72.image_bound, `R09Cover72.pool_bound, `R09Cover72.big_cut, `R09Cover72.balanced, `R09Cover72.representatives, `R09Cover72.same_kernel, `R09Cover72.same_section, `R09Cover72.axis_count, `R09Cover72.axis_box, `R09Cover72.thin_normal, `R09Cover72.unbalanced, `R09Cover72.positiveDir, `R09Cover72.opposite, `R09Cover72.opposite_dot, `R09Cover72.halve, `R09Cover72.Improved, `R09Cover72.improved, `R09Cover72.target]),
    (`R09Cover72Apply, [`R09Cover72.application, `R09Cover72.powers, `R09Cover72.strongest]),
    (`R09Lattice74Freeze, [`R09.I, `R09.E, `R09.Z, `R09.Chart, `R09.liftZ, `R09.u, `R09.unitVec, `R09.Δ, `R09.Body, `R09.Points, `R09.Full, `R09.Frame, `R09.axes, `R09.Gauge, `R09.Ordered, `R09.Minima, `R09.weight, `R09.cut, `R09.BasisBound, `R09.VolumeBound, `R09.Estimates, `R09.side, `R09.box, `R09.orderedBox, `R09.dot, `R09.primitive, `R09.sectionSize, `R09.form, `R09.plane, `R09.planeSize, `R09.PlaneLaw, `R09.Transfer, `R09.inner, `R09.Bridge, `R09.Target, `R09.GeometricInput, `R09.FullTarget, `R09.dStar, `R09.NormalCover, `R09.Incidence, `R09.cost, `R09.Result, `R09.Conclusion, `R09.sqrtScale, `R09.costSq, `R09.costTransfer, `R09.transferCover, `R09.consumer, `R09.completeConsumer, `R09.pullback, `R09.planeLaw, `R09.primitivePlane, `R09.stdL, `R09.stdB, `R09.cube, `R09.grid, `R09.unitApply, `R09.cubeBody, `R09.cubePoints, `R09.gridUnit, `R09.fullGrid, `R09.noShort, `R09.endpoint, `R09.detCube, `R09.legal, `R09.thin, `R09.flatGrid, `R09.thinBody, `R09.rankTwo, `R09.fractional, `R09.permutation, `R09.translated]),
    (`R09Lattice74, [`R09.memSide, `R09.memBox, `R09.sideBound, `R09.boxCount, `R09.weightMono, `R09.boxLower, `R09.reverseCount, `R09.sectionCount, `R09.makeTransfer, `R09.lin3, `R09.mapLin, `R09.linStd, `R09.recon, `R09.posAxes, `R09.innerPositive, `R09.innerIn, `R09.replace, `R09.cramer, `R09.lpos, `R09.cutOrder, `R09.outerDet, `R09.volumeRatio, `R09.bridge, `R09.byMinima, `R09.coords, `R09.solve, `R09.tri, `R09.MaximalTriple, `R09.maximal, `R09.dp, `R09.sq, `R09.tax, `R09.rows, `R09.energy, `R09.widths, `R09.invAgree, `R09.rowEval, `R09.rowPos, `R09.energyNat, `R09.MinimalRows, `R09.minimumRows, `R09.permFrame, `R09.sortedMinimum, `R09.pivot, `R09.pivotEquiv, `R09.pivotFrame, `R09.Reduced, `R09.reduced, `R09.dpSymm, `R09.pairCut, `R09.tripleCut, `R09.gramIdentity, `R09.crossBound, `R09.gramArithmetic, `R09.gram, `R09.cp, `R09.cof, `R09.cofactor, `R09.taxNN, `R09.taxBound, `R09.cpBound, `R09.minorBound, `R09.allMinors, `R09.taxTri, `R09.taxScale, `R09.back, `R09.dpLinear, `R09.inverseRows, `R09.backSmall, `R09.bodyConvex, `R09.dpBound, `R09.outerDirect, `R09.small, `R09.innerDirect, `R09.widthCount, `R09.simultaneous, `R09.fullTransfer]),
    (`R09Lattice74Apply, [`R09.applyByMinima, `R09.applyFull, `R09.basisInverse, `R09.basisLaw, `R09.finitePoints, `R09.realCount, `R09.planes, `R09.PlaneCosts, `R09.chargeImage, `R09.deduplicate, `R09.atFixedBasis, `R09.Final, `R09.application, `R09.nine, `R09.pairs, `R09.trial, `R09.trialSize, `R09.trialMem, `R09.quotientSide, `R09.trialCovers, `R09.divisorGuard, `R09.trialCover, `R09.cubeResult, `R09.costPower, `R09.fullFromIndependent, `R09.fromBody]),
    (`R09Incidence81Freeze, [`R09Incidence81.Frozen, `R09Incidence81.exactTarget, `R09Incidence81.pack, `R09Incidence81.unpack, `R09Incidence81.Family, `R09Incidence81.Strong, `R09Incidence81.Gains, `R09Incidence81.Joint, `R09Incidence81.EndToEnd, `R09Incidence81.BodyEnd, `R09Incidence81.ClosedFinal, `R09Incidence81.ClosedBody, `R09Incidence81.rivals, `R09Incidence81.consumer, `R09Incidence81.edge, `R09Incidence81.slice, `R09Incidence81.coordinateControls, `R09Incidence81.edgePositive, `R09Incidence81.edgeControls, `R09Incidence81.elongatedControls, `R09Incidence81.fractionalControls, `R09Incidence81.excludedControls, `R09Incidence81.signControls, `R09Incidence81.planarControl, `R09Incidence81.realizedControl]),
    (`R09Incidence81, [`R09Incidence81.unpackPack, `R09Incidence81.packUnpack, `R09Incidence81.coord, `R09Incidence81.integralCoord, `R09Incidence81.noIndex, `R09Incidence81.coordZero, `R09Incidence81.coordDot, `R09Incidence81.coordPrimitive, `R09Incidence81.widthsNonneg, `R09Incidence81.weightNonneg, `R09Incidence81.sideExact, `R09Incidence81.sourceBox, `R09Incidence81.memCoord, `R09Incidence81.memInverse, `R09Incidence81.mapBox, `R09Incidence81.sectionImage, `R09Incidence81.sectionExact, `R09Incidence81.totals, `R09Incidence81.transport, `R09Incidence81.simultaneousCover, `R09Incidence81.incidence]),
    (`R09Incidence81Apply, [`R09Incidence81.chartMaps, `R09Incidence81.divisorWindow, `R09Incidence81.scale141, `R09Incidence81.scaleCost, `R09Incidence81.chargeSections, `R09Incidence81.elongatedImage, `R09Incidence81.planeGains, `R09Incidence81.fixed, `R09Incidence81.application, `R09Incidence81.fromBody, `R09Incidence81.closedFinal, `R09Incidence81.closedBody, `R09Incidence81.adapterApplied])]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  IO.println "ALLOWED_AXIOMS=[propext, Classical.choice, Quot.sound]"
  let mods := expected.map Prod.fst
  if mods.eraseDups.length != mods.length then throwError "DUPLICATE_MODULE"
  for m in required do
    unless mods.contains m do throwError s!"OMITTED_MODULE {m}"
  for m in mods do
    unless required.contains m do throwError s!"UNEXPECTED_MODULE {m}"
  for m in env.header.moduleNames do
    if m.toString.startsWith "R09" && !required.contains m then
      throwError s!"UNEXPECTED_IMPORT {m}"
  let mut roots : Array Name := #[]
  let mut headlines : List Name := []
  let mut ownerIds : List Nat := []
  let mut closure : Std.HashSet Name := {}
  let mut union : Std.HashSet Name := {}
  let mut bases : Std.HashSet Name := {}
  for (m, hs) in expected do
    let some idx := env.getModuleIdx? m | throwError s!"MISSING_MODULE {m}"
    if ownerIds.contains idx then throwError s!"DUPLICATE_INDEX {m}"
    ownerIds := idx :: ownerIds
    unless env.header.moduleNames[idx]? == some m do throwError s!"OWNER_INDEX {m}"
    unless env.header.moduleNames.toList.count m == 1 do throwError s!"MODULE_COUNT {m}"
    let some data := env.header.moduleData[idx]? | throwError s!"UNRESOLVED_INDEX {m}"
    if hs.isEmpty || data.constNames.isEmpty then throwError s!"EMPTY {m}"
    for n in hs do
      if headlines.contains n then throwError s!"DUPLICATE_HEAD {n}"
      headlines := n :: headlines
      unless env.getModuleIdxFor? n == some idx do throwError s!"WRONG_OWNER {n} {m}"
      unless data.constNames.contains n do throwError s!"ABSENT_HEAD {n}"
      IO.println s!"HEAD {m} {n}"
    let mut count := 0
    for (n, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx then
        count := count + 1
        unless data.constNames.contains n do throwError s!"SKIPPED_DECL {m} {n}"
    unless count == data.constNames.size do throwError s!"COUNT_MISMATCH {m}"
    let before := closure.size
    let mut work : Array Name := #[]
    for n in data.constNames do
      unless env.getModuleIdxFor? n == some idx && (env.find? n).isSome do
        throwError s!"UNRESOLVED_DECL {m} {n}"
      if roots.contains n then throwError s!"DUPLICATE_DECL {n}"
      roots := roots.push n
      work := work.push n
      let axs ← Lean.collectAxioms n
      IO.println s!"ROOT {m} {n} AXIOMS={axs}"
      for ax in axs do
        union := union.insert ax
        unless allowed.contains ax do throwError s!"UNEXPECTED_AXIOM {n} {ax}"
    while !work.isEmpty do
      let n := work.back!
      work := work.pop
      if closure.contains n then continue
      closure := closure.insert n
      let some ci := env.find? n | throwError s!"UNRESOLVED_DEP {n}"
      if n == `SkolemPositivity.statement || n == `sorryAx || n == `Lean.ofReduceBool ||
         n == `Lean.ofReduceNat || n == `Lean.trustCompiler || ci.isUnsafe then
        throwError s!"FORBIDDEN_DEP {n}"
      if let .axiomInfo _ := ci then
        bases := bases.insert n
        unless allowed.contains n do throwError s!"UNEXPECTED_LEAF {n}"
      for child in ci.getUsedConstantsAsSet do
        unless closure.contains child do work := work.push child
    IO.println s!"MODULE {m} INDEX={idx} DECLS={count} HEADS={hs.length} ADDED_TO_CLOSURE={closure.size - before} BAD_AXIOMS=0"
  for ax in allowed do
    if union.contains ax != bases.contains ax then throwError s!"AXIOM_DISAGREEMENT {ax}"
  IO.println s!"RESOLVED={mods.length}/{required.length} DECLS={roots.size} HEADS={headlines.length} CLOSURE={closure.size} AXIOMS={union.toList} BASES={bases.toList} LEGACY_EXCEPTIONS=0 BAD_AXIOMS=0"
  let routes : List (Name × List Name) := [
    (`R09Incidence81.incidence, [`R09Incidence81.simultaneousCover, `R09Cover72.strongest,
      `R09Incidence81.transport, `R09Incidence81.coordPrimitive, `R09Incidence81.sectionImage]),
    (`R09Incidence81.closedFinal, [`R09Incidence81.application, `R09.application,
      `R09Incidence81.divisorWindow, `R09Incidence81.simultaneousCover, `R09.transferCover,
      `R09.deduplicate, `R09.chargeImage, `R09Incidence81.planeGains, `R09Incidence81.scaleCost]),
    (`R09Incidence81.closedBody, [`R09Incidence81.fromBody, `R09.finitePoints,
      `R09.fullFromIndependent, `R09Incidence81.application, `R09Incidence81.fixed,
      `R09Cover72.strongest, `R09Incidence81.chargeSections]),
    (`R09Incidence81.adapterApplied, [`R09Incidence81.consumer, `R09.fromBody, `R09Incidence81.incidence])]
  for (root, needed) in routes do
    let mut seen : Std.HashSet Name := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError s!"UNRESOLVED_ROUTE {n}"
      for child in ci.getUsedConstantsAsSet do
        if roots.contains child && !seen.contains child then todo := todo.push child
    for n in needed do
      unless seen.contains n do throwError s!"MISSING_ROUTE {root} {n}"
    IO.println s!"VERIFIED_ROUTE {root} {needed}"
