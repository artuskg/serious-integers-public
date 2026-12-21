import Lean
import SkolemPositivity
import Persistence
import Frozen
import EVDefinitions
import EVInterface
import R31Effective
import R31Expand56
import R31Plane56
import R31Bounds56
import R31Graph57
import R31Producer57
import R31Relations57
import R31Places57
import R31Gaps57
import R31Finite57
import R31Pullback57
import R31Successors57
import R31Walk57
import R31Roots57
import R31Disc57
import R31Query57
import R31Target57
import R31Recipes58
import R31Realize58
import R31Atlas59
import R31Model59
import R31Packet59
import R31Resolve60
import R31Proj60
import R31Lines60
import R31Application60
import R31Differentials61
import R31Dim62
import R31Finsect62
import R31Construct62
import R31CornerJoin63
import R31Corner63
import R31Pivots63
import R31Glue63
import R31Plan64
import R31General64
import R31AssemblySpec64
import R31Assembly64
import R31AssemblyDriver64
import R31T64Freeze
import R31Transport64
import R31T64Driver
import R31JoinPlan65
import R31Join65
import R31LiftSpec65
import R31Lift65
import R31LiftDriver65
import R31SeedB65Freeze
import R31SeedB65
import R31SeedB65Driver
import R31SeedAFreeze65
import R31SeedAGraph65
import R31SeedASite65
import R31SeedAJac65
import R31SeedATest65
import R31SeedA65
import R31SeedADriver65
import R31NineFreeze66
import R31Nine66
import R31ShiftFreeze66
import R31Shift66
import R31FirstSpec66
import R31First66
import R31FacesFreeze66
import R31Faces66
import R31FanData67
import R31FanFreeze67
import R31Fan67
import R31NewtonFreeze67
import R31Endpoint67
import R31Newton67
import R31CentresTypes67
import R31CentresFreeze67
import R31Centres67
import R31RepairFreeze67
import R31Repair67
import R31JoinFreeze68
import R31NewtonJoin68
import R31Apply68
import R31PlaneData68
import Plane68Freeze
import R31Plane68
import R31ArrangementTypes68
import R31ArrangementFreeze68
import R31Arrangement68
import R31ArrangementControls68
import R31ImageFreeze68
import R31Image68
import R31ImageControl68
import Tail69Freeze02
import R31Tail69
import Tail69Use
import R31RowsData69
import R31PlaneFreeze69
import R31Rows69
import R31PlaneDriver69
import R31ModelData69
import R31ModelFreeze69
import R31Model69
import R31ModelApply69
import R31ModelTests69
import R31SevenData70
import R31SevenFreeze70
import R31Seven70
import R31SevenApply70
import R31GraphData70
import R31HistoryFreeze70
import R31Histories70
import R31HistoryApply70
import R31RefineData70
import Refine70Freeze02
import R31Refine70
import R31RefineAtlas70
import R31RefineFrame70
import Refine70Apply
import R31Resolve71Freeze
import R31Resolve71
import R31Resolve71Apply
import R31Bridge71Freeze
import R31Bridge71
import R31Bridge71Apply
import R31Incidence71Freeze
import R31Incidence71
import R31Incidence71Apply
import R31Frames72Freeze
import R31Frames72
import R31Frames72Apply
import R31Supply72Freeze
import R31Supply72
import R31Supply72Apply
import R31Roots72Freeze
import R31Roots72
import R31Roots72Apply
import R31Children72Freeze
import R31Children72
import R31Children72Apply
import R31Pivots76Freeze
import R31Pivots76
import R31Pivots76Apply
import R31RootMoment76Freeze
import R31RootMoment76
import R31RootMoment76Apply
import R31Apart76Freeze
import R31Apart76
import R31Apart76Apply
import R31Installed76Freeze
import R31Installed76
import R31Installed76Apply
import R31Boundary80Freeze
import R31Boundary80
import R31Boundary80Apply
import R31Edge80Freeze
import R31Edge80
import R31Edge80Apply

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ([`propext, `Classical.choice, `Quot.sound]).foldl (·.insert ·) {}
  let targetMods : List Name := [`SkolemPositivity, `Persistence, `Frozen, `EVDefinitions, `EVInterface, `R31Effective, `R31Expand56, `R31Plane56, `R31Bounds56, `R31Graph57, `R31Producer57, `R31Relations57, `R31Places57, `R31Gaps57, `R31Finite57, `R31Pullback57, `R31Successors57, `R31Walk57, `R31Roots57, `R31Disc57, `R31Query57, `R31Target57, `R31Recipes58, `R31Realize58, `R31Atlas59, `R31Model59, `R31Packet59, `R31Resolve60, `R31Proj60, `R31Lines60, `R31Application60, `R31Differentials61, `R31Dim62, `R31Finsect62, `R31Construct62, `R31CornerJoin63, `R31Corner63, `R31Pivots63, `R31Glue63, `R31Plan64, `R31General64, `R31AssemblySpec64, `R31Assembly64, `R31AssemblyDriver64, `R31T64Freeze, `R31Transport64, `R31T64Driver, `R31JoinPlan65, `R31Join65, `R31LiftSpec65, `R31Lift65, `R31LiftDriver65, `R31SeedB65Freeze, `R31SeedB65, `R31SeedB65Driver, `R31SeedAFreeze65, `R31SeedAGraph65, `R31SeedASite65, `R31SeedAJac65, `R31SeedATest65, `R31SeedA65, `R31SeedADriver65, `R31NineFreeze66, `R31Nine66, `R31ShiftFreeze66, `R31Shift66, `R31FirstSpec66, `R31First66, `R31FacesFreeze66, `R31Faces66, `R31FanData67, `R31FanFreeze67, `R31Fan67, `R31NewtonFreeze67, `R31Endpoint67, `R31Newton67, `R31CentresTypes67, `R31CentresFreeze67, `R31Centres67, `R31RepairFreeze67, `R31Repair67, `R31JoinFreeze68, `R31NewtonJoin68, `R31Apply68, `R31PlaneData68, `Plane68Freeze, `R31Plane68, `R31ArrangementTypes68, `R31ArrangementFreeze68, `R31Arrangement68, `R31ArrangementControls68, `R31ImageFreeze68, `R31Image68, `R31ImageControl68, `Tail69Freeze02, `R31Tail69, `Tail69Use, `R31RowsData69, `R31PlaneFreeze69, `R31Rows69, `R31PlaneDriver69, `R31ModelData69, `R31ModelFreeze69, `R31Model69, `R31ModelApply69, `R31ModelTests69, `R31SevenData70, `R31SevenFreeze70, `R31Seven70, `R31SevenApply70, `R31GraphData70, `R31HistoryFreeze70, `R31Histories70, `R31HistoryApply70, `R31RefineData70, `Refine70Freeze02, `R31Refine70, `R31RefineAtlas70, `R31RefineFrame70, `Refine70Apply, `R31Resolve71Freeze, `R31Resolve71, `R31Resolve71Apply, `R31Bridge71Freeze, `R31Bridge71, `R31Bridge71Apply, `R31Incidence71Freeze, `R31Incidence71, `R31Incidence71Apply, `R31Frames72Freeze, `R31Frames72, `R31Frames72Apply, `R31Supply72Freeze, `R31Supply72, `R31Supply72Apply, `R31Roots72Freeze, `R31Roots72, `R31Roots72Apply, `R31Children72Freeze, `R31Children72, `R31Children72Apply, `R31Pivots76Freeze, `R31Pivots76, `R31Pivots76Apply, `R31RootMoment76Freeze, `R31RootMoment76, `R31RootMoment76Apply, `R31Apart76Freeze, `R31Apart76, `R31Apart76Apply, `R31Installed76Freeze, `R31Installed76, `R31Installed76Apply, `R31Boundary80Freeze, `R31Boundary80, `R31Boundary80Apply, `R31Edge80Freeze, `R31Edge80, `R31Edge80Apply]
  let newMods : List Name := [`R31Boundary80Freeze, `R31Boundary80, `R31Boundary80Apply, `R31Edge80Freeze, `R31Edge80, `R31Edge80Apply]
  let mut modIdxs : List Nat := []
  let mut newIdxs : List Nat := []
  let mut missing : List Name := []
  for m in targetMods do
    if let some idx := env.getModuleIdx? m then
      modIdxs := idx :: modIdxs
      if newMods.contains m then newIdxs := idx :: newIdxs
    else
      missing := m :: missing
  if !missing.isEmpty then
    throwError s!"MISSING_MODULES: {missing}"
  let mut checked := 0
  let mut newCnt := 0
  let mut knownLegacy := 0
  let mut unexpected : List String := []
  for (name, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modIdxs.contains idx then
        checked := checked + 1
        let isNew := newIdxs.contains idx
        if isNew then newCnt := newCnt + 1
        let axs ← Lean.collectAxioms name
        for ax in axs do
          if !allowed.contains ax then
            if name == `SkolemPositivity.statement && ax == `sorryAx && !isNew then
              knownLegacy := knownLegacy + 1
              IO.println s!"KNOWN_LEGACY_AXIOM {name} -> {ax}"
            else
              unexpected := s!"{name} -> {ax}" :: unexpected
              IO.println s!"UNEXPECTED_AXIOM {name} -> {ax}"
  if !unexpected.isEmpty then
    throwError s!"UNEXPECTED_AXIOMS: {unexpected}"
  IO.println s!"AXIOM_CHECK: RESOLVED_MODS={modIdxs.length}/{targetMods.length} RESOLVED_NEW={newIdxs.length}/{newMods.length} CHECKED_DECLS={checked} T80_NEW_DECLS={newCnt} KNOWN_LEGACY={knownLegacy} UNEXPECTED_AXIOMS=0"
