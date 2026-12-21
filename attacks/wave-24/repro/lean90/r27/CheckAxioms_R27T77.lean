import Lean
import PolynomialValues
import OAI.NumberTheory.Vojta.Statements
import DiscriminantsAndLevelCounts
import ResidueSlices
import BoxResidueLevels
import Pencil
import R27
import Split55
import R27Cover56
import R27Cusp56
import R27Surface57
import R27Sieve57
import R27Shears57
import R27Classification58
import R27Model58
import R27Area58
import R27Surface59
import R27Pencil59
import R27Faces59
import R27Germs60
import R27Blowup60
import R27Fibre60
import R27Marked61
import Frozen
import R27Count62
import R27Local62
import R27Smooth62
import R27Line62
import R27Charts62
import R27Jets62
import R27Rees62
import R27Generic62
import R27Cartier62
import R27Global62
import R27Fibre62
import R27Origin62
import R27Boundary62
import R27Twist62
import R27Projective62
import R27Successor62
import R27Integral62
import R27Division62
import R27Residue62
import R27Point62
import R27Successor63
import R27Prepare63
import R27Orbits63
import R27Terminal63Targets
import R27Terminal63
import R27Terminal63Critical
import R27LogCharts64Targets
import R27LogCharts64
import R27LogDriver64
import R27Charts64Gluing
import R27EndCharts64
import R27Charts64Driver
import R27Canonical64Targets
import R27Canonical64Charts
import R27Canonical64Assembly
import R27Canonical64
import R27Canonical64Driver
import R27Tail65Targets
import R27Tail65
import R27Line65Targets
import R27Line65
import R27Line65Driver
import R27Plane65Targets
import R27Plane65Germs
import R27Plane65
import R27Plane65Driver
import R27Sector65Targets
import R27Sector65Primes
import R27Sector65Support
import R27Sector65Restriction
import R27Sector65Boundary
import R27Sector65
import R27Sector65Controls
import R27Sector65Application
import R27Initial66Targets
import R27Initial66
import R27Initial66Driver
import R27Step66Targets
import R27Step66
import R27Step66Application
import R27Real66Freeze
import R27Real66
import R27Real66Driver
import R27Sector66Targets
import R27Sector66
import R27Sector66Places
import R27Sector66Driver
import R27Tails67FreezeB
import R27Tails67
import R27Apply67
import R27Lists67Data
import R27Lists67Freeze
import R27Lists67
import R27Lists67ScalarFreeze
import R27Lists67BaseChange
import R27Lists67Driver
import R27Composed67Freeze
import R27Composed67
import R27Composed67Driver
import R27Transverse67Freeze
import R27Transverse67
import R27Transverse67Driver
import R27Transverse67Incidence
import Growth68Freeze
import R27Growth68
import Growth68Apply
import R27Model68Freeze
import R27Model68
import R27Model68Driver
import R27Log68Lock
import R27Log68
import R27Log68Local
import R27Log68Driver
import R27Intersection68Freeze
import R27Intersection68
import Adjoint69Freeze
import R27Adjoint69
import R27Adjoint69Marks
import Adjoint69Apply
import R27Refine69Freeze
import R27Refine69
import R27Refine69Paths
import R27Refine69Driver
import Marks69Freeze
import R27Marks69
import Marks69Apply
import R27Balance69Freeze
import R27Balance69
import R27Balance69Apply
import R27Intersection68Controls
import R27Intersection68Driver
import Maps70Freeze
import R27Maps70
import Maps70Apply
import Degree70Freeze
import R27Degree70
import Degree70Apply
import Germs70Freeze
import R27Germs70
import R27Germs70Origin
import R27Germs70Log
import Germs70Apply
import R27Trace70Freeze
import R27Trace70
import R27Rank70
import R27Trace70Apply
import R27Reached71Freeze
import R27Reached71
import R27Reached71Apply
import R27Projection71Freeze
import R27Projection71
import R27Projection71Apply
import R27Marked71Freeze
import R27Marked71
import R27Marked71Apply
import R27Connected71Freeze
import R27Connected71
import R27Connected71Apply
import R27Rigid73Freeze
import R27Rigid73
import R27Rigid73Apply
import R27Exclude73Freeze
import R27Exclude73
import R27Exclude73Apply
import R27LogBound73Freeze
import R27LogBound73
import R27LogBound73Apply
import R27Fibre77Freeze
import R27Fibre77
import R27Fibre77Apply
import R27Join77Freeze
import R27Join77
import R27Join77Apply
import R27Height77Freeze
import R27Height77
import R27Height77Apply
import R27Loss77Freeze
import R27Loss77
import R27Loss77Apply
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ([`propext, `Classical.choice, `Quot.sound]).foldl (·.insert ·) {}
  let targetMods : List Name := [`PolynomialValues, `OAI.NumberTheory.Vojta.Statements, `DiscriminantsAndLevelCounts, `ResidueSlices, `BoxResidueLevels, `Pencil, `R27, `Split55, `R27Cover56, `R27Cusp56, `R27Surface57, `R27Sieve57, `R27Shears57, `R27Classification58, `R27Model58, `R27Area58, `R27Surface59, `R27Pencil59, `R27Faces59, `R27Germs60, `R27Blowup60, `R27Fibre60, `R27Marked61, `Frozen, `R27Count62, `R27Local62, `R27Smooth62, `R27Line62, `R27Charts62, `R27Jets62, `R27Rees62, `R27Generic62, `R27Cartier62, `R27Global62, `R27Fibre62, `R27Origin62, `R27Boundary62, `R27Twist62, `R27Projective62, `R27Successor62, `R27Integral62, `R27Division62, `R27Residue62, `R27Point62, `R27Successor63, `R27Prepare63, `R27Orbits63, `R27Terminal63Targets, `R27Terminal63, `R27Terminal63Critical, `R27LogCharts64Targets, `R27LogCharts64, `R27LogDriver64, `R27Charts64Gluing, `R27EndCharts64, `R27Charts64Driver, `R27Canonical64Targets, `R27Canonical64Charts, `R27Canonical64Assembly, `R27Canonical64, `R27Canonical64Driver, `R27Tail65Targets, `R27Tail65, `R27Line65Targets, `R27Line65, `R27Line65Driver, `R27Plane65Targets, `R27Plane65Germs, `R27Plane65, `R27Plane65Driver, `R27Sector65Targets, `R27Sector65Primes, `R27Sector65Support, `R27Sector65Restriction, `R27Sector65Boundary, `R27Sector65, `R27Sector65Controls, `R27Sector65Application, `R27Initial66Targets, `R27Initial66, `R27Initial66Driver, `R27Step66Targets, `R27Step66, `R27Step66Application, `R27Real66Freeze, `R27Real66, `R27Real66Driver, `R27Sector66Targets, `R27Sector66, `R27Sector66Places, `R27Sector66Driver, `R27Tails67FreezeB, `R27Tails67, `R27Apply67, `R27Lists67Data, `R27Lists67Freeze, `R27Lists67, `R27Lists67ScalarFreeze, `R27Lists67BaseChange, `R27Lists67Driver, `R27Composed67Freeze, `R27Composed67, `R27Composed67Driver, `R27Transverse67Freeze, `R27Transverse67, `R27Transverse67Driver, `R27Transverse67Incidence, `Growth68Freeze, `R27Growth68, `Growth68Apply, `R27Model68Freeze, `R27Model68, `R27Model68Driver, `R27Log68Lock, `R27Log68, `R27Log68Local, `R27Log68Driver, `R27Intersection68Freeze, `R27Intersection68, `Adjoint69Freeze, `R27Adjoint69, `R27Adjoint69Marks, `Adjoint69Apply, `R27Refine69Freeze, `R27Refine69, `R27Refine69Paths, `R27Refine69Driver, `Marks69Freeze, `R27Marks69, `Marks69Apply, `R27Balance69Freeze, `R27Balance69, `R27Balance69Apply, `R27Intersection68Controls, `R27Intersection68Driver, `Maps70Freeze, `R27Maps70, `Maps70Apply, `Degree70Freeze, `R27Degree70, `Degree70Apply, `Germs70Freeze, `R27Germs70, `R27Germs70Origin, `R27Germs70Log, `Germs70Apply, `R27Trace70Freeze, `R27Trace70, `R27Rank70, `R27Trace70Apply, `R27Reached71Freeze, `R27Reached71, `R27Reached71Apply, `R27Projection71Freeze, `R27Projection71, `R27Projection71Apply, `R27Marked71Freeze, `R27Marked71, `R27Marked71Apply, `R27Connected71Freeze, `R27Connected71, `R27Connected71Apply, `R27Rigid73Freeze, `R27Rigid73, `R27Rigid73Apply, `R27Exclude73Freeze, `R27Exclude73, `R27Exclude73Apply, `R27LogBound73Freeze, `R27LogBound73, `R27LogBound73Apply, `R27Fibre77Freeze, `R27Fibre77, `R27Fibre77Apply, `R27Join77Freeze, `R27Join77, `R27Join77Apply, `R27Height77Freeze, `R27Height77, `R27Height77Apply, `R27Loss77Freeze, `R27Loss77, `R27Loss77Apply]
  let mut modIdxs : List Nat := []
  let mut missing : List Name := []
  for m in targetMods do
    if let some idx := env.getModuleIdx? m then
      modIdxs := idx :: modIdxs
    else
      missing := m :: missing
  if !missing.isEmpty then
    throwError s!"MISSING_MODULES: {missing}"
  let newMods : List Name := [`R27Fibre77Freeze, `R27Fibre77, `R27Fibre77Apply, `R27Join77Freeze, `R27Join77, `R27Join77Apply, `R27Height77Freeze, `R27Height77, `R27Height77Apply, `R27Loss77Freeze, `R27Loss77, `R27Loss77Apply]
  let mut newIdxs : List Nat := []
  for m in newMods do
    if let some idx := env.getModuleIdx? m then
      newIdxs := idx :: newIdxs
    else
      throwError s!"MISSING_NEW_MODULE: {m}"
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
            if name == `PolynomialValues.statement && ax == `sorryAx && !isNew then
              knownLegacy := knownLegacy + 1
              IO.println s!"KNOWN_LEGACY_AXIOM {name} -> {ax}"
            else
              unexpected := s!"{name} -> {ax}" :: unexpected
              IO.println s!"UNEXPECTED_AXIOM {name} -> {ax}"
  if !unexpected.isEmpty then
    throwError s!"UNEXPECTED_AXIOMS: {unexpected}"
  IO.println s!"AXIOM_CHECK: RESOLVED_MODS={modIdxs.length}/{targetMods.length} RESOLVED_NEW={newIdxs.length}/{newMods.length} CHECKED_DECLS={checked} T77_NEW_DECLS={newCnt} KNOWN_LEGACY={knownLegacy} UNEXPECTED_AXIOMS=0"
