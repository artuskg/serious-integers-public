import R27EndCharts64
import R27Orbits63

/- private/R27Charts64Frozen.lean -/
noncomputable section
namespace EndCharts64Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.op

def CanonicalInput : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f), free y →
    Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y →
    ∃ K, Canonical y.G.π K

def Goal : Prop := CanonicalInput → ChartWork
def HistoryGoal : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f)
    (hy : free y) (path : Successor.valid f hn y),
    let t := Classical.choice (Trace.history hn path)
    ∃ H : y.G.Y.Modules, IsLine H ∧
      (∃ s : Γ(H,y.G.u.opensRange), ∀ x h, Generates H s x h) ∧
      ∃ a : (boundary y t).I → Kxy, a (boundary y t).old ≠ 0 ∧
        ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
          (∃ K, Canonical y.G.π K) →
          Nonempty (pb y.G.j H ≅ logLine y.G f r) ∧
          Nonempty (ChartSystem y.G.π (logLine y.G f r) (boundary y t) a)
def LegalStart : Prop := Legal
def Miss : Prop := Near
def CheckMark : Prop :=
  let u := (MvPolynomial.X (0 : Fin 2) : BinaryPolynomial)
  let v := (MvPolynomial.X (1 : Fin 2) : BinaryPolynomial)
  let d := fun g => MvPolynomial.eval (0 : Fin 2 → ℚ) (MvPolynomial.pderiv 1 g)
  d v = 1 ∧ d (u+v^2) = 0
def CheckReciprocal : Prop :=
  ∀ (u v : ℚ), u ≠ 0 → v ≠ 0 → (v/u)*(u/v) = 1
def CheckOld : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f)
    (path : Successor.valid f hn y) (r : ℕ),
    let t := Classical.choice (Trace.history hn path)
    let D := boundary y t
    (D.v D.old).v (inc (f-r)) = -(f.totalDegree : ℤ) ∧
    ¬ ∃ b, (t.valuation b).val = inc (f-r)
def Consumer : Prop :=
  ∀ (_ : Row27.TVSpec) (s : Further) (w : ChartWork),
    R27Smooth62.SectorWork target (sectorT s (endFromData w)) →
    R27Smooth62.PlaneWork target (planeT s (endFromData w)) → PolynomialValues.Statement

#check Tower.endCharts
#print R27Terminal63.Critical.ChartWork
#print R27Terminal63.Critical.Remaining
#check R27Terminal63.Critical.restIff
#check R27Terminal63.Critical.endFromData
#check R27Terminal63.Critical.applicationAtLine
#check Successor63.produce
end EndCharts64Freeze
end

/- private/R27Charts64Controls.lean -/
noncomputable section
namespace EndCharts64Controls
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64Freeze
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

theorem start : LegalStart := legalCase
theorem constantMiss : Miss := nearMiss
theorem mark : CheckMark := by
  simp [CheckMark,MvPolynomial.pderiv_X,pow_two]
theorem inverseChange : CheckReciprocal := by
  intro u v hu hv
  field_simp
theorem strictDegree : CheckOld := by
  intro f hn y path r
  let t := Classical.choice (Trace.history hn path)
  have h := (everyLevel f hn r).1
  exact ⟨((boundary y t).degree _ h).trans (by rw [degreeShift]),fun he =>
    (hn.ne' ((degreeShift f r).symm.trans ((t.pole _ h).2.mp he)))⟩

theorem nextFree :
    let f : BinaryPolynomial := MvPolynomial.X 0
    ∃ (y : State f) (hy : free y) (path : Successor.valid f legal y),
      mass y = 0 ∧ ∀ n, ∃ r > n, (∀ i, r ∉ exceptions y hy
        (Classical.choice (Trace.history legal path)) i) ∧ f-r ≠ 0 := by
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f legal).1
  obtain ⟨hx,hne,hm⟩ := legalCase
  obtain ⟨y,hy,a,m,w⟩ := Successor63.produce legal x hx (Set.nonempty_iff_ne_empty.mpr hne)
  have st : ∃ d k, step x y d k := ⟨_,_,a,m,w,rfl,rfl⟩
  obtain ⟨d,k,h⟩ := st
  obtain ⟨hd,hk,drop,_⟩ := stepLaw h
  have pos := Nat.mul_pos hd (pow_pos hk 2)
  have zero : mass y = 0 := by change mass x = 1 at hm; omega
  have hy' : free y := by
    by_contra no
    obtain ⟨z,_,c,b,t⟩ := Successor63.produce legal y hy (Set.nonempty_iff_ne_empty.mpr no)
    have st' : ∃ d k, step y z d k := ⟨_,_,c,b,t,rfl,rfl⟩
    obtain ⟨u,v,q⟩ := st'
    obtain ⟨hu,hv,drop',_⟩ := stepLaw q
    have pos' := Nat.mul_pos hu (pow_pos hv 2)
    omega
  refine ⟨y,hy',hy,zero,fun n => ?_⟩
  obtain ⟨r,hr,ok,_⟩ := arbitrarilyLarge y hy' (Classical.choice (Trace.history legal hy)) n
  exact ⟨r,hr,ok,(everyLevel f legal r).1⟩

theorem reciprocalBad : ¬ ((1 : ℚ)/0 * (0/1) = 1) := by norm_num
theorem badPrime : ¬ IsUnit (2 : ℤ) ∧ (2 : ZMod 2) = 0 ∧
    ∀ z : ℚ, 2 * (z / 2) = z := by
  refine ⟨by decide,by decide,fun z => ?_⟩
  ring
end EndCharts64Controls
end

open R27Terminal63 R27Terminal63.Critical Blowup60
theorem R27Charts64TestHistory (geo : EndCharts64.geometricWork) : EndCharts64Freeze.HistoryGoal := by
  intro f hn y hy path
  exact EndCharts64.history geo hy path

theorem R27Charts64TestConsumer : EndCharts64Freeze.Consumer :=
  R27Terminal63.Critical.applicationAtLine

theorem R27Charts64TestGoal (cmp : EndCharts64.compareWork) : EndCharts64Freeze.Goal :=
  fun can => EndCharts64.work can cmp


theorem R27Charts64TestApplication (tv : Row27.TVSpec)
    (can : EndCharts64Freeze.CanonicalInput) (cmp : EndCharts64.compareWork)
    (sectors : R27Smooth62.SectorWork target (sectorT EndCharts64.more (EndCharts64.terminal can cmp)))
    (planes : R27Smooth62.PlaneWork target (planeT EndCharts64.more (EndCharts64.terminal can cmp))) :
    PolynomialValues.Statement :=
  EndCharts64.application tv can cmp sectors planes
set_option pp.universes true
set_option pp.proofs true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
#print EndCharts64Freeze.Goal
#print EndCharts64Freeze.HistoryGoal
#print EndCharts64.Geometric
#print EndCharts64.Comparison
#print EndCharts64.geometricWork
#print EndCharts64.canonicalInput
#print EndCharts64.compareWork
#print EndCharts64.Built
#print EndCharts64.Powers
#print Blowup60.SectorTowers
#print Blowup60.PlaneTowers
#print R27Smooth62.SectorWork
#print R27Smooth62.PlaneWork
#print Row27.TVSpec

#check EndCharts64.Net.tr_unit
#print EndCharts64.Net.tr_unit
#print axioms EndCharts64.Net.tr_unit
#check EndCharts64.Net.line
#print EndCharts64.Net.line
#print axioms EndCharts64.Net.line
#check EndCharts64.Net.transition
#print EndCharts64.Net.transition
#print axioms EndCharts64.Net.transition
#check EndCharts64.IntegerPlane.full
#print EndCharts64.IntegerPlane.full
#print axioms EndCharts64.IntegerPlane.full
#check EndCharts64.exceptionalChange
#print EndCharts64.exceptionalChange
#print axioms EndCharts64.exceptionalChange
#check EndCharts64.sameExceptional
#print EndCharts64.sameExceptional
#print axioms EndCharts64.sameExceptional
#check EndCharts64.orderedUnit
#print EndCharts64.orderedUnit
#print axioms EndCharts64.orderedUnit
#check EndCharts64.away
#print EndCharts64.away
#print axioms EndCharts64.away
#check EndCharts64.exponent
#print EndCharts64.exponent
#print axioms EndCharts64.exponent
#check EndCharts64.integralModel
#print EndCharts64.integralModel
#print axioms EndCharts64.integralModel
#check EndCharts64.localImage
#print EndCharts64.localImage
#print axioms EndCharts64.localImage
#check EndCharts64.faithful
#print EndCharts64.faithful
#print axioms EndCharts64.faithful
#check EndCharts64.overlap
#print EndCharts64.overlap
#print axioms EndCharts64.overlap
#check EndCharts64.restriction
#print EndCharts64.restriction
#print axioms EndCharts64.restriction
#check EndCharts64.chartSystem
#print EndCharts64.chartSystem
#print axioms EndCharts64.chartSystem
#check EndCharts64.alignment
#print EndCharts64.alignment
#print axioms EndCharts64.alignment
#check EndCharts64.oldField
#print EndCharts64.oldField
#print axioms EndCharts64.oldField
#check EndCharts64.ModelData.charts
#print EndCharts64.ModelData.charts
#print axioms EndCharts64.ModelData.charts
#check EndCharts64.denominator
#print EndCharts64.denominator
#print axioms EndCharts64.denominator
#check EndCharts64.clearEverywhere
#print EndCharts64.clearEverywhere
#print axioms EndCharts64.clearEverywhere
#check EndCharts64.atPrime
#print EndCharts64.atPrime
#print axioms EndCharts64.atPrime
#check EndCharts64.realized
#print EndCharts64.realized
#print axioms EndCharts64.realized
#check EndCharts64.ModelData.whole
#print EndCharts64.ModelData.whole
#print axioms EndCharts64.ModelData.whole
#check EndCharts64.pointIso
#print EndCharts64.pointIso
#print axioms EndCharts64.pointIso
#check EndCharts64.fromFrames
#print EndCharts64.fromFrames
#print axioms EndCharts64.fromFrames
#check EndCharts64.Net.sends
#print EndCharts64.Net.sends
#print axioms EndCharts64.Net.sends
#check EndCharts64.Net.unique
#print EndCharts64.Net.unique
#print axioms EndCharts64.Net.unique
#check EndCharts64.Net.pullIso
#print EndCharts64.Net.pullIso
#print axioms EndCharts64.Net.pullIso
#check EndCharts64.Net.anchorUp
#print EndCharts64.Net.anchorUp
#print axioms EndCharts64.Net.anchorUp
#check EndCharts64.squareValue
#print EndCharts64.squareValue
#print axioms EndCharts64.squareValue
#check EndCharts64.transfer
#print EndCharts64.transfer
#print axioms EndCharts64.transfer
#check EndCharts64.coefficient
#print EndCharts64.coefficient
#print axioms EndCharts64.coefficient
#check EndCharts64.Refinement.frames
#print EndCharts64.Refinement.frames
#print axioms EndCharts64.Refinement.frames
#check EndCharts64.Link.ident
#print EndCharts64.Link.ident
#print axioms EndCharts64.Link.ident
#check EndCharts64.Link.baseAt
#print EndCharts64.Link.baseAt
#print axioms EndCharts64.Link.baseAt
#check EndCharts64.Link.transport
#print EndCharts64.Link.transport
#print axioms EndCharts64.Link.transport
#check EndCharts64.Link.whole
#print EndCharts64.Link.whole
#print axioms EndCharts64.Link.whole
#check EndCharts64.linkIff
#print EndCharts64.linkIff
#print axioms EndCharts64.linkIff
#check EndCharts64.Geometric.matched
#print EndCharts64.Geometric.matched
#print axioms EndCharts64.Geometric.matched
#check EndCharts64.finiteRing
#print EndCharts64.finiteRing
#print axioms EndCharts64.finiteRing
#check EndCharts64.complexRing
#print EndCharts64.complexRing
#print axioms EndCharts64.complexRing
#check EndCharts64.affineRead
#print EndCharts64.affineRead
#print axioms EndCharts64.affineRead
#check EndCharts64.Link.equations
#print EndCharts64.Link.equations
#print axioms EndCharts64.Link.equations
#check EndCharts64.history
#print EndCharts64.history
#print axioms EndCharts64.history
#check EndCharts64.more
#print EndCharts64.more
#print axioms EndCharts64.more
#check EndCharts64.tower
#print EndCharts64.tower
#print axioms EndCharts64.tower
#check EndCharts64.supply
#print EndCharts64.supply
#print axioms EndCharts64.supply
#check EndCharts64.work
#print EndCharts64.work
#print axioms EndCharts64.work
#check EndCharts64.atLevel
#print EndCharts64.atLevel
#print axioms EndCharts64.atLevel
#check EndCharts64.terminal
#print EndCharts64.terminal
#print axioms EndCharts64.terminal
#check EndCharts64.endCharts
#print EndCharts64.endCharts
#print axioms EndCharts64.endCharts
#check EndCharts64.application
#print EndCharts64.application
#print axioms EndCharts64.application
#check EndCharts64Controls.start
#print EndCharts64Controls.start
#print axioms EndCharts64Controls.start
#check EndCharts64Controls.constantMiss
#print EndCharts64Controls.constantMiss
#print axioms EndCharts64Controls.constantMiss
#check EndCharts64Controls.mark
#print EndCharts64Controls.mark
#print axioms EndCharts64Controls.mark
#check EndCharts64Controls.inverseChange
#print EndCharts64Controls.inverseChange
#print axioms EndCharts64Controls.inverseChange
#check EndCharts64Controls.strictDegree
#print EndCharts64Controls.strictDegree
#print axioms EndCharts64Controls.strictDegree
#check EndCharts64Controls.nextFree
#print EndCharts64Controls.nextFree
#print axioms EndCharts64Controls.nextFree
#check EndCharts64Controls.reciprocalBad
#print EndCharts64Controls.reciprocalBad
#print axioms EndCharts64Controls.reciprocalBad
#check EndCharts64Controls.badPrime
#print EndCharts64Controls.badPrime
#print axioms EndCharts64Controls.badPrime
#check R27Charts64TestHistory
#print R27Charts64TestHistory
#print axioms R27Charts64TestHistory
#check R27Charts64TestGoal
#print R27Charts64TestGoal
#print axioms R27Charts64TestGoal
#check R27Charts64TestConsumer
#print R27Charts64TestConsumer
#print axioms R27Charts64TestConsumer
#check R27Charts64TestApplication
#print R27Charts64TestApplication
#print axioms R27Charts64TestApplication
set_option maxHeartbeats 80000000 in

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Name := [`EndCharts64.Net.tr_unit, `EndCharts64.Net.line, `EndCharts64.Net.transition, `EndCharts64.IntegerPlane.full, `EndCharts64.exceptionalChange, `EndCharts64.sameExceptional, `EndCharts64.orderedUnit, `EndCharts64.away, `EndCharts64.exponent, `EndCharts64.integralModel, `EndCharts64.localImage, `EndCharts64.faithful, `EndCharts64.overlap, `EndCharts64.restriction, `EndCharts64.chartSystem, `EndCharts64.alignment, `EndCharts64.oldField, `EndCharts64.ModelData.charts, `EndCharts64.denominator, `EndCharts64.clearEverywhere, `EndCharts64.atPrime, `EndCharts64.realized, `EndCharts64.ModelData.whole, `EndCharts64.pointIso, `EndCharts64.fromFrames, `EndCharts64.Net.sends, `EndCharts64.Net.unique, `EndCharts64.Net.pullIso, `EndCharts64.Net.anchorUp, `EndCharts64.squareValue, `EndCharts64.transfer, `EndCharts64.coefficient, `EndCharts64.Refinement.frames, `EndCharts64.Link.ident, `EndCharts64.Link.baseAt, `EndCharts64.Link.transport, `EndCharts64.Link.whole, `EndCharts64.linkIff, `EndCharts64.Geometric.matched, `EndCharts64.finiteRing, `EndCharts64.complexRing, `EndCharts64.affineRead, `EndCharts64.Link.equations, `EndCharts64.history, `EndCharts64.more, `EndCharts64.tower, `EndCharts64.supply, `EndCharts64.work, `EndCharts64.atLevel, `EndCharts64.terminal, `EndCharts64.endCharts, `EndCharts64.application, `EndCharts64Controls.start, `EndCharts64Controls.constantMiss, `EndCharts64Controls.mark, `EndCharts64Controls.inverseChange, `EndCharts64Controls.strictDegree, `EndCharts64Controls.nextFree, `EndCharts64Controls.reciprocalBad, `EndCharts64Controls.badPrime, `R27Charts64TestHistory, `R27Charts64TestGoal, `R27Charts64TestConsumer, `R27Charts64TestApplication]
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut counts : Std.HashMap Name Nat := {}
  let mut ax : NameSet := {}
  let mut bad : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "missing {n}"
    let owner := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `current
    counts := counts.insert owner (counts.getD owner 0 + 1)
    if n == `PolynomialValues.statement then throwError "forbidden lowercase placeholder"
    if info.isAxiom then
      ax := ax.insert n
      if !allowed.contains n then bad := bad.insert n
    for d in info.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  for (n,c) in counts.toList.mergeSort (fun a b => Name.quickLt a.1 b.1) do
    IO.println s!"REACHED {n} {c}"
  IO.println s!"ROOTS {roots}"
  IO.println s!"TRANSITIVE_DECLS {seen.toList.length}"
  IO.println s!"ALLOWED_AXIOMS {allowed}"
  IO.println s!"ACTUAL_AXIOMS {ax.toList}"
  IO.println s!"BAD_AXIOMS {bad.toList}"
  if !bad.isEmpty then throwError "forbidden axioms"
