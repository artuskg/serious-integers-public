import R27Reached71Apply
import R27Projection71
import R27Connected71Apply
import R27Marked71

/-! The original plane obligation. All examples below are component tests.
The line and the cusp do not satisfy the full plane exclusions. -/
noncomputable section
namespace R27Rigid73Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting)
open R27Adjoint69 R27Adjoint69Marks R27Maps70
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

def Target : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal R27Tails67.tails67) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      ¬AdjSection z.y →
      (∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j) →
      (let A := Meeting.A z t m
       GenericPair A → RigidPole A → Factor (onMeeting z t m P))

theorem exactType : Target = R27Reached71.Only (@Factor) := rfl

theorem consume (h : Target) : Escape R27Tails67.tails67 :=
  R27Reached71Apply.escape h

theorem strongest (h : Target) (tv : TVSpec) (sec : Frontier R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Reached71Apply.strongest h tv sec

/-- One genuine modification with positive multiplicity, both accounts on that
modification, and the universal order test on its reached state. -/
theorem legal :
    let f : R := MvPolynomial.X 0
    let x := (Origin62.projective61 f Origin62.legal).1
    let T := assemble further (endGoal R27Tails67.tails67) f Origin62.legal
    ∃ z : Reached T, step x z.y 1 1 ∧ mass z.y = 0 ∧
      stepCosts (x,0,0) (z.y,0,0) ∧ CostPath Origin62.legal z.y 0 0 ∧
      ordSize f.totalDegree = 0 ∧
      (∀ j l, CostPath Origin62.legal z.y j l → ordSize f.totalDegree ≤ j) ∧
      ¬AdjSection z.y ∧
      let t := Classical.choice (Trace.history Origin62.legal z.valid)
      ∃ m : Meeting z t, z.fixed.r < m.r ∧
        (∀ i, FixedOrder (Meeting.A z t m) i) ∧
        (onMeeting z t m (pencil target z)).g = (pencil target z).g := by
  intro f x T
  obtain ⟨z,st,zero,_,van,_⟩ := R27Tails67.legal67 R27Tails67.tails67
  have cost : stepCosts (x,0,0) (z.y,0,0) := by
    obtain ⟨a,m,p,_,k⟩ := st
    obtain ⟨b,hb⟩ := EndCharts64.incident a
    have one := R27Step66.oneBranch f Origin62.legal a hb
    refine ⟨a,m,p,b,hb,?_,?_⟩
    · simp [bill,← k]
    simp [bill,← k,one]
  have sz : ordSize f.totalDegree = 0 := by simp [ordSize,f]
  let t := Classical.choice (Trace.history Origin62.legal z.valid)
  let m := meet z t Origin62.legal
  refine ⟨z,st,zero,cost,.tail .refl cost,sz,fun j _ _ => sz.le.trans (Nat.zero_le j),?_,m,m.later,?_,rfl⟩
  · intro sec
    obtain ⟨c,hc,box⟩ := R27Growth68.sectionBound z t Origin62.legal z.valid m sec
    have e := (box 1).2.1
    rw [van _ (Nat.mul_pos hc (by decide))] at e
    exact (by decide : ¬ (1+1:ℕ)^2 ≤ 0) e
  intro i j hj Q hq nq
  let A := Meeting.A z t m
  let _ := Seat58.boxFinite (A.adj.D * j)
  let _ := Module.Finite.of_injective (Submodule.inclusion (A.adj.limit j))
    (Submodule.inclusion_injective _)
  have r : Module.finrank ℚ (A.adj.W j) = 0 :=
    (rankAt z t Origin62.legal m j).trans (van j hj)
  rw [Submodule.finrank_eq_zero.mp r] at hq
  exact (nq hq).elim

/-- In doubled units there is no odd path bill. -/
theorem evenPath {f : R} (hd : 0 < f.totalDegree) (y : State f) (j l : ℕ)
    (path : CostPath hd y j l) : j % 2 = 0 ∧ l % 2 = 0 := by
  have pay (r n : ℕ) : bill r n % 2 = 0 := by
    have h : (n*(n+1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      rcases (show n % 2 = 0 ∧ (n+1) % 2 = 1 ∨ n % 2 = 1 ∧ (n+1) % 2 = 0 by omega)
        with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    rw [bill,Nat.mul_mod,h,mul_zero]; decide
  suffices ∀ q : State f × ℕ × ℕ,
      Relation.ReflTransGen stepCosts ((Origin62.projective61 f hd).1,0,0) q →
        q.2.1 % 2 = 0 ∧ q.2.2 % 2 = 0 from this _ path
  intro q p
  induction p with
  | refl => exact ⟨rfl,rfl⟩
  | tail _ last ih =>
    obtain ⟨_,_,_,_,_,a,b⟩ := last
    constructor
    · rw [a,Nat.add_mod,ih.1,pay]
    rw [b,Nat.add_mod,ih.2,pay]

/-- Threshold 2, its immediate integer predecessor, and its immediate
attainable predecessor, on a real selected cubic. -/
theorem near :
    let f := Adjoint69Apply.cubic
    ordSize f.totalDegree = bill 1 1 ∧ ordSize f.totalDegree = 2 ∧
    ¬ordSize f.totalDegree ≤ 1 ∧ ordSize f.totalDegree ≤ 1+1 ∧
    ∃ hd : 0 < f.totalDegree,
      let z := select (assemble further (endGoal R27Tails67.tails67) f hd)
      let t := Classical.choice (Trace.history hd z.valid)
      (∃ l, CostPath hd z.y 0 l) ∧ (¬ ∃ l, CostPath hd z.y 1 l) ∧
      ¬(∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j) ∧
      (∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j+2) ∧
      AdjSection z.y ∧ ∀ m : Meeting z t, ¬ ∃ i, FixedOrder (Meeting.A z t m) i := by
  intro f
  obtain ⟨deg,hd,⟨l,p⟩,sec,excluded⟩ := Adjoint69Apply.legal
  have size : ordSize f.totalDegree = 2 := by rw [show f.totalDegree = 3 from deg]; decide
  refine ⟨size,size,by omega,by omega,hd,⟨l,p⟩,?_,?_,?_,sec,excluded⟩
  · rintro ⟨k,h⟩
    have a := (evenPath hd _ _ _ h).1
    contradiction
  · intro all
    have h := all 0 l p
    omega
  intro j k _
  omega

/-- A two-element test for the order of the quantifiers. The same two
meeting labels are used in both tables. -/
theorem twoOrders :
    let test := fun (m i : Bool) => m = i
    let joint := fun (m i : Bool) => m = i ∨ m = true
    (∀ i, ∃ m, test m i) ∧ ¬(∃ m, ∀ i, test m i) ∧
      (∃ m, ∀ i, joint m i) ∧ ¬(∀ m i, joint m i) := by
  intro test joint
  refine ⟨fun i => ⟨i,rfl⟩,?_,⟨true,fun _ => .inr rfl⟩,fun h => ?_⟩
  · rintro ⟨m,hm⟩
    exact Bool.false_ne_true ((hm false).symm.trans (hm true))
  exact (h false true).elim Bool.false_ne_true Bool.false_ne_true

/-- Embed the finite obstruction into tests on actual different meetings.
The tests here concern their levels, not the truth of FixedOrder. -/
theorem meetingOrders {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y)
    (hd : 0 < f.totalDegree) :
    ∃ a b : Meeting z t, a.r < b.r ∧
      let test := fun (m : Meeting z t) (i : Bool) => m.r = if i then b.r else a.r
      (∀ i, ∃ m, test m i) ∧ ¬(∃ m, ∀ i, test m i) ∧
      (∃ m : Meeting z t, ∀ i : Bool, (if i then b.r else a.r) ≤ m.r) := by
  let a := meet z t hd
  obtain ⟨b,lt⟩ := meetings z t hd a.r
  refine ⟨a,b,lt,fun i => ?_,?_,b,fun i => ?_⟩
  · cases i
    · exact ⟨a,rfl⟩
    exact ⟨b,rfl⟩
  · rintro ⟨m,h⟩
    exact lt.ne ((h false).symm.trans (h true))
  cases i
  · exact lt.le
  exact le_rfl

open R27Balance69.Connected in
theorem markBoundary {f : R} {Y : Seat59.Fixed f} {p : R27Transverse67.Pair Y}
    {P : Extension Y} (d : Data p P) (hit : 0 < hits d) :
    Nonempty (MarksData d) ↔ hits d = 1 ∧ infinity d = 1 := by
  constructor
  · rintro ⟨a⟩
    have := a.puncture
    have := a.adjunction
    omega
  rintro ⟨one,last⟩
  exact ⟨⟨0,by omega,by omega⟩⟩

open R27Connected71.Lock
local instance : Fact (Irreducible quad) := ⟨quadratic.1⟩

theorem oneHit :
    Single ∧ Double ∧
    (∃ g : ℕ, 2*g + 1 + places R27Pencil59.T = 2) ∧
    ¬(∃ g : ℕ, 2*g + 1 + places (AdjoinRoot quad) = 2) := by
  have ok := R27Connected71.Lock.single
  have bad := double
  obtain ⟨_,_,eq,_⟩ := ok
  obtain ⟨_,_,two,_⟩ := bad
  exact ⟨R27Connected71.Lock.single,double,⟨0,eq⟩,by rintro ⟨g,h⟩; omega⟩

end R27Rigid73Freeze
end
