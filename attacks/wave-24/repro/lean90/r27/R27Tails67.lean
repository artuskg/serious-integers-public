import R27Initial66
import R27Step66
import R27Real66
import R27Sector66Places

noncomputable section
namespace R27Tails67
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5000


#check (@R27Step66.successor : R27Initial66.Step)

theorem step67 : R27Initial66.Step := @R27Step66.successor

theorem propagate67 {f : BinaryPolynomial} {hn : 0 < f.totalDegree}
    {y : State f} {D : EndCharts64.Net y.G.Y} (p : EndCharts64.Built hn y D) :
    R27Initial66.I y D := R27Initial66.propagate step67 p

theorem descent67 : R27Line65.Descent := R27Initial66.descend step67

theorem tails67 : R27Canonical64.Tails :=
  R27Tail65.tails (R27Line65.exactReduction.mpr descent67)

#print axioms tails67

def History : Prop :=
  ∀ {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {x y : State f} {a : Centre x}
    (m : Modification a y) (pres : Nonempty (Presentation a m))
    {D : EndCharts64.Net x.G.Y} {E : EndCharts64.Net y.G.Y} {b : ℕ}
    (prior : EndCharts64.Built hn x D) (hb : EndCharts64.Incident a b)
    (he : EndCharts64.Represents m E) (plane : y.G.u.opensRange ≤ E.U E.o),
    let _next := EndCharts64.Built.next m pres prior hb he plane
    let C := (EndCharts64.advance m D E b).back y.G.j
    let M := R27Line65.fixed y
    EndCharts64.Built hn y (EndCharts64.advance m D E b) ∧
    (∃ a : stalk M (EndCharts64.ξ y), ∀ i : C.I, ∃ s : Γ(M,C.U i),
      (∀ x h, OAI.NumberTheory.Vojta.Generates M s x h) ∧
      ∀ p : EndCharts64.ξ y ∈ C.U i,
        germ M s (EndCharts64.ξ y) p = C.f i (EndCharts64.ξ y) • a) ∧
    Nonempty (M ≅ C.L)


theorem history67 : History := by
  intro f hn x y a m pres D E b prior hb he plane hist C M
  have test := propagate67 hist
  have dg := (R27Line65.localTestIff y M (R27Line65.fixedLine y) C).mp test
  have iso := (R27Line65.diagramIff M C (R27Line65.fixedLine y)).mp dg
  obtain ⟨s,c,g⟩ := dg
  exact ⟨hist,⟨C.imageAt s (EndCharts64.ξ y),fun i => ⟨s i,g i,fun p =>
    (C.imageAt_val s c i (EndCharts64.ξ y) p).symm⟩⟩,iso⟩

def Lists (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    AtOne z t (meet z t hd)

def Escape (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let _t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y → ¬LinearGrowth z

def Degrees (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let _t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y → ∀ D N : ℕ, ∃ j : ℕ, N < j ∧
      D*j + 1 < dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) j)

def Along (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      (Composed z.fixed → Ruled f) ∧ (PlaneCoordinate f → LastStep s t f)

def Across (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      ¬ Composed z.fixed → Ruled f


/-- Two denominators are allowed. Either axis may be contracted. -/
def LaurentInverse (v w : R) : Prop :=
  ∃ k : ℕ, ∀ i : Fin 2, ∃ P : Polynomial (Polynomial ℚ),
    atPair v w P = (v*w)^k * MvPolynomial.X i

def Torus (f : R) : Prop :=
  ∀ (v w : R) (β c : ℚ) (m n : ℕ), 0 < m → 0 < n → c ≠ 0 →
    f = product β c v w m n →
    Prime (R27Pencil59.extend R27Sector65.L v) → Prime (R27Pencil59.extend R27Sector65.L w) →
    ¬ Associated (R27Pencil59.extend R27Sector65.L v) (R27Pencil59.extend R27Sector65.L w) →
      LaurentInverse v w

def SectionAtGrid (f : R) : Prop :=
  ∃ (P Q : Polynomial ℚ) (a : ℚ) (z : Plane), P.eval a = z.1 ∧ Q.eval a = z.2 ∧
    ∀ u : ℚ, evaluation f (P.eval u,Q.eval u) = u

def Alternatives (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      SectionAtGrid f ∨ Ruled f ∨ (Multiplicative f ∧ Torus f)


def Legal : Prop :=
  ∀ tails : Tails,
    let f : BinaryPolynomial := MvPolynomial.X 0
    let x := (Origin62.projective61 f Origin62.legal).1
    let T := assemble further (endGoal tails) f Origin62.legal
    ∃ z : Reached T, step x z.y 1 1 ∧ mass z.y = 0 ∧
      LinearGrowth z ∧ (∀ j, 0 < j →
        dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) j) = 0) ∧
      (∃ (a : Centre x) (m : Modification a z.y) (u : z.y.G.X) (e : O u),
        m.g u = a.pt ∧ e ∈ (O u)⁰ ∧ ¬ IsUnit e ∧
        idealAt ((EndCharts64.exceptional m).comap z.y.G.j) u = Ideal.span {e}) ∧
      ∀ n : ℕ, ∃ r > n, let t := Classical.choice (Trace.history Origin62.legal z.valid)
        (∀ i, r ∉ exceptions z.y z.free t i) ∧
        Nonempty (Tail z.y (boundary z.y t) r)

def Near : Prop :=
  (∀ {f : BinaryPolynomial} {x : State f} (a : Centre x), ¬ EndCharts64.Incident a 0) ∧
  (∀ {f : BinaryPolynomial} {x : State f}, free x → ¬ Nonempty (Centre x)) ∧
  (∀ (A : Type) [CommRing A] (e : A), ¬ IsUnit e → ¬ ∃ t : A, t * e = 1) ∧
  ∀ {f : BinaryPolynomial} {T : Tower f} (z : Reached T) (_t : Trace z.y),
    0 < f.totalDegree → dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) 0) = 1

def Quantitative : Prop :=
  ∀ {f : BinaryPolynomial} {T : Tower f} (z : Reached T) (t : Trace z.y)
    (_hd : 0 < f.totalDegree) (m : Meeting z t),
    ¬LinearGrowth z ↔ ∃ k : ℕ, 0 < k ∧
      (∃ Q : R, Q ≠ 0 ∧ Q ∈ (Meeting.A z t m).adj.W k ∧
        ∀ i, Q * MvPolynomial.X i ∈ (Meeting.A z t m).adj.W k) ∧
      ∀ n : ℕ, (n+1)^2 ≤ dimensionOfSections z.y.G.π
        (tensorPow (R27Line65.fixed z.y) (k*(2*n)))


section Growth
open Seat58
variable {f : BinaryPolynomial} {T : Tower f} (z : Reached T) (t : Trace z.y)

include t in
theorem degreeZero (hd : 0 < f.totalDegree) :
    dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) 0) = 1 := by
  let m := meet z t hd
  let A := Meeting.A z t m
  rw [← rankAt z t hd m]
  have le := Submodule.finrank_mono (oldBound A 0)
  rw [Nat.mul_zero,rankZero] at le
  have h : (1 : R) ∈ A.adj.W 0 := by
    apply (A.adj.regular _ _).mpr
    intro i
    simp
  let _ := boxFinite (A.adj.D * 0)
  let _ := Module.Finite.of_injective (Submodule.inclusion (A.adj.limit 0))
    (Submodule.inclusion_injective _)
  let _ : Nontrivial (A.adj.W 0) :=
    ⟨⟨⟨1,h⟩,0,fun e => one_ne_zero (congrArg Subtype.val e : (1:R) = 0)⟩⟩
  exact Nat.le_antisymm le (Module.finrank_pos (R := ℚ) (M := A.adj.W 0))

theorem near67 : Near := by
  obtain ⟨a,b,c⟩ := R27Step66.nearMiss
  exact ⟨a,b,c,fun z t => degreeZero z t⟩

theorem quadratic67 : Quantitative := by
  intro f T z t hd m
  let Y := Meeting.A z t m
  let A := Y.adj
  rw [← growthTest z t hd,← generalBig z t hd m.regular]
  refine Y.growth.trans ?_
  constructor
  · rintro ⟨k,hk,Q,hne,hq,hx⟩
    refine ⟨k,hk,⟨Q,hne,hq,hx⟩,fun n => ?_⟩
    rw [← rankAt z t hd m]
    let F := (LinearMap.mulLeft ℚ (Q^(2*n))).comp (Box n).subtype
    let S := F.codRestrict (A.W (k*(2*n))) (fun P => A.block hq hx n P.property)
    have hi : Function.Injective S := by
      intro P P' e
      exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hne)
        (show Q^(2*n) * P.val = Q^(2*n) * P'.val from congrArg Subtype.val e))
    let _ := boxFinite (A.D*(k*(2*n)))
    let _ := Module.Finite.of_injective (Submodule.inclusion (A.limit (k*(2*n))))
      (Submodule.inclusion_injective _)
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [boxRank] at h
    exact h
  rintro ⟨k,hk,p,_⟩
  exact ⟨k,hk,p⟩

theorem allSlopes (hd : 0 < f.totalDegree) (m : Meeting z t) (esc : ¬LinearGrowth z) :
    ∃ k : ℕ, 0 < k ∧ ∀ D N : ℕ, let n := 2*D*k + N + 1
      let j := k*(2*n)
      N < j ∧ D*j + 1 < dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) j) := by
  obtain ⟨k,hk,_,bound⟩ := (quadratic67 z t hd m).mp esc
  refine ⟨k,hk,?_⟩
  intro D N n j
  refine ⟨lt_of_lt_of_le (by unfold n; omega : N < 2*n) (Nat.le_mul_of_pos_left _ hk),
    lt_of_lt_of_le ?_ (bound n)⟩
  have lt : 2*D*k < n := by unfold n; omega
  have hn : 0 < n := by omega
  unfold j
  nlinarith [Nat.mul_lt_mul_of_pos_right lt hn]

theorem cofinal (tails : Tails) : Escape tails ↔ Degrees tails := by
  constructor
  · intro esc cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low D N
    obtain ⟨k,_,h⟩ := allSlopes z t hd (meet z t hd)
      (esc cap f hf ns ng np nb nm cl gi cmp sm neg low)
    exact ⟨_,h D N⟩
  intro deg cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  rintro ⟨D,h⟩
  obtain ⟨j,_,hj⟩ := deg cap f hf ns ng np nb nm cl gi cmp sm neg low D 0
  exact hj.not_ge (h j)
end Growth

/-- One degree works on every admissible later member, on the chosen
fixed line, and for every list of additional finite exclusions. -/
theorem uniformDegree {f : BinaryPolynomial} {T : Tower f} (z : Reached T)
    (t : Trace z.y) (hd : 0 < f.totalDegree) (esc : ¬LinearGrowth z) :
    ∃ k : ℕ, 0 < k ∧ ∀ D N : ℕ, let j := k * (2 * (2*D*k + N + 1))
      N < j ∧ D*j + 1 < dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) j) ∧
      (∀ m : Meeting z t, D*j + 1 < Module.finrank ℚ ((Meeting.A z t m).adj.W j)) ∧
      ∀ bad : Set ℕ, bad.Finite → ∃ m : Meeting z t, m.r ∉ bad ∧ N < m.r := by
  obtain ⟨k,hk,H⟩ := allSlopes z t hd (meet z t hd) esc
  refine ⟨k,hk,?_⟩
  intro D N j
  obtain ⟨gt,large⟩ := H D N
  refine ⟨gt,large,fun m => ?_,fun bad fin => ?_⟩
  · rw [rankAt z t hd m]
    exact large
  obtain ⟨b,hb⟩ := fin.bddAbove
  obtain ⟨m,h⟩ := meetings z t hd (b+N)
  exact ⟨m,fun mem => (show b < m.r by omega).not_ge (hb mem),by omega⟩

section Control
open Seat58 Seat59 EndCharts64 Origin62
attribute [local instance] Centre.field Centre.alg Centre.fin Base.openPlane
attribute [local instance] MvPolynomial.gradedAlgebra

theorem stalkId (S : Scheme.{0}) (z : S) (a : O z) :
    ((𝟙 S : S ⟶ S).stalkMap z).hom a = a := by
  rw [Scheme.Hom.stalkMap_id]
  rfl

set_option maxHeartbeats 850000 in
theorem initialPole :
    let f : BinaryPolynomial := MvPolynomial.X 0
    let x := (projective61 f Origin62.legal).1
    let t := Trace.startTrace f Origin62.legal
    let C := (IntegerPlane.twist f.totalDegree).back x.G.j
    ∃ i : C.I, t.pt ∈ C.U i ∧ Old.line.v (b x C i) = -1 := by
  intro f x t C
  obtain ⟨e,_,hu,h⟩ := R27Initial66.compareNet f.totalDegree
  let i : C.I := (e 1,e 1)
  have hp : t.pt ∈ C.U i := hu 1 (show Degree.old ∈ R27Initial66.patchOf 1 from
    ⟨Degree.p,trivial,rfl⟩)
  refine ⟨i,hp,?_⟩
  have q : ξ x ∈ R27Initial66.patchOf 1 := R27Initial66.genericChart 1
  let u := atO _ (ξ x) q (R27Initial66.den 1)
  have eval : rho x u = Degree.read Degree.u := by
    have id : pullAt x t (ξ x) u = rho x u :=
      (congrArg (atField x (ξ x)) (stalkId model.X (ξ x) u)).trans (R27Step66.atGeneric x u)
    rw [← id]
    have denEq : R27Initial66.den 1 = onPatch Degree.F.embed Degree.u :=
      congrArg (onPatch Degree.F.embed) Degree.fz
    unfold u
    rw [denEq]
    exact Yread x t q Degree.u
  have rel : C.f C.o (ξ x) * u^2 = C.f i (ξ x) * u^f.totalDegree :=
    (h 1 _ (R27Initial66.genericChart 2) q).2
  have v := congrArg (rho x) rel
  rw [map_mul,map_mul,map_pow,map_pow,show f.totalDegree = 1 from
    MvPolynomial.totalDegree_X _, pow_one, pow_two, ← mul_assoc] at v
  have nz : rho x u ≠ 0 := ((h 1 _ (R27Initial66.genericChart 2) q).1.map (rho x)).ne_zero
  have hi := weight_ne x C i (inside x ⟨⟨_,hp⟩⟩)
  have eq : wt x C C.o * rho x u = wt x C i := mul_right_cancel₀ nz v
  have inv : b x C i * rho x u = 1 := by
    unfold b
    rw [div_mul_eq_mul_div,eq,div_self hi]
  have hn : b x C i ≠ 0 := fun a => by rw [a,zero_mul] at inv; exact zero_ne_one inv
  have r := Old.line.product hn nz
  rw [inv,Old.line.one,eval,Degree.uniformizer] at r
  omega

theorem vanishes {f : BinaryPolynomial} {hn : 0 < f.totalDegree}
    {y : State f} (A : ModelData y hn) (t : Trace y) (i : A.C.I)
    (hi : t.pt ∈ A.C.U i) (pole : Old.line.v (b y A.C i) = -1) (j : ℕ) (hj : 0 < j) :
    dimensionOfSections y.G.π (tensorPow (R27Line65.fixed y) j) = 0 := by
  have van (s : Γ((A.C.pow j).L,⊤)) : EndCharts64.read y A.C A.inside j s = 0 := by
    let P := EndCharts64.read y A.C A.inside j s
    have H : Nonempty (A.C.U i) := ⟨⟨_,hi⟩⟩
    obtain ⟨a,ha⟩ := (localImage y A.C A.inside j i H le_rfl (Seat58.inc P)).mp
      ⟨_,restriction y A.C A.inside j s H⟩
    have r : Seat58.inc P * b y A.C i ^ j ∈ Old.line.R := by
      rw [← ha,← atRead y t.pt _ hi a,oldField y t]
      exact (t.valuation _).property
    change P = 0
    by_contra nz
    have nb := b_ne y A.C A.inside i (inside y H)
    have le := ((Old.line.regular _).mp r).resolve_left
      (mul_ne_zero (inc_ne nz) (pow_ne_zero j nb))
    rw [Old.line.product (inc_ne nz) (pow_ne_zero _ nb),Old.line.power nb,pole] at le
    have val : Old.line.v (Seat58.inc P) = -(P.totalDegree : ℤ) := Old.polynomial P nz
    rw [val] at le
    omega
  let L := R27Line65.fixed y
  have line := R27Line65.fixedLine y
  obtain ⟨a⟩ := (R27Line65.diagramIff L A.C line).mp
    ((R27Line65.localTestIff y L line A.C).mp (propagate67 A.built))
  obtain ⟨F,_⟩ := Frames.localFrames L line
  let E := linkOfIso (A := A) a F.basis
  let pow := E.powers (Classical.choice (R27Line65.lawsOfLine L line))
  let _ := globals y.G.π (tensorPow L j)
  have : Subsingleton Γ(tensorPow L j,⊤) := by
    constructor
    intro s u
    apply (A.charts t pow).inject j
    exact (van ((pow j).hom.app ⊤ s)).trans (van ((pow j).hom.app ⊤ u)).symm
  exact Module.finrank_zero_of_subsingleton

theorem neutral {f : BinaryPolynomial} {x y : State f} {a : Centre x}
    (m : Modification a y) (D : Net x.G.Y) (E : Net y.G.Y) {r : ℕ} (ex : r+a.k-2 = 0)
    (p : D.I) (i : E.I) :
    b y ((advance m D E r).back y.G.j) (p,i) = b x (D.back x.G.j) p := by
  change wt y ((advance m D E r).back y.G.j) (D.o,E.o) /
    wt y ((advance m D E r).back y.G.j) (p,i) = _
  rw [R27Step66.productWeight m,R27Step66.productWeight m,ex,pow_zero,pow_zero,mul_one,mul_one]
  rfl

set_option maxHeartbeats 900000 in
theorem legal67 : Legal := by
  intro tails f x T
  obtain ⟨_,_,a,y,m,E,r,pr,_,ak,ex,_,_,plane,built,supp⟩ := R27Step66.linearCase
  have st : step x y (Module.finrank ℚ a.K) a.k := ⟨a,m,pr,rfl,rfl⟩
  have mx : mass x = 1 := xMass
  obtain ⟨d,_,e,_⟩ := stepLaw st
  rw [ak] at e st
  norm_num at e
  have one : Module.finrank ℚ a.K = 1 := by omega
  rw [one] at st
  have zero : mass y = 0 := by omega
  have path : Successor.valid f Origin62.legal y := .tail .refl ⟨1,1,st⟩
  have hy := zeroMass path zero
  obtain ⟨term⟩ := T.endCharts y path hy path
  let z : Reached T := ⟨y,path,hy,path,term⟩
  let D := IntegerPlane.twist f.totalDegree
  let A : ModelData y Origin62.legal :=
    ⟨advance m D E r,built,le_inf (fun _ h =>
      IntegerPlane.full f.totalDegree (planeRange m h)) plane⟩
  obtain ⟨s,_,hs,_⟩ := (Trace.startTrace f Origin62.legal).advance a m
  obtain ⟨p,hp,v⟩ := initialPole
  obtain ⟨i,hi⟩ := E.cover (y.G.j s.pt)
  have hx : m.g s.pt ∈ (D.back x.G.j).U p := hs.symm ▸ hp
  have mem : s.pt ∈ A.C.U (p,i) := ⟨(R27Step66.backOpen m D p _).mpr hx,hi⟩
  have pole : Old.line.v (b y A.C (p,i)) = -1 :=
    (congrArg Old.line.v (neutral m D E ex p i)).trans v
  have vanish := vanishes A s (p,i) mem pole
  refine ⟨z,st,zero,⟨0,?_⟩,vanish,⟨a,m,supp⟩,?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos j with eq|pos
    · subst j
      rw [degreeZero z s Origin62.legal]
    exact (vanish j pos).le.trans (Nat.zero_le _)
  intro n
  let t := Classical.choice (Trace.history Origin62.legal path)
  obtain ⟨k,hk,h,_⟩ := arbitrarilyLarge y hy t n
  exact ⟨k,hk,h,tails f Origin62.legal y hy path k h (everyLevel f Origin62.legal k).1⟩
end Control

section Algebra
open Polynomial
variable {f v w : R}
theorem noSection (hf : ∀ z, 0 ≤ integerEvaluation f z) (sec : SectionAtGrid f) : False := by
  obtain ⟨P,Q,a,z,hp,hq,g⟩ := sec
  obtain ⟨u,hu,U⟩ := Seat54.clearOne (P.comp (C a - X))
  obtain ⟨v,hv,V⟩ := Seat54.clearOne (Q.comp (C a - X))
  obtain ⟨M,hM⟩ := exists_nat_gt a
  let n := u*v*M
  have hn : a < (n : ℚ) := hM.trans_le (by
    exact_mod_cast (Nat.le_mul_of_pos_left M (Nat.mul_pos hu hv)))
  obtain ⟨i,hi⟩ := U n (dvd_mul_of_dvd_left (dvd_mul_right u v) M)
  obtain ⟨j,hj⟩ := V n (dvd_mul_of_dvd_left (dvd_mul_left v u) M)
  simp only [eval_comp,eval_sub,eval_C,eval_X,sub_zero,hp,hq] at hi hj
  have ge := hf (z.1+i,z.2+j)
  simp only [integerEvaluation,Int.cast_add,← hi,← hj,g] at ge
  exact (sub_neg.mpr hn).not_ge ge

theorem noRuling (op : OpenPencil f) (r : Ruled f) : False := by
  rcases r with e|⟨v,h⟩
  · obtain ⟨w,c⟩ := lineCoordinate (nonconstant op.primitive.1) e.some
    exact op.puncture w (lineOfCoordinate c)
  exact op.ruling v (lineOfCoordinate h)

local notation "extL" => R27Pencil59.extend R27Sector65.L

/-- Project the entire divisibility equation back to the rational plane. -/
theorem algebraicResidue (pv : Prime (extL v)) (p : ℚ[X]) (hp : p ≠ 0)
    (h : v ∣ atBase w p) : ∃ b : ℚ, v ∣ w - MvPolynomial.C b := by
  let i := algebraMap ℚ R27Sector65.L
  have ne : p.map i ≠ 0 := fun e => hp (Polynomial.map_injective i i.injective (by rw [e,Polynomial.map_zero]))
  have div : extL v ∣ eval₂ MvPolynomial.C (extL w) (p.map i) := by
    have d := map_dvd extL h
    have ee : (extL).comp (MvPolynomial.C (σ := Fin 2)) = MvPolynomial.C.comp i := by
      apply RingHom.ext
      intro a
      change MvPolynomial.map i (MvPolynomial.C a) = MvPolynomial.C (i a)
      rw [MvPolynomial.map_C]
    change extL v ∣ extL (eval₂ MvPolynomial.C w p) at d
    rw [R27Pencil59.rebase,ee] at d
    rw [eval₂_map]
    exact d
  obtain ⟨c,hc⟩ := splitDivisor pv _ _ ne div
  simpa only [map_zero,sub_zero] using
    (projectResidue (L := R27Sector65.L) v w 0 c (by simpa only [map_zero,sub_zero] using hc))

theorem geomFibre (pv : Prime (extL v)) : Fibre v X := by
  unfold Fibre
  rw [baseX]
  refine ⟨fun e => pv.ne_zero (by rw [e,map_zero]), fun u => pv.not_isUnit (u.map extL),?_⟩
  intro w P dv ne
  let I := Ideal.span ({v} : Set R)
  let π := Ideal.Quotient.mk I
  let j := π.comp (MvPolynomial.C (σ := Fin 2))
  have test (x : R) : v ∣ x ↔ π x = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have comm : π.comp (atBase v) = j.comp (evalRingHom 0) := by
    ext
    · simp [j]
    · simp [(test _).mp dvd_rfl]
  have d : v ∣ atBase w (P.map (evalRingHom 0)) := by
    apply (test _).mpr
    have eq := (test _).mp dv
    unfold atPair at eq
    rw [coe_eval₂RingHom,hom_eval₂,comm] at eq
    unfold atBase
    rw [coe_eval₂RingHom,hom_eval₂,eval₂_map]
    exact eq
  obtain ⟨b,hb⟩ := algebraicResidue pv _ (mt (axisKernel P).mp ne) d
  exact ⟨C b,by rwa [baseC]⟩

theorem cancelAxis (pw : Prime (extL w)) (freeAxis : ∀ b : ℚ, ¬ w ∣ v - MvPolynomial.C b)
    (k : ℕ) (a : R) (gen : ∃ P : Split55.Bi, atPair v w P = w^k * a) :
    ∃ P : Split55.Bi, atPair v w P = a := by
  have nw : w ≠ 0 := fun e => pw.ne_zero (by rw [e,map_zero])
  induction k with
  | zero => simpa using gen
  | succ k ih =>
    obtain ⟨P,hp⟩ := gen
    rw [pow_succ',mul_assoc] at hp
    obtain ⟨Q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := 0)
    have eq := congrArg (atPair v w) hq
    rw [map_zero,sub_zero] at eq
    rw [map_sub,pairC,map_mul,pairX,hp] at eq
    have d : w ∣ atBase v (P.eval 0) := by
      rw [← sub_sub_cancel (w * (w^k * a)) (atBase v (P.eval 0)),eq]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have val : P.eval 0 = 0 := by
      by_contra ne
      obtain ⟨b,hb⟩ := algebraicResidue pw _ ne d
      exact freeAxis b hb
    rw [val,map_zero,sub_zero] at eq
    exact ih ⟨Q,mul_left_cancel₀ nw eq.symm⟩

theorem lineFromAxes (pv : Prime (extL v)) (pw : Prime (extL w))
    (freeAxis : ∀ b : ℚ, ¬ w ∣ v - MvPolynomial.C b) (inv : LaurentInverse v w) :
    Line v w := by
  obtain ⟨k,gen⟩ := inv
  refine ⟨X^k,pow_ne_zero _ X_ne_zero,fun i => ?_,fun h hh dvd => ?_⟩
  · rw [map_pow,baseX]
    apply cancelAxis pw freeAxis k
    obtain ⟨P,hP⟩ := gen i
    exact ⟨P,by rw [hP,mul_pow,mul_comm (v^k),mul_assoc]⟩
  have axis := geomFibre pv
  have assoc := hh.associated_of_dvd irreducible_X (hh.prime.dvd_of_dvd_pow dvd)
  have ha := Associated.map (atBase v) assoc
  exact ⟨ha.ne_zero_iff.mpr axis.1,mt ha.isUnit_iff.mp axis.2.1,
    fun x P rel nz => by
      obtain ⟨b,hb⟩ := axis.2.2 x P (ha.dvd_iff_dvd_left.mp rel)
        (mt (Associated.map C assoc).dvd_iff_dvd_left.mpr nz)
      exact ⟨b,ha.dvd_iff_dvd_left.mpr hb⟩⟩

/-- Of two axes take the one with smaller total degree as the base.
If the other contracts it, the product is a forbidden composite. -/
theorem uncontracted (reg : R27Classification58.Regular f)
    {β c : ℚ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : c ≠ 0)
    (eq : f = product β c v w m n) (pv : Prime (extL v)) (pw : Prime (extL w))
    (le : v.totalDegree ≤ w.totalDegree) : ∀ b : ℚ, ¬ w ∣ v - MvPolynomial.C b := by
  rintro b ⟨q,hq⟩
  have nw : w ≠ 0 := fun h => pw.ne_zero (by rw [h,map_zero])
  have nz : q ≠ 0 := by
    intro z
    rw [z,mul_zero,sub_eq_zero] at hq
    rw [hq] at pv
    by_cases e : b = 0
    · exact pv.ne_zero (by rw [e,map_zero,map_zero])
    exact pv.not_isUnit (((isUnit_iff_ne_zero.mpr e).map MvPolynomial.C).map extL)
  have l : (v - MvPolynomial.C b).totalDegree ≤ w.totalDegree := by
    rw [sub_eq_add_neg,← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simpa using le)
  rw [hq,MvPolynomial.totalDegree_mul_of_isDomain nw nz] at l
  let a := q.coeff 0
  have qa : q = MvPolynomial.C a := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have na : a ≠ 0 := fun z => nz (by rw [qa,z,map_zero])
  let p : ℚ[X] := C a * X + C b
  have dp : p.natDegree = 1 := by
    unfold p
    rw [natDegree_add_C,natDegree_C_mul na,natDegree_X]
  have np : p ≠ 0 := fun e => by rw [e,natDegree_zero] at dp; contradiction
  have val : atBase w p = v := by
    unfold p
    rw [map_add,map_mul,baseX,baseC,baseC,mul_comm,← qa,← hq,sub_add_cancel]
  apply reg.2 w (C β + C c * (p^m * X^n))
  · rw [natDegree_C_add,natDegree_C_mul hc,natDegree_mul (pow_ne_zero m np)
      (pow_ne_zero n X_ne_zero),natDegree_pow,dp,natDegree_X_pow,mul_one]
    omega
  rw [eq,product,map_add,map_mul,map_mul,map_pow,map_pow,baseC,baseC,baseX,val,mul_assoc]

theorem noTorus (op : OpenPencil f) (np : ¬ParityLevels f)
    (mult : Multiplicative f) (tor : Torus f) : False := by
  obtain ⟨chart⟩ := chartOfGeneric mult
  obtain ⟨b,m,n,hm,hn,cop,pair,away⟩ := chart.classified
  rcases supportDescent op.primitive.1 hm hn pair (fun _ => uniqueValue hm hn away) with
    ⟨v,w,β,c,hc,eq,p,q,ne⟩|⟨h,ex⟩
  · rcases le_total v.totalDegree w.totalDegree with le|le
    · exact op.split v w (lineFromAxes p q
        (uncontracted op.primitive hm hn hc eq p q le) (tor v w β c m n hm hn hc eq p q ne))
        β c hc m n hn eq
    have sym : f = product β c w v n m := by rw [eq,product,product]; ring
    exact op.split w v (lineFromAxes q p
      (uncontracted op.primitive hn hm hc sym q p le)
      (tor w v β c n m hn hm hc sym q p (fun e => ne e.symm))) β c hc n m hm sym
  subst n
  have one : m = 1 := by simpa [Nat.Coprime] using cop
  subst m
  obtain ⟨F,field,alg,gal,char,β,c,U,V,hc,eq,ne,perm,swap⟩ := ex
  rw [pow_one] at eq
  exact np (exchangeSieve hc eq ne perm swap).1
end Algebra

theorem escapeOfAlternatives (tails : Tails) (cases : Alternatives tails) : Escape tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low lin
  obtain ⟨m,h⟩ := cases cap f hf ns ng np nb nm cl gi cmp sm neg low
  have small : ¬(Meeting.A z t m).big := fun big =>
    (growthTest z t hd).mp ((generalBig z t hd m.regular).mp big) lin
  have op := R27Classification58.classify hf ns np
  rcases h ((fixedIffSmall (Meeting.A z t m) hd).mpr small) with p|r|⟨mult,tor⟩
  · exact noSection hf p
  · exact noRuling op r
  exact noTorus op np mult tor

end R27Tails67
end
