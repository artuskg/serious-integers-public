import R27Canonical64Targets
import R27Canonical64
noncomputable section
namespace R27Canonical64.Driver
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
theorem legalCase : Frozen.Legal := linear
theorem nearMiss : Frozen.Near := blocked
theorem consumer : Frozen.Consumer := applicationAtLine

theorem nonvacuous :
    let f : BinaryPolynomial := MvPolynomial.X 0
    let x := (projective61 f Origin62.legal).1
    ∃ y : State f, ∃ hy : free y,
      ∃ path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) x y,
        let t := Classical.choice (Trace.history Origin62.legal path)
        step x y 1 1 ∧ ∀ n : ℕ, ∃ r > n,
          (∀ i, r ∉ exceptions y hy t i) ∧ f-r ≠ 0 ∧
          HasSimpleNormalCrossings (Seat59.divisor y.G.base f r) := by
  intro f x
  obtain ⟨_,_,_,⟨a⟩,next⟩ := linear
  obtain ⟨y,_,_,st,_,hy,path,_⟩ := next a
  refine ⟨y,hy,path,st,fun n => ?_⟩
  obtain ⟨r,gt,good,snc⟩ := arbitrarilyLarge y hy (Classical.choice
    (Trace.history Origin62.legal path)) n
  exact ⟨r,gt,good,(everyLevel f Origin62.legal r).1,snc⟩

theorem goal : Frozen.Goal := reached
theorem atLevels : Frozen.AtLevels := allLevels

theorem reflexive (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    let x := (projective61 f hn).1
    Nonempty (Trace x) ∧ Canonical x.G.π (K x) ∧ ¬ free x :=
  ⟨Trace.history hn (Successor.begins hn),canonical _,origin_obstruction f hn⟩

theorem throughStep :
    let f : BinaryPolynomial := MvPolynomial.X 0
    let x := (projective61 f Origin62.legal).1
    Nonempty (Centre x) ∧
    ∀ a : Centre x, ∃ (y : State f) (m : Modification a y), Nonempty (Presentation a m) ∧
      step x y 1 1 ∧ mass y = 0 ∧ Canonical y.G.π (K y) ∧
      ∃ hy : free y, ∃ path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) x y,
        let t := Classical.choice (Trace.history Origin62.legal path)
        t.pt = eta y (oldIndex y t) ∧ ∀ n : ℕ, ∃ r > n,
          (∀ i, r ∉ exceptions y hy t i) ∧
          IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) ∧
          ∃ F : LocalFrames (logLine y.G f r), ∀ z, Nonempty
            (SheafOfModules.over (logLine y.G f r) (F.U z) ≅ SheafOfModules.unit _) := by
  intro f x
  obtain ⟨_,_,_,pos,next⟩ := linear
  refine ⟨pos,fun a => ?_⟩
  obtain ⟨y,m,p,st,z,hy,path,old⟩ := next a
  let t := Classical.choice (Trace.history Origin62.legal path)
  obtain ⟨_,_,_,_,family⟩ := allLevels f Origin62.legal y hy path
  refine ⟨y,m,p,st,z,canonical y,hy,path,old,fun n => ?_⟩
  obtain ⟨r,gt,good,_⟩ := arbitrarilyLarge y hy t n
  exact ⟨r,gt,good,family r good (everyLevel f Origin62.legal r).1⟩

theorem finalApplication (tv : Row27.TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails)))
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv tails sectors planes


/- For each actual centre both incidence rings retain a regular exceptional
parameter. Both Jacobian identities hold before localizing at that parameter. -/
section Incidence
open scoped nonZeroDivisors
open Successor63 IsLocalRing

def ChartLaw {A : Type} [CommRing A] (u v : A) : Prop :=
  let B := Successor63.Chart u v
  let a := incl u v u
  let c := incl u v v
  let t := Ideal.Quotient.mk (Successor63.rel u v) Polynomial.X
  a ∈ B⁰ ∧ a*t = c ∧
  ∀ (M N : Type) [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (d : B → M), (∀ r s, d (r*s) = r • d s + s • d r) →
    ∀ b : M →ₗ[B] M →ₗ[B] N, (∀ z, b z z = 0) →
      b (d a) (d c) = a • b (d a) (d t) ∧ b (d c) (d a) = (-a) • b (d a) (d t)

theorem incidence {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (dim : ringKrullDim A = 2) (u v : A) (gen : maximalIdeal A = Ideal.span {u,v}) :
    ChartLaw u v := by
  obtain ⟨ne,reg⟩ := Successor63.regular_pair dim gen
  have eq := Successor63.rel_zero u v
  refine ⟨Successor63.chart_regular ne reg,eq,?_⟩
  intro M N _ _ _ _ d prod b alt
  exact ⟨Jacobian.forward d prod b alt eq,Jacobian.reverse d prod b alt eq⟩

theorem bothCharts {f : BinaryPolynomial} {x : State f} (a : Centre x) :
    ∃ u v : O a.pt, maximalIdeal (O a.pt) = Ideal.span {u,v} ∧
      ChartLaw u v ∧ ChartLaw v u := by
  have := x.G.proper
  have := x.G.integral
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨u,v,h,_,_⟩ := Successor63.parameters a
  have dim := Point.dimension a
  exact ⟨u,v,h,incidence dim u v h,incidence dim v u (h.trans Ideal.span_pair_comm)⟩

/-- The explicit chart quotient on coefficient triples. Its differential
relation is killed, and is the whole kernel, even over the exceptional fibre. -/
theorem chartCoefficients {A : Type} [CommRing A] (u t : A) :
    let read := fun z : A × A × A => (z.1 + z.2.1*t,z.2.2 + z.2.1*u)
    let reln := fun c : A => (c*t,-c,c*u)
    Function.Injective reln ∧ Function.Surjective read ∧
      ∀ z, read z = (0,0) ↔ ∃ c, z = reln c := by
  intro read reln
  constructor
  · intro c d e
    exact neg_injective (congrArg (fun z : A × A × A => z.2.1) e)
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(a,0,b),by simp [read]⟩
  rintro ⟨a,b,c⟩
  simp only [read,reln,Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨-b,by linear_combination h,by simp,by linear_combination k⟩
  rintro ⟨d,rfl,rfl,rfl⟩
  constructor <;> ring

end Incidence

end R27Canonical64.Driver
