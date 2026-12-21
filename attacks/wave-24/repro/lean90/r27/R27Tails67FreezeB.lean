import R27Initial66
import R27Step66
import R27Real66
import R27Sector66Places

noncomputable section
namespace R27Tails67.Frozen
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
#check R27Initial66.propagate
#check R27Initial66.descend
#check R27Line65.exactReduction
#check R27Tail65.tails
#print R27Real66.growthTest
#print R27Real66.necessary
#print R27Real66.LinearGrowth
#print R27Real66.Residual
#print R27Sector66.Frontier

def TailGoal : Prop := R27Canonical64.Tails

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

def Direct : Prop :=
  ∀ (_tv : TVSpec) (tails : TailGoal), Frontier tails → Residual tails → PolynomialValues.Statement

def Consumer : Prop :=
  ∀ (tails : TailGoal) (_low : Escape tails) (_tv : TVSpec),
    Frontier tails → Lists tails → PolynomialValues.Statement

def SplitConsumer : Prop :=
  ∀ (tails : TailGoal) (_low : Escape tails) (_tv : TVSpec),
    Along tails → Across tails → Lists tails → PolynomialValues.Statement

def Target : Prop :=
  TailGoal ∧ (∀ tails, Escape tails) ∧ (∀ tails, Degrees tails) ∧
    History ∧ Legal ∧ Near ∧ Quantitative

def Final : Prop :=
  ∀ (_goal : Target) (_tv : TVSpec),
    Frontier _goal.1 → Lists _goal.1 → PolynomialValues.Statement

def Conditional : Prop :=
  ∀ (tails : TailGoal) (_tv : TVSpec),
    Frontier tails → Lists tails → Alternatives tails → PolynomialValues.Statement

#check Target
#print Target
#print TailGoal
#print History
#print Legal
#print Near
#print Quantitative
#print Escape
#print Degrees
#print Along
#print Across
#print Lists
#print Alternatives
#print Direct
#print Consumer
#print SplitConsumer
#print Final
#print Conditional
end R27Tails67.Frozen
end
