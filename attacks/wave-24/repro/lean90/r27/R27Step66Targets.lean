import R27Line65

noncomputable section
namespace R27Step66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64 R27Line65
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper IntegralPlane.op Seat58.Base.openPlane
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

namespace Frozen

def Step : Prop :=
  ∀ {f : BinaryPolynomial} {hn : 0 < f.totalDegree}
    {x y : State f} {a : Centre x} (m : Modification a y) (pres : Nonempty (Presentation a m))
    {D : Net x.G.Y} {E : Net y.G.Y} {b : ℕ} (prior : Built hn x D) (hb : Incident a b)
    (he : Represents m E) (plane : y.G.u.opensRange ≤ E.U E.o),
    let _next := Built.next m pres prior hb he plane
    LocalTest x (fixed x) (D.back x.G.j) →
      LocalTest y (fixed y) ((advance m D E b).back y.G.j)

def Legal : Prop :=
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f Origin62.legal).1
  let D := IntegerPlane.twist f.totalDegree
  ¬ free x ∧ Built Origin62.legal x D ∧
    ∃ (a : Centre x) (y : State f) (m : Modification a y) (E : Net y.G.Y) (b : ℕ),
      Nonempty (Presentation a m) ∧ Incident a b ∧ Represents m E ∧
      y.G.u.opensRange ≤ E.U E.o ∧ Built Origin62.legal y (advance m D E b) ∧
      ∃ (z : y.G.X) (e : O z), m.g z = a.pt ∧ e ∈ (O z)⁰ ∧ ¬ IsUnit e ∧
        idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e}

def Near : Prop :=
  (∀ {f : BinaryPolynomial} {x : State f} (a : Centre x), ¬ Incident a 0) ∧
  (∀ {f : BinaryPolynomial} {x : State f}, free x → ¬ Nonempty (Centre x)) ∧
  (∀ (R : Type) [CommRing R] (e : R), ¬ IsUnit e → ¬ ∃ t : R, t * e = 1)

def Consumer : Prop :=
  Step → ∀ {f : BinaryPolynomial} {hn : 0 < f.totalDegree}
    {x y : State f} {a : Centre x} (m : Modification a y) (pres : Nonempty (Presentation a m))
    {D : Net x.G.Y} {E : Net y.G.Y} {b : ℕ} (prior : Built hn x D) (hb : Incident a b)
    (he : Represents m E) (plane : y.G.u.opensRange ≤ E.U E.o),
    let _next := Built.next m pres prior hb he plane
    LocalTest x (fixed x) (D.back x.G.j) →
    Built hn y (advance m D E b) ∧
    LocalTest y (fixed y) ((advance m D E b).back y.G.j) ∧
    Nonempty (fixed y ≅ ((advance m D E b).back y.G.j).L)

#check Built.next
#check Step
#check Legal
#check Near
#check Consumer

end Frozen
end R27Step66
end
