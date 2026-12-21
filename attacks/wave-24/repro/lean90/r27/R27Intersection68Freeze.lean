import R27Transverse67Incidence
import R27Composed67

/-! Turn 68. Frozen specification, controls and exact consumers. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

namespace Intersection68Freeze
def Target (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y P => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ p : R27Transverse67.Pair Y, ∃ I : R27Transverse67.Intersection p,
      (∀ x, PrincipalPair p I.frame x) →
        ∃ S : Stein P I, S.ComparesPoints ∧ S.LineChart

def Moving (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ p : R27Transverse67.Pair Y, Nonempty (R27Transverse67.Intersection p)

def Orders : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (p : R27Transverse67.Pair Y),
    ∃ (B : R27Transverse67.Frame p) (a b : Effective Y),
      OrdersAt p B p.u a ∧ OrdersAt p B p.v b

def LocalTest : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (p : R27Transverse67.Pair Y)
      (B : R27Transverse67.Frame p) (x : Y.G.X), ¬PrincipalPair p B x →
    let u := localRead p B p.u x
    let v := localRead p B p.v x
    let J := Ideal.span {r : O x | u ∣ r * v ∨ v ∣ r * u}
    0 < Module.length (O x) (O x ⧸ J) ∧ Module.length (O x) (O x ⧸ J) < ⊤

abbrev x : R := MvPolynomial.X 0
abbrev y : R := MvPolynomial.X 1

/-- Fixed x in (x²,xy), residual pair (x,y) through the origin. -/
def Legal : Prop :=
  IsRelPrime x y ∧ (Ideal.span ({x,y} : Set R)).IsMaximal ∧
  Ideal.span {r : R | x^2 ∣ r * (x*y) ∨ x*y ∣ r * x^2} = Ideal.span {x,y} ∧
  Module.length R (R ⧸ Ideal.span ({x,y} : Set R)) = 1

/-- Both raw coefficients vanish at the origin but the residual ideal is the unit ideal. -/
def Near : Prop :=
  MvPolynomial.eval ![(0:ℚ),0] x = 0 ∧ MvPolynomial.eval ![(0:ℚ),0] (x*y) = 0 ∧
  Ideal.span {r : R | x ∣ r * (x*y) ∨ x*y ∣ r * x} = ⊤

def Bridge : Prop :=
  ∀ tails : Tails, Target tails → R27Composed67.TransverseInput tails

def Consumer : Prop :=
  ∀ tails : Tails, Target tails → R27Composed67.GeometricInput tails →
    Row27.TVSpec → R27Real66.Residual tails → PolynomialValues.Statement

def Selected : Prop :=
  Target R27Transverse67.tails67 → R27Composed67.GeometricInput R27Composed67.tails67 →
    Row27.TVSpec → R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement

set_option pp.universes true
set_option pp.explicit true
#check R27Transverse67.Work
#print R27Transverse67.Work
#print axioms R27Transverse67.Work
#check R27Transverse67.Intersection
#print R27Transverse67.Intersection
#print axioms R27Transverse67.Intersection
#check R27Transverse67.IncidenceWork
#print R27Transverse67.IncidenceWork
#print axioms R27Transverse67.IncidenceWork
#check R27Composed67.TransverseInput
#print R27Composed67.TransverseInput
#print axioms R27Composed67.TransverseInput
#check Target
#print Target
#print axioms Target
#check Moving
#print Moving
#print axioms Moving
#check Orders
#print Orders
#print axioms Orders
#check LocalTest
#print LocalTest
#print axioms LocalTest
#check Legal
#print Legal
#print axioms Legal
#check Near
#print Near
#print axioms Near
#check Bridge
#print Bridge
#print axioms Bridge
#check Consumer
#print Consumer
#print axioms Consumer
#check Selected
#print Selected
#print axioms Selected
end Intersection68Freeze
end


/- Runtime name inventory for later typed lookups. No declaration is introduced. -/
open Lean Elab Command in
set_option maxHeartbeats 400000000 in
run_cmd do
  let env ← getEnv
  for e in env.header.moduleData, m in env.header.moduleNames do
    let k := m.toString
    unless k.startsWith "Mathlib.RingTheory." || k.startsWith "Mathlib.AlgebraicGeometry." ||
      k.startsWith "Mathlib.LinearAlgebra." || k.startsWith "Mathlib.Order." ||
      k.startsWith "Mathlib.Algebra.MvPolynomial" || k.startsWith "Mathlib.Algebra.GCDMonoid" ||
      k.startsWith "Mathlib.Algebra.Divisibility" || k.startsWith "Mathlib.Algebra.Module" do continue
    for n in e.constNames do
      let s := n.toString
      if s.startsWith "IsDiscreteValuationRing." || s.startsWith "Order.coheight_" ||
        s.startsWith "Module.length" || s.startsWith "Module.finrank_le" ||
        s.startsWith "IsRegularLocalRing." || s.startsWith "IsFiniteLength." ||
        s.startsWith "IsLocalRing.maximalIdeal_" || s.startsWith "Ideal.height_" ||
        s.startsWith "MvPolynomial.ker_" || s.startsWith "IsRelPrime." ||
        s.startsWith "IsLocalization.AtPrime." || s.startsWith "Ideal.Quotient.is" ||
        s.contains "isArtinianRing_iff" || s.contains "isFiniteLength_iff" ||
        s.contains "ringKrullDim_eq" || s.contains "minimalPrimes_finite" ||
        s.contains "height_eq_ringKrullDim" || s.contains "of_isRegularLocalRing" ||
        s.contains "isRegularLocalRing_of" || s.contains "eq_pow_maximalIdeal" ||
        s.contains "fromSpecStalk" || s.contains "span_range_X" ||
        s.contains "isSimpleModule_iff" || s.contains "isSimpleModule_quotient" then
        if !s.startsWith "_private" && !s.contains ".proof_" && !s.contains ".match_" then
          IO.println s!"API {s}"
