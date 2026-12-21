import Marks69Apply

noncomputable section
namespace Degree70Freeze
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

open Polynomial
open R27Log68.Lock (conjugate)

def AtOne (f : R) {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f) : Prop :=
  letI := (P.finite tr).fintype
  let s := ∑ x, weight P x
  ∃ γ : ℕ,
    (2 < 2*γ+s → ¬RigidPole z.fixed) ∧
    (2 < 2*γ+s → signed z τ B P tr = 2*(γ:ℤ) - 2 + (s:ℤ)) ∧
    (γ = 0 → ∀ x : Mark P, RationalPoint P x → (∀ y : Mark P, y = x) →
      SimplePole z τ B P tr x) ∧
    (γ = 0 → s = 2 → R27Marks69.Two.Chart f)

def Target : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    Composed z.fixed →
    let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
    let B := Classical.choice (R27Marks69.anchored z)
    AtOne f z τ B P (nonconstant (domainRegular f _ ns).1)

def Consumer : Prop :=
  R27Marks69.Remaining R27Composed67.tails67 →
    LocalInput R27Composed67.tails67 ∧ GeometricInput R27Composed67.tails67 ∧
    (TransverseInput R27Composed67.tails67 → R27Sector66.Frontier R27Composed67.tails67 ∧
      (Row27.TVSpec → R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement))

def Final : Prop :=
  Target → TransverseInput R27Composed67.tails67 → Row27.TVSpec →
    R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement

/-- A pole filtration over the actual parameter field. -/
def Window {f : R} {Y : Seat59.Fixed f} (P : Extension Y) (tr : Transcendental ℚ f)
    (d : LocalMarks P tr) (k : Mark P → ℤ) : Submodule (E f) R27Pencil59.K :=
  (toField f).toLinearMap.range ⊓ ⨅ x, Poles.step d x (-k x)

def IndexBound : Prop :=
  ∀ {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f),
    0 < f.totalDegree → Regular f →
    letI := (P.finite tr).fintype
    let d := marks z τ B P tr
    ∃ γ : ℕ, (∀ k : Mark P → ℤ, Module.Finite (E f) (Window P tr d k) ∧
      1 + (∑ x, k x * (weight P x : ℤ)) ≤
        (Module.finrank (E f) (Window P tr d k) : ℤ) + γ) ∧
      (∃ k : Mark P → ℤ, ∀ l ≥ k,
        1 + (∑ x, l x * (weight P x : ℤ)) =
          (Module.finrank (E f) (Window P tr d l) : ℤ) + γ) ∧
      (γ = 0 → ∀ x : Mark P, SimplePole z τ B P tr x)

open Marks69Apply.Shear in
def Legal : Prop :=
  let h : 1 < 3 := by decide
  let P := family 3 h
  AtOne (Marks69Apply.Shear.f 3) (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) ∧
    ∀ s t : ℝ, s < t → ¬ArcPair s t (liftRat (Marks69Apply.Shear.f 3))

def TwoTests : Prop :=
  let q := conjugate
  let e := Module.finrank Kt (AdjoinRoot q)
  let l := Module.finrank Kt (AdjoinRoot (X : Kt[X]))
  let r := Module.finrank Kt (AdjoinRoot (X - C 1 : Kt[X]))
  Irreducible q ∧ e = 2 ∧ l = 1 ∧ r = 1 ∧ e = l+r ∧
    (1 / intoRat (q^2)).intDegree + 2*(e : ℤ) = 0 ∧
    (1 / intoRat (q^2)).intDegree + 2 ≠ 0

def Near : Prop :=
  let q := conjugate
  let w := intoRat (X^4) / intoRat (q^2)
  let bad := intoRat (X^5) / intoRat (q^2)
  w.intDegree = 0 ∧ FiniteOK q bad ∧ bad.intDegree = 1 ∧
    ¬ (2 < 2*(0:ℕ)+2) ∧ 2*(0:ℤ)-2+2 = 0 ∧
    ¬ (∃ γ : ℕ, (2 < 2*γ+2 → (0:ℤ) = 2*(γ:ℤ)-2+2) ∧ (γ = 0 → False))

set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
#check AtOne
#print AtOne
#print axioms AtOne
#check R27Marks69.RemainingAt
#print R27Marks69.RemainingAt
#print axioms R27Marks69.RemainingAt
#check Target
#print Target
#print axioms Target
#check R27Marks69.Remaining
#print R27Marks69.Remaining
#print axioms R27Marks69.Remaining
#check IndexBound
#print IndexBound
#print axioms IndexBound
#check Legal
#print Legal
#print axioms Legal
#check TwoTests
#print TwoTests
#print axioms TwoTests
#check Near
#print Near
#print axioms Near
#check Consumer
#print Consumer
#print axioms Consumer
#check Final
#print Final
#print axioms Final
#check R27Marks69.selected
#print R27Marks69.selected
#print axioms R27Marks69.selected
#check inputOfLocal
#print inputOfLocal
#print axioms inputOfLocal
#check R27Composed67.frontier
#print R27Composed67.frontier
#print axioms R27Composed67.frontier
#check R27Composed67.finalApplication
#print R27Composed67.finalApplication
#print axioms R27Composed67.finalApplication
end Degree70Freeze
end
