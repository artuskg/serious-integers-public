import R27Adjoint69Marks
import R27Marks69
import R27Balance69

noncomputable section
namespace Maps70Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting)
open R27Adjoint69 R27Adjoint69Marks
open R27Composed67 (intoRat)
open R27Intersection68 (Numerical realized)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500
open Polynomial
local instance ratAlg70 (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

/-- Coordinates live over L(t), with a second, independent rational variable.
The base equation fixes t. No field inverse, ring map, or lifted unit is supplied. -/
abbrev ci70 := algebraMap L[X] Kt
abbrev coeff70 : L →+* RatFunc Kt := (intoRat.comp C).comp (ci70.comp C)
abbrev at70 (x : Fin 2 → RatFunc Kt) := MvPolynomial.eval₂Hom coeff70 x

def Equation (f : R) (x : Fin 2 → RatFunc Kt) : Prop :=
  at70 x (extend L f) = intoRat (C (ci70 X))

def Param (f : R) : Prop :=
  ∃ x : Fin 2 → RatFunc Kt, Equation f x ∧ (∃ i, 0 < (x i).intDegree) ∧
    ∀ i, R27Log68.FiniteOK X (x i)

/-- A field cover alone on the one-mark branch. Its parameter need not
be regular, have a pole at infinity, or generate the image field. -/
def Single {f : R} {Y : Seat59.Fixed f} (P : Extension Y) (tr : Transcendental ℚ f) : Prop :=
  letI := (P.finite tr).fintype
  (∑ x : R27Log68.Mark P, R27Log68.weight P x) = 1 ∧
    Nonempty (R27Pencil59.K →ₐ[E f] RatFunc (E f))

/-- One connected map before testing presentations. No prime-level assumption. -/
def Geometry {f : R} {Y : Seat59.Fixed f} (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, ∃ h : Numerical p,
    (∀ x, R27Transverse67.PrincipalPair p (realized p h).frame x) →
      ∃ d : R27Balance69.Connected.Data p P,
        Nonempty (R27Balance69.Connected.MarksData d) ∧ R27Balance69.Connected.Descent d

def Work (tails : Tails) : Prop :=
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
      ¬AdjSection z.y →
      (∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j) →
      (let A := Meeting.A z t m
       (Composed A → (∀ j l, CostPath hd z.y j l → logSize f.totalDegree ≤ l + 2) →
          Single P (nonconstant (domainRegular f _ ns).1) ∨ Param f) ∧
       (GenericPair A → RigidPole A → Geometry (onMeeting z t m P)))

def Exact : Prop := Maps R27Tails67.tails67
def Reach : Prop := Work R27Tails67.tails67 → Exact
def One : Prop :=
  ∀ {f : R} {T : Tower f} (z : Reached T) (_t : Trace z.y)
    (P : Extension z.fixed) (tr : Transcendental ℚ f),
    R27Classification58.Regular f → Compared P tr → Single P tr → AffineMap f
def Two : Prop := ∀ {f : R}, Param f → AffineMap f ∨ LaurentMap f
def Present : Prop :=
  ∀ {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t),
    let P := onMeeting z t m (pencil target z)
    R27Classification58.Regular f → (∃ i, FixedOrder (Meeting.A z t m) i) →
    Geometry P → Link69 P

def Legal : Prop :=
  let f : R := MvPolynomial.X 0
  Param f ∧
    (let T := assemble further (endGoal R27Tails67.tails67) f Origin62.legal
     ∃ z : Reached T, let t := Classical.choice (Trace.history Origin62.legal z.valid)
     ∃ m : Meeting z t, (∀ i, FixedOrder (Meeting.A z t m) i) ∧
       (∀ j, 0 < j → ∀ Q ∈ (Meeting.A z t m).adj.W j, Q = 0))

def Near : Prop :=
  (∃ x : Fin 2 → RatFunc Kt, Equation (MvPolynomial.X 0) x ∧
      (¬ ∃ i, 0 < (x i).intDegree) ∧ ¬ Function.Injective (at70 x)) ∧
  (ordSize 3 = 2 ∧ logSize 3 = 4+2 ∧ ¬ 4+2 < logSize 3 ∧ ¬ logSize 3 ≤ 3+2) ∧
  (let u := intoRat (X : ℚ[X])
   IntermediateField.adjoin ℚ {u⁻¹} = IntermediateField.adjoin ℚ {u} ∧
      ¬ ∃ p : ℚ[X], intoRat p = u⁻¹) ∧
  (∀ {f : R} (Y : Seat59.Fixed f), 0 < f.totalDegree → Y.big → ¬∃ i, FixedOrder Y i)

def Result : Prop :=
  Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement
def Final : Prop := Exact → TVSpec → Frontier R27Tails67.tails67 →
    Lists R27Tails67.tails67 → Result
def Applied : Prop := Work R27Tails67.tails67 → TVSpec → Frontier R27Tails67.tails67 →
    Lists R27Tails67.tails67 → Result

theorem consume (targetProof : Exact) (tv : TVSpec) (h : Frontier R27Tails67.tails67)
    (l : Lists R27Tails67.tails67) : Result :=
  R27Growth68.application (R27Adjoint69.reduce R27Tails67.tails67
    (R27Adjoint69Marks.lower R27Tails67.tails67 targetProof)) tv h l

#check (consume : Final)
#print R27Adjoint69Marks.Maps
#print Exact
#print Work
#print Legal
#print Near
#print axioms consume
end Maps70Freeze
end
