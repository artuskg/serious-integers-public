import R27Balance69
import R27Intersection68Freeze
import R27Intersection68Controls

noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 IsLocalRing
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] R27Intersection68.rat
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 240000

namespace Trace70Lock

def Trace (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ C : Divisor Y, R27Balance69.ProperTrace C

def Target (tails : Tails) : Prop :=
  Trace tails ∧ R27Balance69.Cohomology tails

def Uniform (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∃ H : CurveIndex Y, Nonempty (SurfaceIndex H) ∧
    (∀ A B : Effective Y, Shift A B →
      (∀ C, diff A B C * selfDegree H C = gap A B C) ∧
      Reciprocity A B ∧ diagonal A B (selfDegree H) = selfDegree H) ∧
    ∀ p : R27Transverse67.Pair Y,
      Estimate (members p).first (selfDegree H) ∧ Numerical p

def Weighted : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (C : Divisor Y) (A : Effective Y), A C = 0 →
    away A C = (↑(∑ᶠ x, mass (Y := Y) (fun z => branch C z ⊔ lineIdeal A z) x) : ℤ)

def CurveLaw : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f}, (∀ C : Divisor Y, ProperTrace C) ↔
    ∀ b : Divisor Y → ℤ, ∃ H : CurveIndex Y, ∀ C, H.chi C 0 = b C

def Legal : Prop :=
  Intersection68Freeze.Legal ∧
    (∃ e : ℤ, (0 - 0) * e = (1*2 + 1*2) - (2*2) ∧
      (3-1) * e = 1*2 + 1*2) ∧
    (∀ {f : R} (Y : Seat59.Fixed f), ∃ C D : Divisor Y, C ≠ D ∧ 0 < meet D C ∧
      Shift (unitCurve D) (unitCurve D) ∧ diff (unitCurve D) (unitCurve D) C = 0 ∧
      gap (unitCurve D) (unitCurve D) C = 0)

def Near : Prop :=
  Intersection68Freeze.Near ∧ Module.length R (R ⧸ R27Intersection68Controls.tangentIdeal) = 2 ∧
    ¬ (0 : ℤ) ∣ (1*2 + 1*2) - (2*1)

def Recovered : Prop :=
  NumericalWork R27Transverse67.tails67 → ConnectedWork R27Transverse67.tails67 →
  R27Composed67.GeometricInput R27Composed67.tails67 → Row27.TVSpec →
  R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement

def Final : Prop :=
  Target R27Transverse67.tails67 → R27Balance69.Geometry R27Transverse67.tails67 →
  R27Composed67.GeometricInput R27Composed67.tails67 → Row27.TVSpec →
  R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement
end Trace70Lock

#check (@R27Intersection68.simultaneous : Intersection68Freeze.Orders)
#check (@R27Intersection68.localLength : Intersection68Freeze.LocalTest)
#check (@R27Intersection68Controls.legal : Intersection68Freeze.Legal)
#check (@R27Intersection68Controls.near : Intersection68Freeze.Near)
#check (@R27Intersection68Controls.strongestSelected : Trace70Lock.Recovered)
#check (@R27Intersection68.strongestSelected : Trace70Lock.Recovered)
#check (@R27Balance69.strongestSelected : R27Balance69.Cohomology R27Transverse67.tails67 →
  R27Balance69.Geometry R27Transverse67.tails67 →
  R27Composed67.GeometricInput R27Composed67.tails67 → Row27.TVSpec →
  R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement)
end

set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
#check Trace70Lock.Trace
#print Trace70Lock.Trace
#print axioms Trace70Lock.Trace
#check Trace70Lock.Target
#print Trace70Lock.Target
#print axioms Trace70Lock.Target
#check Trace70Lock.Uniform
#print Trace70Lock.Uniform
#print axioms Trace70Lock.Uniform
#check Trace70Lock.Weighted
#print Trace70Lock.Weighted
#print axioms Trace70Lock.Weighted
#check Trace70Lock.CurveLaw
#print Trace70Lock.CurveLaw
#print axioms Trace70Lock.CurveLaw
#check Trace70Lock.Legal
#print Trace70Lock.Legal
#print axioms Trace70Lock.Legal
#check Trace70Lock.Near
#print Trace70Lock.Near
#print axioms Trace70Lock.Near
#check Trace70Lock.Recovered
#print Trace70Lock.Recovered
#print axioms Trace70Lock.Recovered
#check Trace70Lock.Final
#print Trace70Lock.Final
#print axioms Trace70Lock.Final
#check R27Transverse67.Work
#print R27Transverse67.Work
#print axioms R27Transverse67.Work
#check R27Balance69.Shift
#print R27Balance69.Shift
#print axioms R27Balance69.Shift
#check R27Balance69.ProperTrace
#print R27Balance69.ProperTrace
#print axioms R27Balance69.ProperTrace
#check R27Balance69.Cohomology
#print R27Balance69.Cohomology
#print axioms R27Balance69.Cohomology
#check R27Balance69.Geometry
#print R27Balance69.Geometry
#print axioms R27Balance69.Geometry
#check R27Balance69.CurveIndex
#print R27Balance69.CurveIndex
#print axioms R27Balance69.CurveIndex
#check R27Balance69.SurfaceIndex
#print R27Balance69.SurfaceIndex
#print axioms R27Balance69.SurfaceIndex
#check R27Intersection68.Estimate
#print R27Intersection68.Estimate
#print axioms R27Intersection68.Estimate
#check R27Intersection68.NumericalWork
#print R27Intersection68.NumericalWork
#print axioms R27Intersection68.NumericalWork
#check R27Intersection68.ConnectedWork
#print R27Intersection68.ConnectedWork
#print axioms R27Intersection68.ConnectedWork
