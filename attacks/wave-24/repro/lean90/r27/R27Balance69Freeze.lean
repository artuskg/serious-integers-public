import R27Intersection68
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

namespace Balance69Lock
def Target (tails : Tails) : Prop :=
  NumericalWork tails ∧ ConnectedWork tails

def Integrated (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ p : R27Transverse67.Pair Y,
      let a := (members p).first
      let b := (members p).second
      ∃ e : Divisor Y → ℤ, (∀ C, diff a b C * e C = gap a b C) ∧
        (∀ C, diff a b C ∣ gap a b C) ∧ diagonal a b e = e ∧ Estimate a e

def BranchTest : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (C D : Divisor Y), C ≠ D →
    ∀ x : Y.G.X, x ≤ C.val →
    ∃ t : O x, branch D x = Ideal.span {t} ∧
      Function.Injective (fun a : O x ⧸ branch C x => Ideal.Quotient.mk (branch C x) t * a) ∧
      Function.Exact (fun a : O x ⧸ branch C x => Ideal.Quotient.mk (branch C x) t * a)
        (Ideal.Quotient.factor (show branch C x ≤ branch C x ⊔ branch D x from le_sup_left)) ∧
      Function.Surjective
        (Ideal.Quotient.factor (show branch C x ≤ branch C x ⊔ branch D x from le_sup_left))

def Sections : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (A : Effective Y) (n : ℕ) (q : FF Y),
    poleBound A n q ↔ ∀ x : Y.G.X, ∀ t ∈
      (n • A).prod (fun D m => (branch D x)^m),
      regularAt x (q * atG (Y := Y) x t)

def PlaneSquare : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} {p : R27Transverse67.Pair Y}
    {P : Extension Y} {I : R27Transverse67.Intersection p} (S : Stein P I) (v : R),
    IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter} →
    ∃ (b : T ≃+* R27Fibre60.E v) (i : sp (FibreRing v) ⟶ genericLeaf P S.map),
      (∀ H : Polynomial ℚ, ((b (rationalInc H) : R27Fibre60.E v) : R27Pencil59.K) =
        Polynomial.aeval S.parameter H) ∧
      IsPullback (spMap (j v)) i Y.G.base.ι (pullback.fst S.map (eta P)) ∧
      i ≫ pullback.snd S.map (eta P) = spMap ((scalar v).comp b.toRingHom) ∧
      IsOpenImmersion i

/-- Three columns, including a neutral one. The nonzero entries of the
    difference vector are allowed to have a common factor. -/
def Legal : Prop :=
  ∃ e : ℤ, (1 - 3) * e = 0*3 - 2*3 ∧ (2 - 0) * e = 3*3 - 1*3 ∧
    (0 - 0) * e = (3*4+0*4) - (1*4+2*4) ∧
    (∀ n : ℤ, 2 * (3*n^2 + n + 1) ≥ (3+3)*n^2 + 2*n)
def Near : Prop :=
  (¬ (0 : ℤ) ∣ (3*4+0*3) - (1*4+2*3)) ∧ (¬ (1 - 3 : ℤ) ∣ 0*3 - 1*3) ∧
    (∃ r : ℚ, (1 - 3)*r = 0*3 - 1*3)

def Assemble : Prop :=
  ∀ tails : Tails, Target tails → R27Transverse67.IncidenceWork tails
def Final : Prop :=
  Target R27Transverse67.tails67 →
    R27Composed67.GeometricInput R27Composed67.tails67 → Row27.TVSpec →
    R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement
end Balance69Lock
end

set_option pp.universes true
set_option pp.explicit true
#check Balance69Lock.Target
#print Balance69Lock.Target
#print axioms Balance69Lock.Target
#check Balance69Lock.Integrated
#print Balance69Lock.Integrated
#print axioms Balance69Lock.Integrated
#check Balance69Lock.BranchTest
#print Balance69Lock.BranchTest
#print axioms Balance69Lock.BranchTest
#check Balance69Lock.Sections
#print Balance69Lock.Sections
#print axioms Balance69Lock.Sections
#check Balance69Lock.PlaneSquare
#print Balance69Lock.PlaneSquare
#print axioms Balance69Lock.PlaneSquare
#check Balance69Lock.Legal
#print Balance69Lock.Legal
#print axioms Balance69Lock.Legal
#check Balance69Lock.Near
#print Balance69Lock.Near
#print axioms Balance69Lock.Near
#check Balance69Lock.Assemble
#print Balance69Lock.Assemble
#print axioms Balance69Lock.Assemble
#check Balance69Lock.Final
#print Balance69Lock.Final
#print axioms Balance69Lock.Final
#check R27Transverse67.Work
#print R27Transverse67.Work
#print axioms R27Transverse67.Work
#check R27Intersection68.NumericalWork
#print R27Intersection68.NumericalWork
#print axioms R27Intersection68.NumericalWork
#check R27Intersection68.ConnectedWork
#print R27Intersection68.ConnectedWork
#print axioms R27Intersection68.ConnectedWork
#check R27Intersection68.Numerical
#print R27Intersection68.Numerical
#print axioms R27Intersection68.Numerical
#check R27Intersection68.Estimate
#print R27Intersection68.Estimate
#print axioms R27Intersection68.Estimate
#check R27Transverse67.Stein
#print R27Transverse67.Stein
#print axioms R27Transverse67.Stein
#check R27Intersection68.Comparison.GenericSquare
#print R27Intersection68.Comparison.GenericSquare
#print axioms R27Intersection68.Comparison.GenericSquare
#check R27Intersection68.Chart.AffineLeaf
#print R27Intersection68.Chart.AffineLeaf
#print axioms R27Intersection68.Chart.AffineLeaf
#check R27Intersection68.incidenceWork
#print R27Intersection68.incidenceWork
#print axioms R27Intersection68.incidenceWork
#check R27Intersection68.strongestSelected
#print R27Intersection68.strongestSelected
#print axioms R27Intersection68.strongestSelected
