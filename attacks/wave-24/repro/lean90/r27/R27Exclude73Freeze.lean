import R27Marked71Apply
import R27Reached71

noncomputable section
namespace R27Exclude73Freeze
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 R27Marked71
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

/- The choice occurs once, before any of the geometric or section guards. -/
def Target : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    ¬ Composed z.fixed

theorem pinned : Target = R27Marked71Apply.Exclusion := rfl

theorem tests (h : Target) : Degree70Apply.Tests :=
  R27Marked71Apply.obstruction.mpr h

theorem consumer (h : Target) (trans : TransverseInput R27Composed67.tails67)
    (tv : TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Marked71Apply.original (tests h) trans tv planes

/- The two specializations change just the disjunction. -/
def OnHorizontal : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    HorizontalCase z.fixed → ¬ Multiplicative f →
    ¬ Composed z.fixed

def OnRigid : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed → ¬ Multiplicative f →
    ¬ Composed z.fixed

theorem assembleTarget (horizontal : OnHorizontal) (rigid : OnRigid) : Target := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg
  rcases cases with r|h
  · exact rigid s t f hs hd hi hu ns arc cl gi cmp sm miss small res r neg
  exact horizontal s t f hs hd hi hu ns arc cl gi cmp sm miss small res h neg

theorem branchConsumer (horizontal : OnHorizontal) (rigid : OnRigid)
    (trans : TransverseInput R27Composed67.tails67) (tv : TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  consumer (assembleTarget horizontal rigid) trans tv planes

/-- These are the divisors of the actual history and anchored atlas.
The condition is asserted uniformly, without requiring chart-index identification. -/
def PositiveFibre {f : R} {T : Blowup60.Tower f} (z : Reached T) : Prop :=
  ∀ (τ : Trace z.y) (B : R27Marks69.Atlas z),
    let D := orders z τ B
    ∃ i : D.I, fixedAt D i ∧ 0 < (D.v i).v (inc (f-(z.fixed.r:R)))

def Exceptional : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed → ¬ Multiplicative f →
    PositiveFibre z → ¬ Composed z.fixed

theorem narrowConsumer (step : Exceptional → Target) (remaining : Exceptional)
    (trans : TransverseInput R27Composed67.tails67) (tv : TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  consumer (step remaining) trans tv planes

section Controls
open R27Marked71Freeze.Conic

/-- A single actual nonrational mark supplies both units and the determinant equation. -/
theorem legal :
    R27Degree70.Frame z τ B P tr ∧
    ∃ x : Mark P, (∀ y : Mark P, y = x) ∧ weight P x = 2 ∧ ¬ RationalPoint P x ∧
      ∃ (p : Parameter d x) (a c : O x.val), IsUnit a ∧ IsUnit c ∧
        embedAt d x a = Poles.axis (maxAxis z τ B P tr x) * embedAt d x p.u ^ 1 ∧
        d.a x * partialAt z τ B P tr x =
          embedAt d x c * embedAt d x p.u * differential d x p a 1 ∧
        differential d x p a 1 ≠ 0 ∧ (d.v x).v (differential d x p a 1) = -2 ∧
        (d.v x).v (partialAt z τ B P tr x) = -1 ∧ ordinary z τ B P tr x = -1 ∧
        (d.v x).v (d.a x) = 0 :=
  ⟨R27Marked71.frame z τ B P tr (reduced _),conicComparison⟩

/-- Weak excess, the frame and ordinary duality all hold. Every proposed budget fails. -/
theorem near :
    letI := (P.finite tr).fintype
    R27Degree70.Stable z τ B P tr 0 ∧ 2 ≤ 2*(0:ℕ) + ∑ x, weight P x ∧
      R27Degree70.Frame z τ B P tr ∧ deg (ordinary z τ B P tr) = -2 ∧
      Duality z τ B P tr (ordinary z τ B P tr) ∧ ¬ R27Degree70.Budget z τ B P tr 0 ∧
      ¬ NumbersAt z τ B P tr 0 := by
  let _ := (P.finite tr).fintype
  obtain ⟨h,w,fr,o,_,du,bad⟩ := conicTests
  exact ⟨h,by rw [w],fr,o,du,bad,
    fun a => bad ((numericIff z τ B P tr regular h fr).mp a).2.2⟩

/-- Test the neighboring integer cutoff on the identical weighted sum.
The positive test at index one deliberately does not assert stability there. -/
theorem boundary :
    letI := (P.finite tr).fintype
    2 = 2*(0:ℕ) + ∑ x, weight P x ∧ ¬ 2 < 2*(0:ℕ) + ∑ x, weight P x ∧
      2 < 2*(0:ℕ) + ((∑ x, weight P x) + 1) ∧ 2 < 2*(1:ℕ) + ∑ x, weight P x ∧
      R27Degree70.Budget z τ B P tr 1 ∧ ¬ R27Degree70.Stable z τ B P tr 1 := by
  let _ := (P.finite tr).fintype
  obtain ⟨h,w,_,_,zero,_⟩ := conicTests
  have pos : 2 < 2*(1:ℕ) + ∑ x, weight P x := by rw [w]; decide
  refine ⟨by rw [w],by rw [w]; decide,by rw [w]; decide,pos,?_,?_⟩
  · exact cheap z τ B P tr hd regular pos zero.le
  intro bad
  exact Nat.zero_ne_one (uniqueIndex z τ B P tr h bad)

/-- Dropping the residue degree loses one condition and one unit of ordinary degree. -/
theorem residue :
    letI := (P.finite tr).fintype
    Fintype.card (Mark P) = 1 ∧ (∑ x, weight P x) = 2 ∧
      (∑ x, ordinary z τ B P tr x) = -1 ∧ deg (ordinary z τ B P tr) = -2 ∧
      (∑ x, ordinary z τ B P tr x) ≠ deg (ordinary z τ B P tr) := by
  let _ := (P.finite tr).fintype
  obtain ⟨x,only,_,_,_⟩ := legal.2
  obtain ⟨_,w,_,o,_⟩ := conicTests
  have un : (Finset.univ : Finset (Mark P)) = {x} := by ext y; simp [only y]
  have count : Fintype.card (Mark P) = 1 := by rw [← Finset.card_univ,un,Finset.card_singleton]
  have wrong : (∑ y, ordinary z τ B P tr y) = -1 := by
    rw [un,Finset.sum_singleton,(conicOrder x).2.1]
  exact ⟨count,w,wrong,o,by rw [wrong,o]; decide⟩

end Controls
end R27Exclude73Freeze
end
