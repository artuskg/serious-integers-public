import R27Marked71

noncomputable section
namespace R27Marked71Apply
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

theorem localApplication {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f)
    {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f)) (x : Mark P) :
    partialAt z τ B P tr x ≠ 0 ∧
      ((marks z τ B P tr).v x).v ((marks z τ B P tr).a x) = ordinary z τ B P tr x + 1 := by
  have pr : Prime (f - (z.fixed.r:R)) := by simpa using primeLevel hs arc z.fixed.r
  exact R27Marked71Freeze.localConsumer localFrame z τ B P tr pr.squarefree x

open R27Marked71Freeze.Conic in
theorem degreeTwoApplication :
    letI := (P.finite tr).fintype
    ∃ x : Mark P, weight P x = 2 ∧ ¬ RationalPoint P x ∧
      partialAt z τ B P tr x ≠ 0 ∧ (d.v x).v (d.a x) = 0 ∧
      deg (ordinary z τ B P tr) = -2 ∧ Duality z τ B P tr (ordinary z τ B P tr) ∧
      ¬ R27Degree70.Budget z τ B P tr 0 := by
  let _ := (P.finite tr).fintype
  obtain ⟨x,_,w,nr,_⟩ := conicComparison
  have c := R27Marked71Freeze.localConsumer localFrame z τ B P tr (reduced _) x
  obtain ⟨_,_,_,g,_,du,cost⟩ := conicTests
  exact ⟨x,w,nr,c.1,(conicOrder x).2.2,g,du,cost⟩

/-- Each guard below is retained. This formulation asks whether the arithmetic
and geometric prefix itself can ever be reached. -/
def Exclusion : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    ¬ Composed z.fixed

theorem obstruction : Degree70Apply.Tests ↔ Exclusion := by
  constructor
  · intro tests s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp
    let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
    let B := Classical.choice (R27Marks69.anchored z)
    have reg := domainRegular f _ ns
    let tr := nonconstant reg.1
    let _ := (P.finite tr).fintype
    obtain ⟨γ,h,_⟩ := stable z τ B P tr (lt_trans (by decide : 0 < 2) hd) reg
    have a := selectedSplit z τ B P tr hs hd reg arc neg comp h
    exact a.2.2.2.2 ((characterize.mpr tests) s t f hs hd hi hu ns arc cl gi cmp sm
      miss small res cases neg comp γ h a.2.1)
  intro no s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp
  exact (no s t f hs hd hi hu ns arc cl gi cmp sm miss small res cases neg comp).elim

theorem bridge : Numbers ↔ Degree70Freeze.Target :=
  characterize.trans Degree70Apply.equivalence

theorem original (g : Degree70Apply.Tests) (trans : TransverseInput R27Composed67.tails67)
    (tv : TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Marked71Freeze.consumer g trans tv planes

/-- The numerical premise is open. The argument passes through the exact
frozen target and the original guarded geometric consumer. -/
theorem strongest (g : Numbers) (trans : TransverseInput R27Composed67.tails67)
    (tv : TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Marked71Freeze.consumer (characterize.mp g) trans tv planes

end R27Marked71Apply
end
