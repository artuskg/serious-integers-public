import R27Fibre77

noncomputable section
namespace R27Fibre77Apply
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Filter
open Row27 R27Smooth62 R27Terminal63 R27Canonical64
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 9000

/-- Both plane outputs use the same prefix, reached object, history and cut. -/
theorem residual : R27Real66.Residual R27Tails67.tails67 := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd τ
  exact ⟨R27Reached71Freeze.lists cap f hf ns ng np nb nm cl gi cmp sm,
    R27Rigid73Apply.escape cap f hf ns ng np nb nm cl gi cmp sm⟩

theorem geometry : Faces59.Geometry :=
  planeAdapter target (planeT further (endGoal R27Tails67.tails67))
    (R27Real66.finalPlanes R27Tails67.tails67 residual)

theorem counts : Seat54.RemainingCounts :=
  Faces59.counts geometry Germs60.doubleCusp Germs60.quadraticChange

theorem pencils : Row27.PencilArithmetic := Seat54.countArrow counts

theorem covers : Row27.CoverArithmetic := R27Fibre77Freeze.consumer R27Fibre77.build

theorem original (tv : Row27.TVSpec) : PolynomialValues.Statement :=
  Row27.fromSpec tv pencils covers

theorem viaFrozen (tv : Row27.TVSpec) : PolynomialValues.Statement :=
  R27Fibre77Freeze.original R27Fibre77.build pencils tv

/-- Direct specialization of the arithmetic assembly to degree one. -/
theorem degreeOne (tv : Row27.TVOne) : PolynomialValues.Statement := by
  have few := fewOfNonnegative (counts_of_outside (outside_of_pencils pencils tv))
  have angle := angle27 excludeLow_proved (high_of_descent few (sections_of_covers covers tv))
  exact assemble27 few angle (slope27 angle quadraticSlope_proved)

/-- Capture has the same strength as the degree-one bound. Test its universal
family on the points with height excess at least log N, outside or inside Z. -/
theorem captureIff : Row27.Capture ↔ Row27.TVOne := by
  refine ⟨?_,capture_of_tv⟩
  intro cap K _ _ X π _ _ _ D nc A line big M ε hε
  obtain ⟨Z,closed,proper,inside,hZ⟩ := cap (K := K) X π D nc A line big M ε hε
  refine ⟨Z,closed,proper,inside,?_⟩
  intro h B wh wb
  let u := fun (N : ℝ) (x : AlgPt π) =>
    ∃ F : FieldOfDefinition x, Module.finrank K F.F ≤ 1 ∧
      1 * Real.log N - 0 ≤ h x -
        (normalizedLogDiscriminant F.F + count M D.support F.desc + ε * B x)
  obtain ⟨N,hn⟩ := (hZ h B wh wb u 1 0 one_pos (Eventually.of_forall fun _ _ hx => hx)).exists
  refine ⟨Real.log N,?_⟩
  intro x F out deg
  by_contra! bad
  exact out (hn x ⟨F,deg,by linarith⟩)

theorem fromCapture (cap : Row27.Capture) : PolynomialValues.Statement :=
  degreeOne (captureIff.mp cap)

theorem descent (tv : Row27.TVOne) : Row27.SectionDescent :=
  Row27.sections_of_covers covers tv

/-- The full high-degree prefix is impossible under the height input.
No replacement of the original fixed level occurs in either corollary. -/
theorem noPrefix (tv : Row27.TVOne) :
    ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
      (∀ z : Plane, ∃ a : ℤ, Row27.value (liftRat f) z = (a : ℝ)) →
      ¬BddBelow (Set.range (integerEvaluation f)) →
      ¬SingleParameter (cone s t) (Row27.value (liftRat f)) → ArcPair s t (liftRat f) →
      False := by
  intro s t f hs hd hi hu ns arc
  exact Row27.no_section hs arc (descent tv s t f hs hd hi hu ns arc)

theorem exceptional (tv : Row27.TVOne) : R27Exclude73Freeze.Exceptional := by
  intro s t f hs hd hi hu ns arc
  exact (noPrefix tv s t f hs hd hi hu ns arc).elim

theorem frontier (tv : Row27.TVOne) (tails : R27Canonical64.Tails) :
    R27Sector66.Frontier tails := by
  intro s t f hs hd hi hu ns arc
  exact (noPrefix tv s t f hs hd hi hu ns arc).elim

theorem fixedPrefix (tv : Row27.TVSpec) :
    R27Exclude73Freeze.Exceptional ∧ R27Sector66.Frontier R27Tails67.tails67 :=
  ⟨exceptional (fixedTV tv),frontier (fixedTV tv) R27Tails67.tails67⟩

end R27Fibre77Apply
end
