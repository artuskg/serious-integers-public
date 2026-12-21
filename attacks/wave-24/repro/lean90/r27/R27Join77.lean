import R27Join77Freeze

noncomputable section
namespace R27Join77
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68
open R27Real66 R27Plane65 R27Sector65 R27Sector66
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

/-- Only u and v are interchanged. The data equalities themselves are
reflexive, including the two levels and the history-dependent meeting. -/
theorem selection (u v : Tails) (f : R) (hd : 0 < f.totalDegree) :
    let z := select (assemble further (endGoal u) f hd)
    let w := select (assemble further (endGoal v) f hd)
    let t := Classical.choice (Trace.history hd z.valid)
    let s := Classical.choice (Trace.history hd w.valid)
    z = w ∧ z.fixed.r = w.fixed.r ∧ pencil target z = pencil target w ∧
    t = s ∧ meet z t hd = meet w s hd ∧ (meet z t hd).r = (meet w s hd).r := by
  intro z w t s
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Both projections at the same prefix. In particular there is no choice
of history, pencil or meeting in response to any later guard. -/
theorem planes : R27Real66.Residual tails67 := by
  rw [R27Join77Freeze.planeOrder]
  intro cap f hf ns ng np nb nm z Y P hd t m cl gi cmp sm
  have a : R27Real66.AtOne z t m :=
    R27Reached71Freeze.lists cap f hf ns ng np nb nm cl gi cmp sm
  have b : ¬Y.big → Low Y → ¬LinearGrowth z :=
    R27Rigid73Apply.escape cap f hf ns ng np nb nm cl gi cmp sm
  exact ⟨a,b⟩

theorem connected : R27Intersection68.ConnectedWork tails67 :=
  R27Balance69.connected tails67 R27LogBound73Apply.geometry

theorem incidence : R27Transverse67.IncidenceWork tails67 :=
  R27Intersection68.incidenceWork tails67 Projection71Apply.numerical connected

theorem transverse : TransverseInput tails67 :=
  R27Intersection68.bridge tails67 incidence

/-- The identical choice of trace, anchored atlas, stable index and
weighted sum occurs on the two sides. No degree estimate is weakened. -/
theorem degreeType : Degree70Freeze.Target = R27Marks69.Remaining tails67 := rfl

theorem paymentOfTests (tests : Degree70Apply.Tests) : GeometricInput tails67 := by
  have work : R27Marks69.Remaining tails67 := Degree70Apply.equivalence.mp tests
  exact (Degree70Apply.consumer work).2.1

theorem payment (ex : R27Exclude73Freeze.Exceptional) : GeometricInput tails67 :=
  paymentOfTests (R27Exclude73Apply.restored ex)

theorem toFrontier (pay : GeometricInput tails67) : Frontier tails67 :=
  R27Composed67.frontier tails67 transverse pay

/-- The first projection alone contradicts the arc at this exact prefix.
In particular, no composed or positive-fibre hypothesis is used here. -/
theorem noPrefix (front : Frontier tails67) :
    ∀ s t f hst hd hi hu ns arc,
      let z := select (sectorT further (endGoal tails67) s t f hst hd hi hu ns arc)
      let P := pencil target z
      Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
      Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
      ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f → False := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res branch neg
  have ruled := (front s t f hs hd hi hu ns arc cl gi cmp sm miss small res branch neg).1
  exact (R27Composed67.noCoordinate hs hd arc).2 ruled

theorem exclude (front : Frontier tails67) : R27Marked71Apply.Exclusion := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res branch neg _
  exact noPrefix front s t f hs hd hi hu ns arc cl gi cmp sm miss small res branch neg

theorem rigidReturn (front : Frontier tails67) : R27Exclude73Freeze.Exceptional := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res rigid neg _ _
  exact noPrefix front s t f hs hd hi hu ns arc cl gi cmp sm miss small res (Or.inl rigid) neg

theorem testsIffPayment : Degree70Apply.Tests ↔ GeometricInput tails67 :=
  ⟨paymentOfTests,fun pay => R27Marked71Apply.obstruction.mpr (exclude (toFrontier pay))⟩

theorem paymentIffFrontier : GeometricInput tails67 ↔ Frontier tails67 :=
  ⟨toFrontier,fun front => payment (rigidReturn front)⟩

theorem exceptionalIffFrontier : R27Exclude73Freeze.Exceptional ↔ Frontier tails67 :=
  ⟨fun ex => toFrontier (payment ex),rigidReturn⟩

theorem exactSector : R27Exclude73Freeze.Exceptional ↔
    R27Smooth62.SectorWork target (sectorT further (endGoal tails67)) :=
  exceptionalIffFrontier.trans
    ((R27Sector66.frontierIff tails67).trans (R27Sector65.exactResidual tails67))

theorem joint : R27Join77Freeze.Target :=
  ⟨planes, transverse, R27Exclude73Apply.exactRemainder, R27Marked71Apply.obstruction.symm,
    testsIffPayment, paymentIffFrontier, R27Sector66.frontierIff tails67,
    R27Sector65.exactResidual tails67⟩

end R27Join77
end
