import R27Exclude73

noncomputable section
namespace R27Exclude73Apply
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 R27Marked71 R27Exclude73Freeze R27Exclude73
open R27Terminal63.Components
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 9000

theorem exactRemainder : Exceptional ↔ R27Marked71Apply.Exclusion := by
  refine ⟨R27Exclude73.reduce,?_⟩
  intro ex s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res rigid neg _
  exact ex s t f hs hd hi hu ns arc cl gi cmp sm miss small res (.inl rigid) neg

theorem exactTests : Exceptional ↔ Degree70Apply.Tests :=
  exactRemainder.trans R27Marked71Apply.obstruction.symm

theorem restored (remaining : Exceptional) : Degree70Apply.Tests :=
  R27Marked71Apply.obstruction.mpr (R27Exclude73.reduce remaining)

theorem original (remaining : Exceptional) (trans : TransverseInput R27Composed67.tails67)
    (tv : TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Marked71Apply.original (restored remaining) trans tv planes

theorem frozen (remaining : Exceptional) (trans : TransverseInput R27Composed67.tails67)
    (tv : TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Exclude73Freeze.consumer (R27Exclude73.reduce remaining) trans tv planes

/-- Actual fibre membership can be tested before any adjoint calculation.
The set of levels on the right is finite for the same reached state. -/
theorem finiteVerticalTest {f : R} {T : Blowup60.Tower f} (z : Reached T)
    (τ : Trace z.y) (B : R27Marks69.Atlas z) :
    (vertical z.y z.free).Finite ∧
    (PositiveFibre z → z.fixed.r ∈ vertical z.y z.free ∧ ¬ R27Real66.General z τ z.fixed.r) :=
  ⟨finiteVertical z.y z.free,fun h =>
    ⟨(exceptionalLevel z τ B h).1,(exceptionalLevel z τ B h).2.2.1⟩⟩

/-- One and the same trace, net and stable index give both components and
the signed comparison. The positive component is absent even as a ring
from the original terminal family. -/
theorem selectedEvidence :
    ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    let tr := nonconstant (domainRegular f _ ns).1
    letI := (P.finite tr).fintype
    ¬ Multiplicative f → Composed z.fixed →
    ∀ (τ : Trace z.y) (B : R27Marks69.Atlas z) (γ : ℕ),
    R27Degree70.Stable z τ B P tr γ →
    let S := orders z τ B
    RigidPole z.fixed ∧ z.fixed.r ∈ vertical z.y z.free ∧
    0 < signed z τ B P tr ∧ (γ:ℤ) - (if γ = 0 then 2 else 1) ≤ deg (ordinary z τ B P tr) ∧
    ∃ i j, i ≠ j ∧ fixedAt S i ∧ fixedAt S j ∧
      (S.v i).v (inc (f-(z.fixed.r:R))) < 0 ∧
      0 < (S.v j).v (inc (f-(z.fixed.r:R))) ∧
      (0 < γ → 1 < (S.v j).v (inc (f-(z.fixed.r:R)))) ∧
      locus z.y j ⊆ fibre z.y z.free z.fixed.r ∧
      ∀ k, (S.v j).R ≠ (z.fixed.D.v k).R := by
  intro s t f hs hd hi hu ns arc z P tr neg comp τ B γ st S
  let _ := (P.finite tr).fintype
  have pos : 0 < f.totalDegree := by omega
  have reg := domainRegular f _ ns
  obtain ⟨a,b,path⟩ := R27Adjoint69.paths pos z.y z.valid
  obtain ⟨rigid,j,fj,up,dbl⟩ := exceptionalAt z τ B tr hs hd reg arc neg comp st path
  obtain ⟨i,fi,down⟩ := actualPole z τ B pos rigid
  obtain ⟨_,_,lower,sign,_⟩ := comparison z τ B tr hs hd reg arc neg st path
  have div := verticalAt z τ j up
  have ne : i ≠ j := by
    intro e
    subst j
    exact up.not_ge down.le
  refine ⟨rigid,⟨j,fun _ hx => div hx⟩,sign,lower,i,j,ne,fi,fj,down,up,?_,div,?_⟩
  · intro h
    exact dbl.resolve_right (fun e => h.ne' e.1)
  intro k e
  have inv : (inc (f-(z.fixed.r:R)))⁻¹ ∈ (S.v j).R := e.symm ▸ z.fixed.inv k
  have ng : inc (f-(z.fixed.r:R)) ≠ 0 := Seat59.inc_ne z.fixed.genuine
  rw [← one_div,(S.v j).quotient one_ne_zero ng,(S.v j).one] at inv
  exact up.not_ge inv

theorem strongest (remaining : Exceptional) (trans : TransverseInput R27Composed67.tails67)
    (tv : TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Exclude73Freeze.narrowConsumer R27Exclude73.reduce remaining trans tv planes

end R27Exclude73Apply
end
