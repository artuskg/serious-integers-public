import R27Tails67

noncomputable section
namespace R27Tails67
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5000


theorem residualIff (tails : Tails) : Residual tails ↔ Lists tails ∧ Escape tails := by
  constructor
  · intro w
    constructor
    · intro cap f hf ns ng np nb nm z P cl gi cmp sm
      exact (w cap f hf ns ng np nb nm cl gi cmp sm).1
    intro cap f hf ns ng np nb nm z Y P cl gi cmp sm
    exact (w cap f hf ns ng np nb nm cl gi cmp sm).2
  rintro ⟨l,e⟩ cap f hf ns ng np nb nm z Y P cl gi cmp sm
  exact ⟨l cap f hf ns ng np nb nm cl gi cmp sm,e cap f hf ns ng np nb nm cl gi cmp sm⟩

theorem sectorIff (tails : Tails) : Frontier tails ↔ Along tails ∧ Across tails := by
  constructor
  · intro h
    constructor
    · intro s t f hst hd hi hu ns arc z P cl gi cmp sm miss low res split neg
      obtain ⟨r,l⟩ := h s t f hst hd hi hu ns arc cl gi cmp sm miss low res split neg
      exact ⟨fun _ => r,l⟩
    intro s t f hst hd hi hu ns arc z P cl gi cmp sm miss low res split neg _
    exact (h s t f hst hd hi hu ns arc cl gi cmp sm miss low res split neg).1
  rintro ⟨a,b⟩ s t f hst hd hi hu ns arc z P cl gi cmp sm miss low res split neg
  obtain ⟨r,last⟩ := a s t f hst hd hi hu ns arc cl gi cmp sm miss low res split neg
  refine ⟨?_,last⟩
  by_cases c : Composed z.fixed
  · exact r c
  exact b s t f hst hd hi hu ns arc cl gi cmp sm miss low res split neg c

theorem direct (tv : TVSpec) (tails : Tails) (h : Frontier tails)
    (w : Residual tails) : PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails (R27Sector66.sectorFromFrontier tails h) w

theorem application (tv : TVSpec) (h : Frontier tails67) (w : Residual tails67) :
    PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails67 (R27Sector66.sectorFromFrontier tails67 h) w

theorem canonicalApplication (tv : TVSpec) (h : Frontier tails67) (w : Residual tails67) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv tails67 (R27Sector66.sectorFromFrontier tails67 h)
    (R27Real66.finalPlanes tails67 w)

theorem consumer (tails : Tails) (low : Escape tails) (tv : TVSpec)
    (h : Frontier tails) (l : Lists tails) : PolynomialValues.Statement :=
  direct tv tails h ((residualIff tails).mpr ⟨l,low⟩)

theorem splitConsumer (tails : Tails) (low : Escape tails) (tv : TVSpec)
    (a : Along tails) (b : Across tails) (l : Lists tails) : PolynomialValues.Statement :=
  consumer tails low tv ((sectorIff tails).mpr ⟨a,b⟩) l

theorem conditional (tails : Tails) (tv : TVSpec) (h : Frontier tails)
    (l : Lists tails) (cases : Alternatives tails) : PolynomialValues.Statement :=
  consumer tails (escapeOfAlternatives tails cases) tv h l

theorem viaClassification (tv : TVSpec) (h : Frontier tails67)
    (l : Lists tails67) (cases : Alternatives tails67) : PolynomialValues.Statement :=
  conditional tails67 tv h l cases

theorem viaSeats (tv : TVSpec) (a : Along tails67) (b : Across tails67)
    (l : Lists tails67) (cases : Alternatives tails67) : PolynomialValues.Statement :=
  splitConsumer tails67 (escapeOfAlternatives tails67 cases) tv a b l

def Target : Prop :=
  Tails ∧ (∀ tails, Escape tails) ∧ (∀ tails, Degrees tails) ∧
    History ∧ Legal ∧ Near ∧ Quantitative

theorem targetOfClassification (c : ∀ tails, Alternatives tails) : Target :=
  ⟨tails67,fun tails => escapeOfAlternatives tails (c tails),
    fun tails => (cofinal tails).mp (escapeOfAlternatives tails (c tails)),
    history67,legal67,near67,quadratic67⟩

theorem final (goal : Target) (tv : TVSpec) (h : Frontier goal.1) (l : Lists goal.1) :
    PolynomialValues.Statement :=
  consumer goal.1 (goal.2.1 goal.1) tv h l

end R27Tails67
end
