import Germs70Freeze
import R27Germs70Log

noncomputable section
namespace Germs70Apply
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter R27Lists67 R27Model68
open R27Refine69 R27Germs70
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 6500
local instance : NumberField ground := ⟨⟩

theorem second (t : XY) :
    volume Chart.edge (fun p => (fderiv ℝ (Prod.swap ∘ blow) p).det) t = -(t.1^2) := by
  have h : Words.Jet (Prod.swap ∘ blow) t (-1 * t.1) :=
    Words.chain (Words.ordered true _) (Words.blown t)
  obtain ⟨_,e,d⟩ := h
  change (fderiv ℝ (Prod.swap ∘ blow) t).det * (t.1 * 1) = _
  rw [e.fderiv,d]
  ring

theorem legal : Germs70Freeze.Legal := by
  obtain ⟨reach,_,swap,_,o⟩ := R27Refine69.Driver.swap
  refine ⟨R27Refine69.Driver.legal,reach,swap,o,?_,⟨one_ne_zero,one_ne_zero⟩,second,?_⟩
  · have v : Chart.C.Vertical (fun x => x.1) := by
      refine ⟨Chart.C.x,1,⟨1,0,by simp⟩,⟨0,0,one_dvd _⟩,?_⟩
      filter_upwards [Chart.C.left,Chart.C.one] with t h k _
      rw [h,k,mul_one];rfl
    exact .swap (.exceptional .origin v)
  simp [level,Chart.X₀,integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation]

theorem near : Germs70Freeze.Near := by
  have pos : volume Chart.edge (fun p => (fderiv ℝ blow p).det) (1,0) = 1 := by
    obtain ⟨_,e,d⟩ := Words.blown (1,0)
    change (fderiv ℝ blow (1,0)).det * (1 * 1) = 1
    rw [e.fderiv,d];norm_num
  unfold Germs70Freeze.Near
  dsimp only
  rw [second,pos]
  refine ⟨by norm_num,by norm_num,fun h => h.2 rfl,R27Refine69.Driver.missing _⟩

/-- The two-axis chart has a genuinely recurring integral arc on its
vanishing level. No cancellation of the level difference is valid. -/
def arc := Words.top false 0 ∘ Words.fan true 0
def parabola := Chart.X₀ - Chart.X₁ ^ 2

theorem recurring :
    (Words.params true).Route arc ∧
    ∀ z₀ : Plane, ∃ᶠ t in 𝓝 (0 : XY), (Words.axes true).ok t ∧
      ∃ z : Plane, z ≠ z₀ ∧ arc t = Area58.start.p z ∧ level parabola z = 0 ∧
        0 < volume (Words.axes true) (fun p => (fderiv ℝ arc p).det) t := by
  have w := Words.Trace.more true 0 (Words.Trace.start false 0)
  rw [show Words.next false true 0 = true by simp [Words.next]] at w
  refine ⟨(Words.route w).1,?_⟩
  intro z₀
  let u (n : ℕ) : XY := ((n:ℝ)⁻¹,(n:ℝ)⁻¹)
  have lim₁ : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim : Tendsto u atTop (𝓝 (0 : XY)) := lim₁.prodMk_nhds lim₁
  apply lim.frequently
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop z₀.2.natAbs,eventually_gt_atTop 0,
    lim.eventually (Words.signed w)] with n hn np jet
  have pos : 0 < (n:ℝ) := by exact_mod_cast np
  have ok : (Words.axes true).ok (u n) := ⟨(inv_pos.mpr pos).ne',(inv_pos.mpr pos).ne'⟩
  refine ⟨ok,((n:ℤ)^2,n),?_,?_,?_,?_⟩
  · rintro rfl
    simp at hn
  · ext <;> simp [arc,Words.top,Words.fan,Words.order,u,Area58.start]
    field_simp
  · simp [level,parabola,integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation,Chart.X₀,Chart.X₁]
  simp only [volume,arc,(jet ok).1]
  simp [Words.sign,Words.fan,Words.order,u,turnJ,Words.axes,Axes.a,ax]
  positivity

theorem noMultiplication :
    ComplexChart.re (ComplexChart.i * ComplexChart.i) ≠
      ComplexChart.re ComplexChart.i * ComplexChart.re ComplexChart.i := by
  have z : ComplexChart.re ComplexChart.i = 0 :=
    ComplexChart.retract _ _ 1 (by simp)
  have n : ComplexChart.re (ComplexChart.i * ComplexChart.i) = -1 := by
    apply ComplexChart.retract _ _ 0
    rw [map_zero,zero_mul,add_zero,map_neg,map_one,← map_mul,Complex.I_mul_I,map_neg,map_one]
  rw [z,n,mul_zero]
  exact neg_ne_zero.mpr one_ne_zero

theorem useSample {f A B : BinaryPolynomial} {Y : Seat59.Fixed f} {T : Tests}
    (hist : Paths.Chain Paths.origin (Paths.see Y.G)) (geom : Paths.Geometry Y)
    (one : Y.G.B = 1) (s : Selected.Start Y) (U : Selected.Input Y A B T)
    (data : R27Germs70.At geom one s U) : Germs70Freeze.AtSample geom one s U :=
  R27Germs70.chartAt hist geom one s U data

theorem reduce : Germs70Freeze.Reduce := Paths.reduce
theorem direct : Germs70Freeze.Direct := Paths.direct
theorem original : Germs70Freeze.Final := R27Refine69.Driver.finalDirect

theorem both (tails : R27Canonical64.Tails) (data : OnChoice tails (@Pieces)) :
    Germs70Freeze.Target tails := R27Germs70.charts tails data

theorem work (tails : R27Canonical64.Tails) (data : OnChoice tails (@Pieces)) :
    OnChoice tails (@Selected.Work) := Paths.reduce tails (both tails data)

theorem each (tails : R27Canonical64.Tails) (data : OnChoice tails (@Pieces)) :
    OnChoice tails (@Each) := Paths.direct tails (both tails data)

theorem via (tails : R27Canonical64.Tails) (data : OnChoice tails (@Pieces)) :
    OnChoice tails (fun Y => SimultaneousAt Y → Each Y) := Paths.via tails (both tails data)

theorem final (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67) (data : OnChoice R27Lists67.tails67 (@Pieces)) :
    PolynomialValues.Statement :=
  R27Model68.strongest tv front low (each R27Lists67.tails67 data)

theorem viaFinal (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67) (data : OnChoice R27Lists67.tails67 (@Pieces)) :
    PolynomialValues.Statement :=
  R27Model68.Driver.composed tv front low (via R27Lists67.tails67 data)

theorem selected (tails : R27Canonical64.Tails)
    (data : OnChoice tails (@Assembly.Comparison)) : Germs70Freeze.Target tails :=
  Assembly.charts tails data

theorem transfer (tails : R27Canonical64.Tails)
    (data : OnChoice tails (@Assembly.Comparison)) : OnChoice tails (@Each) :=
  Paths.direct tails (selected tails data)

theorem consumer (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67)
    (data : OnChoice R27Lists67.tails67 (@Assembly.Comparison)) : PolynomialValues.Statement :=
  original tv front low (selected _ data)

theorem throughGraph (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67)
    (data : OnChoice R27Lists67.tails67 (@Assembly.Comparison)) : PolynomialValues.Statement :=
  R27Model68.Driver.composed tv front low (Paths.via _ (selected _ data))

theorem complete (tails : R27Canonical64.Tails) : Germs70Freeze.Target tails :=
  R27Germs70.Log.charts tails

theorem onBoth (tails : R27Canonical64.Tails) : OnChoice tails (@Germs70Freeze.Both) :=
  complete tails

theorem reduced (tails : R27Canonical64.Tails) : OnChoice tails (@Selected.Work) :=
  Paths.reduce tails (complete tails)

theorem allEach (tails : R27Canonical64.Tails) : OnChoice tails (@Each) :=
  Paths.direct tails (complete tails)

theorem allVia (tails : R27Canonical64.Tails) :
    OnChoice tails (fun Y => SimultaneousAt Y → Each Y) := Paths.via tails (complete tails)

theorem strongest (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67) : PolynomialValues.Statement :=
  R27Refine69.Driver.finalDirect tv front low (complete R27Lists67.tails67)

theorem composed (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67) : PolynomialValues.Statement :=
  R27Refine69.Driver.final tv front low (complete R27Lists67.tails67)

theorem byEach (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67) : PolynomialValues.Statement :=
  R27Model68.strongest tv front low (allEach R27Lists67.tails67)

theorem atTails (tv : TVSpec) (tails : R27Canonical64.Tails)
    (front : R27Sector66.Frontier tails) (low : R27Lists67.Escape tails) :
    PolynomialValues.Statement :=
  R27Model68.application tv tails front low (allEach tails)

end Germs70Apply
end
