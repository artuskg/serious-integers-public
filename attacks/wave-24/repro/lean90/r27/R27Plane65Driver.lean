import R27Plane65Targets
import R27Plane65

noncomputable section
namespace R27Plane65.Controls
open R27Plane65.Frozen Area58 Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Topology Classical
set_option maxHeartbeats 1600000

def D (p : XY) : Der :=
  (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem jac (p : XY) : (D p).det = p.1*p.2 := by
  change LinearMap.det (D p).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,D]

theorem alive (z : Plane) : (axes z).1 ≠ 0 ∧ (axes z).2 ≠ 0 := by
  have h := LogCharts64.axes.2 z
  rw [(LogCharts64.axisValues z).1,(LogCharts64.axisValues z).2] at h
  exact h

def expand (p x : XY) : XY := (p.1*(1+x.1),p.2*(1+x.2))

theorem relativeMonomial (p x : XY) (m n : ℕ) :
    mon m n (expand p x) = mon m n p * mon m n (1+x) := by
  simp only [mon,expand,mul_pow,Prod.fst_add,Prod.snd_add,Prod.fst_one,Prod.snd_one]
  ring

theorem legal : Legal := by
  refine ⟨LogCharts64.axes.1,fun m n V hV => ?_⟩
  have c : Tendsto (fun x : XY => 1+x) (𝓝 0) (𝓝 ((1,1) : XY)) :=
    by change Tendsto _ _ (𝓝 (1:XY)); simpa using (tendsto_const_nhds (x := (1:XY))).add (tendsto_id (α := XY) (x := 𝓝 0))
  have k : Continuous (fun x : XY => |mon m n x|) := by unfold mon; fun_prop
  have t := c.eventually (show ∀ᶠ x in 𝓝 ((1,1) : XY), x ∈ V ∧ |mon m n x| < 2 from
    (eventually_mem_set.mpr hV).and (k.continuousAt.eventually (gt_mem_nhds (by simp [mon]))))
  obtain ⟨r,hr,ok⟩ := Metric.mem_nhds_iff.mp t
  let ρ := r/2
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨min 1 (ρ^2/1),by positivity,fun z => ?_⟩
  let p := axes z
  have a : p.1 ≠ 0 ∧ p.2 ≠ 0 := alive z
  refine rescale (expand p) (fun x => (x.1/p.1-1,x.2/p.2-1)) (fun _ => D p)
    one_pos hp ?_ le_rfl (abs_nonneg _)
  intro x hx
  obtain ⟨v,b⟩ := ok (a := x) (by rw [Metric.mem_ball,dist_zero_right]; unfold ρ at hx; linarith)
  refine ⟨?_,?_,?_,?_,1+x,v,rfl⟩
  · simp [expand,mul_div_cancel_left₀ _ a.1,mul_div_cancel_left₀ _ a.2]
  · have eq : expand p = fun x => p + D p x := by
      ext u <;> simp [expand,D,mul_add]
    rw [eq]
    exact ((D p).hasFDerivAt).const_add p
  · rw [jac,one_mul]
  rw [relativeMonomial,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right b.le (abs_nonneg _)

theorem near : Near := by
  have val (z : Plane) : integerEvaluation box z = (z.1:ℚ)^4 + (z.2:ℚ)^4 := by
    simp [Frozen.box,integerEvaluation,evaluation]
  refine ⟨fun z => by rw [val]; positivity,1,⟨one_pos,fun z =>
    ⟨z.1^4+z.2^4,by rw [val]; simp⟩⟩,
    1,1/4,1/4,le_rfl,by norm_num,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with N hn
  refine ⟨fun _ => 0,fun n hit h => ?_⟩
  obtain ⟨z,e⟩ := hit
  have q := e
  rw [Split55.scaleEval,val,Nat.cast_one,one_mul] at q
  have t : (z.1:ℝ)^4+(z.2:ℝ)^4 = n := by exact_mod_cast q
  have bound (x : ℝ) (hx : x^4 ≤ N) : |x| ≤ 1*N^((1:ℝ)/4) := by
    rw [one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^4),← Real.rpow_mul_natCast hn]
    norm_num
    exact hx
  refine ⟨z.1,z.2,?_,bound _ (by nlinarith [show 0 ≤ (z.1:ℝ)^4 by positivity]),e⟩
  rw [sub_zero]
  exact bound _ (by nlinarith [show 0 ≤ (z.2:ℝ)^4 by positivity])

theorem exclusion : ¬ ¬ Split55.BoxesOnly box := not_not.mpr near.2
end R27Plane65.Controls
end
noncomputable section
namespace R27Plane65.Controls
open R27Plane65.Frozen Area58 Filter Row27
open scoped Topology Classical
set_option maxHeartbeats 2200000
def both : Axes := ⟨true,true⟩
def reciprocal (x : XY) : XY := (x.1⁻¹,x.2⁻¹)
def derivative (x : XY) := diag (-(x.1 ^ 2)⁻¹,-(x.2 ^ 2)⁻¹)
theorem reciprocalDiff (x : XY) (h : both.ok x) :
    HasFDerivAt reciprocal (derivative x) x := by
  have a := (hasDerivAt_inv (show x.1 ≠ 0 from h.1)).comp_hasFDerivAt x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have b := (hasDerivAt_inv (show x.2 ≠ 0 from h.2)).comp_hasFDerivAt x
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact a.prodMk b

theorem reciprocalJac (x : XY) : (derivative x).det = (x.1^2)⁻¹*(x.2^2)⁻¹ := by
  simp [derivative,diagDet]

def family (m n : ℕ) : Tests := axesTests (mon m n)
def W (z : Plane) := |(axes z).1 * (axes z).2|
def shiftedWindow (m n : ℕ) (w : XY) : Window axes W (family m n) where
  I := both
  w := w
  g := reciprocal
  b := reciprocal
  d := derivative
  density := fun _ => 1
  point := reciprocal ∘ axes
  cont := continuousAt_const
  inverse := by
    apply Eventually.of_forall
    intro x h
    refine ⟨by simp [reciprocal],reciprocalDiff x h,?_⟩
    rw [reciprocalJac]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ h.1)) (inv_ne_zero (pow_ne_zero _ h.2))
  jac := by
    refine ⟨fun _ => 1,-((2:ℕ):ℤ),-((2:ℕ):ℤ),continuousAt_const,one_ne_zero,Eventually.of_forall ?_⟩
    intro x _
    simp [both,Axes.a,ax,reciprocalJac,zpow_neg]
  reads := by
    intro i
    right
    fin_cases i
    · refine ⟨fun _ => 1,-1,0,continuousAt_const,one_ne_zero,Eventually.of_forall ?_⟩
      intro x _
      simp [family,axesTests,both,Axes.a,ax,reciprocal]
    · refine ⟨fun _ => 1,0,-1,continuousAt_const,one_ne_zero,Eventually.of_forall ?_⟩
      intro x _
      simp [family,axesTests,both,Axes.a,ax,reciprocal]
    refine ⟨fun _ => 1,-(m:ℤ),-(n:ℤ),continuousAt_const,one_ne_zero,Eventually.of_forall ?_⟩
    intro x _
    simp [family,axesTests,both,Axes.a,ax,reciprocal,zpow_neg,mon,inv_pow]

theorem lifted (k : ℤ) : ((k:ℝ)+1/2)⁻¹ ∈ Set.Icc (-2:ℝ) 2 := by
  have a : 1/2 ≤ |(k:ℝ)+1/2| := by
    rcases lt_or_ge k 0 with h|h
    · have t : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [neg_le_abs ((k:ℝ)+1/2)]
    have t : 0 ≤ (k:ℝ) := by exact_mod_cast h
    linarith [le_abs_self ((k:ℝ)+1/2)]
  apply abs_le.mp
  rw [abs_inv,inv_le_iff_one_le_mul₀ (by linarith : 0 < |(k:ℝ)+1/2|)]
  linarith

theorem exampleAtlas (m n : ℕ) : Atlas axes W (family m n) := by
  let I := Set.Icc (-2:ℝ) 2
  let l (z : Plane) : I × I := (⟨_,lifted z.1⟩,⟨_,lifted z.2⟩)
  let e (z : I × I) : XY := (z.1.val,z.2.val)
  refine ⟨I × I,inferInstance,inferInstance,l,fun t =>
    ⟨shiftedWindow m n (e t),e,by unfold e; fun_prop,rfl,Eventually.of_forall ?_⟩⟩
  rintro _ z rfl
  have hx := (alive z).1
  have hy := (alive z).2
  refine ⟨⟨⟨inv_ne_zero hx,inv_ne_zero hy⟩,?_,?_⟩,rfl⟩
  · simp [shiftedWindow,reciprocal]
  change |(axes z).1 * (axes z).2| =
    |(derivative (reciprocal (axes z))).det * ((axes z).1⁻¹ * (axes z).2⁻¹)| * 1
  rw [mul_one,reciprocalJac]
  apply congrArg abs
  simp only [reciprocal]
  field_simp

theorem exampleGerms (m n : ℕ) : Local axes W (family m n) :=
  localOfFactored (factoredOfAtlas (exampleAtlas m n))
end R27Plane65.Controls
end

noncomputable section
namespace R27Plane65.Driver
open R27Terminal63 R27Canonical64
open PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
theorem rankTest : R27Plane65.Frozen.Ceiling := fun Y => ceiling Y
theorem legalTest : R27Plane65.Frozen.Legal := Controls.legal
theorem nearTest : R27Plane65.Frozen.Near := Controls.near

theorem frozenImplication (supply : ∀ tails, Remaining tails) : R27Plane65.Frozen.Goal :=
  fun tails => planes tails (supply tails)

theorem consume (goal : R27Plane65.Frozen.Goal) : R27Plane65.Frozen.Consumer :=
  fun tv tails sectors => R27Canonical64.application tv tails sectors (goal tails)

theorem selected (tails : Tails) (work : Remaining tails) :
    R27Smooth62.PlaneWork target (planeT further (endGoal tails)) :=
  planes tails work

theorem uniformBound (tails : Tails) (work : Remaining tails)
    (cap : Row27.Capture) (f : BinaryPolynomial) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬Row27.SingleParameter Set.univ (Row27.value (Row27.liftRat f)))
    (ng : ∀ g h : BinaryPolynomial, f ≠ g^2+h^4) (np : ¬Row27.ParityLevels f) :
    ∃ K u : ℝ, 0 ≤ K ∧ 0 ≤ u ∧ u < 1 ∧ ∀ᶠ N : ℝ in Filter.atTop,
      ∀ D : ℕ, Split55.Clears f D → ∀ T : Finset ℕ,
      (∀ n ∈ T, n ∈ Split55.attained (Split55.scaledForm D f) ∧ (n:ℝ) ≤ N) →
      (T.card:ℝ) ≤ K*N^u :=
  Faces59.scaledUniform (saving tails work cap f hf ns ng np)

theorem finalApplication (tv : Row27.TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails)))
    (work : Remaining tails) : PolynomialValues.Statement :=
  R27Canonical64.application tv tails sectors (selected tails work)
theorem geometricApplication (tv : Row27.TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails)))
    (work : Geometric tails) : PolynomialValues.Statement :=
  finalApplication tv tails sectors (fromGeometry tails work)
end R27Plane65.Driver
end
