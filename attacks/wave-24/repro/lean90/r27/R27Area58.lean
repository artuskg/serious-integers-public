import R27Surface57
import R27Shears57
import Split55

noncomputable section
namespace Area58
open Row27 Seat54 Seat56 Seat57 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {f : BinaryPolynomial}

def level (f : BinaryPolynomial) (z : Plane) : ℝ := integerEvaluation f z
def away (P : BinaryPolynomial) (z : Plane) : Prop := integerEvaluation P z ≠ 0

theorem away_mul (P Q : BinaryPolynomial) (z : Plane) :
    away (P*Q) z ↔ away P z ∧ away Q z := by
  change evalZ z (P*Q) ≠ 0 ↔ evalZ z P ≠ 0 ∧ evalZ z Q ≠ 0
  rw [map_mul, mul_ne_zero_iff]

section Geometry
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
local instance : NumberField ground := ⟨⟩

/-- A fixed model with the rational plane and a single integral localization. -/
structure Base (f : BinaryPolynomial) where
  r : ℕ
  genuine : f - (r : BinaryPolynomial) ≠ 0
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  smooth : Smooth π
  proper : IsProper π
  integral : IsIntegral X
  ι : sp BinaryPolynomial ⟶ X
  compat : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)
  dense : DenseRange ι
  Δ : X.IdealSheafData
  nc : HasNormalCrossings Δ
  line : IsLine (logCanonicalBundle π Δ)
  M : CountingModel π
  B : ℕ
  positive : B ≠ 0
  A : Type
  [ringA : CommRing A]
  [algA : Algebra ZPlane A]
  localizes : IsLocalization.Away (B : ZPlane) A
  chart : Chart M ι Δ.support f r A

attribute [instance] Base.ringA Base.algA

structure Surface (f : BinaryPolynomial) extends Base f where
  big : Big π (logCanonicalBundle π Δ)

variable (s : Surface f)
abbrev Surface.pt (z : Plane) := point s.ι s.compat z
abbrev Surface.L := logCanonicalBundle s.π s.Δ

/-- The integer in the budget is the absolute cleared difference, not an
    assumed integral level. Both signs and every localization prime are included. -/
theorem signedBudget :
    ∃ C : ℝ, ∀ z, level f z ≠ s.r →
      count s.M s.Δ.support (s.pt z) ≤ Real.log |level f z - s.r| + C := by
  obtain ⟨d,hd,P,hP⟩ := clearPoly (f - s.r)
  refine ⟨Real.log s.B + Real.log d, fun z hz => ?_⟩
  have e : (atZ z P : ℝ) = d * (level f z - s.r) := by
    have eq := evalCompat z P
    rw [hP,map_mul,map_natCast,map_sub,map_natCast] at eq
    change (atZ z P : ℝ) = d * ((evalZ z f : ℝ) - s.r)
    exact_mod_cast eq.symm
  have ha : ((atZ z P).natAbs : ℝ) = d * |level f z - s.r| := by
    rw [Nat.cast_natAbs,Int.cast_abs,e,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
  have hp : 0 < |level f z - s.r| := abs_pos.mpr (sub_ne_zero.mpr hz)
  have hn : (atZ z P).natAbs ≠ 0 :=
    Nat.cast_ne_zero (R := ℝ) |>.mp (by rw [ha]; positivity)
  have hb := s.positive
  let _ := s.localizes
  have hi : ∀ w, OAI.NumberTheory.Vojta.Hit s.M s.Δ.support (s.pt z) w →
      ((s.B * (atZ z P).natAbs : ℕ) : 𝓞 ground) ∈ w.asIdeal := by
    intro w hit
    rw [Nat.cast_mul]
    by_cases hw : (s.B:𝓞 ground) ∈ w.asIdeal
    · exact w.asIdeal.mul_mem_right _ hw
    apply w.asIdeal.mul_mem_left
    obtain ⟨t,ht,htg⟩ := integralLift s.chart z w hw
    obtain ⟨_,y,hy,hyD⟩ := hit
    let _ := s.M.proper
    have he : y = spMap t ≫ s.chart.u := by
      apply dvrUnique (K := ground) s.M.model
      change spMap (dvr w).subtype ≫ y = _
      rw [hy]
      change (spMap ((algebraMap ℚ ground).comp (evalZ z)) ≫ s.ι) ≫ s.M.j =
        spMap (dvr w).subtype ≫ spMap t ≫ s.chart.u
      rw [Category.assoc, ← s.chart.square, ← Category.assoc, ← Category.assoc]
      unfold spMap
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, htg]
    rw [he] at hyD
    have hred : t (algebraMap ZPlane s.A P) ∈ IsLocalRing.maximalIdeal (dvr w) :=
      onChart s.chart hP (q := PrimeSpectrum.comap t (IsLocalRing.closedPoint (dvr w))) hyD
    rw [ht,intoDvr,RingHom.comp_apply,Int.coe_castRingHom] at hred
    apply (natDvr w _).mp
    rw [Nat.cast_natAbs]
    rcases le_total 0 (atZ z P) with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h,Int.cast_neg]
    exact (IsLocalRing.maximalIdeal (dvr w)).neg_mem hred
  have u := logBudget s.M s.Δ.support (s.pt z) (mul_ne_zero hb hn) hi
  rw [Nat.cast_mul,ha,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hp.ne'] at u
  linarith

theorem logShift {N : ℝ} {z : Plane} (hn : 1 ≤ N) (hz : |level f z| ≤ N)
    (ne : level f z ≠ s.r) :
    Real.log |level f z - s.r| ≤ Real.log N + Real.log (1 + s.r : ℝ) := by
  rw [← Real.log_mul (by linarith) (by positivity)]
  apply Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr ne))
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.r)]
  nlinarith [Nat.cast_nonneg (α := ℝ) s.r]

/-- Use the big log line as the auxiliary line as well. The exception is
    fixed before either the height or the real-parameter family. -/
theorem heightCut (cap : Capture) {τ : ℝ} (ht : 0 < τ) :
    ∃ P : BinaryPolynomial, P ≠ 0 ∧
      ∀ h : AlgPt s.π → ℝ, Weil s.L h →
      ∀ᶠ N : ℝ in atTop, ∀ z : Plane, |level f z| ≤ N → away P z →
      level f z ≠ s.r ∧ h (geometric (s.pt z)) < Real.log |level f z - s.r| + τ * Real.log N := by
  let _ := s.smooth
  let _ := s.proper
  let _ := s.integral
  let ε := τ / (2*(1+τ))
  have ep : 0 < ε := by unfold ε; positivity
  have el : ε < 1 := by unfold ε; rw [div_lt_iff₀ (by positivity)]; linarith
  have ea : ε*(1+τ) = τ/2 := by unfold ε; field_simp
  obtain ⟨Z,hc,hp,_,hz⟩ := cap (K := ℚ) s.X s.π s.Δ s.nc s.L s.line s.big s.M ε ep
  obtain ⟨Q,hQ,pull⟩ := planeEquation s.ι s.compat s.dense hc hp
  obtain ⟨C,upper⟩ := signedBudget s
  refine ⟨Q*(f-s.r), mul_ne_zero hQ s.genuine, fun h wh => ?_⟩
  let u := fun (N : ℝ) (x : AlgPt s.π) => ∃ z, |level f z| ≤ N ∧ level f z ≠ s.r ∧
    x = geometric (s.pt z) ∧ Real.log |level f z - s.r| + τ * Real.log N ≤ h x
  have tr : ∀ᶠ N : ℝ in atTop, ∀ x, u N x →
      ∃ F : FieldOfDefinition x, Module.finrank ℚ F.F ≤ 1 ∧
        τ/2 * Real.log N - (C + ε * Real.log (1 + s.r : ℝ)) ≤ h x -
        (normalizedLogDiscriminant F.F + count s.M s.Δ.support F.desc + ε*h x) := by
    filter_upwards [eventually_ge_atTop 1] with N hn
    rintro _ ⟨z,le,ne,rfl,low⟩
    refine ⟨minimal (s.pt z),degreeOne.le,?_⟩
    rw [show normalizedLogDiscriminant (minimal (s.pt z)).F = 0 from noDisc,zero_add]
    change _ ≤ _ - (count s.M s.Δ.support (s.pt z) + _)
    linarith only [upper z ne, mul_le_mul_of_nonneg_left (logShift s hn le ne) ep.le,
      mul_le_mul_of_nonneg_left low (sub_nonneg.mpr el.le),congrArg (· * Real.log N) ea]
  filter_upwards [hz h h wh wh u _ _ (by positivity) tr] with N hN
  intro z hle off
  obtain ⟨hq,hf⟩ := (away_mul _ _ _).mp off
  change evalZ z (f-s.r) ≠ 0 at hf
  rw [map_sub,map_natCast,sub_ne_zero] at hf
  have ne : level f z ≠ s.r := by
    change (evalZ z f : ℝ) ≠ s.r
    exact_mod_cast hf
  exact ⟨ne,lt_of_not_ge fun bad => hq (pull z (hN _ ⟨z,hle,ne,rfl,bad⟩))⟩


/-- A plane frame and a single denominator clearing it and its dual in all
    local lattices, including those over the localization primes. -/
structure LogFrame (s : Surface f) where
  model : Model s.π s.L
  b : StalkCoordinates s.L
  met : Hermitian s.π b
  U : s.X.Opens
  frame : Γ(s.L,U)
  generates : ∀ x hx, Generates s.L frame x hx
  inside : ∀ z, supp (s.pt z).val ∈ U
  a : Plane → ground
  coord : ∀ z, a z = OAI.NumberTheory.Vojta.value b frame (s.pt z).val (inside z)
  nz : ∀ z, a z ≠ 0
  refs : ∀ z, Frames model b (s.pt z)
  Q : ℕ
  pos : Q ≠ 0
  reg : ∀ z w e, Frame model b (s.pt z) w e →
    algebraMap ground (Kv w) ((Q:ground) * a z / e) ∈ Ov w
  dual : ∀ z w e, Frame model b (s.pt z) w e →
    algebraMap ground (Kv w) (e / (a z / Q)) ∈ Ov w

variable {s} (F : LogFrame s)

def LogFrame.normAt (z : Plane) : ℝ :=
  Real.exp (∑ v : InfinitePlace ground, (v.mult:ℝ) *
    Real.log (F.met.scale (spMap v.embedding ≫ (s.pt z).val) * ‖v.embedding (F.a z)‖))

theorem dualBound {X : Scheme.{0}} {π : X ⟶ sp ℚ} {L : X.Modules} {m : Model π L}
    {b : StalkCoordinates L} {x : Pt π ground} (T : Frames m b x)
    {a : ground} (ha : a ≠ 0)
    (reg : ∀ w e, Frame m b x w e → algebraMap ground (Kv w) (e / a) ∈ Ov w) :
    (∑ᶠ w, logAbsoluteNorm w * (ord m b x w 1 : ℝ)) ≤
     - ∑ v : InfinitePlace ground, (v.mult:ℝ) * Real.log ‖v.embedding a‖ := by
  rw [← productLogs ha, finsum_congr (logOrder T)]
  apply finsum_le_finsum (finiteFrames T) (finiteLogs ha)
  intro w
  have h := reg w (T.e w) (T.ref w)
  rw [Ov,Valuation.mem_valuationSubring_iff,atCompletion,Valuation.map_div] at h
  have hp : 0 < w.valuation ground a := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ha)
  have hl := (WithZero.log_le_log ((map_ne_zero _).mpr (T.ne w)) hp.ne').mpr
    (by simpa only [one_mul] using (div_le_iff₀ hp).mp h)
  have hn : 0 ≤ logAbsoluteNorm w := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
  change Real.log (Seat57.place w (T.e w)) ≤ Real.log (Seat57.place w a)
  rw [logPlace w ha, logPlace w (T.ne w)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hn

theorem normalized (z : Plane) :
    |exactHeight F.model F.b F.met (geometric (s.pt z)) + Real.log (F.normAt z)| ≤
      Real.log F.Q := by
  have hq := F.pos
  have hn := F.nz z
  have lo := finiteBound (F.refs z) (a := F.Q * F.a z) (by positivity) (j := 1)
    (by simpa only [pow_one] using F.reg z)
  have hi := dualBound (F.refs z) (a := F.a z / F.Q) (by positivity) (F.dual z)
  have hw : ∑ v : InfinitePlace ground, (v.mult:ℝ) = 1 := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq,degreeOne,Nat.cast_one]
  have pn (v : InfinitePlace ground) : ‖v.embedding (F.a z)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hn)
  have qn : (F.Q:ℝ) ≠ 0 := by positivity
  simp only [map_mul,map_natCast,norm_mul,Complex.norm_natCast, Real.log_mul qn (pn _),
    mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul,Nat.cast_one] at lo
  simp only [map_div₀,map_natCast,norm_div,Complex.norm_natCast, Real.log_div (pn _) qn,
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul] at hi
  rw [exactFormula _ _ _ _ (minimal (s.pt z)), LogFrame.normAt, Real.log_exp]
  change |formula F.model F.b F.met (s.pt z) 1 + _| ≤ _
  rw [formula,degreeOne,Nat.cast_one,div_one]
  simp only [map_one,norm_one,mul_one, Real.log_mul (F.met.pos _).ne' (pn _),
    mul_add,Finset.sum_add_distrib]
  rw [abs_le]
  constructor <;> linarith only [lo,hi]

def weight (F : LogFrame s) (z : Plane) := |level f z - s.r| * F.normAt z

theorem modelWeight (cap : Capture) {τ : ℝ} (ht : 0 < τ) :
    ∃ P : BinaryPolynomial, P ≠ 0 ∧
      ∀ᶠ N : ℝ in atTop, ∀ z, |level f z| ≤ N → away P z →
        ((F.Q:ℝ)⁻¹ * N^(-τ)) ≤ weight F z := by
  obtain ⟨P,hp,ex⟩ := heightCut s cap ht
  refine ⟨P,hp,?_⟩
  filter_upwards [ex _ (exactWeil F.model F.b F.met),eventually_gt_atTop 0] with N hu hn
  intro z hv off
  obtain ⟨ne,h⟩ := hu z hv off
  have pos : 0 < |level f z - s.r| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have pm : 0 < F.normAt z := Real.exp_pos _
  have hq := F.pos
  unfold weight
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_inv,Real.log_rpow hn,
    Real.log_mul pos.ne' pm.ne']
  linarith only [h,(abs_le.mp (normalized F z)).1]

variable (s)

/-- Polynomial size on the complement of two fixed cuts, using actual
    sections with the indicated quotient, before choosing a second model. -/
theorem polynomialHeight (cap : Capture) {g : BinaryPolynomial} {j : ℕ}
    {m : Model s.π s.L} {b : StalkCoordinates s.L} {H : Hermitian s.π b}
    (S : Sections m b H s.ι s.compat g j) :
    ∃ P : BinaryPolynomial, P ≠ 0 ∧
      ∀ᶠ N : ℝ in atTop, ∀ z, |level f z| ≤ N → away P z →
        |level g z| ≤ N^(2*j+1) := by
  obtain ⟨P,hP,ex⟩ := heightCut s cap (τ := 1) one_pos
  obtain ⟨Q,hQ,h,C,wh,low⟩ := sectionHeight s.dense S
  refine ⟨P*Q,mul_ne_zero hP hQ,?_⟩
  filter_upwards [ex h wh,eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop
      ((j:ℝ)*Real.log (1+s.r : ℝ)+C))] with N hu hn he
  intro z hv off
  obtain ⟨o₁,o₂⟩ := (away_mul _ _ _).mp off
  obtain ⟨ne,hi⟩ := hu z hv o₁
  have hh := low z o₂
  rw [lifted_value] at hh
  have up : h (geometric (s.pt z)) ≤ 2*Real.log N + Real.log (1+s.r : ℝ) := by
    linarith only [hi,logShift s hn hv ne]
  have np : 0 < N := by linarith
  apply le_trans (le_max_right 1 _)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
  push_cast
  change Real.log (max 1 |level g z|) ≤ j*h (geometric (s.pt z)) + C at hh
  linarith only [hh,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) j),he]

end Geometry

section Area
open MeasureTheory Set Shears57

abbrev XY := ℝ × ℝ
def square : Set XY := Icc 0 1 ×ˢ Icc 0 1
theorem squareMeas : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc

/-- Both ordinary and logarithmic axes in a rescaled chart. -/
def axis (boundary : Bool) (t h : ℝ) := if boundary then |h| / |t| else |h|

theorem axisBound {a t h : ℝ} (b : Bool)
    (reg : b = false → a ≤ |h|) (logarithmic : b = true → t ≠ 0 ∧ a*|t| ≤ |h|) :
    a ≤ axis b t h := by
  cases b
  · exact reg rfl
  obtain ⟨ne,le⟩ := logarithmic rfl
  exact (le_div_iff₀ (abs_pos.mpr ne)).mpr le

/-- Local data on a unit parameter square. The determinant is that of
    the map to the actual slicing coordinates, including both changes of scale. -/
structure Patch (W c : ℝ) (zone : Set XY) where
  g : XY → XY
  dg : XY → XY →L[ℝ] XY
  diff : ∀ x ∈ square, HasFDerivWithinAt g (dg x) square x
  inj : InjOn g square
  inside : MapsTo g square zone
  b₁ : Bool
  b₂ : Bool
  t : XY → XY
  h₁ : ℝ
  h₂ : ℝ
  factor : XY → ℝ
  first : ∀ x ∈ square, c ≤ axis b₁ (t x).1 h₁
  second : ∀ x ∈ square, c ≤ axis b₂ (t x).2 h₂
  unitBound : ∀ x ∈ square, c * W ≤ factor x
  jac : ∀ x ∈ square,
    |(dg x).det| = factor x * axis b₁ (t x).1 h₁ * axis b₂ (t x).2 h₂

theorem lowerArea {W c : ℝ} {zone : Set XY} (hw : 0 ≤ W) (hc : 0 < c)
    (P : Patch W c zone) :
    ENNReal.ofReal (c^3*W) ≤ (volume.prod volume) (P.g '' square) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image _ squareMeas P.diff P.inj]
  have h : (volume.prod volume) square = 1 := by
    rw [square,Measure.prod_prod,Real.volume_Icc]
    norm_num
  apply le_trans (b := ∫⁻ _ in square, ENNReal.ofReal (c^3*W) ∂volume.prod volume)
  · rw [setLIntegral_const, h, mul_one]
  apply setLIntegral_mono' squareMeas
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  rw [P.jac x hx,show c^3*W = c*W*c*c by ring]
  exact mul_le_mul (mul_le_mul (P.unitBound x hx) (P.first x hx) hc.le
    (le_trans (by positivity) (P.unitBound x hx))) (P.second x hx) hc.le
    (mul_nonneg (le_trans (by positivity) (P.unitBound x hx)) (hc.le.trans (P.first x hx)))

/-- At most n intervals of radius R at each ordinate. No measurability
    or continuity of the interval centres as functions of the row is needed. -/
def Windows (zone : Set XY) (n : ℕ) (R Y : ℝ) : Prop :=
  (∀ p ∈ zone, |p.2| ≤ Y) ∧ ∀ v : ℝ, ∃ T : Finset ℝ, T.card ≤ n ∧
    ∀ u : ℝ, (u,v) ∈ zone → ∃ a ∈ T, |u-a| ≤ R

theorem upperArea {zone : Set XY} {R Y : ℝ} {n : ℕ}
    (w : Windows zone n R Y) (hr : 0 ≤ R)
    {E : Set XY} (me : MeasurableSet E) (sub : E ⊆ zone) :
    (volume.prod volume) E ≤ ENNReal.ofReal (n * (2*R) * (2*Y)) := by
  rw [Measure.prod_apply_symm me]
  let C := ENNReal.ofReal ((n:ℝ)*(2*R))
  apply le_trans (b := ∫⁻ v, (Icc (-Y) Y).indicator (fun _ => C) v)
  · apply lintegral_mono
    intro v
    by_cases hv : v ∈ Icc (-Y) Y
    · rw [indicator_of_mem hv]
      obtain ⟨T,ct,near⟩ := w.2 v
      let B := fun a : ℝ => Icc (a-R) (a+R)
      have cover : (fun u => (u,v)) ⁻¹' E ⊆ ⋃ a ∈ T, B a := by
        intro u hu
        obtain ⟨a,ha,d⟩ := near u (sub hu)
        refine mem_iUnion₂.mpr ⟨a,ha,?_⟩
        rw [abs_sub_le_iff] at d
        exact ⟨by linarith,by linarith⟩
      refine (measure_mono cover).trans ((measure_biUnion_finset_le T B).trans ?_)
      have eq (a : ℝ) : volume (B a) = ENNReal.ofReal (2*R) := by
        rw [Real.volume_Icc,show a+R-(a-R) = 2*R by ring]
      simp only [eq,Finset.sum_const,nsmul_eq_mul]
      unfold C
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ct) (by positivity)
    have emp : (fun u => (u,v)) ⁻¹' E = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hv (abs_le.mp (w.1 (u,v) (sub hu)))
    change volume ((fun u => (u,v)) ⁻¹' E) ≤ _
    rw [emp,measure_empty]
    exact bot_le
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    show Y - -Y = 2*Y by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)*(2*R))]

theorem sliceBound {zone : Set XY} {R Y W c : ℝ} {n : ℕ}
    (P : Patch W c zone) (hw : 0 ≤ W) (hc : 0 < c)
    (w : Windows zone n R Y) (hr : 0 ≤ R) (hy : 0 ≤ Y) :
    c^3 * W ≤ n * (2*R) * (2*Y) := by
  have me := squareMeas.image_of_continuousOn_injOn
    (show ContinuousOn P.g square from fun x hx => (P.diff x hx).continuousWithinAt) P.inj
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((lowerArea hw hc P).trans (upperArea w hr me P.inside.image_subset))

end Area

section Slabs
open Set Shears57 Polynomial
variable {S : Finset Idx} {a : Idx → ℝ} {j : ℕ} {U V m X : ℝ}

def band (S : Finset Idx) (a : Idx → ℝ) (X U V : ℝ) : Set XY :=
  {p | |V| ≤ 2*|p.2| ∧ |p.2| ≤ 2*|V| ∧ |U*V| ≤ 2*|p.1*p.2| ∧
    |p.1*p.2| ≤ 2*|U*V| ∧ |poly S a p.1 p.2| ≤ X}

def Outward (S : Finset Idx) (a : Idx → ℝ) (X U V r : ℝ) : Prop :=
  ∀ u v w : ℝ, |V| ≤ 2*|v| → |U*V| ≤ 2*|u*v| → |u*v| ≤ 2*|U*V| →
    (∀ z : ℝ, 1 ≤ z → |u*v| * (z-1) ≤ w → |poly S a (u*z) v| ≤ X) → w < r

theorem rowPolynomial (box : ∀ q ∈ S, q.1 ≤ j) (a : Idx → ℝ) (v : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ j ∧ ∀ u, p.eval u = poly S a u v := by
  refine ⟨∑ q ∈ S, C (a q * v^q.2) * Polynomial.X^q.1,
    natDegree_sum_le_of_forall_le _ _ (fun q hq =>
      (natDegree_C_mul_X_pow_le _ _).trans (box q hq)),fun u => ?_⟩
  rw [eval_finsetSum,poly]
  apply Finset.sum_congr rfl
  intro q _
  rw [eval_mul,eval_C,eval_pow,eval_X,term]
  ring

theorem outwardWindows {r : ℝ} (box : ∀ q ∈ S, q.1 ≤ j)
    (vp : 0 < |V|) (hx : 0 ≤ X) (out : Outward S a X U V r) :
    Windows (band S a X U V) (2*j) (2*r/|V|) (2*|V|) := by
  refine ⟨fun p hp => hp.2.1, fun v => ?_⟩
  obtain ⟨p,hp,ev⟩ := rowPolynomial box a v
  let q := p^2 - C (X^2)
  have dq : q.natDegree ≤ 2*j := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_pow]
      exact Nat.mul_le_mul_left 2 hp
    simp
  refine ⟨q.roots.toFinset,q.roots.toFinset_card_le.trans ((card_roots' q).trans dq),?_⟩
  intro u h
  obtain ⟨hv,_,hm,hM,sub⟩ := h
  change |V| ≤ 2*|v| at hv
  change |poly S a u v| ≤ X at sub
  have fail : ¬ ∀ z : ℝ, 1 ≤ z → |u*v| * (z-1) ≤ r → |poly S a (u*z) v| ≤ X :=
    fun all => (lt_irrefl r) (out u v r hv hm hM all)
  push Not at fail
  obtain ⟨z,hz,dist,esc⟩ := fail
  have eq (t : ℝ) : q.eval (u*t) = (poly S a (u*t) v)^2 - X^2 := by
    simp only [q,eval_sub,eval_pow,eval_C,ev]
  have low : q.eval (u*1) ≤ 0 := by
    rw [eq,mul_one,sub_nonpos,sq_le_sq,abs_of_nonneg hx]
    exact sub
  have high : 0 < q.eval (u*z) := by
    rw [eq,sub_pos,sq_lt_sq,abs_of_nonneg hx]
    exact esc
  have hq : q ≠ 0 := by
    intro e
    rw [e,eval_zero] at high
    exact lt_irrefl _ high
  obtain ⟨t,ht,root⟩ := intermediate_value_Icc hz
    (q.continuous.comp (continuous_const.mul continuous_id')).continuousOn
    (show (0:ℝ) ∈ Icc (q.eval (u*1)) (q.eval (u*z)) from ⟨low,high.le⟩)
  refine ⟨u*t, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr root),?_⟩
  have dt : |u*v| * (t-1) ≤ r :=
    (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl 1)) (abs_nonneg _)).trans dist
  rw [abs_mul] at dt
  rw [show u-u*t = -(u*(t-1)) by ring,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.1),
    le_div_iff₀ vp]
  nlinarith only [dt,mul_le_mul_of_nonneg_left hv
    (mul_nonneg (abs_nonneg u) (sub_nonneg.mpr ht.1))]

theorem integrated {W c : ℝ} (box : ∀ q ∈ S, q.1 ≤ j)
    (vp : 0 < |V|) (hx : 0 ≤ X) (hm : 0 < m) (hw : 0 ≤ W) (hc : 0 < c)
    (out : Outward S a X U V (cost j/m)) (P : Patch W c (band S a X U V)) :
    c^3 * W ≤ 32 * j * cost j / m := by
  have ck : 0 < cost j := lt_of_lt_of_le one_pos (cost_one j)
  apply le_trans (sliceBound P hw hc (outwardWindows box vp hx out)
    (by positivity) (by positivity))
  push_cast
  exact le_of_eq (by field_simp; ring)
end Slabs


section Lattice
open Shears57 Set

structure Lattice where
  p : Plane → XY
  inj : Function.Injective p
  D : ℕ
  L : ℕ
  hd : 0 < D
  hl : 0 < L
  mesh : Grid D L (range p)

def start : Lattice where
  p z := (z.1,z.2)
  inj := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa using h
  D := 1
  L := 1
  hd := one_pos
  hl := one_pos
  mesh := gridStart

def Lattice.swap (G : Lattice) : Lattice where
  p := Prod.swap ∘ G.p
  inj := Prod.swap_injective.comp G.inj
  D := G.D
  L := G.L
  hd := G.hd
  hl := G.hl
  mesh := by rw [range_comp]; exact gridSwap G.mesh

def Lattice.move (G : Lattice) (c : ℚ) (n : ℕ) : Lattice where
  p := shear c n ∘ G.p
  inj := (shear c n).injective.comp G.inj
  D := c.den*G.D^(n+1)
  L := G.L*(c.den*G.D^(n+1))
  hd := Nat.mul_pos c.den_pos (pow_pos G.hd _)
  hl := Nat.mul_pos G.hl (Nat.mul_pos c.den_pos (pow_pos G.hd _))
  mesh := by rw [range_comp]; exact gridShear G.hd G.mesh c n

def step (G : Lattice) (c : ℚ) (n : ℕ) (b d : ℝ) : Lattice :=
  if d < b then (G.move c n).swap else G.move c n

def reach (G : Lattice) : Prop :=
  ∀ P : Lattice → Prop, P start → P start.swap →
    (∀ W, P W → ∀ c n b d, P (step W c n b d)) → P G

theorem intervalCount {D a R : ℝ} (hd : 0 < D) (hr : 0 ≤ R)
    (T : Finset ℝ) (h : ∀ x ∈ T, (∃ i : ℤ, D*x = i) ∧ |x-a| ≤ R) :
    (T.card : ℝ) ≤ 2*D*R+1 := by
  let lo := ⌈D*(a-R)⌉
  let hi := ⌊D*(a+R)⌋
  choose! k hk using fun x hx => (h x hx).1
  have bound := Finset.card_le_card_of_injOn (s := T) (t := Finset.Icc lo hi) k
    (by
      intro x hx
      have d := abs_le.mp (h x hx).2
      rw [Finset.mem_coe,Finset.mem_Icc]
      constructor
      · apply Int.ceil_le.mpr
        rw [← hk x hx]
        exact mul_le_mul_of_nonneg_left (by linarith) hd.le
      apply Int.le_floor.mpr
      rw [← hk x hx]
      exact mul_le_mul_of_nonneg_left (by linarith) hd.le)
    (by
      intro x hx y hy e
      exact mul_left_cancel₀ hd.ne' (by rw [hk x hx,hk y hy,e]))
  rw [Int.card_Icc] at bound
  apply le_trans (Nat.cast_le.mpr bound)
  by_cases he : 0 ≤ hi + 1 - lo
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg he,Int.cast_sub,Int.cast_add,Int.cast_one]
    unfold hi lo
    linarith [Int.floor_le (D*(a+R)),Int.le_ceil (D*(a-R))]
  rw [Int.toNat_eq_zero.mpr (le_of_not_ge he),Nat.cast_zero]
  positivity

theorem windowCount {zone : Set XY} {R Y : ℝ} {n : ℕ}
    (w : Windows zone n R Y) (hr : 0 ≤ R) (hy : 0 ≤ Y)
    (G : Lattice) (T : Finset ℚ) (z : ℚ → Plane) (inj : InjOn z T)
    (sub : ∀ i ∈ T, G.p (z i) ∈ zone) :
    (T.card:ℝ) ≤ (2*G.D*Y+1) * (n*(2*G.D*R+1)) := by
  let y := fun i => (G.p (z i)).2
  let x := fun i => (G.p (z i)).1
  have hd : 0 < (G.D:ℝ) := by exact_mod_cast G.hd
  have rows : ((T.image y).card:ℝ) ≤ 2*G.D*Y+1 := by
    apply intervalCount (a := 0) hd hy
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    rw [sub_zero]
    exact ⟨(G.mesh _ (mem_range_self (z i))).2.1, w.1 _ (sub i hi)⟩
  rw [Finset.card_eq_sum_card_image y T,Nat.cast_sum]
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((n:ℝ)*(2*G.D*R+1)) ?_) ?_
  · intro v _
    let B := T.filter fun i => y i = v
    let A := B.image x
    have e : A.card = B.card := by
      apply Finset.card_image_of_injOn
      intro i hi k hk ex
      obtain ⟨hi,hiv⟩ := Finset.mem_filter.mp hi
      obtain ⟨hk,hkv⟩ := Finset.mem_filter.mp hk
      exact inj hi hk (G.inj (Prod.ext ex (hiv.trans hkv.symm)))
    change (B.card:ℝ) ≤ _
    rw [← e]
    obtain ⟨J,hj,near⟩ := w.2 v
    let part := fun a : ℝ => A.filter fun u => |u-a| ≤ R
    have cover : A ⊆ J.biUnion part := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hi,hiv⟩ := Finset.mem_filter.mp hi
      obtain ⟨a,ha,le⟩ := near (x i) (by rw [← hiv]; exact sub i hi)
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hu,le⟩⟩
    apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card cover).trans Finset.card_biUnion_le))
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_card_nsmul _ _ (2*G.D*R+1) ?_)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    intro a _
    apply intervalCount (a := a) hd hr
    intro u hu
    obtain ⟨hA,hR⟩ := Finset.mem_filter.mp hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨(G.mesh _ (mem_range_self (z i))).1,hR⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right rows (by positivity)

end Lattice


section Selections
open Shears57

abbrev Region := ℝ → Plane → Prop

structure Sample (f : BinaryPolynomial) (X : ℝ) (T : Finset ℚ) (z : ℚ → Plane) : Prop where
  inj : Set.InjOn z T
  eq : ∀ i ∈ T, integerEvaluation f (z i) = i
  size : ∀ i ∈ T, |(i:ℝ)| ≤ X/2

theorem Sample.bound {X : ℝ} {T : Finset ℚ} {z : ℚ → Plane}
    (h : Sample f X T z) {i : ℚ} (hi : i ∈ T) : |level f (z i)| ≤ X := by
  rw [level,h.eq _ hi]
  linarith [h.size i hi,abs_nonneg (i:ℝ)]

/-- Every fixed cut, exponent loss, multiplier and starting scale are
    chosen before a single common set of representatives. -/
def Large (f : BinaryPolynomial) (R : Region) : Prop :=
  ∀ P : BinaryPolynomial, P ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ K Z : ℝ,
    ∃ X : ℝ, Z ≤ X ∧ 1 ≤ X ∧ ∃ T z, Sample f X T z ∧ K * X^(1-ε) < (T.card:ℝ) ∧
      ∀ i ∈ T, away P (z i) ∧ X^(1-ε) ≤ |(i:ℝ)| ∧ R X (z i)

theorem raisePower {b d : ℝ} (h : b < d) (K : ℝ) :
    ∀ᶠ X : ℝ in atTop, K * X^b < X^d := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop K)] with X hp he
  rwa [Real.rpow_sub hp,lt_div_iff₀ (by positivity)] at he

theorem many {R : Region} (h : Large f R)
    (P : BinaryPolynomial) (hp : P ≠ 0) (ε : ℝ) (he : 0 < ε) (K : ℝ) (q : ℝ → Prop)
    (hq : ∀ᶠ X in atTop, q X) :
    ∃ X : ℝ, q X ∧ 1 ≤ X ∧ ∃ T z, Sample f X T z ∧ K * X^(1-ε) < (T.card:ℝ) ∧
      ∀ i ∈ T, away P (z i) ∧ X^(1-ε) ≤ |(i:ℝ)| ∧ R X (z i) := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp hq
  obtain ⟨X,hx,e⟩ := h P hp ε he K Z
  exact ⟨X,hZ X hx,e⟩

theorem smallLevels {X : ℝ} (hx : 0 ≤ X) {D : ℕ} (hd : 0 < D)
    (clr : ∀ z, ∃ a : ℤ, (D:ℚ) * integerEvaluation f z = a)
    {T : Finset ℚ} (h : Levels f X T) : (T.card:ℝ) ≤ 2*D*X+1 := by
  let S := T.image (fun i : ℚ => (i:ℝ))
  have e : S.card = T.card := Finset.card_image_of_injective _ Rat.cast_injective
  rw [← e]
  apply intervalCount (a := 0) (by exact_mod_cast hd) hx
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨z,rfl⟩,b⟩ := h i hi
  obtain ⟨a,ha⟩ := clr z
  exact ⟨⟨a,by exact_mod_cast ha⟩,by rwa [sub_zero]⟩

theorem survives (hf : ∀ z, 0 ≤ integerEvaluation f z) (bad : ¬Saving f) :
    Large f (fun _ _ => True) := by
  intro P hp ε he K Z
  obtain ⟨D,hd,clr⟩ := clearBinary f
  obtain ⟨C,δ,hδ,cut⟩ := Split55.fixedCurve f P hf hp
  let η := min ε (min δ 1) / 2
  have hη : 0 < η := by unfold η; positivity
  have le : η < ε := by unfold η; linarith [min_le_left ε (min δ 1)]
  have ld : η < δ := by unfold η; linarith [min_le_right ε (min δ 1), min_le_left δ (1:ℝ)]
  have l1 : η < 1 := by unfold η; linarith [min_le_right ε (min δ 1), min_le_right δ (1:ℝ)]
  let A := (1/2:ℝ)^(1-η)
  have ap : 0 < A := by unfold A; positivity
  have gap (b c : ℝ) (lt : b < 1-η) :
      ∀ᶠ X : ℝ in atTop, c*X^b < (A/4)*X^(1-η) := by
    filter_upwards [raisePower lt (c/(A/4))] with X hg
    rwa [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm _ (A/4)] at hg
  obtain ⟨B,good⟩ := eventually_atTop.mp
    (((((cut.and (gap (1-ε) K (by linarith))).and
      (gap (1-ε) (2*D) (by linarith))).and (gap (1-δ) C (by linarith))).and
        (gap 0 1 (by linarith))).and (eventually_ge_atTop (max 1 Z)))
  obtain ⟨N,hN,L,lv,big⟩ := noSaving bad η (max B 1) hη
  let X := 2*N
  have hn : 1 < N := (le_max_right _ _).trans_lt hN
  have hx : B ≤ X := by unfold X; linarith [le_max_left B (1:ℝ)]
  obtain ⟨⟨⟨⟨⟨hc,gk⟩,gs⟩,gc⟩,go⟩,hZ⟩ := good X hx
  have xp := (le_max_left _ _).trans hZ
  rw [Real.rpow_zero,one_mul] at go
  have e : N^(1-η) = A*X^(1-η) := by
    unfold A
    rw [← Real.mul_rpow (by norm_num) (by linarith : 0 ≤ X)]
    congr 1
    unfold X
    ring
  rw [e] at big
  obtain ⟨z,hz,iz⟩ := chooseLevels lv
  let U := L.filter fun i => away P (z i)
  let V := U.filter fun i : ℚ => X^(1-ε) ≤ |(i:ℝ)|
  have ul : U ⊆ L := Finset.filter_subset _ _
  have vu : V ⊆ U := Finset.filter_subset _ _
  have vl : V ⊆ L := vu.trans ul
  have cc : ((L.filter fun i => ¬away P (z i)).card:ℝ) ≤ C * X^(1-δ) := by
    apply hc
    intro i hi
    obtain ⟨hi,neg⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨z i,not_not.mp neg,(hz i hi).1⟩,(hz i hi).2.trans (by unfold X; linarith)⟩
  have cs : ((U.filter fun i : ℚ => ¬X^(1-ε) ≤ |(i:ℝ)|).card:ℝ) ≤ 2*D*X^(1-ε)+1 := by
    apply smallLevels (X := X^(1-ε)) (Real.rpow_pos_of_pos (by linarith : 0 < X) _).le hd clr
    intro i hi
    obtain ⟨hi,neg⟩ := Finset.mem_filter.mp hi
    exact ⟨(lv i (ul hi)).1,(lt_of_not_ge neg).le⟩
  have ca := congrArg (Nat.cast : ℕ → ℝ)
    (Finset.card_filter_add_card_filter_not (s := L) (fun i => away P (z i)))
  have cb := congrArg (Nat.cast : ℕ → ℝ)
    (Finset.card_filter_add_card_filter_not (s := U) (fun i : ℚ => X^(1-ε) ≤ |(i:ℝ)|))
  rw [Nat.cast_add] at ca cb
  refine ⟨X,(le_max_right _ _).trans hZ,xp,V,z,⟨iz.mono vl,fun i hi => (hz i (vl hi)).1,
    fun i hi => (hz i (vl hi)).2.trans (by unfold X; linarith)⟩,?_,?_⟩
  · unfold V
    linarith only [ca,cb,cc,cs,big,gk,gs,gc,go]
  intro i hi
  obtain ⟨hu,le⟩ := Finset.mem_filter.mp hi
  exact ⟨(Finset.mem_filter.mp hu).2,le,trivial⟩

theorem sequenceOff {R : Region} (h : Large f R) (P : BinaryPolynomial) (hp : P ≠ 0) :
    ∃ (X : ℕ → ℝ) (T : ℕ → Finset ℚ) (z : ℕ → ℚ → Plane), Tendsto X atTop atTop ∧
      ∀ n : ℕ, Sample f (X n) (T n) (z n) ∧ (X n)^(1-1/((n:ℝ)+1)) < ((T n).card:ℝ) ∧
        ∀ i ∈ T n, away P (z n i) ∧ (X n)^(1-1/((n:ℝ)+1)) ≤ |(i:ℝ)| ∧ R (X n) (z n i) := by
  choose X hx _ rest using fun n : ℕ => h P hp (1/((n:ℝ)+1)) (by positivity) 1 n
  choose T z e using rest
  exact ⟨X,T,z,tendsto_atTop_mono hx tendsto_natCast_atTop_atTop,by simpa only [one_mul] using e⟩

end Selections


section Negative
open Shears57 Cusp56

variable {G : Lattice}

/-- Data for the two real linear forms, with a denominator for their
    trace and norm. The shifts need not themselves be rational. -/
structure PairData where
  c : ℝ
  c' : ℝ
  ic : Irrational c
  ic' : Irrational c'
  ne : c ≠ c'
  r : ℝ
  t : ℝ
  H : ℝ
  hh : 0 < H
  tr : ∃ i : ℤ, H*(c+c') = i
  nm : ∃ i : ℤ, H*(c*c') = i
  int : ∃ i : ℤ, H = i

def PairData.u (B : PairData) (G : Lattice) (z : Plane) :=
  (G.p z).1 - B.c*(G.p z).2 - B.r
def PairData.v (B : PairData) (G : Lattice) (z : Plane) :=
  (G.p z).1 - B.c'*(G.p z).2 - B.t

structure Translated (f : BinaryPolynomial) (G : Lattice) extends PairData where
  S : Finset Idx
  a : Idx → ℝ
  j : ℕ
  K : ℝ
  A : ℝ
  ha : 0 ≤ A
  hj : (j,j) ∈ S
  deg : 3 ≤ j
  box : ∀ q ∈ S, q.1 ≤ j
  coef : ∀ q ∈ S, a q ≠ 0
  ratio : Ratio S a j K
  hk : 1 ≤ K
  identity : ∀ z, poly S a (toPairData.u G z) (toPairData.v G z) = level f z

def strip (B : Translated f G) : Region := fun X z =>
  1 ≤ |B.v G z| ∧ |B.v G z| ≤ X^B.A ∧ 4*B.K*|B.u G z| < 1

def modelBand (B : Translated f G) {s : Surface f} (F : LogFrame s) (c : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ z, strip B X z → |level f z| ≤ X/2 →
    2*(X^((1:ℝ)/8))^7 < |B.u G z * B.v G z| →
      Nonempty (Patch (weight F z) c (band B.S B.a X (B.u G z) (B.v G z)))

theorem scaleEight (B : Translated f G) :
    ∀ᶠ X : ℝ in atTop, let m := X^((1:ℝ)/8)
      1 ≤ m ∧ m^8 = X ∧ 2*m^7 ≤ X^((15:ℝ)/16) ∧ B.K < m^7 ∧
        2*cost B.j^B.j < |B.a (B.j,B.j)| * m^4 := by
  have bot := abs_pos.mpr (B.coef _ B.hj)
  filter_upwards [eventually_ge_atTop 1,
    raisePower (show (7:ℝ)/8 < 15/16 by norm_num) 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).eventually (eventually_gt_atTop B.K),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/8)).eventually
      (eventually_gt_atTop (2*cost B.j^B.j/|B.a (B.j,B.j)|))] with X hx sl th top
  have nn : 0 ≤ X := by linarith
  have he (n : ℕ) : (X^((1:ℝ)/8))^n = X^((n:ℝ)/8) := by
    rw [← Real.rpow_mul_natCast nn]
    congr 1
    ring
  dsimp only
  rw [he 8, he 7, he 4]
  rw [div_lt_iff₀ bot,mul_comm _ |B.a (B.j,B.j)|] at top
  exact ⟨Real.one_le_rpow hx (by norm_num), by norm_num,
    by simpa only [Nat.cast_ofNat] using sl.le,by simpa only [Nat.cast_ofNat] using th,
    by simpa only [Nat.cast_ofNat] using top⟩

theorem beatArea {E C τ ρ : ℝ} (hp : 0 < E) (gap : τ < ρ) :
    ∀ᶠ X : ℝ in atTop, C / X^ρ < E * X^(-τ) := by
  filter_upwards [raisePower (neg_lt_neg gap) (C/E),eventually_gt_atTop 0] with X h hx
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp,Real.rpow_neg hx.le,← div_eq_mul_inv,mul_comm _ E] at h
  exact h

/-- One uniform bound on every finite family in the strip, at the
    very same scale and with one fixed exception on the original plane. -/
theorem stripCount (cap : Capture) (B : Translated f G) {s : Surface f}
    (F : LogFrame s) {c : ℝ} (hc : 0 < c) (model : modelBand B F c) :
    ∃ P : BinaryPolynomial, P ≠ 0 ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T z, Sample f X T z → (∀ i ∈ T, away P (z i) ∧ strip B X (z i)) →
      (T.card:ℝ) ≤ slabCost G.D B.H B.A (1/32) * X^((31:ℝ)/32) := by
  obtain ⟨P,hP,wt⟩ := modelWeight F cap (τ := 1/16) (by norm_num)
  have hq := F.pos
  have lg := beatArea (E := c^3*(F.Q:ℝ)⁻¹) (C := 32*B.j*cost B.j) (by positivity)
    (show (1:ℝ)/16 < 1/8 by norm_num)
  refine ⟨P,hP,?_⟩
  filter_upwards [wt,model,scaleEight B,lg,eventually_ge_atTop 1] with X hw localBox sc gap hx
  intro T z sam good
  let m := X^((1:ℝ)/8)
  obtain ⟨hm,hX,sl,th,top⟩ := sc
  have hd : 0 < (G.D:ℝ) := by exact_mod_cast G.hd
  have mesh (i : ℚ) (_ : i ∈ T) :
      Mesh G.D 0 (G.p (z i)).1 ∧ Mesh G.D 0 (G.p (z i)).2 := by
    obtain ⟨x,y,_⟩ := G.mesh _ (Set.mem_range_self (z i))
    simpa only [Mesh,sub_zero] using And.intro x y
  have inj (i : ℚ) (hi : i ∈ T) (k : ℚ) (hk : k ∈ T)
      (e : (G.p (z i)).1 = (G.p (z k)).1) (d : (G.p (z i)).2 = (G.p (z k)).2) :
      i = k := sam.inj hi hk (G.inj (Prod.ext e d))
  have H := slabOrThin B.ic B.ic' hd B.hh B.tr B.nm B.int B.r B.t hx B.ha m hm hX sl T
    (fun i => (G.p (z i)).1) (fun i => (G.p (z i)).2) mesh inj
    (fun i hi => ⟨(good i hi).2.1,(good i hi).2.2.1⟩) B.hj B.deg B.box B.coef B.ratio
    B.hk th top (fun i hi => (B.identity _).trans (congrArg (Rat.cast : ℚ → ℝ) (sam.eq i hi)))
    (fun _ hi => by linarith [sam.size _ hi]) (fun i hi => (good i hi).2.2.2)
  rcases H with light|⟨i,hi,U,V,rfl,rfl,_,big,out⟩
  · exact light
  have lev : |level f (z i)| ≤ X/2 := by rw [level,sam.eq _ hi]; exact sam.size i hi
  obtain ⟨p⟩ := localBox (z i) (good i hi).2 lev big
  have lb := hw (z i) (sam.bound hi) (good i hi).1
  have xp : 0 < X := by linarith
  have wp : 0 ≤ weight F (z i) := le_trans (by positivity) lb
  have vpos : 0 < |B.v G (z i)| := lt_of_lt_of_le one_pos (good i hi).2.1
  have ub := integrated (m := m) B.box vpos xp.le
    (lt_of_lt_of_le one_pos hm) wp hc out p
  rw [mul_assoc (c^3)] at gap
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left lb (by positivity : 0 ≤ c^3)).trans ub) gap).elim

theorem noStrip (cap : Capture) (B : Translated f G) {s : Surface f}
    (F : LogFrame s) {c : ℝ} (hc : 0 < c) (model : modelBand B F c) :
    ¬Large f (strip B) := by
  intro h
  obtain ⟨P,hp,est⟩ := stripCount cap B F hc model
  obtain ⟨X,hX,_,T,z,sam,big,good⟩ := many h P hp (1/32) (by norm_num)
    (slabCost G.D B.H B.A (1/32)) _ est
  rw [show (1:ℝ)-1/32 = 31/32 by norm_num] at big
  exact (not_lt_of_ge (hX T z sam fun i hi => ⟨(good i hi).1,(good i hi).2.2⟩)) big

end Negative


section Compactness
open Set Topology Shears57
variable {R S : Region}

theorem Large.mono (h : Large f R)
    (sub : ∀ᶠ X : ℝ in atTop, ∀ z, R X z → S X z) : Large f S := by
  intro P hp ε he K Z
  obtain ⟨X,⟨hz,hs⟩,hx,T,z,a,b,g⟩ := many h P hp ε he K _
    ((eventually_ge_atTop Z).and sub)
  exact ⟨X,hz,hx,T,z,a,b,fun i hi => ⟨(g i hi).1,(g i hi).2.1,hs _ (g i hi).2.2⟩⟩

theorem Large.restrict (h : Large f R) {P : BinaryPolynomial} (hp : P ≠ 0)
    (sub : ∀ᶠ X : ℝ in atTop, ∀ z, |level f z| ≤ X/2 → away P z → R X z → S X z) :
    Large f S := by
  intro Q hq ε he K Z
  obtain ⟨X,⟨hz,hs⟩,hx,T,z,a,b,g⟩ := many h (P*Q) (mul_ne_zero hp hq) ε he K _
    ((eventually_ge_atTop Z).and sub)
  refine ⟨X,hz,hx,T,z,a,b,fun i hi => ?_⟩
  obtain ⟨e,l,r⟩ := g i hi
  obtain ⟨p,q⟩ := (away_mul _ _ _).mp e
  exact ⟨q,l,hs _ (by rw [level,a.eq i hi]; exact a.size i hi) p r⟩

theorem notEmpty (h : Large f R) :
    ∃ᶠ X : ℝ in atTop, ∃ z, R X z := by
  rw [frequently_atTop]
  intro Z
  obtain ⟨X,hx,_,T,z,_,big,g⟩ := h 1 one_ne_zero 1 one_pos 0 Z
  rw [zero_mul] at big
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp big)
  exact ⟨X,hx,z i,(g i hi).2.2⟩

theorem Large.split (h : Large f (fun X z => R X z ∨ S X z)) :
    Large f R ∨ Large f S := by
  by_contra! both
  obtain ⟨r,s⟩ := both
  unfold Large at r s
  push Not at r s
  obtain ⟨P,hp,e,he,K,Z,r⟩ := r
  obtain ⟨Q,hq,d,hd,L,Y,s⟩ := s
  let t := min e d
  obtain ⟨X,hx,h1,T,z,a,b,g⟩ := h (P*Q) (mul_ne_zero hp hq) t
    (lt_min he hd) (|K|+|L|) (max Z Y)
  have hn : 0 < X := by linarith
  have smaller (U : Finset ℚ) (hu : U ⊆ T) : Sample f X U z :=
    ⟨a.inj.mono hu,fun i hi => a.eq i (hu hi),fun i hi => a.size i (hu hi)⟩
  let test := fun i => R X (z i)
  let A := T.filter test
  let B := T.filter fun i => ¬test i
  have el := Real.rpow_le_rpow_of_exponent_le h1
    (sub_le_sub (le_refl (1:ℝ)) (show t ≤ e from min_le_left _ _))
  have dl := Real.rpow_le_rpow_of_exponent_le h1
    (sub_le_sub (le_refl (1:ℝ)) (show t ≤ d from min_le_right _ _))
  have ra : (A.card:ℝ) ≤ |K| *X^(1-t) := by
    refine le_trans (b := K*X^(1-e)) ?_
      (mul_le_mul (le_abs_self _) el (by positivity) (abs_nonneg _))
    by_contra! big
    obtain ⟨i,hi,fail⟩ := r X ((le_max_left _ _).trans hx) h1 A z
      (smaller A (Finset.filter_subset _ _)) big
    obtain ⟨hi,yes⟩ := Finset.mem_filter.mp hi
    obtain ⟨off,l,_⟩ := g i hi
    exact fail ((away_mul _ _ _).mp off).1 (el.trans l) yes
  have sb : (B.card:ℝ) ≤ |L| *X^(1-t) := by
    refine le_trans (b := L*X^(1-d)) ?_
      (mul_le_mul (le_abs_self _) dl (by positivity) (abs_nonneg _))
    by_contra! big
    obtain ⟨i,hi,fail⟩ := s X ((le_max_right _ _).trans hx) h1 B z
      (smaller B (Finset.filter_subset _ _)) big
    obtain ⟨hi,no⟩ := Finset.mem_filter.mp hi
    obtain ⟨off,l,or⟩ := g i hi
    exact fail ((away_mul _ _ _).mp off).2 (dl.trans l) (or.resolve_left no)
  have ca : A.card + B.card = T.card := Finset.card_filter_add_card_filter_not test
  rw [← ca,Nat.cast_add,add_mul] at b
  exact (not_lt_of_ge (add_le_add ra sb)) b

/-- Select a common limiting parameter without taking an infinite
    intersection of cuts. -/
theorem concentrate {α : Type} [PseudoMetricSpace α] {C : Set α}
    (hc : IsCompact C) (g : ℝ → Plane → α) (R : ℝ → Region)
    (mono : ∀ a b, 0 < a → a ≤ b → ∀ X z, R a X z → R b X z)
    (many' : ∀ e : ℝ, 0 < e → Large f (fun X z => R e X z ∧ g X z ∈ C)) :
    ∃ u ∈ C, ∀ e : ℝ, 0 < e → Large f (fun X z => R e X z ∧ dist (g X z) u < e) := by
  by_contra! neg
  let p := fun A : Set α => ∃ e : ℝ, 0 < e ∧ ¬Large f (fun X z => R e X z ∧ g X z ∈ A)
  have done : p C := by
    refine hc.induction_on (p := p) ?_ ?_ ?_ ?_
    · refine ⟨1,one_pos,fun bad => ?_⟩
      obtain ⟨_,z,hz⟩ := (notEmpty bad).exists
      exact hz.2
    · intro A B sub
      rintro ⟨e,he,h⟩
      exact ⟨e,he,fun bad => h (bad.mono (Eventually.of_forall fun X z u => ⟨u.1,sub u.2⟩))⟩
    · intro A B
      rintro ⟨a,ha,pa⟩ ⟨b,hb,pb⟩
      have hm := lt_min ha hb
      refine ⟨min a b,hm,fun bad => ?_⟩
      have hh : Large f (fun X z => (R a X z ∧ g X z ∈ A) ∨ (R b X z ∧ g X z ∈ B)) := by
        apply bad.mono
        refine Eventually.of_forall fun X z h => ?_
        rcases h.2 with l|r
        · exact Or.inl ⟨mono _ _ hm (min_le_left _ _) X z h.1,l⟩
        exact Or.inr ⟨mono _ _ hm (min_le_right _ _) X z h.1,r⟩
      exact hh.split.elim pa pb
    intro u hu
    obtain ⟨e,he,h⟩ := neg u hu
    exact ⟨Metric.ball u e,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u he),e,he,h⟩
  obtain ⟨e,he,h⟩ := done
  exact h (many' e he)

def expo (X x : ℝ) := Real.log (1+|x|) / Real.log X
def exps (G : Lattice) (X : ℝ) (z : Plane) : XY :=
  (expo X (G.p z).1,expo X (G.p z).2)
def near (G : Lattice) (a b e : ℝ) : Region :=
  fun X z => dist (exps G X z) (a,b) < e
def Critical (f : BinaryPolynomial) (G : Lattice) (a b : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → Large f (near G a b e)

theorem expoBounds {X x : ℝ} (hx : 1 < X) (x' : ℝ) :
    0 ≤ expo X x ∧ (expo X x ≤ x' ↔ 1+|x| ≤ X^x') := by
  have hp : 0 < X := by linarith
  unfold expo
  constructor
  · exact div_nonneg (Real.log_nonneg (by simp)) (Real.log_pos hx).le
  rw [div_le_iff₀ (Real.log_pos hx),← Real.log_rpow hp,
    Real.log_le_log_iff (by positivity) (by positivity)]

theorem Critical.swap {a b : ℝ} {G : Lattice} (h : Critical f G a b) :
    Critical f G.swap b a := by
  intro e he
  apply (h e he).mono
  refine Eventually.of_forall fun X z u => ?_
  change dist ((exps G X z).2,(exps G X z).1) (b,a) < e
  rw [Prod.dist_eq,max_comm]
  unfold near at u
  rw [Prod.dist_eq] at u
  exact u

end Compactness

section Reduction
open Set Shears57 OAI.NumberTheory.Vojta

theorem boundedStart (cap : Capture) (s : Surface f)
    {m : Model s.π s.L} {b : StalkCoordinates s.L} {H : Hermitian s.π b}
    {j : ℕ} (S : ∀ i : Fin 2, Sections m b H s.ι s.compat (MvPolynomial.X i) j)
    (big : Large f (fun _ _ => True)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Critical f start a b := by
  obtain ⟨P,hp,hx⟩ := polynomialHeight s cap (S 0)
  obtain ⟨Q,hq,hy⟩ := polynomialHeight s cap (S 1)
  let d : ℝ := ((2*j+1:ℕ):ℝ)+1
  let C := Icc (0,0) (d,d)
  have key {X x : ℝ} (hn : 2 ≤ X) (u : |x| ≤ X^(2*j+1)) :
      0 ≤ expo X x ∧ expo X x ≤ d := by
    obtain ⟨l,r⟩ := expoBounds (x := x) (by linarith : 1 < X) d
    refine ⟨l,r.mpr ?_⟩
    unfold d
    rw [Real.rpow_add (by linarith),Real.rpow_natCast,Real.rpow_one]
    nlinarith [one_le_pow₀ (n := 2*j+1) (show 1 ≤ X by linarith)]
  have h : Large f (fun X z => exps start X z ∈ C) := by
    apply big.restrict (mul_ne_zero hp hq)
    filter_upwards [hx,hy,eventually_ge_atTop 2] with X lx ly hn
    intro z hv off _
    obtain ⟨o,p⟩ := (away_mul _ _ _).mp off
    have h₁ := lx z (by linarith) o
    have h₂ := ly z (by linarith) p
    simp [level,integerEvaluation,evaluation] at h₁ h₂
    obtain ⟨a,b⟩ := key hn h₁
    obtain ⟨c,d⟩ := key hn h₂
    exact ⟨⟨a,c⟩,b,d⟩
  obtain ⟨⟨a,b⟩,mem,all⟩ := concentrate (f := f) (C := C) isCompact_Icc (exps start)
    (fun _ _ _ => True) (by simp) (fun _ _ => h.mono (Eventually.of_forall
      fun _ _ h' => ⟨trivial,h'⟩))
  exact ⟨a,b,mem.1.1,mem.1.2,fun e he => (all e he).mono
    (Eventually.of_forall fun _ _ hh => hh.2)⟩

def Falls (G : Lattice) (a b : ℝ) (n : ℕ) (c : ℚ) (D : ℝ) (e : ℝ) : Region :=
  fun X z => near G a b e X z ∧ (exps (G.move c n) X z).1 ∈ Icc 0 D

theorem chooseDrop {G : Lattice} {a b D : ℝ} {c : ℚ} {n : ℕ}
    (h : ∀ e, 0 < e → Large f (Falls G a b n c D e)) :
    ∃ d ∈ Icc 0 D, Critical f (step G c n b d) (max d b) (min d b) := by
  have mono : ∀ e r : ℝ, 0 < e → e ≤ r → ∀ X z, near G a b e X z → near G a b r X z :=
    fun _ _ _ le _ _ m => lt_of_lt_of_le m le
  obtain ⟨d,hd,u⟩ := concentrate (f := f) (C := Icc 0 D) isCompact_Icc
    (fun X z => (exps (G.move c n) X z).1) (near G a b) mono h
  have k : Critical f (G.move c n) d b := by
    intro e he
    apply (u e he).mono
    refine Eventually.of_forall fun X z h' => ?_
    obtain ⟨v,t⟩ := h'
    unfold near at v ⊢
    rw [Prod.dist_eq,max_lt_iff] at v ⊢
    exact ⟨t,v.2⟩
  refine ⟨d,hd,?_⟩
  by_cases lt : d < b
  · rw [step,ite_eq_left lt,max_eq_right lt.le,min_eq_left lt.le]
    exact k.swap
  rw [step,ite_eq_right lt,max_eq_left (le_of_not_gt lt),min_eq_right (le_of_not_gt lt)]
  exact k

theorem gridLoss {G : Lattice} {R : Region} {r y : ℝ} {n : ℕ}
    (hy : 0 ≤ y) (hy' : y < 1) (gap : r+y < 1)
    (zones : ∀ᶠ X : ℝ in atTop, ∀ T z, Sample f X T z → (∀ i ∈ T, R X (z i)) →
      ∃ E, Windows E n (X^r) (X^y) ∧ ∀ i ∈ T, G.p (z i) ∈ E) :
    ¬Large f R := by
  intro big
  let t := max r 0
  have ht : 0 ≤ t := le_max_right _ _
  have loss : y+t < 1 := by unfold t; rw [add_max]; simp only [max_lt_iff]; constructor <;> linarith
  let C := (2*(G.D:ℝ)+1)
  obtain ⟨X,hx,h1,T,z,sam,more,ok⟩ := many big 1 one_ne_zero (1-(y+t))
    (sub_pos.mpr loss) (C*(n*C)) _ zones
  rw [sub_sub_cancel] at more
  obtain ⟨E,ew,sub⟩ := hx T z sam (fun i hi => (ok i hi).2.2)
  have xp : 0 < X := by linarith
  have bound := windowCount ew (by positivity) (by positivity) G T z sam.inj sub
  have row : 2*G.D*X^y+1 ≤ C*X^y := by
    unfold C
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (Real.one_le_rpow h1 hy)
  have col : 2*G.D*X^r+1 ≤ C*X^t := by
    unfold C
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) (by positivity))
      (Real.one_le_rpow h1 ht)
  have up := mul_le_mul row (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg n))
    (by positivity) (by unfold C; positivity)
  apply (not_lt_of_ge (bound.trans up))
  rw [Real.rpow_add xp] at more
  convert more using 1
  ring

theorem Critical.live {G : Lattice} {a b : ℝ} (h : Critical f G a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a+b := by
  by_contra! lt
  let e := (1-(a+b))/3
  have he : 0 < e := by unfold e; linarith
  apply gridLoss (G := G) (r := a+e) (y := b+e) (n := 1) (by linarith)
    (by unfold e; linarith) (by unfold e; linarith) _ (h e he)
  filter_upwards [eventually_gt_atTop 1] with X hn
  intro T z _ u
  let E : Set XY := {p | |p.1| ≤ X^(a+e) ∧ |p.2| ≤ X^(b+e)}
  refine ⟨E,⟨fun _ h' => h'.2,fun _ => ⟨{0},by simp,fun _ h' =>
    ⟨0,by simp,by rw [sub_zero]; exact h'.1⟩⟩⟩,?_⟩
  intro i hi
  have p := u i hi
  unfold near at p
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at p
  have key (x r : ℝ) (m : |expo X x-r| < e) : |x| ≤ X^(r+e) :=
    le_trans (by linarith : |x| ≤ 1+|x|) ((expoBounds (x := x) hn (r+e)).2.mp
      (by linarith [(abs_lt.mp m).2]))
  exact ⟨key _ _ p.1,key _ _ p.2⟩
end Reduction


section Leaves
open Shears57 Cusp56 Set Polynomial

/-- The row data ask only for polynomial escape in a short displacement.
    No count and no measure occur. -/
def Slice (E : Set XY) (n : ℕ) (R Y X : ℝ) : Prop :=
  (∀ p ∈ E, |p.2| ≤ Y) ∧ ∀ v : ℝ, ∃ p : ℝ[X], p.natDegree ≤ n ∧
    ∀ u, (u,v) ∈ E → |p.eval u| ≤ X ∧ ∃ d : ℝ, |d| ≤ R ∧ X < |p.eval (u+d)|

theorem slicing {E : Set XY} {n : ℕ} {R Y X : ℝ} (hx : 0 ≤ X) (h : Slice E n R Y X) :
    Windows E (2*n) R Y := by
  refine ⟨h.1,fun v => ?_⟩
  obtain ⟨p,hp,e⟩ := h.2 v
  let q := p^2 - C (X^2)
  have dq : q.natDegree ≤ 2*n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_pow]
      exact Nat.mul_le_mul_left 2 hp
    simp
  refine ⟨q.roots.toFinset,q.roots.toFinset_card_le.trans ((card_roots' q).trans dq),?_⟩
  intro u hu
  obtain ⟨low,d,hd,hi⟩ := e u hu
  have l : q.eval (u+0*d) ≤ 0 := by
    rw [zero_mul,add_zero]
    simp only [q,eval_sub,eval_pow,eval_C,sub_nonpos,sq_le_sq,abs_of_nonneg hx]
    exact low
  have r : 0 < q.eval (u+1*d) := by
    rw [one_mul]
    simp only [q,eval_sub,eval_pow,eval_C,sub_pos,sq_lt_sq,abs_of_nonneg hx]
    exact hi
  have hq : q ≠ 0 := fun eq => by rw [eq,eval_zero] at r; exact lt_irrefl _ r
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (q.continuous.comp (continuous_const.add (continuous_id'.mul continuous_const))).continuousOn
    (show (0:ℝ) ∈ Icc (q.eval (u+0*d)) (q.eval (u+1*d)) from ⟨l,r.le⟩)
  refine ⟨u+t*d, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr eq),?_⟩
  rw [show u-(u+t*d) = -(t*d) by ring,abs_neg,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg d) ht.2).trans hd

variable {G : Lattice} {R : Region}

/-- Constant specializations are allowed. Only one representative of
    each rational value enters the row. -/
def Rows (f : BinaryPolynomial) (G : Lattice) (R : Region) (n : ℕ) (r y : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ E : Set XY, Slice E n (X^r) (X^y) X ∧
    ∀ z, R X z → |level f z| ≤ X/2 → |(G.p z).2| ≤ X^y ∧
      (G.p z ∈ E ∨ ∀ w, R X w → (G.p w).2 = (G.p z).2 → integerEvaluation f w = integerEvaluation f z)

theorem noRows {n : ℕ} {r y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (gap : r+y < 1)
    (rows : Rows f G R n r y) : ¬Large f R := by
  apply gridLoss (G := G) (n := 2*n+1) hy hy' gap
  filter_upwards [rows,eventually_gt_atTop 0] with X hs hp
  intro T z sam sub
  obtain ⟨E,sl,h⟩ := hs
  have w := slicing hp.le sl
  let A := (fun i => G.p (z i)) '' (T : Set ℚ)
  refine ⟨A,⟨?_,?_⟩,fun i hi => ⟨i,hi,rfl⟩⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (h _ (sub i hi) (by rw [level,sam.eq _ hi]; exact sam.size i hi)).1
  intro v
  obtain ⟨J,card,nearby⟩ := w.2 v
  by_cases empty : ∀ u, (u,v) ∈ A → (u,v) ∈ E
  · exact ⟨J,card.trans (Nat.le_succ _),fun u hu => nearby u (empty u hu)⟩
  push Not at empty
  obtain ⟨u,⟨i,hi,eq⟩,no⟩ := empty
  change G.p (z i) = (u,v) at eq
  have k := (h _ (sub i hi) (by rw [level,sam.eq _ hi]; exact sam.size i hi)).2.resolve_left
    (by rwa [eq])
  refine ⟨{u},by simp,?_⟩
  rintro x ⟨j,hj,hj'⟩
  change G.p (z j) = (x,v) at hj'
  have e := k _ (sub j hj) (by rw [hj',eq])
  rw [sam.eq j hj,sam.eq i hi] at e
  subst j
  rw [eq] at hj'
  have t : u = x := congrArg Prod.fst hj'
  exact ⟨u,by simp,by rw [t,sub_self,abs_zero]; positivity⟩

def Narrow (R : Region) (n : ℕ) (r y c : ℝ)
    {s : Surface f} (F : LogFrame s) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ z, R X z → |level f z| ≤ X/2 →
    ∃ E : Set XY, Slice E n (X^r) (X^y) X ∧ Nonempty (Patch (weight F z) c E)

theorem noNarrow {s : Surface f} {F : LogFrame s} {n : ℕ} {r y c : ℝ} (cap : Capture)
    (hc : 0 < c) (gap : r+y < 0) (narrow : Narrow R n r y c F) : ¬Large f R := by
  intro h
  let τ := -(r+y)/2
  have ht : 0 < τ := by unfold τ; linarith
  obtain ⟨P,hp,wt⟩ := modelWeight F cap ht
  have hq := F.pos
  have gap' := beatArea (E := c^3*(F.Q:ℝ)⁻¹) (C := 8*n) (by positivity)
    (show τ < -(r+y) by unfold τ; linarith)
  obtain ⟨X,⟨⟨bound,chart⟩,short⟩,hx,T,z,sam,big,good⟩ :=
    many h P hp 1 one_pos 0 _ ((wt.and narrow).and gap')
  rw [zero_mul] at big
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp big)
  have xp : 0 < X := by linarith
  obtain ⟨E,sl,⟨p⟩⟩ := chart (z i) (good i hi).2.2
    (by rw [level,sam.eq _ hi]; exact sam.size i hi)
  have lo := bound _ (sam.bound hi) (good i hi).1
  have up := sliceBound p (le_trans (by positivity) lo) hc (slicing xp.le sl)
    (by positivity) (by positivity)
  rw [Real.rpow_neg xp.le (r+y),Real.rpow_add xp,div_inv_eq_mul,mul_assoc (c^3)] at short
  push_cast at up
  linarith only [short,up,mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ c^3)]

structure CuspData (f : BinaryPolynomial) (R : Region) where
  D : ℝ
  C : ℝ
  u : ℝ
  v : ℝ
  pol : ℝ → ℝ → ℝ
  roots : Bool → ℝ → ℂ
  hd : 1 ≤ D
  hc : 1 ≤ C
  arcs : ∀ᶠ X : ℝ in atTop, ∃ (m : ℕ) (lo hi : ℝ), 4*C*D ≤ (m:ℝ) ∧
    X ≤ (m:ℝ)^64 ∧ (m:ℝ)^57 ≤ 2^57*X^((57:ℝ)/64) ∧
    (∀ i, Arc (fun t => Cusp56.height t*(roots i t).re) lo hi (1/(C*(m:ℝ)^33)) (C/(m:ℝ)^31)) ∧
    ∀ z, R X z → |level f z| ≤ X/2 → ∃ p x : ℝ, p ∈ Icc lo hi ∧ 0 < p ∧
      (m:ℝ)^190 ≤ p^3 ∧ p ≤ (m:ℝ)^65 ∧ Mesh D u p ∧ Mesh D v x ∧ pol p x = level f z ∧
      p^6 * ‖((x/Cusp56.height p : ℝ) : ℂ)-roots false p‖ *
        ‖((x/Cusp56.height p : ℝ) : ℂ)-roots true p‖ ≤ C^2*|level f z|

theorem noCusp (B : CuspData f R) : ¬Large f R := by
  intro h
  obtain ⟨X,⟨m,l,u,hm,hX,upper,A,zone⟩,hx,T,z,sam,big,good⟩ :=
    many h 1 one_ne_zero (7/64) (by norm_num) (2*↑(4:ℕ)*2^57) _ B.arcs
  let W := T.image (fun i : ℚ => (i:ℝ))
  have card : W.card = T.card := Finset.card_image_of_injective _ Rat.cast_injective
  have bound : W.card ≤ 4*(m^57+1) := by
    apply cuspCount B.hd B.hc hm B.roots A W B.pol
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p,x,a,b,c,d,e,g,j,k⟩ := zone (z i) (good i hi).2.2
      (by rw [level,sam.eq _ hi]; exact sam.size _ hi)
    rw [level,sam.eq i hi] at j k
    exact ⟨p,x,a,b,c,d,e,g,j,by linarith [sam.size _ hi],k⟩
  rw [card] at bound
  have one : 1 ≤ m := by
    have t : 1 ≤ (m:ℝ) := by nlinarith [B.hc,B.hd]
    exact_mod_cast t
  exact (not_lt_of_ge (convertCount bound one upper)) big

structure Quartic (f : BinaryPolynomial) (G : Lattice) extends PairData where
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  h : ℝ
  nz : a ≠ 0
  D : ℝ
  hd : 0 < D
  eq : ∀ z, level f z = quartic a b d e h (toPairData.u G z) (toPairData.v G z)
  norm : ∀ z, ∃ i : ℤ, D*(toPairData.u G z * toPairData.v G z) = i

theorem quarticSingle (B : Quartic f G) (hf : ∀ z, 0 ≤ integerEvaluation f z) :
    SingleParameter Set.univ (Row27.value (liftRat f)) := by
  let o : Plane := (0,0)
  have hL : 0 < (G.L:ℝ) := by exact_mod_cast G.hl
  apply quadraticEndpoint (A := B.u G o) (B := B.v G o) (b := B.b) (d := B.d) (f := B.e)
    (h := B.h) B.ic B.ic' B.ne hL B.nz B.hd _ (B.u G) (B.v G)
  · intro z
    rw [lifted_value]
    exact_mod_cast hf z
  · intro z
    rw [lifted_value]
    exact B.eq z
  · exact B.norm
  intro r t
  obtain ⟨z,eq⟩ := (G.mesh _ (mem_range_self o)).2.2 r t
  refine ⟨z,?_⟩
  unfold PairData.u PairData.v Cusp56.grid
  rw [eq]
  constructor <;> dsimp <;> ring

end Leaves


section Fans
open Shears57 Cusp56 Set

variable {G : Lattice} {a b : ℝ} {R S : Region}

theorem noNorm (B : PairData) {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (lt : C < 1)
    (slab : ∀ᶠ X : ℝ in atTop, ∀ z, R X z → 1 ≤ |B.v G z| ∧ |B.v G z| ≤ X^A ∧
      |B.u G z*B.v G z| ≤ X^C) : ¬Large f R := by
  intro h
  let e := (1-C)/2
  have ep : 0 < e := by unfold e; linarith
  obtain ⟨X,hs,hx,T,z,sam,big,good⟩ := many h 1 one_ne_zero e ep
    (slabCost G.D B.H A e) _ slab
  have hd : 0 < (G.D:ℝ) := by exact_mod_cast G.hd
  rw [show 1-e = C+e by unfold e; ring] at big
  apply (not_lt_of_ge _) big
  apply slabBound B.ic B.ic' hd B.hh B.tr B.nm B.int B.r B.t hx ha hc ep T
    (fun i => (G.p (z i)).1) (fun i => (G.p (z i)).2) (x₀ := 0) (y₀ := 0)
  · intro i _
    obtain ⟨x,y,_⟩ := G.mesh _ (mem_range_self (z i))
    simpa only [Mesh,sub_zero] using And.intro x y
  · exact fun _ hi _ hk x y => sam.inj hi hk (G.inj (Prod.ext x y))
  exact fun i hi => hs _ (good i hi).2.2

theorem Large.high (h : Large f R) {d : ℝ} (hd : 0 < d) :
    Large f (fun X z => R X z ∧ X^(1-d) ≤ |level f z|) := by
  intro P hp e he K Z
  obtain ⟨X,hz,hx,T,z,sam,big,u⟩ := h P hp _ (lt_min he hd) |K| Z
  have xp : 0 < X := by linarith
  have le (b : ℝ) (hb : min e d ≤ b) : X^(1-b) ≤ X^(1-min e d) :=
    Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub (le_refl _) hb)
  refine ⟨X,hz,hx,T,z,sam,lt_of_le_of_lt (mul_le_mul (le_abs_self _)
    (le e (min_le_left _ _)) (by positivity) (abs_nonneg _)) big,?_⟩
  intro i hi
  obtain ⟨off,l,r⟩ := u i hi
  exact ⟨off,(le e (min_le_left _ _)).trans l,r,by
    rw [level,sam.eq i hi]; exact (le d (min_le_right _ _)).trans l⟩

/-- A finite local decomposition. Each terminal constructor takes
    pointwise data only. No density, area or counting inequality is an input. -/
inductive Fan (f : BinaryPolynomial) (G : Lattice) (a b : ℝ) : Region → Prop
  | empty : Fan f G a b (fun _ _ => False)
  | join {R S : Region} : Fan f G a b R → Fan f G a b S → Fan f G a b (fun X z => R X z ∨ S X z)
  | localize {R S : Region} {d : ℝ} {P : BinaryPolynomial} (hp : P ≠ 0) (hd : 0 < d)
      (sub : ∀ᶠ X : ℝ in atTop, ∀ z, |level f z| ≤ X/2 → away P z → X^(1-d) ≤ |level f z| →
        R X z → S X z) : Fan f G a b S → Fan f G a b R
  | rows {R : Region} {n : ℕ} {r y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (gap : r+y < 1) :
      Rows f G R n r y → Fan f G a b R
  | narrow {R : Region} {n : ℕ} {r y c : ℝ} {s : Surface f} (F : LogFrame s) (hc : 0 < c)
      (gap : r+y < 0) : Narrow R n r y c F → Fan f G a b R
  | norm {R : Region} (B : PairData) {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (lt : C < 1)
      (slab : ∀ᶠ X : ℝ in atTop, ∀ z, R X z → 1 ≤ |B.v G z| ∧ |B.v G z| ≤ X^A ∧
        |B.u G z*B.v G z| ≤ X^C) : Fan f G a b R
  | cusp {R : Region} : CuspData f R → Fan f G a b R
  | quadratic {R : Region} : Quartic f G → Fan f G a b R
  | negative (B : Translated f G) {s : Surface f} (F : LogFrame s) {c : ℝ} (hc : 0 < c) :
      modelBand B F c → Fan f G a b (strip B)
  | shear {R : Region} (c : ℚ) (n : ℕ) (D : ℝ) (pos : 0 < b) (ratio : a = n*b)
      (drop : D < a) (small : ∀ᶠ X : ℝ in atTop, ∀ z, R X z →
        1 + |(G.move c n |>.p z).1| ≤ X^D) : Fan f G a b R

def Thick (f : BinaryPolynomial) (G : Lattice) (a b : ℝ) (R : Region) :=
  ∀ e : ℝ, 0 < e → Large f (fun X z => near G a b e X z ∧ R X z)

theorem Thick.split (h : Thick f G a b (fun X z => R X z ∨ S X z)) :
    Thick f G a b R ∨ Thick f G a b S := by
  by_contra! both
  unfold Thick at both
  obtain ⟨l,r⟩ := both
  push Not at l r
  obtain ⟨e,he,le⟩ := l
  obtain ⟨d,hd,ld⟩ := r
  have k : Large f (fun X z =>
      (near G a b e X z ∧ R X z) ∨ (near G a b d X z ∧ S X z)) := by
    apply (h _ (lt_min he hd)).mono
    refine Eventually.of_forall fun X z u => ?_
    rcases u.2 with x|y
    · exact Or.inl ⟨lt_of_lt_of_le u.1 (min_le_left _ _),x⟩
    exact Or.inr ⟨lt_of_lt_of_le u.1 (min_le_right _ _),y⟩
  exact k.split.elim le ld

theorem Thick.large (h : Thick f G a b R) : Large f R :=
  (h 1 one_pos).mono (Eventually.of_forall fun _ _ hh => hh.2)

theorem advance (cap : Capture) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter univ (Row27.value (liftRat f)))
    (fan : Fan f G a b R) (th : Thick f G a b R) :
    ∃ (c : ℚ) (n : ℕ) (d : ℝ), 0 < b ∧ a = n*b ∧ 0 ≤ d ∧ d < a ∧
      Critical f (step G c n b d) (max d b) (min d b) := by
  induction fan with
  | empty =>
    obtain ⟨_,_,h⟩ := (notEmpty th.large).exists
    exact h.elim
  | join _ _ l r => exact th.split.elim l r
  | localize hp hd sub _ ih =>
    apply ih
    intro e he
    apply ((th e he).high hd).restrict hp
    filter_upwards [sub] with X h
    exact fun z hv off u => ⟨u.1.1,h z hv off u.2 u.1.2⟩
  | rows hy hy' gap rows => exact (noRows hy hy' gap rows th.large).elim
  | narrow _ hc gap nr => exact (noNarrow cap hc gap nr th.large).elim
  | norm B ha hc lt slab => exact (noNorm B ha hc lt slab th.large).elim
  | cusp B => exact (noCusp B th.large).elim
  | quadratic B => exact (ns (quarticSingle B hf)).elim
  | negative B F hc model => exact (noStrip cap B F hc model th.large).elim
  | shear c n D pos ratio drop small =>
    have goes : ∀ e, 0 < e → Large f (Falls G a b n c D e) := by
      intro e he
      apply (th e he).mono
      filter_upwards [small,eventually_gt_atTop 1] with X hs hx
      intro z u
      have p := expoBounds (x := (G.move c n |>.p z).1) hx D
      exact ⟨u.1,p.1,p.2.mpr (hs z u.2)⟩
    obtain ⟨d,hd,k⟩ := chooseDrop goes
    exact ⟨c,n,d,pos,ratio,hd.1,hd.2.trans_lt drop,k⟩

/-- A local assertion at every ordered pair of exponents that survives
    the elementary grid test. No exceptional set varies with the scale. -/
def LocalFaces (f : BinaryPolynomial) : Prop :=
  ∀ G : Lattice, reach G → ∀ a b : ℝ, 0 ≤ b → b ≤ a → 1 ≤ a+b →
    ∃ e : ℝ, 0 < e ∧ Fan f G a b (near G a b e)

structure Node (f : BinaryPolynomial) where
  G : Lattice
  a : ℝ
  b : ℝ
  reached : reach G
  pos : 0 ≤ b
  order : b ≤ a
  crit : Critical f G a b

theorem iterate (cap : Capture) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter univ (Row27.value (liftRat f))) (faces : LocalFaces f)
    (root : Node f) : False := by
  have live (W : Node f) := W.crit.live (W.pos.trans W.order) W.pos
  have go (W : Node f) : ∃ (n : ℕ) (d : ℝ) (V : Node f),
      0 < W.b ∧ W.a = n*W.b ∧ d < W.a ∧ V.a = max d W.b ∧ V.b = min d W.b := by
    obtain ⟨e,he,h⟩ := faces W.G W.reached W.a W.b W.pos W.order (live W)
    have th : Thick f W.G W.a W.b (near W.G W.a W.b e) := by
      intro t ht
      exact (W.crit _ (lt_min ht he)).mono (Eventually.of_forall fun _ _ u =>
        ⟨lt_of_lt_of_le u (min_le_left _ _),lt_of_lt_of_le u (min_le_right _ _)⟩)
    obtain ⟨c,n,d,pos,ratio,nn,drop,k⟩ := advance cap hf ns h th
    have r : reach (step W.G c n W.b d) :=
      fun P i j h' => h' W.G (W.reached P i j h') _ _ _ _
    exact ⟨n,d,⟨_,_,_,r,le_min nn W.pos,min_le_max,k⟩,pos,ratio,drop,rfl,rfl⟩
  choose n d next spec using go
  let walk : ℕ → Node f := fun i => next^[i] root
  have walk_step (i : ℕ) : walk (i+1) = next (walk i) := Function.iterate_succ_apply' _ _ _
  exact noInfinite (fun i => (walk i).a) (fun i => (walk i).b)
    (fun i => d (walk i)) (fun i => n (walk i)) (fun i => (spec _).1)
    (fun i => (walk i).order) (fun i => live _) (fun i => (spec _).2.1)
    (fun i => (spec _).2.2.1) (fun i => by rw [walk_step]; exact (spec _).2.2.2.1)
    (fun i => by rw [walk_step]; exact (spec _).2.2.2.2)

end Fans


section Application
open OAI.NumberTheory.Vojta

def Coordinates (s : Surface f) : Prop :=
  ∃ (m : Model s.π s.L) (b : StalkCoordinates s.L) (H : Hermitian s.π b) (j : ℕ),
    ∀ i : Fin 2, Nonempty (Sections m b H s.ι s.compat (MvPolynomial.X i) j)

theorem hyperbolic (cap : Capture) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (Row27.value (liftRat f)))
    (s : Surface f) (coord : Coordinates s) (faces : LocalFaces f) : Saving f := by
  by_contra bad
  obtain ⟨m,b,H,j,sec⟩ := coord
  obtain ⟨x,y,hx,hy,c⟩ := boundedStart cap s (m := m) (b := b) (H := H) (j := j)
    (fun i => Classical.choice (sec i)) (survives hf bad)
  rcases le_total y x with h|h
  · exact iterate cap hf ns faces ⟨start,x,y,(fun _ i _ _ => i),hy,h,c⟩
  exact iterate cap hf ns faces ⟨start.swap,y,x,(fun _ _ i _ => i),hx,h,c.swap⟩

/-- The same chosen model occurs in both implications. Non-bigness is
    a property of its log bundle, not failure to construct an auxiliary proof. -/
def Residual : Prop :=
  Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (Row27.value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬Split55.BoxesOnly f → ¬Split55.Mixed f →
      ∃ B : Base f, (∀ h : Big B.π (logCanonicalBundle B.π B.Δ),
        Coordinates (f := f) ⟨B,h⟩ ∧ LocalFaces f) ∧
        (¬Big B.π (logCanonicalBundle B.π B.Δ) → Saving f)

theorem openCounts (h : Residual) : Split55.OpenCounts := by
  intro cap f hf ns hg hp hb hm
  obtain ⟨B,yes,no⟩ := h cap f hf ns hg hp hb hm
  by_cases b : Big B.π (logCanonicalBundle B.π B.Δ)
  · exact hyperbolic cap hf ns ⟨B,b⟩ (yes b).1 (yes b).2
  exact no b

theorem conditional (tv : TVSpec) (geo : Seat54.Geometry) (h : Residual) :
    PolynomialValues.Statement := Split55.reduced tv geo (openCounts h)

end Application

end Area58
