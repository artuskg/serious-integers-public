import Frozen

-- Work in units of the disk radius. Plane measure gives each unit disk mass one.
private noncomputable def plane : MeasureTheory.Measure ℂ :=
  ENNReal.ofReal (Real.pi⁻¹) • MeasureTheory.volume

private lemma planeSF : MeasureTheory.SFinite plane :=
  open MeasureTheory in by
  unfold plane
  infer_instance

private lemma area (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    plane.real (Metric.ball x r) = r ^ 2 :=
  open MeasureTheory Real in by
  rw [Measure.real, plane, Measure.smul_apply, smul_eq_mul, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]
  field_simp

private noncomputable def disk (x z : ℂ) : ℝ := if dist z x < 1 then 1 else 0

private lemma diskMeas {Ω : Type} [MeasurableSpace Ω] {x z : Ω → ℂ}
    (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun a => disk (x a) (z a)) := by
  exact Measurable.ite (measurableSet_lt (hz.dist hx) measurable_const)
    measurable_const measurable_const

private lemma diskInt (x : ℂ) :
    MeasureTheory.Integrable (disk x) plane ∧ (∫ z, disk x z ∂plane) = 1 :=
  open MeasureTheory Metric in by
  have he : disk x = (ball x 1).indicator (1 : ℂ → ℝ) := by
    ext z
    simp [disk, Set.indicator, mem_ball]
  rw [he, integrable_indicator_iff measurableSet_ball, integral_indicator_one measurableSet_ball,
    area x zero_le_one, one_pow]
  refine ⟨integrableOn_const ?_, rfl⟩
  rw [plane, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)

private lemma diskPair (x y : ℂ) :
    MeasureTheory.Integrable (fun z => disk x z * disk y z) plane ∧
    (∫ z, ‖disk x z * disk y z‖ ∂plane) ≤ 1 :=
  open MeasureTheory in by
  have h : ∀ z, ‖disk x z * disk y z‖ ≤ disk x z := by
    intro z
    unfold disk
    split_ifs <;> norm_num
  have hi : Integrable (fun z => disk x z * disk y z) plane :=
    (diskInt x).1.mono' (((diskMeas measurable_const measurable_id).mul
      (diskMeas measurable_const measurable_id)).aestronglyMeasurable) (ae_of_all _ h)
  exact ⟨hi, (integral_mono hi.norm (diskInt x).1 h).trans_eq (diskInt x).2⟩

private noncomputable def overlap (x y : ℂ) : ℝ :=
  ∫ z, disk x z * disk y z ∂plane

private lemma overlapMeas {Ω : Type} [MeasurableSpace Ω] {x y : Ω → ℂ}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => overlap (x a) (y a)) :=
  open MeasureTheory in by
  have hsf := planeSF
  have h : Measurable (fun a : Ω × ℂ => disk (x a.1) a.2 * disk (y a.1) a.2) :=
    (diskMeas (hx.comp measurable_fst) measurable_snd).mul
      (diskMeas (hy.comp measurable_fst) measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right' (ν := plane) |>.measurable

private lemma overlapRange (x y : ℂ) : 0 ≤ overlap x y ∧ overlap x y ≤ 1 :=
  open MeasureTheory in by
  refine ⟨integral_nonneg (fun z => ?_), ?_⟩
  · unfold disk
    split_ifs <;> norm_num
  · exact (le_trans (le_abs_self _) ((Real.norm_eq_abs _).symm.le.trans
      (norm_integral_le_integral_norm _))).trans (diskPair x y).2

private lemma radial (x y u : ℂ) (hu : ‖u‖ = ‖y - x‖) :
    overlap x y = overlap 0 u :=
  open MeasureTheory in by
  obtain ⟨e, he⟩ : ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, e u = y - x :=
    ⟨_, Submodule.reflection_sub hu⟩
  simp only [overlap, plane, integral_smul_measure]
  congr 1
  rw [← integral_add_right_eq_self (fun z => disk x z * disk y z) x,
    ← integral_comp e (fun z => disk x (z + x) * disk y (z + x))]
  apply integral_congr_ae
  refine ae_of_all _ (fun z => ?_)
  have hz : dist (e z + x) y = dist z u := by
    rw [dist_eq_norm, show e z + x - y = e (z - u) by rw [map_sub, he]; abel,
      e.norm_map, dist_eq_norm]
  have hx : dist (e z + x) x = dist z 0 := by
    rw [dist_eq_norm, add_sub_cancel_right, e.norm_map, dist_zero_right]
  simp only [disk, hz, hx]

private lemma separated (u : ℂ) (h : 2 ≤ ‖u‖) : overlap 0 u = 0 :=
  open MeasureTheory in by
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  change disk 0 z * disk u z = 0
  unfold disk
  split_ifs with hz hw
  · have ht := dist_triangle_left (0 : ℂ) u z
    rw [dist_zero_left] at ht
    linarith
  all_goals simp

private lemma contained (u : ℂ) (hu : ‖u‖ ≤ 1) :
    (1 - ‖u‖) ^ 2 ≤ overlap 0 u :=
  open MeasureTheory Metric in by
  have hi : Integrable ((ball (0 : ℂ) (1 - ‖u‖)).indicator (1 : ℂ → ℝ)) plane := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_const ?_
    rw [plane, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)
  rw [← area (0 : ℂ) (sub_nonneg.mpr hu), ← integral_indicator_one measurableSet_ball]
  apply integral_mono hi (diskPair 0 u).1
  intro z
  by_cases hz : z ∈ ball (0 : ℂ) (1 - ‖u‖)
  · rw [Set.indicator_of_mem hz]
    have h := mem_ball.mp hz
    have ht := dist_triangle z 0 u
    rw [dist_zero_left] at ht
    change (1 : ℝ) ≤ disk 0 z * disk u z
    rw [disk, disk, ite_eq_left (show dist z (0 : ℂ) < 1 by linarith [norm_nonneg u]),
      ite_eq_left (show dist z u < 1 by linarith), one_mul]
  · rw [Set.indicator_of_notMem hz]
    change 0 ≤ disk 0 z * disk u z
    unfold disk
    split_ifs <;> norm_num

-- Logarithmic scale. The signed step difference has an exact integral even for
-- negative shifts. All subsequent changes of order use absolute integrability.
private noncomputable def cut (t : ℝ) : ℝ := if t ≤ 0 then 1 else 0

private noncomputable def window (a t : ℝ) : ℝ := if 0 < t ∧ t ≤ a then 1 else 0

private lemma windowInt (a : ℝ) :
    MeasureTheory.Integrable (window a) ∧ (∫ t, window a t) = max a 0 :=
  open MeasureTheory Set in by
  have hw : window a = (Ioc 0 a).indicator (1 : ℝ → ℝ) := by
    funext t
    simp [window, indicator, mem_Ioc]
  rw [hw, integrable_indicator_iff measurableSet_Ioc, integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioc, sub_zero]
  exact ⟨integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top), rfl⟩

private lemma winPos (a t : ℝ) : 0 ≤ window a t := by
  unfold window
  split <;> norm_num

private noncomputable def profile (t : ℝ) : ℝ :=
  overlap 0 (Real.exp (2 * t) : ℂ) - cut t

private noncomputable def major (t : ℝ) : ℝ :=
  2 * (Set.Iic (0 : ℝ)).indicator Real.exp t + window 1 t

private lemma majorInt :
    MeasureTheory.Integrable major ∧ (∫ t, major t) = 3 :=
  open MeasureTheory Real in by
  have hi := (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_exp_Iic 0)
  refine ⟨(hi.const_mul 2).add (windowInt 1).1, ?_⟩
  unfold major
  rw [integral_add (hi.const_mul 2) (windowInt 1).1, integral_const_mul,
    integral_indicator measurableSet_Iic, integral_exp_Iic_zero, (windowInt 1).2]
  norm_num

private lemma profileBound (t : ℝ) : ‖profile t‖ ≤ major t :=
  open Real in by
  let u : ℂ := exp (2 * t)
  have hu : ‖u‖ = exp (2 * t) := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  obtain ⟨hp, hq⟩ := overlapRange 0 u
  change ‖overlap 0 u - cut t‖ ≤ _
  rw [norm_eq_abs, major]
  by_cases h : t ≤ 0
  · rw [cut, ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr hq), Set.indicator_of_mem (show t ∈ Set.Iic (0 : ℝ) from h)]
    have hle : ‖u‖ ≤ exp t := hu.le.trans (exp_le_exp.mpr (by linarith))
    have hu1 : ‖u‖ ≤ 1 := hle.trans (exp_le_one_iff.mpr h)
    linarith only [contained u hu1, sq_nonneg ‖u‖, hle, winPos 1 t]
  · rw [cut, ite_eq_right h, sub_zero, abs_of_nonneg hp, Set.indicator_of_notMem (show t ∉ Set.Iic (0 : ℝ) from h), mul_zero, zero_add]
    by_cases h1 : t ≤ 1
    · rwa [window, ite_eq_left ⟨lt_of_not_ge h, h1⟩]
    · have hsep : 2 ≤ ‖u‖ := by
        rw [hu]
        linarith [add_one_le_exp (2 * t)]
      rw [separated u hsep]
      exact winPos _ _

private lemma profileInt : MeasureTheory.Integrable profile :=
  open MeasureTheory in by
  apply majorInt.1.mono' _ (ae_of_all _ profileBound)
  have hc : Measurable cut := Measurable.ite
    (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
  exact ((overlapMeas measurable_const (by fun_prop :
    Measurable (fun t : ℝ => (Real.exp (2 * t) : ℂ)))).sub hc).aestronglyMeasurable

private lemma profileLower : -3 ≤ ∫ t, profile t :=
  open MeasureTheory in by
  have h := (norm_integral_le_integral_norm profile).trans
    (integral_mono profileInt.norm majorInt.1 profileBound)
  rw [Real.norm_eq_abs, majorInt.2] at h
  exact (abs_le.mp h).1

private lemma stepDiff (t a : ℝ) :
    cut (t + a) - cut t = window (-a) t - window a (t + a) := by
  unfold cut window
  simp only [show (t ≤ -a) = (t + a ≤ 0) by apply propext; constructor <;> intro ha <;> linarith,
    show (t + a ≤ a) = (t ≤ 0) by apply propext; constructor <;> intro ha <;> linarith]
  simp only [← not_le]
  by_cases h : t ≤ 0 <;> by_cases k : t + a ≤ 0 <;> simp [h, k]

private noncomputable def shifted (a t : ℝ) : ℝ :=
  overlap 0 (Real.exp (2 * (t + a)) : ℂ) - cut t

private lemma shiftInt (a : ℝ) :
    MeasureTheory.Integrable (shifted a) ∧
    (∫ t, shifted a t) = (∫ t, profile t) - a ∧
    (∫ t, ‖shifted a t‖) ≤ 3 + |a| :=
  open MeasureTheory in by
  have e : shifted a = fun t => profile (t + a) + (window (-a) t - window a (t + a)) := by
    funext t
    rw [← stepDiff, shifted, profile]
    ring
  have hw := (windowInt (-a)).1
  have hv := (windowInt a).1.comp_add_right a
  have hp := profileInt.comp_add_right a
  have hi : Integrable (shifted a) := e.symm ▸ hp.add (hw.sub' hv)
  refine ⟨hi, ?_, ?_⟩
  · rw [e]
    dsimp only
    rw [integral_add hp (hw.sub' hv), integral_sub hw hv,
      integral_add_right_eq_self profile, integral_add_right_eq_self (window a),
      (windowInt a).2, (windowInt (-a)).2]
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  · have hm := majorInt.1.comp_add_right a
    calc
      _ ≤ ∫ t, major (t + a) + (window (-a) t + window a (t + a)) := by
        apply integral_mono hi.norm (hm.fun_add (hw.fun_add hv))
        intro t
        change ‖shifted a t‖ ≤ _
        rw [e, Real.norm_eq_abs]
        dsimp only
        have h := abs_le.mp (show |profile (t + a)| ≤ major (t + a) from
          (Real.norm_eq_abs _).symm.le.trans (profileBound _))
        exact abs_le.mpr ⟨by linarith [winPos (-a) t], by linarith [winPos a (t + a)]⟩
      _ = _ := by
        rw [integral_add hm (hw.fun_add hv), integral_add hw hv,
          integral_add_right_eq_self major, integral_add_right_eq_self (window a),
          (windowInt a).2, (windowInt (-a)).2, majorInt.2]
        rcases le_total a 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, add_zero]
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, zero_add]

-- The scale shift log(2q) puts the transition at radius (2q)⁻².
private noncomputable def magnify (b t : ℝ) (x : ℂ) : ℂ :=
  (Real.exp (2 * (t + b)) : ℂ) * x

private noncomputable def centered (b t : ℝ) (x y : ℂ) : ℝ :=
  overlap (magnify b t x) (magnify b t y) - cut t

private lemma centerEq (b : ℝ) (x y : ℂ) (h : x ≠ y) :
    (fun t => centered b t x y) = shifted (b + Real.log ‖x - y‖ / 2) :=
  open Real in by
  funext t
  unfold centered shifted
  congr 1
  apply radial
  rw [magnify, magnify, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    norm_sub_rev y x,
    show 2 * (t + (b + log ‖x - y‖ / 2)) = 2 * (t + b) + log ‖x - y‖ by ring,
    exp_add, exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr h))]

private lemma centerMeas {Ω : Type} [MeasurableSpace Ω] (b : ℝ) {t : Ω → ℝ} {x y : Ω → ℂ}
    (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun w => centered b (t w) (x w) (y w)) := by
  have hc : Measurable cut := Measurable.ite
    (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
  exact (overlapMeas (x := fun a => magnify b (t a) (x a)) (y := fun a => magnify b (t a) (y a))
    (by unfold magnify; fun_prop) (by unfold magnify; fun_prop)).sub (hc.comp ht)

-- Fubini for a family of kernels against the three parts of the discrepancy.
private noncomputable def score {q : ℕ} (μ : MeasureTheory.Measure ℂ) (y : Fin q → ℂ)
    (f : ℂ → ℂ → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, f (y i) (y j)) -
    2 * (q : ℝ) * (∑ i, ∫ w, f (y i) w ∂μ) +
    (q : ℝ) ^ 2 * ∫ w, f w.1 w.2 ∂μ.prod μ

private lemma commute {Ω : Type} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
    [MeasureTheory.SFinite ν] {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    {q : ℕ} (y : Fin q → ℂ) (f : Ω → ℂ → ℂ → ℝ)
    (hd : ∀ i j, i ≠ j → MeasureTheory.Integrable (fun a => f a (y i) (y j)) ν)
    (hm : ∀ i, MeasureTheory.Integrable (fun p : Ω × ℂ => f p.1 (y i) p.2) (ν.prod μ))
    (hc : MeasureTheory.Integrable (fun p : Ω × ℂ × ℂ => f p.1 p.2.1 p.2.2) (ν.prod (μ.prod μ))) :
    MeasureTheory.Integrable (fun a => score μ y (f a)) ν ∧
      (∫ a, score μ y (f a) ∂ν) = score μ y (fun x w => ∫ a, f a x w ∂ν) :=
  open MeasureTheory in by
  have hh (i : Fin q) (j) (hj : j ∈ Finset.univ.erase i) :=
    hd i j (Finset.mem_erase.mp hj).1.symm
  have h1 (i : Fin q) := integrable_finsetSum _ (hh i)
  have h2 (i : Fin q) := (hm i).integral_prod_left
  have a1 := integrable_finsetSum Finset.univ (fun i _ => h1 i)
  have a2 := (integrable_finsetSum Finset.univ (fun i _ => h2 i)).const_mul (2 * (q : ℝ))
  have a3 := hc.integral_prod_left.const_mul ((q : ℝ) ^ 2)
  refine ⟨(a1.sub' a2).fun_add a3, ?_⟩
  unfold score
  rw [integral_add (a1.sub' a2) a3, integral_sub a1 a2,
    integral_finsetSum _ (fun i _ => h1 i), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => h2 i),
    integral_integral_swap (f := fun a (w : ℂ × ℂ) => f a w.1 w.2) hc]
  have hmix (i : Fin q) := integral_integral_swap (f := fun a w => f a (y i) w) (hm i)
  simp_rw [hmix, fun i => integral_finsetSum _ (hh i)]

private lemma joint {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : MeasureTheory.Measure Ω} {ρ : MeasureTheory.Measure X}
    [MeasureTheory.SFinite ν] [MeasureTheory.SFinite ρ]
    (f : Ω × X → ℝ) (hf : Measurable f) {g : X → ℝ}
    (hg : MeasureTheory.Integrable g ρ)
    (hb : ∀ᵐ x ∂ρ, MeasureTheory.Integrable (fun z => f (z, x)) ν ∧
      (∫ z, ‖f (z, x)‖ ∂ν) ≤ g x) :
    MeasureTheory.Integrable f (ν.prod ρ) :=
  open MeasureTheory in by
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨hb.mono fun _ h => h.1, ?_⟩
  refine hg.mono' (hf.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hx.2

private lemma jointDisk {X : Type} [MeasurableSpace X] {ρ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure ρ] {x y : X → ℂ} (hx : Measurable x) (hy : Measurable y) :
    MeasureTheory.Integrable (fun p : ℂ × X => disk (x p.2) p.1 * disk (y p.2) p.1)
      (plane.prod ρ) :=
  open MeasureTheory in by
  have hsf := planeSF
  exact joint _ ((diskMeas (hx.comp measurable_snd) measurable_fst).mul
    (diskMeas (hy.comp measurable_snd) measurable_fst))
    (integrable_const 1) (ae_of_all _ (fun w => diskPair (x w) (y w)))

private lemma jointScale {X : Type} [MeasurableSpace X] {ρ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure ρ] {x y : X → ℂ} (hx : Measurable x) (hy : Measurable y)
    (hne : ∀ᵐ w ∂ρ, x w ≠ y w)
    (hi : MeasureTheory.Integrable (fun w => Real.log ‖x w - y w‖) ρ) (b : ℝ) :
    MeasureTheory.Integrable (fun p : ℝ × X => centered b p.1 (x p.2) (y p.2))
      (MeasureTheory.volume.prod ρ) :=
  open MeasureTheory in by
  have hu := ((integrable_const b).fun_add (hi.div_const 2)).abs
  refine joint _ (centerMeas b measurable_fst (hx.comp measurable_snd) (hy.comp measurable_snd))
    ((integrable_const 3).fun_add hu) ?_
  filter_upwards [hne] with w hw
  have h := shiftInt (b + Real.log ‖x w - y w‖ / 2)
  rw [← centerEq b _ _ hw] at h
  exact ⟨h.1, h.2.2⟩

private lemma jointLog {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    (hc : ∃ K : Set ℂ, IsCompact K ∧ ∀ᵐ w ∂μ, w ∈ K)
    (hi : ∀ x : ℂ, MeasureTheory.Integrable (fun w => Real.log ‖x - w‖) μ)
    (hv : Continuous (Frozen.potential μ)) :
    MeasureTheory.Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ) :=
  open MeasureTheory Real in by
  obtain ⟨K, hK, hk⟩ := hc
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := (hK.image hv).isBounded.exists_norm_le
  have hm : Measurable (fun p : ℂ × ℂ => log ‖p.1 - p.2‖) := by fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hi, ?_⟩
  refine (integrable_const (4 * |C| + B)).mono'
    (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [hk] with x hx
  rw [norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h : (∫ w, ‖log ‖x - w‖‖ ∂μ) ≤ ∫ w, 4 * |C| - log ‖x - w‖ ∂μ := by
    apply integral_mono_ae (hi x).norm ((integrable_const _).sub' (hi x))
    filter_upwards [hk] with w hw
    have ht : log ‖x - w‖ ≤ 2 * |C| := by
      calc
        _ ≤ ‖x - w‖ := Real.log_le_self (norm_nonneg _)
        _ ≤ ‖x‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hC x hx, hC w hw, le_abs_self C]
    rw [norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [abs_nonneg C], by linarith⟩
  refine h.trans ?_
  rw [integral_sub (integrable_const _) (hi x), integral_const, probReal_univ, one_smul]
  have hb := hB (Frozen.potential μ x) ⟨x, hx, rfl⟩
  rw [norm_eq_abs, Frozen.potential] at hb
  linarith [(abs_le.mp hb).1]

private lemma noDiag {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] :
    ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 :=
  open MeasureTheory in by
  apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℂ × ℂ => p.1 ≠ p.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact ae_of_all _ (fun x => (μ.ae_ne x).mono (fun _ h => h.symm))

private lemma affineScore {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] {q : ℕ} {y : Fin q → ℂ} (hy : Function.Injective y)
    (f g : ℂ → ℂ → ℝ) (a d : ℝ)
    (he : ∀ x w, x ≠ w → f x w = a + d * g x w)
    (hm : ∀ x, MeasureTheory.Integrable (g x) μ)
    (hc : MeasureTheory.Integrable (fun p : ℂ × ℂ => g p.1 p.2) (μ.prod μ)) :
    score μ y f = d * score μ y g - (q : ℝ) * a :=
  open MeasureTheory in by
  have h1 (i : Fin q) :
      (∑ j ∈ Finset.univ.erase i, f (y i) (y j)) =
        ((q : ℝ) - 1) * a + d * (∑ j ∈ Finset.univ.erase i, g (y i) (y j)) := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i, (a + d * g (y i) (y j)) :=
        Finset.sum_congr rfl fun j hj => he _ _ (hy.ne (Finset.mem_erase.mp hj).1.symm)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_erase_eq_sub (f := fun _ => a) (Finset.mem_univ i)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have h2 (x : ℂ) : (∫ w, f x w ∂μ) = a + d * ∫ w, g x w ∂μ := by
    calc
      _ = ∫ w, a + d * g x w ∂μ :=
        integral_congr_ae ((μ.ae_ne x).mono fun w hw => he _ _ hw.symm)
      _ = _ := by
        rw [integral_add (integrable_const _) ((hm x).const_mul d), integral_const,
          probReal_univ, one_smul, integral_const_mul]
  have h3 : (∫ p, f p.1 p.2 ∂μ.prod μ) = a + d * ∫ p, g p.1 p.2 ∂μ.prod μ := by
    calc
      _ = ∫ p, a + d * g p.1 p.2 ∂μ.prod μ :=
        integral_congr_ae (noDiag.mono fun _ hw => he _ _ hw)
      _ = _ := by
        rw [integral_add (integrable_const _) (hc.const_mul d), integral_const,
          probReal_univ, one_smul, integral_const_mul]
  unfold score
  simp_rw [h1, h2, h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integratedScore {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] {q : ℕ} {y : Fin q → ℂ} (hy : Function.Injective y)
    (hc : ∃ K : Set ℂ, IsCompact K ∧ ∀ᵐ w ∂μ, w ∈ K)
    (hi : ∀ x : ℂ, MeasureTheory.Integrable (fun w => Real.log ‖x - w‖) μ)
    (hv : Continuous (Frozen.potential μ)) (b : ℝ) :
    MeasureTheory.Integrable (fun t => score μ y (centered b t)) ∧
    (∫ t, score μ y (centered b t)) =
      (-1 / 2) * (Frozen.offDiag q y - 2 * (q : ℝ) * (∑ i, Frozen.potential μ (y i)) +
        (q : ℝ) ^ 2 * Frozen.energy μ) - (q : ℝ) * ((∫ t, profile t) - b) :=
  open MeasureTheory Real in by
  have hj := jointLog hc hi hv
  have hd (i j : Fin q) (hij : i ≠ j) : Integrable (fun t => centered b t (y i) (y j)) := by
    rw [centerEq _ _ _ (hy.ne hij)]
    exact (shiftInt _).1
  have hm (i : Fin q) := jointScale (x := fun _ => y i) (y := fun w => w)
    measurable_const measurable_id ((μ.ae_ne (y i)).mono fun _ h => h.symm) (hi (y i)) b
  have hp := jointScale measurable_fst measurable_snd noDiag hj b
  obtain ⟨hint, he⟩ := commute y (centered b) hd hm hp
  refine ⟨hint, he.trans ?_⟩
  have heq (x w : ℂ) (hne : x ≠ w) :
      (∫ t, centered b t x w) = ((∫ t, profile t) - b) + (-1 / 2) * log ‖x - w‖ := by
    have h := (shiftInt (b + log ‖x - w‖ / 2)).2.1
    rw [← centerEq _ _ _ hne] at h
    rw [h]
    ring
  rw [affineScore hy _ (fun x w => log ‖x - w‖) _ _ heq hi hj]
  unfold score
  rw [integral_prod _ hj]
  rfl

-- At a fixed scale the first term counts ordered pairs of distinct indices.
private noncomputable def hits (b t : ℝ) (z x : ℂ) : ℝ := disk (magnify b t x) z

private noncomputable def pairs (b t : ℝ) (z x y : ℂ) : ℝ :=
  hits b t z x * hits b t z y

private lemma overlapInt {X : Type} [MeasurableSpace X] {ρ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure ρ] {x y : X → ℂ} (hx : Measurable x) (hy : Measurable y) :
    MeasureTheory.Integrable (fun w => overlap (x w) (y w)) ρ :=
  open MeasureTheory in by
  refine (integrable_const 1).mono' (overlapMeas hx hy).aestronglyMeasurable ?_
  refine ae_of_all _ (fun p => ?_)
  obtain ⟨hp, hq⟩ := overlapRange (x p) (y p)
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  exact hq

private lemma planeScore {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] {q : ℕ} {y : Fin q → ℂ} (hy : Function.Injective y)
    (b t : ℝ) :
    MeasureTheory.Integrable (fun z => score μ y (pairs b t z)) plane ∧
    score μ y (centered b t) = (∫ z, score μ y (pairs b t z) ∂plane) + (q : ℝ) * cut t :=
  open MeasureTheory in by
  have hsf := planeSF
  have hs : Measurable (magnify b t) := by unfold magnify; fun_prop
  have hd (i j : Fin q) (_h : i ≠ j) :=
    (diskPair (magnify b t (y i)) (magnify b t (y j))).1
  have hm (i : Fin q) :=
    jointDisk (ρ := μ) (x := fun _ => magnify b t (y i)) measurable_const hs
  have hp := jointDisk (ρ := μ.prod μ) (hs.comp measurable_fst) (hs.comp measurable_snd)
  obtain ⟨hint, he⟩ := commute y (pairs b t) hd hm hp
  refine ⟨hint, ?_⟩
  let k (x w : ℂ) := overlap (magnify b t x) (magnify b t w)
  have e (x w : ℂ) (_h : x ≠ w) : centered b t x w = -cut t + 1 * k x w := by
    unfold centered k
    ring
  have h1 (x : ℂ) := overlapInt (ρ := μ) (x := fun _ => magnify b t x) measurable_const hs
  have h2 := overlapInt (ρ := μ.prod μ) (hs.comp measurable_fst) (hs.comp measurable_snd)
  rw [affineScore hy _ k _ _ e h1 h2, he, one_mul, mul_neg, sub_neg_eq_add]
  rfl

private lemma pairCount {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    {q : ℕ} (y : Fin q → ℂ) (b t : ℝ) (z : ℂ) :
    score μ y (pairs b t z) =
      ((∑ i, hits b t z (y i)) - (q : ℝ) * (∫ w, hits b t z w ∂μ)) ^ 2 -
        ∑ i, hits b t z (y i) :=
  open MeasureTheory in by
  have h (i : Fin q) :
      (∑ j ∈ Finset.univ.erase i, pairs b t z (y i) (y j)) =
        hits b t z (y i) * (∑ j, hits b t z (y j)) - hits b t z (y i) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    unfold pairs
    rw [← Finset.mul_sum]
    have he : hits b t z (y i) * hits b t z (y i) = hits b t z (y i) := by
      unfold hits disk
      split <;> simp
    rw [he]
  have hm (i : Fin q) : (∫ w, pairs b t z (y i) w ∂μ) =
      hits b t z (y i) * ∫ w, hits b t z w ∂μ := integral_const_mul _ _
  have hp : (∫ p, pairs b t z p.1 p.2 ∂μ.prod μ) =
      (∫ w, hits b t z w ∂μ) * ∫ w, hits b t z w ∂μ := integral_prod_mul _ _
  unfold score
  simp_rw [h, hm, hp, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

-- Separate high log-density points before integrating over disk centres.
private noncomputable def decay (t : ℝ) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) t

private lemma decayInt : MeasureTheory.Integrable decay ∧ (∫ t, decay t) = 1 :=
  open MeasureTheory in by
  unfold decay
  exact ⟨(integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi 0),
    (integral_indicator measurableSet_Ioi).trans integral_exp_neg_Ioi_zero⟩

private noncomputable def tailMass (μ : MeasureTheory.Measure ℂ) (L : ℂ → ℝ) (t : ℝ) : ℝ :=
  ∫ w, window (L w) t ∂μ

private noncomputable def tailHits (μ : MeasureTheory.Measure ℂ) (L : ℂ → ℝ)
    (b t : ℝ) (z : ℂ) : ℝ :=
  ∫ w, hits b t z w * window (L w) t ∂μ

private lemma windowMeas {X : Type} [MeasurableSpace X] {a t : X → ℝ}
    (ha : Measurable a) (ht : Measurable t) : Measurable (fun x => window (a x) (t x)) := by
  exact Measurable.ite ((measurableSet_lt measurable_const ht).inter (measurableSet_le ht ha))
    measurable_const measurable_const

private lemma tailInt {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    {L : ℂ → ℝ} (hm : Measurable L) (hi : MeasureTheory.Integrable L μ)
    (hp : ∀ᵐ w ∂μ, 0 ≤ L w) :
    MeasureTheory.Integrable (tailMass μ L) ∧ (∫ t, tailMass μ L t) = ∫ w, L w ∂μ :=
  open MeasureTheory in by
  have hj : Integrable (fun p : ℝ × ℂ => window (L p.2) p.1) (volume.prod μ) := by
    refine joint _ (windowMeas (hm.comp measurable_snd) measurable_fst) hi ?_
    filter_upwards [hp] with w hw
    refine ⟨(windowInt _).1, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (winPos _ _), (windowInt _).2, max_eq_left hw]
    exact le_rfl
  refine ⟨hj.integral_prod_left, ?_⟩
  unfold tailMass
  rw [integral_integral_swap (f := fun t w => window (L w) t) hj]
  apply integral_congr_ae
  filter_upwards [hp] with w hw
  exact (windowInt _).2.trans (max_eq_left hw)

private lemma tailHitsInt {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    {L : ℂ → ℝ} (hm : Measurable L) (b t : ℝ) :
    MeasureTheory.Integrable (tailHits μ L b t) plane ∧
      (∫ z, tailHits μ L b t z ∂plane) = tailMass μ L t :=
  open MeasureTheory in by
  have hsf := planeSF
  have hs : Measurable (magnify b t) := by unfold magnify; fun_prop
  have hj : Integrable (fun p : ℂ × ℂ => hits b t p.1 p.2 * window (L p.2) t)
      (plane.prod μ) := by
    refine joint _ ((diskMeas (hs.comp measurable_snd) measurable_fst).mul
      (windowMeas (hm.comp measurable_snd) measurable_const)) (integrable_const 1) ?_
    refine ae_of_all _ (fun w => ?_)
    have hd := diskInt (magnify b t w)
    have hprod := hd.1.mul_const (window (L w) t)
    refine ⟨hprod, ?_⟩
    refine (integral_mono hprod.norm hd.1 ?_).trans_eq hd.2
    intro z
    change ‖disk (magnify b t w) z * window (L w) t‖ ≤ disk (magnify b t w) z
    unfold disk window
    split_ifs <;> norm_num
  refine ⟨hj.integral_prod_left, ?_⟩
  unfold tailHits tailMass
  rw [integral_integral_swap (f := fun z w => hits b t z w * window (L w) t) hj]
  exact integral_congr_ae (ae_of_all _ (fun w => by
    dsimp only
    unfold hits
    rw [integral_mul_const, (diskInt _).2, one_mul]))

private lemma tailHitsPos (μ : MeasureTheory.Measure ℂ) (L : ℂ → ℝ) (b t : ℝ) (z : ℂ) :
    0 ≤ tailHits μ L b t z :=
  open MeasureTheory in by
  apply integral_nonneg
  intro w
  exact mul_nonneg (by unfold hits disk; split <;> norm_num) (winPos _ _)

private lemma expansion (b t : ℝ) (x w z : ℂ)
    (hx : dist z (magnify b t x) < 1) (hw : dist z (magnify b t w) < 1) :
    x ∈ Metric.ball w (2 / Real.exp (2 * (t + b))) :=
  open Real Metric in by
  have ht := dist_triangle_left (magnify b t x) (magnify b t w) z
  have hd := ht.trans_lt (show dist z (magnify b t x) + dist z (magnify b t w) < 2 by linarith)
  rw [dist_eq_norm, magnify, magnify, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hd
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (exp_pos _), mul_comm]
  exact hd

private lemma scaleBound (Q t : ℝ) (hQ : 1 ≤ Q) :
    Q * (Real.exp t * (2 / Real.exp (2 * (t + Real.log (2 * Q))))) ≤ Real.exp (-t) :=
  open Real in by
  have hq : 0 < Q := by linarith
  rw [two_mul (t + _), exp_add, exp_add, exp_log (by positivity), exp_neg]
  field_simp
  linarith

private lemma smallMass {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    {L : ℂ → ℝ} (hd : ∀ᵐ w ∂μ, ∀ r : ℝ, 0 < r →
      μ.real (Metric.ball w r) ≤ Real.exp (L w) * r)
    (Q : ℝ) (hQ : 1 ≤ Q) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Q * (∫ w, hits (Real.log (2 * Q)) t z w ∂μ) ≤ Real.exp (-t) +
      Q * tailHits μ L (Real.log (2 * Q)) t z :=
  open MeasureTheory Real Metric in by
  let b := log (2 * Q)
  let r := 2 / exp (2 * (t + b))
  have hr : 0 < r := by unfold r; positivity
  have hq : 0 ≤ Q := by linarith
  by_cases he : ∃ w : ℂ, dist z (magnify b t w) < 1 ∧ L w < t ∧
      μ.real (ball w r) ≤ exp (L w) * r
  · obtain ⟨w, hw, hl, hμ⟩ := he
    have hi : Integrable ((ball w r).indicator (1 : ℂ → ℝ)) μ :=
      (integrable_const _).indicator measurableSet_ball
    have hb : (∫ x, hits b t z x ∂μ) ≤ μ.real (ball w r) := by
      rw [← integral_indicator_one measurableSet_ball]
      refine integral_mono_of_nonneg (ae_of_all _ (fun x => ?_)) hi (ae_of_all _ (fun x => ?_))
      · change 0 ≤ hits b t z x
        unfold hits disk
        split <;> norm_num
      · change hits b t z x ≤ _
        by_cases hx : dist z (magnify b t x) < 1
        · rw [hits, disk, ite_eq_left hx, Set.indicator_of_mem (expansion b t x w z hx hw)]
          exact le_rfl
        · rw [hits, disk, ite_eq_right hx]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hh := hb.trans (hμ.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hl.le) hr.le))
    exact ((mul_le_mul_of_nonneg_left hh hq).trans (scaleBound Q t hQ)).trans
      (le_add_of_nonneg_right (mul_nonneg hq (tailHitsPos μ L b t z)))
  · have h : (∫ w, hits b t z w ∂μ) = tailHits μ L b t z := by
      apply integral_congr_ae
      filter_upwards [hd] with w hw
      by_cases hx : dist z (magnify b t w) < 1
      · have ht' : t ≤ L w := le_of_not_gt fun hl => he ⟨w, hx, hl, hw r hr⟩
        rw [window, ite_eq_left ⟨ht, ht'⟩, mul_one]
      · rw [hits, disk, ite_eq_right hx, zero_mul]
    rw [h]
    exact le_add_of_nonneg_left (exp_pos _).le

private lemma hitCount {q : ℕ} (y : Fin q → ℂ) (b t : ℝ) (z : ℂ) :
    (∑ i, hits b t z (y i)) = 0 ∨ 1 ≤ ∑ i, hits b t z (y i) := by
  by_cases h : ∃ i, dist z (magnify b t (y i)) < 1
  · obtain ⟨i, hi⟩ := h
    right
    calc
      _ = hits b t z (y i) := by rw [hits, disk, ite_eq_left hi]
      _ ≤ _ := Finset.single_le_sum (f := fun k => hits b t z (y k))
        (fun k _ => by unfold hits disk; split <;> norm_num) (Finset.mem_univ i)
  · left
    exact Finset.sum_eq_zero fun i _ => by rw [hits, disk, ite_eq_right (fun hi => h ⟨i, hi⟩)]

private lemma occupancy (j m u v : ℝ) (hj : j = 0 ∨ 1 ≤ j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : m ≤ u + v) : -(2 * u) * j - 2 * v ≤ (j - m) ^ 2 - j := by
  rcases hj with rfl | hj
  · linarith only [sq_nonneg m, hv]
  · linarith only [sq_nonneg (j - m - 1), mul_le_mul_of_nonneg_left hj hu, hj, hm]

private lemma pointLoss {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    {L : ℂ → ℝ} (hd : ∀ᵐ w ∂μ, ∀ r : ℝ, 0 < r →
      μ.real (Metric.ball w r) ≤ Real.exp (L w) * r)
    {q : ℕ} (y : Fin q → ℂ) (hq : 1 ≤ (q : ℝ)) (b : ℝ) (hb : b = Real.log (2 * (q : ℝ)))
    (t : ℝ) (z : ℂ) :
    -(cut t + 2 * decay t) * (∑ i, hits b t z (y i)) - 2 * (q : ℝ) * tailHits μ L b t z ≤
      score μ y (pairs b t z) :=
  open Real in by
  rw [pairCount]
  have hv := mul_nonneg (show 0 ≤ (q : ℝ) by positivity) (tailHitsPos μ L b t z)
  rcases le_or_gt t 0 with h | h
  · rw [cut, ite_eq_left h, decay, Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ)
      from not_lt.mpr h)]
    linarith only [hv, sq_nonneg ((∑ i, hits b t z (y i)) -
      (q : ℝ) * (∫ w, hits b t z w ∂μ))]
  · rw [cut, ite_eq_right h.not_ge, decay, Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ)
      from h), zero_add, mul_assoc 2 (q : ℝ)]
    have hm := smallMass hd q hq h z
    rw [← hb] at hm
    exact occupancy _ _ _ _ (hitCount y b t z) (exp_pos _).le hv hm

private lemma scaleLoss {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] {L : ℂ → ℝ} (hm : Measurable L)
    (hd : ∀ᵐ w ∂μ, ∀ r : ℝ, 0 < r → μ.real (Metric.ball w r) ≤ Real.exp (L w) * r)
    {q : ℕ} {y : Fin q → ℂ} (hy : Function.Injective y) (hq : 1 ≤ (q : ℝ))
    (b : ℝ) (hb : b = Real.log (2 * (q : ℝ))) (t : ℝ) :
    -(2 * (q : ℝ)) * (decay t + tailMass μ L t) ≤ score μ y (centered b t) :=
  open MeasureTheory in by
  have h1 (i : Fin q) (_h : i ∈ Finset.univ) := (diskInt (magnify b t (y i))).1
  have h2 := (integrable_finsetSum Finset.univ h1).const_mul (-(cut t + 2 * decay t))
  have h3 := (tailHitsInt (μ := μ) hm b t).1.const_mul (2 * (q : ℝ))
  obtain ⟨hint, he⟩ := planeScore (μ := μ) hy b t
  have h := integral_mono (h2.sub' h3) hint (pointLoss hd y hq b hb t)
  rw [integral_sub h2 h3, integral_const_mul, integral_const_mul,
    (tailHitsInt hm b t).2, integral_finsetSum Finset.univ h1] at h
  simp_rw [fun x => (diskInt x).2] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [he]
  linarith only [h]

private lemma totalLoss {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] {L : ℂ → ℝ} (hm : Measurable L)
    (hi : MeasureTheory.Integrable L μ) (hp : ∀ᵐ w ∂μ, 0 ≤ L w)
    (hd : ∀ᵐ w ∂μ, ∀ r : ℝ, 0 < r → μ.real (Metric.ball w r) ≤ Real.exp (L w) * r)
    {q : ℕ} {y : Fin q → ℂ} (hy : Function.Injective y) (hq : 1 ≤ (q : ℝ))
    (b : ℝ) (hb : b = Real.log (2 * (q : ℝ)))
    (hj : MeasureTheory.Integrable (fun t => score μ y (centered b t))) :
    -(2 * (q : ℝ)) * (1 + ∫ w, L w ∂μ) ≤ ∫ t, score μ y (centered b t) :=
  open MeasureTheory in by
  obtain ⟨ht, he⟩ := tailInt hm hi hp
  have h := integral_mono ((decayInt.1.fun_add ht).const_mul (-(2 * (q : ℝ)))) hj
    (scaleLoss hm hd hy hq b hb)
  rw [integral_const_mul, integral_add decayInt.1 ht, he, decayInt.2] at h
  exact h

theorem frozenCore : Frozen.Statement := by
  intro μ A q y h
  have hprob : MeasureTheory.IsProbabilityMeasure μ := h.prob
  have hdiff : MeasureTheory.NullSingletonClass μ := h.diffuse
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from h.positive)
  have hi : MeasureTheory.Integrable (fun w => Real.log (A w)) μ := h.logA
  let L := hi.aestronglyMeasurable.mk (fun w => Real.log (A w))
  have hm : Measurable L := hi.aestronglyMeasurable.measurable_mk
  have he : (fun w => Real.log (A w)) =ᵐ[μ] L := hi.aestronglyMeasurable.ae_eq_mk
  have hp : ∀ᵐ w ∂μ, 0 ≤ L w := by
    filter_upwards [h.disks, he] with w hw heq
    rw [← heq]
    exact Real.log_nonneg hw.1
  have hd : ∀ᵐ w ∂μ, ∀ r : ℝ, 0 < r →
      μ.real (Metric.ball w r) ≤ Real.exp (L w) * r := by
    filter_upwards [h.disks, he] with w hw heq
    intro r hr
    rw [← heq, Real.exp_log (zero_lt_one.trans_le hw.1)]
    exact (hw.2 r hr).trans (min_le_right _ _)
  let b := Real.log (2 * (q : ℝ))
  have hb : 0 ≤ b := Real.log_nonneg (by linarith)
  have hn : 0 ≤ ∫ w, L w ∂μ := MeasureTheory.integral_nonneg_of_ae hp
  have hy : Function.Injective y := h.distinct
  obtain ⟨hj, hscore⟩ := integratedScore (μ := μ) hy h.compact h.finiteLog h.cont b
  have hloss := totalLoss hm (hi.congr he) hp hd hy hq b rfl hj
  rw [hscore] at hloss
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  have hc : Frozen.densityCost μ A = ∫ w, L w ∂μ := MeasureTheory.integral_congr_ae he
  rw [hc]
  change Frozen.offDiag q y ≤ _ - _ + 12 * (q : ℝ) * (1 + b + ∫ w, L w ∂μ)
  linarith only [hloss, mul_le_mul_of_nonneg_left profileLower hq0,
    mul_nonneg hq0 hb, mul_nonneg hq0 hn, hq0]
