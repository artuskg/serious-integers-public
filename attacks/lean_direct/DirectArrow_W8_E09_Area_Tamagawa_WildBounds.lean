import Mathlib
import SzpiroConjectureSharp
import AbcInequalityRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-
Compiled and kernel-verified on local Lean 4.34.1 + Mathlib (d13f23b7) against
unmodified statements_only modules (TAR SHA-256
fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8).
Adapted from W8-04r with minimal Mathlib 4.34.1 API fixes and a depth-14 binary
odd-prime bit-bound certificate for `tamagawa_max4_failure_at_eight`.
-/

open MeasureTheory Set Filter Asymptotics IsDedekindDomain NumberField
open SzpiroConjectureSharp.Corollaries
open scoped Topology BigOperators


/-! ## Analytic area and height bounds -/

private theorem cubic_roots (W : WeierstrassCurve ℂ) :
    ∃ a b c : ℂ,
      (∀ z : ℂ, SzpiroConjectureSharp.Corollaries.twoCubic W z =
        4 * (z - a) * (z - b) * (z - c)) ∧
      (W.Δ ≠ 0 → a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  let P := W.twoTorsionPolynomial
  have ha : P.a ≠ 0 := by
    norm_num [P, WeierstrassCurve.twoTorsionPolynomial]
  have hs : (P.toPoly.map (RingHom.id ℂ)).Splits := IsAlgClosed.splits _
  obtain ⟨a, b, c, hr⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).mp hs
  refine ⟨a, b, c, ?_, ?_⟩
  · intro z
    have h := congrArg (fun Q : Polynomial ℂ => Q.eval z)
      (Cubic.eq_prod_three_roots ha hr)
    have hlead : P.a = (4 : ℂ) := rfl
    simp only [Cubic.map_toPoly, Polynomial.map_id, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      RingHom.id_apply, hlead] at h
    simpa only [P, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial,
      SzpiroConjectureSharp.Corollaries.twoCubic] using h
  · intro hΔ
    apply (Cubic.discr_ne_zero_iff_roots_ne ha hr).mp
    change W.twoTorsionPolynomial.discr ≠ 0
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]
    exact mul_ne_zero (by norm_num) hΔ

private theorem twoCubic_ae_ne_zero_translate (W : WeierstrassCurve ℂ) (d : ℂ) :
    ∀ᵐ z : ℂ, SzpiroConjectureSharp.Corollaries.twoCubic W (z - d) ≠ 0 := by
  obtain ⟨a, b, c, hf, _⟩ := cubic_roots W
  have ha : ∀ᵐ z : ℂ, z ≠ a + d := ae_iff.mpr (by simp)
  have hb : ∀ᵐ z : ℂ, z ≠ b + d := ae_iff.mpr (by simp)
  have hc : ∀ᵐ z : ℂ, z ≠ c + d := ae_iff.mpr (by simp)
  filter_upwards [ha, hb, hc] with z hza hzb hzc
  rw [hf]
  have hza' : z - d - a ≠ 0 := by
    intro h
    apply hza
    linear_combination h
  have hzb' : z - d - b ≠ 0 := by
    intro h
    apply hzb
    linear_combination h
  have hzc' : z - d - c ≠ 0 := by
    intro h
    apply hzc
    linear_combination h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hza') hzb') hzc'

private theorem locallyIntegrable_inv_norm :
    LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hK.isBounded
  apply IntegrableOn.mono_set (s := K) (t := Metric.ball (0 : ℂ) r) _ hr
  apply (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => r⁻¹)).mpr
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 r) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  apply hc.congr_fun _ measurableSet_Ioo
  intro y hy
  simp [Complex.finrank_real_complex, smul_eq_mul, hy.1.ne']

private theorem locallyIntegrable_inv_sub (a : ℂ) :
    LocallyIntegrable (fun z : ℂ => (z - a)⁻¹) := by
  have h0 : LocallyIntegrable (fun z : ℂ => z⁻¹) := by
    apply locallyIntegrable_inv_norm.mono (by fun_prop)
    apply Filter.Eventually.of_forall
    intro z
    simp [norm_inv]
  have hm : Measure.map (Homeomorph.addRight (-a)) (volume : Measure ℂ) = volume :=
    (measurePreserving_add_right volume (-a)).map_eq
  have hk : (fun z : ℂ => (z - a)⁻¹) = (fun z : ℂ => z⁻¹) ∘ Homeomorph.addRight (-a) := by
    funext z
    change (z - a)⁻¹ = (z + -a)⁻¹
    rw [sub_eq_add_neg]
  rw [hk, ← locallyIntegrable_map_homeomorph, hm]
  exact h0

private theorem locallyIntegrable_inv_twoCubic (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    LocallyIntegrable (fun z : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W z‖⁻¹) := by
  obtain ⟨a, b, c, hfac, hne⟩ := cubic_roots W
  obtain ⟨hab, hac, hbc⟩ := hne hΔ
  let A : ℂ := (4 * (a - b) * (a - c))⁻¹
  let B : ℂ := (4 * (b - a) * (b - c))⁻¹
  let C : ℂ := (4 * (c - a) * (c - b))⁻¹
  have hA : LocallyIntegrable (fun z : ℂ => A * (z - a)⁻¹) := fun x => by
    rcases locallyIntegrable_inv_sub a x with ⟨s, hs, hi⟩
    exact ⟨s, hs, hi.const_mul A⟩
  have hB : LocallyIntegrable (fun z : ℂ => B * (z - b)⁻¹) := fun x => by
    rcases locallyIntegrable_inv_sub b x with ⟨s, hs, hi⟩
    exact ⟨s, hs, hi.const_mul B⟩
  have hC : LocallyIntegrable (fun z : ℂ => C * (z - c)⁻¹) := fun x => by
    rcases locallyIntegrable_inv_sub c x with ⟨s, hs, hi⟩
    exact ⟨s, hs, hi.const_mul C⟩
  have hsum := (hA.add hB).add hC
  have hnorm : LocallyIntegrable (fun z : ℂ =>
      ‖A * (z - a)⁻¹ + B * (z - b)⁻¹ + C * (z - c)⁻¹‖) := by
    intro x
    simpa only [Pi.add_apply] using (hsum x).norm
  apply hnorm.congr
  have ha : ∀ᵐ z : ℂ, z ≠ a := ae_iff.mpr (by simp)
  have hb : ∀ᵐ z : ℂ, z ≠ b := ae_iff.mpr (by simp)
  have hc : ∀ᵐ z : ℂ, z ≠ c := ae_iff.mpr (by simp)
  filter_upwards [ha, hb, hc] with z hza hzb hzc
  have hid : A * (z - a)⁻¹ + B * (z - b)⁻¹ + C * (z - c)⁻¹ =
      (SzpiroConjectureSharp.Corollaries.twoCubic W z)⁻¹ := by
    rw [hfac]
    dsimp [A, B, C]
    field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc,
      sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm,
      sub_ne_zero.mpr hza, sub_ne_zero.mpr hzb, sub_ne_zero.mpr hzc]
    ring
  simp only [hid, norm_inv]

private theorem twoCubic_inverse_decay (W : WeierstrassCurve ℂ) :
    (fun z : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W z‖⁻¹)
      =O[Filter.cocompact ℂ] (fun z : ℂ => (1 + ‖z‖) ^ (-3 : ℝ)) := by
  obtain ⟨a, b, c, hfac, _⟩ := cubic_roots W
  refine Asymptotics.isBigO_iff.mpr ⟨16, ?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop
    (2 * (1 + ‖a‖ + ‖b‖ + ‖c‖))] with z hz
  have hra : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - a) a
  have hrb : ‖z‖ ≤ ‖z - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - b) b
  have hrc : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - c) c
  have ha : (1 + ‖z‖) / 4 ≤ ‖z - a‖ := by
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  have hb : (1 + ‖z‖) / 4 ≤ ‖z - b‖ := by
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  have hc : (1 + ‖z‖) / 4 ≤ ‖z - c‖ := by
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  have hprod : ((1 + ‖z‖) / 4) ^ 3 ≤ ‖z - a‖ * ‖z - b‖ * ‖z - c‖ := by
    calc
      ((1 + ‖z‖) / 4) ^ 3 = ((1 + ‖z‖) / 4) * ((1 + ‖z‖) / 4) *
          ((1 + ‖z‖) / 4) := by ring
      _ ≤ ‖z - a‖ * ‖z - b‖ * ‖z - c‖ := by gcongr
  have hlo : (1 + ‖z‖) ^ 3 / 16 ≤
      ‖SzpiroConjectureSharp.Corollaries.twoCubic W z‖ := by
    rw [hfac]
    simp only [norm_mul]
    norm_num
    nlinarith [hprod]
  have hpos : 0 < (1 + ‖z‖) ^ 3 / 16 := by positivity
  have hi := one_div_le_one_div_of_le hpos hlo
  have hp : (1 + ‖z‖) ^ (-3 : ℝ) = ((1 + ‖z‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), hp]
  simpa [one_div, inv_div, div_eq_mul_inv] using hi

theorem integrable_inv_norm_twoCubic (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    MeasureTheory.Integrable (fun x : ℂ =>
      ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹) := by
  have hg : Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-3 : ℝ)) :=
    integrable_one_add_norm (by norm_num)
  exact (locallyIntegrable_inv_twoCubic W hΔ).integrable_of_isBigO_cocompact
    (twoCubic_inverse_decay W) (hg.integrableAtFilter _)

theorem curveArea_pos_of_disc_ne_zero (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    0 < SzpiroConjectureSharp.Corollaries.curveArea W := by
  have hi := integrable_inv_norm_twoCubic W hΔ
  have hae : ∀ᵐ z : ℂ,
      SzpiroConjectureSharp.Corollaries.twoCubic W z ≠ 0 := by
    filter_upwards [twoCubic_ae_ne_zero_translate W 0] with z hz
    simpa using hz
  have hs : volume (Function.support (fun z : ℂ =>
      ‖SzpiroConjectureSharp.Corollaries.twoCubic W z‖⁻¹)) = volume (univ : Set ℂ) := by
    apply measure_congr
    filter_upwards [hae] with z hz
    simp [Function.mem_support, hz]
  have hp : 0 < ∫ z : ℂ, ‖SzpiroConjectureSharp.Corollaries.twoCubic W z‖⁻¹ := by
    rw [integral_pos_iff_support_of_nonneg (fun z => by positivity) hi, hs]
    simp
  exact mul_pos (by norm_num) hp

private theorem twoCubic_depressed (W : WeierstrassCurve ℂ) (z : ℂ) :
    SzpiroConjectureSharp.Corollaries.twoCubic W (z - W.b₂ / 12) =
      4 * z ^ 3 - W.c₄ / 12 * z - W.c₆ / 216 := by
  simp only [SzpiroConjectureSharp.Corollaries.twoCubic,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private theorem disc_polynomial_bound (B a b r : ℝ)
    (hr : 0 ≤ r) (ha : a ≤ B ^ 4) (hb : b ≤ B ^ 6)
    (hR : r ≤ B ^ 2 / 6) :
    4 * r ^ 3 + a / 12 * r + b / 216 ≤ B ^ 6 / 27 := by
  have hcubic : r ^ 3 ≤ (B ^ 2 / 6) ^ 3 := by gcongr
  have hlinear : a / 12 * r ≤ B ^ 4 / 12 * (B ^ 2 / 6) := by
    calc
      a / 12 * r ≤ B ^ 4 / 12 * r :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ha (by norm_num)) hr
      _ ≤ B ^ 4 / 12 * (B ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
  calc
    4 * r ^ 3 + a / 12 * r + b / 216 ≤
        4 * (B ^ 2 / 6) ^ 3 + B ^ 4 / 12 * (B ^ 2 / 6) + B ^ 6 / 216 :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hcubic (by norm_num)) hlinear)
        (div_le_div_of_nonneg_right hb (by norm_num))
    _ = B ^ 6 / 27 := by ring

private theorem twoCubic_norm_on_disc (W : WeierstrassCurve ℂ) (B : ℝ) (z : ℂ)
    (h4 : ‖W.c₄‖ ≤ B ^ 4) (h6 : ‖W.c₆‖ ≤ B ^ 6)
    (hz : ‖z‖ ≤ B ^ 2 / 6) :
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W (z - W.b₂ / 12)‖ ≤
      B ^ 6 / 27 := by
  rw [twoCubic_depressed]
  calc
    ‖4 * z ^ 3 - W.c₄ / 12 * z - W.c₆ / 216‖ ≤
        ‖4 * z ^ 3 - W.c₄ / 12 * z‖ + ‖W.c₆ / 216‖ := norm_sub_le _ _
    _ ≤ (‖4 * z ^ 3‖ + ‖W.c₄ / 12 * z‖) + ‖W.c₆ / 216‖ := by
      gcongr
      exact norm_sub_le _ _
    _ = 4 * ‖z‖ ^ 3 + ‖W.c₄‖ / 12 * ‖z‖ + ‖W.c₆‖ / 216 := by
      norm_num [norm_mul, norm_div, norm_pow]
    _ ≤ B ^ 6 / 27 :=
      disc_polynomial_bound B ‖W.c₄‖ ‖W.c₆‖ ‖z‖ (norm_nonneg z) h4 h6 hz

private theorem curveArea_lower_bound (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0)
    (B : ℝ) (hB : 0 < B) (h4 : ‖W.c₄‖ ≤ B ^ 4) (h6 : ‖W.c₆‖ ≤ B ^ 6) :
    (B ^ 2)⁻¹ ≤ SzpiroConjectureSharp.Corollaries.curveArea W := by
  let f : ℂ → ℝ := fun z =>
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W (z - W.b₂ / 12)‖⁻¹
  let S : Set ℂ := Metric.ball 0 (B ^ 2 / 6)
  have hi : Integrable f :=
    (integrable_inv_norm_twoCubic W hΔ).comp_sub_right (W.b₂ / 12)
  have hconst : IntegrableOn (fun _ : ℂ => 27 / B ^ 6) S := by
    dsimp [S]
    exact integrableOn_const
  have hbound : (fun _ : ℂ => 27 / B ^ 6) ≤ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (twoCubic_ae_ne_zero_translate W (W.b₂ / 12))] with z hz hzn
    have hz' : ‖z‖ ≤ B ^ 2 / 6 := by
      change dist z 0 < B ^ 2 / 6 at hz
      simpa only [dist_zero_right] using hz.le
    have hn : 0 < ‖SzpiroConjectureSharp.Corollaries.twoCubic W (z - W.b₂ / 12)‖ :=
      norm_pos_iff.mpr hzn
    have hrec := one_div_le_one_div_of_le hn (twoCubic_norm_on_disc W B z h4 h6 hz')
    simpa [f, one_div, inv_div, div_eq_mul_inv] using hrec
  have hcomp := integral_mono_ae hconst hi.integrableOn hbound
  have hvol : volume.real S = (B ^ 2 / 6) ^ 2 * Real.pi := by
    simp [S, Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ B ^ 2 / 6), NNReal.coe_real_pi]
  have heval : 2 * (volume.real S * (27 / B ^ 6)) =
      (3 * Real.pi / 2) * (B ^ 2)⁻¹ := by
    rw [hvol]
    field_simp [hB.ne']
    ring
  have hπ : 1 ≤ 3 * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  calc
    (B ^ 2)⁻¹ ≤ (3 * Real.pi / 2) * (B ^ 2)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ (B ^ 2)⁻¹)
    _ = 2 * ∫ z in S, (27 / B ^ 6) := by
      rw [setIntegral_const, smul_eq_mul, heval]
    _ ≤ 2 * ∫ z in S, f z := mul_le_mul_of_nonneg_left hcomp (by norm_num)
    _ ≤ 2 * ∫ z, f z := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun z => by dsimp [f]; positivity)
    _ = SzpiroConjectureSharp.Corollaries.curveArea W := by
      dsimp [f, SzpiroConjectureSharp.Corollaries.curveArea]
      congr 1
      exact integral_sub_right_eq_self
        (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹) (W.b₂ / 12)

private theorem faltingsHeightInt_le_log_of_coeff_bounds
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (B : ℝ) (hB : 0 < B)
    (h4 : ‖(W.c₄ : ℂ)‖ ≤ B ^ 4) (h6 : ‖(W.c₆ : ℂ)‖ ≤ B ^ 6) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B := by
  have hΔC : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    simpa using hΔ
  have harea := curveArea_lower_bound (W.map (Int.castRingHom ℂ)) hΔC B hB
    (by simpa using h4) (by simpa using h6)
  have hlog := Real.log_le_log (by positivity : 0 < (B ^ 2)⁻¹) harea
  simp only [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hlog
  unfold SzpiroConjectureSharp.Corollaries.faltingsHeightInt
  nlinarith

theorem faltingsHeightInt_le_elementary_unconditional
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤
      (1 / 12 : ℝ) * Real.log
        (max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2))) := by
  let M : ℝ := max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2))
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  let B : ℝ := M ^ ((1 : ℝ) / 12)
  have hB : 0 < B := Real.rpow_pos_of_pos hM _
  have hB12 : B ^ 12 = M := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
  have h4 : ‖(W.c₄ : ℂ)‖ ≤ B ^ 4 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      ‖(W.c₄ : ℂ)‖ ^ 3 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      _ = B ^ 12 := hB12.symm
      _ = (B ^ 4) ^ 3 := by ring
  have h6 : ‖(W.c₆ : ℂ)‖ ≤ B ^ 6 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      ‖(W.c₆ : ℂ)‖ ^ 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      _ = B ^ 12 := hB12.symm
      _ = (B ^ 6) ^ 2 := by ring
  have hf := faltingsHeightInt_le_log_of_coeff_bounds W hΔ B hB h4 h6
  simpa only [B, Real.log_rpow hM, M] using hf

theorem overRationals_conj1_implies_conj2
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (B : ℝ) (hB : 1 ≤ B)
    (h1 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B := by
  have hBp : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hB
  apply faltingsHeightInt_le_log_of_coeff_bounds W hΔ B hBp
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      ‖(W.c₄ : ℂ)‖ ^ 3 = ((|W.c₄| ^ 3 : ℤ) : ℝ) := by
        simp only [Complex.norm_intCast, Int.cast_pow, Int.cast_abs]
      _ ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        have hle : |W.c₄| ^ 3 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
          (le_max_left _ _).trans (le_max_left _ _)
        exact_mod_cast hle
      _ ≤ B ^ 12 := h1
      _ = (B ^ 4) ^ 3 := by ring
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      ‖(W.c₆ : ℂ)‖ ^ 2 = ((W.c₆ ^ 2 : ℤ) : ℝ) := by
        simp only [Complex.norm_intCast, Int.cast_pow, sq_abs]
      _ ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        have hle : W.c₆ ^ 2 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
          (le_max_right _ _).trans (le_max_left _ _)
        exact_mod_cast hle
      _ ≤ B ^ 12 := h1
      _ = (B ^ 6) ^ 2 := by ring

theorem cusp_nonintegrable :
    ¬ MeasureTheory.Integrable (fun x : ℂ =>
      ‖SzpiroConjectureSharp.Corollaries.twoCubic
        (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℂ) x‖⁻¹) := by
  intro h
  have h' : Integrable (fun x : ℂ => (‖x‖ ^ 3)⁻¹) := by
    convert h.const_mul (4 : ℝ) using 1
    ext x
    norm_num [SzpiroConjectureSharp.Corollaries.twoCubic,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      norm_mul, norm_pow, mul_inv_rev]
    ring
  have hr := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => (r ^ 3)⁻¹)).mp h'
  have hr' : IntegrableOn (fun r : ℝ => r * (r ^ 3)⁻¹) (Ioi 0) := by
    simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one,
      smul_eq_mul] using hr
  have hp : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi 0) := by
    apply hr'.congr_fun _ measurableSet_Ioi
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    dsimp only
    rw [Real.rpow_neg (le_of_lt hr), Real.rpow_two]
    field_simp [hr0]
  exact not_integrableOn_Ioi_rpow (-2) hp

/-! ## Arithmetic Tamagawa bounds -/

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      omega

private theorem exponent_bound (a k : ℕ) (hk : 1 ≤ k) :
    a ^ k ≤ k ^ k * 2 ^ a := by
  have hk0 : 0 < k := by omega
  have hmod := Nat.mod_lt a hk0
  have hdiv := Nat.div_add_mod a k
  have hpow := succ_le_two_pow (a / k)
  have ha : a ≤ k * 2 ^ (a / k) := by
    nlinarith [Nat.mul_le_mul_left k hpow]
  have hexp : a / k * k ≤ a := Nat.div_mul_le_self a k
  calc
    a ^ k ≤ (k * 2 ^ (a / k)) ^ k := by gcongr
    _ = k ^ k * 2 ^ (a / k * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ k ^ k * 2 ^ a := by gcongr

private theorem prime_finprod_eq (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℕ)
    (hc : ∀ p : ℕ, p.Prime → p ∉ s → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) = ∏ p ∈ s, (c p : ℝ) := by
  have hsub : (∏ᶠ p : Nat.Primes, (c p : ℝ)) = ∏ᶠ (p : ℕ) (_ : p.Prime), (c p : ℝ) :=
    finprod_subtype_eq_finprod_cond (p := Nat.Prime) (f := fun n : ℕ => (c n : ℝ))
  rw [hsub]
  apply finprod_cond_eq_prod_of_cond_iff
  intro p hp
  constructor
  · intro hprime
    by_contra hn
    exact hp (by simp [hc p hprime hn])
  · exact hs p

private theorem primeFactors_finprod_eq (Δ : ℕ) (c : ℕ → ℕ)
    (hc : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) = ∏ p ∈ Δ.primeFactors, (c p : ℝ) := by
  apply prime_finprod_eq Δ.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) c
  intro p hp hn
  apply hc p hp
  exact Finsupp.notMem_support_iff.mp hn

private theorem weighted_product_bound
    (s t : Finset ℕ) (c e w : ℕ → ℕ) (k : ℕ)
    (hlocal : ∀ p ∈ s, c p ^ k ≤ w p * p ^ e p)
    (hw : ∀ p : ℕ, 1 ≤ w p)
    (hout : ∀ p ∈ s, p ∉ t → w p = 1) :
    (∏ p ∈ s, c p) ^ k ≤ (∏ p ∈ t, w p) * ∏ p ∈ s, p ^ e p := by
  have hweight : (∏ p ∈ s, w p) ≤ ∏ p ∈ t, w p := by
    have heq : (∏ p ∈ s ∩ t, w p) = ∏ p ∈ s, w p := by
      apply Finset.prod_subset Finset.inter_subset_left
      intro p hp hnot
      apply hout p hp
      intro hpt
      exact hnot (Finset.mem_inter.mpr ⟨hp, hpt⟩)
    rw [← heq]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ _ => hw p)
  calc
    (∏ p ∈ s, c p) ^ k = ∏ p ∈ s, c p ^ k := (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ s, w p * p ^ e p := Finset.prod_le_prod hlocal
    _ = (∏ p ∈ s, w p) * ∏ p ∈ s, p ^ e p := Finset.prod_mul_distrib
    _ ≤ (∏ p ∈ t, w p) * ∏ p ∈ s, p ^ e p := Nat.mul_le_mul_right _ hweight

private theorem real_root_bound (P C D : ℝ) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (k : ℕ) (hk : 1 ≤ k) (hpow : P ^ k ≤ C ^ k * D) :
    P ≤ C * D ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h := Real.rpow_le_rpow (pow_nonneg hP k) hpow
    (show 0 ≤ (k : ℝ)⁻¹ by positivity)
  simpa only [one_div, Real.mul_rpow (pow_nonneg hC k) hD,
    Real.pow_rpow_inv_natCast hP hk0, Real.pow_rpow_inv_natCast hC hk0] using h

theorem tamagawa_divisor_bound
    (Δ : ℕ) (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k)
    (c : ℕ → ℕ)
    (hc_le : ∀ p : ℕ, p.Prime → c p ≤ max 1 (Δ.factorization p))
    (hc_good : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤
      ((2 * (k : ℝ)) ^ (2 ^ k)) * (Δ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  classical
  let w : ℕ → ℕ := fun p => if p < 2 ^ k then (2 * k) ^ k else 1
  have hlocal (p : ℕ) (hp : p ∈ Δ.primeFactors) :
      c p ^ k ≤ w p * p ^ Δ.factorization p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hprime.two_le
    have ha0 : Δ.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have ha1 : 1 ≤ Δ.factorization p := by omega
    have hc : c p ≤ Δ.factorization p := by
      simpa only [max_eq_right ha1] using hc_le p hprime
    by_cases hsmall : p < 2 ^ k
    · simp only [w, hsmall, ↓reduceIte]
      calc
        c p ^ k ≤ Δ.factorization p ^ k := by gcongr
        _ ≤ k ^ k * 2 ^ Δ.factorization p := exponent_bound _ _ hk
        _ ≤ (2 * k) ^ k * p ^ Δ.factorization p := by
          gcongr
          omega
    · simp only [w, hsmall, ↓reduceIte, one_mul]
      have ha : Δ.factorization p ≤ 2 ^ Δ.factorization p :=
        le_trans (Nat.le_succ _) (succ_le_two_pow _)
      calc
        c p ^ k ≤ (2 ^ Δ.factorization p) ^ k := by
          gcongr
          omega
        _ = (2 ^ k) ^ Δ.factorization p := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ p ^ Δ.factorization p := by gcongr; omega
  have hw (p : ℕ) : 1 ≤ w p := by
    dsimp [w]
    split_ifs
    · have hpos : 0 < (2 * k) ^ k := pow_pos (by omega) _
      omega
    · omega
  have hout (p : ℕ) (_hp : p ∈ Δ.primeFactors)
      (hn : p ∉ Finset.range (2 ^ k)) : w p = 1 := by
    simp only [Finset.mem_range] at hn
    simp [w, hn]
  have H := weighted_product_bound Δ.primeFactors (Finset.range (2 ^ k))
    c Δ.factorization w k hlocal hw hout
  have hwprod : (∏ p ∈ Finset.range (2 ^ k), w p) = ((2 * k) ^ k) ^ (2 ^ k) := by
    calc
      (∏ p ∈ Finset.range (2 ^ k), w p) =
          ∏ _p ∈ Finset.range (2 ^ k), (2 * k) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [w, Finset.mem_range.mp hp]
      _ = _ := by simp
  rw [hwprod, ← Nat.prod_primeFactors_pow_factorization hΔ.ne'] at H
  have heq : ((2 * k) ^ k) ^ (2 ^ k) = ((2 * k) ^ (2 ^ k)) ^ k := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [heq] at H
  have HR : ((∏ p ∈ Δ.primeFactors, (c p : ℝ)) ^ k) ≤
      ((2 * (k : ℝ)) ^ (2 ^ k)) ^ k * (Δ : ℝ) := by
    exact_mod_cast H
  rw [primeFactors_finprod_eq Δ c hc_good]
  exact real_root_bound _ _ _ (by positivity) (by positivity) (by positivity) k hk HR

theorem tamagawa_divisor_bound_of_B
    (Δ : ℕ) (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B)
    (hΔB : (Δ : ℝ) ≤ B ^ 12)
    (c : ℕ → ℕ)
    (hc_le : ∀ p : ℕ, p.Prime → c p ≤ max 1 (Δ.factorization p))
    (hc_good : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤
      ((2 * (k : ℝ)) ^ (2 ^ k)) * B ^ ((12 : ℝ) / (k : ℝ)) := by
  calc
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤
        ((2 * (k : ℝ)) ^ (2 ^ k)) * (Δ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      tamagawa_divisor_bound Δ hΔ k hk c hc_le hc_good
    _ ≤ ((2 * (k : ℝ)) ^ (2 ^ k)) * (B ^ 12) ^ ((1 : ℝ) / (k : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg Δ) hΔB (by positivity))
      positivity
    _ = ((2 * (k : ℝ)) ^ (2 ^ k)) * B ^ ((12 : ℝ) / (k : ℝ)) := by
      congr 1
      rw [← Real.rpow_natCast B 12, ← Real.rpow_mul hB.le]
      congr 1
      ring

theorem tamagawa_max4_bound_k1
    (Δ : ℕ) (hΔ : 0 < Δ) (c : ℕ → ℕ)
    (hc_le : ∀ p : ℕ, p.Prime → c p ≤ max 4 (Δ.factorization p))
    (hc_good : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤ 4 * (Δ : ℝ) := by
  classical
  let w : ℕ → ℕ := fun p => if p < 4 then 2 else 1
  have hlocal (p : ℕ) (hp : p ∈ Δ.primeFactors) :
      c p ^ 1 ≤ w p * p ^ Δ.factorization p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hprime.two_le
    have ha0 : Δ.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have ha1 : 1 ≤ Δ.factorization p := by omega
    have hpa : p ≤ p ^ Δ.factorization p := by
      calc
        p = p ^ 1 := by simp
        _ ≤ p ^ Δ.factorization p := by gcongr
    have hea : Δ.factorization p ≤ p ^ Δ.factorization p := by
      calc
        Δ.factorization p ≤ 2 ^ Δ.factorization p :=
          le_trans (Nat.le_succ _) (succ_le_two_pow _)
        _ ≤ p ^ Δ.factorization p := by gcongr
    have hc := hc_le p hprime
    by_cases hsmall : p < 4
    · simp only [w, hsmall, ↓reduceIte, pow_one]
      exact hc.trans (max_le (by omega) (by omega))
    · simp only [w, hsmall, ↓reduceIte, one_mul, pow_one]
      exact hc.trans (max_le (by omega) hea)
  have hw (p : ℕ) : 1 ≤ w p := by dsimp [w]; split_ifs <;> omega
  have hout (p : ℕ) (hp : p ∈ Δ.primeFactors)
      (hn : p ∉ ({2, 3} : Finset ℕ)) : w p = 1 := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hn' : p ≠ 2 ∧ p ≠ 3 := by simpa using hn
    have hnot : ¬ p < 4 := by omega
    simp [w, hnot]
  have H := weighted_product_bound Δ.primeFactors {2, 3}
    c Δ.factorization w 1 hlocal hw hout
  have hwprod : (∏ p ∈ ({2, 3} : Finset ℕ), w p) = 4 := by norm_num [w]
  rw [hwprod, ← Nat.prod_primeFactors_pow_factorization hΔ.ne', pow_one] at H
  rw [primeFactors_finprod_eq Δ c hc_good]
  exact_mod_cast H

theorem tamagawa_max4_bound_k2
    (Δ : ℕ) (hΔ : 0 < Δ) (c : ℕ → ℕ)
    (hc_le : ∀ p : ℕ, p.Prime → c p ≤ max 4 (Δ.factorization p))
    (hc_good : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤ 256 * (Δ : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  let t : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let w : ℕ → ℕ := fun p => if p < 4 then 8 else if p < 16 then 4 else 1
  have hlocal (p : ℕ) (hp : p ∈ Δ.primeFactors) :
      c p ^ 2 ≤ w p * p ^ Δ.factorization p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hprime.two_le
    have ha0 : Δ.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have ha1 : 1 ≤ Δ.factorization p := by omega
    have hpa : p ≤ p ^ Δ.factorization p := by
      calc
        p = p ^ 1 := by simp
        _ ≤ p ^ Δ.factorization p := by gcongr
    have hea : Δ.factorization p ≤ 2 ^ Δ.factorization p :=
      le_trans (Nat.le_succ _) (succ_le_two_pow _)
    have he2 : Δ.factorization p ^ 2 ≤ 4 * p ^ Δ.factorization p := by
      calc
        Δ.factorization p ^ 2 ≤ 2 ^ 2 * 2 ^ Δ.factorization p :=
          exponent_bound _ 2 (by omega)
        _ ≤ 4 * p ^ Δ.factorization p := by norm_num; gcongr
    have he4 (hp4 : 4 ≤ p) : Δ.factorization p ^ 2 ≤ p ^ Δ.factorization p := by
      calc
        Δ.factorization p ^ 2 ≤ (2 ^ Δ.factorization p) ^ 2 := by gcongr
        _ = 4 ^ Δ.factorization p := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        _ ≤ p ^ Δ.factorization p := by gcongr
    have hfour : 4 ^ 2 ≤ w p * p ^ Δ.factorization p := by
      by_cases h4 : p < 4
      · simp only [w, h4, ↓reduceIte]
        norm_num
        omega
      · by_cases h16 : p < 16
        · simp only [w, h4, h16, ↓reduceIte]
          norm_num
          omega
        · simp only [w, h4, h16, ↓reduceIte, one_mul]
          norm_num
          omega
    have he : Δ.factorization p ^ 2 ≤ w p * p ^ Δ.factorization p := by
      by_cases h4 : p < 4
      · simp only [w, h4, ↓reduceIte]
        omega
      · by_cases h16 : p < 16
        · simp only [w, h4, h16, ↓reduceIte]
          exact he2
        · simp only [w, h4, h16, ↓reduceIte, one_mul]
          exact he4 (by omega)
    calc
      c p ^ 2 ≤ (max 4 (Δ.factorization p)) ^ 2 := by
        gcongr
        exact hc_le p hprime
      _ ≤ w p * p ^ Δ.factorization p := by
        rcases le_total 4 (Δ.factorization p) with h | h
        · simpa only [max_eq_right h] using he
        · simpa only [max_eq_left h] using hfour
  have hw (p : ℕ) : 1 ≤ w p := by dsimp [w]; split_ifs <;> omega
  have hout (p : ℕ) (hp : p ∈ Δ.primeFactors) (hn : p ∉ t) : w p = 1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnot : ¬ p < 16 := by
      intro hlt
      apply hn
      dsimp [t]
      interval_cases p <;> (try norm_num at hprime) <;> decide
    have hnot4 : ¬ p < 4 := by omega
    simp [w, hnot, hnot4]
  have H := weighted_product_bound Δ.primeFactors t c Δ.factorization w 2 hlocal hw hout
  have hwprod : (∏ p ∈ t, w p) = 16384 := by norm_num [w, t]
  rw [hwprod, ← Nat.prod_primeFactors_pow_factorization hΔ.ne'] at H
  have H' : (∏ p ∈ Δ.primeFactors, c p) ^ 2 ≤ 256 ^ 2 * Δ := by
    calc
      (∏ p ∈ Δ.primeFactors, c p) ^ 2 ≤ 16384 * Δ := H
      _ ≤ 256 ^ 2 * Δ := by gcongr; norm_num
  have HR : (∏ p ∈ Δ.primeFactors, (c p : ℝ)) ^ 2 ≤ 256 ^ 2 * (Δ : ℝ) := by
    exact_mod_cast H'
  rw [primeFactors_finprod_eq Δ c hc_good]
  exact real_root_bound _ _ _ (by positivity) (by norm_num) (by positivity) 2 (by omega) HR

private def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
   151, 157, 163, 167, 173, 179, 181]

private def isOddPrimeFast (n : ℕ) : Bool :=
  if n ≤ 181 then n ∈ smallOddPrimes
  else smallOddPrimes.all (fun q => n % q != 0)

private theorem smallOddPrimes_prime : ∀ q ∈ smallOddPrimes, q.Prime := by
  decide +kernel

private theorem odd_prime_mem_smallOddPrimes (q : ℕ) (hq : q.Prime)
    (h2 : q ≠ 2) (hlt : q < 182) : q ∈ smallOddPrimes := by
  have h : ∀ n < 182, n.Prime → n ≠ 2 → n ∈ smallOddPrimes := by decide +kernel
  exact h q hlt hq h2

private theorem isOddPrimeFast_prime (k : ℕ) (hk : k < 2 ^ 14)
    (h : isOddPrimeFast (2 * k + 1) = true) : (2 * k + 1).Prime := by
  set n := 2 * k + 1
  unfold isOddPrimeFast at h
  split_ifs at h with hle
  · exact smallOddPrimes_prime n (by simpa using h)
  · by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hnlt : n < 182 * 182 := by omega
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : n.minFac < 182 := by nlinarith
    have h2 : n.minFac ≠ 2 := by
      intro hEq
      rw [hEq] at hdvd
      omega
    have hmem : n.minFac ∈ smallOddPrimes :=
      odd_prime_mem_smallOddPrimes n.minFac hp h2 hlt
    have hall := List.all_eq_true.mp h n.minFac hmem
    have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [hmod] at hall

private def bitBound2 (p : ℕ) : ℕ := Nat.log2 (p * p) + 1

private theorem sq_le_two_pow_bitBound2 (p : ℕ) (hp : 0 < p) :
    p ^ 2 ≤ 2 ^ bitBound2 p := by
  have hpos : p * p ≠ 0 := by positivity
  have hlt : p * p < 2 ^ (Nat.log2 (p * p) + 1) :=
    (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
  simpa [bitBound2, sq] using hlt.le

private def scanOdd (lo : ℕ) : ℕ → ℕ × ℕ
  | 0 =>
      let p := 2 * lo + 1
      if isOddPrimeFast p then (1, bitBound2 p) else (0, 0)
  | d + 1 =>
      let a := scanOdd lo d
      let b := scanOdd (lo + 2 ^ d) d
      (a.1 + b.1, a.2 + b.2)

private theorem scanOdd_spec (lo d : ℕ) :
    (scanOdd lo d).1 =
      ((Finset.Ico lo (lo + 2 ^ d)).filter (fun k => isOddPrimeFast (2 * k + 1))).card ∧
    (scanOdd lo d).2 =
      ∑ k ∈ (Finset.Ico lo (lo + 2 ^ d)).filter (fun k => isOddPrimeFast (2 * k + 1)),
        bitBound2 (2 * k + 1) := by
  induction d generalizing lo with
  | zero =>
      have hico : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
        ext x
        simp only [Finset.mem_Ico, pow_zero, Finset.mem_singleton]
        omega
      rw [hico]
      dsimp [scanOdd]
      by_cases hp : isOddPrimeFast (2 * lo + 1) = true
      · simp [hp, Finset.filter_singleton]
      · simp [hp, Finset.filter_singleton]
  | succ d ih =>
      have hunion : Finset.Ico lo (lo + 2 ^ (d + 1)) =
          Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
        rw [show lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d by ring]
        exact (Finset.Ico_union_Ico_eq_Ico
          (Nat.le_add_right lo (2 ^ d))
          (Nat.le_add_right (lo + 2 ^ d) (2 ^ d))).symm
      have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d))
          (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      have hfilt : (Finset.Ico lo (lo + 2 ^ (d + 1))).filter (fun k => isOddPrimeFast (2 * k + 1)) =
          (Finset.Ico lo (lo + 2 ^ d)).filter (fun k => isOddPrimeFast (2 * k + 1)) ∪
          (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter (fun k => isOddPrimeFast (2 * k + 1)) := by
        rw [hunion, Finset.filter_union]
      have hdisjF : Disjoint
          ((Finset.Ico lo (lo + 2 ^ d)).filter (fun k => isOddPrimeFast (2 * k + 1)))
          ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter (fun k => isOddPrimeFast (2 * k + 1))) :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      dsimp [scanOdd]
      rw [hfilt, Finset.card_union_of_disjoint hdisjF, Finset.sum_union hdisjF]
      exact ⟨by rw [(ih lo).1, (ih (lo + 2 ^ d)).1], by rw [(ih lo).2, (ih (lo + 2 ^ d)).2]⟩

private theorem scanOdd_cert :
    16384 + (scanOdd 0 14).2 < 32 * (scanOdd 0 14).1 := by
  decide +kernel

private theorem prod_sq_le_two_pow_sum (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    (∏ p ∈ s, p) ^ 2 ≤ 2 ^ ∑ p ∈ s, bitBound2 p := by
  calc
    (∏ p ∈ s, p) ^ 2 = ∏ p ∈ s, p ^ 2 := (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ s, 2 ^ bitBound2 p :=
      Finset.prod_le_prod (fun p hp => sq_le_two_pow_bitBound2 p (hs p hp))
    _ = 2 ^ ∑ p ∈ s, bitBound2 p := Finset.prod_pow_eq_pow_sum ..

private theorem pow_lt_of_bit_ineq (m D N E : ℕ)
    (hD : D ^ 2 ≤ 2 ^ E) (hcert : 64 * m + E < 32 * N) :
    16 ^ (8 * m) * D < 4 ^ (8 * N) := by
  have h16 : (16 ^ (8 * m)) ^ 2 = 2 ^ (64 * m) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have h4 : (4 ^ (8 * N)) ^ 2 = 2 ^ (32 * N) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hpow : (16 ^ (8 * m) * D) ^ 2 < (4 ^ (8 * N)) ^ 2 := by
    calc
      (16 ^ (8 * m) * D) ^ 2 = (16 ^ (8 * m)) ^ 2 * D ^ 2 := mul_pow _ _ _
      _ = 2 ^ (64 * m) * D ^ 2 := by rw [h16]
      _ ≤ 2 ^ (64 * m) * 2 ^ E := Nat.mul_le_mul_left _ hD
      _ = 2 ^ (64 * m + E) := (pow_add 2 _ _).symm
      _ < 2 ^ (32 * N) := Nat.pow_lt_pow_right (by norm_num) hcert
      _ = (4 ^ (8 * N)) ^ 2 := h4.symm
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hpow

private def counterIdx : Finset ℕ :=
  (Finset.Ico 0 (0 + 2 ^ 14)).filter (fun k => isOddPrimeFast (2 * k + 1))

private def counterPrimes : Finset ℕ :=
  counterIdx.image (fun k => 2 * k + 1)

private theorem counterPrimes_prime : ∀ p ∈ counterPrimes, p.Prime := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
  have hk' := Finset.mem_filter.mp hk
  have hlt : k < 2 ^ 14 := by
    have := (Finset.mem_Ico.mp hk'.1).2
    omega
  exact isOddPrimeFast_prime k hlt hk'.2

private theorem exists_counterPrimes :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧
      16 ^ (8 * 256) * (∏ p ∈ s, p) < 4 ^ (8 * s.card) := by
  refine ⟨counterPrimes, counterPrimes_prime, ?_⟩
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b hab
    dsimp only at hab
    omega
  have hcard : counterPrimes.card = (scanOdd 0 14).1 := by
    rw [counterPrimes, Finset.card_image_of_injective _ hinj]
    exact (scanOdd_spec 0 14).1.symm
  have hsum : ∑ p ∈ counterPrimes, bitBound2 p = (scanOdd 0 14).2 := by
    rw [counterPrimes, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact (scanOdd_spec 0 14).2.symm
  have hsq : (∏ p ∈ counterPrimes, p) ^ 2 ≤ 2 ^ (scanOdd 0 14).2 := by
    rw [← hsum]
    exact prod_sq_le_two_pow_sum counterPrimes (fun p hp => (counterPrimes_prime p hp).pos)
  rw [hcard]
  exact pow_lt_of_bit_ineq 256 (∏ p ∈ counterPrimes, p) (scanOdd 0 14).1 (scanOdd 0 14).2
    hsq (by simpa only [Nat.reduceMul] using scanOdd_cert)

theorem tamagawa_max4_failure_at_eight :
    ∃ Δ : ℕ, 0 < Δ ∧ ∃ c : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → c p ≤ max 4 (Δ.factorization p)) ∧
      (∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) ∧
      (16 : ℝ) ^ 256 * (Δ : ℝ) ^ ((1 : ℝ) / 8) <
        (∏ᶠ p : Nat.Primes, (c p : ℝ)) := by
  classical
  obtain ⟨s, hs, Hnat⟩ := exists_counterPrimes
  let Δ : ℕ := ∏ p ∈ s, p
  let c : ℕ → ℕ := fun p => if p ∈ s then 4 else 1
  have hΔ : 0 < Δ := Finset.prod_pos (fun p hp => (hs p hp).pos)
  have hfac : Δ.factorization = ∑ p ∈ s, Finsupp.single p 1 := by
    rw [Nat.factorization_prod (fun p hp => (hs p hp).ne_zero)]
    apply Finset.sum_congr rfl
    intro p hp
    exact (hs p hp).factorization
  have hfacp (p : ℕ) : Δ.factorization p = if p ∈ s then 1 else 0 := by
    simp [hfac, Finsupp.single_apply, eq_comm]
  refine ⟨Δ, hΔ, c, ?_, ?_, ?_⟩
  · intro p _hp
    by_cases hp : p ∈ s
    · simp only [c, hp, ↓reduceIte]
      exact le_max_left _ _
    · simp only [c, hp, ↓reduceIte]
      exact le_trans (by omega : 1 ≤ 4) (le_max_left _ _)
  · intro p _hp hz
    by_cases hp : p ∈ s
    · rw [hfacp] at hz
      simp only [hp, ↓reduceIte] at hz
      omega
    · simp [c, hp]
  · rw [prime_finprod_eq s hs c (fun p _hp hn => by simp [c, hn])]
    have hcprod : (∏ p ∈ s, (c p : ℝ)) = (4 : ℝ) ^ s.card := by
      calc
        (∏ p ∈ s, (c p : ℝ)) = ∏ _p ∈ s, (4 : ℝ) := by
          apply Finset.prod_congr rfl
          intro p hp
          simp [c, hp]
        _ = _ := Finset.prod_const _
    rw [hcprod]
    have HD : ((Δ : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = (Δ : ℝ) := by
      simpa only [one_div, Nat.cast_ofNat] using
        (Real.rpow_inv_natCast_pow (Nat.cast_nonneg Δ) (show (8 : ℕ) ≠ 0 by omega))
    have Hr : ((16 : ℝ) ^ 256 * (Δ : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 <
        ((4 : ℝ) ^ s.card) ^ 8 := by
      rw [mul_pow, HD, ← pow_mul, ← pow_mul]
      have Hcast : (16 : ℝ) ^ (8 * 256) * (Δ : ℝ) < (4 : ℝ) ^ (8 * s.card) := by
        exact_mod_cast Hnat
      simpa only [Nat.mul_comm] using Hcast
    by_contra h
    have hle : (4 : ℝ) ^ s.card ≤ (16 : ℝ) ^ 256 * (Δ : ℝ) ^ ((1 : ℝ) / 8) :=
      le_of_not_gt h
    have hle' : ((4 : ℝ) ^ s.card) ^ 8 ≤
        ((16 : ℝ) ^ 256 * (Δ : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 := by
      gcongr
    linarith

/-! ## Wild bounds and sharpness witnesses -/

def invariantGcd (W : WeierstrassCurve ℤ) : ℕ :=
  Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)

private theorem two_dvd_a1_of_two_dvd_c4 (W : WeierstrassCurve ℤ)
    (h : (2 : ℤ) ∣ W.c₄) : (2 : ℤ) ∣ W.a₁ := by
  apply Int.prime_two.dvd_of_dvd_pow (n := 4)
  obtain ⟨v, hv⟩ := h
  refine ⟨v - 4 * W.a₁ ^ 2 * W.a₂ - 8 * W.a₂ ^ 2 +
    24 * W.a₄ + 12 * W.a₁ * W.a₃, ?_⟩
  dsimp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hv
  linear_combination hv

theorem c4_two_adic_gap (W : WeierstrassCurve ℤ) :
    ¬ ((2 : ℤ) ∣ W.c₄ ∧ ¬ (16 : ℤ) ∣ W.c₄) := by
  rintro ⟨h2, h16⟩
  obtain ⟨d, hd⟩ := two_dvd_a1_of_two_dvd_c4 W h2
  apply h16
  refine ⟨(d ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + d * W.a₃), ?_⟩
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hd]
  ring

private theorem three_dvd_b2_of_three_dvd_c4 (W : WeierstrassCurve ℤ)
    (h : (3 : ℤ) ∣ W.c₄) : (3 : ℤ) ∣ W.b₂ := by
  apply Int.prime_three.dvd_of_dvd_pow (n := 2)
  obtain ⟨v, hv⟩ := h
  refine ⟨v + 8 * W.b₄, ?_⟩
  dsimp [WeierstrassCurve.c₄] at hv
  linear_combination hv

theorem c4_c6_three_adic_implication (W : WeierstrassCurve ℤ) :
    (3 : ℤ) ∣ W.c₄ → (27 : ℤ) ∣ W.c₆ := by
  intro h
  obtain ⟨b, hb⟩ := three_dvd_b2_of_three_dvd_c4 W h
  refine ⟨-b ^ 3 + 4 * b * W.b₄ - 8 * W.b₆, ?_⟩
  simp only [WeierstrassCurve.c₆, hb]
  ring

private theorem two_reducing_model (W : WeierstrassCurve ℤ)
    (h4 : (256 : ℤ) ∣ W.c₄) (h6 : (2048 : ℤ) ∣ W.c₆) :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ ∧ W.Δ = 4096 * W'.Δ := by
  obtain ⟨D, hD⟩ := h4
  obtain ⟨E, hE⟩ := h6
  have h2 : (2 : ℤ) ∣ W.c₄ := ⟨128 * D, by omega⟩
  obtain ⟨d, hd⟩ := two_dvd_a1_of_two_dvd_c4 W h2
  let A₂ : ℤ := W.a₂ + d ^ 2
  have h27 : (2 : ℤ) ∣ 27 * W.a₃ ^ 2 := by
    refine ⟨-4 * A₂ ^ 3 + 18 * A₂ * (W.a₄ + d * W.a₃) -
      54 * W.a₆ - 128 * E, ?_⟩
    apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
    dsimp [A₂]
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, hd] at hE
    linear_combination -hE
  have h3sq : (2 : ℤ) ∣ W.a₃ ^ 2 :=
    Int.dvd_of_dvd_mul_right_of_gcd_one h27 (by norm_num)
  obtain ⟨e, he⟩ := Int.prime_two.dvd_of_dvd_pow h3sq
  let A₄ : ℤ := W.a₄ + 2 * d * e
  let A₆ : ℤ := W.a₆ + e ^ 2
  have hI4 : A₂ ^ 2 - 3 * A₄ = 16 * D := by
    apply mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by norm_num)
    dsimp [A₂, A₄]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, hd, he] at hD
    linear_combination hD
  have hI6 : 2 * A₂ ^ 3 - 9 * A₂ * A₄ + 27 * A₆ = -64 * E := by
    apply mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by norm_num)
    dsimp [A₂, A₄, A₆]
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, hd, he] at hE
    linear_combination -hE
  have hN4 : (16 : ℤ) ∣ A₄ + 5 * A₂ ^ 2 := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := 3)
    · refine ⟨A₂ ^ 2 - D, ?_⟩
      linear_combination -hI4
    · norm_num
  have hN6 : (64 : ℤ) ∣ A₆ + A₂ * A₄ + 2 * A₂ ^ 3 := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := 27)
    · refine ⟨A₂ ^ 3 - 3 * A₂ * D - E, ?_⟩
      linear_combination hI6 - 12 * A₂ * hI4
    · norm_num
  obtain ⟨f, hf⟩ := hN4
  obtain ⟨g, hg⟩ := hN6
  let W' : WeierstrassCurve ℤ := ⟨0, A₂, 0, f, g⟩
  let C : WeierstrassCurve.VariableChange ℚ :=
    ⟨Units.mk0 2 (by norm_num), A₂, -d, -e - A₂ * d⟩
  have hfq : (A₄ : ℚ) + 5 * (A₂ : ℚ) ^ 2 = 16 * (f : ℚ) := by
    exact_mod_cast hf
  have hgq : (A₆ : ℚ) + (A₂ : ℚ) * (A₄ : ℚ) + 2 * (A₂ : ℚ) ^ 3 =
      64 * (g : ℚ) := by
    exact_mod_cast hg
  have hmodel : W'.baseChange ℚ = C • W.baseChange ℚ := by
    ext <;> norm_num [W', C, WeierstrassCurve.variableChange_def,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, hd, he]
    all_goals
      dsimp [A₂, A₄, A₆] at hfq hgq ⊢
      push_cast at hfq hgq ⊢
      nlinarith only [hfq, hgq]
  refine ⟨C, W', hmodel, ?_⟩
  have hdisc := congrArg WeierstrassCurve.Δ hmodel
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    WeierstrassCurve.variableChange_Δ] at hdisc
  norm_num [C] at hdisc
  have hdisc' : (W.Δ : ℚ) = 4096 * (W'.Δ : ℚ) := by
    linarith
  exact_mod_cast hdisc'

private theorem three_reducing_model (W : WeierstrassCurve ℤ)
    (h4 : (729 : ℤ) ∣ W.c₄) (h6 : (19683 : ℤ) ∣ W.c₆) :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ ∧ W.Δ = 531441 * W'.Δ := by
  obtain ⟨D, hD⟩ := h4
  obtain ⟨E, hE⟩ := h6
  have h3 : (3 : ℤ) ∣ W.c₄ := ⟨243 * D, by omega⟩
  obtain ⟨b, hb⟩ := three_dvd_b2_of_three_dvd_c4 W h3
  have hC4 : 9 * b ^ 2 - 24 * W.b₄ = 729 * D := by
    calc
      9 * b ^ 2 - 24 * W.b₄ = W.c₄ := by
        rw [WeierstrassCurve.c₄, hb]
        ring
      _ = 729 * D := hD
  have hC6 : -27 * b ^ 3 + 108 * b * W.b₄ - 216 * W.b₆ = 19683 * E := by
    calc
      -27 * b ^ 3 + 108 * b * W.b₄ - 216 * W.b₆ = W.c₆ := by
        rw [WeierstrassCurve.c₆, hb]
        ring
      _ = 19683 * E := hE
  let N₄ : ℤ := W.a₄ - 40 * W.a₁ * W.a₃ + 15 * b ^ 2
  let N₆ : ℤ := W.a₆ + b * (2 * W.a₄ + W.a₁ * W.a₃) +
    11 * b ^ 3 - 182 * W.a₃ ^ 2
  have hI4 : 16 * N₄ = 81 * (3 * b ^ 2 - 3 * D - 8 * W.a₁ * W.a₃) := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    dsimp [N₄, WeierstrassCurve.b₄] at *
    linear_combination -hC4
  have hI6 : 64 * N₆ =
      729 * (b ^ 3 - 3 * b * D - 16 * W.a₃ ^ 2 - 2 * E) := by
    apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
    dsimp [N₆, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at *
    linear_combination -2 * hC6 - 81 * b * hC4
  have hN4 : (81 : ℤ) ∣ N₄ :=
    Int.dvd_of_dvd_mul_right_of_gcd_one ⟨_, hI4⟩ (by norm_num)
  have hN6 : (729 : ℤ) ∣ N₆ :=
    Int.dvd_of_dvd_mul_right_of_gcd_one ⟨_, hI6⟩ (by norm_num)
  obtain ⟨f, hf⟩ := hN4
  obtain ⟨g, hg⟩ := hN6
  let W' : WeierstrassCurve ℤ := ⟨W.a₁, W.a₂, W.a₃, f, g⟩
  let C : WeierstrassCurve.VariableChange ℚ :=
    ⟨Units.mk0 3 (by norm_num), 2 * b, W.a₁, 13 * W.a₃ - b * W.a₁⟩
  have hbq : (W.a₁ : ℚ) ^ 2 + 4 * (W.a₂ : ℚ) = 3 * (b : ℚ) := by
    exact_mod_cast (show W.a₁ ^ 2 + 4 * W.a₂ = 3 * b from hb)
  dsimp [N₄] at hf
  dsimp [N₆] at hg
  have hfq : (W.a₄ : ℚ) - 40 * (W.a₁ : ℚ) * (W.a₃ : ℚ) + 15 * (b : ℚ) ^ 2 =
      81 * (f : ℚ) := by
    exact_mod_cast hf
  have hgq : (W.a₆ : ℚ) + (b : ℚ) * (2 * (W.a₄ : ℚ) + (W.a₁ : ℚ) * (W.a₃ : ℚ)) +
      11 * (b : ℚ) ^ 3 - 182 * (W.a₃ : ℚ) ^ 2 = 729 * (g : ℚ) := by
    exact_mod_cast hg
  have hbbq := congrArg (fun x : ℚ => (b : ℚ) * x) hbq
  have hbbbq := congrArg (fun x : ℚ => (b : ℚ) ^ 2 * x) hbq
  have hmodel : W'.baseChange ℚ = C • W.baseChange ℚ := by
    ext <;> norm_num [W', C, WeierstrassCurve.variableChange_def,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]
    all_goals nlinarith only [hbq, hbbq, hbbbq, hfq, hgq]
  refine ⟨C, W', hmodel, ?_⟩
  have hdisc := congrArg WeierstrassCurve.Δ hmodel
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    WeierstrassCurve.variableChange_Δ] at hdisc
  norm_num [C] at hdisc
  have hdisc' : (W.Δ : ℚ) = 531441 * (W'.Δ : ℚ) := by linarith
  exact_mod_cast hdisc'

private theorem prime_pow_dvd_of_power_dvd (p n m r : ℕ) (a : ℤ)
    (hp : p.Prime) (ha : a ≠ 0) (_hn : n ≤ m * r)
    (hm : ∀ v : ℕ, n ≤ m * v → r ≤ v)
    (h : p ^ n ∣ a.natAbs ^ m) : (p ^ r : ℕ) ∣ a.natAbs := by
  have ha0 : a.natAbs ≠ 0 := by simpa using ha
  have hv := (hp.pow_dvd_iff_le_factorization (pow_ne_zero m ha0)).mp h
  have hv' : n ≤ m * a.natAbs.factorization p := by
    simpa [Nat.factorization_pow] using hv
  exact (hp.pow_dvd_iff_le_factorization ha0).mpr (hm _ hv')

theorem globallyMinimal_two_adic_gcd_bound
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W)
    (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    ¬ (2 ^ 22 ∣ invariantGcd W) := by
  intro h
  have hg : 2 ^ 22 ∣ W.c₄.natAbs ^ 3 ∧ 2 ^ 22 ∣ W.c₆.natAbs ^ 2 :=
    Nat.dvd_gcd_iff.mp h
  have h4n := prime_pow_dvd_of_power_dvd 2 22 3 8 W.c₄ Nat.prime_two hc4
    (by norm_num) (by omega) hg.1
  have h6n := prime_pow_dvd_of_power_dvd 2 22 2 11 W.c₆ Nat.prime_two hc6
    (by norm_num) (by omega) hg.2
  have h4 : (256 : ℤ) ∣ W.c₄ := by
    apply Int.natCast_dvd.mpr
    norm_num at h4n ⊢
    exact h4n
  have h6 : (2048 : ℤ) ∣ W.c₆ := by
    apply Int.natCast_dvd.mpr
    norm_num at h6n ⊢
    exact h6n
  obtain ⟨C, W', hmodel, hdisc⟩ := two_reducing_model W h4 h6
  have hmin' := hmin C W' hmodel
  have hne : W'.Δ ≠ 0 := by
    intro hzero
    simp [hzero] at hdisc
    exact hΔ hdisc
  have hpos : 0 < |W'.Δ| := abs_pos.mpr hne
  have habs : |W.Δ| = 4096 * |W'.Δ| := by rw [hdisc, abs_mul]; norm_num
  omega

theorem globallyMinimal_three_adic_gcd_bound
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W)
    (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    ¬ (3 ^ 17 ∣ invariantGcd W) := by
  intro h
  have hg : 3 ^ 17 ∣ W.c₄.natAbs ^ 3 ∧ 3 ^ 17 ∣ W.c₆.natAbs ^ 2 :=
    Nat.dvd_gcd_iff.mp h
  have h4n := prime_pow_dvd_of_power_dvd 3 17 3 6 W.c₄ Nat.prime_three hc4
    (by norm_num) (by omega) hg.1
  have h6n := prime_pow_dvd_of_power_dvd 3 17 2 9 W.c₆ Nat.prime_three hc6
    (by norm_num) (by omega) hg.2
  have h4 : (729 : ℤ) ∣ W.c₄ := by
    apply Int.natCast_dvd.mpr
    norm_num at h4n ⊢
    exact h4n
  have h6 : (19683 : ℤ) ∣ W.c₆ := by
    apply Int.natCast_dvd.mpr
    norm_num at h6n ⊢
    exact h6n
  obtain ⟨C, W', hmodel, hdisc⟩ := three_reducing_model W h4 h6
  have hmin' := hmin C W' hmodel
  have hne : W'.Δ ≠ 0 := by
    intro hzero
    simp [hzero] at hdisc
    exact hΔ hdisc
  have hpos : 0 < |W'.Δ| := abs_pos.mpr hne
  have habs : |W.Δ| = 531441 * |W'.Δ| := by rw [hdisc, abs_mul]; norm_num
  omega

def W₂ : WeierstrassCurve ℤ := ⟨0, 0, 0, 8, 64⟩
def W₃ : WeierstrassCurve ℤ := ⟨0, 0, 0, 729, 243⟩

theorem W₂_invariants : W₂.c₄ = -384 ∧ W₂.c₆ = -55296 ∧ W₂.Δ = -1802240 := by
  decide

theorem W₃_invariants : W₃.c₄ = -34992 ∧ W₃.c₆ = -209952 ∧ W₃.Δ = -24820420464 := by
  decide

theorem W₂_disc_ne_zero : W₂.Δ ≠ 0 := by decide
theorem W₃_disc_ne_zero : W₃.Δ ≠ 0 := by decide

theorem W₂_gcd_exact : 2 ^ 21 ∣ invariantGcd W₂ ∧ ¬ (2 ^ 22 ∣ invariantGcd W₂) := by
  decide

theorem W₃_gcd_exact : 3 ^ 16 ∣ invariantGcd W₃ ∧ ¬ (3 ^ 17 ∣ invariantGcd W₃) := by
  decide

private theorem scale_den_power_dvd (v : ℚ) (a b : ℤ) (n : ℕ)
    (ha : a ≠ 0) (h : (b : ℚ) = v ^ n * (a : ℚ)) : v.den ^ n ∣ a.natAbs := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hq : v ^ n = (b : ℚ) / (a : ℚ) := (eq_div_iff haq).mpr h.symm
  have hd : (((v ^ n).den : ℕ) : ℤ) ∣ a := by
    rw [hq, ← Rat.divInt_eq_div]
    exact Rat.den_dvd b a
  have hdn := Int.natCast_dvd.mp hd
  simpa only [Rat.den_pow] using hdn

private theorem abs_scale_lt_one (v : ℚ) (a b : ℤ) (ha : a ≠ 0)
    (h : (b : ℚ) = v ^ 12 * (a : ℚ)) (hlt : |b| < |a|) : |v| < 1 := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hapos : 0 < |(a : ℚ)| := abs_pos.mpr haq
  have hltq : |(b : ℚ)| < |(a : ℚ)| := by exact_mod_cast hlt
  rw [h, abs_mul, abs_pow] at hltq
  by_contra hn
  have hv : (1 : ℚ) ≤ |v| := by linarith
  have hp : (1 : ℚ) ^ 12 ≤ |v| ^ 12 := by gcongr
  norm_num at hp
  nlinarith

private theorem num_bounds_of_abs_lt_one (v : ℚ) (hv : |v| < 1) :
    -(v.den : ℤ) < v.num ∧ v.num < (v.den : ℤ) := by
  have hdq : (0 : ℚ) < v.den := by exact_mod_cast v.den_pos
  have hnum : |(v.num : ℚ)| = |v| * (v.den : ℚ) := by
    rw [← Rat.mul_den_eq_num v, abs_mul, abs_of_pos hdq]
  have hltq : |(v.num : ℚ)| < (v.den : ℚ) := by
    rw [hnum]
    nlinarith
  have hlti : |v.num| < (v.den : ℤ) := by exact_mod_cast hltq
  exact abs_lt.mp hlti

private theorem num_ne_zero_of_ne_zero (v : ℚ) (hv : v ≠ 0) : v.num ≠ 0 := by
  intro hn
  apply hv
  rw [← Rat.num_div_den v, hn]
  simp

private theorem two_scale_cases (v : ℚ) (hv : v ≠ 0) (hlt : |v| < 1)
    (hdvd : v.den ^ 6 ∣ 55296) : v = (1 / 2 : ℚ) ∨ v = -(1 / 2 : ℚ) := by
  have hdpos := v.den_pos
  have hdpow : v.den ^ 6 ≤ 55296 := Nat.le_of_dvd (by norm_num) hdvd
  have hdle : v.den ≤ 6 := by
    by_contra hn
    have hh : (7 : ℕ) ≤ v.den := by omega
    have hp : (7 : ℕ) ^ 6 ≤ v.den ^ 6 := by gcongr
    norm_num at hp
    omega
  have hdcases : v.den = 1 ∨ v.den = 2 := by
    interval_cases hd : v.den <;> (try norm_num at hdvd) <;> omega
  have hn := num_bounds_of_abs_lt_one v hlt
  have hn0 := num_ne_zero_of_ne_zero v hv
  rcases hdcases with hd | hd
  · simp only [hd] at hn
    norm_num at hn
    omega
  · simp only [hd] at hn
    norm_num at hn
    have hncases : v.num = 1 ∨ v.num = -1 := by omega
    rcases hncases with hnum | hnum
    · left
      rw [← Rat.num_div_den v, hnum, hd]
      norm_num
    · right
      rw [← Rat.num_div_den v, hnum, hd]
      norm_num

private theorem three_scale_cases (v : ℚ) (hv : v ≠ 0) (hlt : |v| < 1)
    (hdvd : v.den ^ 6 ∣ 209952) :
    v = (1 / 3 : ℚ) ∨ v = -(1 / 3 : ℚ) ∨
      v = (2 / 3 : ℚ) ∨ v = -(2 / 3 : ℚ) := by
  have hdpos := v.den_pos
  have hdpow : v.den ^ 6 ≤ 209952 := Nat.le_of_dvd (by norm_num) hdvd
  have hdle : v.den ≤ 7 := by
    by_contra hn
    have hh : (8 : ℕ) ≤ v.den := by omega
    have hp : (8 : ℕ) ^ 6 ≤ v.den ^ 6 := by gcongr
    norm_num at hp
    omega
  have hdcases : v.den = 1 ∨ v.den = 3 := by
    interval_cases hd : v.den <;> (try norm_num at hdvd) <;> omega
  have hn := num_bounds_of_abs_lt_one v hlt
  have hn0 := num_ne_zero_of_ne_zero v hv
  rcases hdcases with hd | hd
  · simp only [hd] at hn
    norm_num at hn
    omega
  · simp only [hd] at hn
    norm_num at hn
    have hncases : v.num = 1 ∨ v.num = -1 ∨ v.num = 2 ∨ v.num = -2 := by omega
    rcases hncases with hnum | hnum | hnum | hnum
    · left
      rw [← Rat.num_div_den v, hnum, hd]
      norm_num
    · right; left
      rw [← Rat.num_div_den v, hnum, hd]
      norm_num
    · right; right; left
      rw [← Rat.num_div_den v, hnum, hd]
      norm_num
    · right; right; right
      rw [← Rat.num_div_den v, hnum, hd]
      norm_num

theorem W₂_globallyMinimal : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W₂ := by
  intro C W' hmodel
  by_contra hn
  have hsmall : |W'.Δ| < |W₂.Δ| := lt_of_not_ge hn
  let v : ℚ := ↑(C.u⁻¹)
  have hv : v ≠ 0 := Units.ne_zero (C.u⁻¹)
  have hc4 := congrArg WeierstrassCurve.c₄ hmodel
  have hc6 := congrArg WeierstrassCurve.c₆ hmodel
  have hdisc := congrArg WeierstrassCurve.Δ hmodel
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
    WeierstrassCurve.variableChange_c₄] at hc4
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆,
    WeierstrassCurve.variableChange_c₆] at hc6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    WeierstrassCurve.variableChange_Δ] at hdisc
  change (W'.c₄ : ℚ) = v ^ 4 * (W₂.c₄ : ℚ) at hc4
  change (W'.c₆ : ℚ) = v ^ 6 * (W₂.c₆ : ℚ) at hc6
  change (W'.Δ : ℚ) = v ^ 12 * (W₂.Δ : ℚ) at hdisc
  have hlt := abs_scale_lt_one v W₂.Δ W'.Δ W₂_disc_ne_zero hdisc hsmall
  have hdvd := scale_den_power_dvd v W₂.c₆ W'.c₆ 6 (by decide) hc6
  norm_num [W₂_invariants.2.1] at hdvd
  rcases two_scale_cases v hv hlt hdvd with hvcase | hvcase
  all_goals
    rw [hvcase, W₂_invariants.1] at hc4
    norm_num at hc4
    have hc4z : W'.c₄ = -24 := by exact_mod_cast hc4
    exact c4_two_adic_gap W' ⟨by rw [hc4z]; norm_num, by rw [hc4z]; norm_num⟩

theorem W₃_globallyMinimal : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W₃ := by
  intro C W' hmodel
  by_contra hn
  have hsmall : |W'.Δ| < |W₃.Δ| := lt_of_not_ge hn
  let v : ℚ := ↑(C.u⁻¹)
  have hv : v ≠ 0 := Units.ne_zero (C.u⁻¹)
  have hc4 := congrArg WeierstrassCurve.c₄ hmodel
  have hc6 := congrArg WeierstrassCurve.c₆ hmodel
  have hdisc := congrArg WeierstrassCurve.Δ hmodel
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
    WeierstrassCurve.variableChange_c₄] at hc4
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆,
    WeierstrassCurve.variableChange_c₆] at hc6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    WeierstrassCurve.variableChange_Δ] at hdisc
  change (W'.c₄ : ℚ) = v ^ 4 * (W₃.c₄ : ℚ) at hc4
  change (W'.c₆ : ℚ) = v ^ 6 * (W₃.c₆ : ℚ) at hc6
  change (W'.Δ : ℚ) = v ^ 12 * (W₃.Δ : ℚ) at hdisc
  have hlt := abs_scale_lt_one v W₃.Δ W'.Δ W₃_disc_ne_zero hdisc hsmall
  have hdvd := scale_den_power_dvd v W₃.c₆ W'.c₆ 6 (by decide) hc6
  norm_num [W₃_invariants.2.1] at hdvd
  rcases three_scale_cases v hv hlt hdvd with hvcase | hvcase | hvcase | hvcase
  all_goals
    rw [hvcase, W₃_invariants.1] at hc4
    rw [hvcase, W₃_invariants.2.1] at hc6
    norm_num at hc4 hc6
    have h3 : (3 : ℤ) ∣ W'.c₄ := by
      first
      | have hz : W'.c₄ = -432 := by exact_mod_cast hc4
        rw [hz]; norm_num
      | have hz : W'.c₄ = -6912 := by exact_mod_cast hc4
        rw [hz]; norm_num
    have h27 := c4_c6_three_adic_implication W' h3
    first
    | have hz : W'.c₆ = -288 := by exact_mod_cast hc6
      rw [hz] at h27
      norm_num at h27
    | have hz : W'.c₆ = -18432 := by exact_mod_cast hc6
      rw [hz] at h27
      norm_num at h27

/-! ## Exceptional-j family -/

def primeModel (p : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (p : ℚ)⟩

theorem primeModel_disc (p : ℕ) : (primeModel p).Δ = -432 * (p : ℚ) ^ 2 := by
  simp only [primeModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem primeModel_disc_ne_zero (p : ℕ) (hp : p.Prime) :
    (primeModel p).Δ ≠ 0 := by
  rw [primeModel_disc]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))

theorem primeModel_c4 (p : ℕ) : (primeModel p).c₄ = 0 := by
  simp [primeModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem primeModel_j (p : ℕ) : jInv (primeModel p) = 0 := by
  simp [jInv, primeModel_c4]

private theorem disc_integralAt {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hW : IntegralAt v W) : DivAt v W.Δ 0 := by
  rcases hW with ⟨h1, h2, h3, h4, h6⟩
  simp only [DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero] at h1 h2 h3 h4 h6 ⊢
  let WI : WeierstrassCurve (v.valuation F).valuationSubring :=
    ⟨⟨W.a₁, h1⟩, ⟨W.a₂, h2⟩, ⟨W.a₃, h3⟩, ⟨W.a₄, h4⟩, ⟨W.a₆, h6⟩⟩
  exact (WI.Δ).property

private theorem minDiscOrd_eq_of_small_order {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hW : IntegralAt v W) (d : ℕ) (hd : d < 12)
    (hval : v.valuation F W.Δ = WithZero.exp (-(d : ℤ))) :
    minDiscOrd v W = d := by
  classical
  let S : Set ℕ := {n | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}
  have hdS : d ∈ S := by
    refine ⟨W, ⟨⟨1, by simp⟩, hW⟩, ?_⟩
    simp only [DivAt, hval, WithZero.exp_le_exp]
    omega
  change sInf S = d
  apply le_antisymm (Nat.sInf_le hdS)
  apply le_csInf ⟨d, hdS⟩
  rintro n ⟨W', ⟨⟨C, rfl⟩, hW'⟩, hn⟩
  let l : ℤ := WithZero.log (v.valuation F (↑C.u⁻¹ : F))
  have hu : v.valuation F (↑C.u⁻¹ : F) = WithZero.exp l :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))).symm
  have hval' : v.valuation F (C • W).Δ = WithZero.exp (12 * l - (d : ℤ)) := by
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hval, hu,
      ← WithZero.exp_nsmul, ← WithZero.exp_add]
    apply congrArg WithZero.exp
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hint := disc_integralAt v (C • W) hW'
  simp only [DivAt, hval', Nat.cast_zero, neg_zero, WithZero.exp_zero,
    WithZero.exp_le_one_iff] at hint
  simp only [DivAt, hval', WithZero.exp_le_exp] at hn
  omega

private theorem condExp_of_c4_zero {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hc4 : W.c₄ = 0) :
    SzpiroConjectureSharp.Corollaries.condExp v W = if minDiscOrd v W = 0 then 0 else 2 := by
  classical
  have hnot : ¬ ∃ W', IsModelAt v W W' ∧
      ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 := by
    rintro ⟨W', ⟨⟨C, rfl⟩, _⟩, _, h4⟩
    apply h4
    simp [DivAt, WeierstrassCurve.variableChange_c₄, hc4]
  simp only [SzpiroConjectureSharp.Corollaries.condExp, hnot, ↓reduceIte]

noncomputable def primePlace (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p

private theorem primePlace_asIdeal (p : Nat.Primes) :
    (primePlace p).asIdeal = Ideal.span {(p.1 : 𝓞 ℚ)} := by
  change (Ideal.span {(p.1 : ℤ)}).map
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
  rw [Ideal.map_span]
  simp

private theorem primePlace_valuation_self (p : Nat.Primes) :
    (primePlace p).valuation ℚ (p.1 : ℚ) = WithZero.exp (-1 : ℤ) := by
  have hc : (p.1 : ℚ) = algebraMap (𝓞 ℚ) ℚ (p.1 : 𝓞 ℚ) := by simp
  rw [hc, HeightOneSpectrum.valuation_of_algebraMap]
  exact (primePlace p).intValuation_singleton
    (by exact_mod_cast p.2.ne_zero) (primePlace_asIdeal p)

private theorem primePlace_valuation_other (p q : Nat.Primes) (hpq : p ≠ q) :
    (primePlace q).valuation ℚ (p.1 : ℚ) = 1 := by
  have hc : (p.1 : ℚ) = algebraMap (𝓞 ℚ) ℚ (p.1 : 𝓞 ℚ) := by simp
  rw [hc, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff, primePlace_asIdeal,
    Ideal.mem_span_singleton]
  intro h
  have hZ : (q.1 : ℤ) ∣ (p.1 : ℤ) := by
    simpa using map_dvd Rat.ringOfIntegersEquiv h
  have hN : q.1 ∣ p.1 := Int.ofNat_dvd.mp hZ
  rcases (Nat.dvd_prime p.2).mp hN with h1 | heq
  · exact q.2.ne_one h1
  · exact hpq (Subtype.ext heq.symm)

private theorem primeModel_integralAt (p : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IntegralAt v (primeModel p) := by
  have hp := v.valuation_le_one (K := ℚ) (p : 𝓞 ℚ)
  simpa [IntegralAt, DivAt, primeModel] using hp

private def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩
private def threePrime : Nat.Primes := ⟨3, Nat.prime_three⟩

private def familyOrder (p q : Nat.Primes) : ℕ :=
  if q = twoPrime then 4 else if q = threePrime then 3 else if q = p then 2 else 0

private theorem primeModel_valuation_disc (p q : Nat.Primes) (hp : 5 ≤ p.1) :
    (primePlace q).valuation ℚ (primeModel p.1).Δ =
      WithZero.exp (-(familyOrder p q : ℤ)) := by
  have hp2 : p ≠ twoPrime := by
    intro h
    have := congrArg Subtype.val h
    simp only [twoPrime] at this
    omega
  have hp3 : p ≠ threePrime := by
    intro h
    have := congrArg Subtype.val h
    simp only [threePrime] at this
    omega
  have h23 : twoPrime ≠ threePrime := by decide
  have heq : (primeModel p.1).Δ =
      -((2 : ℚ) ^ 4 * (3 : ℚ) ^ 3 * (p.1 : ℚ) ^ 2) := by
    rw [primeModel_disc]
    ring
  rw [heq]
  simp only [Valuation.map_neg, map_mul, map_pow]
  by_cases hq2 : q = twoPrime
  · subst q
    rw [show (2 : ℚ) = (twoPrime.1 : ℚ) from rfl,
      show (3 : ℚ) = (threePrime.1 : ℚ) from rfl,
      primePlace_valuation_self, primePlace_valuation_other _ _ h23.symm,
      primePlace_valuation_other _ _ hp2]
    norm_num [familyOrder, ← WithZero.exp_nsmul, nsmul_eq_mul]
  by_cases hq3 : q = threePrime
  · subst q
    rw [show (2 : ℚ) = (twoPrime.1 : ℚ) from rfl,
      show (3 : ℚ) = (threePrime.1 : ℚ) from rfl,
      primePlace_valuation_other _ _ h23, primePlace_valuation_self,
      primePlace_valuation_other _ _ hp3]
    norm_num [familyOrder, h23.symm, ← WithZero.exp_nsmul, nsmul_eq_mul]
  rw [show (2 : ℚ) = (twoPrime.1 : ℚ) from rfl,
    show (3 : ℚ) = (threePrime.1 : ℚ) from rfl,
    primePlace_valuation_other _ _ (Ne.symm hq2),
    primePlace_valuation_other _ _ (Ne.symm hq3)]
  by_cases hqp : q = p
  · subst q
    rw [primePlace_valuation_self]
    norm_num [familyOrder, hp2, hp3, ← WithZero.exp_nsmul, nsmul_eq_mul]
  · rw [primePlace_valuation_other _ _ (Ne.symm hqp)]
    simp [familyOrder, hq2, hq3, hqp]

theorem primeModel_minDiscOrd (p q : Nat.Primes) (hp : 5 ≤ p.1) :
    minDiscOrd (primePlace q) (primeModel p.1) = familyOrder p q := by
  apply minDiscOrd_eq_of_small_order _ _ (primeModel_integralAt _ _)
  · unfold familyOrder
    split_ifs <;> omega
  · exact primeModel_valuation_disc p q hp

theorem primeModel_condExp (p q : Nat.Primes) (hp : 5 ≤ p.1) :
    condExp (primePlace q) (primeModel p.1) =
      if familyOrder p q = 0 then 0 else 2 := by
  rw [condExp_of_c4_zero _ _ (primeModel_c4 _), primeModel_minDiscOrd p q hp]

theorem primeModel_local_bound (p q : Nat.Primes) (hp : 5 ≤ p.1) :
    minDiscOrd (primePlace q) (primeModel p.1) ≤
      6 * SzpiroConjectureSharp.Corollaries.condExp (primePlace q) (primeModel p.1) := by
  rw [primeModel_minDiscOrd p q hp, primeModel_condExp p q hp]
  unfold familyOrder
  split_ifs at * <;> omega

theorem primeModel_tame_minDiscOrd (p q : Nat.Primes)
    (hp : 5 ≤ p.1) (hq : 5 ≤ q.1) :
    minDiscOrd (primePlace q) (primeModel p.1) = if q = p then 2 else 0 := by
  have hq2 : q ≠ twoPrime := by
    intro h
    have := congrArg Subtype.val h
    simp only [twoPrime] at this
    omega
  have hq3 : q ≠ threePrime := by
    intro h
    have := congrArg Subtype.val h
    simp only [threePrime] at this
    omega
  simp [primeModel_minDiscOrd p q hp, familyOrder, hq2, hq3]

theorem primeModel_bad_tame_bound (p : Nat.Primes) (hp : 5 ≤ p.1) :
    minDiscOrd (primePlace p) (primeModel p.1) = 2 ∧
    minDiscOrd (primePlace p) (primeModel p.1) ≤ 10 ∧
    10 < (12 : ℕ) ∧ 12 = 6 * condExp (primePlace p) (primeModel p.1) := by
  have hd := primeModel_tame_minDiscOrd p p hp hp
  simp only [↓reduceIte] at hd
  rw [condExp_of_c4_zero _ _ (primeModel_c4 _), hd]
  norm_num

theorem primeModel_logMinDisc_le (p : Nat.Primes) (hp : 5 ≤ p.1) :
    logMinDisc (primeModel p.1) ≤ 6 * logTameCond (primeModel p.1) := by
  classical
  let W := primeModel p.1
  let f : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v =>
    (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
  let g : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v =>
    (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
  have hsupp : Function.support f = Function.support g := by
    ext v
    change ((minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≠ 0) ↔
      ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≠ 0)
    rw [condExp_of_c4_zero v W (primeModel_c4 _)]
    by_cases hn : minDiscOrd v W = 0
    · simp [hn]
    · simp [hn]
  have hlocal (v : HeightOneSpectrum (𝓞 ℚ)) : minDiscOrd v W ≤ 6 * condExp v W := by
    obtain ⟨q, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
    exact primeModel_local_bound p q hp
  have hfg (v : HeightOneSpectrum (𝓞 ℚ)) : f v ≤ 6 * g v := by
    have hlog : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      by_cases hz : Ideal.absNorm v.asIdeal = 0
      · simp [hz]
      · apply Real.log_nonneg
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
    have hcast : (minDiscOrd v W : ℝ) ≤ 6 * (condExp v W : ℝ) := by
      exact_mod_cast hlocal v
    dsimp [f, g]
    nlinarith [mul_le_mul_of_nonneg_right hcast hlog]
  change (∑ᶠ v, f v) / (Module.finrank ℚ ℚ : ℝ) ≤
    6 * ((∑ᶠ v, g v) / (Module.finrank ℚ ℚ : ℝ))
  simp only [Module.finrank_self, Nat.cast_one, div_one]
  by_cases hg : Function.HasFiniteSupport g
  · have hf : Function.HasFiniteSupport f := by
      change (Function.support f).Finite
      rw [hsupp]
      exact hg
    have h6g : Function.HasFiniteSupport (fun v => (6 : ℝ) * g v) := by
      apply hg.subset
      intro v hv
      change 6 * g v ≠ 0 at hv
      change g v ≠ 0
      exact (mul_ne_zero_iff.mp hv).2
    rw [mul_finsum]
    exact finsum_le_finsum hf h6g hfg
  · have hf : ¬ Function.HasFiniteSupport f := by
      intro hf
      apply hg
      change (Function.support g).Finite
      rw [← hsupp]
      exact hf
    rw [finsum_of_not_hasFiniteSupport hf, finsum_of_not_hasFiniteSupport hg]
    norm_num

#print axioms integrable_inv_norm_twoCubic
#print axioms curveArea_pos_of_disc_ne_zero
#print axioms faltingsHeightInt_le_elementary_unconditional
#print axioms overRationals_conj1_implies_conj2
#print axioms cusp_nonintegrable
#print axioms tamagawa_divisor_bound
#print axioms tamagawa_divisor_bound_of_B
#print axioms tamagawa_max4_bound_k1
#print axioms tamagawa_max4_bound_k2
#print axioms tamagawa_max4_failure_at_eight
#print axioms c4_two_adic_gap
#print axioms c4_c6_three_adic_implication
#print axioms globallyMinimal_two_adic_gcd_bound
#print axioms globallyMinimal_three_adic_gcd_bound
#print axioms W₂_invariants
#print axioms W₃_invariants
#print axioms W₂_disc_ne_zero
#print axioms W₃_disc_ne_zero
#print axioms W₂_gcd_exact
#print axioms W₃_gcd_exact
#print axioms W₂_globallyMinimal
#print axioms W₃_globallyMinimal
#print axioms primeModel_disc
#print axioms primeModel_disc_ne_zero
#print axioms primeModel_c4
#print axioms primeModel_j
#print axioms primeModel_minDiscOrd
#print axioms primeModel_condExp
#print axioms primeModel_local_bound
#print axioms primeModel_tame_minDiscOrd
#print axioms primeModel_bad_tame_bound
#print axioms primeModel_logMinDisc_le
