import Frozen

private def endpointSingle : Prop :=
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Places K]
      (c : Calendar K) (t : ℝ) (n : ℕ) (_ht : Allowed c.T t n) (g : Gal(K/ℚ)),
      let L := c.plan (fun _ => n) (fun _ => g)
      let U := insert (0 : ℝ) ({t} : Finset ℝ)
      dg K * pSum K (cut K) (L.test U) (L.test U) ≤
        (∑ u ∈ U, (L u).pole (L.rate U)) +
        (c.C + 22) * (1 + ∑ u ∈ ({t} : Finset ℝ), u * amplitude u n ^ 2)

private lemma endpointOne : Frozen.Accounting → endpointSingle :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro a K _ _ _ _ c t n ht g
  have late : ∀ u ∈ ({t} : Finset ℝ), Allowed c.T u n := by simpa using ht
  have sep : Calendar.Separate ({t} : Finset ℝ) := by simp [Calendar.Separate]
  have h := (a K c).1 {t} (fun _ => n) (fun _ => g) late sep
  have e := (a K c).2 {t} (fun _ => n) (fun _ => g) late sep
  dsimp only at e ⊢
  rw [e] at h
  exact sub_le_iff_le_add'.mp h

private lemma endpointEstimate :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Places K],
      ∃ R : ℝ, 0 < R ∧
        ∀ f : Gal(K/ℚ) → ℝ → ℝ, BVTest f → ∀ E, 0 ≤ E →
          dg K * pSum K (cut K) f f ≤ dg K * (mass f (1/2) * mass f (-1/2)) + E →
          -R * l2Sq f - E ≤ weil K f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro K _ _ _ _
  obtain ⟨C, hC, y⟩ := yTerm_lower
  refine ⟨C + ∑' j : ↥((cut K)ᶜ), primeWeight j, add_pos_of_pos_of_nonneg hC
    (tsum_nonneg fun j => (primeWeight_pos _).le), fun f hf E nn le => ?_⟩
  have p : pSum K (cut K) f f ≤ mass f (1/2) * mass f (-1/2) + E := by
    apply (mul_le_mul_iff_right₀ (dg_pos (K := K))).mp
    rw [mul_add]
    exact le.trans (add_le_add le_rfl (le_mul_of_one_le_left nn one_le_dg))
  rw [hf.weil_eq]
  linarith only [p, y K f hf, hf.pTerm_le_pSum_add (tail K)]

private lemma endpointNarrow (one : endpointSingle) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Places K] (c : Calendar K),
      ∃ C : ℝ, 0 < C ∧ ∀ t n, Allowed c.T t n → ∀ g : Gal(K/ℚ),
        -C * (1 + t * amplitude t n ^ 2) ≤
          weil K (unitBand 0 0 1 + amplitude t n • unitBand 0 t g) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro K _ _ _ _ c
  obtain ⟨R, hR, u⟩ := endpointEstimate K
  have cp := c.pos
  refine ⟨2*R+(c.C+28), by positivity, ?_⟩
  intro t n ht g
  have sep : (Window.anchor.slot (1 : Gal(K/ℚ))).band.b ≤ ((c.w t n).slot g).band.a :=
    Window.sep _ _ (by simpa [Window.anchor, (c.valid ht).1] using (c.T3.trans ht.1))
  have sepN : (Window.anchor.slot (1 : Gal(K/ℚ))).band.b ≤ ((c.w t n).narrow.slot g).band.a :=
    Window.sep _ _ (by simpa [Window.narrow, Window.anchor, (c.valid ht).1] using (c.T3.trans ht.1))
  have pair :
      dg K * pSum K (cut K) (Window.anchor.slot (1 : Gal(K/ℚ))).test ((c.w t n).slot g).test ≤
        (((c.w t n).slot g).μ * (Window.anchor.slot (1 : Gal(K/ℚ))).ell + (Window.anchor.slot (1 : Gal(K/ℚ))).μ * ((c.w t n).slot g).ell) / dg K + (c.C+22)*(1 + t * amplitude t n ^ 2) := by
    let m (_ : ℝ) := n
    have late : ∀ x ∈ ({t} : Finset ℝ), Allowed c.T x (m x) := by simpa using ht
    have h := one K c t n ht g
    dsimp only at h
    rw [Plan.test_insert _ (c.notin late), Plan.test_singleton, Plan.rate,
      Finset.sum_insert (c.notin late), Finset.sum_insert (c.notin late),
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      c.plan_zero, c.plan_later _ (late t (by simp))] at h
    rw [Slot.prime_two sep, Slot.pole, Slot.pole] at h
    linear_combination h
  have surplus :
      (((c.w t n).slot g).μ * (Window.anchor.slot (1 : Gal(K/ℚ))).ell + (Window.anchor.slot (1 : Gal(K/ℚ))).μ * ((c.w t n).slot g).ell) / dg K ≤
        (((c.w t n).narrow.slot g).μ * (Window.anchor.slot (1 : Gal(K/ℚ))).ell + (Window.anchor.slot (1 : Gal(K/ℚ))).μ * ((c.w t n).narrow.slot g).ell) / dg K + 6 := by
    rw [add_comm _ (6 : ℝ), ← sub_le_iff_le_add, ← sub_div]
    apply (div_le_iff₀ dg_pos).mpr
    have a1 : (Window.anchor.slot (1 : Gal(K/ℚ))).ell ≤ 1 := by
      simpa [Window.anchor] using Window.ell Window.anchor (1 : Gal(K/ℚ))
    have a0 := (Window.anchor.slot (1 : Gal(K/ℚ))).ell_pos
    have nn := (c.w t n).small.1
    have h : (c.w t n).m * (c.w t n).θ ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_left ((c.w t n).tiny.le.trans (Real.exp_le_exp.mpr
        (show -5 * (c.w t n).t ≤ -(c.w t n).t / 2 by linarith only [(c.w t n).nn]))) (c.w t n).mpos.le)
        (c.w t n).amp_le
    have hm := mul_le_mul ((c.w t n).narrow_μ g) a1 a0.le (by positivity)
    rw [Window.anchor_μ]
    linarith only [h, hm, (c.w t n).narrow_ell g, one_le_dg (K := K)]
  have prime :
      dg K * pSum K (cut K) (Window.anchor.slot (1 : Gal(K/ℚ))).test ((c.w t n).narrow.slot g).test ≤
        (((c.w t n).narrow.slot g).μ * (Window.anchor.slot (1 : Gal(K/ℚ))).ell + (Window.anchor.slot (1 : Gal(K/ℚ))).μ * ((c.w t n).narrow.slot g).ell) / dg K + (c.C+28) * (1 + t * amplitude t n ^ 2) := by
    have le : pSum K (cut K) (Window.anchor.slot (1 : Gal(K/ℚ))).test ((c.w t n).narrow.slot g).test ≤ pSum K (cut K) (Window.anchor.slot (1 : Gal(K/ℚ))).test ((c.w t n).slot g).test := by
      have add := (Window.anchor.slot (1 : Gal(K/ℚ))).bv.pSum_add_right (((c.w t n).slot g).bv.sub ((c.w t n).narrow.slot g).bv) ((c.w t n).narrow.slot g).bv (cut K)
      rw [sub_add_cancel] at add
      rw [add]
      exact le_add_of_nonneg_left (pSum_nonneg (Window.anchor.slot (1 : Gal(K/ℚ))).nonneg
        (sub_nonneg.mpr ((c.w t n).narrow_test g)) _)
    refine ((mul_le_mul_of_nonneg_left le dg_pos.le).trans pair).trans ?_
    linarith only [surplus,
      mul_nonneg (c.Tpos.trans_le ht.1).le (sq_nonneg (amplitude t n))]
  have bound :
      let f := (Window.anchor.slot (1 : Gal(K/ℚ))).test + ((c.w t n).narrow.slot g).test
      dg K * pSum K (cut K) f f ≤ dg K * (mass f (1/2) * mass f (-1/2)) + (c.C+28) * (1 + t * amplitude t n ^ 2) := by
    dsimp only
    rw [Slot.prime_two sepN]
    refine prime.trans (add_le_add ?_ le_rfl)
    rw [(Window.anchor.slot (1 : Gal(K/ℚ))).bv.mass_add ((c.w t n).narrow.slot g).bv, (Window.anchor.slot (1 : Gal(K/ℚ))).bv.mass_add ((c.w t n).narrow.slot g).bv,
      Slot.mass_plus, Slot.mass_plus, Slot.mass_minus, Slot.mass_minus]
    have := dg_pos (K := K)
    field_simp
    linear_combination mul_nonneg ((c.w t n).narrow.slot g).ell_pos.le ((c.w t n).narrow.slot g).μ_pos.le +
      mul_nonneg (Window.anchor.slot (1 : Gal(K/ℚ))).ell_pos.le (Window.anchor.slot (1 : Gal(K/ℚ))).μ_pos.le
  have l2 : l2Sq ((Window.anchor.slot (1 : Gal(K/ℚ))).test + ((c.w t n).narrow.slot g).test) ≤ 2 * (1 + t * amplitude t n ^ 2) := by
    rw [Slot.l2_two sepN, Slot.l2, Slot.l2, mul_add, ← c.cost ht]
    apply add_le_add
    · have h := Window.anchor.l2 (1 : Gal(K/ℚ))
      rw [Window.anchor_cost] at h
      exact h
    exact (c.w t n).narrow.l2 g
  have eq : (Window.anchor.slot (1 : Gal(K/ℚ))).test + ((c.w t n).narrow.slot g).test = unitBand 0 0 1 + amplitude t n • unitBand 0 t g := by
    rw [Window.test, Window.test, Window.anchor_amp, one_smul, Window.narrow_amp,
      c.amp ht]
    simp [Window.anchor, Window.narrow, (c.valid ht).1]
  rw [← eq]
  have tp := c.Tpos.trans_le ht.1
  have nn : 0 ≤ (c.C + 28) * (1 + t * amplitude t n ^ 2) := by positivity
  linear_combination (u _ ((Window.anchor.slot (1 : Gal(K/ℚ))).bv.add ((c.w t n).narrow.slot g).bv) _ nn bound) +
    (mul_le_mul_of_nonneg_left l2 hR.le)

private lemma endpointPower {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, x ≤ 2^k ∧ (2:ℝ)^k < 2*x := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near hx (show (1:ℝ)<2 by norm_num)
  rcases lo.eq_or_lt with eq|lt
  · exact ⟨k, eq.ge, by linarith⟩
  exact ⟨k+1, hi.le, by rw [pow_succ']; linarith⟩

private lemma endpointDyadic (T : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
      Filter Set in
    ∀ᶠ t in atTop, ∀ r ∈ Icc 1 t,
    ∃ n : ℕ, Allowed T t n ∧ 1 ≤ r * amplitude t n ∧ r * amplitude t n < 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
    Filter Set Real in by
  have limit : Tendsto (fun t => exp (t/2) / (t/2)^4) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 4).comp (tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop T, limit.eventually (eventually_ge_atTop 16)]
    with t ht big r hr
  have rp := zero_lt_one.trans_le hr.1
  have tp := rp.trans_le hr.2
  have le : t^3 ≤ exp (t/2) / r := by
    rw [le_div_iff₀ rp]
    rw [le_div_iff₀ (by positivity)] at big
    linear_combination big + mul_le_mul_of_nonneg_left hr.2 (pow_nonneg tp.le 3)
  obtain ⟨k, hi, lo⟩ := endpointPower ((one_le_pow₀ (hr.1.trans hr.2)).trans le)
  let n := 2^k
  have cast : (n : ℝ) = 2^k := by simp [n]
  have amp : r * amplitude t n = 2^k / (exp (t/2) / r) := by
    rw [amplitude, cast, neg_div, Real.exp_neg]
    field_simp
  have up : r * amplitude t n < 2 := by
    rw [amp, div_lt_iff₀ (by positivity)]
    exact lo
  refine ⟨n, ⟨ht, ⟨k, rfl⟩, ?_, ?_⟩, ?_, up⟩
  · rw [cast]; exact le.trans hi
  · exact (le_mul_of_one_le_left (by unfold amplitude; positivity) hr.1).trans up.le
  · rw [amp, le_div_iff₀ (by positivity), one_mul]; exact hi

private lemma endpointBands (one : endpointSingle) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      Filter Set in
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∃ b ∈ Ico (1:ℝ) 2, ∀ g : Gal(K/ℚ),
        -C * (1 + t) ≤ weil K (unitBand 0 0 1 + b • unitBand 0 t g) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
    Filter Set in by
  intro K _ _ _
  obtain ⟨_⟩ := Places.nonempty K
  obtain ⟨c⟩ := Calendar.exists_calendar K
  obtain ⟨C, pos, h⟩ := endpointNarrow one K c
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [endpointDyadic c.T, eventually_ge_atTop 1] with t get ht
  obtain ⟨n, a, lo, hi⟩ := get 1 ⟨le_rfl, ht⟩
  rw [one_mul] at lo hi
  refine ⟨_, ⟨lo, hi⟩, fun g => le_trans ?_ (h t n a g)⟩
  have sq := pow_le_pow_left₀ (zero_le_one.trans lo) hi.le 2
  linarith only [mul_le_mul_of_nonneg_left sq
    (mul_nonneg pos.le (zero_le_one.trans ht)), pos]

private lemma epShift :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ {G : Type} (θ t : ℝ) (g : G),
      unitBand θ t g = fun h x ↦ unitBand θ 0 g h (x - t) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro θ t g
  funext h x
  by_cases hg : h = g
  · simp [hg, unitBand_self]
  · simp [unitBand_eq_zero _ _ hg]

private noncomputable def epMellin (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
  (Nat.card Gal(K/ℚ) : ℂ)⁻¹ ^ 2 * bandMellin 0 s * bandMellin 0 (1 - s)

private lemma epMellinNZ (K : Type) [Field K] [NumberField K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ {s : ℂ} (_hs : InStrip s),
      epMellin K s ≠ 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro hs
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (NeZero.ne _)))
    (bandMellin_ne_zero (by norm_num) hs.2))
    (bandMellin_ne_zero (by norm_num) (inStrip_one_sub.mpr hs).2)

private lemma epMixed (K : Type) [Field K] [NumberField K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (g : Gal(K/ℚ)) (t : ℝ) (r : Irr Gal(K/ℚ)) (s : ℂ),
      weilH r (unitBand 0 t g⁻¹) (unitBand 0 0 1) s =
        epMellin K s * r.char g * Complex.exp ((s - 1/2) * t) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro g t r s
  rw [weilH, fourier_unitBand, fourier_unitBand, inv_inv, inv_one, map_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_smul, Irr.trace_matrix]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, smul_eq_mul,
    ← starRingEnd_apply, map_mul, map_inv₀, map_natCast, ← bandMellin_conj, map_sub,
    map_one, starRingEnd_self_apply, epMellin]
  ring

private noncomputable def epCoeff (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (z : ℂ) : Gal(K/ℚ) → ℂ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
  ∑ r : Irr Gal(K/ℚ), ((signedOrder r (z+1/2) : ℂ) * epMellin K (z+1/2)) • r.char

private lemma epProject (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (r : Irr Gal(K/ℚ)) (z : ℂ),
      r.coeff (epCoeff K z) = signedOrder r (z+1/2) * epMellin K (z+1/2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro r z
  classical
  simp [epCoeff, Irr.coeff_char]

private lemma epSupport (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ {z : ℂ} {g : Gal(K/ℚ)} (_h : epCoeff K z g ≠ 0),
      ∃ r : Irr Gal(K/ℚ), signedOrder r (z+1/2) ≠ 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro h
  by_contra! h'
  exact h (by simp [epCoeff,h',-one_div])

private lemma epAbscissa (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (z : ℂ) (g : Gal(K/ℚ)) (_h : epCoeff K z g ≠ 0),
      z.re ≤ 1/2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro z g h
  obtain ⟨_,hr⟩ := epSupport K h
  have := (inStrip_of_signedOrder_ne_zero hr).2
  simp at this
  linarith

private lemma epMean (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (x : ℝ),
      ∑ g, epCoeff K x g = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro x
  have h := epProject K 1 x
  rw [Irr.coeff_apply] at h
  have hn : signedOrder (K := K) 1 (x+1/2) = 0 := by
    simpa using signedOrder_one_real (K := K) (x+1/2)
  simpa [hn,-one_div] using h

private lemma epFinite (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (R : ℝ),
      {z : ℂ | ‖z‖ ≤ R ∧ ∃ g, epCoeff K z g ≠ 0}.Finite :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro R
  suffices ∀ᶠ z in cofinite, ∀ r : Irr Gal(K/ℚ), ‖z‖ ≤ R → signedOrder r (z+1/2) = 0 by
    rw [← compl_compl {z | _}, ← mem_cofinite]
    filter_upwards [this] with z hz
    rintro ⟨hR,g,hg⟩
    obtain ⟨r,hr⟩ := epSupport K hg
    exact hr (hz r hR)
  rw [eventually_all]
  intro r
  have hs := (Equiv.addRight (1/2 : ℂ)).summable_iff.mpr (signedOrder_summable r)
  filter_upwards [hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < 1 / (1+|R|)^2 by positivity))] with z hz
  intro hR
  by_contra hne
  change |(signedOrder r (z+1/2) : ℝ)| / (1 + |(z+1/2).im|)^2 < _ at hz
  rw [show (z+1/2).im = z.im by simp] at hz
  refine (not_le.mpr hz) ?_
  gcongr ?_ / (1 + ?_)^2
  · exact_mod_cast Int.one_le_abs hne
  · exact (Complex.abs_im_le_norm z).trans (hR.trans (le_abs_self _))

private lemma epSeries (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (g : Gal(K/ℚ)) (t : ℝ),
      HasSum (fun z ↦ epCoeff K z g * Complex.exp (z * t))
        (∑ r, weilSum r (unitBand 0 t g⁻¹) (unitBand 0 0 1)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro g t
  have hs := hasSum_sum fun r (_ : r ∈ Finset.univ) ↦
    (Equiv.addRight (1/2 : ℂ)).hasSum_iff.mpr
      ((unitBand_bvTest 0 t g⁻¹).hasSum_weilSum (unitBand_bvTest 0 0 1) r)
  refine hs.congr_fun (fun z ↦ ?_)
  rw [epCoeff, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.coe_addRight,
    epMixed, add_sub_cancel_right, mul_assoc]

private lemma epSummable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (g : Gal(K/ℚ)),
      Summable (fun z ↦ epCoeff K z g) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro g
  simpa using (epSeries K g 0).summable

private lemma epScaleLeft (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (r : Irr Gal(K/ℚ)) (b : ℝ) (f h : Gal(K/ℚ) → ℝ → ℝ),
      weilSum r (b • f) h = b * weilSum r f h :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro r b f h
  rw [weilSum, weilSum, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [weilH, fourier_smul, ← Complex.coe_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, weilH]
  ring

private lemma epScaleRight (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (r : Irr Gal(K/ℚ)) (b : ℝ) (f h : Gal(K/ℚ) → ℝ → ℝ),
      weilSum r f (b • h) = b * weilSum r f h :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro r b f h
  rw [weilSum_conj, epScaleLeft, map_mul, Complex.conj_ofReal, ← weilSum_conj]

private lemma epScale (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (b : ℝ) (f : Gal(K/ℚ) → ℝ → ℝ),
      weil K (b • f) = b^2 * weil K f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro b f
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ofReal_weil, epScaleLeft, epScaleRight,
    ← Finset.mul_sum]
  ring

private noncomputable def epSeriesValue (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) (t : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
  ∑' z, epCoeff K z g * Complex.exp (z * t)

private lemma epCross (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (g : Gal(K/ℚ)) (t b : ℝ),
      (weil K (unitBand 0 0 1 + b • unitBand 0 t g⁻¹) : ℂ) =
        ↑(b^2 * weil K (unitBand 0 0 g⁻¹) + weil K (unitBand 0 0 1) : ℝ) + b * epSeriesValue K g t :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro g t b
  rw [add_comm, ((unitBand_bvTest 0 t g⁻¹).smul b).weil_add (unitBand_bvTest _ _ _),
    epScale, Complex.ofReal_add]
  congr 1
  · rw [epShift, weil_shift]
  · simp only [epSeriesValue, epScaleLeft, ← Finset.mul_sum, (epSeries K g t).tsum_eq]

private lemma epInitial (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (T : ℝ),
      ∃ B : ℝ, ∀ (g : Gal(K/ℚ)) (t : ℝ), 0 ≤ t → t ≤ T → ‖epSeriesValue K g t‖ ≤ B :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro T
  let C (g) := ∑' z, ‖epCoeff K z g‖ * Real.exp (T/2)
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  refine ⟨B, fun g t ht hT ↦ le_trans ?_ (hB (mem_range_self g))⟩
  refine tsum_of_norm_bounded
    (((epSummable K g).norm.mul_right _).hasSum) (fun z ↦ ?_)
  by_cases h : epCoeff K z g = 0
  · simp [h]
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  gcongr
  linarith only [mul_le_mul_of_nonneg_right (epAbscissa K z g h) ht, hT]

private lemma epLower (one : endpointSingle) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open scoped ComplexOrder in
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∃ C : ℝ, ∀ (g : Gal(K/ℚ)) (t : ℝ), 0 ≤ t →
      ((-C * (1+t) : ℝ) : ℂ) ≤ epSeriesValue K g t :=
  open scoped ComplexOrder in
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  obtain ⟨C,hC,hc⟩ := endpointBands one K
  obtain ⟨T,hT⟩ := eventually_atTop.1 hc
  obtain ⟨A,hA⟩ := (finite_range fun g ↦ weil K (unitBand 0 0 g)).bddAbove
  have ha (g) : weil K (unitBand 0 0 g) ≤ |A| :=
    (hA (mem_range_self g)).trans (le_abs_self _)
  obtain ⟨B,hB⟩ := epInitial K T
  let D := max (C + 5 * |A|) B
  have hd : C + 5 * |A| ≤ D := le_max_left ..
  have hd0 : 0 ≤ D := le_trans (by positivity) hd
  refine ⟨D, fun g t ht ↦ ?_⟩
  have him : 0 = (epSeriesValue K g t).im := by
    simpa only [Complex.ofReal_one, one_mul, Complex.add_im, Complex.ofReal_im, zero_add]
      using congrArg Complex.im (epCross K g t 1)
  refine ⟨?_, him⟩
  rw [Complex.ofReal_re]
  rcases le_total T t with h|h
  · obtain ⟨b,⟨lo,hi⟩,hb⟩ := hT t h
    have he := congrArg Complex.re (epCross K g t b)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at he
    have hx := (hb g⁻¹).trans_eq he
    have hp : 0 < b := zero_lt_one.trans_le lo
    have hd' : b^2 * weil K (unitBand 0 0 g⁻¹) ≤ 2^2 * |A| :=
      (mul_le_mul_of_nonneg_left (ha _) (sq_nonneg _)).trans (by gcongr)
    apply (mul_le_mul_iff_right₀ hp).mp
    have ht1 : 0 ≤ 1+t := by positivity
    linarith only [hd', hx, ha 1, mul_nonneg (abs_nonneg A) ht,
      mul_le_mul_of_nonneg_right (hd.trans (le_mul_of_one_le_left hd0 lo)) ht1]
  · have hn : |(epSeriesValue K g t).re| ≤ D := (Complex.abs_re_le_norm _).trans
      ((hB g t ht h).trans (le_max_right ..))
    linarith only [(abs_le.mp hn).1, mul_nonneg hd0 ht]

private lemma epResidue (one : endpointSingle) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (r : Irr Gal(K/ℚ)) (z : ℂ) (_hz : 0 < z.re),
      (signedOrder r (z+1/2) : ℂ) * epMellin K (z+1/2) = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    Filter Set in by
  intro r z hz
  obtain ⟨C,h⟩ := epLower one K
  refine Location.landau (fun g z ↦ epCoeff K z g) (epSummable K) (fun g z ↦ epAbscissa K z g)
    (epFinite K) (fun x _ ↦ epMean K x) h
    (fun g ↦ (Nat.card Gal(K/ℚ) : ℂ)⁻¹ * r.char g⁻¹)
    (fun w ↦ (signedOrder r (w+1/2) : ℂ) * epMellin K (w+1/2)) (fun w ↦ ?_) z hz
  rw [← epProject, Irr.coeff_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma endpointSigned (one : endpointSingle) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (r : Irr Gal(K/ℚ)) (s : ℂ), 1 / 2 < s.re → signedOrder r s = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  intro K _ _ _ r s hs
  by_contra h
  have he := epResidue one K r (s - 1/2) (by simpa using hs)
  rw [sub_add_cancel] at he
  exact (mul_ne_zero (Int.cast_ne_zero.mpr h)
    (epMellinNZ K (inStrip_of_signedOrder_ne_zero h))) he

private lemma endpointTransport :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    (hz : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (r : Irr Gal(K/ℚ)) (s : ℂ), 1 / 2 < s.re → signedOrder r s = 0) → CalendarEndpoint.PermutationNZ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
    NumberField ArtinLSeries
    ArtinLSeries.FiniteDimensionalSubalgebraCondition
    ArtinLSeries.GalIsDedekindDomainTheory in by
  intro hz
  have hzXi (R : ArtinRep ℚ) (s : ℂ) (hs : 1 / 2 < s.re) :
      (xi R).ord s = 0 := by
    obtain ⟨L, m, hm⟩ := R.decompose
    have : IsGalois ℚ L := L.isGalois
    have : NumberField L := @NumberField.mk _ _ (inferInstance) L.finiteDimensional
    have hc : Combo R (fun r : Irr Gal(L/ℚ) => r.artin) (fun r => m r) := by
      intro g
      simpa using! hm g
    rw [ord_combo hc]
    exact Finset.sum_eq_zero fun r _ => by rw [← signedOrder_eq, hz L r s hs, mul_zero]
  intro M _ _ _ H F hF he s hs
  let K : IntermediateField ℚ M := IntermediateField.fixedField H
  have hr (z : ℂ) (h : 1 < z.re) : F z = (z - 1) * dedekindZeta K z := by
    have hc : artinLSeries_3 H 1 =
        subtypeToMonoidHom (subgroupGal K M) (galInProof_3 (fun _ : Gal(M/K) => (1 : ℂ))) :=
      PadicAlgClCondition_2.fixedFieldIdentity H 1
    rw [he z h, artinLSeriesEqOne, pow_one, hc, keyHeightOneSpectrum _ h,
      expEqDedekindZeta h]
  let f := MFunc.ofEntire F (fun z => hF.analyticAt z)
    ⟨2, valueNeZero_401 he 2 (by norm_num)⟩
  have hc := xi_coind_right (triv K)
  rw [invDim_triv] at hc
  have hm : Matches (triv K).euler.L (continuation (triv K).euler.L) := by
    rw [continuation_eq (finite_matches hc)]
    exact finite_matches hc
  have hf : f = MFunc.linear 1 * continuation (triv K).euler.L := by
    apply MFunc.ext_right
    intro z h
    have hn : z ≠ 1 := by rintro rfl; simp at h
    have ho : (MFunc.linear 1).ord z = 0 := by simp [hn]
    rw [mul_apply_left ho, linear_apply, hm z h, triv_L K h]
    exact hr z h
  change f s ≠ 0
  apply MFunc.ord_zero.mp
  rw [hf, ord_mul, ord_linear, finite_ord hc (show 0 < s.re by linarith),
    hzXi _ s hs]
  split <;> norm_num

private lemma endpointCalendar : CalendarEndpoint.CalendarStep := by
  intro a
  exact endpointTransport (endpointSigned (endpointOne a))

private lemma primeChar :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD NumberField in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] (w : FPlace M) (p : Nat.Primes),
      w.below ℚ = ratPlace p ↔ w.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD NumberField in by
  intro M _ _ _ w p
  rw [w.below_rat]
  change w.p = p ↔ _
  rw [show w.p = p ↔ w.p.val = p.val from Subtype.ext_iff,
    ← Nat.prime_dvd_prime_iff_eq w.p.prop p.prop, ← w.natCast_mem,
    ← map_natCast (algebraMap ℤ (NumberField.RingOfIntegers M)), ← Ideal.mem_under, ← Ideal.span_singleton_le_iff_mem]
  have hmax := ZeroFreeHalfPlane.spanIsMaximal p.prop
  exact ⟨fun h => ⟨hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h⟩, fun h => h.over.le⟩

private noncomputable def primeEquiv :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD NumberField in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] (p : Nat.Primes),
      Common.AbovePrime M p ≃ {P : Ideal (NumberField.RingOfIntegers M) // P ∈ (Ideal.span {(p.val : ℤ)}).primesOver (NumberField.RingOfIntegers M)} :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD NumberField in by
  intro M _ _ _ p
  refine Equiv.ofBijective (fun v => ⟨v.val.asIdeal,
    inferInstance, (primeChar M v.val p).mp v.prop⟩) ?_
  refine ⟨fun _ _ h => Subtype.ext (FPlace.asIdeal_injective (Subtype.mk.inj h)), ?_⟩
  rintro ⟨P,hP⟩
  obtain ⟨w, hw⟩ := (FPlace.equivPrime (K := M)).surjective
    ⟨P,hP.1,ZeroFreeHalfPlane.pNeBot p.prop hP⟩
  have e : w.asIdeal = P := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw
  subst P
  exact ⟨⟨w,(primeChar M w p).mpr hP.2⟩, rfl⟩

private lemma liftAt :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] [IsGalois ℚ M] (p : Nat.Primes)
      (v : Common.AbovePrime M p), IsArithFrobAt ℤ (v.val.frobOver ℚ) (primeEquiv M p v).val :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD NumberField in by
  intro M _ _ _ _ p v y
  rw [ZeroFreeHalfPlane.cardEqP (primeEquiv M p v).prop]
  have hs : (v.val.frobOver ℚ) • y - y ^ (v.val.below ℚ).q ∈ v.val.asIdeal := by
    rw [FPlace.q_eq, FPlace.asIdeal_below, Ideal.absNorm_apply]
    exact v.val.frobOver_spec ℚ y
  rw [v.prop] at hs
  exact hs

private lemma primeFiber :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD NumberField in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] [IsGalois ℚ M] (p : Nat.Primes)
      (_hd : ¬ (p.val : ℤ) ∣ discr M) (g : Gal(M/ℚ)),
      ZeroFreeHalfPlane.frobeniusWeight M g p.val =
        (Nat.card {v : Common.AbovePrime M p // v.val.frobOver ℚ = g} : ℝ) /
          Nat.card (Common.AbovePrime M p) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD NumberField in by
  intro M _ _ _ _ p hd g
  unfold ZeroFreeHalfPlane.frobeniusWeight
  rw [ite_eq_left ⟨p.prop, hd⟩, Nat.card_congr (primeEquiv M p)]
  congr 2
  symm
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (primeEquiv M p) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun P => IsArithFrobAt ℤ g P))
  intro v
  constructor
  · rintro rfl
    exact liftAt M p v
  · exact ZeroFreeHalfPlane.isMaximalHprimeEq p.prop hd
      (primeEquiv M p v).prop (liftAt M p v)

private lemma law : Frozen.FiniteLaw :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands NumberField in by
  intro M _ _ _ _ p j f
  classical
  by_cases hd : ¬ (p.val : ℤ) ∣ discr M
  · have hp : p ∈ clean M := (not_dvd_discr_iff_ramificationIdx M p).mp hd
    rw [ite_eq_left hp, Common.expect_frobLaw, smul_eq_mul]
    let b : Common.AbovePrime M p → Gal(M/ℚ) := fun v => v.val.frobOver ℚ
    have hb (v : Common.AbovePrime M p) : (v.val.frobDist ℚ (j : ℤ)).expect f = f (b v ^ j) := by
      have he := v.prop
      rw [v.val.below_rat] at he
      rw [frobDist_unram v.val (hp v.val he), Common.Law.expect_point, zpow_natCast]
    simp_rw [hb]
    rw [← Fintype.sum_fiberwise b (fun v => f (b v ^ j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [primeFiber M p hd g]
    have e : ∑ v : {v // b v = g}, f (b v.val ^ j) =
        (Nat.card {v // b v = g} : ℝ) * f (g ^ j) := by
      simp only [show ∀ v : {v // b v = g}, b v.val = g from fun v => v.prop, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
    rw [e]
    unfold b
    ring
  · have hp : p ∉ clean M := fun h => hd ((not_dvd_discr_iff_ramificationIdx M p).mpr h)
    rw [ite_eq_right hp]
    exact (Finset.sum_eq_zero fun g _ => by
      rw [ZeroFreeHalfPlane.frobeniusWeight, ite_eq_right (fun h => hd h.2), zero_mul]).symm

private lemma slotMass :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ {M : Type} [Field M] [NumberField M] (g : Gal(M/ℚ)) (U : Window),
      (U.slot g).μ = U.amp * Frozen.massD U.θ * Real.exp (-U.t / 2) ∧
      (U.slot g).ell = U.amp * Frozen.ell U.θ * Real.exp (U.t / 2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro g U
  constructor
  · have h : Real.exp (-U.t / 2) * Real.exp (-U.t / 2) = (Real.exp U.t)⁻¹ := by
      rw [← Real.exp_add, show -U.t / 2 + -U.t / 2 = -U.t by ring, Real.exp_neg]
    simp only [Slot.μ, H.Band.mass, Window.slot, Window.band, Window.amp]
    calc
      _ = (U.m : ℝ) * Frozen.massD U.θ * (Real.exp U.t)⁻¹ := by
        simp only [Frozen.massD, one_div, mul_inv]
        ring
      _ = _ := by rw [← h]; ring
  · simp only [Slot.ell, H.Band.len, Window.slot, Window.band, Window.amp, Frozen.ell,
      mul_div_mul_left _ _ (Real.exp_ne_zero U.t)]
    rw [neg_div, Real.exp_neg]
    field_simp

private lemma poles : Frozen.PoleProducts := by
  intro M _ _ a b U V
  rw [(slotMass a U).1, (slotMass b V).2, (slotMass a U).2, (slotMass b V).1]
  constructor
  · unfold Frozen.growTerm
    rw [show (V.t - U.t) / 2 = -U.t / 2 + V.t / 2 by ring, Real.exp_add]
    ring
  · unfold Frozen.decayTerm
    rw [show -(V.t - U.t) / 2 = U.t / 2 + -V.t / 2 by ring, Real.exp_add]
    ring

private lemma shiftIntegral :
    open MeasureTheory in
    ∀ (T y : ℝ) (A B : ℝ → ℝ), 0 ≤ T → (∀ u, u ∉ Set.Icc 0 T → B u = 0) →
      (∫ u in (0 : ℝ)..T, A (u-y) * B u) = ∫ u : ℝ, A u * B (u+y) :=
  open MeasureTheory in by
  intro T y A B ht hb
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hb x hx, mul_zero])]
  rw [← integral_add_right_eq_self (fun u => A (u-y) * B u) y]
  simp only [add_sub_cancel_right]

private lemma primeValue :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
      ArtinLSeries ArtinLSeries.EVariationOnBoundedVariationOnTheory in
    ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M]
      (T : ℝ) (F : Gal(M/ℚ) → ℝ → ℝ), 0 < T →
      (∀ g t, t ∉ Set.Icc 0 T → F g t = 0) → ∀ i : cut M,
      (∑ σ, primeLog (ZeroFreeHalfPlane.frobeniusWeight M) σ (1 / 2 + (↑(0 : ℝ) : ℂ))
          (i.val.1.val, i.val.2.val) *
        (rangeWittVector T F σ (primeTime i.val) : ℂ)) =
        ((dg M * pCorr M i.val F F : ℝ) : ℂ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
    ArtinLSeries ArtinLSeries.EVariationOnBoundedVariationOnTheory
    ArtinLSeries.EVariationOnBoundedVariationOnTheory.CharZeroMatrixCondition_4 in by
  intro M _ _ _ _ T F ht hf i
  rcases i with ⟨⟨p,j⟩,hi⟩
  change p ∈ clean M at hi
  let y := (j.val : ℝ) * Real.log p.val
  have ey : primeTime (p,j) = y := rfl
  rw [ey, inlEqMonomial (T := T) (δ := 0) F _ p.prop j.pos, Complex.ofReal_inj]
  rw [pCorr, corr_def, primeWeight, ey]
  have h := law M p j.val (fun a =>
    (Nat.card Gal(M/ℚ) : ℝ)⁻¹ * ∑ g, ∫ x : ℝ, F g x * F (a * g) (x + y))
  rw [ite_eq_left hi] at h
  rw [h, IsGalois.card_aut_eq_finrank, ← dg]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, expIdentity_296,
    shiftIntegral T _ _ _ ht.le (hf _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro τ _
  have hne : dg M ≠ 0 := dg_pos.ne'
  dsimp [y]
  field_simp

private lemma bridge : Frozen.PrimeBridge :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
    ArtinLSeries ArtinLSeries.EVariationOnBoundedVariationOnTheory NumberField in by
  intro M _ _ _ _ T F ht hb hf
  classical
  let e : cut M → ℕ × ℕ := fun i => (i.val.1.val, i.val.2.val)
  have he : Function.Injective e := by
    intro i j h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  have hc : ContDiffHasCompactSupportCondition T F :=
    fun g => ⟨hb.measurable g, (hb.bv g).mono (Set.subset_univ _), hf g⟩
  have h := hasSumGtLog_5 (δ := 0) ht hc (ZeroFreeHalfPlane.frobeniusWeight M)
  refine Complex.ofReal_inj.mp (HasSum.unique (Complex.hasSum_ofReal.mpr
    ((hb.hasSum_pSum hb (cut M)).mul_left (dg M))) ?_)
  refine HasSum.congr_fun ((he.hasSum_iff ?_).mpr h) ?_
  · rintro ⟨p,j⟩ hn
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hq : p.Prime ∧ 1 ≤ j
    · have hd : ¬ ¬ (p : ℤ) ∣ discr M := fun hp => hn
        ⟨⟨(⟨p,hq.1⟩,⟨j,hq.2⟩),
          (not_dvd_discr_iff_ramificationIdx M ⟨p,hq.1⟩).mp hp⟩, rfl⟩
      have hz (g : Gal(M/ℚ)) : ZeroFreeHalfPlane.frobeniusWeight M g p = 0 := by
        rw [ZeroFreeHalfPlane.frobeniusWeight, ite_eq_right (fun h' => hd h'.2)]
      simp [primeLog, hz]
    · simp [primeLog, hq]
  · intro i
    exact (primeValue M T F ht hf i).symm

private lemma translateSum :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] [IsGalois ℚ M]
      (S : Set PrimeIndex) (F H U V : Gal(M/ℚ) → ℝ → ℝ) (a b r : ℝ) (d : Gal(M/ℚ)),
      (∀ g t, F g t = a * U (g * d) (t+r)) →
      (∀ g t, H g t = b * V (g * d) (t+r)) →
      pSum M S F H = a * b * pSum M S U V :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 MeasureTheory in by
  intro M _ _ _ _ S F H U V a b r d hf hh
  unfold pSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [pCorr, pCorr, corr_def, corr_def, Common.Law.expect_eq, Common.Law.expect_eq,
    mul_left_comm (a*b) (primeWeight _)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm (a*b), mul_left_comm (a*b)]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight d) _ _ fun g => ?_
  rw [← integral_const_mul, ← integral_add_right_eq_self
    (fun t => a*b * (U (Equiv.mulRight d g) t *
      V (k * Equiv.mulRight d g) (t + primeTime j.val))) r]
  congr 1
  funext x
  simp only [hf, hh, show (Equiv.mulRight d) g = g * d from rfl, mul_assoc, add_right_comm x (primeTime _) r]
  ring

private lemma bandMove :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (M : Type) [Field M] [NumberField M] (W : Window) (c d g : Gal(M/ℚ)) (r t : ℝ),
      (W.slot c).test g t = W.amp * unitBand W.θ (W.t + r) (c*d) (g*d) (t+r) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ W c d g r t
  rw [Window.test, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : g = c
  · rw [h, unitBand_self, unitBand_self, add_sub_add_right_eq_sub]
  · rw [unitBand_eq_zero _ _ h, unitBand_eq_zero _ _ (mt mul_right_cancel h)]
    rfl

private lemma bandSupp :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ∀ {G : Type} (g : G) (u t T : ℝ), u ∈ Set.Icc (0:ℝ) (1/100) →
      1 ≤ t → t+1 ≤ T → ∀ h x, x ∉ Set.Icc 0 T → unitBand u t g h x = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  intro g u t T hu ht hT h x hx
  by_contra hm
  obtain ⟨_,lo,hi⟩ := unitBand_ne_zero hm
  have h' : |u| ≤ 1/100 := (abs_of_nonneg hu.1).trans_le hu.2
  exact hx ⟨by linarith [bandEnds_lower h'], by linarith [bandEnds_upper h']⟩

private lemma polarized :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] [IsGalois ℚ M]
      (u v x : ℝ) (c : Gal(M/ℚ)), u ∈ Set.Icc (0:ℝ) (1/100) →
      v ∈ Set.Icc (0:ℝ) (1/100) → 0 ≤ x →
      let U := unitBand u 1 (1 : Gal(M/ℚ))
      let V := unitBand v (1+x) c
      Frozen.J (ZeroFreeHalfPlane.frobeniusWeight M) c u v x =
        dg M * (pSum M (cut M) U V + pSum M (cut M) V U) -
          (Frozen.growTerm u v x + Frozen.decayTerm u v x) / dg M :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ _ u v x c hu hv hx U V
  have hT : 0 < x + 2 := by linarith
  have su := bandSupp (1 : Gal(M/ℚ)) u 1 (x+2) hu le_rfl (by linarith)
  have sv := bandSupp c v (1+x) (x+2) hv (by linarith) (by linarith)
  have bu : BVTest U := unitBand_bvTest ..
  have bv : BVTest V := unitBand_bvTest ..
  have ss : ∀ g t, t ∉ Set.Icc 0 (x+2) → (U+V) g t = 0 := by
    intro g t ht
    simp only [Pi.add_apply, U, V, su g t ht, sv g t ht, add_zero]
  have hc : (Fintype.card Gal(M/ℚ) : ℝ) = dg M := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, dg]
  unfold Frozen.J
  dsimp only
  rw [← bridge M _ _ hT (bu.add bv) ss, ← bridge M _ _ hT bu su,
    ← bridge M _ _ hT bv sv, hc, bu.pSum_add_left bv (bu.add bv),
    bu.pSum_add_right bu bv, bv.pSum_add_right bu bv]
  ring

private lemma windowPair :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] [IsGalois ℚ M]
      (A B : Window) (a b : Gal(M/ℚ)), A.t ≤ B.t →
      A.amp * B.amp * Frozen.J (ZeroFreeHalfPlane.frobeniusWeight M) (b*a⁻¹) A.θ B.θ (B.t-A.t) =
        (dg M * pSum M (cut M) (A.slot a).test (B.slot b).test -
          (A.slot a).μ / dg M * (B.slot b).ell) +
        (dg M * pSum M (cut M) (B.slot b).test (A.slot a).test -
          (B.slot b).μ / dg M * (A.slot a).ell) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ _ A B a b ht
  let d := a⁻¹
  let r := 1 - A.t
  have hA := fun g t => bandMove M A a d g r t
  have hB := fun g t => bandMove M B b d g r t
  rw [translateSum M (cut M) _ _ _ _ _ _ _ _ hA hB,
    translateSum M (cut M) _ _ _ _ _ _ _ _ hB hA,
    show A.t + r = 1 by dsimp [r]; ring,
    show B.t + r = 1 + (B.t-A.t) by dsimp [r]; ring,
    show a * d = 1 from mul_inv_cancel a,
    polarized M _ _ _ _ A.small B.small (sub_nonneg.mpr ht)]
  have h := poles M a b A B
  dsimp only [d]
  linear_combination (1 / dg M) * h.1 + (1 / dg M) * h.2

private lemma offDiagonal (S : Finset ℝ) (F : ℝ → ℝ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (F i j + F j i)) =
      ∑ i ∈ S, ((∑ j ∈ S, F i j) - F i i) := by
  classical
  simp only [Finset.sum_add_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j => if i < j then F j i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_erase_eq_sub hi, show S.erase i = S.filter (fun j => j ≠ i) by ext j; simp [and_comm],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt,h.ne']
  · simp [h]
  · simp [h,h.not_gt,h.ne]

private lemma planSum :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] [IsGalois ℚ M]
      (L : Plan M) (S : Finset ℝ),
      let F := fun i j => dg M * pSum M (cut M) (L i).test (L j).test -
          (L i).μ / dg M * (L j).ell
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (F i j + F j i)) =
        dg M * pSum M (cut M) (L.test S) (L.test S) - ∑ i ∈ S, (L i).pole (L.rate S) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ _ L S F
  rw [offDiagonal, Finset.sum_sub_distrib, Finset.sum_comm]
  have hb : ∀ i ∈ S, BVTest (L i).test := fun i _ => (L i).bv
  rw [show L.test S = ∑ i ∈ S, (L i).test from rfl, (BVTest.sum hb).pSum_sum_right hb,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
    BVTest.pSum_sum_left hb (L i).bv, Slot.prime_down _ (L i) (L i) le_rfl, Slot.pole, Plan.rate]
  ring

private lemma planBill :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M] (C : Calendar M)
      (s : Finset ℝ) (n : ℝ → ℕ) (g : ℝ → Gal(M/ℚ)),
      (∀ t ∈ s, Allowed C.T t (n t)) →
      let L := C.plan n g
      let U := insert (0 : ℝ) s
      Frozen.bill C (Frozen.J (ZeroFreeHalfPlane.frobeniusWeight M)) s n g =
        dg M * pSum M (cut M) (L.test U) (L.test U) - ∑ t ∈ U, (L t).pole (L.rate U) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ _ C s n g hs L U
  rw [← planSum M L U]
  unfold Frozen.bill
  dsimp only
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj,lt⟩ := Finset.mem_filter.mp hj
  have ht : (C.w i (n i)).t ≤ (C.w j (n j)).t := by
    rw [C.time hs hi, C.time hs hj]
    exact lt.le
  have e := windowPair M _ _ (L i).color (L j).color ht
  rw [C.time hs hi, C.time hs hj] at e
  exact e

private lemma account : Frozen.Accounting :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ _ C
  refine ⟨?_, fun s n g hs _ => planBill M C s n g hs⟩
  intro s n g hs sep
  rw [planBill M C s n g hs]
  exact sub_le_iff_le_add'.mpr (C.bound hs sep g)

private noncomputable def wt (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
private noncomputable def totalW (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, wt i
private noncomputable def tick (h : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+1)*h
private noncomputable def phase (t x : ℝ) : ℂ := Complex.exp (↑(t*x) * Complex.I)

private lemma wtPos (i : ℕ) : 0 < wt i := by unfold wt; positivity
private lemma wtAnti (i : ℕ) : wt (i+1) ≤ wt i := by
  unfold wt
  gcongr
  simp
private lemma phaseNorm (t x : ℝ) : ‖phase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
private lemma phaseAdd (t x y : ℝ) : phase t (x+y) = phase t x * phase t y := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma harmonicBound (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, (wt i : ℂ) * z ^ i‖ ≤ 2 / ‖1-z‖ := by
  let S (k : ℕ) := ∑ i ∈ Finset.range k, (wt i : ℂ) * z ^ i
  have hc (k : ℕ) : ‖(1-z) * S k + wt k * z ^ k‖ ≤ 2 - wt k := by
    induction k with
    | zero => simp [S, wt]; norm_num
    | succ k ih =>
      have e : (1-z) * S (k+1) + wt (k+1) * z ^ (k+1) =
          ((1-z) * S k + wt k * z ^ k) + ((wt (k+1) : ℂ) - wt k) * z ^ (k+1) := by
        simp only [S, Finset.sum_range_succ, pow_succ]
        ring
      rw [e]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (wtAnti k))]
      linarith
  rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)), mul_comm, ← norm_mul]
  change ‖(1-z) * S n‖ ≤ 2
  have hn : ‖(wt n : ℂ) * z ^ n‖ = wt n := by
    rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (wtPos _)]
  have h := norm_sub_le ((1-z) * S n + wt n * z ^ n) ((wt n : ℂ) * z ^ n)
  rw [add_sub_cancel_right, hn] at h
  linarith [hc n]

private lemma avoidModes (S : Finset ℝ) (H : ℝ) :
    ∃ h : ℝ, H < h ∧ ∀ ν ∈ S, ν ≠ 0 → phase ν (-h) ≠ 1 := by
  let f : (↥S × ℤ) → ℝ := fun p => -(p.2 * (2 * Real.pi)) / p.1.val
  obtain ⟨h, hH, hh⟩ := ((Set.countable_range f).dense_compl ℝ).inter_open_nonempty
    (Set.Ioi H) isOpen_Ioi Set.nonempty_Ioi
  refine ⟨h, hH, ?_⟩
  intro ν hν hn hp
  obtain ⟨n,he⟩ := Complex.exp_eq_one_iff.mp hp
  have e : ν * -h = (n:ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [mul_assoc (n:ℂ)]
    push_cast at he
    exact he
  exact hh ⟨(⟨ν,hν⟩,n), by
    change -((n:ℝ) * (2 * Real.pi)) / ν = h
    rw [div_eq_iff hn, ← e]
    ring⟩

private lemma oneMode (h ν : ℝ) (hn : ν ≠ 0 → phase ν (-h) ≠ 1) :
    ∃ C : ℝ, ∀ j : ℕ,
      ‖(∑ i ∈ Finset.range j, (wt i : ℂ) * phase ν (tick h j - tick h i)) -
        (totalW j : ℂ) * (if ν = 0 then 1 else 0)‖ ≤ C := by
  by_cases hv : ν = 0
  · subst ν
    exact ⟨0, by intro j; simp [phase, totalW]⟩
  let z := phase ν (-h)
  refine ⟨2 / ‖1-z‖, fun j => ?_⟩
  have e (i : ℕ) : phase ν (tick h j - tick h i) =
      phase ν (tick h j - h) * z^i := by
    rw [show tick h j - tick h i = (tick h j - h) + i * (-h) by unfold tick; ring, phaseAdd]
    congr 1
    unfold z phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [ite_eq_right hv, mul_zero, sub_zero, e, mul_left_comm (wt _ : ℂ)
    (phase ν (tick h j - h)), ← Finset.mul_sum, norm_mul, phaseNorm, one_mul]
  exact harmonicBound z (phaseNorm _ _) (hn hv) j

private noncomputable def polynomialAt (S : Finset ℝ) (d : ℝ) (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ t ∈ S, a t * phase (t-d) x

private lemma modeBound (S : Finset ℝ) (h d : ℝ) (a : ℝ → ℂ)
    (hd : d ∈ S) (havo : ∀ t ∈ S, t-d ≠ 0 → phase (t-d) (-h) ≠ 1) :
    ∃ C : ℝ, ∀ j : ℕ,
      ‖(∑ i ∈ Finset.range j, (wt i : ℂ) * polynomialAt S d a (tick h j - tick h i)) -
        totalW j * a d‖ ≤ C := by
  classical
  choose! c hc using fun t ht => oneMode h (t-d) (havo t ht)
  refine ⟨∑ t ∈ S, ‖a t‖ * c t, fun j => ?_⟩
  have e : (totalW j : ℂ) * a d =
      ∑ t ∈ S, a t * ((totalW j : ℂ) * (if t - d = 0 then 1 else 0)) := by
    simp [sub_eq_zero, hd, mul_ite, mul_comm]
  rw [e]
  simp only [polynomialAt, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun t ht => ?_
  simp only [mul_left_comm (wt _ : ℂ) (a t), ← Finset.mul_sum, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hc t ht j) (norm_nonneg _)

private lemma harmContradiction (F : ℕ → ℝ) (B : ℝ)
    (hu : ∀ n, ∑ j ∈ Finset.range n, wt j * F j ≤ B * (1 + totalW n))
    (hl : Filter.Tendsto F Filter.atTop Filter.atTop) : False :=
  open Filter in by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (eventually_ge_atTop (B + 1)))
  let E := ∑ j ∈ Finset.range N, wt j * F j
  have hW : Tendsto totalW atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop N).and
    (hW.eventually (eventually_gt_atTop (B + totalW N * (B+1) - E)))).exists
  have h' : E + (totalW n - totalW N) * (B+1) ≤ B * (1+totalW n) := by
    apply le_trans _ (hu n)
    rw [← Finset.sum_range_add_sum_Ico _ hn]
    have e : totalW n - totalW N = ∑ j ∈ Finset.Ico N n, wt j :=
      sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico _ hn).symm
    rw [e, Finset.sum_mul]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hN j (Finset.mem_Ico.mp hj).1) (wtPos j).le)
  linarith

private lemma marginal {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] (p : ι → G → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (i j : ι) (hne : i ≠ j) (F : G → G → ℝ) :
    (∑ w : ι → G, (∏ k, p k (w k)) * F (w i) (w j)) =
      ∑ a, ∑ b, p i a * p j b * F a b := by
  classical
  have h (a b : G) :
      p i a * p j b =
        ∑ w : ι → G, (∏ k, p k (w k)) * (if w i = a then 1 else 0) *
          (if w j = b then 1 else 0) := by
    let r (k : ι) (g : G) := p k g *
      (if k = i then (if g = a then 1 else 0) else 1) *
      (if k = j then (if g = b then 1 else 0) else 1)
    have hr (k : ι) : (∑ g, r k g) =
        (if k = i then p k a else 1) * (if k = j then p k b else 1) := by
      by_cases hi : k = i
      · subst k; simp [r, hne, mul_ite]
      by_cases hj : k = j
      · subst k; simp [r, hne.symm, mul_ite]
      simp [r, hi, hj, hp]
    have e := Fintype.prod_sum (κ := fun _ : ι => G) r
    simp only [hr, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true] at e
    rw [e]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [r, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset (ι → G)))]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [mul_ite, ite_mul]

private noncomputable def occupied {G : Type} (F : G → G → ℝ) (a b : Option G) : ℝ :=
  a.elim 0 (fun g => b.elim 0 (F g))

private lemma randomPlan {G : Type} [Fintype G] (p : ℕ → G → ℝ)
    (hn : ∀ i a, 0 ≤ p i a) (hp : ∀ i, ∑ a, p i a ≤ 1)
    (F : ℕ → ℕ → G → G → ℝ) (n : ℕ) (B : ℝ)
    (h : ∀ w : ℕ → Option G,
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, occupied (F i j) (w i) (w j) ≤ B) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
      ∑ a, ∑ b, p i a * p j b * F i j a b ≤ B := by
  classical
  let q (i : Fin n) (a : Option G) := a.elim (1 - ∑ g, p i g) (p i)
  have hq (i : Fin n) : ∑ a, q i a = 1 := by rw [Fintype.sum_option]; simp [q]
  have hnn (i : Fin n) (a : Option G) : 0 ≤ q i a := by
    cases a with
    | none => exact sub_nonneg.mpr (hp i)
    | some a => exact hn i a
  let P (w : Fin n → Option G) := ∏ i, q i (w i)
  let E (w : Fin n → Option G) := Function.extend Fin.val w (fun _ => none)
  have hE (w) (i : Fin n) : E w i = w i := Fin.val_injective.extend_apply _ _ _
  have hP : ∑ w, P w = 1 := by
    unfold P
    rw [← Fintype.prod_sum (κ := fun _ => Option G) q]
    simp [hq]
  have e (j : ℕ) (hj : j ∈ Finset.range n) (i : ℕ) (hi : i ∈ Finset.range j) :
      (∑ a, ∑ b, p i a * p j b * F i j a b) =
        ∑ w, P w * occupied (F i j) (E w i) (E w j) := by
    let y : Fin n := ⟨j,Finset.mem_range.mp hj⟩
    let x : Fin n := ⟨i,lt_trans (Finset.mem_range.mp hi) y.isLt⟩
    have hxy : x ≠ y := ne_of_lt (Fin.mk_lt_mk.mpr (Finset.mem_range.mp hi))
    have h' := marginal q hq x y hxy (occupied (F i j))
    simp_rw [show ∀ w, E w i = w x from fun w => hE w x,
      show ∀ w, E w j = w y from fun w => hE w y]
    rw [show (∑ w, P w * occupied (F i j) (w x) (w y)) = _ from h']
    simp [Fintype.sum_option, q, occupied, x, y]
  calc
    _ = ∑ w, P w * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
          occupied (F i j) (E w i) (E w j)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Option G)))]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Option G)))]
      exact Finset.sum_congr rfl (e j hj)
    _ ≤ ∑ w, P w * B := Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (h (E w)) (Finset.prod_nonneg (fun i _ => hnn i (w i)))
    _ = B := by rw [← Finset.sum_mul, hP, one_mul]

private lemma anchored (s : Finset ℝ) (h : ∀ x ∈ s, 0 < x) (F : ℝ → ℝ → ℝ) :
    (∑ i ∈ insert 0 s, ∑ j ∈ (insert 0 s).filter (fun j => i < j), F i j) =
      (∑ j ∈ s, F 0 j) + ∑ j ∈ s, ∑ i ∈ s.filter (fun i => i < j), F i j := by
  have nh : 0 ∉ s := fun hm => (h _ hm).false
  simp only [Finset.sum_filter]
  rw [Finset.sum_insert nh]
  congr 1
  · rw [Finset.sum_insert nh, ite_eq_right (lt_irrefl _), zero_add]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left (h _ hj)
  · rw [Finset.sum_comm (s := s) (t := s)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_insert nh, ite_eq_right (h _ hi).not_gt, zero_add]

private lemma moving :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] (C : Calendar M)
      (K : Gal(M/ℚ) → ℝ → ℝ → ℝ → ℝ), Frozen.Budget C K →
      ∀ (s : Finset ℝ) (n : ℝ → ℕ) (g : ℝ → Gal(M/ℚ)) (B : ℝ),
      (∀ t ∈ s, Allowed C.T t (n t)) → Calendar.Separate s →
      (∀ t ∈ s, -B ≤ K (g t) 0 (C.θ t (n t)) t) →
      (∑ j ∈ s, ∑ i ∈ s.filter (fun i => i < j),
        amplitude i (n i) * amplitude j (n j) *
          K (g j * (g i)⁻¹) (C.θ i (n i)) (C.θ j (n j)) (j-i)) ≤
        (C.C + 22) * (1 + ∑ t ∈ s, t * amplitude t (n t) ^ 2) +
          ∑ t ∈ s, amplitude t (n t) * B :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ C K hb s n g B hs sep ha
  have h := hb s n g hs sep
  have hp (t) (ht : t ∈ s) := C.Tpos.trans_le (hs t ht).1
  unfold Frozen.bill at h
  dsimp only at h
  rw [anchored s hp] at h
  apply sub_le_iff_le_add.mp
  rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
  refine le_trans (add_le_add ?_ ?_) h
  · refine Finset.sum_le_sum fun t ht => ?_
    rw [C.plan_zero, C.plan_later g (hs t ht), C.anchor, Window.anchor_amp,
      C.amp (hs t ht), one_mul, sub_zero, ← mul_neg]
    simpa only [Window.slot, Window.anchor, inv_one, mul_one, Calendar.θ] using
      mul_le_mul_of_nonneg_left (ha t ht) (by unfold amplitude; positivity :
        0 ≤ amplitude t (n t))
  · apply le_of_eq
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).1
    rw [C.amp (hs i hi'), C.amp (hs j hj), C.plan_later g (hs i hi'), C.plan_later g (hs j hj)]
    rfl

private lemma tickGap {h : ℝ} (hh : 0 < h) {i j : ℕ} (hij : i < j) :
    h ≤ tick h j - tick h i := by
  have hi : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
  unfold tick
  nlinarith

private lemma tickMono {h : ℝ} (hh : 0 < h) : StrictMono (tick h) :=
  fun _ _ h => sub_pos.mp (hh.trans_le (tickGap hh h))

private lemma gridSum {G : Type} [One G] (n : ℕ) (h : ℝ) (hh : 0 < h)
    (w : ℕ → Option G) (g : ℝ → G) (hg : ∀ i, g (tick h i) = (w i).getD 1)
    (F : ℝ → ℝ → G → G → ℝ) :
    let s := ((Finset.range n).filter (fun i => (w i).isSome)).image (tick h)
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
        occupied (F (tick h i) (tick h j)) (w i) (w j)) =
      ∑ y ∈ s, ∑ x ∈ s.filter (fun x => x < y), F x y (g x) (g y) := by
  let I := (Finset.range n).filter (fun i => (w i).isSome)
  let D (i j) := occupied (F (tick h i) (tick h j)) (w i) (w j)
  have hmono := tickMono hh
  intro s
  rw [show s = I.image (tick h) from rfl, Finset.sum_image hmono.injective.injOn]
  have hz (j) (_hj : j ∈ Finset.range n) (hn : (∑ i ∈ Finset.range j, D i j) ≠ 0) :
      (w j).isSome := by
    cases hw : w j with
    | some => rfl
    | none =>
      exact (hn (Finset.sum_eq_zero fun i _ => by
        unfold D
        cases w i <;> simp [hw, occupied])).elim
  rw [← Finset.sum_filter_of_ne hz]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hjn,hjw⟩ := Finset.mem_filter.mp hj
  rw [Finset.filter_image, Finset.sum_image hmono.injective.injOn]
  have e : I.filter (fun i => tick h i < tick h j) =
      (Finset.range j).filter (fun i => (w i).isSome) := by
    ext i
    simp only [I, Finset.mem_filter, Finset.mem_range, hmono.lt_iff_lt]
    exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨t.1.trans (Finset.mem_range.mp hjn),t.2⟩,t.1⟩⟩
  rw [e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg, hg]
  cases hi : w i <;> cases hj' : w j <;> simp_all only
    [D, occupied, Option.elim, Option.isSome_none, Option.isSome_some, Option.getD,
      Bool.false_eq_true, ite_false, ite_true]

private lemma roundUp (x : ℝ) (hx : 1 ≤ x) :
    ∃ k : ℕ, x ≤ 2^k ∧ (2:ℝ)^k < 2*x := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near hx (show (1:ℝ)<2 by norm_num)
  rcases lo.eq_or_lt with eq|lt
  · exact ⟨k, eq.ge, by linarith⟩
  exact ⟨k+1, hi.le, by rw [pow_succ']; linarith⟩

private lemma rounded (T : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∃ H : ℝ, ∃ n : ℝ → ℕ, ∀ t ≥ H,
      Allowed T t (n t) ∧ 1 ≤ t * amplitude t (n t) ∧ t * amplitude t (n t) ≤ 2 :=
  open Filter Real OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  have limit : Tendsto (fun t => exp (t/2) / (t/2)^4) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 4).comp (tendsto_id.atTop_div_const (by norm_num))
  obtain ⟨H,h⟩ := eventually_atTop.1 (((eventually_ge_atTop T).and
    (eventually_ge_atTop 1)).and (limit.eventually (eventually_ge_atTop 16)))
  have aux (t : ℝ) (ht : H ≤ t) :
      ∃ n : ℕ, Allowed T t n ∧ 1 ≤ t * amplitude t n ∧ t * amplitude t n ≤ 2 := by
    obtain ⟨⟨hT,h1⟩,big⟩ := h t ht
    have tp := zero_lt_one.trans_le h1
    have le : t^3 ≤ exp (t/2) / t := by
      rw [le_div_iff₀ tp]
      rw [le_div_iff₀ (by positivity)] at big
      linear_combination big
    obtain ⟨k, hi, lo⟩ := roundUp _ ((one_le_pow₀ h1).trans le)
    let n : ℕ := 2^k
    have cast : (n : ℝ) = 2^k := by simp [n]
    have amp : t * amplitude t n = 2^k / (exp (t/2) / t) := by
      rw [amplitude, cast, neg_div, Real.exp_neg]
      field_simp
    have up : t * amplitude t n ≤ 2 := by
      rw [amp, div_le_iff₀ (by positivity)]
      exact lo.le
    refine ⟨n, ⟨hT, ⟨k, rfl⟩, ?_, ?_⟩, ?_, up⟩
    · rw [cast]; exact le.trans hi
    · exact (le_mul_of_one_le_left (by unfold amplitude; positivity) h1).trans up
    · rw [amp, le_div_iff₀ (by positivity), one_mul]; exact hi
  choose! n hn using aux
  exact ⟨H,n,hn⟩

private lemma tickLe {h : ℝ} (hh : 0 < h) (i : ℕ) : h ≤ tick h i := by
  exact le_mul_of_one_le_left hh.le (by simp)

private lemma tickCost {h : ℝ} (hh : 1 ≤ h) (i : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ha' : 1 ≤ tick h i * a) (ha'' : tick h i * a ≤ 2) :
    wt i ≤ h * a ∧ a ≤ 2 * wt i ∧ tick h i * a ^ 2 ≤ 4 * wt i := by
  have hi : 0 < (i:ℝ) + 1 := by positivity
  have h' : a ≤ 2 * wt i := by
    unfold wt
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hi]
    unfold tick at ha''
    nlinarith [mul_le_mul_of_nonneg_right hh (mul_nonneg ha hi.le)]
  refine ⟨?_,h',?_⟩
  · unfold wt
    rw [div_le_iff₀ hi, mul_comm (h*a), ← mul_assoc]
    exact ha'
  · nlinarith [mul_le_mul_of_nonneg_right ha'' ha]

private lemma gridCost (h : ℝ) (hh : 1 ≤ h) (n : ℕ) (s : Finset ℝ)
    (hs : s ⊆ (Finset.range n).image (tick h)) (a : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ a t) (ha : ∀ t ≥ h, 1 ≤ t * a t ∧ t * a t ≤ 2) (B : ℝ) (hB : 0 ≤ B) :
    (∑ t ∈ s, t * a t ^ 2) ≤ 4 * totalW n ∧ (∑ t ∈ s, a t * B) ≤ 2 * B * totalW n := by
  have hp := zero_lt_one.trans_le hh
  have aux (t) (ht : t ∈ (Finset.range n).image (tick h)) : h ≤ t := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact tickLe hp i
  have key (i) := tickCost hh i _ (hn _) (ha _ (tickLe hp i)).1 (ha _ (tickLe hp i)).2
  constructor
  · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun t ht _ =>
      mul_nonneg (hp.le.trans (aux t ht)) (sq_nonneg (a t))))
    rw [Finset.sum_image (tickMono hp).injective.injOn, totalW, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (key i).2.2
  · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun t _ _ =>
      mul_nonneg (hn t) hB))
    rw [Finset.sum_image (tickMono hp).injective.injOn, totalW, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [mul_le_mul_of_nonneg_right (key i).2.1 hB]

private lemma gridBudget :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in
    ∀ (M : Type) [Field M] [NumberField M] [Places M] (C : Calendar M)
      (K : Gal(M/ℚ) → ℝ → ℝ → ℝ → ℝ), Frozen.Budget C K →
      ∀ (h B : ℝ) (m : ℝ → ℕ), 3 ≤ h → 0 ≤ B →
      (∀ t ≥ h, Allowed C.T t (m t) ∧ 1 ≤ t * amplitude t (m t) ∧ t * amplitude t (m t) ≤ 2) →
      (∀ t ≥ h, ∀ g, -B ≤ K g 0 (C.θ t (m t)) t) →
      ∀ (n : ℕ) (w : ℕ → Option Gal(M/ℚ)),
      (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
        occupied (fun a b => amplitude (tick h i) (m (tick h i)) * amplitude (tick h j) (m (tick h j)) *
          K (b*a⁻¹) (C.θ (tick h i) (m (tick h i))) (C.θ (tick h j) (m (tick h j)))
            (tick h j - tick h i)) (w i) (w j)) ≤
      ((C.C + 22) * 4 + 2 * B) * (1 + totalW n) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ C K hb h B m h3 hB hm ha n w
  have hh : 0 < h := by linarith
  let s := ((Finset.range n).filter (fun i => (w i).isSome)).image (tick h)
  have hi : s ⊆ (Finset.range n).image (tick h) :=
    Finset.image_mono (tick h) (Finset.filter_subset ..)
  have late (t) (ht : t ∈ s) : h ≤ t := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hi ht)
    exact tickLe hh i
  have sep : Calendar.Separate s := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hi hx)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hi hy)
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg _ e)) with hij|hji
    · rw [abs_sub_comm]
      exact (h3.trans (tickGap hh hij)).trans (le_abs_self _)
    exact (h3.trans (tickGap hh hji)).trans (le_abs_self _)
  let g := Function.extend (tick h) (fun i => (w i).getD 1) (fun _ => 1)
  have hg (i) : g (tick h i) = (w i).getD 1 := (tickMono hh).injective.extend_apply _ _ _
  have key := moving M C K hb s m g B (fun t ht => (hm t (late t ht)).1) sep
    (fun t ht => ha t (late t ht) (g t))
  have cost := gridCost h (by linarith) n s hi (fun t => amplitude t (m t))
    (fun _ => by unfold amplitude; positivity) (fun t ht => (hm t ht).2) B hB
  refine le_trans (gridSum n h hh w g hg (fun x y a b =>
    amplitude x (m x) * amplitude y (m y) *
    K (b*a⁻¹) (C.θ x (m x)) (C.θ y (m y)) (y-x))).le (le_trans key ?_)
  linarith [cost.2, C.pos, mul_le_mul_of_nonneg_left cost.1 (show 0 ≤ C.C + 22 by linarith [C.pos])]

private noncomputable def pairAvg {G : Type} [Fintype G] (F : G → G → ℝ)
    (p q : G → ℝ) : ℝ := ∑ a, ∑ b, p a * q b * F a b

private lemma weighted {G : Type} [Fintype G] (A : ℕ → ℝ) (F : ℕ → ℕ → G → G → ℝ)
    (h B P : ℝ) (hh : 0 < h) (hp : 0 < P)
    (ha : ∀ i, wt i ≤ h * A i)
    (hb : ∀ (n : ℕ) (w : ℕ → Option G),
      (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
        occupied (fun a b => A i * A j * F i j a b) (w i) (w j)) ≤ B * (1 + totalW n))
    (p : ℕ → G → ℝ) (hn : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a ≤ P) (n : ℕ) :
    (∑ j ∈ Finset.range n, wt j * ∑ i ∈ Finset.range j,
       wt i * pairAvg (F i j) (p i) (p j)) ≤ (h*P)^2 * B * (1 + totalW n) := by
  have hA (i) : 0 < A i := pos_of_mul_pos_right ((wtPos i).trans_le (ha i)) hh.le
  let q (i : ℕ) (g : G) := wt i * p i g / (h * P * A i)
  have qn (i g) : 0 ≤ q i g := div_nonneg (mul_nonneg (wtPos i).le (hn i g))
    (mul_pos (mul_pos hh hp) (hA i)).le
  have qs (i) : ∑ a, q i a ≤ 1 := by
    simp only [q, ← Finset.sum_div, ← Finset.mul_sum]
    rw [div_le_iff₀ (mul_pos (mul_pos hh hp) (hA i)), one_mul, mul_right_comm]
    exact mul_le_mul (ha i) (hs i) (Finset.sum_nonneg fun a _ => hn i a)
      (mul_pos hh (hA i)).le
  have e := randomPlan q qn qs (fun i j a b => A i * A j * F i j a b) n _ (hb n)
  rw [mul_assoc ((h * P)^2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e (sq_nonneg (h*P)))
  simp only [pairAvg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hi := hA i
  have hj := hA j
  unfold q
  field_simp

private noncomputable def row {G : Type} (C γ : ℝ) (φ : G → ℂ) (x : ℝ) (k : Fin 4)
    (a : G) : ℝ :=
  let z := φ a * phase (-γ) x
  ![C + z.re, C - z.re, C + z.im, C - z.im] k

private noncomputable def coeff {G : Type} (C γ : ℝ) (φ : G → ℂ)
    (x : ℝ) (a b : G) : ℂ :=
  4 * (C:ℂ)^2 + 2 * (φ b * starRingEnd ℂ (φ a)) * phase (-γ) x

private lemma rowBound {G : Type} (C γ : ℝ) (φ : G → ℂ) (x : ℝ) (k : Fin 4)
    (a : G) (h : ‖φ a‖ ≤ C) : 0 ≤ row C γ φ x k a ∧ row C γ φ x k a ≤ 2*C := by
  let z := φ a * phase (-γ) x
  have hn : ‖z‖ ≤ C := by unfold z; rw [norm_mul, phaseNorm, mul_one]; exact h
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hn)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
  change 0 ≤ ![C + z.re, C - z.re, C + z.im, C - z.im] k ∧
    ![C + z.re, C - z.re, C + z.im, C - z.im] k ≤ 2*C
  fin_cases k <;> simp <;> constructor <;> linarith

private lemma phaseDiff (ν x y : ℝ) :
    phase ν (y-x) = phase ν y * starRingEnd ℂ (phase ν x) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma rowPair {G : Type} (C γ : ℝ) (φ : G → ℂ) (x y : ℝ) (a b : G) :
    (∑ k, row C γ φ x k a * row C γ φ y k b) = (coeff C γ φ (y-x) a b).re := by
  have e : coeff C γ φ (y-x) a b = 4 * (C:ℂ)^2 +
      2 * ((φ b * phase (-γ) y) * starRingEnd ℂ (φ a * phase (-γ) x)) := by
    rw [coeff, phaseDiff, map_mul]
    ring
  rw [e, Fin.sum_univ_four]
  simp [row, Complex.mul_re, Complex.mul_im, pow_two]
  ring

private lemma rowSum {G : Type} [Fintype G] (C γ : ℝ) (φ : G → ℂ) (x y : ℝ)
    (F : G → G → ℝ) :
    ∑ k, pairAvg F (row C γ φ x k) (row C γ φ y k) =
      ∑ a, ∑ b, (coeff C γ φ (y-x) a b * (F a b : ℂ)).re := by
  unfold pairAvg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, rowPair, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private noncomputable def autocorr {G : Type} [Group G] [Fintype G]
    (φ : G → ℂ) (c : G) : ℂ := ∑ a, φ (c*a) * starRingEnd ℂ (φ a)

private noncomputable def multiplier {G : Type} [Group G] [Fintype G]
    (C γ : ℝ) (φ : G → ℂ) (x : ℝ) (c : G) : ℂ :=
  Fintype.card G * (4 * (C:ℂ)^2) + 2 * autocorr φ c * phase (-γ) x

private noncomputable def score {G : Type} [Group G] [Fintype G]
    (C γ : ℝ) (φ : G → ℂ) (x : ℝ) (K : G → ℝ) : ℝ :=
  (∑ c, multiplier C γ φ x c * (K c : ℂ)).re

private lemma scoreEq {G : Type} [Group G] [Fintype G] (C γ : ℝ) (φ : G → ℂ)
    (x y : ℝ) (K : G → ℝ) :
    (∑ k, pairAvg (fun a b => K (b*a⁻¹)) (row C γ φ x k) (row C γ φ y k)) =
      score C γ φ (y-x) K := by
  rw [rowSum, score, Complex.re_sum]
  have e (c : G) : multiplier C γ φ (y-x) c = ∑ a, coeff C γ φ (y-x) a (c*a) := by
    simp only [multiplier, coeff, autocorr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  simp_rw [e, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm (f := fun c a => (coeff C γ φ (y-x) a (c*a) * ↑(K c)).re)]
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun c => ?_
  simp only [show (Equiv.mulRight a) c = c * a from rfl, mul_inv_cancel_right]

private noncomputable def baseTerm {G : Type} [Fintype G] (C : ℝ) (θ : ℝ → G → ℂ) (t : ℝ) : ℂ :=
  (Fintype.card G * (4 * (C:ℂ)^2)) * (∑ c, θ t c) * Frozen.W 0 0 t

private noncomputable def signal {G : Type} [Group G] [Fintype G]
    (φ : G → ℂ) (θ : ℝ → G → ℂ) (t : ℝ) : ℂ :=
  2 * (∑ c, θ t c * autocorr φ c) * Frozen.W 0 0 t

private noncomputable def approxK {G : Type} (θ : ℝ → G → ℂ) (S : Finset ℝ) (c : G) (x : ℝ) :=
  ∑ t ∈ S, θ t c * Frozen.W 0 0 t * phase t x

private lemma decompose {G : Type} [Group G] [Fintype G] (C γ : ℝ) (φ : G → ℂ)
    (θ : ℝ → G → ℂ) (S : Finset ℝ) (x : ℝ) :
    (∑ c, multiplier C γ φ x c * approxK θ S c x) =
      polynomialAt S 0 (baseTerm C θ) x + polynomialAt S γ (signal φ θ) x := by
  simp only [approxK, Finset.mul_sum, polynomialAt]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : phase (t-γ) x = phase (-γ) x * phase t x := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [baseTerm, signal, sub_zero, e, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold multiplier
  ring

private lemma signalNeg {G : Type} [Group G] [Fintype G] (γ : ℝ)
    (θ : ℝ → G → ℂ) (φ : G → ℂ) (hq : (∑ c, θ γ c * autocorr φ c).re < 0) :
    (signal φ θ γ).re < 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  have hn : Frozen.shape 0 γ ≠ 0 := bandMellin_ne_zero (by norm_num) (by norm_num)
  have hp := Complex.normSq_pos.mpr hn
  rw [signal, Frozen.W, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, mul_zero, sub_zero]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hq) hp

private lemma atSmall {G : Type} [Fintype G] (θ : ℝ → G → ℂ) (S : Finset ℝ) (ε : ℝ)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : G, ∀ u v : ℝ, |u| < δ → |v| < δ →
      ∀ x : ℝ, ‖approxK θ S c x - ∑ t ∈ S, θ t c * Frozen.W u v t * phase t x‖ ≤ ε :=
  open Filter Topology OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  let d (c : G) (a : ℝ × ℝ) :=
    ∑ t ∈ S, ‖θ t c * Frozen.W 0 0 t - θ t c * Frozen.W a.1 a.2 t‖
  have ev : ∀ᶠ a in nhds ((0,0) : ℝ × ℝ), ∀ c : G, d c a < ε := by
    apply eventually_all.mpr
    intro c
    have h : ContinuousAt (d c) ((0,0) : ℝ × ℝ) := by
      unfold ContinuousAt d
      apply tendsto_finsetSum
      intro t _
      have hshape : ContinuousAt (fun u => Frozen.shape u t) 0 :=
        continuousAt_bandMellin _
      have hu : ContinuousAt (fun a : ℝ × ℝ => Frozen.shape a.1 t) (0,0) :=
        hshape.comp_of_eq (show ContinuousAt (@Prod.fst ℝ ℝ) (0,0) from continuousAt_fst) rfl
      have hv : ContinuousAt (fun a : ℝ × ℝ => Frozen.shape a.2 t) (0,0) :=
        hshape.comp_of_eq (show ContinuousAt (@Prod.snd ℝ ℝ) (0,0) from continuousAt_snd) rfl
      unfold Frozen.W
      exact (continuousAt_const.sub (continuousAt_const.mul
        ((Complex.continuous_conj.continuousAt.comp hu).mul hv))).norm
    exact h.eventually (gt_mem_nhds (by simpa [d] using he))
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,hd,fun c u v hu hv x => ?_⟩
  have e := h (y := (u,v)) (by
    simpa [Prod.dist_eq, Real.dist_eq] using And.intro hu hv) c
  rw [approxK, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ e.le)
  unfold d
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← sub_mul, norm_mul, phaseNorm, mul_one]

private lemma smallApprox {G : Type} [Fintype G] (K : G → ℝ → ℝ → ℝ → ℝ)
    (θ : ℝ → G → ℂ) (hu : Frozen.Uniform K θ) (A : Finset ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ (S : Finset ℝ) (H B : ℝ), 0 ∈ S ∧ A ⊆ S ∧ 0 ≤ B ∧
      ∀ (c : G) (u v x : ℝ), u ∈ Set.Icc (0:ℝ) (1/100) → v ∈ Set.Icc (0:ℝ) (1/100) →
      u ≤ Real.exp (-5*H) → v ≤ Real.exp (-5*H) → H ≤ x →
      ‖(K c u v x : ℂ) + approxK θ S c x‖ ≤ ε ∧ -B ≤ K c u v x :=
  open Filter Topology in by
  obtain ⟨S,X,h0,ha,_,_,hs⟩ := hu.2 A (ε/2) (half_pos he)
  obtain ⟨δ,hd,hδ⟩ := atSmall θ S (ε/2) (half_pos he)
  have ht : Tendsto (fun t : ℝ => Real.exp (-5*t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  obtain ⟨H,hX,hH⟩ := ((eventually_ge_atTop X).and (ht.eventually (gt_mem_nhds hd))).exists
  let L (c : G) := ∑ t ∈ S, ‖θ t c * Frozen.W 0 0 t‖
  have hn (c) : 0 ≤ L c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨S,H,ε + ∑ c, L c, h0, ha, add_nonneg he.le (Finset.sum_nonneg fun c _ => hn c),
    fun c u v x h1 h2 h3 h4 h5 => ?_⟩
  have h6 := hδ c u v (by rw [abs_of_nonneg h1.1]; exact h3.trans_lt hH)
    (by rw [abs_of_nonneg h2.1]; exact h4.trans_lt hH) x
  have h7 : ‖(K c u v x : ℂ) + approxK θ S c x‖ ≤ ε := by
    have h8 := hs c u v x h1 h2 (hX.trans h5)
    have h9 := (norm_add_le _ _).trans (add_le_add h8 h6)
    simp only [phase, add_add_sub_cancel, add_halves] at h9
    exact h9
  refine ⟨h7, ?_⟩
  have hb : ‖approxK θ S c x‖ ≤ ∑ g, L g := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (Finset.single_le_sum (f := L)
      (fun g _ => hn g) (Finset.mem_univ c)))
    exact Finset.sum_le_sum fun t _ => by rw [norm_mul, phaseNorm, mul_one]
  have key := (norm_sub_le _ _).trans (add_le_add h7 hb)
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at key
  exact (abs_le.mp key).1

private lemma scoreError {G : Type} [Group G] [Fintype G] (C γ : ℝ) (φ : G → ℂ)
    (θ : ℝ → G → ℂ) (δ : ℝ) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : Finset ℝ) (x : ℝ) (K : G → ℝ),
      (∀ c, ‖(K c : ℂ) + approxK θ S c x‖ ≤ ε) →
      -δ ≤ score C γ φ x K + (polynomialAt S 0 (baseTerm C θ) x +
          polynomialAt S γ (signal φ θ) x).re := by
  let b (c : G) := ‖(Fintype.card G : ℂ) * (4 * (C:ℂ)^2)‖ + ‖2 * autocorr φ c‖
  let L := ∑ c, b c
  have hb (c) : 0 ≤ b c := by unfold b; positivity
  have hl : 0 ≤ L := Finset.sum_nonneg fun c _ => hb c
  let ε := δ / (1+L)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,fun S x K hk => ?_⟩
  rw [score, ← decompose, ← Complex.add_re, ← Finset.sum_add_distrib]
  apply (abs_le.mp (le_trans (Complex.abs_re_le_norm _) (le_trans (norm_sum_le _ _) ?_))).1
  calc
    _ ≤ ∑ c, b c * ε := by
      apply Finset.sum_le_sum
      intro c _
      rw [← mul_add, norm_mul]
      refine mul_le_mul ?_ (hk c) (norm_nonneg _) (hb c)
      unfold multiplier b
      apply (norm_add_le _ _).trans
      rw [norm_mul (2 * _), phaseNorm, mul_one]
    _ = L * ε := (Finset.sum_mul ..).symm
    _ ≤ δ := by
      calc
        _ ≤ (1+L) * ε := mul_le_mul_of_nonneg_right (by linarith) he.le
        _ = δ := mul_div_cancel₀ _ (by positivity : (1:ℝ)+L ≠ 0)

private noncomputable def gapTime (h : ℝ) (i j : ℕ) : ℝ := tick h j - tick h i
private noncomputable def accumulated (F : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, wt i * F i j

private lemma avgScore {G : Type} [Group G] [Fintype G]
    (K : ℕ → ℕ → G → ℝ) (A : ℕ → ℝ) (h B : ℝ)
    (hh : 0 < h) (ha : ∀ i, wt i ≤ h * A i)
    (hb : ∀ (n : ℕ) (w : ℕ → Option G),
      (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
        occupied (fun a b => A i * A j * K i j (b*a⁻¹)) (w i) (w j)) ≤ B * (1 + totalW n))
    (C γ : ℝ) (φ : G → ℂ) (hc : 0 < C) (hφ : ∀ a, ‖φ a‖ ≤ C) :
    ∃ E : ℝ, ∀ n, (∑ j ∈ Finset.range n,
      wt j * accumulated (fun i k => score C γ φ (gapTime h i k) (K i k)) j) ≤ E * (1 + totalW n) := by
  let p := fun k i => row C γ φ (tick h i) k
  let P := (Fintype.card G : ℝ) * (2*C)
  have hp : 0 < P := by unfold P; positivity
  have hr (k : Fin 4) (i) : ∑ a, p k i a ≤ P := by
    calc
      _ ≤ ∑ _ : G, 2*C := Finset.sum_le_sum fun a _ => (rowBound C γ φ _ _ _ (hφ a)).2
      _ = P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let F := fun i j (a b : G) => K i j (b*a⁻¹)
  refine ⟨∑ _ : Fin 4, (h*P)^2 * B, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => weighted A F h B P hh hp ha hb (p k)
      (fun i a => (rowBound C γ φ _ _ _ (hφ a)).1) (hr k) n))
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (wt i * ·) (scoreEq C γ φ (tick h i) (tick h j) (K i j)).symm

private lemma scoreGrows (h γ δ : ℝ) (S : Finset ℝ) (a b : ℝ → ℂ)
    (h0 : 0 ∈ S) (hg : γ ∈ S) (ha : a 0 = 0) (hb : (b γ).re + δ < 0)
    (hav : ∀ t ∈ S, t ≠ 0 → phase t (-h) ≠ 1)
    (hav' : ∀ t ∈ S, t-γ ≠ 0 → phase (t-γ) (-h) ≠ 1)
    (F : ℕ → ℕ → ℝ)
    (hf : ∀ i j, i < j → -δ ≤ F i j +
      (polynomialAt S 0 a (gapTime h i j) + polynomialAt S γ b (gapTime h i j)).re) :
    Filter.Tendsto (accumulated F) Filter.atTop Filter.atTop :=
  open Filter in by
  have hav0 : ∀ t ∈ S, t-0 ≠ 0 → phase (t-0) (-h) ≠ 1 := by simpa using hav
  obtain ⟨C,hC⟩ := modeBound S h 0 a h0 hav0
  obtain ⟨D,hD⟩ := modeBound S h γ b hg hav'
  have hneg : 0 < -((b γ).re + δ) := neg_pos.mpr hb
  have hw : Tendsto totalW atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine tendsto_atTop.2 fun L => ?_
  filter_upwards [hw.eventually (eventually_ge_atTop ((L+C+D) / -((b γ).re + δ)))] with j hj
  rw [div_le_iff₀ hneg] at hj
  have e := (Complex.re_le_norm _).trans (hC j)
  have e' := (Complex.re_le_norm _).trans (hD j)
  rw [ha,mul_zero,sub_zero] at e
  simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at e e'
  have f := Finset.sum_le_sum (s := Finset.range j) (fun i hi =>
    mul_le_mul_of_nonneg_left (hf i j (Finset.mem_range.mp hi)) (wtPos i).le)
  simp only [Complex.add_re, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, gapTime] at f
  unfold accumulated
  unfold totalW at *
  linarith only [hj,e,e',f]

private lemma selection : Frozen.Selection :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  intro M _ _ _ _ cal K θ hbudget hu h0 γ φ
  classical
  by_contra! hq
  have hneg := signalNeg γ θ φ hq
  let δ := -(signal φ θ γ).re / 2
  have hd : 0 < δ := by unfold δ; linarith
  let C := 1 + ∑ a, ‖φ a‖
  have hc : 0 < C := by unfold C; positivity
  have hc' (a) : ‖φ a‖ ≤ C := by
    have e := Finset.single_le_sum (f := fun g => ‖φ g‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
    unfold C
    linarith
  obtain ⟨ε,he,herr⟩ := scoreError C γ φ θ δ hd
  obtain ⟨S,H,B,hs,ha,hB,ht⟩ := smallApprox K θ hu {γ} ε he
  obtain ⟨H',m,hm⟩ := rounded cal.T
  obtain ⟨h,hh,avoid⟩ := avoidModes (S ∪ S.image (fun t => t-γ)) (max 3 (max H H'))
  have h3 := (le_max_left _ _).trans hh.le
  have hH : H ≤ h := (le_max_left _ _).trans ((le_max_right _ _).trans hh.le)
  have hH' : H' ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans hh.le)
  have hp : 0 < h := by linarith
  have hlate (t : ℝ) (hlt : h ≤ t) := hm t (hH'.trans hlt)
  let u (t) := cal.θ t (m t)
  have hsml (t) : u t ∈ Set.Icc (0:ℝ) (1/100) := (cal.w t (m t)).small
  have htiny (t : ℝ) (hlt : h ≤ t) : u t ≤ Real.exp (-5*H) :=
    (cal.theta (hlate t hlt).1).2.le.trans
      (Real.exp_le_exp.mpr (by linarith [hH.trans hlt]))
  have anchor (t : ℝ) (hlt : h ≤ t) (g) : -B ≤ K g 0 (cal.θ t (m t)) t :=
    (ht g 0 (u t) t ⟨le_rfl,by norm_num⟩ (hsml t) (Real.exp_pos _).le
      (htiny t hlt) (hH.trans hlt)).2
  let J (i j : ℕ) (g : Gal(M/ℚ)) := K g (u (tick h i)) (u (tick h j)) (gapTime h i j)
  let A (i : ℕ) := amplitude (tick h i) (m (tick h i))
  have hw (i) : wt i ≤ h * A i :=
    (tickCost (by linarith : 1 ≤ h) i (A i) (by unfold A amplitude; positivity)
      (hlate _ (tickLe hp i)).2.1 (hlate _ (tickLe hp i)).2.2).1
  obtain ⟨E,hE⟩ := avgScore J A h _ hp hw
    (gridBudget M cal K hbudget h B m h3 hB hlate anchor) C γ φ hc hc'
  apply harmContradiction _ E hE
  apply scoreGrows h γ δ S (baseTerm C θ) (signal φ θ) hs (ha (Finset.mem_singleton_self _))
  · simp [baseTerm,h0]
  · unfold δ
    linarith
  · exact fun t ht => avoid t (Finset.mem_union_left _ ht)
  · exact fun t ht => avoid _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
  · intro i j hij
    exact herr S (gapTime h i j) (J i j) fun c =>
      (ht c _ _ _ (hsml _) (hsml _) (htiny _ (tickLe hp i)) (htiny _ (tickLe hp j))
        (hH.trans (tickGap hp hij))).1

private lemma assemble (expand : Frozen.Expansion) (select : Frozen.Selection) :
    Frozen.Primary :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands in by
  refine ⟨law, bridge, poles, account, expand, select, ?_⟩
  intro M _ _ _ D h0
  let places : Places M := Classical.choice (Places.nonempty M)
  obtain ⟨C⟩ := Calendar.exists_calendar M
  exact select M C _ D.aevalIdentity_4 (account M C).1
    (expand _ _ (ZeroFreeHalfPlane.primeConditionPrimeDiscr M) D) h0

private def widths : Set ℝ := Set.Icc 0 (1/100)

private lemma widthAbs {u : ℝ} (hu : u ∈ widths) : |u| ≤ 1/100 :=
  (abs_of_nonneg hu.1).trans_le hu.2

private lemma bandLap :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      ArtinLSeries.EVariationOnBoundedVariationOnTheory in
    ∀ {G : Type} (g : G) {u y T : ℝ}, u ∈ widths → 1 ≤ y → y+1 ≤ T → ∀ z : ℂ,
      cexpInProof_6 T (unitBand u y g g) z =
        Complex.exp (z * y) * bandMellin u (1/2+z) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 MeasureTheory
    ArtinLSeries.EVariationOnBoundedVariationOnTheory in by
  intro g u y T hu hy ht z
  rw [cexpInProof_6, intervalIntegral.integral_of_le (by linarith : 0 ≤ T),
    ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [bandSupp g u y T hu hy ht g x hx, Complex.ofReal_zero, zero_mul]),
    ← integral_add_right_eq_self (fun x : ℝ => (unitBand u y g g x : ℂ) * Complex.exp (z*x)) y,
    bandMellin, ← integral_const_mul, ← integral_indicator (show MeasurableSet (bandSet u) from measurableSet_Ioo)]
  congr 1
  funext x
  rw [unitBand_self, add_sub_cancel_right]
  by_cases hx : x ∈ bandSet u
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [hx]

private lemma goodBand :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 ArtinLSeries in
    ∀ {G : Type} (g : G) {u y T : ℝ}, u ∈ widths → 1 ≤ y → y+1 ≤ T →
      ContDiffHasCompactSupportCondition T (unitBand u y g) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  intro g u y T hu hy ht h
  have hb := unitBand_bvTest u y g
  exact ⟨hb.measurable h, (hb.bv h).mono (Set.subset_univ _), bandSupp g u y T hu hy ht h⟩

private lemma addGood {G : Type} {F H : G → ℝ → ℝ} {T : ℝ}
    (b : OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BVTest (F+H))
    (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F)
    (hH : ArtinLSeries.ContDiffHasCompactSupportCondition T H) :
    ArtinLSeries.ContDiffHasCompactSupportCondition T (F+H) := by
  intro g
  refine ⟨(hF g).1.add (hH g).1, (b.bv g).mono (Set.subset_univ _), ?_⟩
  intro u hu
  simp [(hF g).2.2 u hu, (hH g).2.2 u hu]

private lemma lapAdd {G : Type} {F H : G → ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F)
    (hH : ArtinLSeries.ContDiffHasCompactSupportCondition T H) (g : G) (z : ℂ) :
    open ArtinLSeries.EVariationOnBoundedVariationOnTheory in
    cexpInProof_6 T ((F+H) g) z = cexpInProof_6 T (F g) z + cexpInProof_6 T (H g) z :=
  open ArtinLSeries.EVariationOnBoundedVariationOnTheory MeasureTheory
    ArtinLSeries.EVariationOnBoundedVariationOnTheory.IntegrableOnExpMulComplexIicTheory in by
  have hint (A : G → ℝ → ℝ) (hA : ArtinLSeries.ContDiffHasCompactSupportCondition T A) :
      IntervalIntegrable (fun u : ℝ => (A g u : ℂ) * Complex.exp (z*u)) volume 0 T := by
    apply IntervalIntegrable.mul_continuousOn _ (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
    apply IntegrableOn.ofReal
    obtain ⟨M,hm⟩ := iccLeM ht.le (hA g).2.1
    exact Measure.integrableOn_of_bounded (M := M) measure_Icc_lt_top.ne
      (hA g).1.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun x hx => (Real.norm_eq_abs _).trans_le (hm x hx)))
  simp only [cexpInProof_6, Pi.add_apply, Complex.ofReal_add, add_mul]
  exact intervalIntegral.integral_add (hint _ hF) (hint _ hH)

private lemma lapSingle {G : Type} (g a : G) [DecidableEq G] {u y T : ℝ}
    (hu : u ∈ widths) (hy : 1 ≤ y) (ht : y+1 ≤ T) (z : ℂ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
      ArtinLSeries.EVariationOnBoundedVariationOnTheory in
    cexpInProof_6 T (unitBand u y g a) z =
      if a = g then Complex.exp (z * y) * bandMellin u (1/2+z) else 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
    ArtinLSeries.EVariationOnBoundedVariationOnTheory in by
  by_cases he : a = g
  · rw [he, ite_eq_left rfl, bandLap g hu hy ht]
  · simp [unitBand_eq_zero _ _ he, he, cexpInProof_6]

private noncomputable def mass {G : Type} [Fintype G] (T : ℝ)
    (F : G → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑ a : G, ∫ y in (0 : ℝ)..T, F a y * Real.exp (r*y)

private lemma massLap {G : Type} [Fintype G] (T : ℝ) (F : G → ℝ → ℝ) (r : ℝ) :
    open ArtinLSeries.EVariationOnBoundedVariationOnTheory in
    (mass T F r : ℂ) = ∑ a, cexpInProof_6 T (F a) r :=
  open ArtinLSeries.IntegralConjReToComplexTheory in by
  simp only [mass, Complex.ofReal_sum, cexpEqExp_16]

private lemma massCont {G : Type} [Group G] [Fintype G] {F : G → ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F) : Continuous (mass T F) :=
  open ArtinLSeries.EVariationOnBoundedVariationOnTheory.IntegrableOnExpMulComplexIicTheory in by
  have e : mass T F = fun r => ((mass T F r : ℂ)).re := by ext; simp
  rw [e]
  simp_rw [massLap]
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ fun a _ => (continuousCexp_4 ht hF a).comp
    Complex.continuous_ofReal

private lemma massAdd {G : Type} [Fintype G] {F H : G → ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F)
    (hH : ArtinLSeries.ContDiffHasCompactSupportCondition T H) (r : ℝ) :
    mass T (F+H) r = mass T F r + mass T H r := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, massLap, lapAdd ht hF hH, Finset.sum_add_distrib]

private lemma bandMass {G : Type} [Fintype G] (g : G) {u y T : ℝ}
    (hu : u ∈ widths) (hy : 1 ≤ y) (ht : y+1 ≤ T) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    mass T (unitBand u y g) (-(1/2)) = Real.exp (-y/2) * Frozen.massD u ∧
    mass T (unitBand u y g) (1/2) = Real.exp (y/2) * Frozen.ell u :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 MeasureTheory in by
  classical
  have e (r : ℝ) : (mass T (unitBand u y g) r : ℂ) =
      Complex.exp (r*y) * bandMellin u (1/2+r) := by
    simp [massLap, lapSingle g _ hu hy ht]
  have hp : 0 < 1-u := by linarith [hu.2]
  have hq : 0 < 3/2+u := by linarith [hu.1]
  constructor
  · apply Complex.ofReal_injective
    rw [e, bandMellin_eq (widthAbs hu) (by push_cast; norm_num)]
    have h (x : ℝ) (hx : 0 < x) : Complex.exp (-↑(Real.log x)) = ((x:ℂ))⁻¹ := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx]
    push_cast
    rw [show (1:ℂ)/2 + -(1/2) - 1 = -1 by ring, neg_one_mul, neg_one_mul, h _ hq, h _ hp,
      Frozen.massD]
    push_cast
    ring_nf
  · apply Complex.ofReal_injective
    rw [e, bandMellin_interval (widthAbs hu), Frozen.ell, Real.log_div hq.ne' hp.ne']
    push_cast
    rw [show (1:ℂ)/2 + 1/2 - 1 = 0 by ring]
    simp only [zero_mul, Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring_nf

private noncomputable def smoothQ {G : Type} [Group G] [Fintype G] (sh : G → ℕ → ℝ)
    (T : ℝ) (F : G → ℝ → ℝ) (d : ℝ) : ℝ :=
  ArtinLSeries.iicExp sh 0 T d (ArtinLSeries.expInProof_33 F) -
    mass T F (-(1/2-d)) * mass T F (1/2-d) / Fintype.card G

private lemma smoothCont {G : Type} [Group G] [Fintype G] (sh : G → ℕ → ℝ)
    {T : ℝ} {F : G → ℝ → ℝ} (ht : 0 < T)
    (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F) :
    Continuous (smoothQ sh T F) := by
  have hc := massCont ht hF
  unfold smoothQ ArtinLSeries.iicExp
  apply Continuous.sub
  · refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun j _ =>
      Continuous.mul ?_ continuous_const
    fun_prop
  · exact ((hc.comp (by fun_prop : Continuous fun d : ℝ => -(1/2-d))).mul
      (hc.comp (by fun_prop : Continuous fun d : ℝ => 1/2-d))).div_const _

private noncomputable def smoothJ {G : Type} [Group G] [Fintype G] (sh : G → ℕ → ℝ)
    (c : G) (u v x d : ℝ) : ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
  let U := unitBand u 1 (1:G)
  let V := unitBand v (1+x) c
  smoothQ sh (x+2) (U+V) d - smoothQ sh (x+2) U d - smoothQ sh (x+2) V d

private lemma smoothLimit {G : Type} [Group G] [Fintype G] (sh : G → ℕ → ℝ)
    (c : G) {u v x : ℝ} (hu : u ∈ widths) (hv : v ∈ widths) (hx : 0 ≤ x) :
    Filter.Tendsto (smoothJ sh c u v x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Frozen.J sh c u v x)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  have ht : 0 < x+2 := by linarith
  have hU := goodBand (1:G) hu (le_refl 1) (by linarith : 1+1 ≤ x+2)
  have hV := goodBand c hv (by linarith : 1 ≤ 1+x) (by linarith : 1+x+1 ≤ x+2)
  have hUV := addGood ((unitBand_bvTest ..).add (unitBand_bvTest ..)) hU hV
  have hc : Continuous (smoothJ sh c u v x) :=
    ((smoothCont sh ht hUV).sub (smoothCont sh ht hU)).sub (smoothCont sh ht hV)
  suffices e : Frozen.J sh c u v x = smoothJ sh c u v x 0 by
    rw [e]
    exact hc.continuousAt.continuousWithinAt
  have hA := bandMass (1:G) hu (le_refl 1) (by linarith : 1+1 ≤ x+2)
  have hB := bandMass c hv (by linarith : 1 ≤ 1+x) (by linarith : 1+x+1 ≤ x+2)
  simp only [smoothJ, smoothQ, sub_zero, massAdd ht hU hV, hA.1, hA.2, hB.1, hB.2,
    Frozen.J, Frozen.growTerm, Frozen.decayTerm]
  rw [show x/2 = -1/2+(1+x)/2 by ring, show -x/2 = 1/2 + -(1+x)/2 by ring,
    Real.exp_add, Real.exp_add]
  ring

private noncomputable def quad {G : Type} [Group G] [Fintype G] (T : ℝ)
    (a : G → ℂ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  open ArtinLSeries.EVariationOnBoundedVariationOnTheory in
  (∑ σ, a σ * cexpInProof_7 T F σ (t * Complex.I)).re

private lemma quadOne {G : Type} [Group G] [Fintype G] (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    quad T (fun _ => 1) F t = ‖∑ g, ArtinLSeries.cexpInProof_4 T (F g) t‖ ^ 2 :=
  open ArtinLSeries.IntegralConjReToComplexTheory in by
  simp only [quad, one_mul, cexpIdentity_18, Complex.ofReal_re]

private lemma quadCoef {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (k : D.idx) (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    quad T (fun g => D.coef g k) F t = (D.conjIdentity T k F F t).re :=
  open ArtinLSeries.IntegralConjReToComplexTheory in by
  rw [quad, coefEqConjIdentity]

private noncomputable def bil {G : Type} [Group G] [Fintype G] (a A B : G → ℂ) : ℂ :=
  ∑ g, a g * ∑ b, A (g*b) * starRingEnd ℂ (B b)

private noncomputable def ft {G : Type} (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) (g : G) : ℂ :=
  ArtinLSeries.cexpInProof_4 T (F g) t

private lemma quadBil {G : Type} [Group G] [Fintype G] (T : ℝ)
    (a : G → ℂ) (F : G → ℝ → ℝ) (t : ℝ) :
    quad T a F t = (bil a (ft T F t) (ft T F t)).re :=
  open ArtinLSeries.IntegralConjReToComplexTheory
    ArtinLSeries.EVariationOnBoundedVariationOnTheory in by
  simp only [quad, bil, ft, cexpInProof_7, cexpIdentity_47, cexpEqStarRingEnd]

private lemma ftSingle {G : Type} [DecidableEq G] (g : G) {u y T : ℝ}
    (hu : u ∈ widths) (hy : 1 ≤ y) (ht : y+1 ≤ T) (t : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    ft T (unitBand u y g) t = fun h => if h = g then phase t y * Frozen.shape u t else 0 :=
  open ArtinLSeries.IntegralConjReToComplexTheory in by
  funext h
  rw [ft, ← cexpIdentity_47, lapSingle g h hu hy ht]
  simp only [phase, Frozen.shape, Complex.ofReal_mul, mul_right_comm (t:ℂ) Complex.I y]

private lemma bilSingle {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : G → ℂ) (g h : G) (A B : ℂ) :
    bil a (fun b => if b = g then A else 0) (fun b => if b = h then B else 0) =
      a (g*h⁻¹) * (A * starRingEnd ℂ B) := by
  simp [bil, apply_ite (starRingEnd ℂ), mul_ite, ← eq_mul_inv_iff_mul_eq]

private lemma bilPolar {G : Type} [Group G] [Fintype G] (a A B : G → ℂ) :
    (bil a (A+B) (A+B)).re - (bil a A A).re - (bil a B B).re =
      (bil a B A + bil a A B).re := by
  have e : bil a (A+B) (A+B) - bil a A A - bil a B B = bil a B A + bil a A B := by
    simp only [bil, Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [← e, Complex.sub_re, Complex.sub_re]

private noncomputable def probeReal (a : ℂ) (u v x t : ℝ) : ℝ :=
  (a * Frozen.W u v t * phase t x).re

private lemma quadCross {G : Type} [Group G] [Fintype G] (a : G → ℂ)
    (ha : ∀ g, a g⁻¹ = starRingEnd ℂ (a g)) (c : G) {u v x : ℝ}
    (hu : u ∈ widths) (hv : v ∈ widths) (hx : 0 ≤ x) (t : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    let U := unitBand u 1 (1:G)
    let V := unitBand v (1+x) c
    quad (x+2) a (U+V) t - quad (x+2) a U t - quad (x+2) a V t =
      2 * probeReal (a c) u v x t :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 ArtinLSeries.IntegralConjReToComplexTheory in by
  classical
  intro U V
  have ht : 0 < x+2 := by linarith
  have hU := goodBand (1:G) hu (le_refl 1) (by linarith : 1+1 ≤ x+2)
  have hV := goodBand c hv (by linarith : 1 ≤ 1+x) (by linarith : 1+x+1 ≤ x+2)
  have e : ft (x+2) (U+V) t = ft (x+2) U t + ft (x+2) V t := by
    funext b
    simp only [ft, Pi.add_apply, ← cexpIdentity_47]
    exact lapAdd ht hU hV b _
  rw [quadBil, quadBil, quadBil, e, bilPolar]
  dsimp only [U,V]
  rw [ftSingle _ hu le_rfl (by linarith), ftSingle _ hv (by linarith) (by linarith),
    bilSingle, bilSingle, inv_one, mul_one, one_mul, ha]
  let z := a c * Frozen.W u v t * phase t x
  have he : phase t x = phase t (1+x) * starRingEnd ℂ (phase t 1) := by
    simpa using phaseDiff t 1 (1+x)
  have h (w : ℂ) : (w + starRingEnd ℂ w).re = 2 * w.re := by simp; ring
  rw [probeReal, ← h]
  congr 1
  rw [he, Frozen.W]
  simp only [map_mul, Complex.conj_conj]
  ring

private noncomputable def poleK (d t : ℝ) : ℝ :=
  ((1/2 + (d:ℂ) + t*Complex.I - 1)⁻¹).re

private lemma intOne {G : Type} [Group G] [Fintype G] {T d : ℝ} {F : G → ℝ → ℝ}
    (ht : 0 < T) (hd : d ≤ 1/4) (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F) :
    MeasureTheory.Integrable (fun t => poleK d t * quad T (fun _ => 1) F t) :=
  open ArtinLSeries.EVariationOnBoundedVariationOnTheory
    ArtinLSeries.IntegralConjReToComplexTheory Complex MeasureTheory in by
  have hi (g : G) : Integrable fun t : ℝ =>
      cexpInProof_7 T F g (t*I) / (1/2 + (d:ℂ) - 1 + t*I) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] using
      (integrableEqCexp_2 ht hF g (b := 1/2+d) (c0 := 1/2+d) (c1 := 2)
        (by linarith) (by norm_num)).2.1
  apply (integrable_finsetSum Finset.univ fun g _ => hi g).re.congr
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [RCLike.re_to_complex, ← Finset.sum_div, cexpIdentity_18, div_eq_mul_inv,
    Complex.re_ofReal_mul, quadOne, poleK, mul_comm]
  ring_nf

private lemma intCoef {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (k : D.idx) {T d : ℝ} {F : G → ℝ → ℝ}
    (ht : 0 < T) (hd : 0 < d) (hd1 : d ≤ 1/4) (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F) :
    MeasureTheory.Integrable (fun t => D.expBound k d t * quad T (fun g => D.coef g k) F t) :=
  open ArtinLSeries.EVariationOnBoundedVariationOnTheory
    ArtinLSeries.IntegralConjReToComplexTheory Complex MeasureTheory in by
  have hi (g : G) : Integrable fun t : ℝ =>
      cexpInProof_7 T F g (t*I) * logDeriv (D.fn k) (1/2 + (d:ℂ) + t*I) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] using integrableGtCexp D ht hd hd1 hF g k (c := 1/2+d) le_rfl (by linarith)
  apply (integrable_finsetSum Finset.univ fun g _ => (hi g).const_mul (D.coef g k)).re.congr
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [RCLike.re_to_complex, ← mul_assoc, ← Finset.sum_mul, coefEqConjIdentity,
    Complex.mul_re, conjIdentityEqZero, zero_mul, sub_zero, quadCoef]
  exact mul_comm _ _

private noncomputable def intQ {G : Type} [Group G] [Fintype G] (L : ℝ → ℝ) (T : ℝ)
    (a : G → ℂ) (F : G → ℝ → ℝ) : ℝ := ∫ t, L t * quad T a F t

private noncomputable def wave (L : ℝ → ℝ) (a : ℂ) (u v x : ℝ) : ℝ :=
  ∫ t, L t * probeReal a u v x t

private lemma formQ {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (hs : ZeroFreeHalfPlane.PrimeCondition_3 sh)
    {T d : ℝ} {F : G → ℝ → ℝ} (ht : 0 < T) (hd : 0 < d) (hd1 : d ≤ 1/4)
    (hF : ArtinLSeries.ContDiffHasCompactSupportCondition T F) :
    smoothQ sh T F d = 1 / (2 * Real.pi) *
      (intQ (poleK d) T (fun _ => 1) F / Fintype.card G -
        ∑ k, intQ (D.expBound k d) T (fun g => D.coef g k) F) :=
  open ArtinLSeries MeasureTheory in by
  rw [smoothQ, D.iicExpEqExp hs ht hd hd1 hF]
  simp only [intQ, quadOne, quadCoef, MatrixInProof_3.expBoundConjIdentity,
    poleK, integral_div, mass, neg_mul]
  ring

private lemma polarInt {G : Type} [Group G] [Fintype G] (L : ℝ → ℝ)
    (a : G → ℂ) (ha : ∀ g, a g⁻¹ = starRingEnd ℂ (a g)) (c : G) {u v x : ℝ}
    (hu : u ∈ widths) (hv : v ∈ widths) (hx : 0 ≤ x)
    (hi : ∀ F : G → ℝ → ℝ, ArtinLSeries.ContDiffHasCompactSupportCondition (x+2) F →
      MeasureTheory.Integrable fun t => L t * quad (x+2) a F t) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in
    let U := unitBand u 1 (1:G)
    let V := unitBand v (1+x) c
    intQ L (x+2) a (U+V) - intQ L (x+2) a U - intQ L (x+2) a V =
      2 * wave L (a c) u v x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 MeasureTheory in by
  intro U V
  have hU := goodBand (1:G) hu (le_refl 1) (by linarith : 1+1 ≤ x+2)
  have hV := goodBand c hv (by linarith : 1 ≤ 1+x) (by linarith : 1+x+1 ≤ x+2)
  have hUV := addGood ((unitBand_bvTest ..).add (unitBand_bvTest ..)) hU hV
  unfold intQ wave
  rw [← integral_sub (hi _ hUV) (hi _ hU),
    ← integral_sub (f := fun t => L t * quad (x+2) a (U+V) t - L t * quad (x+2) a U t) ((hi _ hUV).sub (hi _ hU)) (hi _ hV), ← integral_const_mul]
  congr 1
  funext t
  rw [← mul_sub, ← mul_sub, quadCross a ha c hu hv hx]
  ring

private lemma polarizedBand {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (hs : ZeroFreeHalfPlane.PrimeCondition_3 sh)
    (c : G) {u v x d : ℝ} (hu : u ∈ widths) (hv : v ∈ widths)
    (hx : 0 ≤ x) (hd : 0 < d) (hd1 : d ≤ 1/4) :
    smoothJ sh c u v x d = 1 / Real.pi *
      (wave (poleK d) 1 u v x / Fintype.card G -
        ∑ k, wave (D.expBound k d) (D.coef c k) u v x) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  have ht : 0 < x+2 := by linarith
  have hU := goodBand (1:G) hu (le_refl 1) (by linarith : 1+1 ≤ x+2)
  have hV := goodBand c hv (by linarith : 1 ≤ 1+x) (by linarith : 1+x+1 ≤ x+2)
  have hUV := addGood ((unitBand_bvTest ..).add (unitBand_bvTest ..)) hU hV
  have hp := polarInt (poleK d) (fun _ => 1) (fun _ => (map_one _).symm)
    c hu hv hx (fun _ => intOne ht hd1)
  have hk (k : D.idx) := polarInt (D.expBound k d) (fun g => D.coef g k)
    (fun g => D.hCoefEqStarRingEnd g k) c hu hv hx (fun _ => intCoef D k ht hd hd1)
  have hsum := congrArg (fun f : D.idx → ℝ => ∑ k, f k) (funext hk)
  dsimp only at hp hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  dsimp only [smoothJ]
  rw [formQ D hs ht hd hd1 hUV, formQ D hs ht hd hd1 hU, formQ D hs ht hd hd1 hV]
  linear_combination 1 / (2*Real.pi) / (Fintype.card G : ℝ) * hp - 1 / (2*Real.pi) * hsum

private noncomputable def down : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)

private lemma downPos : ∀ᶠ d in down, 0 < d := self_mem_nhdsWithin

private lemma downLim : Filter.Tendsto (fun d => d) down (nhds 0) :=
  nhdsWithin_le_nhds

private lemma downSmall {r : ℝ} (hr : 0 < r) : ∀ᶠ d in down, d ≤ r :=
  (downLim.eventually (gt_mem_nhds hr)).mono fun _ h => le_of_lt h

private noncomputable def weight (t : ℝ) : ℝ := 1 / (1+|t|)^2

private lemma weightPos (t : ℝ) : 0 < weight t := by unfold weight; positivity
private lemma weightLe (t : ℝ) : weight t ≤ 1 := by
  unfold weight
  apply div_le_self zero_le_one
  nlinarith [abs_nonneg t]

private lemma weightCont : Continuous weight := by unfold weight; fun_prop (disch := intro x; positivity)

private noncomputable def poi (d b t : ℝ) : ℝ := d / (d^2 + (t-b)^2)

private noncomputable def atoms (m : ℝ → ℝ) (S : Finset ℝ) (d t : ℝ) : ℝ :=
  ∑ b ∈ S, m b * poi d b t

private lemma poiCont {d : ℝ} (hd : 0 < d) (b : ℝ) : Continuous (poi d b) := by
  unfold poi
  fun_prop (disch := intro x; positivity)

private lemma atomCont (m : ℝ → ℝ) (S : Finset ℝ) {d : ℝ} (hd : 0 < d) :
    Continuous (atoms m S d) :=
  continuous_finsetSum _ fun b _ => continuous_const.mul (poiCont hd b)

private lemma atomPos {m : ℝ → ℝ} (hm : ∀ t, 0 ≤ m t) (S : Finset ℝ) {d : ℝ}
    (hd : 0 < d) (t : ℝ) : 0 ≤ atoms m S d t :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hm b) (by unfold poi; positivity)

private lemma poiLimit (b : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    {R : ℝ} (hb : b ∈ Set.Ioo (-R) R) :
    Filter.Tendsto (fun d => ∫ t in Set.Icc (-R) R, poi d b t * f t) down
      (nhds (Real.pi * f b)) :=
  open Filter MeasureTheory Set in by
  let K := Icc (-R) R
  let F := K.indicator f
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  have hF (t : ℝ) : |F t| ≤ B := by
    by_cases ht : t ∈ K
    · simpa [F, ht] using hB _ ht
    · simp only [F, indicator_of_notMem ht, abs_zero]
      exact (norm_nonneg _).trans (hB b (Ioo_subset_Icc_self hb))
  have hcts : ContinuousAt F b :=
    hf.continuousAt.congr (by
      filter_upwards [isOpen_Ioo.mem_nhds hb] with y hy
      exact (indicator_of_mem (Ioo_subset_Icc_self hy) f).symm)
  have hme : Measurable F := hf.measurable.indicator measurableSet_Icc
  have ide (d : ℝ) (hd : 0 < d) :
      (∫ t in K, poi d b t * f t) = ∫ t : ℝ, (1+t^2)⁻¹ * F (d*t+b) := by
    let g := fun t => poi d b t * F t
    have eg : (∫ t in K, poi d b t * f t) = ∫ t, g t := by
      rw [← integral_indicator (show MeasurableSet K from measurableSet_Icc)]
      congr 1
      funext t
      by_cases h : t ∈ K <;> simp [g, F, h]
    rw [eg, ← integral_add_right_eq_self g b]
    have e := Measure.integral_comp_mul_left (fun t => g (t+b)) d
    rw [abs_of_pos (inv_pos.mpr hd), smul_eq_mul] at e
    rw [← mul_inv_cancel_left₀ hd.ne' (∫ t, g (t+b)), ← e, ← integral_const_mul]
    congr 1
    funext t
    simp only [g, poi, add_sub_cancel_right]
    have hn : 0 < 1 + t^2 := by positivity
    field_simp
  let : down.IsCountablyGenerated := by unfold down; infer_instance
  have lim : Tendsto (fun d : ℝ => ∫ t : ℝ, (1+t^2)⁻¹ * F (d*t+b)) down
      (nhds (∫ t : ℝ, (1+t^2)⁻¹ * f b)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => (1+t^2)⁻¹ * B)
      (.of_forall fun d => Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (integrable_inv_one_add_sq.mul_const B) ?_
    · exact .of_forall fun d => .of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1+t^2)⁻¹)]
        exact mul_le_mul_of_nonneg_left (hF _) (by positivity)
    · refine .of_forall fun t => tendsto_const_nhds.mul ?_
      rw [show f b = F b from (indicator_of_mem (Ioo_subset_Icc_self hb) f).symm]
      exact hcts.tendsto.comp (by simpa using (downLim.mul_const t).add_const b)
  rw [integral_mul_const, integral_univ_inv_one_add_sq] at lim
  exact lim.congr' (downPos.mono fun d hd => (ide d hd).symm)

private noncomputable def atomSum (m : ℝ → ℝ) (S : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ t ∈ S, m t * f t

private lemma atomsLimit (m : ℝ → ℝ) (S : Finset ℝ) {R : ℝ}
    (hs : ∀ b ∈ S, b ∈ Set.Ioo (-R) R) (f : ℝ → ℝ) (hf : Continuous f) :
    Filter.Tendsto (fun d => ∫ t in Set.Icc (-R) R, atoms m S d t * f t) down
      (nhds (Real.pi * atomSum m S f)) :=
  open Filter MeasureTheory in by
  unfold atomSum
  rw [Finset.mul_sum]
  have hlim : Tendsto (fun d => ∑ b ∈ S, m b * ∫ t in Set.Icc (-R) R, poi d b t * f t) down
      (nhds (∑ b ∈ S, Real.pi * (m b * f b))) := by
    apply tendsto_finsetSum
    intro b hb
    rw [mul_left_comm]
    exact (poiLimit b f hf (hs b hb)).const_mul (m b)
  refine hlim.congr' ?_
  filter_upwards [downPos] with d hd
  simp only [atoms, Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact (integral_finsetSum _ fun b _ =>
    (continuous_const.mul ((poiCont hd b).mul hf)).integrableOn_Icc).symm

private noncomputable def cell (n : ℤ) := Set.Ioc (n:ℝ) (n+1)

private noncomputable def variation (L : ℝ → ℝ) (t : ℝ) : ℝ := |L t| * weight t

private lemma varPos (L : ℝ → ℝ) (t : ℝ) : 0 ≤ variation L t :=
  mul_nonneg (abs_nonneg _) (weightPos _).le

private lemma varCont {L : ℝ → ℝ} (hL : Continuous L) : Continuous (variation L) :=
  hL.abs.mul weightCont

private def stripBound (L : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ d in down, Continuous (L d) ∧
    ∀ n : ℤ, (∫ t in cell n, |L d t|) ≤ C * Real.log (2 + |(n:ℝ)|)

private lemma strips {L : ℝ → ℝ → ℝ} (hL : stripBound L) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ᶠ d in down,
      Continuous (L d) ∧ ∀ n : ℤ, (∫ t in cell n, variation (L d) t) ≤ B n :=
  open ArtinLSeries.IUnionIocIntCastSummableAbsIntRpowTheory MeasureTheory in by
  obtain ⟨C,hC⟩ := hL
  refine ⟨fun n => C * iooLeAdd n, summableInProof_21.mul_left C, ?_⟩
  filter_upwards [hC] with d hd
  refine ⟨hd.1, fun n => ?_⟩
  let a := 2 / (1 + completionIdentity n ^ 2)
  have hpos : 0 ≤ a := by unfold a; positivity
  have he (t : ℝ) (ht : t ∈ cell n) : weight t ≤ a := by
    unfold weight a
    gcongr <;> try norm_num
    nlinarith [completionIdentityLePow ht, abs_nonneg t, sq_abs t]
  have hc := hd.1
  calc
    _ ≤ ∫ t in cell n, |L d t| * a := by
      apply setIntegral_mono_on ((varCont hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((hc.abs.mul continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
      exact fun t ht => mul_le_mul_of_nonneg_left (he t ht) (abs_nonneg _)
    _ ≤ C * Real.log (2+|(n:ℝ)|) * a := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hd.2 n) hpos
    _ = _ := by unfold iooLeAdd a; ring

private lemma sumCells {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) :
    HasSum (fun n : ℤ => ∫ t in cell n, f t) (∫ t, f t) :=
  open MeasureTheory in by
  simpa only [cell, iUnion_Ioc_intCast, setIntegral_univ] using
    hasSum_integral_iUnion (fun _ => measurableSet_Ioc) (Set.pairwise_disjoint_Ioc_intCast ℝ)
      hf.integrableOn

private lemma varGlobal {B : ℤ → ℝ} (hb : Summable B) {L : ℝ → ℝ} (hc : Continuous L)
    (h : ∀ n : ℤ, (∫ t in cell n, variation L t) ≤ B n) :
    MeasureTheory.Integrable (variation L) ∧ (∫ t, variation L t) ≤ ∑' n, B n :=
  open MeasureTheory in by
  have hs := Summable.of_nonneg_of_le
    (fun n => integral_nonneg (μ := volume.restrict (cell n)) (varPos L)) h hb
  have hi : Integrable (variation L) := by
    rw [← integrableOn_univ, ← iUnion_Ioc_intCast ℝ]
    apply integrableOn_iUnion_of_summable_integral_norm
    · exact fun _ => (varCont hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · simp only [Real.norm_eq_abs, abs_of_nonneg (varPos _ _)]
      exact hs
  exact ⟨hi, (sumCells hi).tsum_eq ▸ hs.tsum_le_tsum h hb⟩

private lemma largeBox {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    ∃ N : ℝ, 0 < N ∧ ∀ i ∈ s, |g i| + 1 ≤ N := by
  refine ⟨1 + ∑ i ∈ s, |g i|, by positivity, fun i hi => ?_⟩
  rw [add_comm]
  exact add_le_add_right (Finset.single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) hi) _

private lemma varTail {L : ℝ → ℝ → ℝ} (hL : stripBound L) {e : ℝ} (he : 0 < e) :
    ∃ N : ℝ, 0 < N ∧ ∀ R ≥ N, ∀ᶠ d in down, Continuous (L d) ∧
      MeasureTheory.Integrable (variation (L d)) ∧
      (∫ t in (Set.Icc (-R) R)ᶜ, variation (L d) t) ≤ e :=
  open Filter MeasureTheory in by
  obtain ⟨B,hb,h⟩ := strips hL
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp hb _ (gt_mem_nhds he)
  obtain ⟨N,hN,hbox⟩ := largeBox s (fun n => (n:ℝ))
  refine ⟨N,hN,fun R hr => ?_⟩
  filter_upwards [h] with d hd
  have hi := (varGlobal hb hd.1 hd.2).1
  refine ⟨hd.1,hi,?_⟩
  let K := Set.Icc (-R) R
  have hm : MeasurableSet Kᶜ := measurableSet_Icc.compl
  let f := Kᶜ.indicator (variation (L d))
  have hf : Integrable f := hi.indicator hm
  rw [← integral_indicator hm]
  apply le_of_tendsto (sumCells hf)
  refine .of_forall fun p => ?_
  have hz (n : ℤ) (hn : n ∈ s) : (∫ t in cell n, f t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have h1 := (hbox n hn).trans hr
    have htK : t ∈ K := ⟨by linarith [ht.1, neg_le_abs (n:ℝ)], by linarith [ht.2, le_abs_self (n:ℝ)]⟩
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr htK) _
  have he' : ∑ n ∈ p \ s, B n < e := hs _ Finset.sdiff_disjoint
  have heq : (∑ n ∈ p \ s, ∫ t in cell n, f t) = ∑ n ∈ p, ∫ t in cell n, f t :=
    Finset.sum_subset Finset.sdiff_subset (fun n hn hn' => hz n (by
      by_contra hns
      exact hn' (Finset.mem_sdiff.mpr ⟨hn,hns⟩)))
  rw [← heq]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) he'.le
  apply le_trans _ (hd.2 n)
  apply integral_mono hf.integrableOn hi.integrableOn
  exact Set.indicator_le_self' (fun t _ => varPos _ t)

private def charts (L : ℝ → ℝ → ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, ∃ B : ℝ, ∀ᶠ z in down ×ˢ nhds b,
    |L z.1 z.2 - m b * poi z.1 b z.2| ≤ B

private def isolated (L : ℝ → ℝ → ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ S : Finset ℝ, ∀ t ∈ Set.Icc (-R) R, t ∉ S →
    m t = 0 ∧ Filter.Tendsto (fun d => L d t) down (nhds (L 0 t))

private def spectralData (L : ℝ → ℝ → ℝ) (m : ℝ → ℝ) : Prop :=
  (∀ b, 0 ≤ m b) ∧ stripBound L ∧ charts L m ∧ isolated L m ∧ Measurable (L 0)

private noncomputable def ordK {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (k : D.idx) (t : ℝ) : ℝ :=
  analyticOrderNatAt (D.fn k) (1/2+t*Complex.I)

private lemma specD {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (k : D.idx) : spectralData (D.expBound k) (ordK D k) :=
  open Filter ArtinLSeries ArtinLSeries.AnalyticOrderNatAtDivTheory Set Complex in by
  classical
  refine ⟨fun b => Nat.cast_nonneg _, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C,hC,hrest⟩ := D.finitePlaceLeLog
    refine ⟨C, ?_⟩
    filter_upwards [downPos, downSmall zero_lt_one] with d hd hd'
    refine ⟨D.continuousGtExpBound k hd, fun n => ?_⟩
    rw [cell, ← intervalIntegral.integral_of_le (by linarith)]
    exact hC k d n hd hd'
  · intro b
    obtain ⟨r,hr,B,h⟩ := existsExpBoundAnalyticOrderNatAt D k b
    refine ⟨B, ?_⟩
    have h1 : ∀ᶠ t in nhds b, |t-b| ≤ r := by
      have hc : ContinuousAt (fun t : ℝ => |t-b|) b := by fun_prop
      exact (hc.tendsto.eventually (gt_mem_nhds (by simpa using hr : |b-b| < r))).mono fun _ h' =>
        le_of_lt h'
    filter_upwards [((downPos.and (downSmall hr)).prod_mk h1)] with z hz
    simpa only [poi, ordK,
      show b+(z.2-b) = z.2 by ring] using h z.1 (z.2-b) hz.1.1 hz.1.2 hz.2
  · intro R
    let z := fun t : ℝ => 1/2 + (t:ℂ)*I
    have hc : Continuous z := by unfold z; fun_prop
    have ha : AnalyticOnNhd ℂ (D.fn k) univ := fun w _ => (D.polynomialEqEval_2 k).analyticAt w
    have hco := ha.preimage_zero_mem_codiscrete (D.hValueNeZero_4 k 2 (by norm_num))
    have hfin := ((isCompact_Icc (a := -R) (b := R)).image hc).finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (subset_univ _) hco)
    refine ⟨(hfin.image Complex.im).toFinset, ?_⟩
    intro t ht hn
    have hnz : D.fn k (z t) ≠ 0 := by
      intro hz
      apply hn
      rw [Set.Finite.mem_toFinset]
      exact ⟨z t, ⟨⟨t,ht,rfl⟩,by simp [hz]⟩,by simp [z]⟩
    constructor
    · change ((analyticOrderNatAt _ (z t) : ℕ) : ℝ) = 0
      simp [analyticOrderNatAt, ((ha _ (mem_univ (z t))).analyticOrderAt_eq_zero.mpr hnz)]
    · have hder : ContinuousAt (logDeriv (D.fn k)) (z t) :=
        ((ha _ (mem_univ (z t))).deriv.continuousAt).div
          ((ha _ (mem_univ (z t))).continuousAt) hnz
      have hw : Tendsto (fun d : ℝ => 1/2 + (d:ℂ) + t*I) down (nhds (z t)) := by
        have ct : Continuous (fun d : ℝ => 1/2 + (d:ℂ) + t*I) := by fun_prop
        simpa [z, Function.comp_def] using ct.continuousAt.tendsto.comp downLim
      simpa [MatrixInProof_3.expBound, z, Function.comp_def] using
        Complex.continuous_re.continuousAt.tendsto.comp (hder.tendsto.comp hw)
  · have hc := (D.polynomialEqEval_2 k).continuous
    have hd : Continuous (deriv (D.fn k)) :=
      continuous_iff_continuousAt.mpr fun z => ((D.polynomialEqEval_2 k).analyticAt z).deriv.continuousAt
    unfold MatrixInProof_3.expBound
    simp only [logDeriv_apply]
    fun_prop

private lemma poleDist (d t : ℝ) (hd : d ≤ 1/4) :
    1/4 ≤ ‖1/2 + (d:ℂ) + t*Complex.I - 1‖ := by
  apply le_trans _ (Complex.abs_re_le_norm _)
  apply le_trans _ (neg_le_abs _)
  simp
  linarith

private lemma poleBound (d t : ℝ) (hd : d ≤ 1/4) : |poleK d t| ≤ 4 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (poleDist d t hd))]
  linarith [poleDist d t hd]

private lemma specPole : spectralData poleK (fun _ => 0) :=
  open MeasureTheory Filter in by
  refine ⟨fun _ => le_rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨4 / Real.log 2, ?_⟩
    filter_upwards [downSmall (by norm_num : (0:ℝ) < 1/4)] with d hd
    have hc : Continuous (poleK d) := by
      unfold poleK
      apply Complex.continuous_re.comp
      apply Continuous.inv₀ (by fun_prop)
      exact fun t => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (poleDist d t hd))
    refine ⟨hc,fun n => ?_⟩
    calc
      _ ≤ ∫ _t in cell n, (4:ℝ) := by
        apply integral_mono (hc.abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          ((continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        exact fun t => poleBound d t hd
      _ = 4 := by rw [cell, ← intervalIntegral.integral_of_le (by linarith)]; simp
      _ ≤ _ := by
        have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc
          (4:ℝ) = 4 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hp.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num)
            (le_add_of_nonneg_right (abs_nonneg _))) (by positivity)
  · intro b
    refine ⟨4, ?_⟩
    filter_upwards [(downSmall (by norm_num : (0:ℝ) < 1/4)).prod_inl (nhds b)] with z hz
    simpa using poleBound z.1 z.2 hz
  · intro R
    refine ⟨∅,fun t _ _ => ⟨rfl,?_⟩⟩
    have hc : ContinuousAt (fun d => poleK d t) 0 := by
      unfold poleK
      apply Complex.continuous_re.continuousAt.comp
      apply ContinuousAt.inv₀ (by fun_prop)
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (poleDist 0 t (by norm_num)))
    exact hc.continuousWithinAt
  · unfold poleK
    fun_prop

private def goodBox (L : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (R : ℝ) (S : Finset ℝ) : Prop :=
  (∀ b ∈ S, b ∈ Set.Ioo (-R) R) ∧ ∀ t ∈ Set.Icc (-R) R, t ∉ S →
    m t = 0 ∧ Filter.Tendsto (fun d => L d t) down (nhds (L 0 t))

private lemma chooseBox {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (h : isolated L m) (N : ℝ) :
    ∃ R : ℝ, N ≤ R ∧ ∃ S, goodBox L m R S :=
  open Set in by
  classical
  obtain ⟨T, hT⟩ := h (N+1)
  obtain ⟨R,hr,hR⟩ := (((T.image abs).finite_toSet.countable).dense_compl ℝ).inter_open_nonempty
    (Ioo N (N+1)) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  refine ⟨R,hr.1.le,T.filter (fun b => b ∈ Ioo (-R) R),fun _ hb =>
    (Finset.mem_filter.mp hb).2, ?_⟩
  intro t ht hn
  refine hT _ ⟨by linarith [ht.1,hr.2], by linarith [ht.2,hr.2]⟩ ?_
  intro htT
  have hne : |t| ≠ R := fun e => hR (Finset.mem_image.mpr ⟨t,htT,e⟩)
  exact hn (Finset.mem_filter.mpr ⟨htT, abs_lt.mp (lt_of_le_of_ne (abs_le.mpr ht) hne)⟩)

private noncomputable def regK (L : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (S : Finset ℝ)
    (d t : ℝ) : ℝ := L d t - atoms m S d t

private lemma regLocal {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : charts L m)
    (S : Finset ℝ) (b : ℝ) (hb : b ∉ S → m b = 0) :
    ∃ B : ℝ, ∀ᶠ z in down ×ˢ nhds b, |regK L m S z.1 z.2| ≤ B :=
  open Filter in by
  classical
  obtain ⟨B,hB⟩ := h b
  let F := fun z : ℝ × ℝ => atoms m (S.erase b) z.1 z.2
  have hc : ContinuousAt F (0,b) := by
    unfold ContinuousAt F atoms
    refine tendsto_finsetSum _ fun t ht => ?_
    have hne := (Finset.mem_erase.mp ht).1.symm
    unfold poi
    refine tendsto_const_nhds.mul ?_
    apply Tendsto.div (continuous_fst.continuousAt) (Continuous.continuousAt (by fun_prop))
    simp [sub_ne_zero.mpr hne]
  have hlim : Tendsto F (down ×ˢ nhds b) (nhds 0) := by
    have he : F (0,b) = 0 := by simp [F, atoms, poi]
    rw [← he]
    apply hc.tendsto.mono_left
    rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds le_rfl
  refine ⟨B+1,?_⟩
  filter_upwards [hB, hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with z hz hz'
  have he : atoms m S z.1 z.2 = m b * poi z.1 b z.2 + F z := by
    by_cases hmem : b ∈ S
    · exact (Finset.add_sum_erase _ _ hmem).symm
    · simp [F,Finset.erase_eq_of_notMem hmem,hb hmem]
  rw [regK,he, ← sub_sub]
  exact (abs_sub _ _).trans (add_le_add hz (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hz').le))

private lemma regBound {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : charts L m)
    {R : ℝ} {S : Finset ℝ} (hs : goodBox L m R S) :
    ∃ B : ℝ, ∀ᶠ d in down, ∀ t ∈ Set.Icc (-R) R, |regK L m S d t| ≤ B :=
  open Filter in by
  refine isCompact_Icc.induction_on (p := fun K : Set ℝ =>
    ∃ B : ℝ, ∀ᶠ d in down, ∀ t ∈ K, |regK L m S d t| ≤ B)
    ⟨0,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨B,hB⟩
    exact ⟨B,hB.mono fun d hd b hb => hd b (hst hb)⟩
  · rintro s t ⟨B,hB⟩ ⟨C,hC⟩
    refine ⟨max B C, ?_⟩
    filter_upwards [hB,hC] with d hd he
    exact fun b hb => hb.elim (fun hbs => (hd b hbs).trans (le_max_left _ _))
      (fun hbt => (he b hbt).trans (le_max_right _ _))
  · intro b hb
    obtain ⟨B,hB⟩ := regLocal h S b (fun hn => (hs.2 b hb hn).1)
    obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp hB
    exact ⟨{t | q t}, mem_nhdsWithin_of_mem_nhds hq, B,
      hp.mono fun _ hd _ ht => hpq hd ht⟩

private lemma atomVanish (m : ℝ → ℝ) (S : Finset ℝ) (t : ℝ) (ht : t ∉ S) :
    Filter.Tendsto (fun d => atoms m S d t) down (nhds 0) :=
  open Filter in by
  suffices h : Tendsto (fun d => atoms m S d t) down (nhds (∑ _b ∈ S, (0:ℝ))) by simpa using h
  refine tendsto_finsetSum _ fun b hb => ?_
  have hn : t ≠ b := by rintro rfl; contradiction
  have h := downLim.div ((downLim.pow 2).add_const ((t-b)^2))
    (by simp [sub_ne_zero.mpr hn] : (0:ℝ)^2 + (t-b)^2 ≠ 0)
  simpa [poi] using h.const_mul (m b)

private lemma regAE {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} {R : ℝ} {S : Finset ℝ}
    (hs : goodBox L m R S) :
    open MeasureTheory in
    ∀ᵐ t ∂volume.restrict (Set.Icc (-R) R),
      Filter.Tendsto (fun d => regK L m S d t) down (nhds (L 0 t)) :=
  open MeasureTheory in by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    S.finite_toSet.countable.ae_notMem (volume.restrict (Set.Icc (-R) R))] with t ht hn
  simpa [regK] using ((hs.2 t ht hn).2.sub (atomVanish m S t hn))

private lemma regInt {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : spectralData L m)
    {R : ℝ} {S : Finset ℝ} (hs : goodBox L m R S) :
    MeasureTheory.IntegrableOn (L 0) (Set.Icc (-R) R) :=
  open MeasureTheory in by
  have : down.NeBot := by unfold down; infer_instance
  obtain ⟨B,hB⟩ := regBound h.2.2.1 hs
  apply Measure.integrableOn_of_bounded (M := B) measure_Icc_lt_top.ne h.2.2.2.2.aestronglyMeasurable
  filter_upwards [regAE hs,ae_restrict_mem measurableSet_Icc] with t ht htR
  exact le_of_tendsto ht.norm (hB.mono fun d hd => by rw [Real.norm_eq_abs]; exact hd t htR)

private lemma boxLim {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : spectralData L m)
    {R : ℝ} {S : Finset ℝ} (hs : goodBox L m R S) (f : ℝ → ℝ) (hf : Continuous f) :
    Filter.Tendsto (fun d => ∫ t in Set.Icc (-R) R, L d t * f t) down
      (nhds ((∫ t in Set.Icc (-R) R, L 0 t * f t) + Real.pi * atomSum m S f)) :=
  open Filter MeasureTheory in by
  have : down.IsCountablyGenerated := by unfold down; infer_instance
  obtain ⟨B,hB⟩ := regBound h.2.2.1 hs
  obtain ⟨C,hC⟩ := h.2.1
  have hc : ∀ᶠ d in down, Continuous (regK L m S d) := by
    filter_upwards [hC,downPos] with d hd hd'
    exact hd.1.sub (atomCont m S hd')
  have hi : Tendsto (fun d => ∫ t in Set.Icc (-R) R, regK L m S d t * f t) down
      (nhds (∫ t in Set.Icc (-R) R, L 0 t * f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => B * |f t|)
      (hc.mono fun d hd => (hd.mul hf).aestronglyMeasurable) ?_
      ((continuous_const.mul hf.abs).integrableOn_Icc) ?_
    · filter_upwards [hB] with d hd
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hd t ht) (abs_nonneg _)
    · exact (regAE hs).mono fun t ht => ht.mul_const _
  refine (hi.add (atomsLimit m S hs.1 f hf)).congr' ?_
  filter_upwards [hc,downPos] with d hd hd'
  rw [← integral_add (f := fun t => regK L m S d t * f t) (g := fun t => atoms m S d t * f t) (hd.mul hf).integrableOn_Icc ((atomCont m S hd').mul hf).integrableOn_Icc]
  simp only [regK, ← add_mul, sub_add_cancel]

private lemma variationLim {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : spectralData L m)
    {R : ℝ} {S : Finset ℝ} (hs : goodBox L m R S) :
    Filter.Tendsto (fun d => ∫ t in Set.Icc (-R) R, variation (L d) t) down
      (nhds ((∫ t in Set.Icc (-R) R, variation (L 0) t) + Real.pi * atomSum m S weight)) :=
  open Filter MeasureTheory in by
  have : down.IsCountablyGenerated := by unfold down; infer_instance
  obtain ⟨B,hB⟩ := regBound h.2.2.1 hs
  obtain ⟨C,hC⟩ := h.2.1
  let F (d t : ℝ) := (|L d t| - atoms m S d t) * weight t
  have hc : ∀ᶠ d in down, Continuous (F d) := by
    filter_upwards [hC,downPos] with d hd hd'
    exact (hd.1.abs.sub (atomCont m S hd')).mul weightCont
  have hi : Tendsto (fun d => ∫ t in Set.Icc (-R) R, F d t) down
      (nhds (∫ t in Set.Icc (-R) R, variation (L 0) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => B * weight t)
      (hc.mono fun _ hd => hd.aestronglyMeasurable) ?_
      ((continuous_const.mul weightCont).integrableOn_Icc) ?_
    · filter_upwards [hB,downPos] with d hd hd'
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weightPos t)]
      apply mul_le_mul_of_nonneg_right _ (weightPos t).le
      have hb := abs_abs_sub_abs_le_abs_sub (L d t) (atoms m S d t)
      rw [abs_of_nonneg (atomPos h.1 S hd' t)] at hb
      exact hb.trans (hd t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        S.finite_toSet.countable.ae_notMem (volume.restrict (Set.Icc (-R) R))] with t ht hn
      simpa [F, variation] using (((hs.2 t ht hn).2.abs.sub (atomVanish m S t hn)).mul_const (weight t))
  refine (hi.add (atomsLimit m S hs.1 weight weightCont)).congr' ?_
  filter_upwards [hc,downPos] with d hd hd'
  rw [← integral_add (g := fun t => atoms m S d t * weight t) hd.integrableOn_Icc ((atomCont m S hd').mul weightCont).integrableOn_Icc]
  simp only [F, variation, ← add_mul, sub_add_cancel]

private lemma ordersSum {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : spectralData L m) :
    Summable (fun t => m t * weight t) :=
  open Filter MeasureTheory in by
  classical
  have : down.NeBot := by unfold down; infer_instance
  obtain ⟨B,hB,hb⟩ := strips h.2.1
  have hp (t : ℝ) := mul_nonneg (h.1 t) (weightPos t).le
  refine summable_of_sum_le (c := (∑' n, B n) / Real.pi) hp ?_
  intro A
  obtain ⟨N,hN,hA⟩ := largeBox A id
  obtain ⟨R,hr,S,hs⟩ := chooseBox h.2.2.2.1 N
  have hi : (∫ t in Set.Icc (-R) R, variation (L 0) t) + Real.pi * atomSum m S weight ≤
      ∑' n, B n := by
    apply le_of_tendsto (variationLim h hs)
    filter_upwards [hb] with d hd
    obtain ⟨hfi,hb'⟩ := varGlobal hB hd.1 hd.2
    exact (setIntegral_le_integral hfi (.of_forall (varPos _))).trans hb'
  have hle : ∑ t ∈ A, m t * weight t ≤ atomSum m S weight := by
    have he : (∑ t ∈ A ∩ S, m t * weight t) = ∑ t ∈ A, m t * weight t := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro t ht hn
      have ht' : t ∈ Set.Icc (-R) R := abs_le.mp (by simpa using
        (show |id t| ≤ R from le_trans (by linarith [hA t ht] : |id t| ≤ N) hr))
      have hz := (hs.2 t ht' (fun hm => hn (Finset.mem_inter.mpr ⟨ht,hm⟩))).1
      rw [hz,zero_mul]
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun t _ _ => hp t)
  rw [le_div_iff₀ Real.pi_pos, mul_comm]
  apply (mul_le_mul_of_nonneg_left hle Real.pi_pos.le).trans
  exact le_trans (le_add_of_nonneg_left (integral_nonneg (varPos _))) hi

private lemma shapeBound {u : ℝ} (hu : u ∈ widths) (t : ℝ) :
    ‖Frozen.shape u t‖ ≤ 36 / (1+|t|) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  simpa [Frozen.shape] using norm_bandMellin_le (s := 1/2+t*Complex.I)
    (widthAbs hu) (by norm_num [Set.mem_Icc])

private lemma shapeContinuous {A : Type} [TopologicalSpace A] {u t : A → ℝ}
    (hu : Continuous u) (h : ∀ p, u p ∈ widths) (ht : Continuous t) :
    Continuous fun p => Frozen.shape (u p) (t p) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  let z := fun p => 1/2+(t p : ℂ)*Complex.I
  have hz : Continuous z := by unfold z; fun_prop
  have hn (p : A) : z p ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [z] at hh
  have e (p : A) := bandMellin_eq (widthAbs (h p)) (hn p)
  change Continuous (fun p => bandMellin (u p) (z p))
  simp_rw [e]
  have hp (p : A) : 1-u p ≠ 0 := by linarith [(h p).2]
  have hq (p : A) : 3/2+u p ≠ 0 := by linarith [(h p).1]
  apply Continuous.div _ _ (fun p => sub_ne_zero.mpr (hn p)) <;> fun_prop (disch := assumption)

private lemma wBound {u v : ℝ} (hu : u ∈ widths) (hv : v ∈ widths) (t : ℝ) :
    ‖Frozen.W u v t‖ ≤ 1296 * weight t := by
  rw [Frozen.W, norm_mul, Complex.norm_conj]
  apply le_trans (mul_le_mul (shapeBound hu t) (shapeBound hv t) (norm_nonneg _) (by positivity))
  unfold weight
  exact le_of_eq (by field_simp; ring)

private lemma wContinuous {A : Type} [TopologicalSpace A] {u v t : A → ℝ}
    (hu : Continuous u) (h : ∀ p, u p ∈ widths) (hv : Continuous v)
    (k : ∀ p, v p ∈ widths) (ht : Continuous t) :
    Continuous fun p => Frozen.W (u p) (v p) (t p) :=
  (shapeContinuous hu h ht).star.mul (shapeContinuous hv k ht)

private lemma wTime {u v : ℝ} (hu : u ∈ widths) (hv : v ∈ widths) :
    Continuous (Frozen.W u v) :=
  wContinuous continuous_const (fun _ => hu) continuous_const (fun _ => hv) continuous_id

private lemma probeCont (a : ℂ) {u v : ℝ} (hu : u ∈ widths) (hv : v ∈ widths) (x : ℝ) :
    Continuous (probeReal a u v x) :=
  Complex.continuous_re.comp ((continuous_const.mul (wTime hu hv)).mul
    (by unfold phase; fun_prop : Continuous fun t => phase t x))

private noncomputable def sizeW (a : ℂ) : ℝ := 1+‖a‖*1296

private lemma sizePos (a : ℂ) : 0 < sizeW a := by unfold sizeW; positivity

private lemma probeLe (a : ℂ) {u v : ℝ} (hu : u ∈ widths) (hv : v ∈ widths) (x t : ℝ) :
    |probeReal a u v x t| ≤ sizeW a * weight t := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, phaseNorm, mul_one, norm_mul]
  apply (mul_le_mul_of_nonneg_left (wBound hu hv t) (norm_nonneg a)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (weightPos _).le

private lemma fourierLimit (f : ℝ → ℂ) :
    open Filter in
    Tendsto (fun x => ∫ t, f t * phase t x) atTop (nhds 0) :=
  open Filter in by
  have hp : 0 < 2 * Real.pi := by positivity
  have h : Tendsto (fun x : ℝ => -(x / (2*Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hp)).mono_right atBot_le_cocompact
  apply ((Real.tendsto_integral_exp_smul_cocompact f).comp h).congr'
  refine .of_forall fun x => ?_
  dsimp only [Function.comp_apply]
  congr 1
  funext t
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm _ (f t), phase,
    show 2 * Real.pi * -(t * -(x / (2*Real.pi))) = t*x by field_simp]

private noncomputable def ampW (a : ℂ) (p : ↥widths × ↥widths) (t : ℝ) : ℂ :=
  a * Frozen.W p.1.val p.2.val t

private lemma ampWTime (a : ℂ) (p : ↥widths × ↥widths) :
    Continuous (ampW a p) := continuous_const.mul (wTime p.1.prop p.2.prop)

private lemma ampWPar (a : ℂ) (t : ℝ) :
    Continuous (fun p : ↥widths × ↥widths => ampW a p t) :=
  continuous_const.mul (wContinuous (continuous_subtype_val.comp continuous_fst) (fun p => p.1.prop)
    (continuous_subtype_val.comp continuous_snd) (fun p => p.2.prop) continuous_const)

private lemma ampWBound (a : ℂ) (p : ↥widths × ↥widths) (t : ℝ) : ‖ampW a p t‖ ≤ sizeW a := by
  rw [ampW, norm_mul]
  apply (mul_le_mul_of_nonneg_left (wBound p.1.prop p.2.prop t) (norm_nonneg a)).trans
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) (weightLe _)).trans (le_add_of_nonneg_left zero_le_one)

private noncomputable def freqInt (r : ℝ → ℝ) (a : ℂ)
    (x : ℝ) (p : ↥widths × ↥widths) (t : ℝ) : ℂ :=
  (r t : ℂ) * (ampW a p t * phase t x)

private lemma freqIntOk {r : ℝ → ℝ} {R : ℝ} (hr : MeasureTheory.IntegrableOn r (Set.Icc (-R) R))
    (a : ℂ) (x : ℝ) (p : ↥widths × ↥widths) :
    MeasureTheory.IntegrableOn (freqInt r a x p) (Set.Icc (-R) R) :=
  hr.ofReal.mul_continuousOn
    ((ampWTime a p).mul (by unfold phase; fun_prop : Continuous fun t => phase t x)).continuousOn
    isCompact_Icc

private lemma freqIntFixed (r : ℝ → ℝ) (R : ℝ) (a : ℂ) (p : ↥widths × ↥widths) :
    open Filter in
    Tendsto (fun x => ∫ t in Set.Icc (-R) R, freqInt r a x p t) atTop (nhds 0) :=
  open MeasureTheory in by
  refine (fourierLimit ((Set.Icc (-R) R).indicator (fun t => (r t : ℂ) * ampW a p t))).congr' ?_
  refine .of_forall fun x => ?_
  dsimp only
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext t
  by_cases h : t ∈ Set.Icc (-R) R <;> simp [h, freqInt, mul_assoc]

private lemma freqIntJoint {r : ℝ → ℝ} {R : ℝ} (hr : MeasureTheory.IntegrableOn r (Set.Icc (-R) R))
    (a : ℂ) (p : ↥widths × ↥widths) :
    open Filter in
    Tendsto (fun z : ℝ × (↥widths × ↥widths) =>
      ∫ t in Set.Icc (-R) R, freqInt r a z.1 z.2 t) (atTop ×ˢ nhds p) (nhds 0) :=
  open Filter MeasureTheory in by
  let F (z : ℝ × (↥widths × ↥widths)) (t : ℝ) := freqInt r a z.1 z.2 t - freqInt r a z.1 p t
  have hi : Tendsto (fun z => ∫ t in Set.Icc (-R) R, F z t) (atTop ×ˢ nhds p)
      (nhds (∫ _t in Set.Icc (-R) R, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => |r t| * (sizeW a + sizeW a))
      (.of_forall fun z => ((freqIntOk hr a z.1 z.2).sub' (freqIntOk hr a z.1 p)).aestronglyMeasurable)
      ?_ (hr.abs.mul_const _) ?_
    · refine .of_forall fun z => .of_forall fun t => ?_
      dsimp only [F, freqInt]
      rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, phaseNorm, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (ampWBound _ _ _) (ampWBound _ _ _))) (abs_nonneg _)
    · refine .of_forall fun t => ?_
      have hp : Tendsto (fun z : ℝ × (↥widths × ↥widths) => ampW a z.2 t - ampW a p t)
          (atTop ×ˢ nhds p) (nhds 0) := by
        simpa [Function.comp_def] using
          (((ampWPar a t).continuousAt (x := p)).tendsto.comp
            (tendsto_snd (f := (atTop : Filter ℝ)))).sub_const (ampW a p t)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [F, freqInt, ← mul_sub, ← sub_mul, norm_mul, phaseNorm, mul_one]
      simpa using hp.norm.const_mul ‖(r t:ℂ)‖
  rw [integral_zero] at hi
  have hfix := (freqIntFixed r R a p).comp (tendsto_fst (g := nhds p))
  have hall := hi.add hfix
  rw [zero_add] at hall
  apply hall.congr'
  refine .of_forall fun z => ?_
  dsimp only [Function.comp_apply, F]
  rw [integral_sub (freqIntOk hr a z.1 z.2) (freqIntOk hr a z.1 p), sub_add_cancel]

private lemma regSmall {r : ℝ → ℝ} {R : ℝ} (hr : MeasureTheory.IntegrableOn r (Set.Icc (-R) R))
    (a : ℂ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x in Filter.atTop, ∀ u ∈ widths, ∀ v ∈ widths,
      |∫ t in Set.Icc (-R) R, r t * probeReal a u v x t| ≤ e :=
  open Filter MeasureTheory in by
  let : CompactSpace ↥widths := isCompact_iff_compactSpace.mp isCompact_Icc
  have h : ∀ᶠ z : ℝ × (↥widths × ↥widths) in atTop ×ˢ nhdsSet Set.univ,
      ‖∫ t in Set.Icc (-R) R, freqInt r a z.1 z.2 t‖ ≤ e := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro p _
    exact (freqIntJoint hr a p).norm.eventually_le_const (by simpa using he)
  filter_upwards [h.curry] with x hx
  intro u hu v hv
  let p : ↥widths × ↥widths := (⟨u,hu⟩,⟨v,hv⟩)
  have hle := (Complex.abs_re_le_norm _).trans (hx.self_of_nhdsSet p (Set.mem_univ _))
  have eq := integral_re (freqIntOk hr a x p)
  simp only [RCLike.re_to_complex] at eq
  rw [← eq] at hle
  simpa only [freqInt, Complex.re_ofReal_mul, ampW, p, probeReal] using hle

private lemma waveCut {L : ℝ → ℝ} (hc : Continuous L)
    (hi : MeasureTheory.Integrable (variation L))
    (R : ℝ) (a : ℂ) {u v : ℝ} (hu : u ∈ widths) (hv : v ∈ widths) (x : ℝ) :
    |wave L a u v x - (∫ t in Set.Icc (-R) R, L t * probeReal a u v x t)| ≤
      sizeW a * ∫ t in (Set.Icc (-R) R)ᶜ, variation L t :=
  open MeasureTheory in by
  let f := fun t => L t * probeReal a u v x t
  have hb (t : ℝ) : ‖f t‖ ≤ sizeW a * variation L t := by
    rw [Real.norm_eq_abs, show f t = _ from rfl, abs_mul, variation, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (probeLe a hu hv x t) (abs_nonneg _)
  have hf : Integrable f := (hi.const_mul (sizeW a)).mono'
    (hc.mul (probeCont a hu hv x)).aestronglyMeasurable (.of_forall hb)
  change |(∫ t, f t) - ∫ t in Set.Icc (-R) R, f t| ≤ _
  rw [← integral_add_compl measurableSet_Icc hf, add_sub_cancel_left, ← Real.norm_eq_abs,
    ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hf.norm.integrableOn (hi.const_mul _).integrableOn hb)

private lemma atomCut {m : ℝ → ℝ} (hm : ∀ t, 0 ≤ m t) {S T : Finset ℝ} (ht : T ⊆ S)
    (a : ℂ) {u v : ℝ} (hu : u ∈ widths) (hv : v ∈ widths) (x : ℝ) :
    open scoped Classical in
    |atomSum m S (probeReal a u v x) - atomSum m T (probeReal a u v x)| ≤
      sizeW a * ∑ t ∈ S \ T, m t * weight t := by
  classical
  unfold atomSum
  rw [← Finset.sum_sdiff_eq_sub ht, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro t _
  rw [abs_mul, abs_of_nonneg (hm t), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (probeLe a hu hv x t) (hm t)

private lemma chooseTail {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (h : spectralData L m) (N : ℝ) {e : ℝ} (he : 0 < e) :
    open scoped Classical in
    ∃ R : ℝ, N ≤ R ∧ ∃ T : Finset ℝ, goodBox L m R T ∧
      ∀ S : Finset ℝ, (∑ t ∈ S \ T, m t * weight t) ≤ e := by
  classical
  obtain ⟨A,hA⟩ := summable_iff_vanishing.mp (ordersSum h) _ (gt_mem_nhds he)
  obtain ⟨M,hM,hb⟩ := largeBox A id
  obtain ⟨R,hr,T,hT⟩ := chooseBox h.2.2.2.1 (max N M)
  obtain ⟨hN,hR⟩ := max_le_iff.mp hr
  refine ⟨R,hN,T ∪ A,⟨?_,?_⟩,?_⟩
  · intro b ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hT.1 b ht
    · exact abs_lt.mp (by simpa using (show |id b| < R from by linarith [hb b ht]))
  · exact fun t ht hn => hT.2 t ht (fun h' => hn (Finset.mem_union_left _ h'))
  · intro S
    exact le_of_lt (hA _ (Finset.disjoint_left.mpr (fun t ht ha =>
      (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right _ ha))))

private lemma waveApprox {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : spectralData L m)
    (a : ℂ) {e : ℝ} (he : 0 < e) :
    open Filter in
    ∀ᶠ S : Finset ℝ in atTop, ∀ᶠ x : ℝ in atTop, ∀ u ∈ widths, ∀ v ∈ widths,
      ∀ᶠ d in down,
        |wave (L d) a u v x - Real.pi * atomSum m S (probeReal a u v x)| ≤ e :=
  open Filter in by
  classical
  have hp := sizePos a
  have hπ := Real.pi_pos
  have he' : 0 < e / 4 := by positivity
  obtain ⟨N, hN, hn⟩ := varTail h.2.1 (div_pos he' hp)
  obtain ⟨R, hR, T, hT, ht⟩ := chooseTail h N (div_pos he' (mul_pos hπ hp))
  filter_upwards [eventually_ge_atTop T] with S hS
  filter_upwards [regSmall (regInt h hT) a he'] with x hx
  intro u hu v hv
  let f := probeReal a u v x
  have hs : |Real.pi * (atomSum m S f - atomSum m T f)| ≤ e/4 := by
    rw [abs_mul, abs_of_pos hπ]
    apply (mul_le_mul_of_nonneg_left (atomCut h.1 hS a hu hv x) hπ.le).trans
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos hπ hp)).mp (ht S)
  have hl := boxLim h hT f (probeCont a hu hv x)
  filter_upwards [hn R hR, hl.eventually (Metric.ball_mem_nhds _ he')] with d hd hd'
  have hw := (waveCut hd.1 hd.2.1 R a hu hv x).trans ((le_div_iff₀' hp).mp hd.2.2)
  have hd0 := Metric.mem_ball.mp hd'
  rw [Real.dist_eq] at hd0
  have hr := hx u hu v hv
  dsimp only [f] at hs hd0
  rw [abs_le] at hw hs hr ⊢
  rw [abs_lt] at hd0
  constructor <;> linarith

private lemma thetaSum {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (c : G) :
    Summable fun t : ℝ => ‖D.aevalIdentity_4 t c‖ / (1 + |t|) ^ 2 := by
  have hs : Summable (fun t => ∑ k, ‖D.coef c k‖ * (ordK D k t * weight t)) :=
    summable_sum (fun k _ => (ordersSum (specD D k)).mul_left _)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => ?_) hs
  unfold ArtinLSeries.MatrixInProof_3.aevalIdentity_4
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ (1+|t|)^2)).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  simp only [norm_mul, Complex.norm_natCast, weight, ordK]
  exact le_of_eq (by ring)

private lemma wMirror (u v t : ℝ) : Frozen.W u v (-t) = starRingEnd ℂ (Frozen.W u v t) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1 in by
  have e (w : ℝ) : Frozen.shape w (-t) = starRingEnd ℂ (Frozen.shape w t) := by
    rw [Frozen.shape,Frozen.shape, ← bandMellin_conj]
    congr 1
    have htwo : starRingEnd ℂ 2 = 2 := by
      rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
    simp [htwo]
  rw [Frozen.W,Frozen.W,e,e,map_mul]

private lemma phaseMirror (t x : ℝ) : phase (-t) x = starRingEnd ℂ (phase t x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp

private noncomputable def thetaPart {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (S : Finset ℝ) (c : G) (u v x : ℝ) : ℂ :=
  ∑ t ∈ S, D.aevalIdentity_4 t c * Frozen.W u v t * phase t x

private lemma thetaReal {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (S : Finset ℝ) (hs : ∀ t ∈ S, -t ∈ S)
    (c : G) (u v x : ℝ) : (thetaPart D S c u v x).im = 0 :=
  open ArtinLSeries.AnalyticOrderNatAtDivTheory in by
  rw [← Complex.conj_eq_iff_im,thetaPart,map_sum]
  refine Finset.sum_bij' (fun t _ => -t) (fun t _ => -t) hs hs (fun t _ => neg_neg t)
    (fun t _ => neg_neg t) ?_
  intro t _
  rw [finsuppIdentity_8 D t c, wMirror,phaseMirror,map_mul,map_mul]

private lemma thetaRe {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (S : Finset ℝ) (c : G) (u v x : ℝ) :
    (thetaPart D S c u v x).re =
      ∑ k, atomSum (ordK D k) S (probeReal (D.coef c k) u v x) := by
  simp only [thetaPart, ArtinLSeries.MatrixInProof_3.aevalIdentity_4, Finset.sum_mul,
    Complex.re_sum, atomSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro t _
  rw [probeReal, ← Complex.re_ofReal_mul, ordK, Complex.ofReal_natCast]
  congr 1
  ring

private lemma thetaNorm {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (S : Finset ℝ) (hs : ∀ t ∈ S, -t ∈ S)
    (c : G) (u v x : ℝ) (r : ℝ) :
    ‖(r:ℂ) + thetaPart D S c u v x‖ =
      |r + ∑ k, atomSum (ordK D k) S (probeReal (D.coef c k) u v x)| := by
  have he := Complex.re_add_im (thetaPart D S c u v x)
  rw [thetaReal D S hs, Complex.ofReal_zero, zero_mul, add_zero, thetaRe] at he
  rw [← he, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]

private lemma combineWaves {ι : Type} [Fintype ι] {e p n : ℝ}
    (f g : ι → ℝ) (hn : 1 ≤ n)
    (hp : |p| ≤ e * Real.pi / (1 + Fintype.card ι))
    (hf : ∀ i, |f i - Real.pi * g i| ≤ e * Real.pi / (1 + Fintype.card ι)) :
    |1 / Real.pi * (p/n - ∑ i, f i) + ∑ i, g i| ≤ e := by
  have hπ := Real.pi_pos
  have hn' : 0 < n := by linarith
  let err := e * Real.pi / (1 + Fintype.card ι)
  have hsum : |∑ i, (f i - Real.pi * g i)| ≤ (Fintype.card ι : ℝ) * err := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul Finset.univ _ err fun i _ => hf i)
  have hpp : |p/n| ≤ err := by
    rw [abs_div, abs_of_pos hn']
    exact (div_le_self (abs_nonneg _) hn).trans hp
  rw [show 1 / Real.pi * (p/n - ∑ i, f i) + ∑ i, g i =
      (p/n - ∑ i, (f i - Real.pi * g i)) / Real.pi by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; field_simp; ring]
  rw [abs_div, abs_of_pos hπ, div_le_iff₀ hπ]
  apply (abs_sub _ _).trans
  apply (add_le_add hpp hsum).trans
  rw [← one_add_mul, show (1 + (Fintype.card ι : ℝ)) * err = e * Real.pi from
    mul_div_cancel₀ _ (by positivity)]

private lemma summedApprox {G : Type} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    (D : ArtinLSeries.MatrixInProof_3 sh) (hs : ZeroFreeHalfPlane.PrimeCondition_3 sh)
    (c : G) {e : ℝ} (he : 0 < e) :
    open Filter in
    ∀ᶠ S : Finset ℝ in atTop, ∀ᶠ x : ℝ in atTop, ∀ u ∈ widths, ∀ v ∈ widths,
      |Frozen.J sh c u v x + ∑ k, atomSum (ordK D k) S (probeReal (D.coef c k) u v x)| ≤ e :=
  open Filter in by
  have : down.NeBot := by unfold down; infer_instance
  let err := e * Real.pi / (1 + Fintype.card D.idx)
  have hp : 0 < err := by unfold err; positivity
  have hk (k : D.idx) := waveApprox (specD D k) (D.coef c k) hp
  filter_upwards [eventually_all.mpr hk, waveApprox specPole 1 hp] with S hS hP
  filter_upwards [eventually_all.mpr hS, hP, eventually_ge_atTop (0:ℝ)] with x hX hP' hx
  intro u hu v hv
  have hl : Tendsto (smoothJ sh c u v x) down (nhds (Frozen.J sh c u v x)) := smoothLimit sh c hu hv hx
  apply le_of_tendsto (hl.add_const _).abs
  filter_upwards [eventually_all.mpr (fun k => hX k u hu v hv), hP' u hu v hv,
    downPos, downSmall (by norm_num : (0:ℝ) < 1/4)] with d hd hD hpos hsm
  rw [polarizedBand D hs c hu hv hx hpos hsm]
  exact combineWaves _ _ (by exact_mod_cast (Fintype.card_pos (α := G) : 1 ≤ Fintype.card G))
    (by simpa [atomSum] using hD) hd

private lemma expansion : Frozen.Expansion :=
  open Filter in by
  classical
  intro G _ _ sh hs D
  refine ⟨thetaSum D, ?_⟩
  intro A e he
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_all.mpr (fun c => summedApprox D hs c he))
  let T := insert (0:ℝ) (A ∪ B)
  let S := T ∪ T.image Neg.neg
  have hb : B ⊆ S := fun _ h => Finset.mem_union_left _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ h))
  have hh : ∀ t ∈ S, -t ∈ S := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
    · obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_union_left _ (by simpa using hs')
  obtain ⟨X,hX⟩ := eventually_atTop.mp (eventually_all.mpr (hB S hb))
  refine ⟨S,max 3 X, Finset.mem_union_left _ (Finset.mem_insert_self _ _),
    fun _ ha => Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ ha)), hh, le_max_left _ _, ?_⟩
  intro c u v x hu hv hx
  change ‖(Frozen.J sh c u v x : ℂ) + thetaPart D S c u v x‖ ≤ e
  rw [thetaNorm D S hh]
  exact hX x ((le_max_right _ _).trans hx) c u hu v hv

theorem frozenCore : Frozen.Statement := by
  exact ⟨endpointCalendar, assemble expansion selection⟩
