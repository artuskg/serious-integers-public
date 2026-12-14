import row31_phasetests.BoundedWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

/-! Orbit closure by the Cesàro binomial kernel. We clear the common positive
denominator and sum the geometric error before dividing by the sample length. -/
noncomputable section
namespace Row31.Walk
open Filter Topology
open scoped ComplexConjugate

private lemma geom_lower (c v : ℂ) (hv : ‖v‖ = 1) (hv' : v ≠ 1) (n : ℕ) :
    -(‖c‖ * (2 / ‖v-1‖)) ≤ ∑ j ∈ Finset.range n, (c*v^j).re := by
  rw [← Complex.re_sum, ← Finset.mul_sum, geom_sum_eq hv']
  apply le_trans _ (neg_le.mpr (show -(c * ((v^n - 1)/(v-1))).re ≤
    ‖c * ((v^n - 1)/(v-1))‖ from (neg_le_abs _).trans (Complex.abs_re_le_norm _)))
  apply neg_le_neg
  rw [norm_mul,norm_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow,hv,one_pow,norm_one]; norm_num)

private lemma cesaro {ι : Type} [Fintype ι] (c v : ι → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (hc : ∀ i j, v i = v j → 0 ≤ (c i * conj (c j)).re)
    (M : ℝ) (h : ∀ m : ℕ, ‖∑ i, c i * v i ^ m‖^2 ≤ M) :
    ∑ i, ‖c i‖^2 ≤ M := by
  classical
  let a := fun i j => c i * conj (c j)
  let r := fun i j => v i * conj (v j)
  let E := fun i j => ‖a i j‖ * (2 / ‖r i j - 1‖)
  have step (n : ℕ) (i j : ι) :
      (n : ℝ) * (if i = j then ‖c i‖^2 else 0) - E i j ≤
        ∑ m ∈ Finset.range n, (a i j * r i j ^ m).re := by
    have hp : 0 ≤ E i j := by unfold E; positivity
    by_cases he : v i = v j
    · have hr : r i j = 1 := by simp [r,he,Complex.mul_conj',hv]
      simp only [hr,one_pow,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      apply (sub_le_self _ hp).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split_ifs with hij
      · subst j
        simp [a,Complex.mul_conj', ← Complex.ofReal_pow]
      exact hc i j he
    have hne : r i j ≠ 1 := by
      rw [show r i j = v i / v j by rw [div_eq_mul_inv, Complex.inv_eq_conj (hv j)]]
      exact fun heq => he ((div_eq_one_iff_eq (norm_ne_zero_iff.mp (by rw [hv]; norm_num))).mp heq)
    have hij : i ≠ j := fun h₀ => he (congrArg v h₀)
    simp only [hij, ↓reduceIte, mul_zero, zero_sub]
    exact geom_lower _ _ (by simp [r,hv]) hne n
  have decomp (m : ℕ) : (∑ i, ∑ j, (a i j * r i j ^ m).re) = ‖∑ i, c i * v i ^ m‖^2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, Finset.sum_mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_pow]
    unfold a r
    rw [mul_pow]
    congr 1
    ring
  have allN (n : ℕ) :
      (n : ℝ) * (∑ i, ‖c i‖^2) - (∑ i, ∑ j, E i j) ≤ (n : ℝ) * M := by
    calc
      _ = ∑ i, ∑ j, ((n : ℝ) * (if i = j then ‖c i‖^2 else 0) - E i j) := by
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, ∑ m ∈ Finset.range n, (a i j * r i j ^ m).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => step n i j
      _ = ∑ m ∈ Finset.range n, ∑ i, ∑ j, (a i j * r i j ^ m).re := by
        conv_lhs => enter [2,i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      _ ≤ ∑ _m ∈ Finset.range n, M := Finset.sum_le_sum fun m _ => (decomp m).trans_le (h m)
      _ = _ := by simp
  by_contra! hl
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑ i, ∑ j, E i j) / ((∑ i, ‖c i‖^2) - M))
  linarith [(div_lt_iff₀ (sub_pos.mpr hl)).mp hn, allN n]

variable {s : ℕ}

private abbrev Multi (s l : ℕ) := Fin s → Fin (l+1)
private def mode {l : ℕ} (z : Fin s → ℂ) (a : Multi s l) := ∏ i, z i ^ (a i).val
private def weight {l : ℕ} (a : Multi s l) : ℝ := ∏ i, (l.choose (a i).val : ℝ)

private lemma mode_norm {l : ℕ} {z : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1) (a : Multi s l) :
    ‖mode z a‖ = 1 := by simp [mode,norm_prod,hz]

private lemma diagonal (s l : ℕ) :
    (∑ a : Multi s l, weight a ^ 2) = (l.centralBinom : ℝ)^s := by
  have h : (∑ j : Fin (l+1), (l.choose j.val : ℝ)^2) = (l.centralBinom : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (l.choose k : ℝ)^2)]
    exact_mod_cast Nat.sum_range_choose_sq l
  simp only [weight, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin s) (j : Fin (l+1)) => (l.choose j.val : ℝ)^2)]
  simp [h]

private lemma expansion (z w : Fin s → ℂ) (m l : ℕ) :
    (∑ a : Multi s l, ((weight a : ℂ) * conj (mode w a)) * mode z a ^ m) =
      ∏ i, (z i ^ m * conj (w i) + 1)^l := by
  have hs (i : Fin s) : (z i ^ m * conj (w i) + 1)^l =
      ∑ k : Fin (l+1), (z i ^ m * conj (w i))^k.val * (l.choose k.val : ℂ) := by
    rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => (z i ^ m * conj (w i))^k * (l.choose k : ℂ))]
    simp
  simp_rw [hs]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [weight, mode, Complex.ofReal_prod, Complex.ofReal_natCast, map_prod, map_pow,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m]
  ring

/-- The squared product before division by the positive central-binomial factor. -/
def kernel (z w : Fin s → ℂ) (m l : ℕ) : ℝ :=
  ‖∏ i, (z i ^ m * conj (w i) + 1)^l‖^2

private lemma mode_eq {l : ℕ} {z w : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, ‖w i‖ = 1) (h : ∀ e, mono z e = 1 → mono w e = 1)
    {a b : Multi s l} (he : mode z a = mode z b) : mode w a = mode w b := by
  let ex (c : Multi s l) : Fin s → ℤ := fun i => (c i).val
  have aux (u : Fin s → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
      mono u (ex a - ex b) = 1 ↔ mode u a = mode u b := by
    have hn : ∀ i, u i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    rw [mono_sub hn, div_eq_one_iff_eq (mono_ne hn _)]
    simp only [mono, ex, zpow_natCast, mode]
  exact (aux w hw).mp (h _ ((aux z hz).mpr he))

theorem central_le {z w : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (h : ∀ e, mono z e = 1 → mono w e = 1) (l : ℕ) (M : ℝ)
    (hM : ∀ m, kernel z w m l ≤ M) : (l.centralBinom : ℝ)^s ≤ M := by
  let c (a : Multi s l) := (weight a : ℂ) * conj (mode w a)
  have hp (a : Multi s l) : 0 ≤ weight a := by unfold weight; positivity
  have hc (a b : Multi s l) (he : mode z a = mode z b) : 0 ≤ (c a * conj (c b)).re := by
    have hw' := mode_eq hz hw h he
    have eq : c a * conj (c b) = ((weight a * weight b : ℝ) : ℂ) := by
      simp only [c, hw', map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Complex.ofReal_mul]
      rw [mul_mul_mul_comm, Complex.conj_mul', mode_norm hw]
      simp
    rw [eq,Complex.ofReal_re]
    exact mul_nonneg (hp a) (hp b)
  have hg := cesaro c (fun a => mode z a) (mode_norm hz) hc M
    (fun m => by unfold c; rw [expansion]; exact hM m)
  simpa only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _),
    Complex.norm_conj, mode_norm hw, mul_one, diagonal] using hg

private lemma coordinate {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x * conj y + 1‖^2 + ‖x-y‖^2 = 4 := by
  have h : ‖x * conj y + 1‖ = ‖x + y‖ := by
    have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
    have he : x * conj y + 1 = (x+y)/y := by rw [add_div,div_self hn,div_eq_mul_inv,Complex.inv_eq_conj hy]
    rw [he,norm_div,hy,div_one]
  rw [h,parallelogram_law_with_norm ℝ,hx,hy]
  norm_num

private lemma kernel_upper {z w : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, ‖w i‖ = 1) (m l : ℕ) {δ : ℝ} (hd : 0 < δ)
    (miss : ∃ i, δ ≤ ‖z i ^ m - w i‖) :
    kernel z w m l ≤ (4^l : ℝ)^s * (1 - δ^2 / 4)^l := by
  classical
  let t (i : Fin s) := ‖z i ^ m * conj (w i) + 1‖^2
  have eq (i : Fin s) : t i + ‖z i ^ m - w i‖^2 = 4 :=
    coordinate (by rw [norm_pow,hz,one_pow]) (hw i)
  obtain ⟨i,hi⟩ := miss
  have ht (j : Fin s) : 0 ≤ t j := sq_nonneg _
  have ha : (∏ j, t j) ≤ (4 : ℝ)^s * (1 - δ^2 / 4) := by
    have h₁ : t i ≤ 4 * (1 - δ^2 / 4) := by nlinarith [eq i]
    have h₂ : (∏ j ∈ Finset.univ.erase i, t j) ≤ ∏ _j ∈ Finset.univ.erase i, (4 : ℝ) :=
      Finset.prod_le_prod₀ (fun j _ => ht j) (fun j _ => by nlinarith [eq j, sq_nonneg ‖z j ^ m - w j‖])
    rw [← Finset.prod_erase_mul _ t (Finset.mem_univ i)]
    refine (mul_le_mul h₂ h₁ (ht i) (by positivity)).trans_eq ?_
    rw [← mul_assoc, Finset.prod_erase_mul _ (fun _ : Fin s => (4 : ℝ)) (Finset.mem_univ i)]
    simp
  have h₃ := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => ht j) ha l
  unfold kernel
  simp only [norm_prod, norm_pow, Finset.prod_pow]
  unfold t at h₃
  rw [Finset.prod_pow, mul_pow] at h₃
  simpa only [← pow_mul, Nat.mul_comm 2 l, Nat.mul_comm s l] using h₃

/-- Necessity and sufficiency for the forward orbit, with no independence premise. -/
theorem closure_iff (z w : Fin s → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    w ∈ closure (Set.range fun m : ℕ => fun i => z i ^ m) ↔
    (∀ i, ‖w i‖ = 1) ∧ ∀ e, mono z e = 1 → mono w e = 1 := by
  constructor
  · intro h
    have hw (i : Fin s) : ‖w i‖ = 1 := by
      apply closure_minimal (s := Set.range fun m : ℕ => fun j => z j ^ m)
        (t := {v : Fin s → ℂ | ‖v i‖ = 1}) _ (isClosed_eq (continuous_apply i).norm continuous_const) h
      rintro _ ⟨m,rfl⟩
      simp [norm_pow,hz]
    refine ⟨hw, fun e he => ?_⟩
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
    have hc (i : Fin s) : Tendsto (fun n => u n i ^ e i) atTop (𝓝 (w i ^ e i)) :=
      ((continuousAt_apply i w).zpow₀ (e i)
        (.inl (norm_ne_zero_iff.mp (by rw [hw]; norm_num)))).tendsto.comp ht
    apply tendsto_nhds_unique (tendsto_finsetProd Finset.univ (fun i _ => hc i))
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    obtain ⟨m,hm⟩ := hu n
    simp only [← hm]
    calc
      (1 : ℂ) = (mono z e)^m := by rw [he,one_pow]
      _ = _ := by
        unfold mono
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (z i ^ e i)^m = (z i ^ m) ^ e i
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (z i), ← zpow_mul, mul_comm]
  · rintro ⟨hw,h⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ := min ε 1
    have hd : 0 < δ := lt_min hε one_pos
    have hd' : δ ≤ 1 := min_le_right _ _
    let r := 1 - δ^2 / 4
    have hr : 0 ≤ r := by unfold r; nlinarith
    have hr' : r < 1 := by unfold r; nlinarith
    have ht := tendsto_pow_const_mul_const_pow_of_lt_one s hr hr'
    obtain ⟨l,hl,hl'⟩ := ((eventually_ge_atTop 4).and (ht.eventually (gt_mem_nhds one_pos))).exists
    by_contra! hnone
    have miss (m : ℕ) : ∃ i, δ ≤ ‖z i ^ m - w i‖ := by
      by_contra! hclose
      apply (hnone _ ⟨m,rfl⟩).not_gt
      rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hε]
      exact fun i => (hclose i).trans_le (min_le_left _ _)
    have hc : (0 : ℝ) < l.centralBinom := by exact_mod_cast Nat.centralBinom_pos l
    have hlower := central_le hz hw h l _ (fun m => kernel_upper hz hw m l hd (miss m))
    have h₄ : (4 : ℝ)^l ≤ (l : ℝ) * l.centralBinom :=
      by exact_mod_cast (Nat.four_pow_lt_mul_centralBinom l hl).le
    apply (not_lt_of_ge hlower)
    calc
      _ ≤ ((l : ℝ) * (l.centralBinom : ℝ))^s * r^l :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₄ s) (pow_nonneg hr _)
      _ = ((l : ℝ)^s * r^l) * (l.centralBinom : ℝ)^s := by ring
      _ < _ := mul_lt_of_lt_one_left (by positivity) hl'

/-- A finite list of exact monomial implications describes the forward closure
after embedding a cleared tuple into the complex numbers. -/
theorem closure_box {K : Type*} [Field K] [NumberField K] {d D : ℕ}
    (σ : K →+* ℂ) (z : Fin s → K) (hz : ∀ i, ‖σ (z i)‖ = 1)
    (hD : 0 < D) (hd : Module.finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D) (w : Fin s → ℂ) :
    w ∈ closure (Set.range fun m : ℕ => fun i => σ (z i) ^ m) ↔
    (∀ i, ‖w i‖ = 1) ∧ ∀ e, box e (bound s d D) →
        mono (σ ∘ z) e = 1 → mono w e = 1 := by
  have hn (i : Fin s) : z i ≠ 0 := by
    intro h
    simpa [h] using hz i
  have map_iff (e : Fin s → ℤ) : mono (σ ∘ z) e = 1 ↔ mono z e = 1 := by
    have h : mono (σ ∘ z) e = σ (mono z e) := by simp [mono,map_prod,map_zpow₀]
    rw [h, map_eq_one_iff σ σ.injective]
  refine (closure_iff (σ ∘ z) w hz).trans ?_
  apply and_congr_right
  intro hw
  simp_rw [map_iff]
  exact (test_box w (fun i => norm_ne_zero_iff.mp (by rw [hw]; norm_num)) hn hD hd hi hb).symm

end Row31.Walk
end
