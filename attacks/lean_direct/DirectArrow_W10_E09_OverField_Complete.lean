import AbcInequalityFields
import SzpiroConjectureSharp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section


/- ShortChange -/
namespace W10
open WeierstrassCurve

variable {F : Type} [Field F] [CharZero F]

def shortChange (W : WeierstrassCurve F) (u : Fˣ) : VariableChange F :=
  ⟨u, -W.b₂ / 12, -W.a₁ / 2, -(W.a₃ + (-W.b₂ / 12) * W.a₁) / 2⟩

theorem shortChange_a1 (W : WeierstrassCurve F) (u : Fˣ) :
    (shortChange W u • W).a₁ = 0 := by
  simp only [variableChange_a₁, shortChange]
  ring

theorem shortChange_a2 (W : WeierstrassCurve F) (u : Fˣ) :
    (shortChange W u • W).a₂ = 0 := by
  simp only [variableChange_a₂, shortChange, b₂]
  ring

theorem shortChange_a3 (W : WeierstrassCurve F) (u : Fˣ) :
    (shortChange W u • W).a₃ = 0 := by
  simp only [variableChange_a₃, shortChange]
  ring

theorem shortChange_a4 (W : WeierstrassCurve F) (u : Fˣ) :
    (shortChange W u • W).a₄ = -((↑(u⁻¹) : F) ^ 4) * W.c₄ / 48 := by
  simp only [variableChange_a₄, shortChange, c₄, b₂, b₄]
  ring

theorem shortChange_a6 (W : WeierstrassCurve F) (u : Fˣ) :
    (shortChange W u • W).a₆ = -((↑(u⁻¹) : F) ^ 6) * W.c₆ / 864 := by
  simp only [variableChange_a₆, shortChange, c₆, b₂, b₄, b₆]
  ring

omit [CharZero F] in
theorem shortChange_delta (W : WeierstrassCurve F) (u : Fˣ) :
    (shortChange W u • W).Δ = (↑(u⁻¹) : F) ^ 12 * W.Δ := by
  exact variableChange_Δ W (shortChange W u)

open SzpiroConjectureSharp.Corollaries

def curveX (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / (1728 * W.Δ)

theorem curveX_sub_one (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    curveX W - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
  have hden : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero (by norm_num) hΔ
  unfold curveX
  apply (eq_div_iff hden).mpr
  rw [sub_mul, div_mul_cancel₀ _ hden, one_mul]
  linear_combination - W.c_relation

omit [CharZero F] in
theorem curveX_jInv (W : WeierstrassCurve F) :
    curveX W = jInv W / 1728 := by
  simp only [curveX, jInv, div_div, mul_comm W.Δ (1728 : F)]

theorem curveX_ne_zero (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc4 : W.c₄ ≠ 0) : curveX W ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 3 hc4) (mul_ne_zero (by norm_num) hΔ)

theorem curveX_ne_one (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc6 : W.c₆ ≠ 0) : curveX W ≠ 1 := by
  have h : curveX W - 1 ≠ 0 := by
    rw [curveX_sub_one W hΔ]
    exact div_ne_zero (pow_ne_zero 2 hc6) (mul_ne_zero (by norm_num) hΔ)
  exact sub_ne_zero.mp h

theorem jInv_eq_mul_curveX (W : WeierstrassCurve F) :
    jInv W = 1728 * curveX W := by
  rw [curveX_jInv]
  field_simp

omit [CharZero F] in
theorem jInv_c4_zero (W : WeierstrassCurve F) (hc4 : W.c₄ = 0) :
    jInv W = 0 := by
  simp [jInv, hc4]

omit [CharZero F] in
theorem jInv_c6_zero (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc6 : W.c₆ = 0) : jInv W = 1728 := by
  apply (div_eq_iff hΔ).mpr
  have h := W.c_relation
  simpa only [hc6, zero_pow (by decide : 2 ≠ 0), sub_zero] using h.symm

end W10


/- LocalModels -/
namespace W10
open NumberField IsDedekindDomain
open SzpiroConjectureSharp.Corollaries
variable {F : Type} [Field F] [NumberField F]

lemma integral_invariants (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hW : IntegralAt v W) :
    v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1 := by
  have hW' : W.a₁ ∈ (v.valuation F).integer ∧ W.a₂ ∈ (v.valuation F).integer ∧
      W.a₃ ∈ (v.valuation F).integer ∧ W.a₄ ∈ (v.valuation F).integer ∧
      W.a₆ ∈ (v.valuation F).integer := by
    simpa only [IntegralAt, DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero,
      Valuation.mem_integer_iff] using hW
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨W.a₁, hW'.1⟩, ⟨W.a₂, hW'.2.1⟩, ⟨W.a₃, hW'.2.2.1⟩,
      ⟨W.a₄, hW'.2.2.2.1⟩, ⟨W.a₆, hW'.2.2.2.2⟩⟩
  have hmap : W₀.map (v.valuation F).integer.subtype = W := by ext <;> rfl
  rw [← hmap, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.property, W₀.c₆.property, W₀.Δ.property⟩

lemma integral_c4 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hW : IntegralAt v W) : v.valuation F W.c₄ ≤ 1 := (integral_invariants v W hW).1
lemma integral_c6 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hW : IntegralAt v W) : v.valuation F W.c₆ ≤ 1 := (integral_invariants v W hW).2.1
lemma integral_delta (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hW : IntegralAt v W) : v.valuation F W.Δ ≤ 1 := (integral_invariants v W hW).2.2

omit [NumberField F] in
lemma jInv_variableChange (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F) :
    jInv (C • W) = jInv W := by
  simp only [jInv, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 C.u⁻¹.ne_zero)

lemma jInv_model (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (h : IsModelAt v W W') : jInv W' = jInv W := by
  obtain ⟨⟨C, rfl⟩, _⟩ := h
  exact jInv_variableChange W C

lemma model_delta_ne_zero (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (h : IsModelAt v W W') (hΔ : W.Δ ≠ 0) : W'.Δ ≠ 0 := by
  obtain ⟨⟨C, rfl⟩, _⟩ := h
  rw [WeierstrassCurve.variableChange_Δ]
  exact mul_ne_zero (pow_ne_zero _ C.u⁻¹.ne_zero) hΔ

lemma exists_integral_order (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (hx : x ≠ 0) (h : v.valuation F x ≤ 1) :
    ∃ n : ℕ, v.valuation F x = WithZero.exp (-(n : ℤ)) := by
  have hvx : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hlog : WithZero.log (v.valuation F x) ≤ 0 := by
    rwa [WithZero.log_le_iff_le_exp hvx, WithZero.exp_zero]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hlog)
  refine ⟨n, ?_⟩
  have hln : WithZero.log (v.valuation F x) = -(n : ℤ) := by omega
  rw [← hln, WithZero.exp_log hvx]

lemma valuation_scaled_le_one (v : HeightOneSpectrum (𝓞 F)) (a : F)
    (t : Fˣ) (k i : ℕ) (ht : v.valuation F (t : F) = WithZero.exp (-(k : ℤ)))
    (ha : v.valuation F a ≤ WithZero.exp (k : ℤ)) (hi : 1 ≤ i) :
    v.valuation F ((t : F) ^ i * a) ≤ 1 := by
  rw [map_mul, map_pow, ht]
  apply (mul_le_mul_of_nonneg_left ha zero_le).trans
  simp only [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add,
    WithZero.exp_le_one_iff]
  have hi' : (1 : ℤ) ≤ i := by exact_mod_cast hi
  have hk : (0 : ℤ) ≤ k := by omega
  have hprod := mul_nonneg (sub_nonneg.mpr hi') hk
  nlinarith

lemma exists_integral_model (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    ∃ W', IsModelAt v W W' := by
  let q₁ := WithZero.log (v.valuation F W.a₁)
  let q₂ := WithZero.log (v.valuation F W.a₂)
  let q₃ := WithZero.log (v.valuation F W.a₃)
  let q₄ := WithZero.log (v.valuation F W.a₄)
  let q₆ := WithZero.log (v.valuation F W.a₆)
  let k : ℕ := q₁.natAbs + q₂.natAbs + q₃.natAbs + q₄.natAbs + q₆.natAbs
  have h₁ : q₁ ≤ (k : ℤ) := by dsimp [k]; have := Int.le_natAbs (a := q₁); omega
  have h₂ : q₂ ≤ (k : ℤ) := by dsimp [k]; have := Int.le_natAbs (a := q₂); omega
  have h₃ : q₃ ≤ (k : ℤ) := by dsimp [k]; have := Int.le_natAbs (a := q₃); omega
  have h₄ : q₄ ≤ (k : ℤ) := by dsimp [k]; have := Int.le_natAbs (a := q₄); omega
  have h₆ : q₆ ≤ (k : ℤ) := by dsimp [k]; have := Int.le_natAbs (a := q₆); omega
  obtain ⟨t, ht⟩ := v.valuation_surjective F (WithZero.exp (-(k : ℤ)))
  have ht0 : t ≠ 0 := by
    intro h; rw [h, map_zero] at ht; exact WithZero.exp_ne_zero ht.symm
  let t' : Fˣ := Units.mk0 t ht0
  let C : WeierstrassCurve.VariableChange F := ⟨t'⁻¹, 0, 0, 0⟩
  refine ⟨C • W, ⟨⟨C, rfl⟩, ?_⟩⟩
  simp only [IntegralAt, DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero,
    WeierstrassCurve.variableChange_def, C, inv_inv, zero_mul, mul_zero,
    add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_one] using valuation_scaled_le_one v W.a₁ t' k 1 ht
      (WithZero.le_exp_of_log_le h₁) (by omega)
  · exact valuation_scaled_le_one v W.a₂ t' k 2 ht (WithZero.le_exp_of_log_le h₂) (by omega)
  · exact valuation_scaled_le_one v W.a₃ t' k 3 ht (WithZero.le_exp_of_log_le h₃) (by omega)
  · exact valuation_scaled_le_one v W.a₄ t' k 4 ht (WithZero.le_exp_of_log_le h₄) (by omega)
  · exact valuation_scaled_le_one v W.a₆ t' k 6 ht (WithZero.le_exp_of_log_le h₆) (by omega)

lemma minDisc_set_nonempty (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) :
    {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}.Nonempty := by
  obtain ⟨W', hW'⟩ := exists_integral_model v W
  obtain ⟨n, hn⟩ := exists_integral_order v W'.Δ (model_delta_ne_zero v W W' hW' hΔ)
    (integral_delta v W' hW'.2)
  refine ⟨n, W', hW', ?_⟩
  simp only [DivAt, hn, WithZero.exp_le_exp]
  omega

lemma minDisc_le_of_model (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hW' : IsModelAt v W W') (n : ℕ) (hn : ¬ DivAt v W'.Δ (n + 1)) :
    minDiscOrd v W ≤ n := by
  exact Nat.sInf_le ⟨W', hW', hn⟩

lemma minimal_model_valuation (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hW' : IsModelAt v W W')
    (hn : ¬ DivAt v W'.Δ (minDiscOrd v W + 1)) :
    v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ)) := by
  obtain ⟨n, hval⟩ := exists_integral_order v W'.Δ (model_delta_ne_zero v W W' hW' hΔ)
    (integral_delta v W' hW'.2)
  have hn' : ¬ DivAt v W'.Δ (n + 1) := by
    simp only [DivAt, hval, WithZero.exp_le_exp]; omega
  have hle := minDisc_le_of_model v W W' hW' n hn'
  have hge : n ≤ minDiscOrd v W := by
    simp only [DivAt, hval, WithZero.exp_le_exp] at hn
    omega
  have : n = minDiscOrd v W := le_antisymm hge hle
  simpa only [this] using hval

lemma exists_minimalModel (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) :
    ∃ W', IsModelAt v W W' ∧
      v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ)) ∧
      (condExp v W = 1 → ¬ DivAt v W'.c₄ 1) := by
  classical
  by_cases hc : condExp v W = 1
  · have hD : minDiscOrd v W ≠ 0 := by
      intro hD
      simp only [condExp, hD, ite_true] at hc
      omega
    have hex : ∃ W', IsModelAt v W W' ∧
        ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 := by
      by_contra h
      have hc' : condExp v W = 2 := by simp only [condExp, hD, h, ite_false]
      omega
    obtain ⟨W', hW', hn, hc4⟩ := hex
    exact ⟨W', hW', minimal_model_valuation v W W' hΔ hW' hn, fun _ => hc4⟩
  · have hmem := Nat.sInf_mem (minDisc_set_nonempty v W hΔ)
    obtain ⟨W', hW', hn⟩ := hmem
    exact ⟨W', hW', minimal_model_valuation v W W' hΔ hW' hn, fun h => (hc h).elim⟩

lemma valuation_eq_one_cofinite (x : F) (hx : x ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.valuation F x = 1 := by
  have h₁ : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F x ≤ 1 := by
    rw [Filter.eventually_cofinite]
    simpa only [HeightOneSpectrum.Support, not_le] using HeightOneSpectrum.Support.finite (𝓞 F) x
  have h₂ : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F x⁻¹ ≤ 1 := by
    rw [Filter.eventually_cofinite]
    simpa only [HeightOneSpectrum.Support, not_le] using HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹
  filter_upwards [h₁, h₂] with v h₁ h₂
  have hpos : 0 < v.valuation F x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).2 hx)
  rw [map_inv₀, inv_le_one₀ hpos] at h₂
  exact le_antisymm h₁ h₂

lemma integral_cofinite (W : WeierstrassCurve F) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, IntegralAt v W := by
  have hex (x : F) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F x ≤ 1 := by
    rw [Filter.eventually_cofinite]
    simpa only [HeightOneSpectrum.Support, not_le] using HeightOneSpectrum.Support.finite (𝓞 F) x
  filter_upwards [hex W.a₁, hex W.a₂, hex W.a₃, hex W.a₄, hex W.a₆] with v h₁ h₂ h₃ h₄ h₆
  simpa only [IntegralAt, DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero] using
    And.intro h₁ (And.intro h₂ (And.intro h₃ (And.intro h₄ h₆)))

lemma minDisc_eq_zero_of_integral_unit (v : HeightOneSpectrum (𝓞 F))
    (W : WeierstrassCurve F) (hW : IntegralAt v W) (hΔ : v.valuation F W.Δ = 1) :
    minDiscOrd v W = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply minDisc_le_of_model v W W ⟨⟨1, by simp⟩, hW⟩ 0
  norm_num [DivAt, hΔ]

lemma minDisc_condExp_cofinite (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      minDiscOrd v W = 0 ∧ condExp v W = 0 := by
  filter_upwards [integral_cofinite W, valuation_eq_one_cofinite W.Δ hΔ] with v hW hvΔ
  have hm := minDisc_eq_zero_of_integral_unit v W hW hvΔ
  exact ⟨hm, by simp only [condExp, hm, ite_true]⟩

lemma finite_support_minDisc (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (fun v : HeightOneSpectrum (𝓞 F) => minDiscOrd v W).HasFiniteSupport := by
  have h := (minDisc_condExp_cofinite W hΔ).mono fun _ h => h.1
  simpa only [Filter.eventually_cofinite, Function.HasFiniteSupport, Function.support] using h

lemma finite_support_condExp (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (fun v : HeightOneSpectrum (𝓞 F) => condExp v W).HasFiniteSupport := by
  have h := (minDisc_condExp_cofinite W hΔ).mono fun _ h => h.2
  simpa only [Filter.eventually_cofinite, Function.HasFiniteSupport, Function.support] using h

lemma isModelAt_trans (v : HeightOneSpectrum (𝓞 F)) (W W' W'' : WeierstrassCurve F)
    (h : IsModelAt v W W') (h' : IsModelAt v W' W'') : IsModelAt v W W'' := by
  obtain ⟨⟨C, rfl⟩, _⟩ := h
  obtain ⟨⟨C', rfl⟩, h'⟩ := h'
  exact ⟨⟨C' * C, by rw [mul_smul]⟩, h'⟩

lemma minimal_no_scale (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hW' : IsModelAt v W W')
    (hmin : v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ)))
    (C : WeierstrassCurve.VariableChange F)
    (hCu : v.valuation F (C.u : F) = WithZero.exp (-1 : ℤ)) :
    ¬ IntegralAt v (C • W') := by
  intro hC
  have hmodel : IsModelAt v W (C • W') :=
    isModelAt_trans v W W' (C • W') hW' ⟨⟨C, rfl⟩, hC⟩
  have hΔ' : W'.Δ ≠ 0 := by
    intro h; rw [h, map_zero] at hmin; exact WithZero.exp_ne_zero hmin.symm
  have hΔC : (C • W').Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ C.u⁻¹.ne_zero) hΔ'
  obtain ⟨n, hn⟩ := exists_integral_order v (C • W').Δ hΔC (integral_delta v _ hC)
  have hnot : ¬ DivAt v (C • W').Δ (n + 1) := by
    simp only [DivAt, hn, WithZero.exp_le_exp]; omega
  have hle := minDisc_le_of_model v W (C • W') hmodel n hnot
  have hval : v.valuation F (C • W').Δ =
      WithZero.exp (12 - (minDiscOrd v W : ℤ)) := by
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val,
      map_inv₀, hCu, hmin]
    simp only [WithZero.inv_exp, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
      ← WithZero.exp_add]
    congr 1
  rw [hval, WithZero.exp_inj] at hn
  omega

lemma condExp_eq_of_minimal (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hW' : IsModelAt v W W')
    (hmin : v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ)))
    (hchoice : condExp v W = 1 → ¬ DivAt v W'.c₄ 1)
    (A : ℕ) (hA : v.valuation F W'.c₄ = WithZero.exp (-(A : ℤ))) :
    condExp v W = if minDiscOrd v W = 0 then 0 else if A = 0 then 1 else 2 := by
  classical
  by_cases hD : minDiscOrd v W = 0
  · simp only [condExp, hD, ite_true]
  by_cases hA0 : A = 0
  · have hex : ∃ U, IsModelAt v W U ∧
        ¬ DivAt v U.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v U.c₄ 1 := by
      refine ⟨W', hW', ?_, ?_⟩
      · simp only [DivAt, hmin, WithZero.exp_le_exp]; omega
      · simp only [DivAt, hA, hA0, Nat.cast_zero, neg_zero, WithZero.exp_zero]
        norm_num
    simp only [condExp, hD, hex, hA0, ite_false, ite_true]
  · have hnot : ¬ ∃ U, IsModelAt v W U ∧
        ¬ DivAt v U.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v U.c₄ 1 := by
      intro hex
      have hc : condExp v W = 1 := by simp only [condExp, hD, hex, ite_false, ite_true]
      apply hchoice hc
      simp only [DivAt, hA, WithZero.exp_le_exp]
      omega
    simp only [condExp, hD, hnot, hA0, ite_false]

lemma condExp_two_of_minimal_c4_zero (v : HeightOneSpectrum (𝓞 F))
    (W W' : WeierstrassCurve F) (hD : minDiscOrd v W ≠ 0)
    (hchoice : condExp v W = 1 → ¬ DivAt v W'.c₄ 1) (hA : W'.c₄ = 0) :
    condExp v W = 2 := by
  classical
  have hnot : ¬ ∃ U, IsModelAt v W U ∧
      ¬ DivAt v U.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v U.c₄ 1 := by
    intro hex
    have hc : condExp v W = 1 := by simp only [condExp, hD, hex, ite_false, ite_true]
    apply hchoice hc
    simp only [DivAt, hA, map_zero, zero_le]
  simp only [condExp, hD, hnot, ite_false]

end W10


/- LocalMinimality -/
namespace W10
open NumberField IsDedekindDomain
open SzpiroConjectureSharp.Corollaries
variable {F : Type} [Field F] [NumberField F]

lemma valuation_48 (v : HeightOneSpectrum (𝓞 F)) (e₂ e₃ : ℕ)
    (h₂ : v.valuation F (2 : F) = WithZero.exp (-(e₂ : ℤ)))
    (h₃ : v.valuation F (3 : F) = WithZero.exp (-(e₃ : ℤ))) :
    v.valuation F (48 : F) = WithZero.exp (-(4 * (e₂ : ℤ) + e₃)) := by
  have heq : (48 : F) = 2 ^ 4 * 3 := by norm_num
  rw [heq, map_mul, map_pow, h₂, h₃]
  simp only [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
  congr 1
  ring

lemma valuation_864 (v : HeightOneSpectrum (𝓞 F)) (e₂ e₃ : ℕ)
    (h₂ : v.valuation F (2 : F) = WithZero.exp (-(e₂ : ℤ)))
    (h₃ : v.valuation F (3 : F) = WithZero.exp (-(e₃ : ℤ))) :
    v.valuation F (864 : F) = WithZero.exp (-(5 * (e₂ : ℤ) + 3 * e₃)) := by
  have heq : (864 : F) = 2 ^ 5 * 3 ^ 3 := by norm_num
  rw [heq, map_mul, map_pow, map_pow, h₂, h₃]
  simp only [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
  congr 1
  ring

lemma shortChange_integral (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (u : Fˣ) (hu : v.valuation F (u : F) = WithZero.exp (-1 : ℤ))
    (e₂ e₃ : ℕ)
    (h₂ : v.valuation F (2 : F) = WithZero.exp (-(e₂ : ℤ)))
    (h₃ : v.valuation F (3 : F) = WithZero.exp (-(e₃ : ℤ)))
    (h₄ : v.valuation F W.c₄ ≤ WithZero.exp (-(4 + 4 * (e₂ : ℤ) + e₃)))
    (h₆ : v.valuation F W.c₆ ≤ WithZero.exp (-(6 + 5 * (e₂ : ℤ) + 3 * e₃))) :
    IntegralAt v (shortChange W u • W) := by
  have hu' : v.valuation F ((u⁻¹ : Fˣ) : F) = WithZero.exp (1 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, WithZero.inv_exp]
    norm_num
  have h48 := valuation_48 v e₂ e₃ h₂ h₃
  have h864 := valuation_864 v e₂ e₃ h₂ h₃
  simp only [IntegralAt, DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero,
    shortChange_a1, shortChange_a2, shortChange_a3, map_zero, zero_le, true_and,
    shortChange_a4, shortChange_a6, map_div₀, map_mul, Valuation.map_neg, map_pow, hu', h48, h864]
  constructor
  · calc
      (WithZero.exp (1 : ℤ)) ^ 4 * v.valuation F W.c₄ /
          WithZero.exp (-(4 * (e₂ : ℤ) + e₃)) ≤
        (WithZero.exp (1 : ℤ)) ^ 4 * WithZero.exp (-(4 + 4 * (e₂ : ℤ) + e₃)) /
          WithZero.exp (-(4 * (e₂ : ℤ) + e₃)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ zero_le) zero_le
      _ = 1 := by
        simp only [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add,
          ← WithZero.exp_sub]
        convert WithZero.exp_zero (M := ℤ) using 1
        congr 1
        ring
  · calc
      (WithZero.exp (1 : ℤ)) ^ 6 * v.valuation F W.c₆ /
          WithZero.exp (-(5 * (e₂ : ℤ) + 3 * e₃)) ≤
        (WithZero.exp (1 : ℤ)) ^ 6 * WithZero.exp (-(6 + 5 * (e₂ : ℤ) + 3 * e₃)) /
          WithZero.exp (-(5 * (e₂ : ℤ) + 3 * e₃)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ zero_le) zero_le
      _ = 1 := by
        simp only [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add,
          ← WithZero.exp_sub]
        convert WithZero.exp_zero (M := ℤ) using 1
        congr 1
        ring

lemma short_minimality (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hW' : IsModelAt v W W')
    (hmin : v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ)))
    (A B e₂ e₃ : ℕ)
    (hA : v.valuation F W'.c₄ = WithZero.exp (-(A : ℤ)))
    (hB : v.valuation F W'.c₆ = WithZero.exp (-(B : ℤ)))
    (h₂ : v.valuation F (2 : F) = WithZero.exp (-(e₂ : ℤ)))
    (h₃ : v.valuation F (3 : F) = WithZero.exp (-(e₃ : ℤ))) :
    A < 4 + 4 * e₂ + e₃ ∨ B < 6 + 5 * e₂ + 3 * e₃ := by
  by_contra! h
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hπ0 : π ≠ 0 := by
    intro heq; rw [heq, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  let u : Fˣ := Units.mk0 π hπ0
  have hCu : v.valuation F ((shortChange W' u).u : F) = WithZero.exp (-1 : ℤ) := hπ
  apply minimal_no_scale v W W' hW' hmin (shortChange W' u) hCu
  apply shortChange_integral v W' u hπ e₂ e₃ h₂ h₃
  · rw [hA, WithZero.exp_le_exp]; omega
  · rw [hB, WithZero.exp_le_exp]; omega

lemma short_minimality_c4_zero (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hW' : IsModelAt v W W')
    (hmin : v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ)))
    (B e₂ e₃ : ℕ) (hA : W'.c₄ = 0)
    (hB : v.valuation F W'.c₆ = WithZero.exp (-(B : ℤ)))
    (h₂ : v.valuation F (2 : F) = WithZero.exp (-(e₂ : ℤ)))
    (h₃ : v.valuation F (3 : F) = WithZero.exp (-(e₃ : ℤ))) :
    B < 6 + 5 * e₂ + 3 * e₃ := by
  by_contra! h
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hπ0 : π ≠ 0 := by
    intro heq; rw [heq, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  let u : Fˣ := Units.mk0 π hπ0
  have hCu : v.valuation F ((shortChange W' u).u : F) = WithZero.exp (-1 : ℤ) := hπ
  apply minimal_no_scale v W W' hW' hmin (shortChange W' u) hCu
  apply shortChange_integral v W' u hπ e₂ e₃ h₂ h₃
  · simp only [hA, map_zero, zero_le]
  · rw [hB, WithZero.exp_le_exp]; omega

lemma short_minimality_c6_zero (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (hW' : IsModelAt v W W')
    (hmin : v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ)))
    (A e₂ e₃ : ℕ) (hB : W'.c₆ = 0)
    (hA : v.valuation F W'.c₄ = WithZero.exp (-(A : ℤ)))
    (h₂ : v.valuation F (2 : F) = WithZero.exp (-(e₂ : ℤ)))
    (h₃ : v.valuation F (3 : F) = WithZero.exp (-(e₃ : ℤ))) :
    A < 4 + 4 * e₂ + e₃ := by
  by_contra! h
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hπ0 : π ≠ 0 := by
    intro heq; rw [heq, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  let u : Fˣ := Units.mk0 π hπ0
  have hCu : v.valuation F ((shortChange W' u).u : F) = WithZero.exp (-1 : ℤ) := hπ
  apply minimal_no_scale v W W' hW' hmin (shortChange W' u) hCu
  apply shortChange_integral v W' u hπ e₂ e₃ h₂ h₃
  · rw [hA, WithZero.exp_le_exp]; omega
  · simp only [hB, map_zero, zero_le]

end W10


/- Numerics -/
namespace W10

open Real

 theorem wild_local_absorption
    (A B D e₂ e₃ : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h₂ : 0 ≤ e₂) (h₃ : 0 ≤ e₃)
    (hmin : A < 4 + 4 * e₂ + e₃ ∨ B < 6 + 5 * e₂ + 3 * e₃)
    (hval : (D + (6 * e₂ + 3 * e₃) = 3 * A ∧ 3 * A ≤ 2 * B) ∨
      (D + (6 * e₂ + 3 * e₃) = 2 * B ∧ 2 * B ≤ 3 * A) ∨
      (3 * A = 2 * B ∧ 2 * B ≤ D + (6 * e₂ + 3 * e₃))) :
    D - max 0 (D + (6 * e₂ + 3 * e₃) - 3 * A) +
      6 * (if 3 * A = D + (6 * e₂ + 3 * e₃) ∧
        2 * B = D + (6 * e₂ + 3 * e₃) then 0 else 1) -
      2 * max 0 (3 * A - D - (6 * e₂ + 3 * e₃)) -
      3 * max 0 (2 * B - D - (6 * e₂ + 3 * e₃)) ≤
    6 * (if D = 0 then 0 else if A = 0 then 1 else 2) + (6 * e₂ + 3 * e₃) := by
  omega

 theorem exceptional_c4_zero_orders
    (B D e₂ e₃ : ℤ) (_hD : 0 ≤ D) (h₂ : 0 ≤ e₂) (h₃ : 0 ≤ e₃)
    (hB : B < 6 + 5 * e₂ + 3 * e₃)
    (hval : D + (6 * e₂ + 3 * e₃) = 2 * B) :
    D ≤ 6 * (if D = 0 then 0 else 2) + 4 * e₂ + 3 * e₃ := by
  omega

 theorem exceptional_c6_zero_orders
    (A D e₂ e₃ : ℤ) (_hD : 0 ≤ D) (h₂ : 0 ≤ e₂) (_h₃ : 0 ≤ e₃)
    (hA : A < 4 + 4 * e₂ + e₃)
    (hval : D + (6 * e₂ + 3 * e₃) = 3 * A) :
    D ≤ 6 * (if D = 0 then 0 else 2) + 6 * e₂ := by
  omega


abbrev abcConstant (d m : ℕ) : ℕ :=
  2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2)

abbrev archiveConstant (d m : ℕ) : ℕ := 7 * abcConstant d m + 72

 theorem log_1728_decomposition :
    Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
  calc
    Real.log (1728 : ℝ) = Real.log ((2 : ℝ)^6 * 3^3) := by norm_num
    _ = 6 * Real.log 2 + 3 * Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num

 theorem elementary_log_bounds :
    0 ≤ Real.log (1728 : ℝ) ∧ Real.log (1728 : ℝ) ≤ 12 ∧
      0 ≤ Real.log (2 : ℝ) ∧ Real.log (2 : ℝ) ≤ 1 := by
  have h₂ : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h₃ : Real.log (3 : ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  refine ⟨Real.log_nonneg (by norm_num), ?_, Real.log_nonneg (by norm_num), h₂⟩
  rw [log_1728_decomposition]
  linarith

 theorem archive_log_budget :
    (5 / 2 : ℝ) * Real.log 1728 + (7 / 2 : ℝ) * Real.log 2 ≤ 67 / 2 := by
  obtain ⟨_, ha, _, hb⟩ := elementary_log_bounds
  linarith

 theorem absorption_with_archive_budget
    (m : ℕ) (H h R T δ K : ℝ) (hK : 0 ≤ K)
    (habc : h ≤ (1 + 1 / (36 * (m : ℝ) + 41)) * (R + δ) + K)
    (hcomp : h ≤ H + Real.log 1728)
    (hlocal : H ≤ 6 * (h - R) + 6 * T + 2 * Real.log 1728 + 3 * Real.log 2) :
    H ≤ (6 + 1 / ((m : ℝ) + 1)) * (T + δ) + 7 * K + 72 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp : 0 < 36 * (m : ℝ) + 41 := by positivity
  have hp1 : 0 ≤ 36 * (m : ℝ) + 42 := by positivity
  have hi : (36 * (m : ℝ) + 41) * (1 / (36 * (m : ℝ) + 41)) = 1 := by
    field_simp
  have ha := mul_le_mul_of_nonneg_left habc hp.le
  have hfactor : (36 * (m : ℝ) + 41) * (1 + 1 / (36 * (m : ℝ) + 41)) =
      36 * (m : ℝ) + 42 := by
    rw [mul_add, mul_one, hi]
    ring
  rw [mul_add, ← mul_assoc, hfactor] at ha
  have hl := mul_le_mul_of_nonneg_left hlocal hp1
  have hcore : (36 * (m : ℝ) + 36) * H ≤
      6 * (36 * (m : ℝ) + 42) * (T + δ) +
      6 * (36 * (m : ℝ) + 41) * K +
      (72 * (m : ℝ) + 90) * Real.log 1728 +
      (108 * (m : ℝ) + 126) * Real.log 2 := by
    linarith only [ha, hl, hcomp]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hid : (36 * (m : ℝ) + 36) * (6 + 1 / ((m : ℝ) + 1)) =
      6 * (36 * (m : ℝ) + 42) := by
    field_simp [hm1]
    ring
  obtain ⟨_, hlog₁', _, hlog₂'⟩ := elementary_log_bounds
  have hKa : 0 ≤ (36 * (m : ℝ) + 6) * K := mul_nonneg (by positivity) hK
  have hlog₁a : (72 * (m : ℝ) + 90) * Real.log 1728 ≤
      (72 * (m : ℝ) + 90) * 12 :=
    mul_le_mul_of_nonneg_left hlog₁' (by positivity)
  have hlog₂a : (108 * (m : ℝ) + 126) * Real.log 2 ≤
      (108 * (m : ℝ) + 126) * 1 :=
    mul_le_mul_of_nonneg_left hlog₂' (by positivity)
  have hfinal : (36 * (m : ℝ) + 36) * H ≤
      (36 * (m : ℝ) + 36) *
        ((6 + 1 / ((m : ℝ) + 1)) * (T + δ) + 7 * K + 72) := by
    rw [mul_add, mul_add, ← mul_assoc, hid]
    linarith only [hcore, hKa, hlog₁a, hlog₂a, hm]
  exact (mul_le_mul_iff_right₀ (show 0 < 36 * (m : ℝ) + 36 by positivity)).mp hfinal

 theorem absorption_archive_constant
    (d m : ℕ) (H h R T δ : ℝ)
    (habc : h ≤ (1 + 1 / (36 * (m : ℝ) + 41)) * (R + δ) + abcConstant d m)
    (hcomp : h ≤ H + Real.log 1728)
    (hlocal : H ≤ 6 * (h - R) + 6 * T + 2 * Real.log 1728 + 3 * Real.log 2) :
    H ≤ (6 + 1 / ((m : ℝ) + 1)) * (T + δ) + archiveConstant d m := by
  have h := absorption_with_archive_budget m H h R T δ (abcConstant d m)
    (Nat.cast_nonneg _) habc hcomp hlocal
  simpa only [archiveConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using h


 theorem exceptional_absorption
    (m : ℕ) (H T δ K : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 72 ≤ K)
    (hH : H ≤ 6 * T + 72) :
    H ≤ (6 + 1 / ((m : ℝ) + 1)) * (T + δ) + K := by
  have hi : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have h₁ := mul_nonneg hi hT
  have h₂ := mul_nonneg (show 0 ≤ 6 + 1 / ((m : ℝ) + 1) by positivity) hδ
  nlinarith

 theorem exceptional_c4_absorption
    (m : ℕ) (H T δ K : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 72 ≤ K)
    (hH : H ≤ 6 * T + 4 * Real.log 2 + 3 * Real.log 3) :
    H ≤ (6 + 1 / ((m : ℝ) + 1)) * (T + δ) + K := by
  apply exceptional_absorption m H T δ K hT hδ hK
  have h₂ := elementary_log_bounds.2.2.2
  have h₃ : Real.log (3 : ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  linarith

 theorem exceptional_c6_absorption
    (m : ℕ) (H T δ K : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 72 ≤ K)
    (hH : H ≤ 6 * T + 6 * Real.log 2 + Real.log 1728) :
    H ≤ (6 + 1 / ((m : ℝ) + 1)) * (T + δ) + K := by
  apply exceptional_absorption m H T δ K hT hδ hK
  obtain ⟨_, h₁, _, h₂⟩ := elementary_log_bounds
  linarith

 theorem archiveConstant_ge_72 (d m : ℕ) : (72 : ℝ) ≤ archiveConstant d m := by
  change (72 : ℝ) ≤ ((7 * abcConstant d m + 72 : ℕ) : ℝ)
  exact_mod_cast (show 72 ≤ 7 * abcConstant d m + 72 by omega)


 theorem valuation_order_alternatives
    {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    (a b c : F) (X Y Z : ℤ) (habc : a = b + c)
    (ha : v a = WithZero.exp (-X))
    (hb : v b = WithZero.exp (-Y))
    (hc : v c = WithZero.exp (-Z)) :
    (Z = X ∧ X ≤ Y) ∨ (Z = Y ∧ Y ≤ X) ∨ (X = Y ∧ Y ≤ Z) := by
  have h₁ := v.map_add b c
  rw [← habc, ha, hb, hc] at h₁
  have h₂ := v.map_sub a c
  have hbac : a - c = b := by rw [habc]; ring
  rw [hbac, hb, ha, hc] at h₂
  have h₃ := v.map_sub a b
  have hcab : a - b = c := by rw [habc]; ring
  rw [hcab, hc, ha, hb] at h₃
  simp only [le_max_iff, WithZero.exp_le_exp] at h₁ h₂ h₃
  omega

end W10


/- HeightBridge -/
namespace W10

open NumberField IsDedekindDomain Real Height Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def archSum (x : F) : ℝ :=
  ∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)

noncomputable def finiteSum (x : F) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 F), Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x)

theorem archSum_eq (x : F) :
    archSum x = ∑ v : InfinitePlace F, v.mult * Real.posLog (v x) := by
  classical
  unfold archSum
  simp_rw [← Real.posLog_eq_log_max_one (norm_nonneg _)]
  rw [← Finset.univ.sum_fiberwise (fun σ : F →+* ℂ => InfinitePlace.mk σ)]
  apply Finset.sum_congr rfl
  intro v _
  have hf : ∀ σ ∈ Finset.univ.filter (fun σ : F →+* ℂ => InfinitePlace.mk σ = v),
      Real.posLog ‖σ x‖ = Real.posLog (v x) := by
    intro σ hσ
    have h := (Finset.mem_filter.mp hσ).2
    rw [← InfinitePlace.apply, h]
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul,
    InfinitePlace.card_filter_mk_eq]

theorem height_decomposition (x : F) :
    Height.logHeight₁ x = archSum x + finiteSum x := by
  rw [archSum_eq, NumberField.logHeight₁_eq]
  congr 1
  exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun v : FinitePlace F => Real.posLog (v x))).symm

theorem archSum_nonneg (x : F) : 0 ≤ archSum x := by
  rw [archSum_eq]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg

theorem finiteSum_nonneg (x : F) : 0 ≤ finiteSum x :=
  finsum_nonneg fun _ => Real.posLog_nonneg

theorem finiteSum_le_height (x : F) : finiteSum x ≤ Height.logHeight₁ x := by
  rw [height_decomposition]
  exact le_add_of_nonneg_left (archSum_nonneg x)

theorem finitePlace_of_valuation (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℤ)
    (hn : v.valuation F x = WithZero.exp n) :
    FinitePlace.equivHeightOneSpectrum.symm v x = (Ideal.absNorm v.asIdeal : ℝ) ^ n := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', hn]
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  change (((Ideal.absNorm v.asIdeal : NNReal) ^ n) : ℝ) = _
  norm_cast

theorem finitePlace_log_of_valuation (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℤ)
    (hn : v.valuation F x = WithZero.exp n) :
    Real.log (FinitePlace.equivHeightOneSpectrum.symm v x) =
      (n : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [finitePlace_of_valuation v x n hn, Real.log_zpow]

theorem normLog_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

theorem finitePlace_posLog_of_valuation (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℤ)
    (hn : v.valuation F x = WithZero.exp n) :
    Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x) =
      (max 0 n : ℤ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [Real.posLog_apply, finitePlace_log_of_valuation v x n hn]
  push_cast
  rw [max_mul_of_nonneg _ _ (normLog_nonneg v), zero_mul]

theorem finitePlace_natCast_le_one (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    FinitePlace.equivHeightOneSpectrum.symm v (k : F) ≤ 1 := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F v k

theorem finiteSum_natCast (k : ℕ) : finiteSum (k : F) = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  exact (Real.posLog_eq_zero_iff _).mpr (by
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact finitePlace_natCast_le_one v k)

theorem archSum_natCast (k : ℕ) (hk : 1 ≤ k) :
    archSum (k : F) = (finrank ℚ F : ℝ) * Real.log k := by
  classical
  unfold archSum
  simp only [map_natCast, Complex.norm_natCast]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [max_eq_right hkR]
  simp [Embeddings.card]

theorem height_natCast (k : ℕ) (hk : 1 ≤ k) :
    Height.logHeight₁ (k : F) = (finrank ℚ F : ℝ) * Real.log k := by
  rw [height_decomposition, archSum_natCast k hk, finiteSum_natCast, add_zero]

theorem degree_pos : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast (finrank_pos : 0 < finrank ℚ F)

theorem absoluteHeight_natCast (k : ℕ) (hk : 1 ≤ k) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight (k : F) = Real.log k := by
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  rw [height_natCast k hk, mul_div_cancel_left₀ _ (ne_of_gt (degree_pos (F := F)))]

theorem absoluteHeight_mul_le (x y : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight (x * y) ≤
      AbcInequalityFields.AbcStatement.absoluteLogHeight x +
      AbcInequalityFields.AbcStatement.absoluteLogHeight y := by
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (degree_pos (F := F)).le

theorem absoluteHeight_inv (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight x⁻¹ =
      AbcInequalityFields.AbcStatement.absoluteLogHeight x := by
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  rw [Height.logHeight₁_inv]

theorem absoluteHeight_sub_one_le (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight (x - 1) ≤
      AbcInequalityFields.AbcStatement.absoluteLogHeight x + Real.log 2 := by
  have h := Height.logHeight₁_sub_le x 1
  rw [Height.logHeight₁_one, add_zero, NumberField.totalWeight_eq_finrank] at h
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  apply (div_le_iff₀ (degree_pos (F := F))).mpr
  calc
    Height.logHeight₁ (x - 1) ≤ (finrank ℚ F : ℝ) * Real.log 2 + Height.logHeight₁ x := h
    _ = (Height.logHeight₁ x / finrank ℚ F + Real.log 2) * finrank ℚ F := by
      field_simp [ne_of_gt (degree_pos (F := F))]
      ring


theorem archSum_inv_natCast (k : ℕ) (hk : 1 ≤ k) :
    archSum ((k : F)⁻¹) = 0 := by
  classical
  unfold archSum
  apply Finset.sum_eq_zero
  intro σ _
  simp only [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  rw [max_eq_left, Real.log_one]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)

theorem prime_order_sum_natCast (k : ℕ) (hk : 1 ≤ k)
    (e : HeightOneSpectrum (𝓞 F) → ℕ)
    (he : ∀ v, v.valuation F (k : F) = WithZero.exp (-(e v : ℤ))) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (e v : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F = Real.log k := by
  have hfin : finiteSum ((k : F)⁻¹) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (e v : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
    apply finsum_congr
    intro v
    have hv : v.valuation F ((k : F)⁻¹) = WithZero.exp (e v : ℤ) := by
      rw [map_inv₀, he]
      simp
    rw [finitePlace_posLog_of_valuation v _ _ hv]
    simp
  have hh := height_decomposition ((k : F)⁻¹)
  rw [Height.logHeight₁_inv, height_natCast k hk, archSum_inv_natCast k hk, zero_add,
    hfin] at hh
  rw [← hh, mul_div_cancel_left₀ _ (ne_of_gt (degree_pos (F := F)))]

theorem finitePosLog_hasFiniteSupport (x : F) :
    (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x)).HasFiniteSupport := by
  by_cases hx : x = 0
  · simp [hx, Function.HasFiniteSupport, Function.support]
  have hs := (FinitePlace.hasFiniteMulSupport hx).comp_of_injective
    FinitePlace.equivHeightOneSpectrum.symm.injective
  apply hs.subset
  intro v hv
  simp only [Function.mem_support] at hv
  simp only [Function.mem_mulSupport, Function.comp_apply]
  intro h
  exact hv (by rw [h, Real.posLog_one])

theorem archSum_mul_natCast_le (k : ℕ) (x : F) :
    archSum ((k : F) * x) ≤ archSum x + (finrank ℚ F : ℝ) * Real.log k := by
  classical
  have h : ∀ σ : F →+* ℂ,
      Real.log (max 1 ‖σ ((k : F) * x)‖) ≤
        Real.log (max 1 ‖σ x‖) + Real.log k := by
    intro σ
    simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    rw [← Real.posLog_eq_log_max_one (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)),
      ← Real.posLog_eq_log_max_one (norm_nonneg _)]
    have hmul := Real.posLog_mul (x := (k : ℝ)) (y := ‖σ x‖)
    rw [Real.log_of_nat_eq_posLog] at hmul
    linarith
  calc
    archSum ((k : F) * x) ≤ ∑ σ : F →+* ℂ,
        (Real.log (max 1 ‖σ x‖) + Real.log k) := Finset.sum_le_sum fun σ _ => h σ
    _ = archSum x + (finrank ℚ F : ℝ) * Real.log k := by
      simp [archSum, Finset.sum_add_distrib, Embeddings.card]


theorem finitePlace_le_of_valuation_le_exp (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℤ)
    (hn : v.valuation F x ≤ WithZero.exp n) :
    FinitePlace.equivHeightOneSpectrum.symm v x ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding']
  have h := (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hn
  have he : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (WithZero.exp n) = (Ideal.absNorm v.asIdeal : NNReal) ^ n := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    rfl
  rw [he] at h
  exact_mod_cast h

theorem finitePlace_posLog_le_of_valuation_le_exp (v : HeightOneSpectrum (𝓞 F))
    (x : F) (n : ℕ) (hn : v.valuation F x ≤ WithZero.exp (n : ℤ)) :
    Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x) ≤
      (n : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have h := Real.posLog_le_posLog (x := FinitePlace.equivHeightOneSpectrum.symm v x)
    (by linarith [apply_nonneg (FinitePlace.equivHeightOneSpectrum.symm v) x])
    (finitePlace_le_of_valuation_le_exp v x n hn)
  simpa only [zpow_natCast, Real.posLog_pow, Real.log_of_nat_eq_posLog] using h

theorem discriminant_term_nonneg :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) := by
  apply div_nonneg _ (degree_pos (F := F)).le
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)


theorem finitePlace_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.equivHeightOneSpectrum.symm v x = 1 ↔ v.valuation F x = 1 := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding']
  exact_mod_cast (WithZeroMulInt.toNNReal_eq_one_iff (v.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)))

theorem finite_valuation_support (x : F) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  have hs := (FinitePlace.hasFiniteMulSupport hx).comp_of_injective
    FinitePlace.equivHeightOneSpectrum.symm.injective
  apply hs.subset
  intro v hv
  change FinitePlace.equivHeightOneSpectrum.symm v x ≠ 1
  intro hu
  exact hv ((finitePlace_eq_one_iff v x).mp hu)

open scoped Classical in
noncomputable def radicalWeight (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
    Real.log (Ideal.absNorm v.asIdeal) else 0

theorem logarithmicRadical_eq (x : F) :
    AbcInequalityFields.AbcStatement.logarithmicRadical x =
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), radicalWeight v x) / finrank ℚ F := by
  classical
  unfold AbcInequalityFields.AbcStatement.logarithmicRadical
  congr 1
  apply finsum_congr
  intro v
  exact finsum_eq_if

theorem radicalWeight_nonneg (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ radicalWeight v x := by
  unfold radicalWeight
  split_ifs
  · exact normLog_nonneg v
  · exact le_rfl

theorem radicalWeight_hasFiniteSupport (x : F) (hx : x ≠ 0) (hx1 : x ≠ 1) :
    (fun v : HeightOneSpectrum (𝓞 F) => radicalWeight v x).HasFiniteSupport := by
  have h := (finite_valuation_support x hx).union
    (finite_valuation_support (x - 1) (sub_ne_zero.mpr hx1))
  apply h.subset
  intro v hv
  simp only [Function.mem_support, radicalWeight, ne_eq] at hv
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra hn
  exact hv (ite_eq_right hn)

end W10


/- HeightJBridge -/
namespace W10
open NumberField IsDedekindDomain Real Height Module
open SzpiroConjectureSharp.Corollaries
variable {F : Type} [Field F] [NumberField F]

theorem jInv_valuation_le_exp_minDisc (v : HeightOneSpectrum (𝓞 F))
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    v.valuation F (jInv W) ≤ WithZero.exp (minDiscOrd v W : ℤ) := by
  obtain ⟨W', hmodel, hval, _⟩ := exists_minimalModel v W hΔ
  rw [← jInv_model v W W' hmodel]
  have hc4 := integral_c4 v W' hmodel.2
  calc
    v.valuation F (jInv W') = (v.valuation F W'.c₄) ^ 3 *
        (WithZero.exp (-(minDiscOrd v W : ℤ)))⁻¹ := by
      rw [jInv, map_div₀, map_pow, hval, div_eq_mul_inv]
    _ ≤ 1 * (WithZero.exp (-(minDiscOrd v W : ℤ)))⁻¹ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hc4) zero_le
    _ = WithZero.exp (minDiscOrd v W : ℤ) := by simp

theorem finite_jInv_height_le (v : HeightOneSpectrum (𝓞 F))
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v (jInv W)) ≤
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) :=
  finitePlace_posLog_le_of_valuation_le_exp v _ _ (jInv_valuation_le_exp_minDisc v W hΔ)

theorem discWeight_hasFiniteSupport (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (fun v : HeightOneSpectrum (𝓞 F) =>
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)).HasFiniteSupport := by
  have hs := (finite_support_minDisc W hΔ).fun_comp
    (g := fun n : ℕ => (n : ℝ)) (by simp)
  exact hs.mul_left _

theorem condWeight_hasFiniteSupport (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (fun v : HeightOneSpectrum (𝓞 F) =>
      (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)).HasFiniteSupport := by
  have hs := (finite_support_condExp W hΔ).fun_comp
    (g := fun n : ℕ => (n : ℝ)) (by simp)
  exact hs.mul_left _

theorem absoluteHeight_jInv_le_naive (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    SzpiroConjectureSharp.AbcStatement.absoluteLogHeight (jInv W) ≤ naiveCurveHeight W := by
  have h := finsum_le_finsum (finitePosLog_hasFiniteSupport (jInv W))
    (discWeight_hasFiniteSupport W hΔ) (fun v => finite_jInv_height_le v W hΔ)
  unfold SzpiroConjectureSharp.AbcStatement.absoluteLogHeight naiveCurveHeight logMinDisc
  rw [height_decomposition, add_div]
  change archSum (jInv W) / finrank ℚ F + finiteSum (jInv W) / finrank ℚ F ≤
    _ + archSum (jInv W) / finrank ℚ F
  have hd := div_le_div_of_nonneg_right h (degree_pos (F := F)).le
  change finiteSum (jInv W) / finrank ℚ F ≤ _ at hd
  linarith

theorem absoluteHeight_div_1728_le_naive (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight (jInv W / (1728 : F)) ≤
      naiveCurveHeight W + Real.log 1728 := by
  rw [div_eq_mul_inv]
  have h := absoluteHeight_mul_le (jInv W) ((1728 : F)⁻¹)
  have h1728 : AbcInequalityFields.AbcStatement.absoluteLogHeight (1728 : F) =
      Real.log 1728 := by
    simpa only [Nat.cast_ofNat] using (absoluteHeight_natCast (F := F) 1728 (by norm_num))
  rw [absoluteHeight_inv, h1728] at h
  have hj := absoluteHeight_jInv_le_naive W hΔ
  change AbcInequalityFields.AbcStatement.absoluteLogHeight (jInv W) ≤ _ at hj
  linarith

theorem generalised_implies_jInvariant (C : ℕ → ℕ → ℕ)
    (h : GeneralisedSzpiroFieldSharpWith C) : JInvariantHeightFieldSharpWith C := by
  intro d m F _ _ hd W hΔ
  exact (absoluteHeight_jInv_le_naive W hΔ).trans (h d m F hd W hΔ)

end W10


/- GlobalHeightBridge -/
namespace W10
open NumberField IsDedekindDomain Real Height Module
open SzpiroConjectureSharp.Corollaries
variable {F : Type} [Field F] [NumberField F]

theorem finiteSum_inv_natCast (k : ℕ) (hk : 1 ≤ k) :
    finiteSum ((k : F)⁻¹) = (finrank ℚ F : ℝ) * Real.log k := by
  have h := height_decomposition ((k : F)⁻¹)
  rw [Height.logHeight₁_inv, height_natCast k hk, archSum_inv_natCast k hk, zero_add] at h
  exact h.symm

theorem support_const_mul {ι : Type*} {f : ι → ℝ} (hf : f.HasFiniteSupport) (c : ℝ) :
    (fun i => c * f i).HasFiniteSupport := hf.fun_comp (mul_zero c)

theorem sum_local_six {ι : Type*} (D R P A B C T : ι → ℝ)
    (hD : D.HasFiniteSupport) (hR : R.HasFiniteSupport) (hP : P.HasFiniteSupport)
    (hA : A.HasFiniteSupport) (hB : B.HasFiniteSupport) (hC : C.HasFiniteSupport)
    (hT : T.HasFiniteSupport)
    (h : ∀ v, D v + 6 * R v ≤ P v + 2 * A v + 3 * B v + 6 * C v + T v) :
    (∑ᶠ v, D v) + 6 * (∑ᶠ v, R v) ≤
      (∑ᶠ v, P v) + 2 * (∑ᶠ v, A v) + 3 * (∑ᶠ v, B v) +
        6 * (∑ᶠ v, C v) + (∑ᶠ v, T v) := by
  have h6R := support_const_mul hR 6
  have h2A := support_const_mul hA 2
  have h3B := support_const_mul hB 3
  have h6C := support_const_mul hC 6
  have hs := finsum_le_finsum (hD.add h6R) ((((hP.add h2A).add h3B).add h6C).add hT) h
  simp only [Pi.add_apply] at hs
  rw [finsum_add_distrib hD h6R,
    finsum_add_distrib (f := fun v => P v + 2 * A v + 3 * B v + 6 * C v)
      (g := T) (((hP.add h2A).add h3B).add h6C) hT,
    finsum_add_distrib (f := fun v => P v + 2 * A v + 3 * B v)
      (g := fun v => 6 * C v) ((hP.add h2A).add h3B) h6C,
    finsum_add_distrib (f := fun v => P v + 2 * A v)
      (g := fun v => 3 * B v) (hP.add h2A) h3B,
    finsum_add_distrib hP h2A] at hs
  simpa only [← mul_finsum] using hs

theorem summed_local_inequality (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (x : F) (hx : x ≠ 0) (hx1 : x ≠ 1) (hj : jInv W = (1728 : F) * x)
    (hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) + 6 * radicalWeight v x ≤
        Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x) +
        2 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) +
        3 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((x - 1)⁻¹)) +
        6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
        Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((1728 : F)⁻¹))) :
    naiveCurveHeight W ≤
      6 * (AbcInequalityFields.AbcStatement.absoluteLogHeight x -
        AbcInequalityFields.AbcStatement.logarithmicRadical x) +
      6 * logTameCond W + 2 * Real.log 1728 + 3 * Real.log 2 := by
  have hs := sum_local_six
    (fun v => (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal))
    (fun v => radicalWeight v x)
    (fun v => Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x))
    (fun v => Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹))
    (fun v => Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((x - 1)⁻¹)))
    (fun v => (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal))
    (fun v => Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((1728 : F)⁻¹)))
    (discWeight_hasFiniteSupport W hΔ) (radicalWeight_hasFiniteSupport x hx hx1)
    (finitePosLog_hasFiniteSupport x) (finitePosLog_hasFiniteSupport x⁻¹)
    (finitePosLog_hasFiniteSupport ((x - 1)⁻¹)) (condWeight_hasFiniteSupport W hΔ)
    (finitePosLog_hasFiniteSupport ((1728 : F)⁻¹)) hlocal
  change (∑ᶠ v, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
      6 * (∑ᶠ v, radicalWeight v x) ≤
    finiteSum x + 2 * finiteSum x⁻¹ + 3 * finiteSum ((x - 1)⁻¹) +
      6 * (∑ᶠ v, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
        finiteSum ((1728 : F)⁻¹) at hs
  have h1728 : finiteSum ((1728 : F)⁻¹) = (finrank ℚ F : ℝ) * Real.log 1728 := by
    simpa only [Nat.cast_ofNat] using (finiteSum_inv_natCast (F := F) 1728 (by norm_num))
  rw [h1728] at hs
  have harch := archSum_mul_natCast_le 1728 x
  simp only [Nat.cast_ofNat] at harch
  rw [← hj] at harch
  have hxinv := finiteSum_le_height x⁻¹
  rw [Height.logHeight₁_inv] at hxinv
  have hxminv := finiteSum_le_height ((x - 1)⁻¹)
  rw [Height.logHeight₁_inv] at hxminv
  have hxm := Height.logHeight₁_sub_le x 1
  rw [Height.logHeight₁_one, add_zero, NumberField.totalWeight_eq_finrank] at hxm
  have hheight := height_decomposition x
  unfold naiveCurveHeight logMinDisc logTameCond
  rw [logarithmicRadical_eq]
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  change (∑ᶠ v, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F +
      archSum (jInv W) / finrank ℚ F ≤ _
  have hraw :
      (∑ᶠ v, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) + archSum (jInv W) ≤
      6 * (Height.logHeight₁ x - (∑ᶠ v, radicalWeight v x)) +
        6 * (∑ᶠ v, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
        (finrank ℚ F : ℝ) * (2 * Real.log 1728 + 3 * Real.log 2) := by
    linarith
  convert (div_le_div_of_nonneg_right hraw (degree_pos (F := F)).le) using 1
  all_goals field_simp [ne_of_gt (degree_pos (F := F))]
  all_goals ring


theorem sum_discriminant_inequality (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (a b : ℝ)
    (hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤
        6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
        a * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((k : F)⁻¹)) +
        b * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((l : F)⁻¹))) :
    logMinDisc W ≤ 6 * logTameCond W + a * Real.log k + b * Real.log l := by
  have hc := support_const_mul (condWeight_hasFiniteSupport W hΔ) 6
  have ha := support_const_mul (finitePosLog_hasFiniteSupport ((k : F)⁻¹)) a
  have hb := support_const_mul (finitePosLog_hasFiniteSupport ((l : F)⁻¹)) b
  have hs := finsum_le_finsum (discWeight_hasFiniteSupport W hΔ) ((hc.add ha).add hb) hlocal
  simp only [Pi.add_apply] at hs
  rw [finsum_add_distrib
    (f := fun v => 6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
      a * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((k : F)⁻¹)))
    (g := fun v => b * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((l : F)⁻¹)))
    (hc.add ha) hb, finsum_add_distrib hc ha] at hs
  simp only [← mul_finsum] at hs
  change (∑ᶠ v, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) ≤
    6 * (∑ᶠ v, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
    a * finiteSum ((k : F)⁻¹) + b * finiteSum ((l : F)⁻¹) at hs
  rw [finiteSum_inv_natCast k hk, finiteSum_inv_natCast l hl] at hs
  unfold logMinDisc logTameCond
  convert (div_le_div_of_nonneg_right hs (degree_pos (F := F)).le) using 1
  all_goals field_simp [ne_of_gt (degree_pos (F := F))]

theorem exceptional_c4_height_bound (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc4 : W.c₄ = 0)
    (hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤
        6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
        4 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((2 : F)⁻¹)) +
        3 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((3 : F)⁻¹))) :
    naiveCurveHeight W ≤ 6 * logTameCond W + 4 * Real.log 2 + 3 * Real.log 3 := by
  have h := sum_discriminant_inequality W hΔ 2 3 (by norm_num) (by norm_num) 4 3 hlocal
  have hj : jInv W = 0 := by simp [jInv, hc4]
  have harch : archSum (jInv W) = 0 := by simp [archSum, hj]
  unfold naiveCurveHeight
  change logMinDisc W + archSum (jInv W) / finrank ℚ F ≤ _
  rw [harch, zero_div, add_zero]
  exact h

theorem exceptional_c6_height_bound (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : jInv W = 1728)
    (hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤
        6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
        6 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((2 : F)⁻¹))) :
    naiveCurveHeight W ≤ 6 * logTameCond W + 6 * Real.log 2 + Real.log 1728 := by
  have h := sum_discriminant_inequality W hΔ 2 3 (by norm_num) (by norm_num) 6 0
    (by intro v; simpa only [zero_mul, add_zero, Nat.cast_ofNat] using hlocal v)
  simp only [zero_mul, add_zero, Nat.cast_ofNat] at h
  unfold naiveCurveHeight
  change logMinDisc W + archSum (jInv W) / finrank ℚ F ≤ _
  have harch : archSum (1728 : F) = (finrank ℚ F : ℝ) * Real.log 1728 := by
    simpa only [Nat.cast_ofNat] using (archSum_natCast (F := F) 1728 (by norm_num))
  rw [hj, harch, mul_div_cancel_left₀ _ (ne_of_gt (degree_pos (F := F)))]
  linarith

end W10


/- Pointwise -/
namespace W10
open NumberField IsDedekindDomain Real Module
open SzpiroConjectureSharp.Corollaries
variable {F : Type} [Field F] [NumberField F]

lemma model_c4_eq (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (h : IsModelAt v W W') : W'.c₄ = 0 ↔ W.c₄ = 0 := by
  obtain ⟨⟨C, rfl⟩, _⟩ := h
  rw [WeierstrassCurve.variableChange_c₄, mul_eq_zero]
  simp only [pow_eq_zero_iff (by decide : 4 ≠ 0), Units.ne_zero, false_or]

lemma model_c6_eq (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (h : IsModelAt v W W') : W'.c₆ = 0 ↔ W.c₆ = 0 := by
  obtain ⟨⟨C, rfl⟩, _⟩ := h
  rw [WeierstrassCurve.variableChange_c₆, mul_eq_zero]
  simp only [pow_eq_zero_iff (by decide : 6 ≠ 0), Units.ne_zero, false_or]

lemma curveX_model (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F)
    (h : IsModelAt v W W') : curveX W' = curveX W := by
  rw [curveX_jInv, curveX_jInv, jInv_model v W W' h]

lemma exists_natCast_order (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (hk : k ≠ 0) :
    ∃ e : ℕ, v.valuation F (k : F) = WithZero.exp (-(e : ℤ)) := by
  apply exists_integral_order v (k : F) (by exact_mod_cast hk)
  simpa only [map_natCast] using v.valuation_le_one (K := F) (k : 𝓞 F)

lemma valuation_1728 (v : HeightOneSpectrum (𝓞 F)) (e₂ e₃ : ℕ)
    (h₂ : v.valuation F (2 : F) = WithZero.exp (-(e₂ : ℤ)))
    (h₃ : v.valuation F (3 : F) = WithZero.exp (-(e₃ : ℤ))) :
    v.valuation F (1728 : F) = WithZero.exp (-(6 * (e₂ : ℤ) + 3 * e₃)) := by
  have heq : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [heq, map_mul, map_pow, map_pow, h₂, h₃]
  simp only [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
  congr 1
  ring

lemma posLog_inv_of_nat_order (v : HeightOneSpectrum (𝓞 F)) (x : F) (e : ℕ)
    (he : v.valuation F x = WithZero.exp (-(e : ℤ))) :
    Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      (e : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have hv : v.valuation F x⁻¹ = WithZero.exp (e : ℤ) := by
    rw [map_inv₀, he, WithZero.inv_exp, neg_neg]
  rw [finitePlace_posLog_of_valuation v _ _ hv]
  simp

lemma pointwise_general (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) +
      6 * radicalWeight v (curveX W) ≤
    Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v (curveX W)) +
      2 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v (curveX W)⁻¹) +
      3 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v (curveX W - 1)⁻¹) +
      6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
      Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((1728 : F)⁻¹)) := by
  classical
  obtain ⟨W', hmodel, hmin, hchoice⟩ := exists_minimalModel v W hΔ
  have hΔ' := model_delta_ne_zero v W W' hmodel hΔ
  have hc4' : W'.c₄ ≠ 0 := fun h => hc4 ((model_c4_eq v W W' hmodel).mp h)
  have hc6' : W'.c₆ ≠ 0 := fun h => hc6 ((model_c6_eq v W W' hmodel).mp h)
  obtain ⟨A, hA⟩ := exists_integral_order v W'.c₄ hc4' (integral_c4 v W' hmodel.2)
  obtain ⟨B, hB⟩ := exists_integral_order v W'.c₆ hc6' (integral_c6 v W' hmodel.2)
  obtain ⟨e₂, h₂⟩ := exists_natCast_order v 2 (by norm_num)
  obtain ⟨e₃, h₃⟩ := exists_natCast_order v 3 (by norm_num)
  let D : ℤ := minDiscOrd v W
  let T : ℤ := 6 * (e₂ : ℤ) + 3 * e₃
  have h1728 : v.valuation F (1728 : F) = WithZero.exp (-T) := valuation_1728 v e₂ e₃ h₂ h₃
  have hval4 : v.valuation F (W'.c₄ ^ 3) = WithZero.exp (-(3 * (A : ℤ))) := by
    rw [map_pow, hA, ← WithZero.exp_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  have hval6 : v.valuation F (W'.c₆ ^ 2) = WithZero.exp (-(2 * (B : ℤ))) := by
    rw [map_pow, hB, ← WithZero.exp_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  have hvalΔ : v.valuation F (1728 * W'.Δ) = WithZero.exp (-(D + T)) := by
    rw [map_mul, h1728, hmin, ← WithZero.exp_add]
    congr 1
    dsimp [D]
    ring
  have hrel : W'.c₄ ^ 3 = W'.c₆ ^ 2 + 1728 * W'.Δ := by
    linear_combination - W'.c_relation
  have hval := valuation_order_alternatives (v.valuation F) (W'.c₄ ^ 3)
    (W'.c₆ ^ 2) (1728 * W'.Δ) (3 * (A : ℤ)) (2 * (B : ℤ)) (D + T)
    hrel hval4 hval6 hvalΔ
  have hshort := short_minimality v W W' hmodel hmin A B e₂ e₃ hA hB h₂ h₃
  have hshort' : (A : ℤ) < 4 + 4 * (e₂ : ℤ) + e₃ ∨
      (B : ℤ) < 6 + 5 * (e₂ : ℤ) + 3 * e₃ := by exact_mod_cast hshort
  have hnum := wild_local_absorption (A : ℤ) (B : ℤ) D (e₂ : ℤ) (e₃ : ℤ)
    (by omega) (by omega) (by dsimp [D]; omega) (by omega) (by omega) hshort' hval
  let r : ℤ := if 3 * (A : ℤ) = D + T ∧ 2 * (B : ℤ) = D + T then 0 else 1
  let a : ℤ := max 0 (3 * (A : ℤ) - D - T)
  let b : ℤ := max 0 (2 * (B : ℤ) - D - T)
  let c : ℤ := max 0 (D + T - 3 * (A : ℤ))
  have hc : (condExp v W : ℤ) = if D = 0 then 0 else if (A : ℤ) = 0 then 1 else 2 := by
    rw [condExp_eq_of_minimal v W W' hmodel hmin hchoice A hA]
    dsimp [D]
    split_ifs <;> simp_all
  have hn : D + 6 * r ≤ c + 2 * a + 3 * b + 6 * (condExp v W : ℤ) + T := by
    dsimp [r, a, b, c]
    rw [hc]
    dsimp [T] at *
    omega
  have hnr : (D : ℝ) + 6 * (r : ℝ) ≤
      (c : ℝ) + 2 * (a : ℝ) + 3 * (b : ℝ) + 6 * (condExp v W : ℝ) + T := by
    exact_mod_cast hn
  have hx : v.valuation F (curveX W) = WithZero.exp (D + T - 3 * (A : ℤ)) := by
    rw [← curveX_model v W W' hmodel, curveX, map_div₀, hval4, hvalΔ, ← WithZero.exp_sub]
    congr 1
    ring
  have hy : v.valuation F (curveX W - 1) = WithZero.exp (D + T - 2 * (B : ℤ)) := by
    rw [← curveX_model v W W' hmodel, curveX_sub_one W' hΔ', map_div₀, hval6,
      hvalΔ, ← WithZero.exp_sub]
    congr 1
    ring
  have hxi : v.valuation F (curveX W)⁻¹ = WithZero.exp (3 * (A : ℤ) - D - T) := by
    rw [map_inv₀, hx, WithZero.inv_exp]
    congr 1
    ring
  have hyi : v.valuation F (curveX W - 1)⁻¹ = WithZero.exp (2 * (B : ℤ) - D - T) := by
    rw [map_inv₀, hy, WithZero.inv_exp]
    congr 1
    ring
  have h1728i : v.valuation F ((1728 : F)⁻¹) = WithZero.exp T := by
    rw [map_inv₀, h1728, WithZero.inv_exp, neg_neg]
  have hr : radicalWeight v (curveX W) = (r : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
    have heq : (v.valuation F (curveX W) ≠ 1 ∨ v.valuation F (curveX W - 1) ≠ 1) ↔
        ¬ (3 * (A : ℤ) = D + T ∧ 2 * (B : ℤ) = D + T) := by
      simp only [ne_eq, hx, hy, WithZero.exp_eq_one]
      omega
    by_cases hP : 3 * (A : ℤ) = D + T ∧ 2 * (B : ℤ) = D + T <;>
      simp [radicalWeight, heq, r, hP]
  rw [hr, finitePlace_posLog_of_valuation v _ _ hx,
    finitePlace_posLog_of_valuation v _ _ hxi, finitePlace_posLog_of_valuation v _ _ hyi,
    finitePlace_posLog_of_valuation v _ _ h1728i,
    max_eq_right (show 0 ≤ T by dsimp [T]; omega)]
  have hm := mul_le_mul_of_nonneg_right hnr (normLog_nonneg v)
  dsimp [D, a, b, c] at hm ⊢
  simp only [Int.cast_natCast] at hm
  linarith only [hm]

lemma pointwise_c4_zero (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc4 : W.c₄ = 0) (v : HeightOneSpectrum (𝓞 F)) :
    (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤
      6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
      4 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((2 : F)⁻¹)) +
      3 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((3 : F)⁻¹)) := by
  classical
  obtain ⟨W', hmodel, hmin, hchoice⟩ := exists_minimalModel v W hΔ
  have hΔ' := model_delta_ne_zero v W W' hmodel hΔ
  have hc4' : W'.c₄ = 0 := (model_c4_eq v W W' hmodel).mpr hc4
  have hc6' : W'.c₆ ≠ 0 := by
    intro h
    have hbad : (1728 : F) * W'.Δ = 0 := by simpa [hc4', h] using W'.c_relation
    exact (mul_ne_zero (by norm_num) hΔ') hbad
  obtain ⟨B, hB⟩ := exists_integral_order v W'.c₆ hc6' (integral_c6 v W' hmodel.2)
  obtain ⟨e₂, h₂⟩ := exists_natCast_order v 2 (by norm_num)
  obtain ⟨e₃, h₃⟩ := exists_natCast_order v 3 (by norm_num)
  have hv : v.valuation F (1728 * W'.Δ) = v.valuation F (W'.c₆ ^ 2) := by
    rw [W'.c_relation, hc4', zero_pow (by decide : 3 ≠ 0), zero_sub, Valuation.map_neg]
  rw [map_mul, map_pow, valuation_1728 v e₂ e₃ h₂ h₃, hmin, hB,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at hv
  simp only [nsmul_eq_mul] at hv
  have hv' : (minDiscOrd v W : ℤ) + (6 * (e₂ : ℤ) + 3 * e₃) = 2 * (B : ℤ) := by omega
  have hshort := short_minimality_c4_zero v W W' hmodel hmin B e₂ e₃ hc4' hB h₂ h₃
  have hnum := exceptional_c4_zero_orders (B : ℤ) (minDiscOrd v W : ℤ) (e₂ : ℤ) (e₃ : ℤ)
    (by omega) (by omega) (by omega) (by exact_mod_cast hshort) hv'
  have hc : (condExp v W : ℤ) = if (minDiscOrd v W : ℤ) = 0 then 0 else 2 := by
    by_cases hD : minDiscOrd v W = 0
    · simp [condExp, hD]
    · rw [condExp_two_of_minimal_c4_zero v W W' hD hchoice hc4']
      simp [hD]
  have hn : (minDiscOrd v W : ℤ) ≤ 6 * (condExp v W : ℤ) + 4 * (e₂ : ℤ) + 3 * e₃ := by
    rw [hc]
    exact hnum
  have hnr : (minDiscOrd v W : ℝ) ≤ 6 * (condExp v W : ℝ) + 4 * (e₂ : ℝ) + 3 * e₃ := by
    exact_mod_cast hn
  rw [posLog_inv_of_nat_order v (2 : F) e₂ h₂, posLog_inv_of_nat_order v (3 : F) e₃ h₃]
  have hm := mul_le_mul_of_nonneg_right hnr (normLog_nonneg v)
  linarith only [hm]

lemma pointwise_c6_zero (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hc6 : W.c₆ = 0) (v : HeightOneSpectrum (𝓞 F)) :
    (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤
      6 * ((condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
      6 * Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v ((2 : F)⁻¹)) := by
  classical
  obtain ⟨W', hmodel, hmin, hchoice⟩ := exists_minimalModel v W hΔ
  have hΔ' := model_delta_ne_zero v W W' hmodel hΔ
  have hc6' : W'.c₆ = 0 := (model_c6_eq v W W' hmodel).mpr hc6
  have hc4' : W'.c₄ ≠ 0 := by
    intro h
    have hbad : (1728 : F) * W'.Δ = 0 := by simpa [hc6', h] using W'.c_relation
    exact (mul_ne_zero (by norm_num) hΔ') hbad
  obtain ⟨A, hA⟩ := exists_integral_order v W'.c₄ hc4' (integral_c4 v W' hmodel.2)
  obtain ⟨e₂, h₂⟩ := exists_natCast_order v 2 (by norm_num)
  obtain ⟨e₃, h₃⟩ := exists_natCast_order v 3 (by norm_num)
  have hv : v.valuation F (1728 * W'.Δ) = v.valuation F (W'.c₄ ^ 3) := by
    rw [W'.c_relation, hc6', zero_pow (by decide : 2 ≠ 0), sub_zero]
  rw [map_mul, map_pow, valuation_1728 v e₂ e₃ h₂ h₃, hmin, hA,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at hv
  simp only [nsmul_eq_mul] at hv
  have hv' : (minDiscOrd v W : ℤ) + (6 * (e₂ : ℤ) + 3 * e₃) = 3 * (A : ℤ) := by omega
  have hshort := short_minimality_c6_zero v W W' hmodel hmin A e₂ e₃ hc6' hA h₂ h₃
  have hnum := exceptional_c6_zero_orders (A : ℤ) (minDiscOrd v W : ℤ) (e₂ : ℤ) (e₃ : ℤ)
    (by omega) (by omega) (by omega) (by exact_mod_cast hshort) hv'
  have hc : (condExp v W : ℤ) = if (minDiscOrd v W : ℤ) = 0 then 0 else 2 := by
    rw [condExp_eq_of_minimal v W W' hmodel hmin hchoice A hA]
    have hA0 : A = 0 → minDiscOrd v W = 0 := by omega
    split_ifs <;> simp_all
  have hn : (minDiscOrd v W : ℤ) ≤ 6 * (condExp v W : ℤ) + 6 * (e₂ : ℤ) := by
    rw [hc]
    exact hnum
  have hnr : (minDiscOrd v W : ℝ) ≤ 6 * (condExp v W : ℝ) + 6 * (e₂ : ℝ) := by
    exact_mod_cast hn
  rw [posLog_inv_of_nat_order v (2 : F) e₂ h₂]
  have hm := mul_le_mul_of_nonneg_right hnr (normLog_nonneg v)
  linarith only [hm]

end W10


/- FinalAssembly -/
namespace W10

 theorem abc_specialized
    (habc : AbcInequalityFields.Statement) {F : Type} [Field F] [NumberField F]
    (m : ℕ) (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight x ≤
      (1 + 1 / (36 * (m : ℝ) + 41)) *
        (AbcInequalityFields.AbcStatement.logarithmicRadical x +
          Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
      (abcConstant (Module.finrank ℚ F) m : ℝ) := by
  have h := habc.2.1 (Module.finrank ℚ F) (36 * m + 40) F rfl x hx0 hx1
  change AbcInequalityFields.AbcStatement.absoluteLogHeight x ≤ _ at h
  simpa only [abcConstant, show 36 * m + 40 + 2 = 36 * m + 42 by omega,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc,
    show (40 : ℝ) + 1 = 41 by norm_num] using h


open NumberField IsDedekindDomain Real Module
open SzpiroConjectureSharp.Corollaries

variable {F : Type} [Field F] [NumberField F]

theorem absoluteLogHeight_agrees (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight x =
      SzpiroConjectureSharp.AbcStatement.absoluteLogHeight x := rfl

theorem logTameCond_nonneg (W : WeierstrassCurve F) : 0 ≤ logTameCond W := by
  unfold logTameCond
  exact div_nonneg (finsum_nonneg fun v =>
    mul_nonneg (Nat.cast_nonneg _) (normLog_nonneg v)) (degree_pos (F := F)).le

theorem logMinDisc_le_naive (W : WeierstrassCurve F) :
    logMinDisc W ≤ naiveCurveHeight W := by
  unfold naiveCurveHeight
  exact le_add_of_nonneg_right
    (div_nonneg (archSum_nonneg (jInv W)) (degree_pos (F := F)).le)

theorem generalised_implies_szpiro (C : ℕ → ℕ → ℕ)
    (h : GeneralisedSzpiroFieldSharpWith C) : SzpiroFieldSharpWith C := by
  intro d m F _ _ hd W hΔ
  exact (logMinDisc_le_naive W).trans (h d m F hd W hΔ)

end W10

open NumberField Module
open SzpiroConjectureSharp.Corollaries
open W10

theorem abcFields_implies_generalisedSzpiroFieldSharp
    (habc : AbcInequalityFields.Statement) :
    GeneralisedSzpiroFieldSharpWith
      (fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) := by
  intro d m F _ _ hd W hΔ
  subst d
  by_cases hc4 : W.c₄ = 0
  · exact exceptional_c4_absorption m (naiveCurveHeight W) (logTameCond W)
      (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F)
      (archiveConstant (finrank ℚ F) m)
      (logTameCond_nonneg W) discriminant_term_nonneg
      (archiveConstant_ge_72 (finrank ℚ F) m)
      (exceptional_c4_height_bound W hΔ hc4 (pointwise_c4_zero W hΔ hc4))
  by_cases hc6 : W.c₆ = 0
  · exact exceptional_c6_absorption m (naiveCurveHeight W) (logTameCond W)
      (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F)
      (archiveConstant (finrank ℚ F) m)
      (logTameCond_nonneg W) discriminant_term_nonneg
      (archiveConstant_ge_72 (finrank ℚ F) m)
      (exceptional_c6_height_bound W hΔ (jInv_c6_zero W hΔ hc6)
        (pointwise_c6_zero W hΔ hc6))
  have hx0 := curveX_ne_zero W hΔ hc4
  have hx1 := curveX_ne_one W hΔ hc6
  have ha := abc_specialized habc m (curveX W) hx0 hx1
  have hc := absoluteHeight_div_1728_le_naive W hΔ
  rw [← curveX_jInv] at hc
  have hl := summed_local_inequality W hΔ (curveX W) hx0 hx1
    (jInv_eq_mul_curveX W) (pointwise_general W hΔ hc4 hc6)
  exact absorption_archive_constant (finrank ℚ F) m (naiveCurveHeight W)
    (AbcInequalityFields.AbcStatement.absoluteLogHeight (curveX W))
    (AbcInequalityFields.AbcStatement.logarithmicRadical (curveX W))
    (logTameCond W) (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F) ha hc hl

theorem abcFields_implies_szpiroFieldSharp
    (habc : AbcInequalityFields.Statement) :
    SzpiroFieldSharpWith
      (fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) :=
  generalised_implies_szpiro _ (abcFields_implies_generalisedSzpiroFieldSharp habc)

theorem abcFields_implies_jInvariantHeightFieldSharp
    (habc : AbcInequalityFields.Statement) :
    JInvariantHeightFieldSharpWith
      (fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) :=
  generalised_implies_jInvariant _ (abcFields_implies_generalisedSzpiroFieldSharp habc)

theorem abcFields_implies_szpiroSharp_overField
    (habc : AbcInequalityFields.Statement) : SzpiroConjectureSharp.OverField := by
  intro C hC
  subst C
  exact ⟨abcFields_implies_szpiroFieldSharp habc,
    abcFields_implies_jInvariantHeightFieldSharp habc,
    abcFields_implies_generalisedSzpiroFieldSharp habc⟩


end

#print axioms W10.shortChange_a1
#print axioms W10.shortChange_a2
#print axioms W10.shortChange_a3
#print axioms W10.shortChange_a4
#print axioms W10.shortChange_a6
#print axioms W10.shortChange_delta
#print axioms W10.curveX_sub_one
#print axioms W10.curveX_jInv
#print axioms W10.curveX_ne_zero
#print axioms W10.curveX_ne_one
#print axioms W10.jInv_eq_mul_curveX
#print axioms W10.jInv_c4_zero
#print axioms W10.jInv_c6_zero
#print axioms W10.integral_invariants
#print axioms W10.integral_c4
#print axioms W10.integral_c6
#print axioms W10.integral_delta
#print axioms W10.jInv_variableChange
#print axioms W10.jInv_model
#print axioms W10.model_delta_ne_zero
#print axioms W10.exists_integral_order
#print axioms W10.valuation_scaled_le_one
#print axioms W10.exists_integral_model
#print axioms W10.minDisc_set_nonempty
#print axioms W10.minDisc_le_of_model
#print axioms W10.minimal_model_valuation
#print axioms W10.exists_minimalModel
#print axioms W10.valuation_eq_one_cofinite
#print axioms W10.integral_cofinite
#print axioms W10.minDisc_eq_zero_of_integral_unit
#print axioms W10.minDisc_condExp_cofinite
#print axioms W10.finite_support_minDisc
#print axioms W10.finite_support_condExp
#print axioms W10.isModelAt_trans
#print axioms W10.minimal_no_scale
#print axioms W10.condExp_eq_of_minimal
#print axioms W10.condExp_two_of_minimal_c4_zero
#print axioms W10.valuation_48
#print axioms W10.valuation_864
#print axioms W10.shortChange_integral
#print axioms W10.short_minimality
#print axioms W10.short_minimality_c4_zero
#print axioms W10.short_minimality_c6_zero
#print axioms W10.wild_local_absorption
#print axioms W10.exceptional_c4_zero_orders
#print axioms W10.exceptional_c6_zero_orders
#print axioms W10.log_1728_decomposition
#print axioms W10.elementary_log_bounds
#print axioms W10.archive_log_budget
#print axioms W10.absorption_with_archive_budget
#print axioms W10.absorption_archive_constant
#print axioms W10.exceptional_absorption
#print axioms W10.exceptional_c4_absorption
#print axioms W10.exceptional_c6_absorption
#print axioms W10.archiveConstant_ge_72
#print axioms W10.valuation_order_alternatives
#print axioms W10.archSum_eq
#print axioms W10.height_decomposition
#print axioms W10.archSum_nonneg
#print axioms W10.finiteSum_nonneg
#print axioms W10.finiteSum_le_height
#print axioms W10.finitePlace_of_valuation
#print axioms W10.finitePlace_log_of_valuation
#print axioms W10.normLog_nonneg
#print axioms W10.finitePlace_posLog_of_valuation
#print axioms W10.finitePlace_natCast_le_one
#print axioms W10.finiteSum_natCast
#print axioms W10.archSum_natCast
#print axioms W10.height_natCast
#print axioms W10.degree_pos
#print axioms W10.absoluteHeight_natCast
#print axioms W10.absoluteHeight_mul_le
#print axioms W10.absoluteHeight_inv
#print axioms W10.absoluteHeight_sub_one_le
#print axioms W10.archSum_inv_natCast
#print axioms W10.prime_order_sum_natCast
#print axioms W10.finitePosLog_hasFiniteSupport
#print axioms W10.archSum_mul_natCast_le
#print axioms W10.finitePlace_le_of_valuation_le_exp
#print axioms W10.finitePlace_posLog_le_of_valuation_le_exp
#print axioms W10.discriminant_term_nonneg
#print axioms W10.finitePlace_eq_one_iff
#print axioms W10.finite_valuation_support
#print axioms W10.logarithmicRadical_eq
#print axioms W10.radicalWeight_nonneg
#print axioms W10.radicalWeight_hasFiniteSupport
#print axioms W10.jInv_valuation_le_exp_minDisc
#print axioms W10.finite_jInv_height_le
#print axioms W10.discWeight_hasFiniteSupport
#print axioms W10.condWeight_hasFiniteSupport
#print axioms W10.absoluteHeight_jInv_le_naive
#print axioms W10.absoluteHeight_div_1728_le_naive
#print axioms W10.generalised_implies_jInvariant
#print axioms W10.finiteSum_inv_natCast
#print axioms W10.support_const_mul
#print axioms W10.sum_local_six
#print axioms W10.summed_local_inequality
#print axioms W10.sum_discriminant_inequality
#print axioms W10.exceptional_c4_height_bound
#print axioms W10.exceptional_c6_height_bound
#print axioms W10.model_c4_eq
#print axioms W10.model_c6_eq
#print axioms W10.curveX_model
#print axioms W10.exists_natCast_order
#print axioms W10.valuation_1728
#print axioms W10.posLog_inv_of_nat_order
#print axioms W10.pointwise_general
#print axioms W10.pointwise_c4_zero
#print axioms W10.pointwise_c6_zero
#print axioms W10.abc_specialized
#print axioms W10.absoluteLogHeight_agrees
#print axioms W10.logTameCond_nonneg
#print axioms W10.logMinDisc_le_naive
#print axioms W10.generalised_implies_szpiro
#print axioms abcFields_implies_generalisedSzpiroFieldSharp
#print axioms abcFields_implies_szpiroFieldSharp
#print axioms abcFields_implies_jInvariantHeightFieldSharp
#print axioms abcFields_implies_szpiroSharp_overField
