import AbcInequalityRationals
import SzpiroConjectureSharp
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace W1009

private lemma primeCast_ne {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (h : p ≠ l) :
    (l : ZMod p) ≠ 0 := by
  intro hz
  rcases (Nat.dvd_prime hl).mp ((ZMod.natCast_eq_zero_iff l p).mp hz) with hp | hp
  · exact (Fact.out : p.Prime).ne_one hp
  · exact h hp

theorem quadraticDouble {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (ha : a ≠ 0) (hd : b ^ 2 - 4 * a * c = 0) :
    ∃ z : ZMod p, a * z ^ 2 + b * z + c = 0 ∧ 2 * a * z + b = 0 := by
  by_cases hp : p = 2
  · subst p
    revert a b c
    decide +revert
  have h₂ : (2 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_two hp
  refine ⟨-b / (2 * a), ?_, ?_⟩
  · field_simp [ha, h₂]
    linear_combination -hd
  · field_simp [ha, h₂]
    ring

def cubicD {K : Type*} [CommRing K] (a b c : K) : K :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

theorem cubicDouble {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (hd : cubicD a b c = 0) :
    ∃ z : ZMod p, z ^ 3 + a * z ^ 2 + b * z + c = 0 ∧
      3 * z ^ 2 + 2 * a * z + b = 0 := by
  by_cases hp : p = 2
  · subst p
    revert a b c
    decide +revert
  by_cases hp' : p = 3
  · subst p
    revert a b c
    decide +revert
  have h₂ : (2 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_two hp
  have h₃ : (3 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_three hp'
  let u := a ^ 2 - 3 * b
  let v := 9 * c - a * b
  let t := 2 * a ^ 3 - 9 * a * b + 27 * c
  unfold cubicD at hd
  by_cases hu : u = 0
  · have ht2 : t ^ 2 = 0 := by
      calc t ^ 2 = t ^ 2 + 27 * (a^2*b^2-4*b^3-4*a^3*c+18*a*b*c-27*c^2) := by rw [hd]; ring
           _ = 4 * u ^ 3 := by dsimp [u,t]; ring
           _ = 0 := by rw [hu]; ring
    have ht : t = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ht2
    refine ⟨-a / 3, ?_, ?_⟩
    · field_simp [h₃]
      dsimp [t] at ht
      linear_combination ht
    · field_simp [h₃]
      dsimp [u] at hu
      linear_combination -hu
  · refine ⟨v / (2 * u), ?_, ?_⟩
    · field_simp [h₂, hu]
      dsimp [v,u]
      linear_combination -t * hd
    · field_simp [h₂, hu]
      dsimp [v,u]
      linear_combination -9 * hd

open WeierstrassCurve in
theorem cuspShift {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    (hc : W.c₄ = 0) (hd : W.Δ = 0) :
    ∃ r s t : ZMod p, let V := (⟨1,r,s,t⟩ : VariableChange (ZMod p)) • W
      V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0 ∧ V.a₄ = 0 ∧ V.a₆ = 0 := by
  by_cases hp : p = 2
  · subst p
    obtain ⟨a,b,c,d,e⟩ := W
    revert a b c d e
    decide +revert
  by_cases hp' : p = 3
  · subst p
    obtain ⟨a,b,c,d,e⟩ := W
    revert a b c d e
    decide +revert
  have h₂ : (2 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_two hp
  have h₃ : (3 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_three hp'
  let := invertibleOfNonzero h₂
  let := invertibleOfNonzero h₃
  let V := W.toShortNF • W
  let : V.IsShortNF := W.toShortNF_spec
  have hcv : V.c₄ = 0 := by
    change (W.toShortNF • W).c₄ = 0
    rw [variableChange_c₄, hc, mul_zero]
  have hdv : V.Δ = 0 := by
    change (W.toShortNF • W).Δ = 0
    rw [variableChange_Δ, hd, mul_zero]
  have ha : V.a₄ = 0 := by
    rw [c₄_of_isShortNF] at hcv
    have hu : (48 : ZMod p) ≠ 0 := by
      convert mul_ne_zero (pow_ne_zero 4 h₂) h₃ using 1
      norm_num
    exact (mul_eq_zero.mp hcv).resolve_left (neg_ne_zero.mpr hu)
  have hb : V.a₆ = 0 := by
    rw [Δ_of_isShortNF, ha] at hdv
    have hu : (16 : ZMod p) ≠ 0 := by
      convert pow_ne_zero 4 h₂ using 1
      norm_num
    have hu' : (27 : ZMod p) ≠ 0 := by
      convert pow_ne_zero 3 h₃ using 1
      norm_num
    have h := (mul_eq_zero.mp hdv).resolve_left (neg_ne_zero.mpr hu)
    simpa [hu'] using h
  have hu : W.toShortNF.u = 1 := by simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have he : (⟨1, W.toShortNF.r, W.toShortNF.s, W.toShortNF.t⟩ : VariableChange (ZMod p)) =
      W.toShortNF := by
    calc _ = ⟨W.toShortNF.u, W.toShortNF.r, W.toShortNF.s, W.toShortNF.t⟩ := by rw [hu]
         _ = W.toShortNF := rfl
  refine ⟨W.toShortNF.r, W.toShortNF.s, W.toShortNF.t, ?_⟩
  rw [he]
  exact ⟨a₁_of_isShortNF V, a₂_of_isShortNF V, a₃_of_isShortNF V, ha, hb⟩

open WeierstrassCurve in
theorem scaledShort {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (h4 : (48 * (p : ℤ_[p]) ^ 4) ∣ W.c₄)
    (h6 : (864 * (p : ℤ_[p]) ^ 6) ∣ W.c₆) :
    ∃ (V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p]),
      (C.u : ℚ_[p]) = p ∧ C • W.baseChange ℚ_[p] = V.baseChange ℚ_[p] := by
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb⟩ := h6
  let E := W.baseChange ℚ_[p]
  let U := E.toShortNF • E
  let : U.IsShortNF := E.toShortNF_spec
  have hunit : E.toShortNF.u = 1 := by simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have hA : U.c₄ = (W.c₄ : ℚ_[p]) := by
    change (E.toShortNF • E).c₄ = _
    rw [variableChange_c₄, hunit]
    simp [E, baseChange]
  have hB : U.c₆ = (W.c₆ : ℚ_[p]) := by
    change (E.toShortNF • E).c₆ = _
    rw [variableChange_c₆, hunit]
    simp [E, baseChange]
  have ha' : (W.c₄ : ℚ_[p]) = 48 * (p : ℚ_[p])^4 * a := by
    rw [ha]
    rfl
  have hb' : (W.c₆ : ℚ_[p]) = 864 * (p : ℚ_[p])^6 * b := by
    rw [hb]
    rfl
  rw [c₄_of_isShortNF] at hA
  rw [c₆_of_isShortNF] at hB
  have ua : U.a₄ = -(p : ℚ_[p])^4 * a := by linear_combination -(hA.trans ha') / 48
  have ub : U.a₆ = -(p : ℚ_[p])^6 * b := by linear_combination -(hB.trans hb') / 864
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let S : VariableChange ℚ_[p] := ⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩
  let V : WeierstrassCurve ℤ_[p] := ⟨0,0,0,-a,-b⟩
  refine ⟨V, S * E.toShortNF, ?_, ?_⟩
  · simp [S, VariableChange.mul_def, hunit]
  · rw [mul_smul]
    change S • U = V.baseChange ℚ_[p]
    ext <;> simp [S, V, baseChange, WeierstrassCurve.map, variableChange_def, ua, ub, hp]

abbrev OggGoal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : WeierstrassCurve ℤ_[p]), U.Δ ≠ 0 →
    (SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues
      (U.baseChange ℚ_[p])).Nonempty

abbrev Conj12Goal : Prop :=
  AbcInequalityRationals.Statement →
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
      SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W → ∀ B : ℝ,
      B = SzpiroConjectureSharp.Corollaries.sizeRoot (1 / ((n + 5 : ℕ) + 1))
        (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
        (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ)) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧
        SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B

theorem primeBudgets (a b r : ℕ) (hr : r ≤ 1) :
    (min (3*a) (2*b) ≤ 10 → min (3*a) (2*b) + r ≤ a+b+2) ∧
    (min (3*a) (2*b) ≤ 21 → min (3*a) (2*b) + r ≤ a+b+4) ∧
    (min (3*a) (2*b) ≤ 16 → min (3*a) (2*b) + r ≤ a+b+3) ∧
    (min (3*a) (2*b) ≤ 6 → min (3*a) (2*b) + r ≤ a+b+2) := by omega

end W1009

namespace W1009
open WeierstrassCurve SzpiroConjectureSharp.Corollaries.ConductorCount

theorem order_mul {R : Type*} [CommRing R] (π : R) {x y : R} {a b n : ℕ}
    (hx : π ^ a ∣ x) (hy : π ^ b ∣ y) (hn : n ≤ a + b) : π ^ n ∣ x * y := by
  exact (pow_dvd_pow π hn).trans (by simpa [pow_add] using mul_dvd_mul hx hy)

theorem order_pow {R : Type*} [CommRing R] (π : R) {x : R} {a k n : ℕ}
    (hx : π ^ a ∣ x) (hn : n ≤ a * k) : π ^ n ∣ x ^ k := by
  exact (pow_dvd_pow π hn).trans (by simpa [pow_mul] using pow_dvd_pow_of_dvd hx k)

theorem coefficient_orders_invariants {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ e₂ e₄ e₆ e₈ : ℕ)
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆)
    (h₂ : e₂ ≤ 2*i₁ ∧ e₂ ≤ i₂)
    (h₄ : e₄ ≤ i₄ ∧ e₄ ≤ i₁+i₃)
    (h₆ : e₆ ≤ 2*i₃ ∧ e₆ ≤ i₆)
    (h₈ : e₈ ≤ 2*i₁+i₆ ∧ e₈ ≤ i₂+i₆ ∧ e₈ ≤ i₁+i₃+i₄ ∧
      e₈ ≤ i₂+2*i₃ ∧ e₈ ≤ 2*i₄) :
    (p : ℤ_[p])^e₂ ∣ W.b₂ ∧ (p : ℤ_[p])^e₄ ∣ W.b₄ ∧
      (p : ℤ_[p])^e₆ ∣ W.b₆ ∧ (p : ℤ_[p])^e₈ ∣ W.b₈ := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := h
  have weaken {x : ℤ_[p]} {a b : ℕ} (hx : (p : ℤ_[p])^a ∣ x) (hab : b ≤ a) :
      (p : ℤ_[p])^b ∣ x := (pow_dvd_pow _ hab).trans hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_add (order_pow _ h1 (by omega)) ((weaken h2 h₂.2).mul_left 4)
  · exact dvd_add ((weaken h4 h₄.1).mul_left 2) (order_mul _ h1 h3 h₄.2)
  · exact dvd_add (order_pow _ h3 (by omega)) ((weaken h6 h₆.2).mul_left 4)
  · unfold b₈
    apply dvd_sub
    · apply dvd_add
      · apply dvd_sub
        · apply dvd_add
          · exact order_mul _ (order_pow _ h1 (by omega : 2*i₁ ≤ i₁*2)) h6 h₈.1
          · exact order_mul _ (h2.mul_left 4) h6 h₈.2.1
        · exact order_mul _ (order_mul _ h1 h3 (le_refl _)) h4 h₈.2.2.1
      · exact order_mul _ h2 (order_pow _ h3 (by omega : 2*i₃ ≤ i₃*2)) h₈.2.2.2.1
    · exact order_pow _ h4 (by omega)

theorem invariant_orders_discriminant {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (e₂ e₄ e₆ e₈ d : ℕ)
    (h : (p : ℤ_[p])^e₂ ∣ W.b₂ ∧ (p : ℤ_[p])^e₄ ∣ W.b₄ ∧
      (p : ℤ_[p])^e₆ ∣ W.b₆ ∧ (p : ℤ_[p])^e₈ ∣ W.b₈)
    (hd : d ≤ 2*e₂+e₈ ∧ d ≤ 3*e₄ ∧ d ≤ 2*e₆ ∧ d ≤ e₂+e₄+e₆) :
    (p : ℤ_[p])^d ∣ W.Δ := by
  obtain ⟨h2,h4,h6,h8⟩ := h
  unfold Δ
  apply dvd_add
  · apply dvd_sub
    · apply dvd_sub
      · exact order_mul _ (dvd_neg.mpr (order_pow _ h2 (by omega : 2*e₂ ≤ e₂*2))) h8 hd.1
      · exact (order_pow _ h4 (by omega)).mul_left 8
    · exact (order_pow _ h6 (by omega)).mul_left 27
  · exact order_mul _ (order_mul _ (h2.mul_left 9) h4 (le_refl _)) h6 hd.2.2.2

theorem cusp_invariant_orders {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.b₂ ∧ (p : ℤ_[p]) ∣ W.b₄ ∧
      (p : ℤ_[p]) ∣ W.b₆ ∧ (p : ℤ_[p])^2 ∣ W.b₈ := by
  obtain ⟨h3,h4,h6,h2⟩ := h
  have h3' : (p : ℤ_[p])^1 ∣ W.a₃ := by simpa using h3
  have h4' : (p : ℤ_[p])^1 ∣ W.a₄ := by simpa using h4
  have h6' : (p : ℤ_[p])^1 ∣ W.a₆ := by simpa using h6
  have h2' : (p : ℤ_[p])^1 ∣ W.b₂ := by simpa using h2
  refine ⟨h2, dvd_add (h4.mul_left 2) (h3.mul_left W.a₁),
    dvd_add (dvd_trans h3 (dvd_pow_self _ (by decide))) (h6.mul_left 4), ?_⟩
  have hb8 : W.b₈ = W.b₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
      W.a₂ * W.a₃^2 - W.a₄^2 := by simp only [b₈,b₂]; ring
  rw [hb8]
  apply dvd_sub
  · apply dvd_add
    · exact dvd_sub (order_mul _ h2' h6' (by omega))
        (order_mul _ (h3'.mul_left W.a₁) h4' (by omega))
    · exact (order_pow _ h3' (by omega : 2 ≤ 1*2)).mul_left W.a₂
  · exact order_pow _ h4' (by omega)

theorem cusp_b₆_order_two {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : HasCuspAtOrigin W)
    (h6 : (p : ℤ_[p])^2 ∣ W.a₆) : (p : ℤ_[p])^2 ∣ W.b₆ := by
  exact dvd_add (by simpa using pow_dvd_pow_of_dvd h.1 2) (h6.mul_left 4)

theorem order_three_square_implies_order_two {p : ℕ} [Fact p.Prime]
    (x : ℤ_[p]) (h : (p : ℤ_[p])^3 ∣ x^2) : (p : ℤ_[p])^2 ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  have hv : 3 ≤ (x^2).valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation (x^2) (pow_ne_zero _ hx) 3).mp
      (Ideal.mem_span_singleton.mpr h)
  rw [PadicInt.valuation_pow] at hv
  apply Ideal.mem_span_singleton.mp
  exact (PadicInt.mem_span_pow_iff_le_valuation x hx 2).mpr (by omega)

theorem typeII_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : IsTateForm W .typeII) :
    (p : ℤ_[p])^2 ∣ W.Δ := by
  apply invariant_orders_discriminant W 1 1 1 2 2
  · simpa using cusp_invariant_orders W h.1
  · omega

theorem typeIII_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : IsTateForm W .typeIII) :
    (p : ℤ_[p])^3 ∣ W.Δ := by
  obtain ⟨h2,h4,_,h8⟩ := cusp_invariant_orders W h.1
  apply invariant_orders_discriminant W 1 1 2 2 3
  · simpa using And.intro h2 ⟨h4, cusp_b₆_order_two W h.1 h.2.1, h8⟩
  · omega

theorem typeIV_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : IsTateForm W .typeIV) :
    (p : ℤ_[p])^4 ∣ W.Δ := by
  have h2 : (p : ℤ_[p])^1 ∣ W.b₂ := by simpa using h.1.2.2.2
  have h6 := cusp_b₆_order_two W h.1 h.2.1
  have h8 := h.2.2.1
  have h4sq : (p : ℤ_[p])^3 ∣ W.b₄^2 := by
    have he : W.b₄^2 = W.b₂*W.b₆ - 4*W.b₈ := by linear_combination W.b_relation
    rw [he]
    exact dvd_sub (order_mul _ h2 h6 (by omega)) (h8.mul_left 4)
  exact invariant_orders_discriminant W 1 2 2 3 4
    ⟨h2, order_three_square_implies_order_two _ h4sq, h6, h8⟩ (by omega)

theorem typeIStar_zero_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : IsTateForm W (.typeIStar 0)) :
    (p : ℤ_[p])^6 ∣ W.Δ := by
  apply invariant_orders_discriminant W 1 2 3 4 6
  · exact coefficient_orders_invariants W 1 1 2 2 3 1 2 3 4 h.1
      (by omega) (by omega) (by omega) (by omega)
  · omega

theorem star_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (j : ℕ) (hj : 1 ≤ j) (h : HasStarOrders W j) :
    (p : ℤ_[p])^(j+6) ∣ W.Δ := by
  apply invariant_orders_discriminant W 1 ((j+5)/2) (j+3) (j+4) (j+6)
  · exact coefficient_orders_invariants W 1 1 ((j+4)/2) ((j+5)/2) (j+3)
      1 ((j+5)/2) (j+3) (j+4) h.1 (by omega) (by omega) (by omega) (by omega)
  · omega

theorem typeIVStar_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : IsTateForm W .typeIVStar) :
    (p : ℤ_[p])^8 ∣ W.Δ := by
  apply invariant_orders_discriminant W 2 3 4 6 8
  · exact coefficient_orders_invariants W 1 2 2 3 4 2 3 4 6 h.1
      (by omega) (by omega) (by omega) (by omega)
  · omega

theorem typeIIIStar_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : IsTateForm W .typeIIIStar) :
    (p : ℤ_[p])^9 ∣ W.Δ := by
  apply invariant_orders_discriminant W 2 3 5 6 9
  · exact coefficient_orders_invariants W 1 2 3 3 5 2 3 5 6 h.1
      (by omega) (by omega) (by omega) (by omega)
  · omega

theorem typeIIStar_discriminant_order {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : IsTateForm W .typeIIStar) :
    (p : ℤ_[p])^10 ∣ W.Δ := by
  apply invariant_orders_discriminant W 2 4 5 7 10
  · exact coefficient_orders_invariants W 1 2 3 4 5 2 4 5 7 h.1
      (by omega) (by omega) (by omega) (by omega)
  · omega

theorem tate_componentCount_le {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (hΔ : W.Δ ≠ 0) (κ : KodairaSymbol)
    (ht : IsTateForm W κ) : κ.componentCount ≤ W.Δ.valuation + 1 := by
  have ord {d : ℕ} (h : (p : ℤ_[p])^d ∣ W.Δ) : d ≤ W.Δ.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation W.Δ hΔ d).mp (Ideal.mem_span_singleton.mpr h)
  cases κ with
  | typeI n =>
    have hv := ord ht.1
    simp only [KodairaSymbol.componentCount]
    omega
  | typeII => have hv := ord (typeII_discriminant_order W ht); simp only [KodairaSymbol.componentCount]; omega
  | typeIII => have hv := ord (typeIII_discriminant_order W ht); simp only [KodairaSymbol.componentCount]; omega
  | typeIV => have hv := ord (typeIV_discriminant_order W ht); simp only [KodairaSymbol.componentCount]; omega
  | typeIStar n =>
    cases n with
    | zero =>
      have hv := ord (typeIStar_zero_discriminant_order W ht)
      simp only [KodairaSymbol.componentCount]; omega
    | succ n =>
      have hv := ord (star_discriminant_order W (n+1) (by omega) ht.1)
      simp only [KodairaSymbol.componentCount]; omega
  | typeIVStar => have hv := ord (typeIVStar_discriminant_order W ht); simp only [KodairaSymbol.componentCount]; omega
  | typeIIIStar => have hv := ord (typeIIIStar_discriminant_order W ht); simp only [KodairaSymbol.componentCount]; omega
  | typeIIStar => have hv := ord (typeIIStar_discriminant_order W ht); simp only [KodairaSymbol.componentCount]; omega

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

lemma tate_dvd_iff_valuation {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  simpa only [Ideal.mem_span_singleton] using PadicInt.mem_span_pow_iff_le_valuation x hx n

lemma tate_dvd_iff_reduce {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker]

lemma tate_model_self {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    IsModelOf W (W.baseChange ℚ_[p]) := by
  exact ⟨1, one_smul _ _⟩

lemma tate_typeI_valuation {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hΔ : W.Δ ≠ 0) (hc : W.Δ.valuation = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄) :
    IsTateForm W (.typeI W.Δ.valuation) := by
  refine ⟨(tate_dvd_iff_valuation hΔ _).2 le_rfl, ?_, hc⟩
  exact fun h ↦ Nat.not_succ_le_self _ ((tate_dvd_iff_valuation hΔ _).1 h)

theorem oggValues_zero_of_good {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hΔ : W.Δ ≠ 0) (hgood : ¬ (p : ℤ_[p]) ∣ W.Δ) :
    0 ∈ oggValues (W.baseChange ℚ_[p]) := by
  have hd : W.Δ.valuation = 0 := by
    have h := mt (tate_dvd_iff_valuation hΔ 1).2 (by simpa using hgood)
    omega
  refine ⟨W, .typeI 0, tate_model_self W, ?_, ?_⟩
  · simpa [hd] using tate_typeI_valuation W hΔ (Or.inl hd)
  · simp [KodairaSymbol.componentCount, hd]

theorem conductorExponent_eq_zero_of_good {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (hΔ : W.Δ ≠ 0)
    (hgood : ¬ (p : ℤ_[p]) ∣ W.Δ) :
    conductorExponent (W.baseChange ℚ_[p]) = 0 := by
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (oggValues_zero_of_good W hΔ hgood))

theorem oggValues_one_of_multiplicative {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (hΔ : W.Δ ≠ 0)
    (hbad : (p : ℤ_[p]) ∣ W.Δ) (hc : ¬ (p : ℤ_[p]) ∣ W.c₄) :
    1 ∈ oggValues (W.baseChange ℚ_[p]) := by
  have hd : 1 ≤ W.Δ.valuation := (tate_dvd_iff_valuation hΔ 1).1 (by simpa using hbad)
  refine ⟨W, .typeI W.Δ.valuation, tate_model_self W,
    tate_typeI_valuation W hΔ (Or.inr hc), ?_⟩
  simp [KodairaSymbol.componentCount, max_eq_left hd, Nat.add_comm]

theorem oggValues_nonempty_of_semistable {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (hΔ : W.Δ ≠ 0)
    (hsemistable : ¬ (p : ℤ_[p]) ∣ W.Δ ∨ ¬ (p : ℤ_[p]) ∣ W.c₄) :
    (oggValues (W.baseChange ℚ_[p])).Nonempty := by
  by_cases hbad : (p : ℤ_[p]) ∣ W.Δ
  · exact ⟨1, oggValues_one_of_multiplicative W hΔ hbad (hsemistable.resolve_left (not_not.mpr hbad))⟩
  · exact ⟨0, oggValues_zero_of_good W hΔ hbad⟩

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

lemma tate_model_change {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (E : WeierstrassCurve ℚ_[p]) (hW : IsModelOf W E) : IsModelOf (C • W) E := by
  obtain ⟨D, hD⟩ := hW
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]) * D, ?_⟩
  rw [mul_smul, hD]
  exact map_variableChange W C (algebraMap ℤ_[p] ℚ_[p])

theorem cuspShift_lift {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hc : (p : ℤ_[p]) ∣ W.c₄) (hd : (p : ℤ_[p]) ∣ W.Δ) :
    ∃ C : VariableChange ℤ_[p], C.u = 1 ∧
      HasCoefficientOrders (C • W) 1 1 1 1 1 := by
  have hc' : (W.map PadicInt.toZMod).c₄ = 0 := by
    rw [map_c₄]; exact (tate_dvd_iff_reduce _).1 hc
  have hd' : (W.map PadicInt.toZMod).Δ = 0 := by
    rw [map_Δ]; exact (tate_dvd_iff_reduce _).1 hd
  obtain ⟨r,s,t,ha,hb,hd,he,hf⟩ := cuspShift (W.map PadicInt.toZMod) hc' hd'
  let C : VariableChange ℤ_[p] := ⟨1, r.val, s.val, t.val⟩
  have hC : C.map PadicInt.toZMod = (⟨1,r,s,t⟩ : VariableChange (ZMod p)) := by
    ext <;> simp [C, VariableChange.map]
  have hmap := map_variableChange W C PadicInt.toZMod
  rw [hC] at hmap
  refine ⟨C, rfl, ?_⟩
  have h1 := congr_arg WeierstrassCurve.a₁ hmap
  have h2 := congr_arg WeierstrassCurve.a₂ hmap
  have h3 := congr_arg WeierstrassCurve.a₃ hmap
  have h4 := congr_arg WeierstrassCurve.a₄ hmap
  have h6 := congr_arg WeierstrassCurve.a₆ hmap
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [pow_one, tate_dvd_iff_reduce]
  · exact h1.symm.trans ha
  · exact h2.symm.trans hb
  · exact h3.symm.trans hd
  · exact h4.symm.trans he
  · exact h6.symm.trans hf

theorem quadraticDouble_lift {p : ℕ} [Fact p.Prime] (a b c : ℤ_[p])
    (ha : ¬ (p : ℤ_[p]) ∣ a) (hd : (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c) :
    ∃ z : ℤ_[p], (p : ℤ_[p]) ∣ a * z ^ 2 + b * z + c ∧
      (p : ℤ_[p]) ∣ 2 * a * z + b := by
  have ha' : PadicInt.toZMod a ≠ 0 := mt (tate_dvd_iff_reduce a).2 ha
  have hd' := (tate_dvd_iff_reduce _).1 hd
  simp only [map_sub, map_pow, map_mul, map_ofNat] at hd'
  obtain ⟨z,hz,hdz⟩ := quadraticDouble (PadicInt.toZMod a) (PadicInt.toZMod b)
    (PadicInt.toZMod c) ha' hd'
  refine ⟨(z.val : ℤ_[p]), ?_, ?_⟩ <;> rw [tate_dvd_iff_reduce]
  · simpa only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val] using hz
  · simpa only [map_add, map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val] using hdz

theorem cubicDouble_lift {p : ℕ} [Fact p.Prime] (a b c : ℤ_[p])
    (hd : (p : ℤ_[p]) ∣ cubicD a b c) :
    ∃ z : ℤ_[p], (p : ℤ_[p]) ∣ z ^ 3 + a * z ^ 2 + b * z + c ∧
      (p : ℤ_[p]) ∣ 3 * z ^ 2 + 2 * a * z + b := by
  have hd' := (tate_dvd_iff_reduce _).1 hd
  simp only [cubicD, map_sub, map_add, map_pow, map_mul, map_ofNat] at hd'
  obtain ⟨z,hz,hdz⟩ := cubicDouble (PadicInt.toZMod a) (PadicInt.toZMod b)
    (PadicInt.toZMod c) hd'
  refine ⟨(z.val : ℤ_[p]), ?_, ?_⟩ <;> rw [tate_dvd_iff_reduce]
  · simpa only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val] using hz
  · simpa only [map_add, map_mul, map_ofNat, map_pow, map_natCast, ZMod.natCast_zmod_val] using hdz

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem tate_vertical_step {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (h : ℕ) (h3 : (p : ℤ_[p]) ^ h ∣ W.a₃)
    (h6 : (p : ℤ_[p]) ^ (2*h) ∣ W.a₆)
    (hb6 : (p : ℤ_[p]) ^ (2*h+1) ∣ W.b₆) :
    ∃ T : ℤ_[p], let V := (⟨1,0,0,(p : ℤ_[p]) ^ h * T⟩ : VariableChange ℤ_[p]) • W
      (p : ℤ_[p]) ^ (h+1) ∣ V.a₃ ∧ (p : ℤ_[p]) ^ (2*h+1) ∣ V.a₆ := by
  obtain ⟨A, hA⟩ := h3
  obtain ⟨B, hB⟩ := h6
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hd : (p : ℤ_[p]) ∣ A ^ 2 + 4 * B := by
    have heq : W.b₆ = (p : ℤ_[p]) ^ (2*h) * (A ^ 2 + 4 * B) := by
      simp only [WeierstrassCurve.b₆, hA, hB]
      rw [show 2*h = h*2 by omega, pow_mul]
      ring
    rw [heq, pow_succ] at hb6
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp)).1 hb6
  have hone : ¬ (p : ℤ_[p]) ∣ (1 : ℤ_[p]) := by
    rw [tate_dvd_iff_reduce]
    simp
  have hd' : (p : ℤ_[p]) ∣ A ^ 2 - 4 * 1 * (-B) := by
    convert hd using 1
    ring
  obtain ⟨T, hT, hDT⟩ := quadraticDouble_lift 1 A (-B) hone hd'
  obtain ⟨q, hq⟩ := hT
  obtain ⟨r, hr⟩ := hDT
  refine ⟨T, ?_, ?_⟩
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, zero_mul,
      add_zero]
    refine ⟨r, ?_⟩
    rw [hA, pow_succ]
    linear_combination (p : ℤ_[p]) ^ h * hr
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, zero_mul,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), add_zero, sub_zero]
    refine ⟨-q, ?_⟩
    rw [hA, hB, pow_succ, show 2*h = h*2 by omega, pow_mul]
    linear_combination -((p : ℤ_[p]) ^ h) ^ 2 * hq

theorem tate_vertical_orders {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (h i₂ : ℕ) (hord : HasCoefficientOrders W 1 i₂ h (h+1) (2*h))
    (hb6 : (p : ℤ_[p]) ^ (2*h+1) ∣ W.b₆) :
    ∃ T : ℤ_[p], let C : VariableChange ℤ_[p] := ⟨1,0,0,(p : ℤ_[p]) ^ h * T⟩
      HasCoefficientOrders (C • W) 1 i₂ (h+1) (h+1) (2*h+1) ∧
        (C • W).a₂ = W.a₂ ∧ (C • W).Δ = W.Δ := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := hord
  obtain ⟨T,ht3,ht6⟩ := tate_vertical_step W h h3 h6 hb6
  refine ⟨T, ⟨?_, ?_, ht3, ?_, ht6⟩, ?_, ?_⟩
  · simpa [variableChange_def] using h1
  · simpa [variableChange_def] using h2
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, zero_mul,
      sub_zero, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    apply dvd_sub h4
    obtain ⟨a,ha⟩ := h1
    refine ⟨T*a, ?_⟩
    simp only [pow_one] at ha
    rw [ha, pow_succ]
    ring
  · simp [variableChange_def]
  · simp [variableChange_Δ]

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem tate_horizontal_step {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (m : ℕ) (hm : 1 ≤ m) (hord : HasCoefficientOrders W 1 1 (m+2) (m+2) (2*m+3))
    (hunit : ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂)
    (hdisc : (p : ℤ_[p]) ^ (2*m+5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) :
    ∃ R : ℤ_[p], let C : VariableChange ℤ_[p] := ⟨1,(p : ℤ_[p]) ^ (m+1)*R,0,0⟩
      HasCoefficientOrders (C • W) 1 1 (m+2) (m+3) (2*m+4) ∧
      ¬ (p : ℤ_[p]) ^ 2 ∣ (C • W).a₂ ∧ (C • W).Δ = W.Δ := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := hord
  obtain ⟨E,hE⟩ := h1
  obtain ⟨A,hA⟩ := h2
  obtain ⟨D,hD⟩ := h3
  obtain ⟨B,hB⟩ := h4
  obtain ⟨F,hF⟩ := h6
  simp only [pow_one] at hE hA
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hAunit : ¬ (p : ℤ_[p]) ∣ A := by
    intro h
    apply hunit
    rw [hA, pow_two]
    exact mul_dvd_mul_left _ h
  have hqdisc : (p : ℤ_[p]) ∣ B^2 - 4*A*F := by
    have heq : W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ =
        (p : ℤ_[p]) ^ (2*m+4) * (B^2 - 4*A*F) := by
      rw [hB,hA,hF]
      simp only [show 2*m=m*2 by omega, pow_add, pow_mul]
      ring
    have hpw : (p : ℤ_[p]) ^ (2*m+5) = (p : ℤ_[p]) ^ (2*m+4) * p := by
      rw [show 2*m+5=(2*m+4)+1 by omega, pow_succ]
    rw [heq,hpw] at hdisc
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp)).1 hdisc
  obtain ⟨R,hR,hdR⟩ := quadraticDouble_lift A B F hAunit hqdisc
  obtain ⟨q,hq⟩ := hR
  obtain ⟨r,hr⟩ := hdR
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  have hmp : (p : ℤ_[p]) ^ m = p * (p : ℤ_[p]) ^ k := by
    rw [hk,pow_add,pow_one]
  refine ⟨R, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  · simpa [variableChange_def] using (show (p : ℤ_[p]) ^ 1 ∣ W.a₁ from ⟨E, by simpa using hE⟩)
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, zero_mul,
      sub_zero, zero_pow (by decide : 2 ≠ 0)]
    refine ⟨A+3*(p : ℤ_[p])^m*R, ?_⟩
    rw [hA]
    simp only [pow_succ]
    ring
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, mul_zero, add_zero]
    refine ⟨D+R*E, ?_⟩
    rw [hD,hE]
    simp only [pow_add]
    ring
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
      zero_mul, mul_zero, sub_zero, add_zero]
    refine ⟨r + 3 * (p : ℤ_[p]) ^ k * R ^ 2, ?_⟩
    rw [hB,hA]
    simp only [pow_add]
    linear_combination (norm := skip) (p : ℤ_[p]) ^ m * (p : ℤ_[p]) ^ 2 * hr
    rw [hmp]
    ring
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
      zero_mul, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    refine ⟨q + (p : ℤ_[p]) ^ k * R ^ 3, ?_⟩
    rw [hF,hB,hA]
    simp only [show 2*m=m*2 by omega, pow_add, pow_mul]
    linear_combination (norm := skip) (p : ℤ_[p]) ^ (2*m) * (p : ℤ_[p]) ^ 3 * hq
    simp only [show 2*m=m*2 by omega, pow_mul]
    rw [hmp]
    ring
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, zero_mul,
      sub_zero, zero_pow (by decide : 2 ≠ 0)]
    intro hu
    apply hunit
    have hs : (p : ℤ_[p]) ^ 2 ∣ 3 * ((p : ℤ_[p]) ^ (m+1) * R) := by
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_left
      exact pow_dvd_pow _ (by omega)
    convert dvd_sub hu hs using 1
    ring
  · simp [variableChange_Δ]

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem tate_cubic_step {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hord : HasCoefficientOrders W 1 1 2 2 3)
    (hdisc : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W) :
    ∃ R : ℤ_[p], let C : VariableChange ℤ_[p] := ⟨1,(p : ℤ_[p])*R,0,0⟩
      HasCoefficientOrders (C • W) 1 1 2 3 4 ∧ (C • W).Δ = W.Δ := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := hord
  obtain ⟨E,hE⟩ := h1
  obtain ⟨A,hA⟩ := h2
  obtain ⟨D,hD⟩ := h3
  obtain ⟨B,hB⟩ := h4
  obtain ⟨F,hF⟩ := h6
  simp only [pow_one] at hE hA
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have heq : cubicDisc W = (p : ℤ_[p]) ^ 6 * cubicD A B F := by
    simp only [cubicDisc,cubicD,hA,hB,hF]
    ring
  have hd : (p : ℤ_[p]) ∣ cubicD A B F := by
    rw [heq, show (p : ℤ_[p]) ^ 7 = (p : ℤ_[p]) ^ 6 * p by ring] at hdisc
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp)).1 hdisc
  obtain ⟨R,hR,hdR⟩ := cubicDouble_lift A B F hd
  obtain ⟨q,hq⟩ := hR
  obtain ⟨r,hr⟩ := hdR
  refine ⟨R, ⟨?_,?_,?_,?_,?_⟩, ?_⟩
  · simpa [variableChange_def] using (show (p : ℤ_[p]) ^ 1 ∣ W.a₁ from ⟨E, by simpa using hE⟩)
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, zero_mul,
      sub_zero, zero_pow (by decide : 2 ≠ 0), pow_one]
    refine ⟨A+3*R, ?_⟩
    rw [hA]
    ring
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, mul_zero, add_zero]
    refine ⟨D+R*E, ?_⟩
    rw [hD,hE]
    ring
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
      zero_mul, mul_zero, sub_zero, add_zero]
    refine ⟨r, ?_⟩
    rw [hB,hA]
    linear_combination (p : ℤ_[p]) ^ 2 * hr
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
      zero_mul, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    refine ⟨q, ?_⟩
    rw [hF,hB,hA]
    linear_combination (p : ℤ_[p]) ^ 3 * hq
  · simp [variableChange_Δ]

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem tate_scale_descent {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hΔ : W.Δ ≠ 0) (hord : HasCoefficientOrders W 1 2 3 4 6) :
    ∃ V : WeierstrassCurve ℤ_[p], IsModelOf V (W.baseChange ℚ_[p]) ∧
      V.Δ ≠ 0 ∧ W.Δ.valuation = 12 + V.Δ.valuation := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := hord
  let V : WeierstrassCurve ℤ_[p] := ⟨a,b,c,d,e⟩
  have heq : W.Δ = (p : ℤ_[p]) ^ 12 * V.Δ := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha,hb,hc,hd,he]
    dsimp [V]
    ring
  have hV : V.Δ ≠ 0 := by
    intro h
    apply hΔ
    rw [heq,h,mul_zero]
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let C : VariableChange ℚ_[p] := ⟨Units.mk0 (p : ℚ_[p]) hp,0,0,0⟩
  refine ⟨V, ⟨C, ?_⟩, hV, ?_⟩
  · ext <;> simp [C,V,baseChange,WeierstrassCurve.map,variableChange_def,ha,hb,hc,hd,he,hp]
  · rw [heq, PadicInt.valuation_mul (pow_ne_zero 12 hp') hV,
      PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem tate_a4_order_two {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hord : HasCoefficientOrders W 1 1 1 1 2)
    (hb8 : (p : ℤ_[p]) ^ 3 ∣ W.b₈) : (p : ℤ_[p]) ^ 2 ∣ W.a₄ := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := hord
  simp only [pow_one] at ha hb hc hd
  have hrem : (p : ℤ_[p]) ^ 3 ∣ W.b₈ + W.a₄ ^ 2 := by
    refine ⟨(p : ℤ_[p])*a^2*e+4*b*e-a*c*d+b*c^2, ?_⟩
    simp only [WeierstrassCurve.b₈,ha,hb,hc,hd,he]
    ring
  have hsquare : (p : ℤ_[p]) ^ 3 ∣ W.a₄ ^ 2 := by
    convert dvd_sub hrem hb8 using 1
    ring
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have heq : W.a₄ ^ 2 = (p : ℤ_[p]) ^ 2 * d^2 := by rw [hd]; ring
  rw [heq, show (p : ℤ_[p]) ^ 3 = (p : ℤ_[p]) ^ 2 * p by ring] at hsquare
  have hdsq : (p : ℤ_[p]) ∣ d^2 :=
    (mul_dvd_mul_iff_left (pow_ne_zero 2 hp)).1 hsquare
  have hdd : (p : ℤ_[p]) ∣ d := PadicInt.prime_p.dvd_of_dvd_pow hdsq
  rw [hd,pow_two]
  exact mul_dvd_mul_left _ hdd

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

lemma tate_model_trans {p : ℕ} [Fact p.Prime] (U V : WeierstrassCurve ℤ_[p])
    (E : WeierstrassCurve ℚ_[p]) (hVU : IsModelOf V (U.baseChange ℚ_[p]))
    (hUE : IsModelOf U E) : IsModelOf V E := by
  obtain ⟨C,hC⟩ := hVU
  obtain ⟨D,hD⟩ := hUE
  exact ⟨C*D, by rw [mul_smul,hD,hC]⟩

theorem tate_star_progress {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (j : ℕ) (hj : 1 ≤ j) (hstar : HasStarOrders W j)
    (hfail : ¬ SatisfiesStarCondition W j) :
    ∃ C : VariableChange ℤ_[p], C.u = 1 ∧ HasStarOrders (C • W) (j+1) ∧
      (C • W).Δ = W.Δ := by
  classical
  rcases Nat.even_or_odd j with heven | hodd
  · have hnot : ¬ Odd j := Nat.not_odd_iff_even.mpr heven
    have hdisc : (p : ℤ_[p]) ^ (j+5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
      simpa only [SatisfiesStarCondition, ite_eq_right hnot, not_not] using hfail
    obtain ⟨m,hm⟩ := heven
    have heq : j = 2*m := by omega
    subst j
    have hmpos : 1 ≤ m := by omega
    have hord : HasCoefficientOrders W 1 1 (m+2) (m+2) (2*m+3) := by
      convert hstar.1 using 1 <;> omega
    have hdisc' : (p : ℤ_[p]) ^ (2*m+5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
      simpa only [two_mul] using hdisc
    obtain ⟨R,hR,hu,hd⟩ := tate_horizontal_step W m hmpos hord hstar.2 hdisc'
    refine ⟨⟨1,(p : ℤ_[p])^(m+1)*R,0,0⟩,rfl,⟨?_,hu⟩,hd⟩
    convert hR using 1 <;> omega
  · have hdisc : (p : ℤ_[p]) ^ (j+4) ∣ W.b₆ := by
      simpa only [SatisfiesStarCondition, ite_eq_left hodd, not_not] using hfail
    obtain ⟨m,hm⟩ := hodd
    have heq : j = 2*m+1 := by omega
    subst j
    have hord : HasCoefficientOrders W 1 1 (m+2) ((m+2)+1) (2*(m+2)) := by
      convert hstar.1 using 1 <;> omega
    have hdisc' : (p : ℤ_[p]) ^ (2*(m+2)+1) ∣ W.b₆ := by
      convert hdisc using 1
    obtain ⟨T,hT,ha,hd⟩ := tate_vertical_orders W (m+2) 1 hord hdisc'
    refine ⟨⟨1,0,0,(p : ℤ_[p])^(m+2)*T⟩,rfl,⟨?_,?_⟩,hd⟩
    · convert hT using 1 <;> omega
    · rw [ha]
      exact hstar.2

theorem tate_star_terminates {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (j : ℕ) (hΔ : W.Δ ≠ 0) (hj : 1 ≤ j) (hstar : HasStarOrders W j) :
    ∃ (V : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol),
      IsModelOf V (W.baseChange ℚ_[p]) ∧ IsTateForm V κ := by
  classical
  by_cases hstop : SatisfiesStarCondition W j
  · refine ⟨W,.typeIStar j,tate_model_self W,?_⟩
    cases j with
    | zero => omega
    | succ j => exact ⟨hstar,hstop⟩
  · obtain ⟨C,hu,hnext,hd⟩ := tate_star_progress W j hj hstar hstop
    have hΔ' : (C • W).Δ ≠ 0 := by rwa [hd]
    obtain ⟨V,κ,hV,hκ⟩ := tate_star_terminates (C • W) (j+1) hΔ' (by omega) hnext
    exact ⟨V,κ,tate_model_trans (C • W) V _ hV
      (tate_model_change W C _ (tate_model_self W)),hκ⟩
termination_by W.Δ.valuation-(j+6)
decreasing_by
  have hb := (tate_dvd_iff_valuation hΔ' (j+1+6)).1
    (star_discriminant_order (C • W) (j+1) (by omega) hnext)
  rw [hd] at hb
  simp only [hd]
  omega

end W1009

namespace W1009
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

abbrev TateModelExists {p : ℕ} [Fact p.Prime] (U : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ (V : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol),
    IsModelOf V (U.baseChange ℚ_[p]) ∧ IsTateForm V κ

lemma tate_exists_of_change {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) (h : TateModelExists (C • W)) : TateModelExists W := by
  obtain ⟨V,κ,hV,hκ⟩ := h
  exact ⟨V,κ,tate_model_trans (C • W) V _ hV
    (tate_model_change W C _ (tate_model_self W)),hκ⟩

theorem tate_triple {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hΔ : W.Δ ≠ 0) (hord : HasCoefficientOrders W 1 2 2 3 4)
    (ih : ∀ V : WeierstrassCurve ℤ_[p], V.Δ ≠ 0 →
      V.Δ.valuation < W.Δ.valuation → TateModelExists V) : TateModelExists W := by
  classical
  by_cases h5 : (p : ℤ_[p]) ^ 5 ∣ W.b₆
  · obtain ⟨T,hord',_ha2,hD⟩ := tate_vertical_orders W 2 2 hord h5
    let C : VariableChange ℤ_[p] := ⟨1,0,0,(p : ℤ_[p])^2*T⟩
    let U := C • W
    change HasCoefficientOrders U 1 2 3 3 5 at hord'
    change U.Δ = W.Δ at hD
    have hUΔ : U.Δ ≠ 0 := by rwa [hD]
    apply tate_exists_of_change W C
    change TateModelExists U
    by_cases h4 : (p : ℤ_[p]) ^ 4 ∣ U.a₄
    · by_cases h6 : (p : ℤ_[p]) ^ 6 ∣ U.a₆
      · have hdeep : HasCoefficientOrders U 1 2 3 4 6 :=
          ⟨hord'.1,hord'.2.1,hord'.2.2.1,h4,h6⟩
        obtain ⟨V,hV,hVΔ,hval⟩ := tate_scale_descent U hUΔ hdeep
        have hlt : V.Δ.valuation < W.Δ.valuation := by rw [hD] at hval; omega
        obtain ⟨Z,κ,hZ,hκ⟩ := ih V hVΔ hlt
        exact ⟨Z,κ,tate_model_trans V Z _ hZ hV,hκ⟩
      · exact ⟨U,.typeIIStar,tate_model_self U,
          ⟨⟨hord'.1,hord'.2.1,hord'.2.2.1,h4,hord'.2.2.2.2⟩,h6⟩⟩
    · exact ⟨U,.typeIIIStar,tate_model_self U,⟨hord',h4⟩⟩
  · exact ⟨W,.typeIVStar,tate_model_self W,⟨hord,h5⟩⟩

theorem tate_middle {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hΔ : W.Δ ≠ 0) (hord : HasCoefficientOrders W 1 1 2 2 3)
    (ih : ∀ V : WeierstrassCurve ℤ_[p], V.Δ ≠ 0 →
      V.Δ.valuation < W.Δ.valuation → TateModelExists V) : TateModelExists W := by
  classical
  by_cases h7 : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  · obtain ⟨R,hord',hD⟩ := tate_cubic_step W hord h7
    let C : VariableChange ℤ_[p] := ⟨1,(p : ℤ_[p])*R,0,0⟩
    let U := C • W
    change HasCoefficientOrders U 1 1 2 3 4 at hord'
    change U.Δ = W.Δ at hD
    have hUΔ : U.Δ ≠ 0 := by rwa [hD]
    apply tate_exists_of_change W C
    change TateModelExists U
    by_cases h2 : (p : ℤ_[p]) ^ 2 ∣ U.a₂
    · apply tate_triple U hUΔ
        ⟨hord'.1,h2,hord'.2.2.1,hord'.2.2.2.1,hord'.2.2.2.2⟩
      intro V hV hlt
      apply ih V hV
      rwa [hD] at hlt
    · exact tate_star_terminates U 1 hUΔ (by decide) ⟨hord',h2⟩
  · exact ⟨W,.typeIStar 0,tate_model_self W,⟨hord,h7⟩⟩

lemma tate_cusp_of_orders {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hord : HasCoefficientOrders W 1 1 1 1 1) : HasCuspAtOrigin W := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := hord
  simp only [pow_one] at h1 h2 h3 h4 h6
  refine ⟨h3,h4,h6,?_⟩
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  refine ⟨(p : ℤ_[p])*a^2+4*b,?_⟩
  simp only [WeierstrassCurve.b₂,ha,hb]
  ring

theorem tate_normalized {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hΔ : W.Δ ≠ 0) (hord : HasCoefficientOrders W 1 1 1 1 1)
    (ih : ∀ V : WeierstrassCurve ℤ_[p], V.Δ ≠ 0 →
      V.Δ.valuation < W.Δ.valuation → TateModelExists V) : TateModelExists W := by
  classical
  have hcusp := tate_cusp_of_orders W hord
  by_cases h6 : (p : ℤ_[p]) ^ 2 ∣ W.a₆
  · by_cases hb8 : (p : ℤ_[p]) ^ 3 ∣ W.b₈
    · by_cases hb6 : (p : ℤ_[p]) ^ 3 ∣ W.b₆
      · have h4 := tate_a4_order_two W
          ⟨hord.1,hord.2.1,hord.2.2.1,hord.2.2.2.1,h6⟩ hb8
        have horders : HasCoefficientOrders W 1 1 1 2 2 :=
          ⟨hord.1,hord.2.1,hord.2.2.1,h4,h6⟩
        obtain ⟨T,hord',_ha2,hD⟩ := tate_vertical_orders W 1 1 horders hb6
        let C : VariableChange ℤ_[p] := ⟨1,0,0,(p : ℤ_[p])^1*T⟩
        let U := C • W
        change HasCoefficientOrders U 1 1 2 2 3 at hord'
        change U.Δ = W.Δ at hD
        have hUΔ : U.Δ ≠ 0 := by rwa [hD]
        apply tate_exists_of_change W C
        apply tate_middle U hUΔ hord'
        intro V hV hlt
        apply ih V hV
        rwa [hD] at hlt
      · exact ⟨W,.typeIV,tate_model_self W,⟨hcusp,h6,hb8,hb6⟩⟩
    · exact ⟨W,.typeIII,tate_model_self W,⟨hcusp,h6,hb8⟩⟩
  · exact ⟨W,.typeII,tate_model_self W,⟨hcusp,h6⟩⟩

theorem local_tate_model_exists {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (hΔ : W.Δ ≠ 0) :
    ∃ (V : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol),
      IsModelOf V (W.baseChange ℚ_[p]) ∧ IsTateForm V κ := by
  classical
  by_cases hc : (p : ℤ_[p]) ∣ W.c₄
  · by_cases hd : (p : ℤ_[p]) ∣ W.Δ
    · obtain ⟨C,hu,hord⟩ := cuspShift_lift W hc hd
      have hD : (C • W).Δ = W.Δ := by simp [variableChange_Δ,hu]
      have hUΔ : (C • W).Δ ≠ 0 := by rwa [hD]
      apply tate_exists_of_change W C
      apply tate_normalized (C • W) hUΔ hord
      intro V hV hlt
      exact local_tate_model_exists V hV
    · have hz : W.Δ.valuation = 0 := by
        have h := mt (tate_dvd_iff_valuation hΔ 1).2 (by simpa using hd)
        omega
      exact ⟨W,.typeI W.Δ.valuation,tate_model_self W,
        tate_typeI_valuation W hΔ (Or.inl hz)⟩
  · exact ⟨W,.typeI W.Δ.valuation,tate_model_self W,
      tate_typeI_valuation W hΔ (Or.inr hc)⟩
termination_by W.Δ.valuation
decreasing_by
  rwa [hD] at hlt

theorem oggValues_nonempty : OggGoal := by
  intro p inst U hU
  obtain ⟨V,κ,hm,ht⟩ := local_tate_model_exists U hU
  have hV : V.Δ ≠ 0 := by
    obtain ⟨C,hC⟩ := hm
    have hU' : (U.baseChange ℚ_[p]).Δ ≠ 0 := by
      simpa [baseChange] using (PadicInt.coe_ne_zero.mpr hU : (U.Δ : ℚ_[p]) ≠ 0)
    have hC' : (C • U.baseChange ℚ_[p]).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hU'
    rw [hC] at hC'
    intro hz
    exact hC' (by simp [baseChange,hz])
  exact ⟨V.Δ.valuation+1-κ.componentCount,V,κ,hm,ht,
    Nat.sub_add_cancel (tate_componentCount_le V hV κ ht)⟩

end W1009

namespace W1009
open WeierstrassCurve SzpiroConjectureSharp.Corollaries.ConductorCount

theorem tate_additive_discriminant_lower {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (hΔ : W.Δ ≠ 0) (κ : KodairaSymbol)
    (ht : IsTateForm W κ) (ha : ∀ n, κ ≠ .typeI n) :
    κ.componentCount + 1 ≤ W.Δ.valuation := by
  have ord {d : ℕ} (h : (p : ℤ_[p])^d ∣ W.Δ) : d ≤ W.Δ.valuation :=
    (tate_dvd_iff_valuation hΔ d).mp h
  cases κ with
  | typeI n => exact (ha n rfl).elim
  | typeII => exact ord (typeII_discriminant_order W ht)
  | typeIII => exact ord (typeIII_discriminant_order W ht)
  | typeIV => exact ord (typeIV_discriminant_order W ht)
  | typeIStar n =>
    cases n with
    | zero => exact ord (typeIStar_zero_discriminant_order W ht)
    | succ n =>
      simpa only [KodairaSymbol.componentCount, Nat.add_assoc] using
        ord (star_discriminant_order W (n+1) (by omega) ht.1)
  | typeIVStar => exact ord (typeIVStar_discriminant_order W ht)
  | typeIIIStar => exact ord (typeIIIStar_discriminant_order W ht)
  | typeIIStar => exact ord (typeIIStar_discriminant_order W ht)

theorem tate_additive_ogg_lower {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (hΔ : W.Δ ≠ 0) (κ : KodairaSymbol)
    (ht : IsTateForm W κ) (ha : ∀ n, κ ≠ .typeI n) (f : ℕ)
    (hf : f + κ.componentCount = W.Δ.valuation + 1) : 2 ≤ f := by
  have h := tate_additive_discriminant_lower W hΔ κ ht ha
  omega

theorem tate_typeI_ogg_value {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (hΔ : W.Δ ≠ 0) (n f : ℕ)
    (ht : IsTateForm W (.typeI n))
    (hf : f + (KodairaSymbol.typeI n).componentCount = W.Δ.valuation + 1) :
    f = if n = 0 then 0 else 1 := by
  have h1 := (tate_dvd_iff_valuation hΔ n).mp ht.1
  have h2 : ¬ n+1 ≤ W.Δ.valuation := fun h ↦ ht.2.1 ((tate_dvd_iff_valuation hΔ _).mpr h)
  simp only [KodairaSymbol.componentCount] at hf
  split_ifs <;> omega

theorem model_discriminant_ne_zero {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (hE : E.Δ ≠ 0)
    (W : WeierstrassCurve ℤ_[p]) (hm : IsModelOf W E) : W.Δ ≠ 0 := by
  obtain ⟨C,hC⟩ := hm
  have hn : (C • E).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE
  rw [hC] at hn
  intro hz
  exact hn (by simp [baseChange, hz])

theorem oggValues_nonempty_of_tate_model {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (hE : E.Δ ≠ 0)
    (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol)
    (hm : IsModelOf W E) (ht : IsTateForm W κ) : (oggValues E).Nonempty := by
  have hΔ := model_discriminant_ne_zero E hE W hm
  exact ⟨W.Δ.valuation+1-κ.componentCount, W, κ, hm, ht,
    Nat.sub_add_cancel (tate_componentCount_le W hΔ κ ht)⟩

theorem oggValues_bad_lower {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (hE : E.Δ ≠ 0)
    (hb : ∀ W : WeierstrassCurve ℤ_[p], IsModelOf W E → ¬ IsTateForm W (.typeI 0))
    (f : ℕ) (hf : f ∈ oggValues E) : 1 ≤ f := by
  obtain ⟨W,κ,hm,ht,he⟩ := hf
  have hd := model_discriminant_ne_zero E hE W hm
  by_cases hi : ∃ n, κ = .typeI n
  · obtain ⟨n,rfl⟩ := hi
    have hn : n ≠ 0 := fun hz ↦ hb W hm (hz ▸ ht)
    have hv := tate_typeI_ogg_value W hd n f ht he
    simp only [hn, ite_false] at hv
    omega
  · have ha : ∀ n, κ ≠ .typeI n := by simpa only [not_exists] using hi
    exact (by omega : 1 ≤ 2).trans (tate_additive_ogg_lower W hd κ ht ha f he)

theorem oggValues_additive_lower {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (hE : E.Δ ≠ 0)
    (ha : ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ),
      IsModelOf W E → ¬ IsTateForm W (.typeI n))
    (f : ℕ) (hf : f ∈ oggValues E) : 2 ≤ f := by
  obtain ⟨W,κ,hm,ht,he⟩ := hf
  have hd := model_discriminant_ne_zero E hE W hm
  exact tate_additive_ogg_lower W hd κ ht (fun n heq ↦ ha W n hm (heq ▸ ht)) f he

theorem conductorExponent_lower {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (hne : (oggValues E).Nonempty)
    (b : ℕ) (hb : ∀ f ∈ oggValues E, b ≤ f) : b ≤ conductorExponent E := by
  exact hb _ (Nat.sInf_mem hne)

end W1009

namespace W1009
open WeierstrassCurve SzpiroConjectureSharp.Corollaries.ConductorCount

theorem padic_baseChange_paths {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ) :
    (W.baseChange ℚ).baseChange ℚ_[p] = (W.baseChange ℤ_[p]).baseChange ℚ_[p] := by
  ext <;> simp [baseChange, WeierstrassCurve.map]

theorem integral_conductorExponent_good {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hp : ¬ p ∣ W.Δ.natAbs) :
    conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) = 0 := by
  rw [padic_baseChange_paths]
  apply conductorExponent_eq_zero_of_good
  · simpa [baseChange] using (Int.cast_ne_zero.mpr hΔ : (W.Δ : ℤ_[p]) ≠ 0)
  · simp only [baseChange, map_Δ]
    change ¬ (p : ℤ_[p]) ∣ (W.Δ : ℤ_[p])
    intro hd
    have hi : (p : ℤ) ∣ W.Δ := by
      simpa only [pow_one] using (PadicInt.pow_p_dvd_int_iff 1 W.Δ).mp
        (by simpa only [pow_one] using hd)
    exact hp (Int.natCast_dvd.mp hi)

def badPrimeSet (W : WeierstrassCurve ℤ) : Finset Nat.Primes :=
  W.Δ.natAbs.primeFactors.subtype Nat.Prime

noncomputable def localExponent (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℕ :=
  haveI : Fact p.val.Prime := ⟨p.property⟩
  conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p.val])

theorem localExponent_eq_zero_outside (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (p : Nat.Primes) (hp : p ∉ badPrimeSet W) :
    localExponent W p = 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  apply integral_conductorExponent_good W hΔ
  intro hd
  exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr
    ⟨p.property, hd, Int.natAbs_ne_zero.mpr hΔ⟩))

theorem conductor_eq_badPrime_product (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    conductor (W.baseChange ℚ) = ∏ p ∈ badPrimeSet W, p.val ^ localExponent W p := by
  classical
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  by_contra hn
  have hz := localExponent_eq_zero_outside W hΔ p hn
  apply hp
  change p.val ^ localExponent W p = 1
  rw [hz, pow_zero]

theorem conductor_pos (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < conductor (W.baseChange ℚ) := by
  rw [conductor_eq_badPrime_product W hΔ]
  exact Finset.prod_pos (fun p _ ↦ pow_pos p.property.pos _)

theorem conductor_factorization (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : Nat.Primes) :
    (conductor (W.baseChange ℚ)).factorization p.val = localExponent W p := by
  classical
  rw [conductor_eq_badPrime_product W hΔ,
    Nat.factorization_prod_apply (fun q _ ↦ pow_ne_zero _ q.property.ne_zero)]
  calc
    _ = ∑ q ∈ badPrimeSet W, if q = p then localExponent W p else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [q.property.factorization_pow, Finsupp.single_apply]
      by_cases h : q = p
      · subst q
        simp
      · have h' : q.val ≠ p.val := fun he ↦ h (Subtype.ext he)
        simp [h, h']
    _ = localExponent W p := by
      by_cases hp : p ∈ badPrimeSet W
      · simp [hp]
      · simp [localExponent_eq_zero_outside W hΔ p hp]

end W1009

namespace W1009
open WeierstrassCurve

theorem change_r_quartic {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    C.r ^ 4 - W.b₄ * C.r ^ 2 -
      ((C.u : K) ^ 6 * (C • W).b₆ + 2 * W.b₆) * C.r -
      (W.b₈ - (C.u : K) ^ 8 * (C • W).b₈) = 0 := by
  rw [variableChange_b₆, variableChange_b₈]
  have hu : (C.u : K) ≠ 0 := Units.ne_zero C.u
  simp only [Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem change_s_quadratic {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    C.s ^ 2 + W.a₁ * C.s +
      ((C.u : K) ^ 2 * (C • W).a₂ - W.a₂ - 3 * C.r) = 0 := by
  rw [variableChange_a₂]
  have hu : (C.u : K) ≠ 0 := Units.ne_zero C.u
  simp only [Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem change_t_quadratic {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    C.t ^ 2 + (W.a₃ + C.r * W.a₁) * C.t +
      (C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ -
      C.r ^ 2 * W.a₂ - C.r ^ 3 = 0 := by
  rw [variableChange_a₆]
  have hu : (C.u : K) ≠ 0 := Units.ne_zero C.u
  simp only [Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem integral_quadratic_root {p : ℕ} [Fact p.Prime]
    (a b : ℤ_[p]) (z : ℚ_[p]) (hz : z ^ 2 + a * z + b = 0) :
    ∃ v : ℤ_[p], (v : ℚ_[p]) = z := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine ⟨Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b,
    ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using hz

theorem integral_quartic_root {p : ℕ} [Fact p.Prime]
    (a b c : ℤ_[p]) (z : ℚ_[p])
    (hz : z ^ 4 - a * z ^ 2 - b * z - c = 0) :
    ∃ v : ℤ_[p], (v : ℚ_[p]) = z := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine ⟨Polynomial.X ^ 4 - Polynomial.C a * Polynomial.X ^ 2 -
    Polynomial.C b * Polynomial.X - Polynomial.C c, ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using hz

theorem integral_change_parameters {p : ℕ} [Fact p.Prime]
    (W V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (hC : C • W.baseChange ℚ_[p] = V.baseChange ℚ_[p])
    (hu : ‖(C.u : ℚ_[p])‖ ≤ 1) :
    ∃ r s t : ℤ_[p], (r : ℚ_[p]) = C.r ∧
      (s : ℚ_[p]) = C.s ∧ (t : ℚ_[p]) = C.t := by
  let u : ℤ_[p] := ⟨C.u, hu⟩
  have hr := change_r_quartic (W.baseChange ℚ_[p]) C
  rw [hC] at hr
  simp only [baseChange, map_b₄, map_b₆, map_b₈] at hr
  obtain ⟨r, hr⟩ := integral_quartic_root W.b₄ (u ^ 6 * V.b₆ + 2 * W.b₆)
    (W.b₈ - u ^ 8 * V.b₈) C.r (by exact hr)
  have hs := change_s_quadratic (W.baseChange ℚ_[p]) C
  rw [hC, ← hr] at hs
  simp only [baseChange, map] at hs
  obtain ⟨s, hs⟩ := integral_quadratic_root W.a₁
    (u ^ 2 * V.a₂ - W.a₂ - 3 * r) C.s (by exact hs)
  have ht := change_t_quadratic (W.baseChange ℚ_[p]) C
  rw [hC, ← hr] at ht
  simp only [baseChange, map, PadicInt.algebraMap_apply] at ht
  obtain ⟨t, ht⟩ := integral_quadratic_root (W.a₃ + r * W.a₁)
    (u ^ 6 * V.a₆ - W.a₆ - r * W.a₄ - r ^ 2 * W.a₂ - r ^ 3) C.t
    (by
      push_cast
      change C.t ^ 2 + ((W.a₃ : ℚ_[p]) + (r : ℚ_[p]) * W.a₁) * C.t +
        ((C.u : ℚ_[p]) ^ 6 * V.a₆ - W.a₆ - (r : ℚ_[p]) * W.a₄ -
          (r : ℚ_[p]) ^ 2 * W.a₂ - (r : ℚ_[p]) ^ 3) = 0
      linear_combination ht)
  exact ⟨r, s, t, hr, hs, ht⟩

theorem integral_scaled_chart {p : ℕ} [Fact p.Prime]
    (W V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (hC : C • W.baseChange ℚ_[p] = V.baseChange ℚ_[p])
    (u : ℤ_[p]) (hu : (u : ℚ_[p]) = C.u) :
    ∃ r s t : ℤ_[p],
      let A := (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W
      A.a₁ = u * V.a₁ ∧ A.a₂ = u ^ 2 * V.a₂ ∧
      A.a₃ = u ^ 3 * V.a₃ ∧ A.a₄ = u ^ 4 * V.a₄ ∧ A.a₆ = u ^ 6 * V.a₆ := by
  have hunorm : ‖(C.u : ℚ_[p])‖ ≤ 1 := hu ▸ u.2
  obtain ⟨r, s, t, hr, hs, ht⟩ := integral_change_parameters W V C hC hunorm
  let D : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  let S : VariableChange ℚ_[p] := ⟨C.u⁻¹, 0, 0, 0⟩
  have hD : D.map (algebraMap ℤ_[p] ℚ_[p]) = S * C := by
    ext <;> simp [D, S, VariableChange.map, VariableChange.mul_def, PadicInt.algebraMap_apply, hr, hs, ht]
  have hA : (D • W).baseChange ℚ_[p] = S • V.baseChange ℚ_[p] := by
    change (D • W).map (algebraMap ℤ_[p] ℚ_[p]) = _
    rw [← map_variableChange, hD, mul_smul]
    exact congrArg (fun E => S • E) hC
  refine ⟨r, s, t, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply PadicInt.ext
  · have h := congrArg WeierstrassCurve.a₁ hA
    simpa only [D, baseChange, map, S, variableChange_def, PadicInt.coe_mul, PadicInt.coe_pow, inv_inv, zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), PadicInt.algebraMap_apply, ← hu] using h
  · have h := congrArg WeierstrassCurve.a₂ hA
    simpa only [D, baseChange, map, S, variableChange_def, PadicInt.coe_mul, PadicInt.coe_pow, inv_inv, zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), PadicInt.algebraMap_apply, ← hu] using h
  · have h := congrArg WeierstrassCurve.a₃ hA
    simpa only [D, baseChange, map, S, variableChange_def, PadicInt.coe_mul, PadicInt.coe_pow, inv_inv, zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), PadicInt.algebraMap_apply, ← hu] using h
  · have h := congrArg WeierstrassCurve.a₄ hA
    simpa only [D, baseChange, map, S, variableChange_def, PadicInt.coe_mul, PadicInt.coe_pow, inv_inv, zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), PadicInt.algebraMap_apply, ← hu] using h
  · have h := congrArg WeierstrassCurve.a₆ hA
    simpa only [D, baseChange, map, S, variableChange_def, PadicInt.coe_mul, PadicInt.coe_pow, inv_inv, zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), PadicInt.algebraMap_apply, ← hu] using h

 theorem integral_contracted_chart {p : ℕ} [Fact p.Prime]
    (W V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (hC : C • W.baseChange ℚ_[p] = V.baseChange ℚ_[p])
    (hu : ‖(C.u : ℚ_[p])‖ < 1) :
    ∃ r s t : ℤ_[p],
      SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders
        ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 2 3 4 6 := by
  let u : ℤ_[p] := ⟨C.u, hu.le⟩
  have hp : (p : ℤ_[p]) ∣ u := (PadicInt.norm_lt_one_iff_dvd u).mp hu
  obtain ⟨r, s, t, h₁, h₂, h₃, h₄, h₆⟩ := integral_scaled_chart W V C hC u rfl
  refine ⟨r, s, t, ?_⟩
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders
  rw [h₁, h₂, h₃, h₄, h₆]
  exact ⟨by simpa using hp.mul_right V.a₁,
    (pow_dvd_pow_of_dvd hp 2).mul_right V.a₂, (pow_dvd_pow_of_dvd hp 3).mul_right V.a₃,
    (pow_dvd_pow_of_dvd hp 4).mul_right V.a₄, (pow_dvd_pow_of_dvd hp 6).mul_right V.a₆⟩

open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem padic_residue_eq_appr {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = (x.appr n : ZMod (p ^ n)) := rfl

theorem padic_dvd_of_residue_eq {p : ℕ} [Fact p.Prime]
    (n i : ℕ) (hi : i ≤ n) (a b : ℤ_[p])
    (hab : PadicInt.toZModPow n a = PadicInt.toZModPow n b)
    (hb : (p : ℤ_[p]) ^ i ∣ b) : (p : ℤ_[p]) ^ i ∣ a := by
  have hsub : (p : ℤ_[p]) ^ n ∣ a - b := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    rw [map_sub, hab, sub_self]
  simpa using dvd_add ((pow_dvd_pow (p : ℤ_[p]) hi).trans hsub) hb

theorem integer_approx_chart {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (r s t : ℤ_[p])
    (h : HasCoefficientOrders
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6) :
    ∃ r₀ s₀ t₀ : ℤ,
      let A := (⟨1, r₀, s₀, t₀⟩ : VariableChange ℤ) • W
      (p : ℤ) ∣ A.a₁ ∧ (p : ℤ) ^ 2 ∣ A.a₂ ∧
      (p : ℤ) ^ 3 ∣ A.a₃ ∧ (p : ℤ) ^ 4 ∣ A.a₄ ∧ (p : ℤ) ^ 6 ∣ A.a₆ := by
  let D : VariableChange ℤ := ⟨1, r.appr 6, s.appr 6, t.appr 6⟩
  let A := D • W
  let V := (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]
  have hres : (A.baseChange ℤ_[p]).map (PadicInt.toZModPow 6) =
      V.map (PadicInt.toZModPow 6) := by
    ext <;> simp [A, D, V, baseChange, map, variableChange_def]
    all_goals simp only [padic_residue_eq_appr]
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  refine ⟨r.appr 6, s.appr 6, t.appr 6, ?_, ?_, ?_, ?_, ?_⟩
  · have he := congrArg WeierstrassCurve.a₁ hres
    have ha := padic_dvd_of_residue_eq 6 1 (by decide)
      ((A.baseChange ℤ_[p]).a₁) V.a₁ he h₁
    simpa [A, D, baseChange, map] using (PadicInt.pow_p_dvd_int_iff 1 A.a₁).mp ha
  · have he := congrArg WeierstrassCurve.a₂ hres
    have ha := padic_dvd_of_residue_eq 6 2 (by decide)
      ((A.baseChange ℤ_[p]).a₂) V.a₂ he h₂
    exact (PadicInt.pow_p_dvd_int_iff 2 A.a₂).mp ha
  · have he := congrArg WeierstrassCurve.a₃ hres
    have ha := padic_dvd_of_residue_eq 6 3 (by decide)
      ((A.baseChange ℤ_[p]).a₃) V.a₃ he h₃
    exact (PadicInt.pow_p_dvd_int_iff 3 A.a₃).mp ha
  · have he := congrArg WeierstrassCurve.a₄ hres
    have ha := padic_dvd_of_residue_eq 6 4 (by decide)
      ((A.baseChange ℤ_[p]).a₄) V.a₄ he h₄
    exact (PadicInt.pow_p_dvd_int_iff 4 A.a₄).mp ha
  · have he := congrArg WeierstrassCurve.a₆ hres
    have ha := padic_dvd_of_residue_eq 6 6 (by decide)
      ((A.baseChange ℤ_[p]).a₆) V.a₆ he h₆
    exact (PadicInt.pow_p_dvd_int_iff 6 A.a₆).mp ha

open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries

theorem integer_scale_model (p : ℕ) (hp : p ≠ 0) (A : WeierstrassCurve ℤ)
    (h₁ : (p : ℤ) ∣ A.a₁) (h₂ : (p : ℤ) ^ 2 ∣ A.a₂)
    (h₃ : (p : ℤ) ^ 3 ∣ A.a₃) (h₄ : (p : ℤ) ^ 4 ∣ A.a₄)
    (h₆ : (p : ℤ) ^ 6 ∣ A.a₆) :
    ∃ V : WeierstrassCurve ℤ,
      let S : VariableChange ℚ := ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp), 0, 0, 0⟩
      S • A.baseChange ℚ = V.baseChange ℚ ∧ (p : ℤ) ^ 12 * V.Δ = A.Δ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  obtain ⟨d, hd⟩ := h₄
  obtain ⟨e, he⟩ := h₆
  let V : WeierstrassCurve ℤ := ⟨a, b, c, d, e⟩
  let S : VariableChange ℚ := ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp), 0, 0, 0⟩
  have hmodel : S • A.baseChange ℚ = V.baseChange ℚ := by
    ext <;> simp [S, V, variableChange_def, baseChange, map, ha, hb, hc, hd, he, hp]
  refine ⟨V, hmodel, ?_⟩
  have h := congrArg WeierstrassCurve.Δ hmodel
  rw [variableChange_Δ] at h
  simp only [S, Units.val_mk0, Units.val_inv_eq_inv_val, baseChange, map_Δ] at h
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  apply Int.cast_injective (α := ℚ)
  push_cast
  field_simp at h
  exact h.symm

theorem globallyMinimal_no_contracted_integer_chart {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (r s t : ℤ) :
    let A := (⟨1, r, s, t⟩ : VariableChange ℤ) • W
    ¬ ((p : ℤ) ∣ A.a₁ ∧ (p : ℤ) ^ 2 ∣ A.a₂ ∧
      (p : ℤ) ^ 3 ∣ A.a₃ ∧ (p : ℤ) ^ 4 ∣ A.a₄ ∧ (p : ℤ) ^ 6 ∣ A.a₆) := by
  let D : VariableChange ℤ := ⟨1, r, s, t⟩
  let A := D • W
  change ¬ ((p : ℤ) ∣ A.a₁ ∧ (p : ℤ) ^ 2 ∣ A.a₂ ∧
    (p : ℤ) ^ 3 ∣ A.a₃ ∧ (p : ℤ) ^ 4 ∣ A.a₄ ∧ (p : ℤ) ^ 6 ∣ A.a₆)
  rintro ⟨h₁, h₂, h₃, h₄, h₆⟩
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let S : VariableChange ℚ := ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp), 0, 0, 0⟩
  obtain ⟨V, hmodel, hdisc⟩ := integer_scale_model p hp A h₁ h₂ h₃ h₄ h₆
  have hA : A.Δ = W.Δ := by simp [A, D, variableChange_Δ]
  rw [hA] at hdisc
  have hmin : |W.Δ| ≤ |V.Δ| := hW (S * D.map (Int.castRingHom ℚ)) V (by
    rw [mul_smul]
    change V.baseChange ℚ = S • (D.map (Int.castRingHom ℚ) • W.map (Int.castRingHom ℚ))
    rw [map_variableChange]
    exact hmodel.symm)
  have hv : V.Δ ≠ 0 := by
    intro hv
    apply hΔ
    rw [← hdisc, hv, mul_zero]
  have hp1 : (1 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp12 : (1 : ℤ) < (p : ℤ) ^ 12 := one_lt_pow₀ hp1 (by decide)
  have hdabs : |W.Δ| = (p : ℤ) ^ 12 * |V.Δ| := by
    rw [← hdisc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ) ^ 12)]
  have hpos := abs_pos.mpr hv
  rw [hdabs] at hmin
  nlinarith

theorem globallyMinimal_scale_norm_ge_one {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (hC : C • (W.baseChange ℤ_[p]).baseChange ℚ_[p] = V.baseChange ℚ_[p]) :
    1 ≤ ‖(C.u : ℚ_[p])‖ := by
  by_contra h
  have hu : ‖(C.u : ℚ_[p])‖ < 1 := lt_of_not_ge h
  obtain ⟨r, s, t, hord⟩ := integral_contracted_chart (W.baseChange ℤ_[p]) V C hC hu
  obtain ⟨r₀, s₀, t₀, hint⟩ := integer_approx_chart W r s t hord
  exact globallyMinimal_no_contracted_integer_chart W hΔ hW r₀ s₀ t₀ hint

theorem globallyMinimal_scale_valuation_nonpos {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (hC : C • (W.baseChange ℤ_[p]).baseChange ℚ_[p] = V.baseChange ℚ_[p]) :
    (C.u : ℚ_[p]).valuation ≤ 0 := by
  have h := globallyMinimal_scale_norm_ge_one W hΔ hW V C hC
  rw [Padic.norm_eq_zpow_neg_valuation (Units.ne_zero C.u)] at h
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [one_le_zpow_iff_right₀ hp] at h
  omega

theorem integer_padic_baseChange_paths {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) :
    (W.baseChange ℤ_[p]).baseChange ℚ_[p] =
      (W.baseChange ℚ).baseChange ℚ_[p] := by
  ext <;> simp [baseChange, map]

theorem globallyMinimal_model_divisibility {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (hC : C • (W.baseChange ℤ_[p]).baseChange ℚ_[p] = V.baseChange ℚ_[p])
    (n : ℕ) :
    ((p : ℤ_[p]) ^ n ∣ (W.baseChange ℤ_[p]).Δ → (p : ℤ_[p]) ^ n ∣ V.Δ) ∧
    ((p : ℤ_[p]) ^ n ∣ (W.baseChange ℤ_[p]).c₄ → (p : ℤ_[p]) ^ n ∣ V.c₄) := by
  have hnorm := globallyMinimal_scale_norm_ge_one W hΔ hW V C hC
  have hinv : ‖((C.u : ℚ_[p])⁻¹)‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hnorm
  let v : ℤ_[p] := ⟨(C.u : ℚ_[p])⁻¹, hinv⟩
  have hd : V.Δ = v ^ 12 * (W.baseChange ℤ_[p]).Δ := by
    apply PadicInt.ext
    have he := congrArg WeierstrassCurve.Δ hC
    rw [variableChange_Δ] at he
    simp only [baseChange, map_Δ, PadicInt.algebraMap_apply,
      Units.val_inv_eq_inv_val] at he
    change (V.Δ : ℚ_[p]) = ((C.u : ℚ_[p])⁻¹) ^ 12 * ((W.baseChange ℤ_[p]).Δ : ℚ_[p])
    simpa only [baseChange, map_Δ] using he.symm
  have hc : V.c₄ = v ^ 4 * (W.baseChange ℤ_[p]).c₄ := by
    apply PadicInt.ext
    have he := congrArg WeierstrassCurve.c₄ hC
    rw [variableChange_c₄] at he
    simp only [baseChange, map_c₄, PadicInt.algebraMap_apply,
      Units.val_inv_eq_inv_val] at he
    change (V.c₄ : ℚ_[p]) = ((C.u : ℚ_[p])⁻¹) ^ 4 * ((W.baseChange ℤ_[p]).c₄ : ℚ_[p])
    simpa only [baseChange, map_c₄] using he.symm
  constructor
  · intro h
    rw [hd]
    exact h.mul_left _
  · intro h
    rw [hc]
    exact h.mul_left _

theorem globallyMinimal_forbidden_scaledShort {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ¬ ((48 * (p : ℤ_[p]) ^ 4) ∣ (W.baseChange ℤ_[p]).c₄ ∧
      (864 * (p : ℤ_[p]) ^ 6) ∣ (W.baseChange ℤ_[p]).c₆) := by
  rintro ⟨h4, h6⟩
  obtain ⟨V, C, hu, hC⟩ := scaledShort (W.baseChange ℤ_[p]) h4 h6
  have h := globallyMinimal_scale_norm_ge_one W hΔ hW V C hC
  rw [hu, Padic.norm_p] at h
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (not_le_of_gt ((inv_lt_one₀ (by positivity)).mpr hp)) h

theorem padic_prime_isUnit {p l : ℕ} [Fact p.Prime]
    (hl : l.Prime) (hpl : p ≠ l) : IsUnit (l : ℤ_[p]) := by
  by_contra hn
  have hd : (p : ℤ_[p]) ∣ (l : ℤ_[p]) :=
    (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
  have hz : (p : ℤ) ∣ (l : ℤ) := by
    have h := (PadicInt.pow_p_dvd_int_iff 1 (l : ℤ)).mp (by simpa using hd)
    simpa using h
  have hn : p ∣ l := by exact_mod_cast hz
  rcases (Nat.dvd_prime hl).mp hn with hp | hp
  · exact (Fact.out : p.Prime).ne_one hp
  · exact hpl hp

theorem globallyMinimal_cap_two (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ¬ ((2 : ℤ_[2]) ^ 8 ∣ (W.baseChange ℤ_[2]).c₄ ∧
      (2 : ℤ_[2]) ^ 11 ∣ (W.baseChange ℤ_[2]).c₆) := by
  have hu : IsUnit (3 : ℤ_[2]) := padic_prime_isUnit (p := 2) Nat.prime_three (by decide)
  rintro ⟨h4, h6⟩
  apply globallyMinimal_forbidden_scaledShort (p := 2) W hΔ hW
  constructor
  · have hd : (48 * (2 : ℤ_[2]) ^ 4) ∣ (2 : ℤ_[2]) ^ 8 := by
      rw [show 48 * (2 : ℤ_[2]) ^ 4 = 3 * (2 : ℤ_[2]) ^ 8 by norm_num]
      exact hu.mul_left_dvd.mpr dvd_rfl
    exact hd.trans h4
  · have hd : (864 * (2 : ℤ_[2]) ^ 6) ∣ (2 : ℤ_[2]) ^ 11 := by
      rw [show 864 * (2 : ℤ_[2]) ^ 6 = 3 ^ 3 * (2 : ℤ_[2]) ^ 11 by norm_num]
      exact (hu.pow 3).mul_left_dvd.mpr dvd_rfl
    exact hd.trans h6

theorem globallyMinimal_cap_three (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ¬ ((3 : ℤ_[3]) ^ 5 ∣ (W.baseChange ℤ_[3]).c₄ ∧
      (3 : ℤ_[3]) ^ 9 ∣ (W.baseChange ℤ_[3]).c₆) := by
  have hu : IsUnit (2 : ℤ_[3]) := padic_prime_isUnit (p := 3) Nat.prime_two (by decide)
  rintro ⟨h4, h6⟩
  apply globallyMinimal_forbidden_scaledShort (p := 3) W hΔ hW
  constructor
  · have hd : (48 * (3 : ℤ_[3]) ^ 4) ∣ (3 : ℤ_[3]) ^ 5 := by
      rw [show 48 * (3 : ℤ_[3]) ^ 4 = 2 ^ 4 * (3 : ℤ_[3]) ^ 5 by norm_num]
      exact (hu.pow 4).mul_left_dvd.mpr dvd_rfl
    exact hd.trans h4
  · have hd : (864 * (3 : ℤ_[3]) ^ 6) ∣ (3 : ℤ_[3]) ^ 9 := by
      rw [show 864 * (3 : ℤ_[3]) ^ 6 = 2 ^ 5 * (3 : ℤ_[3]) ^ 9 by norm_num]
      exact (hu.pow 5).mul_left_dvd.mpr dvd_rfl
    exact hd.trans h6

theorem globallyMinimal_cap_tame {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ¬ ((p : ℤ_[p]) ^ 4 ∣ (W.baseChange ℤ_[p]).c₄ ∧
      (p : ℤ_[p]) ^ 6 ∣ (W.baseChange ℤ_[p]).c₆) := by
  have hu2 : IsUnit (2 : ℤ_[p]) := padic_prime_isUnit (p := p) Nat.prime_two
    (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 5) hp))
  have hu3 : IsUnit (3 : ℤ_[p]) := padic_prime_isUnit (p := p) Nat.prime_three
    (ne_of_gt (lt_of_lt_of_le (by decide : 3 < 5) hp))
  have hu48 : IsUnit (48 : ℤ_[p]) := by
    convert (hu2.pow 4).mul hu3 using 1
    norm_num
  have hu864 : IsUnit (864 : ℤ_[p]) := by
    convert (hu2.pow 5).mul (hu3.pow 3) using 1
    norm_num
  rintro ⟨h4, h6⟩
  exact globallyMinimal_forbidden_scaledShort (p := p) W hΔ hW
    ⟨hu48.mul_left_dvd.mpr h4, hu864.mul_left_dvd.mpr h6⟩

end W1009

namespace W1009
open WeierstrassCurve SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem globallyMinimal_bad_excludes_I0 {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (hp : p ∣ W.Δ.natAbs) (V : WeierstrassCurve ℤ_[p])
    (hm : IsModelOf V ((W.baseChange ℚ).baseChange ℚ_[p])) :
    ¬ IsTateForm V (.typeI 0) := by
  obtain ⟨C, hC⟩ := hm
  rw [padic_baseChange_paths] at hC
  have hd : (p : ℤ_[p]) ^ 1 ∣ (W.baseChange ℤ_[p]).Δ := by
    simp only [baseChange, map_Δ]
    change (p : ℤ_[p]) ^ 1 ∣ (W.Δ : ℤ_[p])
    apply (PadicInt.pow_p_dvd_int_iff 1 W.Δ).mpr
    simpa only [pow_one] using (Int.natCast_dvd.mpr hp : (p : ℤ) ∣ W.Δ)
  have hv := (globallyMinimal_model_divisibility W hΔ hW V C hC 1).1 hd
  intro ht
  exact ht.2.1 hv

theorem globallyMinimal_additive_excludes_I {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (hp : p ∣ W.Δ.natAbs) (hc : p ∣ W.c₄.natAbs)
    (V : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (hm : IsModelOf V ((W.baseChange ℚ).baseChange ℚ_[p])) :
    ¬ IsTateForm V (.typeI n) := by
  intro ht
  rcases ht.2.2 with hn | hn
  · subst n
    exact globallyMinimal_bad_excludes_I0 W hΔ hW hp V hm ht
  · obtain ⟨C, hC⟩ := hm
    rw [padic_baseChange_paths] at hC
    have hd : (p : ℤ_[p]) ^ 1 ∣ (W.baseChange ℤ_[p]).c₄ := by
      simp only [baseChange, map_c₄]
      change (p : ℤ_[p]) ^ 1 ∣ (W.c₄ : ℤ_[p])
      apply (PadicInt.pow_p_dvd_int_iff 1 W.c₄).mpr
      simpa only [pow_one] using (Int.natCast_dvd.mpr hc : (p : ℤ) ∣ W.c₄)
    have hv := (globallyMinimal_model_divisibility W hΔ hW V C hC 1).2 hd
    exact hn (by simpa only [pow_one] using hv)

theorem localExponent_bad_lower (hogg : OggGoal)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (p : Nat.Primes) (hp : p.val ∣ W.Δ.natAbs) : 1 ≤ localExponent W p := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hd : (W.baseChange ℤ_[p.val]).Δ ≠ 0 := by
    simpa [baseChange] using (Int.cast_ne_zero.mpr hΔ : (W.Δ : ℤ_[p.val]) ≠ 0)
  have he : ((W.baseChange ℚ).baseChange ℚ_[p.val]).Δ ≠ 0 := by
    simpa [baseChange] using (Int.cast_ne_zero.mpr hΔ : (W.Δ : ℚ_[p.val]) ≠ 0)
  have hne : (oggValues ((W.baseChange ℚ).baseChange ℚ_[p.val])).Nonempty := by
    rw [padic_baseChange_paths]
    exact hogg p.val (W.baseChange ℤ_[p.val]) hd
  apply conductorExponent_lower _ hne 1
  exact oggValues_bad_lower _ he (globallyMinimal_bad_excludes_I0 W hΔ hW hp)

theorem localExponent_additive_lower (hogg : OggGoal)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (p : Nat.Primes) (hp : p.val ∣ W.Δ.natAbs) (hc : p.val ∣ W.c₄.natAbs) :
    2 ≤ localExponent W p := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hd : (W.baseChange ℤ_[p.val]).Δ ≠ 0 := by
    simpa [baseChange] using (Int.cast_ne_zero.mpr hΔ : (W.Δ : ℤ_[p.val]) ≠ 0)
  have he : ((W.baseChange ℚ).baseChange ℚ_[p.val]).Δ ≠ 0 := by
    simpa [baseChange] using (Int.cast_ne_zero.mpr hΔ : (W.Δ : ℚ_[p.val]) ≠ 0)
  have hne : (oggValues ((W.baseChange ℚ).baseChange ℚ_[p.val])).Nonempty := by
    rw [padic_baseChange_paths]
    exact hogg p.val (W.baseChange ℤ_[p.val]) hd
  apply conductorExponent_lower _ hne 2
  exact oggValues_additive_lower _ he (globallyMinimal_additive_excludes_I W hΔ hW hp hc)

end W1009

namespace W1009
open WeierstrassCurve SzpiroConjectureSharp.Corollaries

theorem padic_pow_dvd_of_natAbs {p : ℕ} [Fact p.Prime]
    (z : ℤ) (n : ℕ) (h : p ^ n ∣ z.natAbs) : (p : ℤ_[p]) ^ n ∣ (z : ℤ_[p]) := by
  apply (PadicInt.pow_p_dvd_int_iff n z).mpr
  have hi : ((p ^ n : ℕ) : ℤ) ∣ z := Int.natCast_dvd.mpr h
  simpa only [Nat.cast_pow] using hi

theorem padic_pow_dvd_of_le_factorization {p : ℕ} [Fact p.Prime]
    (z : ℤ) (n : ℕ) (h : n ≤ z.natAbs.factorization p) :
    (p : ℤ_[p]) ^ n ∣ (z : ℤ_[p]) := by
  by_cases hz : z = 0
  · simp [hz]
  exact padic_pow_dvd_of_natAbs z n
    (((Fact.out : p.Prime).pow_dvd_iff_le_factorization
      (Int.natAbs_ne_zero.mpr hz)).mpr h)

theorem invariant_factorization_cap (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (p : ℕ) (hp : p.Prime) :
    min (3 * W.c₄.natAbs.factorization p) (2 * W.c₆.natAbs.factorization p) ≤
      if p = 2 then 21 else if p = 3 then 16 else 10 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    simp only [ite_true]
    by_contra h
    apply globallyMinimal_cap_two W hΔ hW
    constructor
    · simpa [baseChange] using padic_pow_dvd_of_le_factorization (p := 2) W.c₄ 8 (by omega)
    · simpa [baseChange] using padic_pow_dvd_of_le_factorization (p := 2) W.c₆ 11 (by omega)
  by_cases hp3 : p = 3
  · subst p
    simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true]
    by_contra h
    apply globallyMinimal_cap_three W hΔ hW
    constructor
    · simpa [baseChange] using padic_pow_dvd_of_le_factorization (p := 3) W.c₄ 5 (by omega)
    · simpa [baseChange] using padic_pow_dvd_of_le_factorization (p := 3) W.c₆ 9 (by omega)
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  simp only [hp2, hp3, ite_false]
  by_contra h
  apply globallyMinimal_cap_tame hp5 W hΔ hW
  constructor
  · simpa [baseChange] using padic_pow_dvd_of_le_factorization (p := p) W.c₄ 4 (by omega)
  · simpa [baseChange] using padic_pow_dvd_of_le_factorization (p := p) W.c₆ 6 (by omega)

end W1009

namespace W1009
open AbcInequalityRationals.AbcStatement

theorem naturalRadical_pos (m : ℕ) : 0 < naturalRadical m := by
  exact Finset.prod_pos (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)

theorem naturalRadical_dvd (m : ℕ) : naturalRadical m ∣ m := Nat.prod_primeFactors_dvd m

theorem naturalRadical_factorization (m p : ℕ) :
    (naturalRadical m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  classical
  rw [naturalRadical, Nat.factorization_prod_apply
    (fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  calc
    _ = ∑ q ∈ m.primeFactors, if q = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
    _ = _ := by simp

theorem naturalRadical_factorization_le_one (m p : ℕ) :
    (naturalRadical m).factorization p ≤ 1 := by
  rw [naturalRadical_factorization]
  split_ifs <;> omega

theorem factorization_36 (p : ℕ) :
    Nat.factorization 36 p = (if p = 2 then 2 else 0) + (if p = 3 then 2 else 0) := by
  rw [show (36:ℕ) = 2^2*3^2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]

theorem factorization_1728 (p : ℕ) :
    Nat.factorization 1728 p = (if p = 2 then 6 else 0) + (if p = 3 then 3 else 0) := by
  rw [show (1728:ℕ) = 2^6*3^3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]

theorem weightedRadical_of_prime_caps (x y D N : ℕ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hD : D ≠ 0) (hN : N ≠ 0)
    (hg : Nat.gcd (x^3) (y^2) ∣ 1728*D)
    (hbad : ∀ p, p.Prime → p ∣ D → 1 ≤ N.factorization p)
    (hadd : ∀ p, p.Prime → p ∣ D → p ∣ x → 2 ≤ N.factorization p)
    (hcaps : ∀ p, p.Prime → min (3*x.factorization p) (2*y.factorization p) ≤
      if p=2 then 21 else if p=3 then 16 else 10) :
    Nat.gcd (x^3) (y^2) * naturalRadical (x^3*y^2*(1728*D)) ∣ 36*x*y*N := by
  have h36 : (36 : ℕ) ≠ 0 := by decide
  have h1728 : (1728 : ℕ) ≠ 0 := by decide
  have hx3 : x^3 ≠ 0 := pow_ne_zero _ hx
  have hy2 : y^2 ≠ 0 := pow_ne_zero _ hy
  have hg0 : Nat.gcd (x^3) (y^2) ≠ 0 := Nat.gcd_ne_zero_left hx3
  have hz0 : 1728*D ≠ 0 := mul_ne_zero h1728 hD
  have hxyz : x^3*y^2*(1728*D) ≠ 0 := mul_ne_zero (mul_ne_zero hx3 hy2) hz0
  have hr0 : naturalRadical (x^3*y^2*(1728*D)) ≠ 0 := (naturalRadical_pos _).ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hg0 hr0)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h36 hx) hy) hN)).mp
  intro p
  by_cases hp : p.Prime
  · let a := x.factorization p
    let b := y.factorization p
    let e := min (3*a) (2*b)
    let r := (naturalRadical (x^3*y^2*(1728*D))).factorization p
    let f := N.factorization p
    let s := Nat.factorization 36 p
    let t := Nat.factorization 1728 p
    have hge : (Nat.gcd (x^3) (y^2)).factorization p = e := by
      simp [Nat.factorization_gcd hx3 hy2, Nat.factorization_pow, e, a, b]
    have hleft : (Nat.gcd (x^3) (y^2) * naturalRadical (x^3*y^2*(1728*D))).factorization p = e+r := by
      simp only [Nat.factorization_mul hg0 hr0, Finsupp.add_apply, hge, r]
    have hright : (36*x*y*N).factorization p = a+b+s+f := by
      simp only [Nat.factorization_mul (mul_ne_zero (mul_ne_zero h36 hx) hy) hN,
        Nat.factorization_mul (mul_ne_zero h36 hx) hy,
        Nat.factorization_mul h36 hx, Finsupp.add_apply]
      dsimp [a,b,s,f]
      omega
    rw [hleft,hright]
    have hr : r ≤ 1 := naturalRadical_factorization_le_one _ _
    have hs : s = (if p=2 then 2 else 0) + (if p=3 then 2 else 0) := factorization_36 p
    have ht : t = (if p=2 then 6 else 0) + (if p=3 then 3 else 0) := factorization_1728 p
    have hcap := hcaps p hp
    change e ≤ _ at hcap
    by_cases hpd : p ∣ D
    · have hf1 : 1 ≤ f := hbad p hp hpd
      by_cases hpx : p ∣ x
      · have hf2 : 2 ≤ f := hadd p hp hpd hpx
        by_cases hp2 : p=2
        · have he21 : e ≤ 21 := by simpa [hp2] using hcap
          have hbudget := (primeBudgets a b r hr).2.1 he21
          norm_num [hp2] at hs
          omega
        · by_cases hp3 : p=3
          · have he16 : e ≤ 16 := by simpa [hp2,hp3] using hcap
            have hbudget := (primeBudgets a b r hr).2.2.1 he16
            norm_num [hp3] at hs
            omega
          · have he10 : e ≤ 10 := by simpa [hp2,hp3] using hcap
            have hbudget := (primeBudgets a b r hr).1 he10
            simp only [hp2,hp3,ite_false,add_zero] at hs
            omega
      · have ha : a=0 := Nat.factorization_eq_zero_of_not_dvd hpx
        have he : e=0 := by simp [e,ha]
        omega
    · have hd0 : D.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
      have het : e ≤ t := by
        have hle := (Nat.factorization_le_iff_dvd hg0 hz0).mpr hg p
        rw [hge,Nat.factorization_mul h1728 hD,Finsupp.add_apply,hd0,add_zero] at hle
        exact hle
      by_cases hp2 : p=2
      · have he6 : e≤6 := by simp [hp2] at ht; omega
        have hbudget := (primeBudgets a b r hr).2.2.2 he6
        simp [hp2] at hs
        omega
      · by_cases hp3 : p=3
        · have he6 : e≤6 := by simp [hp3] at ht; omega
          have hbudget := (primeBudgets a b r hr).2.2.2 he6
          simp [hp3] at hs
          omega
        · have ht0 : t=0 := by simp [hp2,hp3] at ht; exact ht
          have he0 : e=0 := by omega
          by_cases hab : a+b=0
          · have ha : a=0 := by omega
            have hb : b=0 := by omega
            have hrle := (Nat.factorization_le_iff_dvd hr0 hxyz).mpr (naturalRadical_dvd _) p
            have hprod : (x^3*y^2*(1728*D)).factorization p = 0 := by
              simp only [Nat.factorization_mul (mul_ne_zero hx3 hy2) hz0,
                Nat.factorization_mul hx3 hy2, Nat.factorization_mul h1728 hD,
                Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
              change 3*a+2*b+(t+D.factorization p)=0
              omega
            change r ≤ _ at hrle
            rw [hprod] at hrle
            omega
          · omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end W1009

namespace W1009
open WeierstrassCurve SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem c4_zero_natAbs_relation (W : WeierstrassCurve ℤ) (h4 : W.c₄ = 0) :
    W.c₆.natAbs ^ 2 = 1728 * W.Δ.natAbs := by
  have h := congrArg Int.natAbs W.c_relation
  simpa [h4, Int.natAbs_mul] using h.symm

theorem c6_zero_natAbs_relation (W : WeierstrassCurve ℤ) (h6 : W.c₆ = 0) :
    W.c₄.natAbs ^ 3 = 1728 * W.Δ.natAbs := by
  have h := congrArg Int.natAbs W.c_relation
  simpa [h6, Int.natAbs_mul] using h.symm

theorem c4_zero_factorization_cap (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (h4 : W.c₄ = 0)
    (p : ℕ) (hp : p.Prime) :
    W.c₆.natAbs.factorization p ≤ if p = 2 then 10 else if p = 3 then 8 else 5 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    simp only [ite_true]
    by_contra h
    apply globallyMinimal_cap_two W hΔ hW
    refine ⟨?_, ?_⟩
    · simp [baseChange, h4]
    · simpa [baseChange] using
        padic_pow_dvd_of_le_factorization (p := 2) W.c₆ 11 (by omega)
  by_cases hp3 : p = 3
  · subst p
    simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true]
    by_contra h
    apply globallyMinimal_cap_three W hΔ hW
    refine ⟨?_, ?_⟩
    · simp [baseChange, h4]
    · simpa [baseChange] using
        padic_pow_dvd_of_le_factorization (p := 3) W.c₆ 9 (by omega)
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  simp only [hp2, hp3, ite_false]
  by_contra h
  apply globallyMinimal_cap_tame hp5 W hΔ hW
  refine ⟨?_, ?_⟩
  · simp [baseChange, h4]
  · simpa [baseChange] using
      padic_pow_dvd_of_le_factorization (p := p) W.c₆ 6 (by omega)

theorem c6_zero_factorization_cap (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (h6 : W.c₆ = 0)
    (p : ℕ) (hp : p.Prime) :
    W.c₄.natAbs.factorization p ≤ if p = 2 then 7 else if p = 3 then 4 else 3 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    simp only [ite_true]
    by_contra h
    apply globallyMinimal_cap_two W hΔ hW
    refine ⟨?_, ?_⟩
    · simpa [baseChange] using
        padic_pow_dvd_of_le_factorization (p := 2) W.c₄ 8 (by omega)
    · simp [baseChange, h6]
  by_cases hp3 : p = 3
  · subst p
    simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true]
    by_contra h
    apply globallyMinimal_cap_three W hΔ hW
    refine ⟨?_, ?_⟩
    · simpa [baseChange] using
        padic_pow_dvd_of_le_factorization (p := 3) W.c₄ 5 (by omega)
    · simp [baseChange, h6]
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  simp only [hp2, hp3, ite_false]
  by_contra h
  apply globallyMinimal_cap_tame hp5 W hΔ hW
  refine ⟨?_, ?_⟩
  · simpa [baseChange] using
      padic_pow_dvd_of_le_factorization (p := p) W.c₄ 4 (by omega)
  · simp [baseChange, h6]

theorem divides_wild_constant_mul_fifth (M N : ℕ) (hM : M ≠ 0) (hN : N ≠ 0)
    (h2 : M.factorization 2 ≤ 21) (h3 : M.factorization 3 ≤ 16)
    (ht : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 →
      M.factorization p ≤ 5 * N.factorization p) : M ∣ 2 ^ 21 * 3 ^ 16 * N ^ 5 := by
  apply (Nat.factorization_le_iff_dvd hM (mul_ne_zero (by norm_num) (pow_ne_zero _ hN))).mp
  intro p
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero _ hN),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, eq_comm]
  by_cases hp2 : p = 2
  · subst p
    simp only [ite_true, show (2 : ℕ) ≠ 3 by decide, ite_false, add_zero]
    omega
  by_cases hp3 : p = 3
  · subst p
    simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true, zero_add]
    omega
  simp only [hp2, hp3, ite_false, zero_add]
  by_cases hp : p.Prime
  · exact ht p hp hp2 hp3
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem c4_zero_weighted_bound (hogg : OggGoal) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (h4 : W.c₄ = 0) :
    W.c₆.natAbs ^ 2 ∣ 2 ^ 21 * 3 ^ 16 * (conductor (W.baseChange ℚ)) ^ 5 := by
  have hrel := c4_zero_natAbs_relation W h4
  have hD : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hq : W.c₆.natAbs ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hrel
    exact (mul_ne_zero (by decide : (1728 : ℕ) ≠ 0) hD) hrel.symm
  apply divides_wild_constant_mul_fifth _ _ (pow_ne_zero _ hq) (conductor_pos W hΔ).ne'
  · have hc := c4_zero_factorization_cap W hΔ hW h4 2 Nat.prime_two
    simp only [ite_true] at hc
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  · have hc := c4_zero_factorization_cap W hΔ hW h4 3 Nat.prime_three
    simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true] at hc
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  · intro p hp hp2 hp3
    have hfac := congrArg (fun n : ℕ => n.factorization p) hrel
    rw [Nat.factorization_pow, Nat.factorization_mul (by decide) hD] at hfac
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at hfac
    rw [factorization_1728] at hfac
    simp only [hp2, hp3, ite_false, zero_add] at hfac
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hzero : W.c₆.natAbs.factorization p = 0
    · simp [hzero]
    have hbad : p ∣ W.Δ.natAbs := by
      have hd : p ^ 1 ∣ W.Δ.natAbs := (hp.pow_dvd_iff_le_factorization hD).mpr (by omega)
      simpa only [pow_one] using hd
    have hc4 : p ∣ W.c₄.natAbs := by simp [h4]
    have hf := localExponent_additive_lower hogg W hΔ hW ⟨p, hp⟩ hbad hc4
    rw [← conductor_factorization W hΔ ⟨p, hp⟩] at hf
    change 2 ≤ (conductor (W.baseChange ℚ)).factorization p at hf
    have hc := c4_zero_factorization_cap W hΔ hW h4 p hp
    simp only [hp2, hp3, ite_false] at hc
    omega

theorem c6_zero_weighted_bound (hogg : OggGoal) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (h6 : W.c₆ = 0) :
    W.c₄.natAbs ^ 3 ∣ 2 ^ 21 * 3 ^ 16 * (conductor (W.baseChange ℚ)) ^ 5 := by
  have hrel := c6_zero_natAbs_relation W h6
  have hD : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hq : W.c₄.natAbs ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 3 ≠ 0)] at hrel
    exact (mul_ne_zero (by decide : (1728 : ℕ) ≠ 0) hD) hrel.symm
  apply divides_wild_constant_mul_fifth _ _ (pow_ne_zero _ hq) (conductor_pos W hΔ).ne'
  · have hc := c6_zero_factorization_cap W hΔ hW h6 2 Nat.prime_two
    simp only [ite_true] at hc
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  · have hc := c6_zero_factorization_cap W hΔ hW h6 3 Nat.prime_three
    simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true] at hc
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  · intro p hp hp2 hp3
    have hfac := congrArg (fun n : ℕ => n.factorization p) hrel
    rw [Nat.factorization_pow, Nat.factorization_mul (by decide) hD] at hfac
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at hfac
    rw [factorization_1728] at hfac
    simp only [hp2, hp3, ite_false, zero_add] at hfac
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hzero : W.c₄.natAbs.factorization p = 0
    · simp [hzero]
    have hbad : p ∣ W.Δ.natAbs := by
      have hd : p ^ 1 ∣ W.Δ.natAbs := (hp.pow_dvd_iff_le_factorization hD).mpr (by omega)
      simpa only [pow_one] using hd
    have hc4 : p ∣ W.c₄.natAbs := by
      have hd : p ^ 1 ∣ W.c₄.natAbs := (hp.pow_dvd_iff_le_factorization hq).mpr (by omega)
      simpa only [pow_one] using hd
    have hf := localExponent_additive_lower hogg W hΔ hW ⟨p, hp⟩ hbad hc4
    rw [← conductor_factorization W hΔ ⟨p, hp⟩] at hf
    change 2 ≤ (conductor (W.baseChange ℚ)).factorization p at hf
    have hc := c6_zero_factorization_cap W hΔ hW h6 p hp
    simp only [hp2, hp3, ite_false] at hc
    omega

theorem zero_invariant_weighted_bound (hogg : OggGoal) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (hz : W.c₄ = 0 ∨ W.c₆ = 0) :
    max (max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)) (1728 * W.Δ.natAbs) ∣
      2 ^ 21 * 3 ^ 16 * (conductor (W.baseChange ℚ)) ^ 5 := by
  rcases hz with h4 | h6
  · have hrel := c4_zero_natAbs_relation W h4
    simpa [h4, ← hrel] using c4_zero_weighted_bound hogg W hΔ hW h4
  · have hrel := c6_zero_natAbs_relation W h6
    simpa [h6, ← hrel] using c6_zero_weighted_bound hogg W hΔ hW h6

end W1009

namespace W1009
open MeasureTheory SzpiroConjectureSharp.Corollaries

theorem twoCubic_translate (W : WeierstrassCurve ℂ) (x : ℂ) :
    twoCubic W x = 4 * (x + W.b₂ / 12) ^ 3 -
      W.c₄ * (x + W.b₂ / 12) / 12 - W.c₆ / 216 := by
  simp only [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem twoCubic_ae_ne_zero (W : WeierstrassCurve ℂ) :
    ∀ᵐ x : ℂ, twoCubic W x ≠ 0 := by
  let P := W.twoTorsionPolynomial.toPoly
  have hP : P ≠ 0 := by
    intro hz
    have h := congrArg (fun q : Polynomial ℂ => q.coeff 3) hz
    norm_num [P, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly] at h
  have hf := Polynomial.finite_setOfPred_isRoot hP
  rw [ae_iff]
  simpa only [not_not, Polynomial.IsRoot,
    WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, twoCubic, P] using hf.measure_zero volume

theorem twoCubic_norm_on_disk (W : WeierstrassCurve ℂ) (B : ℝ)
    (hB : 0 ≤ B) (h4 : ‖W.c₄‖ ≤ B ^ 4) (h6 : ‖W.c₆‖ ≤ B ^ 6)
    (x : ℂ) (hx : ‖x + W.b₂ / 12‖ ≤ B ^ 2) :
    ‖twoCubic W x‖ ≤ 5 * B ^ 6 := by
  let z := x + W.b₂ / 12
  have hz : ‖z‖ ≤ B ^ 2 := hx
  have hz3 : ‖z‖ ^ 3 ≤ B ^ 6 := by
    convert pow_le_pow_left₀ (norm_nonneg z) hz 3 using 1
    ring
  have hz4 : ‖W.c₄‖ * ‖z‖ ≤ B ^ 6 := by
    calc
      _ ≤ B ^ 4 * B ^ 2 := mul_le_mul h4 hz (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [twoCubic_translate]
  change ‖4 * z ^ 3 - W.c₄ * z / 12 - W.c₆ / 216‖ ≤ _
  calc
    _ ≤ ‖4 * z ^ 3 - W.c₄ * z / 12‖ + ‖W.c₆ / 216‖ := norm_sub_le _ _
    _ ≤ (‖4 * z ^ 3‖ + ‖W.c₄ * z / 12‖) + ‖W.c₆ / 216‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ = 4 * ‖z‖ ^ 3 + ‖W.c₄‖ * ‖z‖ / 12 + ‖W.c₆‖ / 216 := by
      norm_num [norm_mul, norm_div, norm_pow]
    _ ≤ 5 * B ^ 6 := by nlinarith [pow_nonneg hB 6]

theorem curveArea_lower_bound (W : WeierstrassCurve ℂ) (B : ℝ)
    (hB : 0 < B) (h4 : ‖W.c₄‖ ≤ B ^ 4) (h6 : ‖W.c₆‖ ≤ B ^ 6)
    (hi : Integrable (fun x : ℂ => ‖twoCubic W x‖⁻¹)) :
    (B ^ 2)⁻¹ ≤ curveArea W := by
  let center : ℂ := -(W.b₂ / 12)
  let disk : Set ℂ := Metric.closedBall center (B ^ 2)
  have hnn : ∀ᵐ x : ℂ, 0 ≤ ‖twoCubic W x‖⁻¹ :=
    Filter.Eventually.of_forall (fun _ => inv_nonneg.mpr (norm_nonneg _))
  have hdisk : MeasurableSet disk := measurableSet_closedBall
  have hf : (fun _ : ℂ => (5 * B ^ 6)⁻¹) ≤ᵐ[volume.restrict disk]
      (fun x : ℂ => ‖twoCubic W x‖⁻¹) := by
    filter_upwards [ae_restrict_of_ae (twoCubic_ae_ne_zero W),
      ae_restrict_mem hdisk] with x hx hxd
    have hx' : ‖x + W.b₂ / 12‖ ≤ B ^ 2 := by
      simpa [disk, center, Metric.mem_closedBall, dist_eq_norm] using hxd
    exact inv_anti₀ (norm_pos_iff.mpr hx)
      (twoCubic_norm_on_disk W B hB.le h4 h6 x hx')
  have hci : Integrable (fun _ : ℂ => (5 * B ^ 6)⁻¹) (volume.restrict disk) :=
    integrableOn_const (by
      change volume (Metric.closedBall center (B ^ 2)) ≠ ⊤
      exact measure_closedBall_lt_top.ne)
  have hint := integral_mono_ae hci (hi.mono_measure Measure.restrict_le_self) hf
  have hvol : (volume disk).toReal = B ^ 4 * Real.pi := by
    simp [disk, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal, sq_nonneg]
    ring
  have hconst : (∫ _x : ℂ in disk, (5 * B ^ 6)⁻¹) =
      B ^ 4 * Real.pi * (5 * B ^ 6)⁻¹ := by
    rw [integral_const]
    simp [measureReal_def, hvol]
  have hsub : (∫ x : ℂ in disk, ‖twoCubic W x‖⁻¹) ≤
      ∫ x : ℂ, ‖twoCubic W x‖⁻¹ :=
    integral_mono_measure Measure.restrict_le_self hnn hi
  have hpi : (5 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hreal : (B ^ 2)⁻¹ ≤ 2 * (B ^ 4 * Real.pi * (5 * B ^ 6)⁻¹) := by
    field_simp
    nlinarith [mul_nonneg (pow_nonneg hB.le 2) (show 0 ≤ 2 * Real.pi - 5 by linarith)]
  unfold curveArea
  rw [hconst] at hint
  linarith

theorem faltingsHeightInt_le_of_invariant_bounds (W : WeierstrassCurve ℤ) (B : ℝ)
    (hB : 1 ≤ B) (h4 : |(W.c₄ : ℝ)| ≤ B ^ 4) (h6 : |(W.c₆ : ℝ)| ≤ B ^ 6) :
    faltingsHeightInt W ≤ Real.log B := by
  let V := W.map (Int.castRingHom ℂ)
  have h4' : ‖V.c₄‖ ≤ B ^ 4 := by simpa [V, Complex.norm_intCast] using h4
  have h6' : ‖V.c₆‖ ≤ B ^ 6 := by simpa [V, Complex.norm_intCast] using h6
  by_cases hi : Integrable (fun x : ℂ => ‖twoCubic V x‖⁻¹)
  · have harea := curveArea_lower_bound V B (by linarith) h4' h6' hi
    have hlog := Real.log_le_log (by positivity : 0 < (B ^ 2)⁻¹) harea
    rw [Real.log_inv, Real.log_pow] at hlog
    unfold faltingsHeightInt
    change -(1 / 2) * Real.log (curveArea V) ≤ Real.log B
    norm_num at hlog ⊢
    linarith
  · unfold faltingsHeightInt
    change -(1 / 2) * Real.log (curveArea V) ≤ Real.log B
    rw [curveArea, integral_undef hi]
    simpa using Real.log_nonneg hB

theorem faltingsHeightInt_le_of_size_bound (W : WeierstrassCurve ℤ) (B : ℝ)
    (hB : 1 ≤ B)
    (hsize : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ)
      ≤ B ^ 12) :
    faltingsHeightInt W ≤ Real.log B := by
  have h4i : |W.c₄| ^ 3 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h6i : W.c₆ ^ 2 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h4r : |(W.c₄ : ℝ)| ^ 3 ≤ B ^ 12 :=
    (by exact_mod_cast h4i : |(W.c₄ : ℝ)| ^ 3 ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ)).trans hsize
  have h6r : |(W.c₆ : ℝ)| ^ 2 ≤ B ^ 12 := by
    rw [sq_abs]
    exact (by exact_mod_cast h6i : (W.c₆ : ℝ) ^ 2 ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ)).trans hsize
  apply faltingsHeightInt_le_of_invariant_bounds W B hB
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    simpa only [← pow_mul] using h4r
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    simpa only [← pow_mul] using h6r

end W1009

namespace W1009
open SzpiroConjectureSharp.Corollaries

theorem abc_tower_eq_szpiro_tower (h x : ℕ) :
    AbcInequalityRationals.AbcStatement.tower h x =
      SzpiroConjectureSharp.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [AbcInequalityRationals.AbcStatement.tower,
      SzpiroConjectureSharp.AbcStatement.tower, ih]

theorem szpiro_tower_ge_one (h x : ℕ) (hx : 1 ≤ x) :
    1 ≤ SzpiroConjectureSharp.AbcStatement.tower h x := by
  cases h with
  | zero => exact hx
  | succ h =>
    exact one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))

theorem integerConstant_ge_one (n : ℕ) :
    1 ≤ SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant n := by
  apply szpiro_tower_ge_one
  omega

theorem shifted_epsilon_bounds (n : ℕ) :
    0 ≤ (1 / ((n + 5 : ℕ) + 1) : ℝ) ∧
      5 * (1 / ((n + 5 : ℕ) + 1) : ℝ) < 1 := by
  constructor
  · positivity
  · rw [mul_one_div]
    apply (div_lt_one (by positivity)).2
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem sizeRoot_ge_six (ε K : ℝ) (N : ℕ)
    (hε : 0 ≤ ε) (h5 : 5 * ε < 1) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    6 ≤ sizeRoot ε K N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbase : (1 : ℝ) ≤ 36 * (N : ℝ) := by linarith
  have hp : (1 : ℝ) ≤ (36 * (N : ℝ)) ^ (1 + ε) :=
    Real.one_le_rpow hbase (by linarith)
  have hprod : (1 : ℝ) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := by
    nlinarith
  have hroot := Real.one_le_rpow hprod
    (show 0 ≤ 1 / (2 * (1 - 5 * ε)) by positivity)
  unfold sizeRoot
  linarith

theorem abc_real_size_bound (ε K M x y : ℝ) (N : ℕ)
    (hε : 0 ≤ ε) (h5 : 5 * ε < 1) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hM : 0 < M) (hx : 0 < x) (hy : 0 < y)
    (hx3 : x ^ 3 ≤ M) (hy2 : y ^ 2 ≤ M)
    (habc : M ≤ K * (36 * x * y * (N : ℝ)) ^ (1 + ε)) :
    M ≤ sizeRoot ε K N ^ 12 := by
  have hKp : 0 < K := by linarith
  have hNp : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hbase : (0 : ℝ) < 36 * (N : ℝ) := by positivity
  have hrad : (0 : ℝ) < 36 * x * y * (N : ℝ) := by positivity
  have hden : 0 < 1 - 5 * ε := by linarith
  have hlx := Real.le_log_of_pow_le hx hx3
  have hly := Real.le_log_of_pow_le hy hy2
  norm_num at hlx hly
  have hxy : 6 * (Real.log x + Real.log y) ≤ 5 * Real.log M := by linarith
  have hxy' := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 1 + ε by linarith)
  have hlog := Real.log_le_log hM habc
  rw [Real.log_mul hKp.ne' (Real.rpow_pos_of_pos hrad _).ne',
    Real.log_rpow hrad] at hlog
  have hradlog : Real.log (36 * x * y * (N : ℝ)) =
      Real.log (36 * (N : ℝ)) + Real.log x + Real.log y := by
    rw [show 36 * x * y * (N : ℝ) = (36 * (N : ℝ)) * (x * y) by ring,
      Real.log_mul hbase.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
    ring
  rw [hradlog] at hlog
  have hcombined : (1 - 5 * ε) * Real.log M ≤
      6 * (Real.log K + (1 + ε) * Real.log (36 * (N : ℝ))) := by nlinarith
  have hdiv : Real.log M ≤
      6 * (Real.log K + (1 + ε) * Real.log (36 * (N : ℝ))) / (1 - 5 * ε) := by
    apply (le_div_iff₀ hden).2
    nlinarith
  have hB : 0 < sizeRoot ε K N := by
    have := sizeRoot_ge_six ε K N hε h5 hK hN
    linarith
  have hlogB : Real.log (sizeRoot ε K N) = Real.log 6 +
      (1 / (2 * (1 - 5 * ε))) *
        (Real.log K + (1 + ε) * Real.log (36 * (N : ℝ))) := by
    unfold sizeRoot
    rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (by positivity),
      Real.log_rpow (by positivity), Real.log_mul hKp.ne' (by positivity),
      Real.log_rpow hbase]
  have hlogB12 : 12 * Real.log (sizeRoot ε K N) = 12 * Real.log 6 +
      6 * (Real.log K + (1 + ε) * Real.log (36 * (N : ℝ))) / (1 - 5 * ε) := by
    rw [hlogB]
    field_simp
    ring
  apply (Real.le_pow_iff_log_le hM hB).2
  norm_num
  rw [hlogB12]
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]

theorem sizeRoot_pow_twelve_ge (ε K : ℝ) (N : ℕ)
    (hε : 0 ≤ ε) (h5 : 5 * ε < 1) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    (6 : ℝ) ^ 24 * (N : ℝ) ^ 6 ≤ sizeRoot ε K N ^ 12 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbase : (1 : ℝ) ≤ 36 * (N : ℝ) := by linarith
  have hbasep : (0 : ℝ) < 36 * (N : ℝ) := by linarith
  let A : ℝ := K * (36 * (N : ℝ)) ^ (1 + ε)
  let q : ℝ := 1 / (2 * (1 - 5 * ε))
  have hAp : 0 < A := by dsimp [A]; positivity
  have hAbase : 36 * (N : ℝ) ≤ A := by
    have hp : 36 * (N : ℝ) ≤ (36 * (N : ℝ)) ^ (1 + ε) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase (show (1 : ℝ) ≤ 1 + ε by linarith)
    exact hp.trans (le_mul_of_one_le_left (by positivity) hK)
  have hq : (6 : ℝ) ≤ q * 12 := by
    dsimp [q]
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  have hpow : (36 * (N : ℝ)) ^ (6 : ℕ) ≤ (A ^ q) ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast (36 * (N : ℝ)) 6,
      ← Real.rpow_natCast (A ^ q) 12, ← Real.rpow_mul hAp.le]
    exact (Real.rpow_le_rpow_of_exponent_le hbase hq).trans
      (Real.rpow_le_rpow hbasep.le hAbase (by linarith))
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (6 : ℝ) ^ 12 by positivity)
  change _ ≤ (6 * A ^ q) ^ 12
  nlinarith only [hmul]

theorem zero_invariant_size_budget (ε K : ℝ) (N : ℕ)
    (hε : 0 ≤ ε) (h5 : 5 * ε < 1) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    (2 : ℝ) ^ 21 * 3 ^ 16 * (N : ℝ) ^ 5 ≤ sizeRoot ε K N ^ 12 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNr (by decide)
  calc
    _ ≤ (6 : ℝ) ^ 24 * (N : ℝ) ^ 6 :=
      mul_le_mul (by norm_num) hpow (by positivity) (by positivity)
    _ ≤ _ := sizeRoot_pow_twelve_ge ε K N hε h5 hK hN

end W1009

namespace W1009
open AbcInequalityRationals.AbcStatement
open SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm

theorem naturalRadical_mono_dvd {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) :
    naturalRadical m ∣ naturalRadical n := by
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hmn hn)

theorem natural_abc_sum (ε K : ℝ) (habc : NaturalInequalityAt ε K)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((a + b : ℕ) : ℝ) ≤ K *
      ((Nat.gcd a b * naturalRadical (a * b * (a + b)) : ℕ) : ℝ) ^ (1 + ε) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc : g ∣ a + b := dvd_add hga hgb
  have hqa : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hqb : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hcop : (a / g).Coprime (b / g) := Nat.coprime_div_gcd_div_gcd hg
  have hsum : a / g + b / g = (a + b) / g := (Nat.add_div_of_dvd_right hga).symm
  have habc' := habc (a / g) (b / g) ((a + b) / g) hqa hqb hcop hsum
  have hprod : a / g * (b / g) * ((a + b) / g) ∣ a * b * (a + b) :=
    mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hga) (Nat.div_dvd_of_dvd hgb))
      (Nat.div_dvd_of_dvd hgc)
  have hrad : naturalRadical (a / g * (b / g) * ((a + b) / g)) ≤
      naturalRadical (a * b * (a + b)) :=
    Nat.le_of_dvd (naturalRadical_pos _)
      (naturalRadical_mono_dvd hprod (by positivity))
  have hrad' : (naturalRadical (a / g * (b / g) * ((a + b) / g)) : ℝ) ^ (1 + ε) ≤
      (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrad) (by linarith)
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hgpow : (g : ℝ) ≤ (g : ℝ) ^ (1 + ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hgr (show (1 : ℝ) ≤ 1 + ε by linarith)
  calc
    ((a + b : ℕ) : ℝ) = (g : ℝ) * (((a + b) / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgc).symm
    _ ≤ (g : ℝ) * (K * (naturalRadical (a / g * (b / g) * ((a + b) / g)) : ℝ) ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_left habc' (by positivity)
    _ ≤ (g : ℝ) * (K * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + ε)) := by
      gcongr
    _ ≤ (g : ℝ) ^ (1 + ε) * (K * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_right hgpow (by positivity)
    _ = K * ((Nat.gcd a b * naturalRadical (a * b * (a + b)) : ℕ) : ℝ) ^ (1 + ε) := by
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity)]
      dsimp [g]
      ring

theorem natural_abc_three (ε K : ℝ) (habc : NaturalInequalityAt ε K)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (X Y Z : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hrel : X + Y = Z ∨ X + Z = Y ∨ Y + Z = X) :
    ((max (max X Y) Z : ℕ) : ℝ) ≤
      K * ((Nat.gcd X Y * naturalRadical (X * Y * Z) : ℕ) : ℝ) ^ (1 + ε) := by
  rcases hrel with hrel | hrel | hrel
  · have hmax : max (max X Y) Z = Z := by omega
    rw [hmax, ← hrel]
    exact natural_abc_sum ε K habc hε hK X Y hX hY
  · have hmax : max (max X Y) Z = Y := by omega
    have hgcd : Nat.gcd X Y = Nat.gcd X Z := by rw [← hrel, Nat.gcd_self_add_right]
    have hprod : X * Y * Z = X * Z * (X + Z) := by rw [← hrel]; ring
    rw [hmax, hgcd, hprod, ← hrel]
    exact natural_abc_sum ε K habc hε hK X Z hX hZ
  · have hmax : max (max X Y) Z = X := by omega
    have hgcd : Nat.gcd X Y = Nat.gcd Y Z := by
      rw [← hrel, Nat.gcd_self_add_left, Nat.gcd_comm]
    have hprod : X * Y * Z = Y * Z * (Y + Z) := by rw [← hrel]; ring
    rw [hmax, hgcd, hprod, ← hrel]
    exact natural_abc_sum ε K habc hε hK Y Z hY hZ

theorem rational_abc_at_shifted_constant (habc : AbcInequalityRationals.Statement) (n : ℕ) :
    NaturalInequalityAt (1 / ((n + 5 : ℕ) + 1)) (integerConstant (n + 5) : ℝ) := by
  have h := habc (n + 5)
  simpa only [integerConstant, abc_tower_eq_szpiro_tower] using h

theorem rational_abc_three (habc : AbcInequalityRationals.Statement) (n X Y Z : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hrel : X + Y = Z ∨ X + Z = Y ∨ Y + Z = X) :
    ((max (max X Y) Z : ℕ) : ℝ) ≤ (integerConstant (n + 5) : ℝ) *
      ((Nat.gcd X Y * naturalRadical (X * Y * Z) : ℕ) : ℝ) ^
        (1 + (1 / ((n + 5 : ℕ) + 1) : ℝ)) := by
  exact natural_abc_three _ _ (rational_abc_at_shifted_constant habc n)
    (shifted_epsilon_bounds n).1 (Nat.cast_nonneg _) X Y Z hX hY hZ hrel

theorem invariant_natural_sum_relation (W : WeierstrassCurve ℤ) :
    W.c₄.natAbs ^ 3 + W.c₆.natAbs ^ 2 = 1728 * W.Δ.natAbs ∨
    W.c₄.natAbs ^ 3 + 1728 * W.Δ.natAbs = W.c₆.natAbs ^ 2 ∨
    W.c₆.natAbs ^ 2 + 1728 * W.Δ.natAbs = W.c₄.natAbs ^ 3 := by
  have hc := W.c_relation
  by_cases h4 : 0 ≤ W.c₄
  · by_cases hd : 0 ≤ W.Δ
    · right; right
      have hr : |W.c₆| ^ 2 + 1728 * |W.Δ| = |W.c₄| ^ 3 := by
        rw [sq_abs, abs_of_nonneg hd, abs_of_nonneg h4]
        linarith
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Int.natCast_natAbs] using hr
    · right; left
      have hr : |W.c₄| ^ 3 + 1728 * |W.Δ| = |W.c₆| ^ 2 := by
        rw [sq_abs, abs_of_nonpos (le_of_not_ge hd), abs_of_nonneg h4]
        linarith
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Int.natCast_natAbs] using hr
  · left
    have h4n : W.c₄ ≤ 0 := le_of_not_ge h4
    have hp : W.c₄ ^ 3 ≤ 0 := by
      calc
        _ = W.c₄ * W.c₄ ^ 2 := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h4n (sq_nonneg _)
    have hdn : W.Δ ≤ 0 := by nlinarith [sq_nonneg W.c₆]
    have hr : |W.c₄| ^ 3 + |W.c₆| ^ 2 = 1728 * |W.Δ| := by
      rw [sq_abs, abs_of_nonpos hdn, abs_of_nonpos h4n]
      nlinarith
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.natCast_natAbs] using hr

end W1009

namespace W1009

theorem invariants_gcd_dvd (W : WeierstrassCurve ℤ) :
    Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) ∣ 1728 * W.Δ.natAbs := by
  let g := Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)
  have h4 : (g : ℤ) ∣ W.c₄ ^ 3 :=
    Int.natCast_dvd.mpr (by simpa only [Int.natAbs_pow] using Nat.gcd_dvd_left (W.c₄.natAbs^3) (W.c₆.natAbs^2))
  have h6 : (g : ℤ) ∣ W.c₆ ^ 2 :=
    Int.natCast_dvd.mpr (by simpa only [Int.natAbs_pow] using Nat.gcd_dvd_right (W.c₄.natAbs^3) (W.c₆.natAbs^2))
  have hd := dvd_sub h4 h6
  rw [← W.c_relation] at hd
  have hh := Int.natCast_dvd.mp hd
  rw [Int.natAbs_mul] at hh
  exact hh

theorem invariant_max_cast (W : WeierstrassCurve ℤ) :
    (((max (max (|W.c₄|^3) (W.c₆^2)) (1728*|W.Δ|)) : ℤ) : ℝ) =
      ((max (max (W.c₄.natAbs^3) (W.c₆.natAbs^2)) (1728*W.Δ.natAbs) : ℕ) : ℝ) := by
  have h : ((max (max (W.c₄.natAbs^3) (W.c₆.natAbs^2))
      (1728*W.Δ.natAbs) : ℕ) : ℤ) = max (max (|W.c₄|^3) (W.c₆^2)) (1728*|W.Δ|) := by
    simp only [Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.natCast_natAbs, sq_abs]
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) h.symm

end W1009

namespace W1009
open AbcInequalityRationals.AbcStatement
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm

theorem nonzero_invariant_size_bound
    (habc : AbcInequalityRationals.Statement) (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0) (N : ℕ) (hN : 1 ≤ N)
    (hbad : ∀ p, p.Prime → p ∣ W.Δ.natAbs → 1 ≤ N.factorization p)
    (hadd : ∀ p, p.Prime → p ∣ W.Δ.natAbs → p ∣ W.c₄.natAbs →
      2 ≤ N.factorization p)
    (hcaps : ∀ p, p.Prime →
      min (3 * W.c₄.natAbs.factorization p) (2 * W.c₆.natAbs.factorization p) ≤
        if p = 2 then 21 else if p = 3 then 16 else 10) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      sizeRoot (1 / ((n + 5 : ℕ) + 1)) (integerConstant (n + 5) : ℝ) N ^ 12 := by
  let x := W.c₄.natAbs
  let y := W.c₆.natAbs
  let D := W.Δ.natAbs
  let M := max (max (x ^ 3) (y ^ 2)) (1728 * D)
  let ε : ℝ := 1 / ((n + 5 : ℕ) + 1)
  let K : ℝ := integerConstant (n + 5)
  have hx : x ≠ 0 := Int.natAbs_ne_zero.mpr h4
  have hy : y ≠ 0 := Int.natAbs_ne_zero.mpr h6
  have hD : D ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hNp : N ≠ 0 := by omega
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx
  have hypos : 0 < y := Nat.pos_of_ne_zero hy
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  have hweighted := weightedRadical_of_prime_caps x y D N hx hy hD hNp
    (invariants_gcd_dvd W) hbad hadd hcaps
  have hnat : Nat.gcd (x ^ 3) (y ^ 2) * naturalRadical (x ^ 3 * y ^ 2 * (1728 * D)) ≤
      36 * x * y * N := Nat.le_of_dvd (by positivity) hweighted
  have hε : 0 ≤ ε := (shifted_epsilon_bounds n).1
  have h5 : 5 * ε < 1 := (shifted_epsilon_bounds n).2
  have hK : 1 ≤ K := by
    simpa only [Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr (integerConstant_ge_one (n + 5))
  have htriple := rational_abc_three habc n (x ^ 3) (y ^ 2) (1728 * D)
    (pow_pos hxpos 3) (pow_pos hypos 2) (mul_pos (by decide) hDpos)
    (invariant_natural_sum_relation W)
  have hreal : (M : ℝ) ≤ K * (36 * (x : ℝ) * (y : ℝ) * (N : ℝ)) ^ (1 + ε) := by
    exact htriple.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnat)
        (by linarith only [hε]))
      (Nat.cast_nonneg _))
  have hxM : x ^ 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hyM : y ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM : 0 < M := (pow_pos hxpos 3).trans_le hxM
  rw [invariant_max_cast]
  exact abc_real_size_bound ε K M x y N hε h5 hK hN
    (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hxpos) (Nat.cast_pos.mpr hypos)
    (by simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hxM)
    (by simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hyM) hreal

end W1009

namespace W1009
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem abcRationals_invariant_bound (habc : AbcInequalityRationals.Statement)
    (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    (((max (max (|W.c₄|^3) (W.c₆^2)) (1728*|W.Δ|)) : ℤ) : ℝ) ≤
      sizeRoot (1 / ((n+5 : ℕ)+1))
        (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n+5))
        (conductor (W.baseChange ℚ)) ^ 12 := by
  let N := conductor (W.baseChange ℚ)
  have hN : 1 ≤ N := conductor_pos W hΔ
  by_cases hz : W.c₄ = 0 ∨ W.c₆ = 0
  · have hd := zero_invariant_weighted_bound oggValues_nonempty W hΔ hW hz
    have hn := Nat.le_of_dvd
      (show 0 < (2:ℕ)^21*3^16*N^5 by positivity) hd
    have hr : ((max (max (W.c₄.natAbs^3) (W.c₆.natAbs^2))
        (1728*W.Δ.natAbs) : ℕ) : ℝ) ≤ (2:ℝ)^21*3^16*(N:ℝ)^5 := by
      exact_mod_cast hn
    rw [invariant_max_cast]
    apply hr.trans
    exact zero_invariant_size_budget _ _ N (shifted_epsilon_bounds n).1
      (shifted_epsilon_bounds n).2
      (by exact_mod_cast integerConstant_ge_one (n+5)) hN
  · have h4 : W.c₄ ≠ 0 := fun h ↦ hz (Or.inl h)
    have h6 : W.c₆ ≠ 0 := fun h ↦ hz (Or.inr h)
    apply nonzero_invariant_size_bound habc n W hΔ h4 h6 N hN
    · intro p hp hd
      have h := localExponent_bad_lower oggValues_nonempty W hΔ hW ⟨p,hp⟩ hd
      rw [← conductor_factorization W hΔ ⟨p,hp⟩] at h
      exact h
    · intro p hp hd hc
      have h := localExponent_additive_lower oggValues_nonempty W hΔ hW ⟨p,hp⟩ hd hc
      rw [← conductor_factorization W hΔ ⟨p,hp⟩] at h
      exact h
    · exact invariant_factorization_cap W hΔ hW

theorem abcRationals_implies_overRationals_conj1_and_conj2 : Conj12Goal := by
  intro habc n W hΔ hW B hB
  have hs := abcRationals_invariant_bound habc n W hΔ hW
  rw [← hB] at hs
  refine ⟨hs, faltingsHeightInt_le_of_size_bound W B ?_ hs⟩
  rw [hB]
  have h6 := sizeRoot_ge_six _ _ (conductor (W.baseChange ℚ))
    (shifted_epsilon_bounds n).1 (shifted_epsilon_bounds n).2
    (show (1:ℝ) ≤ SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n+5)
      by exact_mod_cast integerConstant_ge_one (n+5)) (conductor_pos W hΔ)
  linarith

end W1009

#print axioms W1009.primeCast_ne
#print axioms W1009.quadraticDouble
#print axioms W1009.cubicDouble
#print axioms W1009.cuspShift
#print axioms W1009.scaledShort
#print axioms W1009.primeBudgets
#print axioms W1009.order_mul
#print axioms W1009.order_pow
#print axioms W1009.coefficient_orders_invariants
#print axioms W1009.invariant_orders_discriminant
#print axioms W1009.cusp_invariant_orders
#print axioms W1009.cusp_b₆_order_two
#print axioms W1009.order_three_square_implies_order_two
#print axioms W1009.typeII_discriminant_order
#print axioms W1009.typeIII_discriminant_order
#print axioms W1009.typeIV_discriminant_order
#print axioms W1009.typeIStar_zero_discriminant_order
#print axioms W1009.star_discriminant_order
#print axioms W1009.typeIVStar_discriminant_order
#print axioms W1009.typeIIIStar_discriminant_order
#print axioms W1009.typeIIStar_discriminant_order
#print axioms W1009.tate_componentCount_le
#print axioms W1009.tate_dvd_iff_valuation
#print axioms W1009.tate_dvd_iff_reduce
#print axioms W1009.tate_model_self
#print axioms W1009.tate_typeI_valuation
#print axioms W1009.oggValues_zero_of_good
#print axioms W1009.conductorExponent_eq_zero_of_good
#print axioms W1009.oggValues_one_of_multiplicative
#print axioms W1009.oggValues_nonempty_of_semistable
#print axioms W1009.tate_model_change
#print axioms W1009.cuspShift_lift
#print axioms W1009.quadraticDouble_lift
#print axioms W1009.cubicDouble_lift
#print axioms W1009.tate_vertical_step
#print axioms W1009.tate_vertical_orders
#print axioms W1009.tate_horizontal_step
#print axioms W1009.tate_cubic_step
#print axioms W1009.tate_scale_descent
#print axioms W1009.tate_a4_order_two
#print axioms W1009.tate_model_trans
#print axioms W1009.tate_star_progress
#print axioms W1009.tate_star_terminates
#print axioms W1009.tate_exists_of_change
#print axioms W1009.tate_triple
#print axioms W1009.tate_middle
#print axioms W1009.tate_cusp_of_orders
#print axioms W1009.tate_normalized
#print axioms W1009.local_tate_model_exists
#print axioms W1009.oggValues_nonempty
#print axioms W1009.tate_additive_discriminant_lower
#print axioms W1009.tate_additive_ogg_lower
#print axioms W1009.tate_typeI_ogg_value
#print axioms W1009.model_discriminant_ne_zero
#print axioms W1009.oggValues_nonempty_of_tate_model
#print axioms W1009.oggValues_bad_lower
#print axioms W1009.oggValues_additive_lower
#print axioms W1009.conductorExponent_lower
#print axioms W1009.padic_baseChange_paths
#print axioms W1009.integral_conductorExponent_good
#print axioms W1009.localExponent_eq_zero_outside
#print axioms W1009.conductor_eq_badPrime_product
#print axioms W1009.conductor_pos
#print axioms W1009.conductor_factorization
#print axioms W1009.change_r_quartic
#print axioms W1009.change_s_quadratic
#print axioms W1009.change_t_quadratic
#print axioms W1009.integral_quadratic_root
#print axioms W1009.integral_quartic_root
#print axioms W1009.integral_change_parameters
#print axioms W1009.integral_scaled_chart
#print axioms W1009.integral_contracted_chart
#print axioms W1009.padic_residue_eq_appr
#print axioms W1009.padic_dvd_of_residue_eq
#print axioms W1009.integer_approx_chart
#print axioms W1009.integer_scale_model
#print axioms W1009.globallyMinimal_no_contracted_integer_chart
#print axioms W1009.globallyMinimal_scale_norm_ge_one
#print axioms W1009.globallyMinimal_scale_valuation_nonpos
#print axioms W1009.integer_padic_baseChange_paths
#print axioms W1009.globallyMinimal_model_divisibility
#print axioms W1009.globallyMinimal_forbidden_scaledShort
#print axioms W1009.padic_prime_isUnit
#print axioms W1009.globallyMinimal_cap_two
#print axioms W1009.globallyMinimal_cap_three
#print axioms W1009.globallyMinimal_cap_tame
#print axioms W1009.globallyMinimal_bad_excludes_I0
#print axioms W1009.globallyMinimal_additive_excludes_I
#print axioms W1009.localExponent_bad_lower
#print axioms W1009.localExponent_additive_lower
#print axioms W1009.padic_pow_dvd_of_natAbs
#print axioms W1009.padic_pow_dvd_of_le_factorization
#print axioms W1009.invariant_factorization_cap
#print axioms W1009.naturalRadical_pos
#print axioms W1009.naturalRadical_dvd
#print axioms W1009.naturalRadical_factorization
#print axioms W1009.naturalRadical_factorization_le_one
#print axioms W1009.factorization_36
#print axioms W1009.factorization_1728
#print axioms W1009.weightedRadical_of_prime_caps
#print axioms W1009.c4_zero_natAbs_relation
#print axioms W1009.c6_zero_natAbs_relation
#print axioms W1009.c4_zero_factorization_cap
#print axioms W1009.c6_zero_factorization_cap
#print axioms W1009.divides_wild_constant_mul_fifth
#print axioms W1009.c4_zero_weighted_bound
#print axioms W1009.c6_zero_weighted_bound
#print axioms W1009.zero_invariant_weighted_bound
#print axioms W1009.twoCubic_translate
#print axioms W1009.twoCubic_ae_ne_zero
#print axioms W1009.twoCubic_norm_on_disk
#print axioms W1009.curveArea_lower_bound
#print axioms W1009.faltingsHeightInt_le_of_invariant_bounds
#print axioms W1009.faltingsHeightInt_le_of_size_bound
#print axioms W1009.abc_tower_eq_szpiro_tower
#print axioms W1009.szpiro_tower_ge_one
#print axioms W1009.integerConstant_ge_one
#print axioms W1009.shifted_epsilon_bounds
#print axioms W1009.sizeRoot_ge_six
#print axioms W1009.abc_real_size_bound
#print axioms W1009.sizeRoot_pow_twelve_ge
#print axioms W1009.zero_invariant_size_budget
#print axioms W1009.naturalRadical_mono_dvd
#print axioms W1009.natural_abc_sum
#print axioms W1009.natural_abc_three
#print axioms W1009.rational_abc_at_shifted_constant
#print axioms W1009.rational_abc_three
#print axioms W1009.invariant_natural_sum_relation
#print axioms W1009.invariants_gcd_dvd
#print axioms W1009.invariant_max_cast
#print axioms W1009.nonzero_invariant_size_bound
#print axioms W1009.abcRationals_invariant_bound
#print axioms W1009.abcRationals_implies_overRationals_conj1_and_conj2
