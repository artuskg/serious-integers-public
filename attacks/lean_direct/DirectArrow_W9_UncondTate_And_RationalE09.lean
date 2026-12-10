import Mathlib
import SzpiroConjectureSharp
import AbcInequalityRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-
W9-02 partial, UNCOMPILED candidate against the unmodified archive.
This file does not claim completion of the two locked targets.

Included: all type-I discriminant and Ogg results; exact Ogg feasibility;
the integral exceptional wild I_2* algebra; the full abc-to-sizeRoot theorem
conditional only on the stated radical bridge and nonzero c4,c6;
arithmetic implications for valuation budgets; exact semistable controls;
the 11a1 first-conjunct bound; exceptional invariant identities.

Outstanding: all-symbol p-adic nonvanishing; the unrestricted Ogg theorem;
the semistable conductor/radical bridge; universal sharp wild accounting;
and the globally minimal exceptional-case height estimates.
The valuation-budget premises below are explicit assumptions, not assertions
about IsGloballyMinimal. No compilation or axiom-print result is asserted.
-/

namespace DirectArrowW9

open SzpiroConjectureSharp.Corollaries.ConductorCount

theorem isTateForm_typeI_disc_ne_zero
    {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (hT : IsTateForm W (.typeI n)) : W.Δ ≠ 0 := by
  intro hzero
  apply hT.2.1
  rw [hzero]
  exact dvd_zero _

theorem isTateForm_typeI_valuation
    {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (hT : IsTateForm W (.typeI n)) : W.Δ.valuation = n := by
  have hzero := isTateForm_typeI_disc_ne_zero W n hT
  have hpow : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ W.Δ ↔ m ≤ W.Δ.valuation := by
    intro m
    simpa only [Ideal.mem_span_singleton] using
      (PadicInt.mem_span_pow_iff_le_valuation W.Δ hzero m)
  have hlo : n ≤ W.Δ.valuation := (hpow n).mp hT.1
  have hhi : ¬ n + 1 ≤ W.Δ.valuation := by
    intro h
    exact hT.2.1 ((hpow (n + 1)).mpr h)
  omega

theorem conductorExponent_add_component_le_iff
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol)
    (hM : IsModelOf W E) (hT : IsTateForm W κ) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 ↔
      κ.componentCount ≤ W.Δ.valuation + 1 := by
  constructor
  · intro h
    omega
  · intro h
    have hmem : W.Δ.valuation + 1 - κ.componentCount ∈ oggValues E := by
      exact ⟨W, κ, hM, hT, Nat.sub_add_cancel h⟩
    have hinf : conductorExponent E ≤ W.Δ.valuation + 1 - κ.componentCount := by
      unfold conductorExponent
      exact Nat.sInf_le hmem
    omega

theorem conductorExponent_add_component_le_of_component_le
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol)
    (hM : IsModelOf W E) (hT : IsTateForm W κ)
    (hcount : κ.componentCount ≤ W.Δ.valuation + 1) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 :=
  (conductorExponent_add_component_le_iff E W κ hM hT).mpr hcount

theorem conductorExponent_add_component_le_typeI
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    (hM : IsModelOf W E) (hT : IsTateForm W (.typeI n)) :
    conductorExponent E + (KodairaSymbol.typeI n).componentCount ≤
      W.Δ.valuation + 1 := by
  apply conductorExponent_add_component_le_of_component_le E W (.typeI n) hM hT
  rw [isTateForm_typeI_valuation W n hT]
  change max n 1 ≤ n + 1
  omega

theorem conductorExponent_add_component_le_typeII
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p])
    (hM : IsModelOf W E) (hT : IsTateForm W .typeII) :
    conductorExponent E + KodairaSymbol.typeII.componentCount ≤
      W.Δ.valuation + 1 := by
  apply conductorExponent_add_component_le_of_component_le E W .typeII hM hT
  change 1 ≤ W.Δ.valuation + 1
  omega

theorem singular_ogg_bound_iff_component_one
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol)
    (hM : IsModelOf W E) (hT : IsTateForm W κ) (hzero : W.Δ = 0) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 ↔
      κ.componentCount = 1 := by
  rw [conductorExponent_add_component_le_iff E W κ hM hT, hzero]
  simp only [PadicInt.valuation_zero, zero_add]
  have hpos : 1 ≤ κ.componentCount := by
    cases κ <;> simp only [KodairaSymbol.componentCount] <;> omega
  omega

def wildStarTwoModel {R : Type*} [CommRing R]
    (x y z t w : R) : WeierstrassCurve R :=
  { a₁ := 4 * x
    a₂ := 2 * y
    a₃ := 8 * z
    a₄ := 8 * t
    a₆ := 32 * w }

def wildStarTwoKernel {R : Type*} [CommRing R] (U V T : R) : R :=
  U ^ 2 * V ^ 2 - 8 * V ^ 3 - 2 * U ^ 3 * T +
    18 * U * V * T - 27 * T ^ 2

theorem wildStarTwo_disc_identity {R : Type*} [CommRing R]
    (x y z t w : R) :
    (wildStarTwoModel x y z t w).Δ =
      4096 * wildStarTwoKernel (y + 2 * x ^ 2)
        (t + 2 * x * z) (z ^ 2 + 2 * w) := by
  simp only [wildStarTwoModel, wildStarTwoKernel, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem wildStarTwo_kernel_mod_four :
    ∀ U V T : ZMod 4, (U = 1 ∨ U = 3) → (V = 1 ∨ V = 3) →
      wildStarTwoKernel U V T ≠ 0 := by
  decide

private theorem oddResidue_add_twice :
    ∀ a b : ZMod 4, (a = 1 ∨ a = 3) →
      (a + 2 * b = 1 ∨ a + 2 * b = 3) := by
  decide

theorem wildStarTwo_integral_disc_ne_zero
    (x y z t w : ℤ)
    (hy : (y : ZMod 4) = 1 ∨ (y : ZMod 4) = 3)
    (ht : (t : ZMod 4) = 1 ∨ (t : ZMod 4) = 3) :
    (wildStarTwoModel x y z t w).Δ ≠ 0 := by
  have hU : ((y + 2 * x ^ 2 : ℤ) : ZMod 4) = 1 ∨
      ((y + 2 * x ^ 2 : ℤ) : ZMod 4) = 3 := by
    push_cast
    exact oddResidue_add_twice (y : ZMod 4) ((x : ZMod 4) ^ 2) hy
  have hV : ((t + 2 * x * z : ℤ) : ZMod 4) = 1 ∨
      ((t + 2 * x * z : ℤ) : ZMod 4) = 3 := by
    push_cast
    simpa only [mul_assoc] using
      oddResidue_add_twice (t : ZMod 4) ((x : ZMod 4) * (z : ZMod 4)) ht
  intro hzero
  have hformula := wildStarTwo_disc_identity x y z t w
  rw [hzero] at hformula
  have hkernel : wildStarTwoKernel (y + 2 * x ^ 2)
      (t + 2 * x * z) (z ^ 2 + 2 * w) = 0 := by
    linarith
  have hnonzero := wildStarTwo_kernel_mod_four
    ((y + 2 * x ^ 2 : ℤ) : ZMod 4)
    ((t + 2 * x * z : ℤ) : ZMod 4)
    ((z ^ 2 + 2 * w : ℤ) : ZMod 4) hU hV
  apply hnonzero
  unfold wildStarTwoKernel at hkernel ⊢
  have hcast := congrArg (fun k : ℤ => (k : ZMod 4)) hkernel
  push_cast at hcast ⊢
  exact hcast

theorem abcTower_eq_szpiroTower (h x : ℕ) :
    AbcInequalityRationals.AbcStatement.tower h x =
      SzpiroConjectureSharp.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
      simp only [AbcInequalityRationals.AbcStatement.tower,
        SzpiroConjectureSharp.AbcStatement.tower, ih]

theorem abcRationals_ordered_triple
    (hAbc : AbcInequalityRationals.Statement)
    (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hsum : a + b = c) :
    (c : ℝ) ≤
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
        (n + 5) : ℝ) *
      (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^
        ((1 : ℝ) + 1 / ((n + 5 : ℕ) + 1)) := by
  have h := hAbc (n + 5) a b c ha hb hab hsum
  simpa only [SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant,
    abcTower_eq_szpiroTower, Nat.cast_add, Nat.cast_ofNat] using h

theorem abcRationals_max_triple
    (hAbc : AbcInequalityRationals.Statement)
    (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b)
    (hsum : a + b = c ∨ a + c = b ∨ b + c = a) :
    ((max (max a b) c : ℕ) : ℝ) ≤
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
        (n + 5) : ℝ) *
      (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^
        ((1 : ℝ) + 1 / ((n + 5 : ℕ) + 1)) := by
  rcases hsum with hsum | hsum | hsum
  · have hmax : max (max a b) c = c := by omega
    have h := abcRationals_ordered_triple hAbc n a b c ha hb hab hsum
    simpa only [hmax] using h
  · have hac : a.Coprime c := by
      have h := hab
      rw [← hsum, Nat.coprime_self_add_right] at h
      exact h
    have hmax : max (max a b) c = b := by omega
    have hprod : a * c * b = a * b * c := by ring
    have h := abcRationals_ordered_triple hAbc n a c b ha hc hac hsum
    have h' := h
    rw [hprod] at h'
    simpa only [hmax] using h'
  · have hbc : b.Coprime c := by
      have h := hab.symm
      rw [← hsum, Nat.coprime_self_add_right] at h
      exact h
    have hmax : max (max a b) c = a := by omega
    have hprod : b * c * a = a * b * c := by ring
    have h := abcRationals_ordered_triple hAbc n b c a hb hc hbc hsum
    have h' := h
    rw [hprod] at h'
    simpa only [hmax] using h'

theorem abcRationals_scaled_max_triple
    (hAbc : AbcInequalityRationals.Statement)
    (n a b c g : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b)
    (hsum : a + b = c ∨ a + c = b ∨ b + c = a)
    (M : ℝ) (hM : M = (g : ℝ) * ((max (max a b) c : ℕ) : ℝ)) :
    M ≤ (g : ℝ) *
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
        (n + 5) : ℝ) *
      (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^
        ((1 : ℝ) + 1 / ((n + 5 : ℕ) + 1)) := by
  have h := abcRationals_max_triple hAbc n a b c ha hb hc hab hsum
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hmul := mul_le_mul_of_nonneg_left h hg
  rw [hM]
  simpa only [mul_assoc] using hmul

theorem natural_gcd_normalization
    (X Y Z : ℕ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hsum : X + Y = Z ∨ X + Z = Y ∨ Y + Z = X) :
    let g := X.gcd Y
    0 < g ∧
    0 < X / g ∧ 0 < Y / g ∧ 0 < Z / g ∧
    (X / g).Coprime (Y / g) ∧
    (X / g + Y / g = Z / g ∨ X / g + Z / g = Y / g ∨
      Y / g + Z / g = X / g) ∧
    max (max X Y) Z = g * max (max (X / g) (Y / g)) (Z / g) := by
  let g := X.gcd Y
  change 0 < g ∧ 0 < X / g ∧ 0 < Y / g ∧ 0 < Z / g ∧
    (X / g).Coprime (Y / g) ∧
    (X / g + Y / g = Z / g ∨ X / g + Z / g = Y / g ∨
      Y / g + Z / g = X / g) ∧
    max (max X Y) Z = g * max (max (X / g) (Y / g)) (Z / g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left Y hX
  have hdX : g ∣ X := Nat.gcd_dvd_left X Y
  have hdY : g ∣ Y := Nat.gcd_dvd_right X Y
  have hdZ : g ∣ Z := by
    rcases hsum with h | h | h
    · rw [← h]
      exact Nat.dvd_add hdX hdY
    · apply (Nat.dvd_add_iff_right hdX).mpr
      simpa only [h] using hdY
    · apply (Nat.dvd_add_iff_right hdY).mpr
      simpa only [h] using hdX
  have ha : 0 < X / g := Nat.div_pos (Nat.le_of_dvd hX hdX) hg
  have hb : 0 < Y / g := Nat.div_pos (Nat.le_of_dvd hY hdY) hg
  have hc : 0 < Z / g := Nat.div_pos (Nat.le_of_dvd hZ hdZ) hg
  have hcop : (X / g).Coprime (Y / g) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hmX : g * (X / g) = X := Nat.mul_div_cancel' hdX
  have hmY : g * (Y / g) = Y := Nat.mul_div_cancel' hdY
  have hmZ : g * (Z / g) = Z := Nat.mul_div_cancel' hdZ
  have hsumq : X / g + Y / g = Z / g ∨ X / g + Z / g = Y / g ∨
      Y / g + Z / g = X / g := by
    rcases hsum with h | h | h
    · left
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [Nat.mul_add, hmX, hmY, hmZ]
      exact h
    · right
      left
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [Nat.mul_add, hmX, hmZ, hmY]
      exact h
    · right
      right
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [Nat.mul_add, hmY, hmZ, hmX]
      exact h
  have hscale : ∀ u v : ℕ, g * max u v = max (g * u) (g * v) := by
    intro u v
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left g h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left g h)]
  refine ⟨hg, ha, hb, hc, hcop, hsumq, ?_⟩
  rw [hscale, hscale, hmX, hmY, hmZ]

theorem abcRationals_gcd_normalized_max
    (hAbc : AbcInequalityRationals.Statement)
    (n X Y Z : ℕ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hsum : X + Y = Z ∨ X + Z = Y ∨ Y + Z = X) :
    let g := X.gcd Y
    ((max (max X Y) Z : ℕ) : ℝ) ≤
      (g : ℝ) *
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
        (n + 5) : ℝ) *
      (AbcInequalityRationals.AbcStatement.naturalRadical
        ((X / g) * (Y / g) * (Z / g)) : ℝ) ^
        ((1 : ℝ) + 1 / ((n + 5 : ℕ) + 1)) := by
  let g := X.gcd Y
  rcases natural_gcd_normalization X Y Z hX hY hZ hsum with
    ⟨hg, ha, hb, hc, hcop, hsumq, hscale⟩
  apply abcRationals_scaled_max_triple hAbc n (X / g) (Y / g) (Z / g) g
    ha hb hc hcop hsumq ((max (max X Y) Z : ℕ) : ℝ)
  exact_mod_cast hscale

theorem integer_abs_difference_sum_relation
    (u v d : ℤ) (hv : 0 ≤ v) (hrel : d = u - v) :
    |u| + v = |d| ∨ |u| + |d| = v ∨ v + |d| = |u| := by
  by_cases hu : 0 ≤ u
  · by_cases hd : 0 ≤ d
    · right
      right
      rw [abs_of_nonneg hu, abs_of_nonneg hd]
      omega
    · right
      left
      rw [abs_of_nonneg hu, abs_of_nonpos (le_of_not_ge hd)]
      omega
  · left
    have hd : d ≤ 0 := by omega
    rw [abs_of_nonpos (le_of_not_ge hu), abs_of_nonpos hd]
    omega

theorem invariant_sum_relation (W : WeierstrassCurve ℤ) :
    W.c₄.natAbs ^ 3 + W.c₆.natAbs ^ 2 = 1728 * W.Δ.natAbs ∨
    W.c₄.natAbs ^ 3 + 1728 * W.Δ.natAbs = W.c₆.natAbs ^ 2 ∨
    W.c₆.natAbs ^ 2 + 1728 * W.Δ.natAbs = W.c₄.natAbs ^ 3 := by
  have h := integer_abs_difference_sum_relation
    (W.c₄ ^ 3) (W.c₆ ^ 2) (1728 * W.Δ) (sq_nonneg W.c₆) W.c_relation
  have h4 : ((W.c₄.natAbs ^ 3 : ℕ) : ℤ) = |W.c₄| ^ 3 := by
    simp only [Nat.cast_pow, Int.natCast_natAbs]
  have h6 : ((W.c₆.natAbs ^ 2 : ℕ) : ℤ) = W.c₆ ^ 2 := by
    simp only [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hd : ((1728 * W.Δ.natAbs : ℕ) : ℤ) = 1728 * |W.Δ| := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs]
  have h1728 : |(1728 : ℤ)| = 1728 := by norm_num
  simp only [abs_pow, abs_mul, h1728] at h
  rw [← h4, ← h6, ← hd] at h
  rcases h with h | h | h
  · left
    exact_mod_cast h
  · right
    left
    exact_mod_cast h
  · right
    right
    exact_mod_cast h

theorem invariant_max_natCast_int (W : WeierstrassCurve ℤ) :
    ((max (max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2))
      (1728 * W.Δ.natAbs) : ℕ) : ℤ) =
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) := by
  simp only [Nat.cast_max, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    Int.natCast_natAbs, sq_abs]

theorem invariant_max_cast (W : WeierstrassCurve ℤ) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) =
    ((max (max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2))
      (1728 * W.Δ.natAbs) : ℕ) : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (invariant_max_natCast_int W)
  simpa only [Int.cast_natCast] using h.symm

def invariantGcd (W : WeierstrassCurve ℤ) : ℕ :=
  (W.c₄.natAbs ^ 3).gcd (W.c₆.natAbs ^ 2)

def reducedRadical (W : WeierstrassCurve ℤ) : ℕ :=
  AbcInequalityRationals.AbcStatement.naturalRadical
    ((W.c₄.natAbs ^ 3 / invariantGcd W) *
      (W.c₆.natAbs ^ 2 / invariantGcd W) *
      ((1728 * W.Δ.natAbs) / invariantGcd W))

theorem invariantGcd_pos (W : WeierstrassCurve ℤ) (h4 : W.c₄ ≠ 0) :
    0 < invariantGcd W := by
  apply Nat.gcd_pos_of_pos_left
  exact pow_pos (Int.natAbs_pos.mpr h4) _

theorem abcRationals_weierstrass_bound
    (hAbc : AbcInequalityRationals.Statement)
    (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      (invariantGcd W : ℝ) *
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
        (n + 5) : ℝ) *
      (reducedRadical W : ℝ) ^ ((1 : ℝ) + 1 / ((n + 5 : ℕ) + 1)) := by
  have hX : 0 < W.c₄.natAbs ^ 3 := pow_pos (Int.natAbs_pos.mpr h4) _
  have hY : 0 < W.c₆.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr h6) _
  have hZ : 0 < 1728 * W.Δ.natAbs :=
    mul_pos (by norm_num) (Int.natAbs_pos.mpr hΔ)
  have h := abcRationals_gcd_normalized_max hAbc n
    (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)
    hX hY hZ (invariant_sum_relation W)
  rw [invariant_max_cast W]
  simpa only [invariantGcd, reducedRadical] using h

theorem invariant_factors_le_max (W : WeierstrassCurve ℤ) :
    (((|W.c₄| : ℤ) : ℝ) ^ 3 ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ)) ∧
    (((|W.c₆| : ℤ) : ℝ) ^ 2 ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ)) := by
  have h4 : |W.c₄| ^ 3 ≤
      max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h6 : |W.c₆| ^ 2 ≤
      max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) := by
    rw [sq_abs]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  constructor
  · exact_mod_cast h4
  · exact_mod_cast h6

theorem product_le_five_sixths
    (M x y : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx3 : x ^ 3 ≤ M) (hy2 : y ^ 2 ≤ M) :
    x * y ≤ M ^ (5 / 6 : ℝ) := by
  have hxroot : x ≤ M ^ (1 / 3 : ℝ) := by
    have heq : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
      norm_num
    calc
      x = (x ^ 3) ^ (1 / 3 : ℝ) := heq.symm
      _ ≤ M ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hx 3) hx3 (by norm_num)
  have hyroot : y ≤ M ^ (1 / 2 : ℝ) := by
    have heq : (y ^ 2) ^ (1 / 2 : ℝ) = y := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy]
      norm_num
    calc
      y = (y ^ 2) ^ (1 / 2 : ℝ) := heq.symm
      _ ≤ M ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hy 2) hy2 (by norm_num)
  calc
    x * y ≤ M ^ (1 / 3 : ℝ) * M ^ (1 / 2 : ℝ) :=
      mul_le_mul hxroot hyroot hy (Real.rpow_nonneg hM.le _)
    _ = M ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hM]
      norm_num

theorem sizeRoot_master
    (ε K M g R x y : ℝ) (N : ℕ)
    (hε : 0 ≤ ε) (hd : 0 < 1 - 5 * ε) (hK : 0 ≤ K)
    (hM : 0 < M) (hg : 1 ≤ g) (hR : 0 ≤ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx3 : x ^ 3 ≤ M) (hy2 : y ^ 2 ≤ M)
    (hAbc : M ≤ g * K * R ^ (1 + ε))
    (hLocal : g * R ≤ 36 * x * y * (N : ℝ)) :
    M ≤ (SzpiroConjectureSharp.Corollaries.sizeRoot ε K N) ^ 12 := by
  let s : ℝ := (5 / 6 : ℝ) * (1 + ε)
  let t : ℝ := (1 - 5 * ε) / 6
  let Q : ℝ := K * (36 * (N : ℝ)) ^ (1 + ε)
  have hs : 0 ≤ 1 + ε := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have h36N : 0 ≤ 36 * (N : ℝ) := by positivity
  have hQ : 0 ≤ Q := mul_nonneg hK (Real.rpow_nonneg h36N _)
  have ht : 0 < t := div_pos hd (by norm_num)
  have hts : t + s = 1 := by dsimp [t, s]; ring
  have hxy := product_le_five_sixths M x y hM hx hy hx3 hy2
  have hLoc' : 36 * x * y * (N : ℝ) ≤
      (36 * (N : ℝ)) * M ^ (5 / 6 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hxy h36N]
  have hgpow : g ≤ g ^ (1 + ε) :=
    Real.self_le_rpow_of_one_le hg (by linarith)
  have hmain : M ≤ Q * M ^ s := by
    calc
      M ≤ g * K * R ^ (1 + ε) := hAbc
      _ = K * (g * R ^ (1 + ε)) := by ring
      _ ≤ K * (g ^ (1 + ε) * R ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hgpow (Real.rpow_nonneg hR _)) hK
      _ = K * (g * R) ^ (1 + ε) := by
        rw [Real.mul_rpow hg0 hR]
      _ ≤ K * (36 * x * y * (N : ℝ)) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hg0 hR) hLocal hs) hK
      _ ≤ K * ((36 * (N : ℝ)) * M ^ (5 / 6 : ℝ)) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hLoc' hs) hK
      _ = Q * M ^ s := by
        rw [Real.mul_rpow h36N (Real.rpow_nonneg hM.le _),
          ← Real.rpow_mul hM.le]
        dsimp [Q, s]
        ring
  have hfactor : M ^ t * M ^ s = M := by
    rw [← Real.rpow_add hM, hts, Real.rpow_one]
  have hsmall : M ^ t ≤ Q := by
    by_contra h
    have hlt : Q < M ^ t := lt_of_not_ge h
    have hmul := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hM s)
    rw [hfactor] at hmul
    exact (not_lt_of_ge hmain) hmul
  have hinv : 0 ≤ 1 / t := (div_pos (by norm_num) ht).le
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hM.le t) hsmall hinv
  have hcancel : (M ^ t) ^ (1 / t) = M := by
    rw [← Real.rpow_mul hM.le]
    have he : t * (1 / t) = 1 := by field_simp [ne_of_gt ht]
    rw [he, Real.rpow_one]
  rw [hcancel] at hraise
  have hQpow : Q ^ (1 / t) =
      (Q ^ (1 / (2 * (1 - 5 * ε)))) ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast (Q ^ (1 / (2 * (1 - 5 * ε)))) 12,
      ← Real.rpow_mul hQ]
    congr 1
    dsimp [t]
    field_simp [ne_of_gt hd]
    ring
  rw [hQpow] at hraise
  have hscale :
      (Q ^ (1 / (2 * (1 - 5 * ε)))) ^ (12 : ℕ) ≤
      (6 * Q ^ (1 / (2 * (1 - 5 * ε)))) ^ (12 : ℕ) := by
    rw [mul_pow]
    have hnonneg : 0 ≤ (Q ^ (1 / (2 * (1 - 5 * ε)))) ^ (12 : ℕ) :=
      pow_nonneg (Real.rpow_nonneg hQ _) 12
    nlinarith
  exact hraise.trans (by
    simpa only [SzpiroConjectureSharp.Corollaries.sizeRoot, Q] using hscale)

theorem epsilon_bounds (n : ℕ) :
    0 ≤ (1 : ℝ) / ((n + 5 : ℕ) + 1) ∧
      0 < 1 - 5 * ((1 : ℝ) / ((n + 5 : ℕ) + 1)) := by
  have hden : (0 : ℝ) < ((n + 5 : ℕ) + 1) := by positivity
  constructor
  · exact (div_pos (by norm_num) hden).le
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlt : (5 : ℝ) < ((n + 5 : ℕ) + 1) := by
      push_cast
      linarith
    have hfrac : (5 : ℝ) / ((n + 5 : ℕ) + 1) < 1 :=
      (div_lt_one hden).mpr hlt
    rw [mul_one_div]
    linarith

theorem sizeRoot_ge_six (ε K : ℝ) (N : ℕ)
    (hε : 0 ≤ ε) (hd : 0 < 1 - 5 * ε) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    6 ≤ SzpiroConjectureSharp.Corollaries.sizeRoot ε K N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbase : (1 : ℝ) ≤ 36 * (N : ℝ) := by linarith
  have hpow : (1 : ℝ) ≤ (36 * (N : ℝ)) ^ (1 + ε) :=
    Real.one_le_rpow hbase (by linarith)
  have hQ : (1 : ℝ) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
        mul_le_mul hK hpow (by norm_num) (by linarith)
  have hroot : (1 : ℝ) ≤
      (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε))) :=
    Real.one_le_rpow hQ (by positivity)
  unfold SzpiroConjectureSharp.Corollaries.sizeRoot
  linarith

theorem abcRationals_implies_overRationals_conj1_of_local_bridge
    (hAbc : AbcInequalityRationals.Statement)
    (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0)
    (hLocal : invariantGcd W * reducedRadical W ≤
      36 * W.c₄.natAbs * W.c₆.natAbs *
        SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ))
    (B : ℝ)
    (hB : B = SzpiroConjectureSharp.Corollaries.sizeRoot
      (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 := by
  let ε : ℝ := 1 / ((n + 5 : ℕ) + 1)
  let K : ℝ :=
    SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5)
  let N : ℕ :=
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ)
  let M : ℝ :=
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ)
  have hx3 : (W.c₄.natAbs : ℝ) ^ 3 ≤ M := by
    dsimp only [M]
    rw [invariant_max_cast W]
    have h : W.c₄.natAbs ^ 3 ≤
        max (max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)) (1728 * W.Δ.natAbs) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast h
  have hy2 : (W.c₆.natAbs : ℝ) ^ 2 ≤ M := by
    dsimp only [M]
    rw [invariant_max_cast W]
    have h : W.c₆.natAbs ^ 2 ≤
        max (max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)) (1728 * W.Δ.natAbs) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast h
  have hxpos : (0 : ℝ) < W.c₄.natAbs := by
    exact_mod_cast (Int.natAbs_pos.mpr h4)
  have hM : 0 < M := lt_of_lt_of_le (pow_pos hxpos 3) hx3
  have hg : (1 : ℝ) ≤ invariantGcd W := by
    exact_mod_cast (Nat.succ_le_of_lt (invariantGcd_pos W h4))
  have hLocalReal : (invariantGcd W : ℝ) * (reducedRadical W : ℝ) ≤
      36 * (W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ) * (N : ℝ) := by
    exact_mod_cast hLocal
  have hW : M ≤ (invariantGcd W : ℝ) * K * (reducedRadical W : ℝ) ^ (1 + ε) :=
    abcRationals_weierstrass_bound hAbc n W hΔ h4 h6
  have hε := epsilon_bounds n
  have h := sizeRoot_master ε K M
    (invariantGcd W : ℝ) (reducedRadical W : ℝ)
    (W.c₄.natAbs : ℝ) (W.c₆.natAbs : ℝ) N
    hε.1 hε.2 (Nat.cast_nonneg _) hM hg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx3 hy2 hW hLocalReal
  rw [hB]
  exact h

/- These are implications between natural-number valuation bounds.  They do
not establish the required caps or conductor lower bounds for a curve. -/

theorem tame_cap10_budget (A B f r : ℕ)
    (hcap : min (3 * A) (2 * B) ≤ 10) (hf : 2 ≤ f) (hr : r ≤ 1) :
    min (3 * A) (2 * B) + r ≤ A + B + f := by
  by_cases h : 3 * A ≤ 2 * B
  · rw [min_eq_left h] at hcap ⊢
    omega
  · rw [min_eq_right (by omega : 2 * B ≤ 3 * A)] at hcap ⊢
    omega

theorem wild_two_cap21_raw (A B r : ℕ)
    (hcap : min (3 * A) (2 * B) ≤ 21) (hr : r ≤ 1) :
    min (3 * A) (2 * B) + r ≤ A + B + 4 := by
  by_cases h : 3 * A ≤ 2 * B
  · rw [min_eq_left h] at hcap ⊢
    omega
  · rw [min_eq_right (by omega : 2 * B ≤ 3 * A)] at hcap ⊢
    omega

theorem wild_three_cap16_raw (A B r : ℕ)
    (hcap : min (3 * A) (2 * B) ≤ 16) (hr : r ≤ 1) :
    min (3 * A) (2 * B) + r ≤ A + B + 3 := by
  by_cases h : 3 * A ≤ 2 * B
  · rw [min_eq_left h] at hcap ⊢
    omega
  · rw [min_eq_right (by omega : 2 * B ≤ 3 * A)] at hcap ⊢
    omega

theorem wild_two_cap21_budget (A B f r : ℕ)
    (hcap : min (3 * A) (2 * B) ≤ 21) (hf : 2 ≤ f) (hr : r ≤ 1) :
    min (3 * A) (2 * B) + r ≤ A + B + f + 2 := by
  have h := wild_two_cap21_raw A B r hcap hr
  omega

theorem wild_three_cap16_budget (A B f r : ℕ)
    (hcap : min (3 * A) (2 * B) ≤ 16) (hf : 2 ≤ f) (hr : r ≤ 1) :
    min (3 * A) (2 * B) + r ≤ A + B + f + 1 := by
  have h := wild_three_cap16_raw A B r hcap hr
  omega

theorem wild_two_cap_raw_sharp :
    min (3 * (7 : ℕ)) (2 * 11) ≤ 21 ∧
    min (3 * (7 : ℕ)) (2 * 11) + 1 = 7 + 11 + 4 := by
  norm_num

theorem wild_three_cap_raw_sharp :
    min (3 * (5 : ℕ)) (2 * 8) ≤ 16 ∧
    min (3 * (5 : ℕ)) (2 * 8) + 1 = 5 + 8 + 3 := by
  norm_num

theorem cap16_does_not_imply_raw_two :
    ¬ (∀ A B : ℕ, min (3 * A) (2 * B) ≤ 16 →
      min (3 * A) (2 * B) + 1 ≤ A + B + 2) := by
  intro h
  have hh := h 5 8 (by norm_num)
  norm_num at hh

theorem conductor_one_le (E : WeierstrassCurve ℚ) :
    1 ≤ SzpiroConjectureSharp.Corollaries.ConductorCount.conductor E := by
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor
  apply one_le_finprod
  intro p
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  change 0 < (p : ℕ) ^
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent
      (E.baseChange ℚ_[p])
  exact pow_pos p.2.pos _

theorem integerConstant_one_le (n : ℕ) :
    1 ≤ SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant n := by
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant
  change 0 < 2 ^ (SzpiroConjectureSharp.AbcStatement.tower 2 (12 * n + 90))
  exact pow_pos (by norm_num) _

theorem integerConstant_one_le_real (n : ℕ) :
    (1 : ℝ) ≤
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant n : ℝ) := by
  exact_mod_cast integerConstant_one_le n

theorem extra_six_absorption_exponent_iff (ε : ℝ) (hε : ε < 1 / 5) :
    6 * (1 + ε) / (1 - 5 * ε) ≤ 12 ↔ ε ≤ 1 / 11 := by
  have hd : 0 < 1 - 5 * ε := by linarith
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

theorem extra_six_index_threshold (n : ℕ) :
    (1 : ℝ) / ((n : ℝ) + 6) ≤ 1 / 11 ↔ 5 ≤ n := by
  have hd : (0 : ℝ) < (n : ℝ) + 6 := by positivity
  rw [div_le_iff₀ hd]
  constructor
  · intro h
    have hn : (5 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hn
  · intro h
    have hn : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

def elevenAOne : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 }

theorem elevenAOne_c4 : elevenAOne.c₄ = 496 := by
  norm_num [elevenAOne, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]

theorem elevenAOne_c6 : elevenAOne.c₆ = 20008 := by
  norm_num [elevenAOne, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]

theorem elevenAOne_disc : elevenAOne.Δ = -161051 := by
  norm_num [elevenAOne, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem elevenAOne_nonsingular : elevenAOne.Δ ≠ 0 := by
  rw [elevenAOne_disc]
  norm_num

theorem elevenAOne_semistable :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ elevenAOne.Δ →
      ¬ (p : ℤ) ∣ elevenAOne.c₄ := by
  intro p hp hΔ hc
  rcases hc with ⟨u, hu⟩
  rcases hΔ with ⟨v, hv⟩
  have hp1 : (p : ℤ) ∣ 1 := by
    refine ⟨-78902 * u - 243 * v, ?_⟩
    calc
      (1 : ℤ) = -78902 * elevenAOne.c₄ - 243 * elevenAOne.Δ := by
        rw [elevenAOne_c4, elevenAOne_disc]
        norm_num
      _ = (p : ℤ) * (-78902 * u - 243 * v) := by
        rw [hu, hv]
        ring
  have hp1nat : p ∣ 1 := by exact_mod_cast hp1
  exact hp.ne_one (Nat.dvd_one.mp hp1nat)

theorem elevenAOne_gcd :
    Nat.gcd (elevenAOne.c₄.natAbs ^ 3) (elevenAOne.c₆.natAbs ^ 2) = 64 := by
  rw [elevenAOne_c4, elevenAOne_c6]
  norm_num

theorem elevenAOne_gcd_ne_one :
    Nat.gcd (elevenAOne.c₄.natAbs ^ 3) (elevenAOne.c₆.natAbs ^ 2) ≠ 1 := by
  rw [elevenAOne_gcd]
  norm_num

theorem elevenAOne_small_height :
    ((max (max (|elevenAOne.c₄| ^ 3) (elevenAOne.c₆ ^ 2))
      (1728 * |elevenAOne.Δ|) : ℤ) : ℝ) ≤ (6 : ℝ) ^ 12 := by
  rw [elevenAOne_c4, elevenAOne_c6, elevenAOne_disc]
  norm_num

theorem elevenAOne_exact_height :
    ((max (max (|elevenAOne.c₄| ^ 3) (elevenAOne.c₆ ^ 2))
      (1728 * |elevenAOne.Δ|) : ℤ) : ℝ) = 400320064 := by
  rw [elevenAOne_c4, elevenAOne_c6, elevenAOne_disc]
  norm_num

theorem elevenAOne_bound_of_six_le (B : ℝ) (hB : 6 ≤ B) :
    ((max (max (|elevenAOne.c₄| ^ 3) (elevenAOne.c₆ ^ 2))
      (1728 * |elevenAOne.Δ|) : ℤ) : ℝ) ≤ B ^ 12 := by
  calc
    _ ≤ (6 : ℝ) ^ 12 := elevenAOne_small_height
    _ ≤ B ^ 12 := by gcongr


theorem semistable_does_not_force_gcd_one :
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) ∧
      Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) ≠ 1 :=
  ⟨elevenAOne, elevenAOne_nonsingular, elevenAOne_semistable,
    elevenAOne_gcd_ne_one⟩

def semistableGcd1728 : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := -1, a₆ := 1 }

theorem semistableGcd1728_invariants :
    semistableGcd1728.c₄ = 48 ∧ semistableGcd1728.c₆ = -1080 ∧
      semistableGcd1728.Δ = -611 := by
  norm_num [semistableGcd1728, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem semistableGcd1728_semistable :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ semistableGcd1728.Δ →
      ¬ (p : ℤ) ∣ semistableGcd1728.c₄ := by
  intro p hp hΔ hc
  rcases hc with ⟨u, hu⟩
  rcases hΔ with ⟨v, hv⟩
  have hp1 : (p : ℤ) ∣ 1 := by
    refine ⟨-140 * u - 11 * v, ?_⟩
    calc
      (1 : ℤ) = -140 * semistableGcd1728.c₄ - 11 * semistableGcd1728.Δ := by
        rw [semistableGcd1728_invariants.1, semistableGcd1728_invariants.2.2]
        norm_num
      _ = (p : ℤ) * (-140 * u - 11 * v) := by
        rw [hu, hv]
        ring
  have hp1nat : p ∣ 1 := by exact_mod_cast hp1
  exact hp.ne_one (Nat.dvd_one.mp hp1nat)

theorem semistableGcd1728_gcd :
    Nat.gcd (semistableGcd1728.c₄.natAbs ^ 3)
      (semistableGcd1728.c₆.natAbs ^ 2) = 1728 := by
  rw [semistableGcd1728_invariants.1, semistableGcd1728_invariants.2.1]
  norm_num

theorem invariant_max_of_c4_zero (W : WeierstrassCurve ℤ)
    (h4 : W.c₄ = 0) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) =
      1728 * |W.Δ| := by
  have hrel := W.c_relation
  rw [h4] at hrel
  have hd : W.Δ ≤ 0 := by nlinarith [sq_nonneg W.c₆]
  have heq : W.c₆ ^ 2 = 1728 * |W.Δ| := by
    rw [abs_of_nonpos hd]
    nlinarith [hrel]
  rw [h4, heq]
  simp only [abs_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  have hh : 0 ≤ 1728 * |W.Δ| := by positivity
  rw [max_eq_right hh, max_self]

theorem invariant_max_of_c6_zero (W : WeierstrassCurve ℤ)
    (h6 : W.c₆ = 0) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) =
      1728 * |W.Δ| := by
  have hrel := congrArg abs W.c_relation
  rw [h6] at hrel
  norm_num only [zero_pow, sub_zero, abs_mul, abs_pow] at hrel
  have heq : |W.c₄| ^ 3 = 1728 * |W.Δ| := by
    exact hrel.symm
  rw [h6, heq]
  have hh : 0 ≤ 1728 * |W.Δ| := by positivity
  norm_num only [zero_pow]
  rw [max_eq_left hh, max_self]

theorem elevenAOne_overRationals_conj1
    (n : ℕ) (B : ℝ)
    (hB : B = SzpiroConjectureSharp.Corollaries.sizeRoot
      (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor
        (elevenAOne.baseChange ℚ))) :
    ((max (max (|elevenAOne.c₄| ^ 3) (elevenAOne.c₆ ^ 2))
      (1728 * |elevenAOne.Δ|) : ℤ) : ℝ) ≤ B ^ 12 := by
  have hε := epsilon_bounds n
  have hB6 : 6 ≤ B := by
    rw [hB]
    exact sizeRoot_ge_six _ _ _ hε.1 hε.2
      (integerConstant_one_le_real (n + 5))
      (conductor_one_le (elevenAOne.baseChange ℚ))
  exact elevenAOne_bound_of_six_le B hB6

end DirectArrowW9

#print axioms DirectArrowW9.isTateForm_typeI_disc_ne_zero
#print axioms DirectArrowW9.isTateForm_typeI_valuation
#print axioms DirectArrowW9.conductorExponent_add_component_le_iff
#print axioms DirectArrowW9.conductorExponent_add_component_le_of_component_le
#print axioms DirectArrowW9.conductorExponent_add_component_le_typeI
#print axioms DirectArrowW9.conductorExponent_add_component_le_typeII
#print axioms DirectArrowW9.singular_ogg_bound_iff_component_one
#print axioms DirectArrowW9.wildStarTwo_disc_identity
#print axioms DirectArrowW9.wildStarTwo_kernel_mod_four
#print axioms DirectArrowW9.wildStarTwo_integral_disc_ne_zero
#print axioms DirectArrowW9.abcTower_eq_szpiroTower
#print axioms DirectArrowW9.abcRationals_ordered_triple
#print axioms DirectArrowW9.abcRationals_max_triple
#print axioms DirectArrowW9.abcRationals_scaled_max_triple
#print axioms DirectArrowW9.natural_gcd_normalization
#print axioms DirectArrowW9.abcRationals_gcd_normalized_max
#print axioms DirectArrowW9.integer_abs_difference_sum_relation
#print axioms DirectArrowW9.invariant_sum_relation
#print axioms DirectArrowW9.invariant_max_natCast_int
#print axioms DirectArrowW9.invariant_max_cast
#print axioms DirectArrowW9.invariantGcd_pos
#print axioms DirectArrowW9.abcRationals_weierstrass_bound
#print axioms DirectArrowW9.invariant_factors_le_max
#print axioms DirectArrowW9.product_le_five_sixths
#print axioms DirectArrowW9.sizeRoot_master
#print axioms DirectArrowW9.epsilon_bounds
#print axioms DirectArrowW9.sizeRoot_ge_six
#print axioms DirectArrowW9.abcRationals_implies_overRationals_conj1_of_local_bridge
#print axioms DirectArrowW9.tame_cap10_budget
#print axioms DirectArrowW9.wild_two_cap21_raw
#print axioms DirectArrowW9.wild_three_cap16_raw
#print axioms DirectArrowW9.wild_two_cap21_budget
#print axioms DirectArrowW9.wild_three_cap16_budget
#print axioms DirectArrowW9.wild_two_cap_raw_sharp
#print axioms DirectArrowW9.wild_three_cap_raw_sharp
#print axioms DirectArrowW9.cap16_does_not_imply_raw_two
#print axioms DirectArrowW9.conductor_one_le
#print axioms DirectArrowW9.integerConstant_one_le
#print axioms DirectArrowW9.integerConstant_one_le_real
#print axioms DirectArrowW9.extra_six_absorption_exponent_iff
#print axioms DirectArrowW9.extra_six_index_threshold
#print axioms DirectArrowW9.elevenAOne_c4
#print axioms DirectArrowW9.elevenAOne_c6
#print axioms DirectArrowW9.elevenAOne_disc
#print axioms DirectArrowW9.elevenAOne_nonsingular
#print axioms DirectArrowW9.elevenAOne_semistable
#print axioms DirectArrowW9.elevenAOne_gcd
#print axioms DirectArrowW9.elevenAOne_gcd_ne_one
#print axioms DirectArrowW9.elevenAOne_small_height
#print axioms DirectArrowW9.elevenAOne_exact_height
#print axioms DirectArrowW9.elevenAOne_bound_of_six_le
#print axioms DirectArrowW9.semistable_does_not_force_gcd_one
#print axioms DirectArrowW9.semistableGcd1728_invariants
#print axioms DirectArrowW9.semistableGcd1728_semistable
#print axioms DirectArrowW9.semistableGcd1728_gcd
#print axioms DirectArrowW9.invariant_max_of_c4_zero
#print axioms DirectArrowW9.invariant_max_of_c6_zero
#print axioms DirectArrowW9.elevenAOne_overRationals_conj1
