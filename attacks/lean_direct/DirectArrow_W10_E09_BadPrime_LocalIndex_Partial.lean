import SzpiroConjectureSharp
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
W10-10: checked local model classes and the conditional Tamagawa estimate.
The unrestricted BadIndexGoal is not proved or declared as a theorem here.
The two-label bound applies to the explicitly stated normalized coefficients.
Index-one unit-change transport uses absence of integral singular lifts.
-/

namespace W1010
theorem index_le_of_representatives {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    {m : ℕ} (rep : Fin m → G) (cover : ∀ P, ∃ i, P - rep i ∈ H) :
    H.index ≤ m := by
  let f : Fin m → G ⧸ H := fun i => QuotientAddGroup.mk (rep i)
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨i, hi⟩ := cover P
    exact ⟨i, (QuotientAddGroup.eq_iff_sub_mem.mpr hi).symm⟩
  rw [AddSubgroup.index_eq_card]
  simpa using Nat.card_le_card_of_surjective f hs
theorem index_le_of_labels {G L : Type*} [AddCommGroup G] [Finite L]
    (H : AddSubgroup G) (label : G → L)
    (same : ∀ P Q, label P = label Q → P - Q ∈ H) : H.index ≤ Nat.card L := by
  rw [AddSubgroup.index_eq_card]
  let f : G ⧸ H → L := fun q => label q.out
  apply Nat.card_le_card_of_injective f
  intro q q' he
  have h : (QuotientAddGroup.mk q.out : G ⧸ H) = QuotientAddGroup.mk q'.out :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (same _ _ he)
  exact q.out_eq.symm.trans (h.trans q'.out_eq)

open SzpiroConjectureSharp.Corollaries
variable {p : ℕ} [Fact p.Prime]

theorem norm_y_le_one_of_equation (W : WeierstrassCurve ℤ_[p])
    {x y : ℚ_[p]} (he : (W.baseChange ℚ_[p]).toAffine.Equation x y)
    (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  let X : ℤ_[p] := ⟨x, hx⟩
  let A : ℤ_[p] := W.a₁ * X + W.a₃
  let R : ℤ_[p] := X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆
  have hE : y ^ 2 + (A : ℚ_[p]) * y = (R : ℚ_[p]) := by
    have hA : (A : ℚ_[p]) = (W.a₁ : ℚ_[p]) * x + (W.a₃ : ℚ_[p]) := rfl
    have hR : (R : ℚ_[p]) =
        x ^ 3 + (W.a₂ : ℚ_[p]) * x ^ 2 + (W.a₄ : ℚ_[p]) * x + (W.a₆ : ℚ_[p]) := rfl
    rw [hA, hR]
    have he' := (WeierstrassCurve.Affine.equation_iff _ _).mp he
    change y ^ 2 + (W.a₁ : ℚ_[p]) * x * y + (W.a₃ : ℚ_[p]) * y =
      x ^ 3 + (W.a₂ : ℚ_[p]) * x ^ 2 + (W.a₄ : ℚ_[p]) * x + (W.a₆ : ℚ_[p]) at he'
    simpa only [add_mul, add_assoc] using he'
  by_contra hy'
  have hy : 1 < ‖y‖ := lt_of_not_ge hy'
  have hAy : ‖(A : ℚ_[p]) * y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg y) A.property
  have hsq : ‖y‖ < ‖y ^ 2‖ := by
    rw [norm_pow]
    nlinarith
  have hn : ‖y ^ 2 + (A : ℚ_[p]) * y‖ = ‖y ^ 2‖ := by
    rw [Padic.add_eq_max_of_ne (ne_of_gt (hAy.trans_lt hsq)),
      max_eq_left (hAy.trans hsq.le)]
  have hR : ‖(R : ℚ_[p])‖ ≤ 1 := R.property
  rw [← hE, hn, norm_pow] at hR
  nlinarith

theorem square_dvd_disc_of_singular_affine_point_mod
    {R : Type*} [CommRing R] (W : WeierstrassCurve R) (q x y : R)
    (hcurve : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    (hy : q ∣ 2 * y + W.a₁ * x + W.a₃)
    (hx : q ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) :
    q ^ 2 ∣ W.Δ := by
  rcases hy with ⟨u, hu⟩
  rcases hx with ⟨v, hv⟩
  have ha₆ : W.a₆ = y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      x ^ 3 - W.a₂ * x ^ 2 - W.a₄ * x := by
    linear_combination -hcurve
  have ha₃ : W.a₃ = q * u - 2 * y - W.a₁ * x := by
    linear_combination hu
  have ha₄ : W.a₄ = W.a₁ * y - 3 * x ^ 2 - 2 * W.a₂ * x - q * v := by
    linear_combination -hv
  refine ⟨-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 2 *
      ((W.a₂ + 3 * x) * u ^ 2 + W.a₁ * u * v - v ^ 2) -
      8 * q * (W.a₁ * u - 2 * v) ^ 3 - 27 * q ^ 2 * u ^ 4 +
      9 * q * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) *
        (W.a₁ * u - 2 * v) * u ^ 2, ?_⟩
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [ha₆, ha₃, ha₄]
  ring

theorem index_one_of_not_sq_dvd (W : WeierstrassCurve ℤ_[p])
    (hΔ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.Δ) : localIndex W = 1 := by
  have hall : nonsingularPoints W = Set.univ := by
    apply Set.eq_univ_of_forall
    intro P x y h _ hs
    let X : ℤ_[p] := ⟨x, hs.1⟩
    let Y : ℤ_[p] := ⟨y, norm_y_le_one_of_equation W h.1 hs.1⟩
    have he : W.toAffine.Equation X Y :=
      (WeierstrassCurve.Affine.map_equation W
        (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp h.1
    exact hΔ (square_dvd_disc_of_singular_affine_point_mod W p X Y
      ((WeierstrassCurve.Affine.equation_iff X Y).mp he)
      ((PadicInt.norm_lt_one_iff_dvd _).mp hs.2.1)
      ((PadicInt.norm_lt_one_iff_dvd _).mp hs.2.2))
  simp [localIndex, hall]

abbrev BadIndexGoal : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W →
    ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
      SzpiroConjectureSharp.Corollaries.localIndex (W.baseChange ℤ_[p]) ≤
        W.Δ.natAbs.factorization p
end W1010

namespace W1010
open SzpiroConjectureSharp.Corollaries
variable {p : ℕ} [Fact p.Prime]

theorem zero_mem_nonsingularPoints (W : WeierstrassCurve ℤ_[p]) :
    (WeierstrassCurve.Affine.Point.zero : (W.baseChange ℚ_[p]).toAffine.Point) ∈
      nonsingularPoints W := by
  intro x y h he
  cases he

theorem some_mem_nonsingularPoints_iff (W : WeierstrassCurve ℤ_[p])
    (x y : ℚ_[p]) (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.Point.some x y h ∈ nonsingularPoints W ↔
      ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
        ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1) := by
  constructor
  · intro hS
    exact hS x y h rfl
  · intro hs x' y' h' he
    cases he
    exact hs

theorem some_mem_of_nonintegral_x (W : WeierstrassCurve ℤ_[p])
    (x y : ℚ_[p]) (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y)
    (hx : ¬ ‖x‖ ≤ 1) :
    WeierstrassCurve.Affine.Point.some x y h ∈ nonsingularPoints W := by
  rw [some_mem_nonsingularPoints_iff]
  exact fun hs => hx hs.1

theorem integral_some_mem_iff_reduction_nonsingular (W : WeierstrassCurve ℤ_[p])
    (X Y : ℤ_[p])
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular (X : ℚ_[p]) (Y : ℚ_[p])) :
    WeierstrassCurve.Affine.Point.some (X : ℚ_[p]) (Y : ℚ_[p]) h ∈
      nonsingularPoints W ↔
    (W.map PadicInt.toZMod).toAffine.Nonsingular
      (PadicInt.toZMod X) (PadicInt.toZMod Y) := by
  have he : W.toAffine.Equation X Y :=
    (WeierstrassCurve.Affine.map_equation W
      (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp h.1
  have her : (W.map PadicInt.toZMod).toAffine.Equation
      (PadicInt.toZMod X) (PadicInt.toZMod Y) := he.map PadicInt.toZMod
  have hz (a : ℤ_[p]) : PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hn (a : ℤ_[p]) : ‖(a : ℚ_[p])‖ < 1 ↔ PadicInt.toZMod a = 0 := by
    exact (PadicInt.norm_lt_one_iff_dvd a).trans (hz a).symm
  rw [some_mem_nonsingularPoints_iff,
    WeierstrassCurve.Affine.nonsingular_iff']
  simp only [X.property, true_and, her]
  change ¬ (‖((2 * Y + W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ < 1 ∧
      ‖((W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄) : ℤ_[p]) : ℚ_[p])‖ < 1) ↔ _
  rw [hn, hn]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  tauto

end W1010

namespace W1010
open SzpiroConjectureSharp.Corollaries
variable {p : ℕ} [Fact p.Prime]

theorem padic_pow_dvd_disc_iff (W : WeierstrassCurve ℤ) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ (W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ^ n ∣ W.Δ := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  exact PadicInt.pow_p_dvd_int_iff (p := p) n W.Δ

theorem index_one_of_good_prime (W : WeierstrassCurve ℤ)
    (hgood : ¬ (p : ℤ) ∣ W.Δ) : localIndex (W.baseChange ℤ_[p]) = 1 := by
  apply index_one_of_not_sq_dvd
  intro h
  have h' := (padic_pow_dvd_disc_iff W 2).mp h
  exact hgood ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans h')

theorem index_one_of_ord_le_one (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hord : W.Δ.natAbs.factorization p ≤ 1) :
    localIndex (W.baseChange ℤ_[p]) = 1 := by
  apply index_one_of_not_sq_dvd
  intro h
  have h' := (padic_pow_dvd_disc_iff W 2).mp h
  have hn : p ^ 2 ∣ W.Δ.natAbs := by
    exact Int.natCast_dvd.mp (by simpa using h')
  have htwo := (Fact.out : p.Prime).pow_dvd_iff_le_factorization
    (show W.Δ.natAbs ≠ 0 from Int.natAbs_ne_zero.mpr hΔ) |>.mp hn
  omega

theorem badPrime_localIndex_le_ord_of_ord_le_one (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (hord : W.Δ.natAbs.factorization p ≤ 1) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  rw [index_one_of_ord_le_one W hΔ hord]
  exact (Fact.out : p.Prime).factorization_pos_of_dvd
    (Int.natAbs_ne_zero.mpr hΔ) (Int.natCast_dvd.mp hbad)

end W1010

namespace W1010

/-- A cuspidal cubic with its cusp at the origin has no other singular point,
including in characteristics two and three. -/
theorem cusp_singular_coordinates {K : Type*} [Field K]
    (a₁ a₂ x y : K)
    (hb : a₁ ^ 2 + 4 * a₂ = 0)
    (he : y ^ 2 + a₁ * x * y = x ^ 3 + a₂ * x ^ 2)
    (hy : 2 * y + a₁ * x = 0)
    (hx : a₁ * y - (3 * x ^ 2 + 2 * a₂ * x) = 0) :
    x = 0 ∧ y = 0 := by
  by_cases h2 : (2 : K) = 0
  · have ha₁sq : a₁ ^ 2 = 0 := by
      linear_combination hb - (2 * a₂) * h2
    have ha₁ : a₁ = 0 := eq_zero_of_pow_eq_zero ha₁sq
    have hxsq : x ^ 2 = 0 := by
      linear_combination -hx + y * ha₁ - (x ^ 2 + a₂ * x) * h2
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero hxsq
    refine ⟨hx0, ?_⟩
    have hysq : y ^ 2 = 0 := by simpa [hx0] using he
    exact eq_zero_of_pow_eq_zero hysq
  · have hx3 : 4 * x ^ 3 = 0 := by
      linear_combination -4 * he + (2 * y + a₁ * x) * hy - x ^ 2 * hb
    have h4 : (4 : K) ≠ 0 := by
      have h : (2 : K) * 2 ≠ 0 := mul_ne_zero h2 h2
      norm_num at h ⊢
      exact h
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx3).resolve_left h4)
    refine ⟨hx0, ?_⟩
    have h2y : 2 * y = 0 := by simpa [hx0] using hy
    exact (mul_eq_zero.mp h2y).resolve_left h2

open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount
variable {p : ℕ} [Fact p.Prime]

theorem padic_toZMod_eq_zero_iff_dvd (a : ℤ_[p]) :
    PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

/-- An integral point reducing to the singular point of a cusp chart reduces
 to the origin, without a restriction on the residue characteristic. -/
theorem cusp_integral_singular_coordinates (W : WeierstrassCurve ℤ_[p])
    (hc : HasCuspAtOrigin W) (X Y : ℤ_[p])
    (he : W.toAffine.Equation X Y)
    (hs : (p : ℤ_[p]) ∣ 2 * Y + W.a₁ * X + W.a₃ ∧
      (p : ℤ_[p]) ∣ W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) :
    (p : ℤ_[p]) ∣ X ∧ (p : ℤ_[p]) ∣ Y := by
  have ha₃ := (padic_toZMod_eq_zero_iff_dvd W.a₃).mpr hc.1
  have ha₄ := (padic_toZMod_eq_zero_iff_dvd W.a₄).mpr hc.2.1
  have ha₆ := (padic_toZMod_eq_zero_iff_dvd W.a₆).mpr hc.2.2.1
  have hb₂ := (padic_toZMod_eq_zero_iff_dvd W.b₂).mpr hc.2.2.2
  have hf₁ := (padic_toZMod_eq_zero_iff_dvd _).mpr hs.1
  have hf₂ := (padic_toZMod_eq_zero_iff_dvd _).mpr hs.2
  have heq := congrArg (PadicInt.toZMod (p := p))
    ((WeierstrassCurve.Affine.equation_iff X Y).mp he)
  simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat] at hb₂
  simp only [map_add, map_mul, map_pow, ha₃, ha₄, ha₆, zero_mul, add_zero] at heq
  simp only [map_add, map_mul, map_ofNat, ha₃, add_zero] at hf₁
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, ha₄, add_zero] at hf₂
  obtain ⟨hx0, hy0⟩ := cusp_singular_coordinates _ _ _ _ hb₂ heq hf₁ hf₂
  have hxp := (padic_toZMod_eq_zero_iff_dvd X).mp hx0
  have hyp := (padic_toZMod_eq_zero_iff_dvd Y).mp hy0
  exact ⟨hxp, hyp⟩

/-- A point on a literal type-II chart cannot reduce to its cusp. -/
theorem typeII_no_singular_integral_point (W : WeierstrassCurve ℤ_[p])
    (hII : IsTateForm W .typeII) (X Y : ℤ_[p])
    (he : W.toAffine.Equation X Y) :
    ¬ ((p : ℤ_[p]) ∣ 2 * Y + W.a₁ * X + W.a₃ ∧
      (p : ℤ_[p]) ∣ W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) := by
  intro hs
  obtain ⟨hxp, hyp⟩ := cusp_integral_singular_coordinates W hII.1 X Y he hs
  rcases hxp with ⟨x, hx⟩
  rcases hyp with ⟨y, hy⟩
  rcases hII.1.1 with ⟨a₃, h₃⟩
  rcases hII.1.2.1 with ⟨a₄, h₄⟩
  apply hII.2
  refine ⟨y ^ 2 + W.a₁ * x * y + a₃ * y - (p : ℤ_[p]) * x ^ 3 -
    W.a₂ * x ^ 2 - a₄ * x, ?_⟩
  have hE := (WeierstrassCurve.Affine.equation_iff X Y).mp he
  rw [hx, hy, h₃, h₄] at hE
  linear_combination -hE

/-- The archive's literal nonsingular-reduction subgroup is the whole point
 group on every type-II chart, in all residue characteristics. -/
theorem index_one_of_typeII (W : WeierstrassCurve ℤ_[p])
    (hII : IsTateForm W .typeII) : localIndex W = 1 := by
  have hall : nonsingularPoints W = Set.univ := by
    apply Set.eq_univ_of_forall
    intro P x y h _ hs
    let X : ℤ_[p] := ⟨x, hs.1⟩
    let Y : ℤ_[p] := ⟨y, norm_y_le_one_of_equation W h.1 hs.1⟩
    have he : W.toAffine.Equation X Y :=
      (WeierstrassCurve.Affine.map_equation W
        (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp h.1
    exact typeII_no_singular_integral_point W hII X Y he
      ⟨(PadicInt.norm_lt_one_iff_dvd _).mp hs.2.1,
        (PadicInt.norm_lt_one_iff_dvd _).mp hs.2.2⟩
  simp [localIndex, hall]

end W1010

namespace W1010
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount
variable {p : ℕ} [Fact p.Prime]

/-- A normalized additive chart whose residual quadratic has no rational root
 has no integral point reducing to the cusp. -/
theorem quadratic_no_root_no_singular_integral_point
    (W : WeierstrassCurve ℤ_[p]) (a₃ a₆ : ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ W.a₁) (ha₂ : (p : ℤ_[p]) ∣ W.a₂)
    (ha₃ : W.a₃ = (p : ℤ_[p]) * a₃) (ha₄ : (p : ℤ_[p]) ^ 2 ∣ W.a₄)
    (ha₆ : W.a₆ = (p : ℤ_[p]) ^ 2 * a₆)
    (hnr : ∀ z : ZMod p, z ^ 2 + PadicInt.toZMod a₃ * z ≠ PadicInt.toZMod a₆)
    (X Y : ℤ_[p]) (he : W.toAffine.Equation X Y) :
    ¬ ((p : ℤ_[p]) ∣ 2 * Y + W.a₁ * X + W.a₃ ∧
      (p : ℤ_[p]) ∣ W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) := by
  intro hs
  have hc : HasCuspAtOrigin W := by
    refine ⟨⟨a₃, ha₃⟩, ?_, ?_, ?_⟩
    · exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) ha₄
    · rw [ha₆]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    · dsimp [WeierstrassCurve.b₂]
      rw [pow_two]
      exact dvd_add (dvd_mul_of_dvd_left ha₁ _) (dvd_mul_of_dvd_right ha₂ _)
  obtain ⟨hxp, hyp⟩ := cusp_integral_singular_coordinates W hc X Y he hs
  rcases hxp with ⟨x, hx⟩
  rcases hyp with ⟨y, hy⟩
  rcases ha₁ with ⟨a₁, h₁⟩
  rcases ha₂ with ⟨a₂, h₂⟩
  rcases ha₄ with ⟨a₄, h₄⟩
  have hE := (WeierstrassCurve.Affine.equation_iff X Y).mp he
  rw [hx, hy, h₁, h₂, ha₃, h₄, ha₆] at hE
  have hscaled : (p : ℤ_[p]) ^ 2 *
      (y ^ 2 + (p : ℤ_[p]) * a₁ * x * y + a₃ * y) =
      (p : ℤ_[p]) ^ 2 *
        ((p : ℤ_[p]) * x ^ 3 + (p : ℤ_[p]) * a₂ * x ^ 2 +
          (p : ℤ_[p]) * a₄ * x + a₆) := by
    linear_combination hE
  have hcanc := mul_left_cancel₀ (pow_ne_zero 2 (NeZero.ne (p : ℤ_[p]))) hscaled
  have hres := congrArg (PadicInt.toZMod (p := p)) hcanc
  simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_self,
    zero_mul, zero_add, add_zero] at hres
  exact hnr _ hres

theorem index_one_of_quadratic_no_root
    (W : WeierstrassCurve ℤ_[p]) (a₃ a₆ : ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ W.a₁) (ha₂ : (p : ℤ_[p]) ∣ W.a₂)
    (ha₃ : W.a₃ = (p : ℤ_[p]) * a₃) (ha₄ : (p : ℤ_[p]) ^ 2 ∣ W.a₄)
    (ha₆ : W.a₆ = (p : ℤ_[p]) ^ 2 * a₆)
    (hnr : ∀ z : ZMod p, z ^ 2 + PadicInt.toZMod a₃ * z ≠ PadicInt.toZMod a₆) :
    localIndex W = 1 := by
  have hall : nonsingularPoints W = Set.univ := by
    apply Set.eq_univ_of_forall
    intro P x y h _ hs
    let X : ℤ_[p] := ⟨x, hs.1⟩
    let Y : ℤ_[p] := ⟨y, norm_y_le_one_of_equation W h.1 hs.1⟩
    have he : W.toAffine.Equation X Y :=
      (WeierstrassCurve.Affine.map_equation W
        (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp h.1
    exact quadratic_no_root_no_singular_integral_point W a₃ a₆
      ha₁ ha₂ ha₃ ha₄ ha₆ hnr X Y he
      ⟨(PadicInt.norm_lt_one_iff_dvd _).mp hs.2.1,
        (PadicInt.norm_lt_one_iff_dvd _).mp hs.2.2⟩
  simp [localIndex, hall]

/-- The example whose residual quadratic is `Y² - 2` over `ZMod 5`. -/
theorem index_one_mordell50_at_five [Fact (Nat.Prime 5)] :
    localIndex (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 50 } :
      WeierstrassCurve ℤ).baseChange ℤ_[5]) = 1 := by
  apply index_one_of_quadratic_no_root _ 0 2
  · simp
  · simp
  · simp
  · simp
  · norm_num
  · intro z
    simp only [map_zero, map_ofNat, zero_mul, add_zero]
    fin_cases z <;> decide +revert

end W1010

namespace W1010
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries

def changeX {R : Type*} [CommRing R] (C : VariableChange R) (x : R) : R :=
  (C.u : R) ^ 2 * x + C.r

def changeY {R : Type*} [CommRing R] (C : VariableChange R) (x y : R) : R :=
  (C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t

theorem translate_unitChange {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) (x y : R) :
    (VariableChange.mk 1 x 0 y) • (C • W) =
      (VariableChange.mk C.u 0 C.s 0) •
        ((VariableChange.mk 1 (changeX C x) 0 (changeY C x y)) • W) := by
  rw [← mul_smul, ← mul_smul]
  congr 1
  ext <;> simp only [VariableChange.mul_def, changeX, changeY, Units.val_one,
    one_mul, mul_one, one_pow, zero_add, add_zero, mul_zero] <;> ring

theorem equation_unitChange_iff {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) (x y : R) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (changeX C x) (changeY C x y) := by
  rw [Affine.equation_iff_variableChange x y,
    Affine.equation_iff_variableChange (changeX C x) (changeY C x y),
    translate_unitChange, Affine.equation_zero, Affine.equation_zero]
  generalize (VariableChange.mk 1 (changeX C x) 0 (changeY C x y)) • W = V
  simp only [variableChange_a₆, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), add_zero, sub_zero]
  exact ((C.u⁻¹).isUnit.pow 6).mul_right_eq_zero

theorem partials_dvd_iff_translation {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (q x y : R) :
    (q ∣ 2 * y + W.a₁ * x + W.a₃ ∧
      q ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ↔
      (q ∣ ((VariableChange.mk 1 x 0 y) • W).a₃ ∧
        q ∣ ((VariableChange.mk 1 x 0 y) • W).a₄) := by
  have h3 : ((VariableChange.mk 1 x 0 y) • W).a₃ =
      2 * y + W.a₁ * x + W.a₃ := by
    simp only [variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    ring
  have h4 : ((VariableChange.mk 1 x 0 y) • W).a₄ =
      -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by
    simp only [variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul]
    ring
  rw [h3, h4, dvd_neg]

theorem partials_dvd_unitChange_iff {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) (q x y : R) :
    (q ∣ 2 * y + (C • W).a₁ * x + (C • W).a₃ ∧
      q ∣ (C • W).a₁ * y - (3 * x ^ 2 + 2 * (C • W).a₂ * x + (C • W).a₄)) ↔
    (q ∣ 2 * changeY C x y + W.a₁ * changeX C x + W.a₃ ∧
      q ∣ W.a₁ * changeY C x y -
        (3 * changeX C x ^ 2 + 2 * W.a₂ * changeX C x + W.a₄)) := by
  rw [partials_dvd_iff_translation (C • W) q x y,
    partials_dvd_iff_translation W q (changeX C x) (changeY C x y),
    translate_unitChange]
  generalize (VariableChange.mk 1 (changeX C x) 0 (changeY C x y)) • W = V
  simp only [variableChange_a₃, variableChange_a₄, zero_mul, mul_zero, add_zero,
    sub_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [((C.u⁻¹).isUnit.pow 3).dvd_mul_left, ((C.u⁻¹).isUnit.pow 4).dvd_mul_left]
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨h3, by simpa only [sub_add_cancel] using h4.add (h3.mul_left C.s)⟩
  · rintro ⟨h3, h4⟩
    exact ⟨h3, h4.sub (h3.mul_left C.s)⟩


theorem nonsingular_unitChange_iff {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) (x y : R) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular (changeX C x) (changeY C x y) := by
  have hp := partials_dvd_unitChange_iff W C 0 x y
  simp only [zero_dvd_iff] at hp
  rw [Affine.nonsingular_iff' x y,
    Affine.nonsingular_iff' (changeX C x) (changeY C x y)]
  have he := equation_unitChange_iff W C x y
  tauto

def pointUnitChange {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) :
    (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (changeX C x) (changeY C x y)
      ((nonsingular_unitChange_iff W C x y).mp h)

theorem pointUnitChange_zero {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) :
    pointUnitChange W C .zero = .zero := rfl

theorem pointUnitChange_some {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) (x y : R)
    (h : (C • W).toAffine.Nonsingular x y) :
    pointUnitChange W C (.some x y h) =
      .some (changeX C x) (changeY C x y)
        ((nonsingular_unitChange_iff W C x y).mp h) := rfl

theorem changeX_inv {R : Type*} [CommRing R]
    (C : VariableChange R) (x : R) :
    changeX C⁻¹ (changeX C x) = x := by
  simp only [changeX, VariableChange.inv_def]
  calc
    _ = ((↑C.u⁻¹ : R) * (C.u : R)) ^ 2 * x := by ring
    _ = x := by simp

theorem changeY_inv {R : Type*} [CommRing R]
    (C : VariableChange R) (x y : R) :
    changeY C⁻¹ (changeX C x) (changeY C x y) = y := by
  simp only [changeX, changeY, VariableChange.inv_def]
  calc
    _ = ((↑C.u⁻¹ : R) * (C.u : R)) ^ 3 * y := by ring
    _ = y := by simp

def NoSingularIntegralPoint {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) : Prop :=
  ∀ x y : ℤ_[p], W.toAffine.Equation x y →
    ¬ ((p : ℤ_[p]) ∣ 2 * y + W.a₁ * x + W.a₃ ∧
      (p : ℤ_[p]) ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄))

theorem noSingularIntegralPoint_unitChange {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (h : NoSingularIntegralPoint W) : NoSingularIntegralPoint (C • W) := by
  intro x y he hs
  exact h (changeX C x) (changeY C x y)
    ((equation_unitChange_iff W C x y).mp he)
    ((partials_dvd_unitChange_iff W C p x y).mp hs)

theorem noSingularIntegralPoint_unitChange_iff {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]) :
    NoSingularIntegralPoint (C • W) ↔ NoSingularIntegralPoint W := by
  constructor
  · intro h
    have ht := noSingularIntegralPoint_unitChange (C • W) C⁻¹ h
    simpa only [inv_smul_smul] using ht
  · exact noSingularIntegralPoint_unitChange W C

theorem nonsingularPoints_eq_univ_of_noSingularIntegralPoint {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : NoSingularIntegralPoint W) :
    nonsingularPoints W = Set.univ := by
  apply Set.eq_univ_of_forall
  intro P x y hxy _ hs
  let X : ℤ_[p] := ⟨x, hs.1⟩
  let Y : ℤ_[p] := ⟨y, norm_y_le_one_of_equation W hxy.1 hs.1⟩
  have he : W.toAffine.Equation X Y :=
    (WeierstrassCurve.Affine.map_equation W
      (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp hxy.1
  exact h X Y he ⟨(PadicInt.norm_lt_one_iff_dvd _).mp hs.2.1,
    (PadicInt.norm_lt_one_iff_dvd _).mp hs.2.2⟩

theorem index_one_of_noSingularIntegralPoint {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (h : NoSingularIntegralPoint W) :
    localIndex W = 1 := by
  simp [localIndex, nonsingularPoints_eq_univ_of_noSingularIntegralPoint W h]


theorem index_one_of_unit_typeII {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (hII : ConductorCount.IsTateForm (C • W) .typeII) :
    localIndex W = 1 := by
  apply index_one_of_noSingularIntegralPoint W
  apply (noSingularIntegralPoint_unitChange_iff W C).mp
  exact typeII_no_singular_integral_point (C • W) hII

theorem index_one_of_exists_unit_typeII {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p])
    (hII : ∃ C : VariableChange ℤ_[p], ConductorCount.IsTateForm (C • W) .typeII) :
    localIndex W = 1 := by
  obtain ⟨C, hC⟩ := hII
  exact index_one_of_unit_typeII W C hC


theorem index_one_of_unit_quadratic_no_root {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]) (a₃ a₆ : ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ (C • W).a₁)
    (ha₂ : (p : ℤ_[p]) ∣ (C • W).a₂)
    (ha₃ : (C • W).a₃ = (p : ℤ_[p]) * a₃)
    (ha₄ : (p : ℤ_[p]) ^ 2 ∣ (C • W).a₄)
    (ha₆ : (C • W).a₆ = (p : ℤ_[p]) ^ 2 * a₆)
    (hnr : ∀ z : ZMod p, z ^ 2 + PadicInt.toZMod a₃ * z ≠ PadicInt.toZMod a₆) :
    localIndex W = 1 := by
  apply index_one_of_noSingularIntegralPoint W
  apply (noSingularIntegralPoint_unitChange_iff W C).mp
  exact quadratic_no_root_no_singular_integral_point
    (C • W) a₃ a₆ ha₁ ha₂ ha₃ ha₄ ha₆ hnr

end W1010

namespace W1010
open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries

theorem changeX_map {R A : Type*} [CommRing R] [CommRing A]
    (C : VariableChange R) (f : R →+* A) (x : R) :
    changeX (C.map f) (f x) = f (changeX C x) := by
  simp only [changeX, VariableChange.map, Units.coe_map, MonoidHom.coe_coe,
    map_add, map_mul, map_pow]

theorem changeY_map {R A : Type*} [CommRing R] [CommRing A]
    (C : VariableChange R) (f : R →+* A) (x y : R) :
    changeY (C.map f) (f x) (f y) = f (changeY C x y) := by
  simp only [changeY, VariableChange.map, Units.coe_map, MonoidHom.coe_coe,
    map_add, map_mul, map_pow]

variable {p : ℕ} [Fact p.Prime]

theorem changeX_norm_le_one (C : VariableChange ℤ_[p])
    (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖changeX (C.map PadicInt.Coe.ringHom) x‖ ≤ 1 := by
  let X : ℤ_[p] := ⟨x, hx⟩
  exact (changeX C X).property

theorem changeX_norm_le_one_iff (C : VariableChange ℤ_[p]) (x : ℚ_[p]) :
    ‖changeX (C.map PadicInt.Coe.ringHom) x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro hx
    have hi := changeX_norm_le_one C⁻¹ (changeX (C.map PadicInt.Coe.ringHom) x) hx
    have hm : (C⁻¹).map PadicInt.Coe.ringHom =
        (C.map PadicInt.Coe.ringHom)⁻¹ :=
      map_inv (VariableChange.mapHom PadicInt.Coe.ringHom) C
    rw [hm, changeX_inv] at hi
    exact hi
  · exact changeX_norm_le_one C x

theorem reduction_nonsingular_unitChange_iff
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]) (X Y : ℤ_[p]) :
    ((C • W).map PadicInt.toZMod).toAffine.Nonsingular
      (PadicInt.toZMod X) (PadicInt.toZMod Y) ↔
    (W.map PadicInt.toZMod).toAffine.Nonsingular
      (PadicInt.toZMod (changeX C X)) (PadicInt.toZMod (changeY C X Y)) := by
  rw [← map_variableChange]
  exact (nonsingular_unitChange_iff (W.map PadicInt.toZMod)
    (C.map PadicInt.toZMod) (PadicInt.toZMod X) (PadicInt.toZMod Y)).trans
      (by rw [changeX_map, changeY_map])

theorem some_unitChange_mem_iff (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) (x y : ℚ_[p])
    (h : ((C • W).baseChange ℚ_[p]).toAffine.Nonsingular x y)
    (h' : (W.baseChange ℚ_[p]).toAffine.Nonsingular
      (changeX (C.map PadicInt.Coe.ringHom) x)
      (changeY (C.map PadicInt.Coe.ringHom) x y)) :
    Affine.Point.some (changeX (C.map PadicInt.Coe.ringHom) x)
        (changeY (C.map PadicInt.Coe.ringHom) x y) h' ∈ nonsingularPoints W ↔
      Affine.Point.some x y h ∈ nonsingularPoints (C • W) := by
  by_cases hx : ‖x‖ ≤ 1
  · let X : ℤ_[p] := ⟨x, hx⟩
    let Y : ℤ_[p] := ⟨y, norm_y_le_one_of_equation (C • W) h.1 hx⟩
    exact (integral_some_mem_iff_reduction_nonsingular W
      (changeX C X) (changeY C X Y) h').trans
      ((reduction_nonsingular_unitChange_iff W C X Y).symm.trans
        (integral_some_mem_iff_reduction_nonsingular (C • W) X Y h).symm)
  · have hx' : ¬ ‖changeX (C.map PadicInt.Coe.ringHom) x‖ ≤ 1 :=
      fun hi => hx ((changeX_norm_le_one_iff C x).mp hi)
    exact iff_of_true
      (some_mem_of_nonintegral_x W _ _ h' hx')
      (some_mem_of_nonintegral_x (C • W) x y h hx)

noncomputable def pointUnitChangePadic (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]) :
    ((C • W).baseChange ℚ_[p]).toAffine.Point → (W.baseChange ℚ_[p]).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (changeX (C.map PadicInt.Coe.ringHom) x)
      (changeY (C.map PadicInt.Coe.ringHom) x y)
      ((nonsingular_unitChange_iff (W.map PadicInt.Coe.ringHom)
        (C.map PadicInt.Coe.ringHom) x y).mp (by
          rw [map_variableChange]
          exact h))

theorem pointUnitChangePadic_zero (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) : pointUnitChangePadic W C .zero = .zero := rfl

theorem pointUnitChangePadic_mem_iff (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    pointUnitChangePadic W C P ∈ nonsingularPoints W ↔
      P ∈ nonsingularPoints (C • W) := by
  cases P with
  | zero =>
    exact iff_of_true (zero_mem_nonsingularPoints W) (zero_mem_nonsingularPoints (C • W))
  | some x y h =>
    exact some_unitChange_mem_iff W C x y h _

end W1010

namespace W1010
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount
open WeierstrassCurve.Affine
variable {p : ℕ} [Fact p.Prime]

/-- On a cusp chart, an affine point outside the literal smooth-reduction set
 has integral coordinates divisible by the uniformizer. -/
theorem cusp_not_mem_some_coordinates (W : WeierstrassCurve ℤ_[p])
    (hc : HasCuspAtOrigin W) (x y : ℚ_[p])
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y)
    (hn : Point.some x y h ∉ nonsingularPoints W) :
    ∃ (X Y : ℤ_[p]), (X : ℚ_[p]) = x ∧ (Y : ℚ_[p]) = y ∧
      (p : ℤ_[p]) ∣ X ∧ (p : ℤ_[p]) ∣ Y := by
  classical
  have hs : ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
      ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1 := by
    simpa only [some_mem_nonsingularPoints_iff, not_not] using hn
  let X : ℤ_[p] := ⟨x, hs.1⟩
  let Y : ℤ_[p] := ⟨y, norm_y_le_one_of_equation W h.1 hs.1⟩
  have he : W.toAffine.Equation X Y :=
    (WeierstrassCurve.Affine.map_equation W
      (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp h.1
  have hdiv := cusp_integral_singular_coordinates W hc X Y he
    ⟨(PadicInt.norm_lt_one_iff_dvd _).mp hs.2.1,
      (PadicInt.norm_lt_one_iff_dvd _).mp hs.2.2⟩
  exact ⟨X, Y, rfl, rfl, hdiv⟩

end W1010

namespace W1010
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount
open WeierstrassCurve.Affine
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Exact nonvertical chord/tangent identity for a general Weierstrass equation. -/
theorem general_slope_identity {F : Type*} [Field F] [DecidableEq F]
    (V : WeierstrassCurve.Affine F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : V.Equation x₁ y₁) (h₂ : V.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = V.negY x₂ y₂)) :
    V.slope x₁ x₂ y₁ y₂ * (y₁ + y₂ + V.a₁ * x₁ + V.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₂ := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ V.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    have hey : y₁ = y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst x₂
    subst y₂
    have hden : y₁ - V.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hform : y₁ + y₁ + V.a₁ * x₁ + V.a₃ = y₁ - V.negY x₁ y₁ := by
      simp only [negY]
      ring
    rw [slope_of_Y_ne rfl hy, hform, div_mul_cancel₀ _ hden]
    ring
  · rw [slope_of_X_ne hx]
    have he₁ := (equation_iff x₁ y₁).mp h₁
    have he₂ := (equation_iff x₂ y₂).mp h₂
    field_simp [sub_ne_zero.mpr hx]
    linear_combination he₁ - he₂

/-- Integrality of a root of a monic quadratic with integral coefficients. -/
theorem norm_le_one_of_monic_quadratic (A R : ℤ_[p]) (y : ℚ_[p])
    (he : y ^ 2 + (A : ℚ_[p]) * y = (R : ℚ_[p])) : ‖y‖ ≤ 1 := by
  let V : WeierstrassCurve ℤ_[p] := ⟨0, 0, A, 0, R⟩
  apply norm_y_le_one_of_equation V (x := 0) ?_ (by simp)
  apply (equation_iff (0 : ℚ_[p]) y).mpr
  simpa [V] using he

/-- Three singular-reducing sections cannot be collinear when all coefficients
 are divisible by `p` and `a₄` is not divisible by `p²`. -/
theorem normalized_addX_singular_impossible (W : WeierstrassCurve ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ W.a₁) (ha₂ : (p : ℤ_[p]) ∣ W.a₂)
    (ha₃ : (p : ℤ_[p]) ∣ W.a₃) (ha₄ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₄)
    (X₁ X₂ Y₁ Y₂ X₃ : ℤ_[p])
    (hx₁ : (p : ℤ_[p]) ∣ X₁) (hx₂ : (p : ℤ_[p]) ∣ X₂)
    (hy₁ : (p : ℤ_[p]) ∣ Y₁) (hy₂ : (p : ℤ_[p]) ∣ Y₂)
    (hx₃ : (p : ℤ_[p]) ∣ X₃) (ℓ : ℚ_[p])
    (hX : (X₃ : ℚ_[p]) = ℓ ^ 2 + (W.a₁ : ℚ_[p]) * ℓ - W.a₂ - X₁ - X₂)
    (hL : ℓ * ((Y₁ : ℚ_[p]) + Y₂ + (W.a₁ : ℚ_[p]) * X₁ + W.a₃) =
      (X₁ : ℚ_[p]) ^ 2 + X₁ * X₂ + (X₂ : ℚ_[p]) ^ 2 +
        (W.a₂ : ℚ_[p]) * (X₁ + X₂) + W.a₄ - (W.a₁ : ℚ_[p]) * Y₂) : False := by
  let R : ℤ_[p] := X₃ + W.a₂ + X₁ + X₂
  have hmonic : ℓ ^ 2 + (W.a₁ : ℚ_[p]) * ℓ = (R : ℚ_[p]) := by
    change ℓ ^ 2 + (W.a₁ : ℚ_[p]) * ℓ = (X₃ : ℚ_[p]) + W.a₂ + X₁ + X₂
    linear_combination -hX
  let L : ℤ_[p] := ⟨ℓ, norm_le_one_of_monic_quadratic W.a₁ R ℓ hmonic⟩
  have hmonic' : L ^ 2 + W.a₁ * L = R := by
    apply Subtype.val_injective
    exact hmonic
  have hpsq : (p : ℤ_[p]) ∣ L ^ 2 := by
    have heq : L ^ 2 = R - W.a₁ * L := by linear_combination hmonic'
    rw [heq]
    exact dvd_sub (dvd_add (dvd_add (dvd_add hx₃ ha₂) hx₁) hx₂)
      (dvd_mul_of_dvd_left ha₁ L)
  have hpl : (p : ℤ_[p]) ∣ L := PadicInt.prime_p.dvd_of_dvd_pow hpsq
  have hLint : L * (Y₁ + Y₂ + W.a₁ * X₁ + W.a₃) =
      X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + W.a₂ * (X₁ + X₂) + W.a₄ - W.a₁ * Y₂ := by
    apply Subtype.val_injective
    exact hL
  rcases hpl with ⟨l, hl⟩
  rcases hx₁ with ⟨x₁, hx₁⟩
  rcases hx₂ with ⟨x₂, hx₂⟩
  rcases hy₁ with ⟨y₁, hy₁⟩
  rcases hy₂ with ⟨y₂, hy₂⟩
  rcases ha₁ with ⟨a₁, ha₁⟩
  rcases ha₂ with ⟨a₂, ha₂⟩
  rcases ha₃ with ⟨a₃, ha₃⟩
  apply ha₄
  refine ⟨l * (y₁ + y₂ + (p : ℤ_[p]) * a₁ * x₁ + a₃) -
    x₁ ^ 2 - x₁ * x₂ - x₂ ^ 2 - a₂ * (x₁ + x₂) + a₁ * y₂, ?_⟩
  rw [hl, hx₁, hx₂, hy₁, hy₂, ha₁, ha₂, ha₃] at hLint
  linear_combination -hLint

/-- The sum of two singular-reducing sections is smooth-reducing on a normalized
 additive chart with `a₄` of exact valuation one. -/
theorem normalized_singular_add_mem (W : WeierstrassCurve ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ W.a₁) (ha₂ : (p : ℤ_[p]) ∣ W.a₂)
    (ha₃ : (p : ℤ_[p]) ∣ W.a₃) (ha₄ : (p : ℤ_[p]) ∣ W.a₄)
    (ha₄₂ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₄) (ha₆ : (p : ℤ_[p]) ∣ W.a₆)
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point)
    (hP : P ∉ nonsingularPoints W) (hQ : Q ∉ nonsingularPoints W) :
    P + Q ∈ nonsingularPoints W := by
  classical
  have hc : HasCuspAtOrigin W := by
    refine ⟨ha₃, ha₄, ha₆, ?_⟩
    dsimp [WeierstrassCurve.b₂]
    rw [pow_two]
    exact dvd_add (dvd_mul_of_dvd_left ha₁ _) (dvd_mul_of_dvd_right ha₂ _)
  cases P with
  | zero => exact (hP (zero_mem_nonsingularPoints W)).elim
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (hQ (zero_mem_nonsingularPoints W)).elim
    | some x₂ y₂ h₂ =>
      obtain ⟨X₁, Y₁, heX₁, heY₁, hpX₁, hpY₁⟩ :=
        cusp_not_mem_some_coordinates W hc x₁ y₁ h₁ hP
      obtain ⟨X₂, Y₂, heX₂, heY₂, hpX₂, hpY₂⟩ :=
        cusp_not_mem_some_coordinates W hc x₂ y₂ h₂ hQ
      by_cases hv : x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂
      · rw [Point.add_of_Y_eq hv.1 hv.2]
        exact zero_mem_nonsingularPoints W
      · rw [Point.add_some hv]
        by_contra hn
        obtain ⟨X₃, Y₃, heX₃, _, hpX₃, _⟩ :=
          cusp_not_mem_some_coordinates W hc _ _ (nonsingular_add h₁ h₂ hv) hn
        have hL := general_slope_identity (W.baseChange ℚ_[p]).toAffine h₁.1 h₂.1 hv
        apply normalized_addX_singular_impossible W ha₁ ha₂ ha₃ ha₄₂
          X₁ X₂ Y₁ Y₂ X₃ hpX₁ hpX₂ hpY₁ hpY₂ hpX₃
          ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂)
        · simpa [heX₁, heX₂, addX] using heX₃
        · simpa [heX₁, heX₂, heY₁, heY₂] using hL

theorem integral_some_not_mem_of_dvd (W : WeierstrassCurve ℤ_[p])
    (ha₃ : (p : ℤ_[p]) ∣ W.a₃) (ha₄ : (p : ℤ_[p]) ∣ W.a₄)
    (X Y : ℤ_[p]) (hx : (p : ℤ_[p]) ∣ X) (hy : (p : ℤ_[p]) ∣ Y)
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular (X : ℚ_[p]) (Y : ℚ_[p])) :
    Point.some (X : ℚ_[p]) (Y : ℚ_[p]) h ∉ nonsingularPoints W := by
  rw [some_mem_nonsingularPoints_iff, not_not]
  refine ⟨X.property, ?_, ?_⟩
  · change ‖((2 * Y + W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ < 1
    apply (PadicInt.norm_lt_one_iff_dvd _).mpr
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)) ha₃
  · change ‖((W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄) : ℤ_[p]) : ℚ_[p])‖ < 1
    apply (PadicInt.norm_lt_one_iff_dvd _).mpr
    exact dvd_sub (dvd_mul_of_dvd_right hy _)
      (dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow hx (by decide : 2 ≠ 0)) _)
        (dvd_mul_of_dvd_right hx _)) ha₄)

/-- On a cusp chart, a singular-reducing section has a singular-reducing negative. -/
theorem cusp_neg_not_mem (W : WeierstrassCurve ℤ_[p])
    (hc : HasCuspAtOrigin W) (P : (W.baseChange ℚ_[p]).toAffine.Point)
    (hP : P ∉ nonsingularPoints W) : -P ∉ nonsingularPoints W := by
  cases P with
  | zero => exact (hP (zero_mem_nonsingularPoints W)).elim
  | some x y h =>
    obtain ⟨X, Y, heX, heY, hpX, hpY⟩ := cusp_not_mem_some_coordinates W hc x y h hP
    let Z : ℤ_[p] := -Y - W.a₁ * X - W.a₃
    have hpZ : (p : ℤ_[p]) ∣ Z :=
      dvd_sub (dvd_sub (dvd_neg.mpr hpY) (dvd_mul_of_dvd_right hpX _)) hc.1
    have hz : (W.baseChange ℚ_[p]).toAffine.negY x y = (Z : ℚ_[p]) := by
      simp [Z, negY, ← heX, ← heY]
    have hn : (W.baseChange ℚ_[p]).toAffine.Nonsingular (X : ℚ_[p]) (Z : ℚ_[p]) := by
      simpa only [heX, ← hz] using (nonsingular_neg x y).mpr h
    have hpoint : -Point.some x y h = Point.some (X : ℚ_[p]) (Z : ℚ_[p]) hn := by
      simp only [Point.neg_some, Point.some.injEq]
      exact ⟨heX.symm, hz⟩
    rw [hpoint]
    exact integral_some_not_mem_of_dvd W hc.1 hc.2.1 X Z hpX hpZ hn

/-- A checked two-label cover of the archive's literal quotient on every
 normalized additive chart with `a₄` of exact valuation one, including p=2,3. -/
theorem normalized_index_le_two (W : WeierstrassCurve ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ W.a₁) (ha₂ : (p : ℤ_[p]) ∣ W.a₂)
    (ha₃ : (p : ℤ_[p]) ∣ W.a₃) (ha₄ : (p : ℤ_[p]) ∣ W.a₄)
    (ha₄₂ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₄) (ha₆ : (p : ℤ_[p]) ∣ W.a₆) :
    localIndex W ≤ 2 := by
  classical
  have hc : HasCuspAtOrigin W := by
    refine ⟨ha₃, ha₄, ha₆, ?_⟩
    dsimp [WeierstrassCurve.b₂]
    rw [pow_two]
    exact dvd_add (dvd_mul_of_dvd_left ha₁ _) (dvd_mul_of_dvd_right ha₂ _)
  let label : (W.baseChange ℚ_[p]).toAffine.Point → Bool :=
    fun P => if P ∈ nonsingularPoints W then true else false
  have hs : ∀ P Q, label P = label Q →
      P - Q ∈ AddSubgroup.closure (nonsingularPoints W) := by
    intro P Q he
    by_cases hP : P ∈ nonsingularPoints W
    · have hQ : Q ∈ nonsingularPoints W := by
        by_contra hQ
        simp [label, hP, hQ] at he
      exact (AddSubgroup.closure (nonsingularPoints W)).sub_mem
        (AddSubgroup.subset_closure hP) (AddSubgroup.subset_closure hQ)
    · have hQ : Q ∉ nonsingularPoints W := by
        intro hQ
        simp [label, hP, hQ] at he
      apply AddSubgroup.subset_closure
      rw [sub_eq_add_neg]
      exact normalized_singular_add_mem W ha₁ ha₂ ha₃ ha₄ ha₄₂ ha₆ P (-Q) hP
        (cusp_neg_not_mem W hc Q hQ)
  simpa [localIndex, Nat.card_eq_fintype_card] using index_le_of_labels
    (AddSubgroup.closure (nonsingularPoints W)) label hs

end W1010

namespace W1010
open SzpiroConjectureSharp.Corollaries
variable {p : ℕ} [Fact p.Prime]

theorem short_index_le_two (W : WeierstrassCurve ℤ_[p])
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : (p : ℤ_[p]) ∣ W.a₄) (ha₄₂ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₄)
    (ha₆ : (p : ℤ_[p]) ∣ W.a₆) : localIndex W ≤ 2 := by
  exact normalized_index_le_two W (by simp [ha₁]) (by simp [ha₂])
    (by simp [ha₃]) ha₄ ha₄₂ ha₆

end W1010

namespace W1010
open SzpiroConjectureSharp.Corollaries
variable {p : ℕ} [Fact p.Prime]

theorem index_le_of_hom_kernel_le {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [Finite A] (H : AddSubgroup G) (φ : G →+ A) (hker : φ.ker ≤ H) :
    H.index ≤ Nat.card A := by
  apply index_le_of_labels H φ
  intro P Q he
  apply hker
  change φ (P - Q) = 0
  rw [map_sub, he, sub_self]

theorem badPrime_localIndex_le_ord_of_index_one (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (hindex : localIndex (W.baseChange ℤ_[p]) = 1) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  rw [hindex]
  exact (Fact.out : p.Prime).factorization_pos_of_dvd
    (Int.natAbs_ne_zero.mpr hΔ) (Int.natCast_dvd.mp hbad)

theorem badPrime_localIndex_le_ord_of_index_le_two (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (hindex : localIndex (W.baseChange ℤ_[p]) ≤ 2) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  by_cases hsmall : W.Δ.natAbs.factorization p ≤ 1
  · exact badPrime_localIndex_le_ord_of_ord_le_one W hΔ hbad hsmall
  · exact hindex.trans (by omega)

theorem badPrime_localIndex_le_ord_of_unit_typeII (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (C : WeierstrassCurve.VariableChange ℤ_[p])
    (hII : ConductorCount.IsTateForm (C • W.baseChange ℤ_[p]) .typeII) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  exact badPrime_localIndex_le_ord_of_index_one W hΔ hbad
    (index_one_of_unit_typeII (W.baseChange ℤ_[p]) C hII)

theorem badPrime_localIndex_le_ord_of_quadratic_no_root
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (a₃ a₆ : ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₁)
    (ha₂ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₂)
    (ha₃ : (W.baseChange ℤ_[p]).a₃ = (p : ℤ_[p]) * a₃)
    (ha₄ : (p : ℤ_[p]) ^ 2 ∣ (W.baseChange ℤ_[p]).a₄)
    (ha₆ : (W.baseChange ℤ_[p]).a₆ = (p : ℤ_[p]) ^ 2 * a₆)
    (hnr : ∀ z : ZMod p, z ^ 2 + PadicInt.toZMod a₃ * z ≠ PadicInt.toZMod a₆) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  exact badPrime_localIndex_le_ord_of_index_one W hΔ hbad
    (index_one_of_quadratic_no_root (W.baseChange ℤ_[p]) a₃ a₆ ha₁ ha₂ ha₃ ha₄ ha₆ hnr)

theorem badPrime_localIndex_le_ord_of_short_coefficients
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (ha₁ : (W.baseChange ℤ_[p]).a₁ = 0)
    (ha₂ : (W.baseChange ℤ_[p]).a₂ = 0)
    (ha₃ : (W.baseChange ℤ_[p]).a₃ = 0)
    (ha₄ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₄)
    (ha₄₂ : ¬ (p : ℤ_[p]) ^ 2 ∣ (W.baseChange ℤ_[p]).a₄)
    (ha₆ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₆) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  exact badPrime_localIndex_le_ord_of_index_le_two W hΔ hbad
    (short_index_le_two (W.baseChange ℤ_[p]) ha₁ ha₂ ha₃ ha₄ ha₄₂ ha₆)

theorem badPrime_localIndex_le_ord_of_normalized_coefficients
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (ha₁ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₁)
    (ha₂ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₂)
    (ha₃ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₃)
    (ha₄ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₄)
    (ha₄₂ : ¬ (p : ℤ_[p]) ^ 2 ∣ (W.baseChange ℤ_[p]).a₄)
    (ha₆ : (p : ℤ_[p]) ∣ (W.baseChange ℤ_[p]).a₆) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  exact badPrime_localIndex_le_ord_of_index_le_two W hΔ hbad
    (normalized_index_le_two (W.baseChange ℤ_[p]) ha₁ ha₂ ha₃ ha₄ ha₄₂ ha₆)

theorem badPrime_localIndex_le_ord_of_unit_quadratic_no_root
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hbad : (p : ℤ) ∣ W.Δ)
    (C : WeierstrassCurve.VariableChange ℤ_[p]) (a₃ a₆ : ℤ_[p])
    (ha₁ : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).a₁)
    (ha₂ : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).a₂)
    (ha₃ : (C • W.baseChange ℤ_[p]).a₃ = (p : ℤ_[p]) * a₃)
    (ha₄ : (p : ℤ_[p]) ^ 2 ∣ (C • W.baseChange ℤ_[p]).a₄)
    (ha₆ : (C • W.baseChange ℤ_[p]).a₆ = (p : ℤ_[p]) ^ 2 * a₆)
    (hnr : ∀ z : ZMod p, z ^ 2 + PadicInt.toZMod a₃ * z ≠ PadicInt.toZMod a₆) :
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p := by
  exact badPrime_localIndex_le_ord_of_index_one W hΔ hbad
    (index_one_of_unit_quadratic_no_root (W.baseChange ℤ_[p]) C a₃ a₆
      ha₁ ha₂ ha₃ ha₄ ha₆ hnr)

end W1010

namespace W1010

theorem nat_exp_bound (e k : ℕ) (hk : 1 ≤ k) : e ^ k ≤ k ^ k * 2 ^ e := by
  have he : e ≤ k * (e / k + 1) := by
    have hm := Nat.mod_lt e (by omega : 0 < k)
    have hd := Nat.mod_add_div e k
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  have hq : e / k + 1 ≤ 2 ^ (e / k) := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  calc
    e ^ k ≤ (k * 2 ^ (e / k)) ^ k := Nat.pow_le_pow_left (he.trans (Nat.mul_le_mul_left _ hq)) _
    _ = k ^ k * 2 ^ ((e / k) * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ k ^ k * 2 ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))

theorem local_factor_bound (p e k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) :
    e ^ k ≤ (if p < 2 ^ k then (2 * k) ^ k else 1) * p ^ e := by
  by_cases h : p < 2 ^ k
  · rw [ite_eq_left h]
    calc
      e ^ k ≤ k ^ k * 2 ^ e := nat_exp_bound _ _ hk
      _ ≤ (2 * k) ^ k * p ^ e := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hp _)
  · rw [ite_eq_right h, one_mul]
    have he : e ≤ 2 ^ e := (Nat.lt_two_pow_self).le
    calc
      e ^ k ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left he _
      _ = (2 ^ k) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ p ^ e := Nat.pow_le_pow_left (Nat.le_of_not_gt h) _


theorem finprod_eq_primeFactors_prod (n : ℕ) (hn : n ≠ 0) (c : Subtype Nat.Prime → ℕ)
    (hgood : ∀ (p : Subtype Nat.Prime), ¬ (p : ℕ) ∣ n → c p = 1) :
    ∏ᶠ p, c p = ∏ p ∈ n.primeFactors.subtype Nat.Prime, c p := by
  classical
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  apply Finset.mem_subtype.mpr
  apply Nat.mem_primeFactors.mpr
  refine ⟨p.property, ?_, hn⟩
  by_contra h
  exact hp (hgood p h)

theorem finprod_pow_le (n k : ℕ) (hn : n ≠ 0) (hk : 1 ≤ k)
    (c : Subtype Nat.Prime → ℕ)
    (hgood : ∀ (p : Subtype Nat.Prime), ¬ (p : ℕ) ∣ n → c p = 1)
    (hbad : ∀ (p : Subtype Nat.Prime), (p : ℕ) ∣ n → c p ≤ n.factorization p) :
    (∏ᶠ p, c p) ^ k ≤ (2 * k) ^ (k * 2 ^ k) * n := by
  classical
  let s : Finset (Subtype Nat.Prime) := n.primeFactors.subtype Nat.Prime
  have hprod : (∏ p ∈ s, (p : ℕ) ^ n.factorization p) = n := by
    change (∏ p ∈ n.primeFactors.subtype Nat.Prime, (p : ℕ) ^ n.factorization p) = n
    rw [Finset.prod_subtype_of_mem (fun p => p ^ n.factorization p)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hc : (s.filter fun p : Subtype Nat.Prime => (p : ℕ) < 2 ^ k).card ≤ 2 ^ k := by
    have hsub : (s.filter fun p : Subtype Nat.Prime => (p : ℕ) < 2 ^ k).image (fun p : Subtype Nat.Prime => (p : ℕ)) ⊆
        Finset.range (2 ^ k) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
    have hcard := Finset.card_le_card hsub
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_range] using hcard
  have hconst : (∏ p ∈ s, if (p : ℕ) < 2 ^ k then (2 * k) ^ k else 1) ≤
      (2 * k) ^ (k * 2 ^ k) := by
    rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k hc)
  rw [finprod_eq_primeFactors_prod n hn c hgood, ← Finset.prod_pow]
  change (∏ p ∈ s, c p ^ k) ≤ _
  calc
    (∏ p ∈ s, c p ^ k) ≤
        ∏ p ∈ s, (if (p : ℕ) < 2 ^ k then (2 * k) ^ k else 1) *
          (p : ℕ) ^ n.factorization p := by
      apply Finset.prod_le_prod
      intro p hp
      have hd : (p : ℕ) ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp hp)).2.1
      exact (Nat.pow_le_pow_left (hbad p hd) k).trans
        (local_factor_bound _ _ _ p.property.two_le hk)
    _ = (∏ p ∈ s, if (p : ℕ) < 2 ^ k then (2 * k) ^ k else 1) * n := by
      rw [Finset.prod_mul_distrib, hprod]
    _ ≤ (2 * k) ^ (k * 2 ^ k) * n := Nat.mul_le_mul_right n hconst


theorem finprod_real_le (n k : ℕ) (hn : n ≠ 0) (hk : 1 ≤ k)
    (c : Subtype Nat.Prime → ℕ)
    (hgood : ∀ (p : Subtype Nat.Prime), ¬ (p : ℕ) ∣ n → c p = 1)
    (hbad : ∀ (p : Subtype Nat.Prime), (p : ℕ) ∣ n → c p ≤ n.factorization p)
    (B : ℝ) (hB : 0 < B) (hnB : (n : ℝ) ≤ B ^ 12) :
    ((∏ᶠ p, c p : ℕ) : ℝ) ≤ (2 * (k : ℝ)) ^ (2 ^ k) * B ^ (12 / k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : (B ^ (12 / k : ℝ)) ^ k = B ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, div_mul_cancel₀ _ hk0]
    norm_num [Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
  rw [mul_pow, hr]
  have hcast : ((∏ᶠ p, c p : ℕ) : ℝ) ^ k ≤
      (2 * (k : ℝ)) ^ (k * 2 ^ k) * (n : ℝ) := by
    exact_mod_cast finprod_pow_le n k hn hk c hgood hbad
  calc
    ((∏ᶠ p, c p : ℕ) : ℝ) ^ k ≤
        (2 * (k : ℝ)) ^ (k * 2 ^ k) * (n : ℝ) := hcast
    _ ≤ (2 * (k : ℝ)) ^ (k * 2 ^ k) * B ^ 12 :=
      mul_le_mul_of_nonneg_left hnB (by positivity)
    _ = ((2 * (k : ℝ)) ^ (2 ^ k)) ^ k * B ^ 12 := by
      rw [← pow_mul, Nat.mul_comm k]


open SzpiroConjectureSharp.Corollaries

theorem tamagawaProduct_eq_primeFactors_prod (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    tamagawaProduct W =
      ∏ p ∈ W.Δ.natAbs.primeFactors.subtype Nat.Prime,
        (haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
         localIndex (W.baseChange ℤ_[p])) := by
  unfold tamagawaProduct Nat.Primes
  apply finprod_eq_primeFactors_prod W.Δ.natAbs (Int.natAbs_ne_zero.mpr hΔ)
  intro p hp
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  exact index_one_of_good_prime W (fun h => hp (Int.natCast_dvd.mp h))


theorem tamagawaProduct_eq_one_of_squarefree_disc (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hsq : Squarefree W.Δ.natAbs) : tamagawaProduct W = 1 := by
  unfold tamagawaProduct
  apply finprod_eq_one_of_forall_eq_one
  intro p
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  exact index_one_of_ord_le_one W hΔ (hsq.natFactorization_le_one p)

theorem tamagawaProduct_bound_of_badPrime_bounds (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hbad : ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
      localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p)
    (B : ℝ) (hB : 0 < B) (hΔB : (W.Δ.natAbs : ℝ) ≤ B ^ 12)
    (k : ℕ) (hk : 1 ≤ k) :
    (tamagawaProduct W : ℝ) ≤ (2 * (k : ℝ)) ^ (2 ^ k) * B ^ (12 / k : ℝ) := by
  unfold tamagawaProduct Nat.Primes
  apply finprod_real_le W.Δ.natAbs k (Int.natAbs_ne_zero.mpr hΔ) hk
    (fun p : Subtype Nat.Prime =>
      haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
      localIndex (W.baseChange ℤ_[p])) ?_ ?_ B hB hΔB
  · intro p hp
    let : Fact (p : ℕ).Prime := ⟨p.property⟩
    exact index_one_of_good_prime W (fun h => hp (Int.natCast_dvd.mp h))
  · intro p hp
    let : Fact (p : ℕ).Prime := ⟨p.property⟩
    exact hbad p (Int.natCast_dvd.mpr hp)

abbrev FirstTwoRationalConjuncts : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (ConductorCount.conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧
      faltingsHeightInt W ≤ Real.log B

theorem overRationals_of_firstTwo_and_badIndex (hlocal : BadIndexGoal)
    (hfirst : FirstTwoRationalConjuncts) : SzpiroConjectureSharp.OverRationals := by
  intro n W hΔ hW B hB
  obtain ⟨hsize, hheight⟩ := hfirst n W hΔ hW B hB
  refine ⟨hsize, hheight, ?_⟩
  have hB0 : 0 ≤ B := by
    rw [hB, sizeRoot]
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 6)
    apply Real.rpow_nonneg
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) (Nat.cast_nonneg _)) _)
  have hdpos : (0 : ℝ) < ((|W.Δ| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr hΔ
  have hdB : (((1728 * |W.Δ| : ℤ)) : ℝ) ≤ B ^ 12 := by
    have hmax : (1728 * |W.Δ| : ℤ) ≤
        max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) := le_max_right _ _
    have hmaxR : (((1728 * |W.Δ| : ℤ)) : ℝ) ≤
        ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
      exact_mod_cast hmax
    exact hmaxR.trans hsize
  norm_num only [Int.cast_mul, Int.cast_ofNat] at hdB
  have hBpos : 0 < B := by
    have hpow : 0 < B ^ 12 := by nlinarith
    exact lt_of_le_of_ne hB0 (by intro h; rw [← h] at hpow; norm_num at hpow)
  have habs : (W.Δ.natAbs : ℝ) = ((|W.Δ| : ℤ) : ℝ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs W.Δ)
  have hdB' : (W.Δ.natAbs : ℝ) ≤ B ^ 12 := by
    rw [habs]
    nlinarith
  intro k hk
  exact tamagawaProduct_bound_of_badPrime_bounds W hΔ (hlocal W hΔ hW) B hBpos hdB' k hk

end W1010

#print axioms W1010.index_le_of_representatives
#print axioms W1010.index_le_of_labels
#print axioms W1010.norm_y_le_one_of_equation
#print axioms W1010.square_dvd_disc_of_singular_affine_point_mod
#print axioms W1010.index_one_of_not_sq_dvd
#print axioms W1010.BadIndexGoal
#print axioms W1010.zero_mem_nonsingularPoints
#print axioms W1010.some_mem_nonsingularPoints_iff
#print axioms W1010.some_mem_of_nonintegral_x
#print axioms W1010.integral_some_mem_iff_reduction_nonsingular
#print axioms W1010.padic_pow_dvd_disc_iff
#print axioms W1010.index_one_of_good_prime
#print axioms W1010.index_one_of_ord_le_one
#print axioms W1010.badPrime_localIndex_le_ord_of_ord_le_one
#print axioms W1010.cusp_singular_coordinates
#print axioms W1010.padic_toZMod_eq_zero_iff_dvd
#print axioms W1010.cusp_integral_singular_coordinates
#print axioms W1010.typeII_no_singular_integral_point
#print axioms W1010.index_one_of_typeII
#print axioms W1010.quadratic_no_root_no_singular_integral_point
#print axioms W1010.index_one_of_quadratic_no_root
#print axioms W1010.index_one_mordell50_at_five
#print axioms W1010.changeX
#print axioms W1010.changeY
#print axioms W1010.translate_unitChange
#print axioms W1010.equation_unitChange_iff
#print axioms W1010.partials_dvd_iff_translation
#print axioms W1010.partials_dvd_unitChange_iff
#print axioms W1010.nonsingular_unitChange_iff
#print axioms W1010.pointUnitChange
#print axioms W1010.pointUnitChange_zero
#print axioms W1010.pointUnitChange_some
#print axioms W1010.changeX_inv
#print axioms W1010.changeY_inv
#print axioms W1010.NoSingularIntegralPoint
#print axioms W1010.noSingularIntegralPoint_unitChange
#print axioms W1010.noSingularIntegralPoint_unitChange_iff
#print axioms W1010.nonsingularPoints_eq_univ_of_noSingularIntegralPoint
#print axioms W1010.index_one_of_noSingularIntegralPoint
#print axioms W1010.index_one_of_unit_typeII
#print axioms W1010.index_one_of_exists_unit_typeII
#print axioms W1010.index_one_of_unit_quadratic_no_root
#print axioms W1010.changeX_map
#print axioms W1010.changeY_map
#print axioms W1010.changeX_norm_le_one
#print axioms W1010.changeX_norm_le_one_iff
#print axioms W1010.reduction_nonsingular_unitChange_iff
#print axioms W1010.some_unitChange_mem_iff
#print axioms W1010.pointUnitChangePadic
#print axioms W1010.pointUnitChangePadic_zero
#print axioms W1010.pointUnitChangePadic_mem_iff
#print axioms W1010.cusp_not_mem_some_coordinates
#print axioms W1010.general_slope_identity
#print axioms W1010.norm_le_one_of_monic_quadratic
#print axioms W1010.normalized_addX_singular_impossible
#print axioms W1010.normalized_singular_add_mem
#print axioms W1010.integral_some_not_mem_of_dvd
#print axioms W1010.cusp_neg_not_mem
#print axioms W1010.normalized_index_le_two
#print axioms W1010.short_index_le_two
#print axioms W1010.index_le_of_hom_kernel_le
#print axioms W1010.badPrime_localIndex_le_ord_of_index_one
#print axioms W1010.badPrime_localIndex_le_ord_of_index_le_two
#print axioms W1010.badPrime_localIndex_le_ord_of_unit_typeII
#print axioms W1010.badPrime_localIndex_le_ord_of_quadratic_no_root
#print axioms W1010.badPrime_localIndex_le_ord_of_short_coefficients
#print axioms W1010.badPrime_localIndex_le_ord_of_normalized_coefficients
#print axioms W1010.badPrime_localIndex_le_ord_of_unit_quadratic_no_root
#print axioms W1010.nat_exp_bound
#print axioms W1010.local_factor_bound
#print axioms W1010.finprod_eq_primeFactors_prod
#print axioms W1010.finprod_pow_le
#print axioms W1010.finprod_real_le
#print axioms W1010.tamagawaProduct_eq_primeFactors_prod
#print axioms W1010.tamagawaProduct_eq_one_of_squarefree_disc
#print axioms W1010.tamagawaProduct_bound_of_badPrime_bounds
#print axioms W1010.FirstTwoRationalConjuncts
#print axioms W1010.overRationals_of_firstTwo_and_badIndex
