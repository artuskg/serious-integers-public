import EffectiveMordellSharp
import AbcInequalityRelative

/-!
# Wave 5-02 (`B89`, `[lean-direct]`): `EffectiveMordellSharp.Statement` Implies Uniform Fixed-Slope `abc`

Complete zero-cover degree-`3` `Siegel` formalization against unmodified
`EffectiveMordellSharp` and `AbcInequalityRelative` (`Lean 4.34.1`, Mathlib `d13f23b7`),
proving verbatim:

```lean
theorem effectiveMordellSharp_implies_uniform_fixed_slope_abc :
    EffectiveMordellSharp.Statement →
    AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
      ((3 : ℝ) ^ (2 ^ 420)) ((3 : ℝ) ^ (2 ^ 420)) (3 ^ (2 ^ 420)) (2 ^ 55)
```

via `G = X₀(1 - X₀) X₁ - 1` (`δ = 3, g = 0, n = 3, H = 0`) on `Ω := RatFunc AlgebraicNumbers`,
with exhaustive normalized `ℤᵐ⁰`-place classification (`placeInf` and `placeFin a`),
global divisor-multiplier reduction of `Genus (RatFunc AlgebraicNumbers) 0` to
`Polynomial.degreeLT`, exact 3-pole count `{v_∞, v_0, v_1}`, Dedekind-domain finite
support `S_F(x)` matching `logarithmicRadical x`, and strictly symbolic handling of
`(3 : ℝ) ^ (2 ^ 420)`, `3 ^ (2 ^ 420)`, and `2 ^ 55`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open NumberField IsDedekindDomain IntermediateField Module
open scoped BigOperators WithZero

namespace W502Complete

abbrev AlgNum : Type := EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers
abbrev Ω₀ : Type := RatFunc AlgNum

/-! ## Section 1: Degree-3 Cubic `G = X₀(1 - X₀) X₁ - 1`, Degree, Height, and Root Evaluation -/

def cubic (F : Type) [Field F] : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 * (1 - MvPolynomial.X 0) * MvPolynomial.X 1 - 1

theorem map_cubic {F K : Type} [Field F] [Field K] (i : F →+* K) :
    MvPolynomial.map i (cubic F) = cubic K := by
  simp [cubic]

theorem eval_cubic {F : Type} [Field F] (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    MvPolynomial.eval ![x, (x * (1 - x))⁻¹] (cubic F) = 0 := by
  have hone : (1 : F) - x ≠ 0 := by
    intro h
    exact hx1 (sub_eq_zero.mp h).symm
  simp only [cubic, map_sub, map_mul, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hx0, hone]
  ring

private def exp11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private def exp21 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1

private theorem cubic_eq_monomials (F : Type) [Field F] :
    cubic F =
      MvPolynomial.monomial exp11 (1 : F) -
      MvPolynomial.monomial exp21 (1 : F) -
      MvPolynomial.monomial 0 (1 : F) := by
  have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
  have h1 : (1 : MvPolynomial (Fin 2) F) = MvPolynomial.monomial 0 1 := rfl
  have hexp00 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1 : Fin 2 →₀ ℕ) =
      Finsupp.single 0 2 := by
    ext j
    fin_cases j <;> simp
  calc
    cubic F = MvPolynomial.X 0 * MvPolynomial.X 1 -
        (MvPolynomial.X 0 * MvPolynomial.X 0) * MvPolynomial.X 1 - 1 := by
      unfold cubic
      ring
    _ = MvPolynomial.monomial exp11 1 - MvPolynomial.monomial exp21 1 -
        MvPolynomial.monomial 0 1 := by
      rw [hX0, hX1, h1]
      simp only [MvPolynomial.monomial_mul_monomial, one_mul, exp11, exp21, hexp00]

private theorem exp11_ne_exp21 : exp11 ≠ exp21 := by
  intro h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp [exp11, exp21] at h0

private theorem exp11_ne_zero : exp11 ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp [exp11] at h0

private theorem exp21_ne_zero : exp21 ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp [exp21] at h0

theorem cubic_coeff_cases {F : Type} [Field F] (m : Fin 2 →₀ ℕ) :
    (cubic F).coeff m = 0 ∨ (cubic F).coeff m = 1 ∨ (cubic F).coeff m = -1 := by
  rw [cubic_eq_monomials F, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases h1 : exp11 = m
  · subst h1
    simp [Ne.symm exp11_ne_exp21, Ne.symm exp11_ne_zero]
  · by_cases h2 : exp21 = m
    · subst h2
      simp [exp11_ne_exp21, Ne.symm exp21_ne_zero]
    · by_cases h3 : (0 : Fin 2 →₀ ℕ) = m
      · subst h3
        simp [exp11_ne_zero, exp21_ne_zero]
      · simp [h1, h2, h3]

theorem cubic_totalDegree_le (F : Type) [Field F] :
    (cubic F).totalDegree ≤ 3 := by
  unfold cubic
  have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  have h1 : (1 : MvPolynomial (Fin 2) F).totalDegree = 0 := MvPolynomial.totalDegree_one
  have h1sub : (1 - MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hX0)
    rw [h1]
    omega
  have hmul1 :
      (MvPolynomial.X (0 : Fin 2) * (1 - MvPolynomial.X 0) :
        MvPolynomial (Fin 2) F).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    omega
  have hmul2 :
      (MvPolynomial.X (0 : Fin 2) * (1 - MvPolynomial.X 0) * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) F).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    omega
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hmul2 ?_)
  rw [h1]
  omega

theorem cubic_coeff_height_le_zero (F : Type) [Field F] [NumberField F]
    (m : Fin 2 →₀ ℕ) :
    EffectiveMordellSharp.AbcStatement.absoluteLogHeight ((cubic F).coeff m) ≤ 0 := by
  unfold EffectiveMordellSharp.AbcStatement.absoluteLogHeight
  rcases cubic_coeff_cases (F := F) m with h0 | h1 | hm1
  · rw [h0, Height.logHeight₁_zero, zero_div]
  · rw [h1, Height.logHeight₁_one, zero_div]
  · rw [hm1, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

/-! ## Section 2: Irreducibility of `cubic AlgNum` -/

theorem irreducible_C_mul_X_sub_one {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : a ≠ 0) :
    Irreducible (Polynomial.C a * Polynomial.X - 1 : Polynomial R) := by
  let f : Polynomial R := Polynomial.C a * Polynomial.X - 1
  have hf1 : f.coeff 1 = a := by
    dsimp [f]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      ← Polynomial.C_1, Polynomial.coeff_C_of_ne_zero (by decide), sub_zero]
  have hf0 : f.coeff 0 = -1 := by
    dsimp [f]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      ← Polynomial.C_1, Polynomial.coeff_C_zero, zero_sub]
  have hf_ne : f ≠ 0 := by
    intro h0
    apply ha
    simpa [h0] using hf1.symm
  have hf_le : f.natDegree ≤ 1 := by
    dsimp [f]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
    · simp
  have hf_ge : 1 ≤ f.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by simpa [hf1] using ha)
  have hf_deg : f.natDegree = 1 := le_antisymm hf_le hf_ge
  refine ⟨?_, ?_⟩
  · intro hu
    rcases hu with ⟨u, hu_eq⟩
    have hu_ne : (u : Polynomial R) ≠ 0 := by simpa [hu_eq] using hf_ne
    have hinv_ne : (↑u⁻¹ : Polynomial R) ≠ 0 := Units.ne_zero u⁻¹
    have hmul : (u : Polynomial R) * (↑u⁻¹ : Polynomial R) = 1 := Units.mul_inv u
    have hdeg := Polynomial.natDegree_mul hu_ne hinv_ne
    rw [hmul, Polynomial.natDegree_one, hu_eq, hf_deg] at hdeg
    omega
  · intro p q hpq
    change f = p * q at hpq
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hf_ne
      rw [hpq, hp0, zero_mul]
    have hq_ne : q ≠ 0 := by
      intro hq0
      apply hf_ne
      rw [hpq, hq0, mul_zero]
    have hdeg : 1 = p.natDegree + q.natDegree := by
      rw [← hf_deg, hpq, Polynomial.natDegree_mul hp_ne hq_ne]
    by_cases hp0 : p.natDegree = 0
    · left
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hc0 : -1 = p.coeff 0 * q.coeff 0 := by
        calc
          -1 = f.coeff 0 := hf0.symm
          _ = (Polynomial.C (p.coeff 0) * q).coeff 0 := by rw [hpq, ← hpC]
          _ = p.coeff 0 * q.coeff 0 := Polynomial.coeff_C_mul q
      have hunit_c : IsUnit (p.coeff 0) :=
        ⟨⟨p.coeff 0, -q.coeff 0,
          by rw [mul_neg, ← hc0, neg_neg],
          by rw [neg_mul, mul_comm, ← hc0, neg_neg]⟩, rfl⟩
      rw [hpC]
      exact hunit_c.map Polynomial.C
    · right
      have hq0 : q.natDegree = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hc0 : -1 = q.coeff 0 * p.coeff 0 := by
        calc
          -1 = f.coeff 0 := hf0.symm
          _ = (Polynomial.C (q.coeff 0) * p).coeff 0 := by rw [hpq, mul_comm p q, ← hqC]
          _ = q.coeff 0 * p.coeff 0 := Polynomial.coeff_C_mul p
      have hunit_c : IsUnit (q.coeff 0) :=
        ⟨⟨q.coeff 0, -p.coeff 0,
          by rw [mul_neg, ← hc0, neg_neg],
          by rw [neg_mul, mul_comm, ← hc0, neg_neg]⟩, rfl⟩
      rw [hqC]
      exact hunit_c.map Polynomial.C

theorem irreducible_cubic_algNum : Irreducible (cubic AlgNum) := by
  let e : MvPolynomial (Fin 2) AlgNum ≃+* Polynomial (MvPolynomial (Fin 1) AlgNum) :=
    (MvPolynomial.renameEquiv AlgNum (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans
      (MvPolynomial.finSuccEquiv AlgNum 1).toRingEquiv
  let a : MvPolynomial (Fin 1) AlgNum := MvPolynomial.X 0 * (1 - MvPolynomial.X 0)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (2 : AlgNum))) ha0
    simp only [a, map_mul, map_sub, map_one, MvPolynomial.eval_X, map_zero] at hev
    norm_num at hev
  have he_X0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    have hs0 : Equiv.swap (0 : Fin 2) 1 0 = (0 : Fin 1).succ := by decide
    change (MvPolynomial.finSuccEquiv AlgNum 1)
      ((MvPolynomial.renameEquiv AlgNum (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 0)) =
      Polynomial.C (MvPolynomial.X 0)
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hs0,
      MvPolynomial.finSuccEquiv_X_succ]
  have he_X1 : e (MvPolynomial.X 1) = Polynomial.X := by
    have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    change (MvPolynomial.finSuccEquiv AlgNum 1)
      ((MvPolynomial.renameEquiv AlgNum (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 1)) =
      Polynomial.X
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hs1,
      MvPolynomial.finSuccEquiv_X_zero]
  have he_cubic : e (cubic AlgNum) = Polynomial.C a * Polynomial.X - 1 := by
    unfold cubic
    simp only [map_sub, map_mul, map_one, he_X0, he_X1, a]
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  change Irreducible (e (cubic AlgNum))
  rw [he_cubic]
  exact irreducible_C_mul_X_sub_one ha_ne

/-! ## Section 3: Normalized `ℤᵐ⁰`-Places of `Ω₀ := RatFunc AlgNum` -/

private theorem algMap_eq_poly_C (c : AlgNum) :
    algebraMap AlgNum Ω₀ c = algebraMap (Polynomial AlgNum) Ω₀ (Polynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply AlgNum (Polynomial AlgNum) Ω₀ c, Polynomial.algebraMap_eq]

private theorem linear_eq_poly (b : AlgNum) :
    (RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b =
      algebraMap (Polynomial AlgNum) Ω₀ (Polynomial.X - Polynomial.C b) := by
  rw [algMap_eq_poly_C, map_sub, RatFunc.algebraMap_X]

private theorem linear_ne_zero (b : AlgNum) :
    (RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b ≠ 0 := by
  rw [linear_eq_poly]
  intro h0
  apply Polynomial.X_sub_C_ne_zero b
  exact RatFunc.algebraMap_injective AlgNum (by simpa only [map_zero] using h0)

def valInf : Valuation Ω₀ ℤᵐ⁰ where
  toFun x := by
    classical
    exact if x = 0 then 0 else WithZero.exp x.intDegree
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp [hx, hy, hxy, RatFunc.intDegree_mul hx hy, WithZero.exp_add]
  map_add_le_max' x y := by
    classical
    by_cases hxy : x + y = 0
    · simp [hxy]
    · by_cases hx : x = 0
      · simp [hx]
      · by_cases hy : y = 0
        · simp [hy]
        · have hdeg := RatFunc.intDegree_add_le (x := x) (y := y) hy hxy
          simp only [hx, hy, hxy, ↓reduceIte]
          rcases le_max_iff.mp hdeg with h1 | h2
          · exact (WithZero.exp_le_exp.mpr h1).trans (le_max_left _ _)
          · exact (WithZero.exp_le_exp.mpr h2).trans (le_max_right _ _)

theorem valInf_of_ne_zero {x : Ω₀} (hx : x ≠ 0) :
    valInf x = WithZero.exp x.intDegree := by
  classical
  change (if x = 0 then 0 else WithZero.exp x.intDegree) = WithZero.exp x.intDegree
  simp [hx]

def placeInf : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ :=
  ⟨valInf,
    ⟨fun γ => by
      refine WithZero.expRecOn γ ⟨0, by simp⟩ fun n => ?_
      have hX_ne : (RatFunc.X : Ω₀) ≠ 0 := by
        simpa only [sub_zero, map_zero] using linear_ne_zero 0
      refine ⟨(RatFunc.X : Ω₀) ^ n, ?_⟩
      rw [map_zpow₀, valInf_of_ne_zero hX_ne, RatFunc.intDegree_X, ← WithZero.exp_zsmul,
        smul_eq_mul, mul_one],
     fun a ha => by
      have ha_ne : algebraMap AlgNum Ω₀ a ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap AlgNum Ω₀).injective).mpr ha
      rw [valInf_of_ne_zero ha_ne, algMap_eq_poly_C, RatFunc.algebraMap_C, RatFunc.intDegree_C,
        WithZero.exp_zero]⟩⟩

theorem placeInf_apply_X :
    placeInf.1 (RatFunc.X : Ω₀) = WithZero.exp 1 := by
  have hX_ne : (RatFunc.X : Ω₀) ≠ 0 := by
    simpa only [sub_zero, map_zero] using linear_ne_zero 0
  change valInf (RatFunc.X : Ω₀) = WithZero.exp 1
  rw [valInf_of_ne_zero hX_ne, RatFunc.intDegree_X]

theorem placeInf_apply_linear (b : AlgNum) :
    placeInf.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = WithZero.exp 1 := by
  have hne := linear_ne_zero b
  change valInf ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = WithZero.exp 1
  rw [valInf_of_ne_zero hne, linear_eq_poly, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_X_sub_C, Nat.cast_one]

def specFin (a : AlgNum) : HeightOneSpectrum (Polynomial AlgNum) where
  asIdeal := Ideal.span ({Polynomial.X - Polynomial.C a} : Set (Polynomial AlgNum))
  isPrime :=
    (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero a)).mpr
      (Polynomial.irreducible_X_sub_C a).prime
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr (Polynomial.X_sub_C_ne_zero a)

private theorem X_sub_C_notMem_specFin_of_ne {a b : AlgNum} (hab : b ≠ a) :
    Polynomial.X - Polynomial.C b ∉ (specFin a).asIdeal := by
  rw [specFin, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval a) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
    sub_self, zero_mul] at hev
  exact hab (sub_eq_zero.mp hev).symm

private theorem C_notMem_specFin {a c : AlgNum} (hc : c ≠ 0) :
    Polynomial.C c ∉ (specFin a).asIdeal := by
  rw [specFin, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval a) hq
  simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    sub_self, zero_mul] at hev
  exact hc hev

def placeFin (a : AlgNum) : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ :=
  ⟨(specFin a).valuation Ω₀,
    ⟨fun γ => by
      refine WithZero.expRecOn γ ⟨0, by simp⟩ fun n => ?_
      have hlin : ((specFin a).valuation Ω₀) ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) =
          WithZero.exp (-1 : ℤ) := by
        rw [linear_eq_poly, HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_singleton _ (Polynomial.X_sub_C_ne_zero a) rfl
      refine ⟨((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) ^ (-n), ?_⟩
      rw [map_zpow₀, hlin, ← WithZero.exp_zsmul, smul_eq_mul]
      congr 1
      ring,
     fun c hc => by
      rw [algMap_eq_poly_C]
      exact ((specFin a).valuation_eq_one_iff_notMem).mpr (C_notMem_specFin hc)⟩⟩

theorem placeFin_apply_linear_self (a : AlgNum) :
    (placeFin a).1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) = WithZero.exp (-1 : ℤ) := by
  change ((specFin a).valuation Ω₀) ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) =
    WithZero.exp (-1 : ℤ)
  rw [linear_eq_poly, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ (Polynomial.X_sub_C_ne_zero a) rfl

theorem placeFin_apply_linear_ne {a b : AlgNum} (hab : b ≠ a) :
    (placeFin a).1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = 1 := by
  change ((specFin a).valuation Ω₀) ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = 1
  rw [linear_eq_poly]
  exact ((specFin a).valuation_eq_one_iff_notMem).mpr (X_sub_C_notMem_specFin_of_ne hab)

theorem placeInf_ne_placeFin (a : AlgNum) : placeInf ≠ placeFin a := by
  intro h
  have hv := congrArg (fun v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ =>
    v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a)) h
  rw [placeInf_apply_linear, placeFin_apply_linear_self] at hv
  have hinj := WithZero.exp_inj.mp hv
  omega

theorem placeFin_injective : Function.Injective placeFin := by
  intro a b h
  by_contra hab
  have hv := congrArg (fun v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ =>
    v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b)) h
  rw [placeFin_apply_linear_ne (Ne.symm hab), placeFin_apply_linear_self] at hv
  have hinj : (0 : ℤ) = -1 := WithZero.exp_inj.mp (by simpa only [WithZero.exp_zero] using hv)
  omega

/-! ### Exhaustive Place Classification on `RatFunc AlgNum` -/

theorem place_apply_poly
    (v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀)
    {p : Polynomial AlgNum} (hp : p ≠ 0) :
    v.1 (algebraMap (Polynomial AlgNum) Ω₀ p) =
      (p.roots.map (fun b => v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b))).prod := by
  have hsp : p.Splits := IsAlgClosed.splits p
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hfac := hsp.eq_prod_roots
  have hprod : ∀ s : Multiset AlgNum,
      v.1 (algebraMap (Polynomial AlgNum) Ω₀
        (s.map (fun x => Polynomial.X - Polynomial.C x)).prod) =
        (s.map (fun b => v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b))).prod := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · rw [Multiset.map_zero, Multiset.prod_zero, map_one, map_one,
        Multiset.map_zero, Multiset.prod_zero]
    · intro b t ih
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, ih,
        Multiset.map_cons, Multiset.prod_cons, ← linear_eq_poly]
  conv_lhs => rw [hfac]
  rw [map_mul, map_mul, ← algMap_eq_poly_C, v.2.2 p.leadingCoeff hlc, one_mul, hprod]

theorem place_ext_of_linear
    {v w : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀}
    (h : ∀ b : AlgNum,
      v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) =
        w.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b)) :
    v = w := by
  have hpoly : ∀ p : Polynomial AlgNum,
      v.1 (algebraMap (Polynomial AlgNum) Ω₀ p) =
        w.1 (algebraMap (Polynomial AlgNum) Ω₀ p) := by
    intro p
    by_cases hp : p = 0
    · simp [hp]
    · rw [place_apply_poly v hp, place_apply_poly w hp]
      congr 1
      exact Multiset.map_congr rfl (fun b _ => h b)
  apply Subtype.ext
  ext f
  rw [← RatFunc.num_div_denom f, map_div₀, map_div₀, hpoly f.num, hpoly f.denom]

private theorem unit_step_of_linear_powers
    (v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀)
    (m : ℤ)
    (hpow : ∀ b : AlgNum, ∃ z : ℤ,
      v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = WithZero.exp (m * z)) :
    ∃ z : ℤ, m * z = 1 := by
  have hms : ∀ s : Multiset AlgNum, ∃ z : ℤ,
      (s.map (fun b => v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b))).prod =
        WithZero.exp (m * z) := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · exact ⟨0, by simp⟩
    · intro b t ih
      rcases hpow b with ⟨zb, hzb⟩
      rcases ih with ⟨zt, hzt⟩
      refine ⟨zb + zt, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, hzb, hzt, ← WithZero.exp_add, mul_add]
  have hpoly : ∀ p : Polynomial AlgNum, p ≠ 0 → ∃ z : ℤ,
      v.1 (algebraMap (Polynomial AlgNum) Ω₀ p) = WithZero.exp (m * z) := by
    intro p hp
    rw [place_apply_poly v hp]
    exact hms p.roots
  obtain ⟨f, hf⟩ := v.2.1 (WithZero.exp (1 : ℤ))
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have hnum_ne : f.num ≠ 0 := RatFunc.num_ne_zero hf_ne
  have hden_ne : f.denom ≠ 0 := f.denom_ne_zero
  rcases hpoly f.num hnum_ne with ⟨z₁, hz₁⟩
  rcases hpoly f.denom hden_ne with ⟨z₂, hz₂⟩
  have hfeq : v.1 f = WithZero.exp (m * (z₁ - z₂)) := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, hz₁, hz₂, ← WithZero.exp_sub, mul_sub]
  rw [hf] at hfeq
  exact ⟨z₁ - z₂, (WithZero.exp_inj.mp hfeq).symm⟩

private theorem place_const_le_one
    (v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀) (b : AlgNum) :
    v.1 (algebraMap AlgNum Ω₀ b) ≤ 1 := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [v.2.2 b hb]

theorem place_eq_inf_or_fin
    (v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀) :
    v = placeInf ∨ ∃ a : AlgNum, v = placeFin a := by
  by_cases hX : 1 < v.1 (RatFunc.X : Ω₀)
  · left
    have hX_ne : v.1 (RatFunc.X : Ω₀) ≠ 0 :=
      (v.1.ne_zero_iff).mpr (by simpa only [sub_zero, map_zero] using linear_ne_zero 0)
    let m : ℤ := WithZero.log (v.1 (RatFunc.X : Ω₀))
    have hm_exp : WithZero.exp m = v.1 (RatFunc.X : Ω₀) := WithZero.exp_log hX_ne
    have hm_pos : 0 < m := by
      rw [← WithZero.exp_lt_exp, hm_exp, WithZero.exp_zero]
      exact hX
    have hlin : ∀ b : AlgNum,
        v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = WithZero.exp m := by
      intro b
      have hcb : v.1 (algebraMap AlgNum Ω₀ b) < v.1 (RatFunc.X : Ω₀) :=
        lt_of_le_of_lt (place_const_le_one v b) hX
      rw [Valuation.map_sub_eq_of_lt_left v.1 hcb, hm_exp]
    rcases unit_step_of_linear_powers v m (fun b => ⟨1, by rw [mul_one, hlin b]⟩) with ⟨z, hz⟩
    have hm1 : m = 1 := by
      have hz_pos : 0 < z := by nlinarith
      nlinarith
    apply place_ext_of_linear
    intro b
    rw [hlin b, hm1, placeInf_apply_linear]
  · right
    have hX_le : v.1 (RatFunc.X : Ω₀) ≤ 1 := not_lt.mp hX
    have hlin_le : ∀ b : AlgNum,
        v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) ≤ 1 := by
      intro b
      have hsub : (RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b =
          (RatFunc.X : Ω₀) + -(algebraMap AlgNum Ω₀ b) := sub_eq_add_neg _ _
      rw [hsub]
      refine (v.1.map_add _ _).trans (max_le hX_le ?_)
      rw [Valuation.map_neg]
      exact place_const_le_one v b
    have hex_lt : ∃ a : AlgNum,
        v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) < 1 := by
      by_contra hall
      push Not at hall
      have hall_eq : ∀ b : AlgNum,
          v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = 1 :=
        fun b => le_antisymm (hlin_le b) (hall b)
      rcases unit_step_of_linear_powers v 0
        (fun b => ⟨0, by rw [hall_eq b, mul_zero, WithZero.exp_zero]⟩) with ⟨z, hz⟩
      omega
    rcases hex_lt with ⟨a, ha_lt⟩
    have ha_ne : v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) ≠ 0 :=
      (v.1.ne_zero_iff).mpr (linear_ne_zero a)
    let m : ℤ := -WithZero.log (v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a))
    have ha_exp : v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) = WithZero.exp (-m) := by
      dsimp [m]
      rw [neg_neg]
      exact (WithZero.exp_log ha_ne).symm
    have hm_pos : 0 < m := by
      have hneg : -m < 0 := by
        rw [← WithZero.exp_lt_exp, ← ha_exp, WithZero.exp_zero]
        exact ha_lt
      omega
    have hother : ∀ {b : AlgNum}, b ≠ a →
        v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = 1 := by
      intro b hba
      have hdiff : ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) -
          ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) =
          algebraMap AlgNum Ω₀ (b - a) := by
        rw [map_sub]
        ring
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hba
      have hone : (1 : ℤᵐ⁰) ≤
          max (v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a))
            (v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b)) := by
        calc
          (1 : ℤᵐ⁰) = v.1 (algebraMap AlgNum Ω₀ (b - a)) := (v.2.2 (b - a) hba_ne).symm
          _ = v.1 (((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a) +
                -((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b)) := by
            rw [← hdiff, sub_eq_add_neg]
          _ ≤ max (v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a))
                (v.1 (-((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b))) := v.1.map_add _ _
          _ = _ := by rw [Valuation.map_neg]
      rcases le_max_iff.mp hone with h1 | h2
      · exact False.elim ((not_le_of_gt ha_lt) h1)
      · exact le_antisymm (hlin_le b) h2
    have hpow : ∀ b : AlgNum, ∃ z : ℤ,
        v.1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ b) = WithZero.exp (m * z) := by
      intro b
      by_cases hba : b = a
      · subst hba
        exact ⟨-1, by rw [ha_exp, mul_neg_one]⟩
      · exact ⟨0, by rw [hother hba, mul_zero, WithZero.exp_zero]⟩
    rcases unit_step_of_linear_powers v m hpow with ⟨z, hz⟩
    have hm1 : m = 1 := by
      have hz_pos : 0 < z := by nlinarith
      nlinarith
    refine ⟨a, place_ext_of_linear fun b => ?_⟩
    by_cases hba : b = a
    · subst hba
      rw [ha_exp, hm1, placeFin_apply_linear_self]
    · rw [hother hba, placeFin_apply_linear_ne hba]

/-! ## Section 4: `Genus (RatFunc AlgNum) 0`, 3-Pole Count, and `Type' (cubic AlgNum) 0 3` -/

private def linFactor (v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀) : Ω₀ := by
  classical
  exact if h : ∃ a : AlgNum, v = placeFin a then
    (RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ (Classical.choose h)
  else
    1

private theorem linFactor_placeInf : linFactor placeInf = 1 := by
  unfold linFactor
  have hnot : ¬ ∃ a : AlgNum, placeInf = placeFin a := by
    rintro ⟨a, ha⟩
    exact placeInf_ne_placeFin a ha
  simp [hnot]

private theorem linFactor_placeFin (a : AlgNum) :
    linFactor (placeFin a) = (RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ a := by
  unfold linFactor
  have hex : ∃ a' : AlgNum, placeFin a = placeFin a' := ⟨a, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : Classical.choose hex = a := placeFin_injective (Classical.choose_spec hex).symm
  rw [hch]

private theorem linFactor_ne_zero
    (v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀) :
    linFactor v ≠ 0 := by
  rcases place_eq_inf_or_fin v with rfl | ⟨a, rfl⟩
  · rw [linFactor_placeInf]
    exact one_ne_zero
  · rw [linFactor_placeFin]
    exact linear_ne_zero a

private def divMul (D : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ →₀ ℤ) : Ω₀ :=
  ∏ v ∈ D.support, (linFactor v) ^ (D v)

private theorem divMul_ne_zero
    (D : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ →₀ ℤ) :
    divMul D ≠ 0 := by
  unfold divMul
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  exact zpow_ne_zero (D v) (linFactor_ne_zero v)

private theorem placeFin_divMul
    (D : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ →₀ ℤ) (b : AlgNum) :
    (placeFin b).1 (divMul D) = WithZero.exp (-D (placeFin b)) := by
  classical
  unfold divMul
  rw [map_prod ((placeFin b).1)]
  have hterm : ∀ v ∈ D.support,
      (placeFin b).1 ((linFactor v) ^ (D v)) =
        if v = placeFin b then WithZero.exp (-D (placeFin b)) else 1 := by
    intro v _
    rcases place_eq_inf_or_fin v with rfl | ⟨a, rfl⟩
    · have hne : placeInf ≠ placeFin b := placeInf_ne_placeFin b
      simp only [hne, ↓reduceIte, linFactor_placeInf, one_zpow, map_one]
    · by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, linFactor_placeFin, map_zpow₀, placeFin_apply_linear_self,
          ← WithZero.exp_zsmul, smul_eq_mul]
        congr 1
        ring
      · have hvne : placeFin a ≠ placeFin b := fun h => hab (placeFin_injective h)
        simp only [hvne, ↓reduceIte, linFactor_placeFin, map_zpow₀,
          placeFin_apply_linear_ne hab, one_zpow]
  rw [Finset.prod_congr rfl hterm]
  by_cases hmem : placeFin b ∈ D.support
  · rw [Finset.prod_ite_eq' D.support (placeFin b) (fun _ => WithZero.exp (-D (placeFin b)))]
    simp only [hmem, ↓reduceIte]
  · have hD0 : D (placeFin b) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [Finset.prod_ite_eq' D.support (placeFin b) (fun _ => WithZero.exp (-D (placeFin b)))]
    simp only [hmem, ↓reduceIte, hD0, neg_zero, WithZero.exp_zero]

private theorem placeInf_divMul
    (D : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ →₀ ℤ) :
    placeInf.1 (divMul D) = WithZero.exp (D.degree - D placeInf) := by
  classical
  unfold divMul
  rw [map_prod placeInf.1]
  have hterm : ∀ v ∈ D.support,
      placeInf.1 ((linFactor v) ^ (D v)) =
        WithZero.exp (if v = placeInf then (0 : ℤ) else D v) := by
    intro v _
    rcases place_eq_inf_or_fin v with rfl | ⟨a, rfl⟩
    · simp [linFactor_placeInf]
    · have hvne : placeFin a ≠ placeInf := (placeInf_ne_placeFin a).symm
      simp only [hvne, ↓reduceIte, linFactor_placeFin, map_zpow₀, placeInf_apply_linear,
        ← WithZero.exp_zsmul, smul_eq_mul, mul_one]
  rw [Finset.prod_congr rfl hterm]
  have hexp_prod : ∀ s : Finset (EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀),
      (∏ v ∈ s, WithZero.exp (if v = placeInf then (0 : ℤ) else D v)) =
        WithZero.exp (∑ v ∈ s, if v = placeInf then (0 : ℤ) else D v) := by
    intro s
    refine Finset.induction_on s (by simp) fun u t hu ih => ?_
    rw [Finset.prod_insert hu, Finset.sum_insert hu, ih, WithZero.exp_add]
  rw [hexp_prod D.support]
  congr 1
  rw [Finsupp.degree_apply]
  by_cases hmem : placeInf ∈ D.support
  · have hsum := Finset.add_sum_erase D.support (fun v => D v) hmem
    have herase : (∑ v ∈ D.support.erase placeInf, D v) =
        ∑ v ∈ D.support, if v = placeInf then (0 : ℤ) else D v := by
      rw [← Finset.sum_erase_add D.support
        (fun v => if v = placeInf then (0 : ℤ) else D v) hmem]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvne : v ≠ placeInf := Finset.ne_of_mem_erase hv
      simp only [hvne, ↓reduceIte]
    linarith
  · have hD0 : D placeInf = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hD0, sub_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvne : v ≠ placeInf := fun h => hmem (h ▸ hv)
    simp only [hvne, ↓reduceIte]

private theorem integral_at_all_finite_iff_denom_eq_one (h : Ω₀) :
    (∀ b : AlgNum, (placeFin b).1 h ≤ 1) ↔ h.denom = 1 := by
  constructor
  · intro hall
    have hno_root : ∀ b : AlgNum, ¬ h.denom.IsRoot b := by
      intro b hroot
      have hdvd : Polynomial.X - Polynomial.C b ∣ h.denom :=
        Polynomial.dvd_iff_isRoot.mpr hroot
      have hmem : h.denom ∈ (specFin b).asIdeal := by
        simpa only [specFin, Ideal.mem_span_singleton] using hdvd
      have hcop : h.denom ∈ (specFin b).asIdeal → h.num ∉ (specFin b).asIdeal := by
        intro hden hnum
        rcases RatFunc.isCoprime_num_denom h with ⟨u, w, huw⟩
        have h1 : (1 : Polynomial AlgNum) ∈ (specFin b).asIdeal := by
          rw [← huw]
          exact (specFin b).asIdeal.add_mem
            ((specFin b).asIdeal.mul_mem_left u hnum)
            ((specFin b).asIdeal.mul_mem_left w hden)
        exact (specFin b).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      have hle : ((specFin b).valuation Ω₀)
          (algebraMap (Polynomial AlgNum) Ω₀ h.num /
            algebraMap (Polynomial AlgNum) Ω₀ h.denom) ≤ 1 := by
        rw [RatFunc.num_div_denom h]
        exact hall b
      have hnot := ((specFin b).valuation_div_le_one_iff Ω₀
        h.num h.denom_ne_zero hcop).mp hle
      exact hnot hmem
    have hdeg0 : h.denom.degree = 0 := by
      by_contra hne0
      rcases IsAlgClosed.exists_root h.denom hne0 with ⟨b, hb⟩
      exact hno_root b hb
    have hnat0 : h.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
      (le_of_eq hdeg0)
    have hlc : h.denom.coeff 0 = 1 := by
      have hm : h.denom.leadingCoeff = 1 := RatFunc.monic_denom h
      simpa only [Polynomial.leadingCoeff, hnat0] using hm
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnat0, hlc, map_one]
  · intro hden1 b
    have heq : h = algebraMap (Polynomial AlgNum) Ω₀ h.num := by
      conv_lhs => rw [← RatFunc.num_div_denom h, hden1, map_one, div_one]
    rw [heq]
    exact HeightOneSpectrum.valuation_le_one _ h.num

private def riemannRochSubmodule
    (D : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ →₀ ℤ) :
    Submodule AlgNum Ω₀ where
  carrier := {f : Ω₀ | ∀ v, v.1 f ≤ WithZero.exp (D v)}
  zero_mem' v := by simp
  add_mem' {f₁ f₂} hf₁ hf₂ v :=
    (v.1.map_add f₁ f₂).trans (max_le (hf₁ v) (hf₂ v))
  smul_mem' c {f} hf v := by
    rw [Algebra.smul_def, map_mul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [v.2.2 c hc, one_mul]
      exact hf v

private theorem mem_riemannRochSubmodule_iff
    (D : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ →₀ ℤ) (f : Ω₀) :
    (∀ v, v.1 f ≤ WithZero.exp (D v)) ↔
      (∀ b : AlgNum, (placeFin b).1 (divMul D * f) ≤ 1) ∧
        placeInf.1 (divMul D * f) ≤ WithZero.exp D.degree := by
  have mul_exp_le_iff (a b : ℤ) (x : ℤᵐ⁰) :
      x ≤ WithZero.exp b ↔ WithZero.exp a * x ≤ WithZero.exp (a + b) := by
    refine WithZero.expRecOn x ?_ fun y => ?_
    · simp
    · simp only [← WithZero.exp_add, WithZero.exp_le_exp]
      omega
  constructor
  · intro hf
    refine ⟨fun b => ?_, ?_⟩
    · have hfb := (mul_exp_le_iff (-D (placeFin b)) (D (placeFin b))
        ((placeFin b).1 f)).mp (hf (placeFin b))
      simpa only [map_mul, placeFin_divMul, neg_add_cancel, WithZero.exp_zero] using hfb
    · have hfi := (mul_exp_le_iff (D.degree - D placeInf) (D placeInf)
        (placeInf.1 f)).mp (hf placeInf)
      simpa only [map_mul, placeInf_divMul, sub_add_cancel] using hfi
  · rintro ⟨hfin, hinf⟩ v
    rcases place_eq_inf_or_fin v with rfl | ⟨b, rfl⟩
    · apply (mul_exp_le_iff (D.degree - D placeInf) (D placeInf) (placeInf.1 f)).mpr
      simpa only [map_mul, placeInf_divMul, sub_add_cancel] using hinf
    · apply (mul_exp_le_iff (-D (placeFin b)) (D (placeFin b)) ((placeFin b).1 f)).mpr
      simpa only [map_mul, placeFin_divMul, neg_add_cancel, WithZero.exp_zero] using hfin b

theorem ratFunc_genus_zero :
    EffectiveMordellSharp.Arithmetic.PlaneModel.Genus Ω₀ 0 := by
  refine ⟨0, fun D hD => ?_⟩
  let d : ℕ := D.degree.toNat
  have hd_eq : (d : ℤ) = D.degree := Int.toNat_of_nonneg hD
  have hspan :
      Submodule.span AlgNum {f : Ω₀ | ∀ v, v.1 f ≤ WithZero.exp (D v)} =
        riemannRochSubmodule D :=
    Submodule.span_eq (riemannRochSubmodule D)
  rw [hspan]
  have hto : ∀ p : Polynomial AlgNum,
      p ∈ Polynomial.degreeLT AlgNum (d + 1) →
        (divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ p ∈ riemannRochSubmodule D := by
    intro p hp
    change ∀ v, v.1 ((divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ p) ≤ WithZero.exp (D v)
    rw [mem_riemannRochSubmodule_iff, mul_inv_cancel_left₀ (divMul_ne_zero D)]
    refine ⟨fun b => HeightOneSpectrum.valuation_le_one _ p, ?_⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_ne : algebraMap (Polynomial AlgNum) Ω₀ p ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective AlgNum)).mpr hp0
      have hlt : p.natDegree < d + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)
      change valInf (algebraMap (Polynomial AlgNum) Ω₀ p) ≤ WithZero.exp D.degree
      rw [valInf_of_ne_zero hp_ne, RatFunc.intDegree_polynomial, ← hd_eq, WithZero.exp_le_exp]
      omega
  have hfrom : ∀ f : riemannRochSubmodule D,
      divMul D * f.1 = algebraMap (Polynomial AlgNum) Ω₀ (divMul D * f.1).num ∧
        (divMul D * f.1).num ∈ Polynomial.degreeLT AlgNum (d + 1) := by
    intro f
    have hf := (mem_riemannRochSubmodule_iff D f.1).mp f.2
    have hden1 : (divMul D * f.1).denom = 1 :=
      (integral_at_all_finite_iff_denom_eq_one _).mp hf.1
    have heq : divMul D * f.1 =
        algebraMap (Polynomial AlgNum) Ω₀ (divMul D * f.1).num := by
      conv_lhs => rw [← RatFunc.num_div_denom (divMul D * f.1), hden1, map_one, div_one]
    refine ⟨heq, ?_⟩
    rw [Polynomial.mem_degreeLT]
    by_cases hnum0 : (divMul D * f.1).num = 0
    · simp [hnum0]
    · apply (Polynomial.natDegree_lt_iff_degree_lt hnum0).mp
      have hne : algebraMap (Polynomial AlgNum) Ω₀ (divMul D * f.1).num ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective AlgNum)).mpr hnum0
      have hinf := hf.2
      rw [heq] at hinf
      change valInf (algebraMap (Polynomial AlgNum) Ω₀ (divMul D * f.1).num) ≤
        WithZero.exp D.degree at hinf
      rw [valInf_of_ne_zero hne, RatFunc.intDegree_polynomial, ← hd_eq,
        WithZero.exp_le_exp] at hinf
      omega
  let eRR : Polynomial.degreeLT AlgNum (d + 1) ≃ₗ[AlgNum] riemannRochSubmodule D :=
    { toFun := fun p => ⟨(divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ p.1, hto p.1 p.2⟩
      map_add' := fun p q => by
        apply Subtype.ext
        change (divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ (p.1 + q.1) =
          (divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ p.1 +
            (divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ q.1
        rw [map_add, mul_add]
      map_smul' := fun c p => by
        apply Subtype.ext
        change (divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ (c • p.1) =
          c • ((divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ p.1)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply AlgNum (Polynomial AlgNum) Ω₀ c]
        ring
      invFun := fun f => ⟨(divMul D * f.1).num, (hfrom f).2⟩
      left_inv := fun p => by
        apply Subtype.ext
        change (divMul D * ((divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ p.1)).num = p.1
        rw [mul_inv_cancel_left₀ (divMul_ne_zero D), RatFunc.num_algebraMap]
      right_inv := fun f => by
        apply Subtype.ext
        change (divMul D)⁻¹ * algebraMap (Polynomial AlgNum) Ω₀ (divMul D * f.1).num = f.1
        rw [← (hfrom f).1, inv_mul_cancel_left₀ (divMul_ne_zero D)] }
  have hfinrank :
      Module.finrank AlgNum (riemannRochSubmodule D) = d + 1 := by
    calc
      Module.finrank AlgNum (riemannRochSubmodule D) =
          Module.finrank AlgNum (Polynomial.degreeLT AlgNum (d + 1)) :=
        eRR.symm.finrank_eq
      _ = Module.finrank AlgNum (Fin (d + 1) → AlgNum) :=
        (Polynomial.degreeLTEquiv AlgNum (d + 1)).finrank_eq
      _ = d + 1 := Module.finrank_fin_fun AlgNum
  rw [hfinrank]
  push_cast
  omega

theorem ratFunc_pole_encard_three :
    {v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ |
      1 < v.1 (RatFunc.X : Ω₀) ∨
        1 < v.1 (((RatFunc.X : Ω₀) * (1 - (RatFunc.X : Ω₀)))⁻¹)}.encard = (3 : ℕ) := by
  classical
  let x : Ω₀ := RatFunc.X
  let y : Ω₀ := (x * (1 - x))⁻¹
  let S₃ : Finset (EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀) :=
    {placeInf, placeFin 0, placeFin 1}
  have hx_eq : x = (RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ 0 := by
    dsimp [x]
    rw [map_zero, sub_zero]
  have h1x_eq : (1 : Ω₀) - x = -((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ 1) := by
    dsimp [x]
    rw [map_one]
    ring
  have hy_val : ∀ a : AlgNum, (placeFin a).1 y =
      ((placeFin a).1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ 0) *
        (placeFin a).1 ((RatFunc.X : Ω₀) - algebraMap AlgNum Ω₀ 1))⁻¹ := by
    intro a
    change (placeFin a).1 ((x * (1 - x))⁻¹) = _
    rw [map_inv₀, map_mul, h1x_eq, Valuation.map_neg, hx_eq]
  have hset :
      {v : EffectiveMordellSharp.Arithmetic.PlaneModel.Place Ω₀ |
        1 < v.1 x ∨ 1 < v.1 y} = (S₃ : Set _) := by
    ext v
    change (1 < v.1 x ∨ 1 < v.1 y) ↔ v ∈ (S₃ : Set _)
    rw [show (S₃ : Set _) = {placeInf, placeFin 0, placeFin 1} by
      simp [S₃]]
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases place_eq_inf_or_fin v with rfl | ⟨a, rfl⟩
    · simp only [true_or, iff_true]
      left
      dsimp [x]
      rw [placeInf_apply_X, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    · have hni : placeFin a ≠ placeInf := (placeInf_ne_placeFin a).symm
      have hx_le : ¬ (1 < (placeFin a).1 x) := by
        rw [not_lt, hx_eq, linear_eq_poly]
        exact HeightOneSpectrum.valuation_le_one _ _
      rw [hy_val a]
      simp only [hx_le, false_or, hni, false_or]
      by_cases ha0 : a = 0
      · subst ha0
        have h10 : (1 : AlgNum) ≠ 0 := one_ne_zero
        rw [placeFin_apply_linear_self, placeFin_apply_linear_ne h10, mul_one,
          WithZero.inv_exp, neg_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        simp
      · by_cases ha1 : a = 1
        · subst ha1
          have h01 : (0 : AlgNum) ≠ 1 := zero_ne_one
          have hne0 : placeFin (1 : AlgNum) ≠ placeFin 0 :=
            fun h => one_ne_zero (placeFin_injective h)
          rw [placeFin_apply_linear_ne h01, placeFin_apply_linear_self, one_mul,
            WithZero.inv_exp, neg_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          simp [hne0]
        · have hne0 : placeFin a ≠ placeFin 0 := fun h => ha0 (placeFin_injective h)
          have hne1 : placeFin a ≠ placeFin 1 := fun h => ha1 (placeFin_injective h)
          rw [placeFin_apply_linear_ne (Ne.symm ha0), placeFin_apply_linear_ne (Ne.symm ha1),
            mul_one, inv_one]
          simp [hne0, hne1]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  have hcard : S₃.card = 3 := by
    dsimp [S₃]
    have h01 : placeFin (0 : AlgNum) ≠ placeFin 1 :=
      fun h => zero_ne_one (placeFin_injective h)
    have hni : placeInf ∉ ({placeFin 0, placeFin 1} : Finset _) := by
      simp [placeInf_ne_placeFin]
    rw [Finset.card_insert_of_notMem hni,
      Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
  rw [hcard]

theorem transcendental_ratFunc_X :
    Transcendental AlgNum (RatFunc.X : Ω₀) := by
  have haev : ∀ q : Polynomial AlgNum,
      algebraMap (Polynomial AlgNum) Ω₀ q = Polynomial.aeval (RatFunc.X : Ω₀) q := by
    intro q
    induction q using Polynomial.induction_on with
    | C c =>
        rw [← algMap_eq_poly_C, Polynomial.aeval_C]
    | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]
    | monomial n c _ =>
        rw [map_mul, map_mul, map_pow, map_pow, ← algMap_eq_poly_C,
          RatFunc.algebraMap_X, Polynomial.aeval_C, Polynomial.aeval_X]
  rintro ⟨p, hp_ne, hp⟩
  apply Polynomial.transcendental_X (R := AlgNum)
  refine ⟨p, hp_ne, ?_⟩
  apply RatFunc.algebraMap_injective AlgNum
  rw [map_zero, Polynomial.aeval_X_left_apply, haev p, hp]

theorem adjoin_ratFunc_X_y_eq_top :
    let x : Ω₀ := RatFunc.X
    let y : Ω₀ := (x * (1 - x))⁻¹
    AlgNum⟮x, y⟯ = ⊤ := by
  intro x y
  let K : IntermediateField AlgNum Ω₀ := AlgNum⟮x, y⟯
  change K = ⊤
  ext f
  simp only [IntermediateField.mem_top, iff_true]
  have hxK : x ∈ K := IntermediateField.subset_adjoin AlgNum ({x, y} : Set Ω₀) (by simp)
  have hpoly : ∀ p : Polynomial AlgNum, algebraMap (Polynomial AlgNum) Ω₀ p ∈ K := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
        rw [← algMap_eq_poly_C]
        exact K.algebraMap_mem c
    | add p₁ p₂ h₁ h₂ =>
        rw [map_add]
        exact K.add_mem h₁ h₂
    | monomial n c _ =>
        rw [map_mul, map_pow, ← algMap_eq_poly_C, RatFunc.algebraMap_X]
        exact K.mul_mem (K.algebraMap_mem c) (pow_mem hxK (n + 1))
  rw [← RatFunc.num_div_denom f]
  exact K.div_mem (hpoly f.num) (hpoly f.denom)

theorem cubic_type_zero_three :
    EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' (cubic AlgNum) 0 3 := by
  let x : Ω₀ := RatFunc.X
  let y : Ω₀ := (x * (1 - x))⁻¹
  have hx0 : x ≠ 0 := by
    dsimp [x]
    simpa only [sub_zero, map_zero] using linear_ne_zero 0
  have hx1 : x ≠ 1 := by
    dsimp [x]
    intro h1
    apply linear_ne_zero 1
    simpa only [map_one, sub_self] using congrArg (fun z : Ω₀ => z - 1) h1
  have haeval : MvPolynomial.aeval ![x, y] (cubic AlgNum) = 0 := by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, map_cubic]
    exact eval_cubic x hx0 hx1
  exact ⟨irreducible_cubic_algNum, Ω₀, inferInstance, inferInstance, x, y,
    transcendental_ratFunc_X, adjoin_ratFunc_X_y_eq_top, haeval,
    ratFunc_genus_zero, ratFunc_pole_encard_three⟩

/-! ## Section 5: Dedekind-Domain Finite Bad-Prime Support `S_F(x)` & `logarithmicRadical` -/

theorem finite_bad_places {F : Type} [Field F] [NumberField F] {z : F} (hz : z ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F z ≠ 1}.Finite := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) z
  have hb_ne : (b : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbF_ne : algebraMap (𝓞 F) F (b : 𝓞 F) ≠ 0 :=
    (IsFractionRing.injective (𝓞 F) F).ne hb_ne
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply mul_ne_zero hz hbF_ne
    simpa [ha0] using hab
  have hab_ne : a * (b : 𝓞 F) ≠ 0 := mul_ne_zero ha_ne hb_ne
  have hI_ne : Ideal.span ({a * (b : 𝓞 F)} : Set (𝓞 F)) ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr hab_ne
  refine (Ideal.finite_factors hI_ne).subset fun v hv => ?_
  change v.asIdeal ∣ Ideal.span ({a * (b : 𝓞 F)} : Set (𝓞 F))
  rw [Ideal.dvd_span_singleton]
  have hz_div : z = algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F (b : 𝓞 F) :=
    (eq_div_iff hbF_ne).mpr hab
  by_contra hnot
  have ha_not : a ∉ v.asIdeal := fun ha_mem => hnot (v.asIdeal.mul_mem_right (b : 𝓞 F) ha_mem)
  have hb_not : (b : 𝓞 F) ∉ v.asIdeal :=
    fun hb_mem => hnot (v.asIdeal.mul_mem_left a hb_mem)
  have hva : v.valuation F (algebraMap (𝓞 F) F a) = 1 :=
    (v.valuation_eq_one_iff_notMem).mpr ha_not
  have hvb : v.valuation F (algebraMap (𝓞 F) F (b : 𝓞 F)) = 1 :=
    (v.valuation_eq_one_iff_notMem).mpr hb_not
  apply hv
  rw [hz_div, map_div₀, hva, hvb, div_one]

theorem exists_support_finset
    (F : Type) [Field F] [NumberField F] (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∉ S, ∀ j : Fin 2, v.valuation F (![x, (x * (1 - x))⁻¹] j) ≤ 1) ∧
      (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F =
        AbcInequalityRelative.AbcStatement.logarithmicRadical x := by
  have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hfin :
      {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    (finite_bad_places hx0).union (finite_bad_places hx1_ne)
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hfin.toFinset
  refine ⟨S, ?_, ?_⟩
  · intro v hv j
    have hv_not : ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := by
      simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred] using hv
    push Not at hv_not
    have hvx : v.valuation F x = 1 := hv_not.1
    have hv1x : v.valuation F (1 - x) = 1 := by
      have hneg : (1 : F) - x = -(x - 1) := by ring
      rw [hneg, Valuation.map_neg, hv_not.2]
    fin_cases j
    · simp [hvx]
    · simp [hvx, hv1x]
  · unfold AbcInequalityRelative.AbcStatement.logarithmicRadical
    congr 1
    symm
    refine finsum_cond_eq_sum_of_cond_iff _ fun {_v} _ => ?_
    simp [S]

/-! ## Section 6: Symbolic Constant Distribution & Siegel Specialization -/

theorem height_agree (F : Type) [Field F] [NumberField F] (x : F) :
    EffectiveMordellSharp.AbcStatement.absoluteLogHeight x =
      AbcInequalityRelative.AbcStatement.absoluteLogHeight x := rfl

theorem siegel_of_statement (h : EffectiveMordellSharp.Statement) :
    EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel :=
  h.2.2

/-- Proved with abstract natural parameters so Lean's kernel never reduces `3 ^ (2 ^ 420)`. -/
theorem pointwise_of_factor_bound (a e E : ℕ)
    (height radical discriminantTerm base : ℝ)
    (hbound : height ≤ (a : ℝ) ^ e *
      (radical + (discriminantTerm + base ^ E))) :
    height ≤ (a : ℝ) ^ e * radical +
      (a : ℝ) ^ e * discriminantTerm + ((a ^ e : ℕ) : ℝ) * base ^ E := by
  simpa only [Nat.cast_pow, mul_add, add_assoc] using hbound

end W502Complete

open W502Complete

theorem effectiveMordellSharp_implies_uniform_fixed_slope_abc :
    EffectiveMordellSharp.Statement →
    AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
      ((3 : ℝ) ^ (2 ^ 420)) ((3 : ℝ) ^ (2 ^ 420)) (3 ^ (2 ^ 420)) (2 ^ 55) := by
  intro h F _ _ x hx0 hx1
  let i : F →+* AlgNum :=
    (IsAlgClosed.lift (R := ℚ) (S := F) (M := AlgNum)).toRingHom
  obtain ⟨S, hintegral, hradical⟩ := exists_support_finset F x hx0 hx1
  have htype :
      EffectiveMordellSharp.Arithmetic.IntegralPoints.Type'
        (MvPolynomial.map i (cubic F)) 0 3 := by
    rw [map_cubic i]
    exact cubic_type_zero_three
  have hbound := (siegel_of_statement h) 3 0 3 F i (cubic F) 0 S
    (cubic_totalDegree_le F) htype (Nat.lt_succ_self 2)
    (cubic_coeff_height_le_zero F) ![x, (x * (1 - x))⁻¹]
    (eval_cubic x hx0 hx1) hintegral (0 : Fin 2)
  change EffectiveMordellSharp.AbcStatement.absoluteLogHeight x ≤ _ at hbound
  rw [height_agree F x, zero_add, hradical] at hbound
  unfold EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm at hbound
  exact pointwise_of_factor_bound 3 (2 ^ 420) (2 ^ 55)
    (AbcInequalityRelative.AbcStatement.absoluteLogHeight x)
    (AbcInequalityRelative.AbcStatement.logarithmicRadical x)
    (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F)
    (1 + Real.log (Module.finrank ℚ F)) hbound

#print axioms effectiveMordellSharp_implies_uniform_fixed_slope_abc
