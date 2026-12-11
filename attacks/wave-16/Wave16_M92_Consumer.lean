import Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc

/-! # Public theorem signatures and boundary cases for Module 92 -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open SharpMordellConjecture.Arithmetic KaehlerDifferential NumberField Wave16.M92
open scoped LaurentSeries TensorProduct Polynomial
namespace Wave16.M92.Consumer

section PlaneTests
open Wave16.LaneA.Plane Plane

example (p : ℕ) [Fact p.Prime] (a : ℚ) :
    algebraMap ℚ K a ∈ (gauss p).valuationSubring ↔ Rat.AbsoluteValue.padic p a ≤ 1 := gauss_base p a

example (p : ℕ) [Fact p.Prime] :
    (gauss p).valuationSubring.toSubring = primeLocal p := gauss_localization p

example (p : ℕ) [Fact p.Prime] (a : K) (ha : a ≠ 0) :
    ¬ SmoothCurve.IsLogarithmic (a • squares) (Rat.AbsoluteValue.padic p) := scaled_fails p a ha

example (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∃ N : (⨂[K]^2 Ω[K⁄ℚ]) → ℝ,
      (∀ (a : ℚ) τ, N (a • τ) = Rat.AbsoluteValue.padic p a * N τ) ∧
      (∀ τ σ, N (τ + σ) ≤ N τ + N σ) ∧
      ∀ τ, N τ ≤ 1 ↔ SmoothCurve.IsLogarithmic τ (Rat.AbsoluteValue.padic p) := no_seminorm p

local instance : SMul ℚ K := (inferInstance : Algebra ℚ K).toSMul
local instance : Module ℚ K := (inferInstance : Algebra ℚ K).toModule
local instance : IsScalarTower ℚ K K := IsScalarTower.rat

example (u : K) : fieldD u = 0 ↔ ∃ c : ℚ, algebraMap ℚ K c = u := fieldD_constants u

example : fieldD.liftKaehlerDifferential theta = 0 := theta_annihilated

example : SmoothCurve.power ℚ 2 theta ≠ 0 := theta_square_ne

example (p : ℕ) [Fact p.Prime] :
    ¬ SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 theta) (Rat.AbsoluteValue.padic p) := theta_square_fails p

example (a : K) : (eulerMatrix (a • squares)).det = a^2 := determinant_scaled a

example : (eulerMatrix (SmoothCurve.power ℚ 2 theta)).rank = 1 := theta_square_rank

-- The vertical valuation ring is proper, and the forbidden p-scaled sum has nonzero determinant.
example (p : ℕ) [hp : Fact p.Prime] :
    algebraMap ℚ K (p:ℚ)⁻¹ ∉ (gauss p).valuationSubring := by
  rw [gauss_base,map_inv₀,show Rat.AbsoluteValue.padic p (p:ℚ) = (p:ℝ)⁻¹ from by
    simp [padicNorm.padicNorm_p_of_prime],inv_inv,not_le]
  exact_mod_cast hp.out.one_lt

example (p : ℕ) [hp : Fact p.Prime] :
    (eulerMatrix ((p:K) • squares)).det = (p:K)^2 ∧ (eulerMatrix ((p:K) • squares)).det ≠ 0 :=
  ⟨determinant_scaled _,(determinant_scaled _).trans_ne (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero))⟩
end PlaneTests

section LineTests
open SharpMordellP1 Line

example (d e : ℚ) :
    u d e = (z - algebraMap ℚ K d) / (z - algebraMap ℚ K e) := u_affine d e

example (d e : ℚ) (m : ℕ) :
    SmoothCurve.power ℚ m ((u d e)⁻¹ • D ℚ K (u d e)) =
      scalar d e ^ m • SmoothCurve.power ℚ m (D ℚ K t) := tensor_identity d e m

example (a c d e : ℚ) (m : ℕ) (hne : e ≠ d)
    (hd : d ∈ ({0,a,c} : Set ℚ)) (he : e ∈ ({0,a,c} : Set ℚ)) :
    SmoothCurve.IsSection (point ℚ 1 0) (marks a c) m t (scalar d e ^ m) ((e-d)^m) := section_at_marks a c d e m hne hd he

example (d e : ℚ) (m : ℕ) (hne : e ≠ d) :
    (j (scalar d e ^ m)).order = 0 ∧ (j (scalar d e ^ m)).coeff 0 = (e-d)^m := expansion_value d e m hne

example : MilnorWood.regularOff j = RemainingDiscForms.lineRing ℚ := regularOff_eq

example (d e : ℚ) (m : ℕ) :
    j (scalar d e ^ m) = (LaurentSeries.derivative ℚ (j (u d e)) / j (u d e)) ^ m := laurent_identity d e m

example (d e : ℚ) (m : ℕ) (v : AbsoluteValue ℚ ℝ) :
    MilnorWood.IsIntegralForm m (MilnorWood.regularOff j) (j (scalar d e ^ m)) v := integral d e m v

example (a b c : ℤ) (hab : a+b=c) (prim : IsCoprime a b)
    (ha : a ≠ 0) (hc : c ≠ 0) (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ∃ d e : ℚ, ((d,e) = ((c:ℚ),(0:ℚ)) ∨ (d,e) = ((a:ℚ),(0:ℚ)) ∨ (d,e) = ((c:ℚ),(a:ℚ))) ∧
      SmoothCurve.IsSection (point ℚ 1 0) (marks a c) m t (scalar d e ^ m) ((e-d)^m) ∧
      SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ m ((u d e)⁻¹ • D ℚ K (u d e))) (Rat.AbsoluteValue.padic p) ∧
      MilnorWood.IsIntegralForm m (MilnorWood.regularOff j) (j (scalar d e ^ m)) (Rat.AbsoluteValue.padic p) ∧
      (j (scalar d e ^ m)).order = 0 ∧ (j (scalar d e ^ m)).coeff 0 = (e-d)^m ∧
      Rat.AbsoluteValue.padic p ((j (scalar d e ^ m)).coeff 0) = 1 ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] (W : ValuationSubring L),
        (∀ q, algebraMap ℚ L q ∈ W ↔ Rat.AbsoluteValue.padic p q ≤ 1) →
        W.valuation (algebraMap ℚ L ((j (scalar d e ^ m)).coeff 0)) = 1 := si10 a b c hab prim ha hc p m

-- The two-integer Bézout hypothesis is exactly primitivity of the triple on a+b=c.
example (a b c : ℤ) (hab : a+b=c) :
    IsCoprime a b ↔ ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d := by
  refine ⟨fun h _ ha hb _ => h.isUnit_of_dvd' ha hb,fun h => isRelPrime_iff_isCoprime.mp ?_⟩
  intro d da db
  exact h d da db (hab ▸ dvd_add da db)

-- At p = 2 the two numerators for the triple (1,1,2) behave differently.
example (m : ℕ) (hm : 0 < m) :
    Rat.AbsoluteValue.padic 2 ((j (scalar 2 0 ^ m)).coeff 0) < 1 ∧
    Rat.AbsoluteValue.padic 2 ((j (scalar 1 0 ^ m)).coeff 0) = 1 := by
  rw [(expansion_value 2 0 m (by norm_num)).2,(expansion_value 1 0 m (by norm_num)).2]
  have norm_prime (p : ℕ) [Fact p.Prime] : Rat.AbsoluteValue.padic p (p:ℚ) = (p:ℝ)⁻¹ := by
    simp [padicNorm.padicNorm_p_of_prime]
  have p2 : Rat.AbsoluteValue.padic 2 (2:ℚ) = (2:ℝ)⁻¹ := norm_prime 2
  simp only [zero_sub,map_pow,AbsoluteValue.map_neg,map_one,one_pow,p2,and_true]
  exact pow_lt_one₀ (by norm_num) (by norm_num) hm.ne'
-- Both the scheme function field and its Laurent expansion have extending valuation rings.
example (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ L] :
    ∃ W : ValuationSubring L, ∀ q, algebraMap ℚ L q ∈ W ↔ Rat.AbsoluteValue.padic p q ≤ 1 := by
  let V := (Plane.gauss p).valuationSubring.comap (algebraMap ℚ Wave16.LaneA.Plane.K)
  have base (q : ℚ) : q ∈ V ↔ Rat.AbsoluteValue.padic p q ≤ 1 := Plane.gauss_base p q
  let f : V →+* L := (algebraMap ℚ L).comp V.toSubring.subtype
  obtain ⟨W,mem,loc⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : V →+* W := f.codRestrict W.toSubring mem
  let _ : IsLocalHom g := loc
  refine ⟨W,fun q => ⟨fun hq => (base q).mp ?_,fun h => mem ⟨q,(base q).mpr h⟩⟩⟩
  by_contra hn
  have qn : q ≠ 0 := fun e => hn (e ▸ V.zero_mem)
  let qi : V := ⟨q⁻¹,(V.mem_or_inv_mem q).resolve_left hn⟩
  have ug : IsUnit (g qi) := by
    apply IsUnit.of_mul_eq_one ⟨algebraMap ℚ L q,hq⟩
    apply Subtype.ext
    change algebraMap ℚ L q⁻¹ * algebraMap ℚ L q = 1
    rw [←map_mul,inv_mul_cancel₀ qn,map_one]
  have u := (V.valuation_eq_one_iff qi).mp (IsUnit.of_map g qi ug)
  change V.valuation q⁻¹ = 1 at u
  rw [map_inv₀,inv_eq_one] at u
  exact hn ((V.valuation_le_one_iff q).mp u.le)
end LineTests

section EllipticTests
open Wave10Core hiding w
open Elliptic MilnorWood

example (a b : ℚ) (h : b^2=a^3-2*a) :
    Module.finrank ℚ (A ⧸ ideal a b h) = 1 := quotient_degree a b h

example {R : Type} [CommRing R] (r β σ τ : R) :
    (transformed r β σ τ).b₂ = -12*β ∧ (transformed r β σ τ).c₄ = 96*r^4 ∧
    (transformed r β σ τ).Δ = 512*r^12 := invariants r β σ τ

example {R : Type} [CommRing R] (x y r β σ τ : R) (eq : y^2=x^3-2*x) :
    let U := r^2*x+β
    let V := -r^3*y+σ*U+τ
    let W := transformed r β σ τ
    V^2+W.a₁*U*V+W.a₃*V = U^3+W.a₂*U^2+W.a₄*U+W.a₆ := change_equation x y r β σ τ eq

example : (26113/96:ℚ)*2^5*3^2=78339 ∧ (78339:ℕ)<17^4 := numerical_constant

section
variable {E : Type} [Field E]

example (v : AbsoluteValue E ℝ) (W : WeierstrassCurve E) (f g : E⸨X⸩)
    (hf : f.order = -2) (hg : g.order = -3) (lf : f.leadingCoeff = 1) (lg : g.leadingCoeff = 1)
    (bf : ∀ n, v (f.coeff n) ≤ 1) (bg : ∀ n, v (g.coeff n) ≤ 1)
    (eq : (W.map (algebraMap E E⸨X⸩)).toAffine.Equation f g) :
    v W.a₁ ≤ 5 ∧ v W.a₂ ≤ 19 ∧ v W.a₃ ≤ 67 ∧ v W.a₄ ≤ 164 ∧ v W.a₆ ≤ 391 ∧
    v W.b₂ ≤ 101 ∧ v W.b₄ ≤ 663 ∧ v W.c₄ ≤ 26113 := convolution_bounds v W f g hf hg lf lg bf bg eq

end

example {E : Type} [Field E] [Algebra ℚ E] {n : ℕ}
    (a b : ℚ) (h : b^2=a^3-2*a) (v : AbsoluteValue E ℝ) (μ : E) (hm : μ ≠ 0)
    (cb : ∀ i : ℕ, v (2*μ^4)^(i+1)*v (catalan i : E) ≤ 1)
    (b2 : v (μ^2*(a:E)) ≤ 1) (b3 : v (μ^3*(b:E)) ≤ 1) (b4 : v (μ^4*((a:E)^2-2)) ≤ 1) :
    IsDivisorDisc 1 (fun _ : Fin n => (Algebra.ofId ℚ E).comp (value a b h)) v
      ((chart μ hm).comp A.val) μ := catalan_disc a b h v μ hm cb b2 b3 b4

example (a b : ℚ) (eq : b^2=a^3-2*a) :
    DivisorHeightLe 1 (ideal a b eq) (w a + Real.log 2) := upper a b eq

section
variable {E : Type} [Field E] [Algebra ℚ E]

example (a b : ℚ) (e : b^2=a^3-2*a) {n : ℕ}
    (χ : Fin n → A →ₐ[ℚ] E) (i : Fin n) (kill : ∀ f ∈ ideal a b e, χ i f = 0)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[ℚ] E⸨X⸩) (r : E) (hd : IsDivisorDisc 1 χ v ι r) :
    ∃ (β σ τ : E) (U V : E⸨X⸩),
      ((transformed r β σ τ).map (algebraMap E E⸨X⸩)).toAffine.Equation U V ∧
      U.order = -2 ∧ V.order = -3 ∧ U.leadingCoeff = 1 ∧ V.leadingCoeff = 1 ∧
      (∀ m, v (U.coeff m) ≤ 1) ∧ (∀ m, v (V.coeff m) ≤ 1) ∧ v (r^2*(a:E)+β) ≤ 1 := pole_elimination a b e χ i kill v ι r hd

end

section
variable {E : Type} [Field E] [NumberField E]

example (v : FinitePlace E) (a b : ℚ) (e : b^2=a^3-2*a) {n : ℕ}
    (χ : Fin n → A →ₐ[ℚ] E) (i : Fin n) (kill : ∀ f ∈ ideal a b e, χ i f = 0)
    (ι : A →ₐ[ℚ] E⸨X⸩) (r : E) (hd : IsDivisorDisc 1 χ v.1 ι r) :
    v (r^4 * (288/(↑(a^2/2:ℚ).den:E))) ≤ 1 := finite_radius v a b e χ i kill ι r hd

example (v : InfinitePlace E) (a b : ℚ) (e : b^2=a^3-2*a) {n : ℕ}
    (χ : Fin n → A →ₐ[ℚ] E) (i : Fin n) (kill : ∀ f ∈ ideal a b e, χ i f = 0)
    (ι : A →ₐ[ℚ] E⸨X⸩) (r : E) (hd : IsDivisorDisc 1 χ v.1 ι r) :
    let f := a^2/2
    v (r^4 * (288/(f.den:E))) ≤ 78339 / (max f.num.natAbs f.den : ℕ) := infinite_radius v a b e χ i kill ι r hd

end

example (a b : ℚ) (e : b^2=a^3-2*a) (h : ℝ) (H : DivisorHeightLe 1 (ideal a b e) h) :
    w a ≤ h + (1/4)*Real.log 78339 := lower a b e h H

example (a b : ℚ) (e : b^2=a^3-2*a) :
    (∀ h, DivisorHeightLe 1 (RingHom.ker (value a b e).toRingHom) h → (Height.logHeight₁ (a^2/2) / 4) ≤ h+(1/4)*Real.log 78339) ∧
    DivisorHeightLe 1 (RingHom.ker (value a b e).toRingHom) ((Height.logHeight₁ (a^2/2) / 4) + Real.log 2) := two_sided a b e

example (q : rationalModel.toAffine.Point) (hq : q ≠ 0) :
    ∃ (a b : ℚ) (ns : rationalModel.toAffine.Nonsingular a b) (e : b^2 = a^3-2*a),
      q = .some a b ns ∧
      (∀ h, DivisorHeightLe 1 (ideal a b e) h → w a ≤ h+(1/4)*Real.log 78339) ∧
      DivisorHeightLe 1 (ideal a b e) (w a + Real.log 2) := all_nonzero_points q hq

-- The point with x = 0 and the nonintegral point 2P are both in the theorem's domain.
example : DivisorHeightLe 1 (ideal 0 0 (by norm_num)) (Real.log 2) := by
  simpa [w] using upper 0 0 (by norm_num)
example (h : ℝ) (H : DivisorHeightLe 1 (ideal (9/4) (-21/8) (by norm_num)) h) :
    Height.logHeight₁ ((9/4 : ℚ)^2/2) / 4 ≤ h + Real.log 78339 / 4 := by
  have hq := lower (9/4) (-21/8) (by norm_num) h H
  change w (9/4) ≤ h + Real.log 78339 / 4
  linarith only [hq]
-- Projective heights at the three rational benchmark coordinates.
example : w (-1) = Real.log 2 / 4 ∧ w (9/4) = Real.log 81 / 4 ∧
    w (-1/169) = Real.log 57122 / 4 := by
  norm_num [w,Rat.logHeight₁_eq_log_max]
end EllipticTests
end Wave16.M92.Consumer
