import SharpMordellConjecture
import Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation
import Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent

/-! # Finite-place logarithmic differentials and elliptic divisor discs

The tensor obstruction is on the two-variable rational function field. The marked
line uses the scheme's reciprocal coordinate at infinity. The elliptic bounds
use the affine coordinate ring in its canonical Catalan expansion and the kernel
of evaluation at an arbitrary rational affine point. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

/-! ## The Gauss valuation and the ordinary triangle inequality -/

open SharpMordellConjecture.Arithmetic KaehlerDifferential
open scoped TensorProduct LaurentSeries Polynomial nonZeroDivisors NNReal
namespace Wave16.M92
namespace Plane
open Wave16.LaneA.Plane

abbrev P := MvPolynomial (Fin 2) ℚ
abbrev T := Polynomial ℚ
abbrev S := Polynomial T

/-- The outer indeterminate is s and the coefficient indeterminate is t. -/
def splitVars : P ≃+* S := (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv.trans
  (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv)

private theorem split_C (a : ℚ) : splitVars (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  simp [splitVars, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv]

private def polyAbs {R : Type} [CommRing R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (h : IsNonarchimedean v) : AbsoluteValue R[X] ℝ :=
  letI := Polynomial.gaussNorm_isAbsoluteValue h (show (0 : ℝ) < 1 from zero_lt_one)
  IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm v 1)

private theorem polyAbs_nonarch {R : Type} [CommRing R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (h : IsNonarchimedean v) : IsNonarchimedean (polyAbs v h) :=
  Polynomial.isNonarchimedean_gaussNorm v h zero_le_one

private theorem padic_nonarch (p : ℕ) [Fact p.Prime] : IsNonarchimedean (Rat.AbsoluteValue.padic p) :=
  fun x y => by
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast (padicNorm.nonarchimedean (p := p) (q := x) (r := y))

private def gaussAbs (p : ℕ) [Fact p.Prime] : AbsoluteValue P ℝ :=
  let v := Rat.AbsoluteValue.padic p
  let h := padic_nonarch p
  (polyAbs (polyAbs v h) (polyAbs_nonarch v h)).comp (f := splitVars.toRingHom) splitVars.injective

private theorem gauss_nonarch (p : ℕ) [Fact p.Prime] : IsNonarchimedean (gaussAbs p) := by
  intro x y
  change Polynomial.gaussNorm _ 1 (splitVars (x+y)) ≤ _
  rw [map_add]
  exact polyAbs_nonarch _ (polyAbs_nonarch _ (padic_nonarch p)) _ _

private def polyVal (p : ℕ) [Fact p.Prime] : Valuation P ℝ≥0 where
  toFun f := ⟨gaussAbs p f, (gaussAbs p).nonneg f⟩
  map_zero' := NNReal.eq (map_zero _)
  map_one' := NNReal.eq (map_one _)
  map_mul' f g := NNReal.eq (map_mul _ f g)
  map_add_le_max' := gauss_nonarch p

private theorem denom_nonzero (p : ℕ) [Fact p.Prime] : P⁰ ≤ (polyVal p).supp.primeCompl := by
  intro f hf
  change polyVal p f ≠ 0
  intro hz
  exact mem_nonZeroDivisors_iff_ne_zero.mp hf ((gaussAbs p).eq_zero.mp (congrArg NNReal.toReal hz))

def gauss (p : ℕ) [Fact p.Prime] : Valuation K ℝ≥0 := (polyVal p).extendToLocalization (denom_nonzero p) K

theorem gauss_base (p : ℕ) [Fact p.Prime] (a : ℚ) :
    algebraMap ℚ K a ∈ (gauss p).valuationSubring ↔ Rat.AbsoluteValue.padic p a ≤ 1 := by
  change gauss p (algebraMap ℚ K a) ≤ 1 ↔ _
  rw [IsScalarTower.algebraMap_apply ℚ P K, gauss, Valuation.extendToLocalization_apply_map_apply]
  change Polynomial.gaussNorm _ 1 (splitVars (MvPolynomial.C a)) ≤ (1:ℝ) ↔ _
  rw [split_C, Polynomial.gaussNorm_C]
  change Polynomial.gaussNorm _ 1 (Polynomial.C a) ≤ (1:ℝ) ↔ _
  rw [Polynomial.gaussNorm_C]

abbrev squares := SmoothCurve.power ℚ 2 (ω 0) + SmoothCurve.power ℚ 2 (ω 1)

theorem scaled_fails (p : ℕ) [Fact p.Prime] (a : K) (ha : a ≠ 0) :
    ¬ SmoothCurve.IsLogarithmic (a • squares) (Rat.AbsoluteValue.padic p) := by
  intro h
  obtain ⟨c, _, u, eq⟩ := h (gauss p).valuationSubring (gauss_base p)
  apply sum_ne_pure (a⁻¹ * c) (u⁻¹ • D ℚ K u)
  simpa [smul_smul, ha] using congrArg (a⁻¹ • ·) eq

theorem no_seminorm (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∃ N : (⨂[K]^2 Ω[K⁄ℚ]) → ℝ,
      (∀ (a : ℚ) τ, N (a • τ) = Rat.AbsoluteValue.padic p a * N τ) ∧
      (∀ τ σ, N (τ + σ) ≤ N τ + N σ) ∧
      ∀ τ, N τ ≤ 1 ↔ SmoothCurve.IsLogarithmic τ (Rat.AbsoluteValue.padic p) := by
  rintro ⟨N, hom, tri, ball⟩
  have good (i : Fin 2) : N (SmoothCurve.power ℚ 2 (ω i)) ≤ 1 :=
    (ball _).mpr fun W _ => ⟨1, W.one_mem, x i, (one_smul K _).symm⟩
  have bound : N squares ≤ 2 := (tri _ _).trans (by linarith [good 0, good 1])
  have hpn : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have scale : Rat.AbsoluteValue.padic p (p : ℚ) = (p : ℝ)⁻¹ := by
    simp [padicNorm.padicNorm_p_of_prime]
  have ok : N ((p:ℚ) • squares) ≤ 1 := by
    rw [hom, scale, ← div_eq_inv_mul, div_le_iff₀ hp0, one_mul]
    exact bound.trans hpn
  apply scaled_fails p (algebraMap ℚ K (p : ℚ)) (by simp [hp.out.ne_zero])
  rw [map_natCast, Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul ℚ]
  exact (ball _).mp ok
end Plane
end Wave16.M92
namespace Wave16.M92.Plane
open Wave16.LaneA.Plane
open scoped NNReal nonZeroDivisors Polynomial
abbrev ZP := MvPolynomial (Fin 2) ℤ
attribute [local instance] MvPolynomial.algebraMvPolynomial
/-- The usual inclusion of integer polynomials in the two-variable fraction field. -/
def integerMap : ZP →+* K := (algebraMap P K).comp (MvPolynomial.map (Int.castRingHom ℚ))
local instance : Algebra ZP K := integerMap.toAlgebra
local instance : SMul ZP K := (inferInstance : Algebra ZP K).toSMul
private theorem integer_inj : Function.Injective integerMap :=
  (IsFractionRing.injective P K).comp (MvPolynomial.map_injective _ Int.cast_injective)
local instance : FaithfulSMul ZP K := (faithfulSMul_iff_algebraMap_injective ..).mpr integer_inj
private theorem integer_fraction : IsFractionRing ZP K := by
  classical
  apply IsFractionRing.of_field
  intro x
  obtain ⟨u,v,_,eq⟩ := IsFractionRing.div_surjective P x
  let M := (nonZeroDivisors ℤ).map (MvPolynomial.C (σ:=Fin 2))
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finset M ({u,v}:Finset P)
  obtain ⟨U,hU⟩ := hc u (by simp)
  obtain ⟨V,hV⟩ := hc v (by simp)
  have cn : algebraMap P K (algebraMap ZP P c) ≠ 0 :=
    ((IsLocalization.map_units P c).map (algebraMap P K)).ne_zero
  refine ⟨U,V,eq.symm.trans ?_⟩
  change _ = algebraMap P K (algebraMap ZP P U) / algebraMap P K (algebraMap ZP P V)
  rw [hU,hV,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,mul_div_mul_left _ _ cn]
attribute [local instance] integer_fraction

private theorem split_coeff (f : P) (i j : ℕ) :
    ((splitVars f).coeff i).coeff j = f.coeff (Finsupp.cons i (Finsupp.single default j)) := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingHom (MvPolynomial.finSuccEquiv ℚ 1 f)).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  exact (MvPolynomial.coeff_uniqueAlgEquiv ℚ _ j).trans (MvPolynomial.finSuccEquiv_coeff_coeff _ f i)

private theorem gauss_coefficients (p : ℕ) [Fact p.Prime] (f : P) :
    (∃ m, (gauss p (algebraMap P K f) : ℝ) = Rat.AbsoluteValue.padic p (f.coeff m)) ∧
    ∀ m, Rat.AbsoluteValue.padic p (f.coeff m) ≤ (gauss p (algebraMap P K f) : ℝ) := by
  rw [gauss,Valuation.extendToLocalization_apply_map_apply]
  let v := Rat.AbsoluteValue.padic p
  let v' := polyAbs v (padic_nonarch p)
  change (∃ m, Polynomial.gaussNorm v' 1 (splitVars f) = v (f.coeff m)) ∧
    ∀ m, v (f.coeff m) ≤ Polynomial.gaussNorm v' 1 (splitVars f)
  constructor
  · obtain ⟨i,hi⟩ := Polynomial.exists_eq_gaussNorm v' 1 (splitVars f)
    obtain ⟨j,hj⟩ := Polynomial.exists_eq_gaussNorm v 1 ((splitVars f).coeff i)
    simp only [one_pow,mul_one] at hi hj
    exact ⟨_,hi.trans (hj.trans (congrArg v (split_coeff f i j)))⟩
  · intro m
    let i := m 0
    let j := m.tail default
    have hm : Finsupp.cons i (Finsupp.single default j) = m :=
      (congrArg (Finsupp.cons i) (Finsupp.unique_single m.tail).symm).trans (Finsupp.cons_tail m)
    have hi := Polynomial.le_gaussNorm v' (splitVars f) (zero_le_one : (0:ℝ) ≤ 1) i
    have hj := Polynomial.le_gaussNorm v ((splitVars f).coeff i) (zero_le_one : (0:ℝ) ≤ 1) j
    simp only [one_pow,mul_one] at hi hj
    rw [split_coeff,hm] at hj
    exact hj.trans hi

def pIdeal (p : ℕ) : Ideal ZP := Ideal.span {MvPolynomial.C (p:ℤ)}
private theorem prime_constant (p : ℕ) [hp : Fact p.Prime] :
    Prime (MvPolynomial.C (p:ℤ) : ZP) :=
  (MvPolynomial.prime_C_iff _).mpr (Nat.prime_iff_prime_int.mp hp.out)
instance pIdeal_prime (p : ℕ) [Fact p.Prime] : (pIdeal p).IsPrime :=
  (Ideal.span_singleton_prime (prime_constant p).ne_zero).mpr (prime_constant p)

private theorem integer_value (p : ℕ) [Fact p.Prime] (f : ZP) :
    gauss p (integerMap f) ≤ 1 ∧ (gauss p (integerMap f) < 1 ↔ f ∈ pIdeal p) := by
  let F := MvPolynomial.map (Int.castRingHom ℚ) f
  obtain ⟨⟨m,hm⟩,hh⟩ := gauss_coefficients p F
  have cf (n) : F.coeff n = (f.coeff n : ℚ) := MvPolynomial.coeff_map ..
  have iff' (n) : Rat.AbsoluteValue.padic p (F.coeff n) < 1 ↔ (p:ℤ) ∣ f.coeff n := by
    rw [cf,Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.int_lt_one_iff (p:=p) (f.coeff n)
  change (gauss p (algebraMap P K F) : ℝ) ≤ 1 ∧ ((gauss p (algebraMap P K F) : ℝ) < 1 ↔ _)
  rw [pIdeal,Ideal.mem_span_singleton,MvPolynomial.C_dvd_iff_dvd_coeff]
  refine ⟨?_,fun h n => (iff' n).mp ((hh n).trans_lt h),fun h => hm ▸ (iff' m).mpr (h m)⟩
  rw [hm,cf,Rat.AbsoluteValue.padic_eq_padicNorm]
  exact_mod_cast padicNorm.of_int (p:=p) (f.coeff m)

/-- The localization of ℤ[s,t] at its vertical prime (p), embedded in K. -/
def primeLocal (p : ℕ) [Fact p.Prime] : Subring K :=
  (Localization.subalgebra.ofField K (pIdeal p).primeCompl (pIdeal p).primeCompl_le_nonZeroDivisors).toSubring

theorem gauss_localization (p : ℕ) [Fact p.Prime] :
    (gauss p).valuationSubring.toSubring = primeLocal p := by
  ext x
  change gauss p x ≤ 1 ↔ ∃ u v : ZP, ∃ _ : v ∈ (pIdeal p).primeCompl, x = integerMap u * (integerMap v)⁻¹
  constructor
  · intro hx
    let u := IsFractionRing.num ZP x
    let v := IsFractionRing.den ZP x
    have h : integerMap u / integerMap v = x := IsFractionRing.mk'_num_den' ZP x
    have vn : integerMap v ≠ 0 := (map_ne_zero_iff _ integer_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp v.2)
    have le : gauss p (integerMap u) ≤ gauss p (integerMap v) := by
      rw [←h,map_div₀,div_le_one (show 0 < gauss p (integerMap v) from pos_iff_ne_zero.mpr ((map_ne_zero _).mpr vn))] at hx
      exact hx
    refine ⟨u,v,?_,by simpa [div_eq_mul_inv] using h.symm⟩
    intro hpv
    have hu := ((integer_value p u).2).mp (le.trans_lt ((integer_value p v).2.mpr hpv))
    exact (prime_constant p).not_isUnit ((IsFractionRing.num_den_reduced ZP x)
      (Ideal.mem_span_singleton.mp hu) (Ideal.mem_span_singleton.mp hpv))
  · rintro ⟨u,v,hv,rfl⟩
    have one : gauss p (integerMap v) = 1 := le_antisymm (integer_value p v).1
      (le_of_not_gt (fun h => hv ((integer_value p v).2.mp h)))
    rw [map_mul,map_inv₀,one,inv_one,mul_one]
    exact (integer_value p u).1
end Wave16.M92.Plane

/-! ## Rational first integrals and tensor rank on the plane -/

open SharpMordellConjecture.Arithmetic KaehlerDifferential
open scoped TensorProduct LaurentSeries Polynomial nonZeroDivisors
namespace Wave16.M92.Plane
open Wave16.LaneA.Plane Polynomial
private def readPoly : S →+* K := (algebraMap P K).comp splitVars.symm.toRingHom
private theorem read_inj : Function.Injective readPoly := (IsFractionRing.injective P K).comp splitVars.symm.injective
private theorem split_s : splitVars (MvPolynomial.X 0) = X := by
  simp [splitVars, MvPolynomial.finSuccEquiv_X_zero]
private theorem split_t : splitVars (MvPolynomial.X 1) = C X := by
  change splitVars (MvPolynomial.X (0 : Fin 1).succ) = _
  change Polynomial.map _ (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv]
private theorem read_s : readPoly X = x 0 := by
  rw [←split_s]; simp [readPoly,x]
private theorem read_t : readPoly (C (X : T)) = x 1 := by
  rw [←split_t]; simp [readPoly,x]
private theorem read_const (c : ℚ) : readPoly (C (C c)) = algebraMap ℚ K c := by
  have hs : splitVars (MvPolynomial.C c) = C (C c) := by
    simp [splitVars,MvPolynomial.finSuccEquiv_apply,MvPolynomial.uniqueAlgEquiv]
  rw [←hs,readPoly,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  exact (IsScalarTower.algebraMap_apply ℚ P K c).symm

private theorem basis_exists : ∃ B : Module.Basis (Fin 2) K Ω[K⁄ℚ], ∀ i, B i = D ℚ K (x i) := by
  apply Wave16.LaneA.differential_basis ℚ x
  have : Algebra.IsAlgebraic P K := IsLocalization.isAlgebraic K (nonZeroDivisors P)
  exact (IsTranscendenceBasis.mvPolynomial (Fin 2) ℚ).algebraMap_comp

private def B := Classical.choose basis_exists
local instance : SMul ℚ K := (inferInstance : Algebra ℚ K).toSMul
local instance : Module ℚ K := (inferInstance : Algebra ℚ K).toModule
local instance : IsScalarTower ℚ K K := IsScalarTower.rat
private def partialD (i : Fin 2) : Derivation ℚ K K := (B.coord i).compDer (D ℚ K)
private theorem partial_x (i j : Fin 2) : partialD i (x j) = if j = i then 1 else 0 := by
  change B.coord i (D ℚ K (x j)) = _
  rw [← Classical.choose_spec basis_exists j]
  simp [B,Module.Basis.coord_apply, Finsupp.single_apply]

def fieldD : Derivation ℚ K K := partialD 1 - x 0 • partialD 0
private theorem on_s : fieldD (x 0) = - x 0 := by simp [fieldD,partial_x]
private theorem on_t : fieldD (x 1) = 1 := by simp [fieldD,partial_x]

private theorem read_C (g : T) : readPoly (C g) = aeval (x 1) g := by
  have H : readPoly.comp (C : T →+* S) = (aeval (x 1)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c; exact (read_const c).trans (aeval_C ..).symm
    · exact read_t.trans (aeval_X _).symm
  exact RingHom.congr_fun H g

/-- The coefficient of s^i is acted on by d/dt minus i. -/
private def flow (f : S) : S :=
  f.sum fun i g => monomial i (g.derivative - (i:T)*g)

private theorem flow_coeff (f : S) (i : ℕ) : (flow f).coeff i = (f.coeff i).derivative - (i:T)*f.coeff i := by
  classical
  rw [flow, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · intro hi; simp [notMem_support_iff.mp hi]

private theorem flow_degree (f : S) : (flow f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [flow_coeff, coeff_eq_zero_of_natDegree_lt hn]

private theorem fieldD_read (f : S) : fieldD (readPoly f) = readPoly (flow f) := by
  classical
  have decomp := f.as_sum_support_C_mul_X_pow
  conv_lhs => rw [decomp]
  rw [flow, Polynomial.sum_def, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_pow, read_C, read_s, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.map_aeval, on_t, on_s, smul_eq_mul,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, read_C, map_sub,map_natCast,map_pow,read_s]
  cases i <;> (simp [pow_succ]; try ring)

private theorem eigen_coeff {g h : T} (hg : g ≠ 0) (he : g.derivative = g*h) :
    h = 0 ∧ g = C (g.coeff 0) := by
  have hd : g.derivative = 0 := by
    by_contra dn
    have hn : h ≠ 0 := fun hz => dn (by simp [he,hz])
    have lt := degree_derivative_lt hg
    rw [he,degree_mul] at lt
    have hl : (0 : WithBot ℕ) ≤ h.degree := by rw [degree_eq_natDegree hn]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    exact (not_lt_of_ge (le_add_of_nonneg_right hl)) lt
  exact ⟨(mul_eq_zero.mp (he.symm.trans hd)).resolve_left hg,eq_C_of_derivative_eq_zero hd⟩

/-- An eigenpolynomial for this flow has a single power of s and constant coefficient in t. -/
private theorem eigen_shape {f h : S} (hf : f ≠ 0) (eq : flow f = f*h) :
    h = C (-(f.natDegree:T)) ∧
    f = monomial f.natDegree (C ((f.coeff f.natDegree).coeff 0)) := by
  classical
  have hh : h.natDegree = 0 := by
    by_cases hz : h=0
    · simp [hz]
    have hd := flow_degree f
    rw [eq,natDegree_mul hf hz] at hd
    omega
  let k := h.coeff 0
  have hk : h = C k := eq_C_of_natDegree_eq_zero hh
  have row (i : ℕ) (hi : f.coeff i ≠ 0) :
      k = -(i:T) ∧ f.coeff i = C ((f.coeff i).coeff 0) := by
    have he := congrArg (fun g : S => g.coeff i) eq
    change (flow f).coeff i = (f*h).coeff i at he
    rw [flow_coeff,hk,coeff_mul_C] at he
    have eq' : (f.coeff i).derivative = (f.coeff i)*(k+(i:T)) := by linear_combination he
    obtain ⟨hk',hc⟩ := eigen_coeff hi eq'
    exact ⟨eq_neg_of_add_eq_zero_left hk',hc⟩
  obtain ⟨hk',hc⟩ := row f.natDegree (leadingCoeff_ne_zero.mpr hf)
  refine ⟨hk.trans (congrArg C hk'), ?_⟩
  apply Polynomial.ext
  intro i
  rw [coeff_monomial]
  split_ifs with hi
  · subst i; exact hc
  · by_contra hz
    have he := (row i hz).1
    exact hi (by exact_mod_cast neg_injective (hk'.symm.trans he))

/-- The only rational first integrals of ∂t − s∂s are the base constants. -/
theorem fieldD_constants (u : K) : fieldD u = 0 ↔ ∃ c : ℚ, algebraMap ℚ K c = u := by
  refine ⟨fun hu => ?_, ?_⟩
  · by_cases uz : u = 0
    · exact ⟨0,by simp [uz]⟩
    let n := IsFractionRing.num P u
    let d : P := IsFractionRing.den P u
    let f := splitVars n
    let g := splitVars d
    have fn : f ≠ 0 := (map_ne_zero_iff _ splitVars.injective).mpr ((IsFractionRing.num_eq_zero u).not.mpr uz)
    have gd : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den P u).property
    have gn : g ≠ 0 := (map_ne_zero_iff _ splitVars.injective).mpr gd
    have rg : readPoly g ≠ 0 := (map_ne_zero_iff _ read_inj).mpr gn
    have reduced : IsRelPrime f g := IsRelPrime.of_map splitVars.symm (by
      simp only [f,g,RingEquiv.symm_apply_apply]
      exact IsFractionRing.num_den_reduced P u)
    have rep : readPoly f / readPoly g = u := by
      simp [readPoly,f,g,n,d]
    have eu := congrArg fieldD ((div_eq_iff rg).mp rep)
    change fieldD (readPoly f) = fieldD (u * readPoly g) at eu
    rw [Derivation.leibniz,hu,smul_zero,add_zero,smul_eq_mul] at eu
    have cross : flow f * g = f * flow g := by
      apply read_inj
      rw [map_mul,map_mul,←fieldD_read,←fieldD_read,eu,←rep]
      field_simp
    obtain ⟨h,he⟩ := reduced.dvd_of_dvd_mul_right (show f ∣ flow f * g from cross ▸ dvd_mul_right _ _)
    have ge : flow g = g*h := by
      apply mul_left_cancel₀ fn
      rw [←cross,he]; ring
    obtain ⟨h1,e1⟩ := eigen_shape fn he
    obtain ⟨h2,e2⟩ := eigen_shape gn ge
    have deg : f.natDegree = g.natDegree := by
      exact_mod_cast neg_injective (Polynomial.C_injective (h1.symm.trans h2))
    let a := (f.coeff f.natDegree).coeff 0
    let b := (g.coeff g.natDegree).coeff 0
    have fr : readPoly f = algebraMap ℚ K a * (x 0)^f.natDegree := by
      conv_lhs => rw [e1,← C_mul_X_pow_eq_monomial,map_mul,read_const,map_pow,read_s]
    have gr : readPoly g = algebraMap ℚ K b * (x 0)^g.natDegree := by
      conv_lhs => rw [e2,← C_mul_X_pow_eq_monomial,map_mul,read_const,map_pow,read_s]
    have sx : x 0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective P K)).mpr (MvPolynomial.X_ne_zero 0)
    exact ⟨a/b, by rw [←rep,fr,gr,deg,mul_div_mul_right _ _ (pow_ne_zero _ sx),map_div₀]⟩
  · rintro ⟨c,rfl⟩; exact fieldD.map_algebraMap c

def theta : Ω[K⁄ℚ] := D ℚ K (x 0) + x 0 • D ℚ K (x 1)

private def squareTest (L : Ω[K⁄ℚ] →ₗ[K] K) : (⨂[K]^2 Ω[K⁄ℚ]) →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin 2) K).compLinearMap fun _ => L)
private theorem squareTest_apply (L : Ω[K⁄ℚ] →ₗ[K] K) (z : Ω[K⁄ℚ]) :
    squareTest L (SmoothCurve.power ℚ 2 z) = (L z)^2 := by
  simp [squareTest,SmoothCurve.power,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, pow_two]

theorem theta_annihilated : fieldD.liftKaehlerDifferential theta = 0 := by
  simp [theta,on_s,on_t]

theorem theta_square_ne : SmoothCurve.power ℚ 2 theta ≠ 0 := by
  intro h
  have H := congrArg (squareTest (partialD 0).liftKaehlerDifferential) h
  simp [squareTest_apply,theta,partial_x] at H

theorem theta_square_fails (p : ℕ) [Fact p.Prime] :
    ¬ SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ 2 theta) (Rat.AbsoluteValue.padic p) := by
  intro h
  obtain ⟨c,_,u,eq⟩ := h (gauss p).valuationSubring (gauss_base p)
  have cn : c ≠ 0 := fun hz => theta_square_ne (by simpa [hz] using eq)
  have zerosq : SmoothCurve.power ℚ 2 (0 : Ω[K⁄ℚ]) = 0 :=
    (PiTensorProduct.tprod K).map_coord_zero (0 : Fin 2) rfl
  have un : u ≠ 0 := by
    intro hz
    apply theta_square_ne
    simpa [hz,zerosq] using eq
  have test := congrArg (squareTest fieldD.liftKaehlerDifferential) eq
  simp only [map_smul,squareTest_apply,theta_annihilated,zero_pow (by decide : 2 ≠ 0),
    Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul] at test
  have hu : fieldD u = 0 := by
    by_contra nz
    exact (mul_ne_zero cn (pow_ne_zero 2 (mul_ne_zero (inv_ne_zero un) nz))) test.symm
  obtain ⟨q,rfl⟩ := (fieldD_constants u).mp hu
  apply theta_square_ne
  rw [(D ℚ K).map_algebraMap q,smul_zero,zerosq,smul_zero] at eq
  exact eq

private def euler (i : Fin 2) : Ω[K⁄ℚ] →ₗ[K] K :=
  x i • (partialD i).liftKaehlerDifferential

/-- Contract the two tensor slots with the Euler derivations in s and t. -/
def eulerEntry (i j : Fin 2) : (⨂[K]^2 Ω[K⁄ℚ]) →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin 2) K).compLinearMap ![euler i, euler j])

def eulerMatrix (ξ : ⨂[K]^2 Ω[K⁄ℚ]) : Matrix (Fin 2) (Fin 2) K := fun i j => eulerEntry i j ξ

private theorem euler_square (i j : Fin 2) (z : Ω[K⁄ℚ]) :
    eulerEntry i j (SmoothCurve.power ℚ 2 z) = euler i z * euler j z := by
  simp [eulerEntry,SmoothCurve.power,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,Fin.prod_univ_two]

private theorem euler_x_ne (i : Fin 2) : x i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective P K)).mpr (MvPolynomial.X_ne_zero i)

private theorem euler_dlog (i j : Fin 2) : euler i (ω j) = if j=i then 1 else 0 := by
  simp only [euler,ω,LinearMap.smul_apply,map_smul,Derivation.liftKaehlerDifferential_comp_D,partial_x,smul_eq_mul]
  split_ifs with h
  · subst j; simp [euler_x_ne]
  · simp

theorem determinant_scaled (a : K) : (eulerMatrix (a • squares)).det = a^2 := by
  rw [Matrix.det_fin_two]
  simp [eulerMatrix,squares,euler_square,euler_dlog,pow_two]

theorem theta_square_rank : (eulerMatrix (SmoothCurve.power ℚ 2 theta)).rank = 1 := by
  let v (i : Fin 2) := euler i theta
  have eq : eulerMatrix (SmoothCurve.power ℚ 2 theta) = Matrix.vecMulVec v v := by
    ext i j; exact euler_square i j theta
  rw [eq]
  apply le_antisymm (Matrix.rank_vecMulVec_le v v)
  let z : Fin 1 → Fin 2 := fun _ => 0
  have nz : v 0 ≠ 0 := by simpa [v,euler,theta,partial_x] using euler_x_ne 0
  have minor : ((Matrix.vecMulVec v v).submatrix z z).det ≠ 0 := by
    rw [Matrix.det_fin_one]; exact mul_ne_zero nz nz
  have le := Matrix.rank_submatrix_le (Matrix.vecMulVec v v) z z
  simpa only [Matrix.rank_of_det_ne_zero minor,Fintype.card_fin] using le
end Wave16.M92.Plane

/-! ## The three marked points on the projective line -/

open SharpMordellConjecture.Arithmetic SharpMordellP1 KaehlerDifferential
open scoped TensorProduct LaurentSeries Polynomial
namespace Wave16.M92.Line
open Polynomial
abbrev K := (curve ℚ).field
abbrev t := variableFn ℚ 1
abbrev z := variableFn ℚ 0
abbrev j := expansion ℚ
def lin (d : ℚ) : ℚ[X] := 1 - C d * X
def u (d e : ℚ) : K := inField ℚ 1 (lin d) / inField ℚ 1 (lin e)
def scalar (d e : ℚ) : K := inField ℚ 1 (C (e-d)) / inField ℚ 1 (lin d * lin e)
def marks (a c : ℚ) : Set (curve ℚ).X :=
  {(point ℚ 0 0).centre, (point ℚ 0 a).centre, (point ℚ 0 c).centre}

private theorem lin_eval (d : ℚ) : (lin d).eval 0 = 1 := by simp [lin]
private theorem lin_ne (d : ℚ) : lin d ≠ 0 := fun h => by simpa [h] using lin_eval d
private theorem lin_field_ne (d : ℚ) : inField ℚ 1 (lin d) ≠ 0 :=
  (map_ne_zero_iff _ (polynomial_injective ℚ 1)).mpr (lin_ne d)

theorem u_affine (d e : ℚ) :
    u d e = (z - algebraMap ℚ K d) / (z - algebraMap ℚ K e) := by
  have eqc (b : ℚ) : inField ℚ 1 (C b) = algebraMap ℚ K b :=
    RingHom.congr_fun (inField_constants ℚ 1) b
  have eq (b : ℚ) : inField ℚ 1 (lin b) = (z - algebraMap ℚ K b)*t := by
    simp only [lin, map_sub, map_one, map_mul, eqc]
    change 1 - _ * t = _
    rw [sub_mul, reciprocal ℚ]
  have ht : t ≠ 0 := by intro h; have hh := reciprocal ℚ; change z*t=1 at hh; simp [h] at hh
  rw [u, eq, eq, mul_div_mul_right _ _ ht]

private theorem difference (d e : ℚ) :
    (lin d).derivative * lin e - lin d * (lin e).derivative = C (e-d) := by
  simp [lin]; ring

private theorem coefficient_identity {F M : Type} [Field F] [Algebra ℚ F]
    [AddCommGroup M] [Module F M] [Module ℚ M] (δ : Derivation ℚ F M)
    (x : F) (d e : ℚ) (hd : aeval x (lin d) ≠ 0) (he : aeval x (lin e) ≠ 0) :
    (aeval x (lin d) / aeval x (lin e))⁻¹ • δ (aeval x (lin d) / aeval x (lin e)) =
      (aeval x (C (e-d)) / aeval x (lin d * lin e)) • δ x := by
  rw [differential_quotient ℚ, difference, smul_smul, map_mul]
  congr 1
  field_simp

theorem tensor_identity (d e : ℚ) (m : ℕ) :
    SmoothCurve.power ℚ m ((u d e)⁻¹ • D ℚ K (u d e)) =
      scalar d e ^ m • SmoothCurve.power ℚ m (D ℚ K t) := by
  have eq (f : ℚ[X]) : aeval t f = inField ℚ 1 f := RingHom.congr_fun (inField_aeval ℚ 1) f
  have h := coefficient_identity (D ℚ K) t d e (eq _ ▸ lin_field_ne d) (eq _ ▸ lin_field_ne e)
  simp only [eq] at h
  rw [show (u d e)⁻¹ • D ℚ K (u d e) = scalar d e • D ℚ K t from h, power_smul]

private theorem no_factor {w : (curve ℚ).X} (v : PrimeSpectrum ℚ[X]) (ev : chart ℚ 1 v = w)
    (b : ℚ) (off : w ≠ (point ℚ 0 b).centre) : lin b ∉ v.asIdeal := by
  by_cases hb : b=0
  · subst b; simpa [lin] using v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top
  intro hm
  have he : C (-b⁻¹) * lin b = X - C b⁻¹ := by
    unfold lin
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]
    simp [hb]; ring
  have h := centre_of_linear_factor ℚ 1 v b⁻¹ (he ▸ v.asIdeal.mul_mem_left _ hm)
  rw [reciprocal_point ℚ b hb] at h
  exact off (ev.symm.trans h)

theorem section_at_marks (a c d e : ℚ) (m : ℕ) (hne : e ≠ d)
    (hd : d ∈ ({0,a,c} : Set ℚ)) (he : e ∈ ({0,a,c} : Set ℚ)) :
    SmoothCurve.IsSection (point ℚ 1 0) (marks a c) m t (scalar d e ^ m) ((e-d)^m) := by
  let P := C ((e-d)^m)
  let Q := (lin d * lin e)^m
  have rep : scalar d e ^ m = inField ℚ 1 P / inField ℚ 1 Q := by simp [scalar,P,Q,div_pow]
  have at0 : Q.eval 0 = 1 := by simp [Q, lin_eval]
  have nonzero := pow_ne_zero m (sub_ne_zero.mpr hne)
  refine ⟨?_,?_,nonzero⟩
  · apply (Submodule.mem_iInf _).mpr
    intro w
    apply (Submodule.mem_iInf _).mpr
    intro hw
    have off (k : ℚ) (hk : k ∈ ({0,a,c}:Set ℚ)) : w ≠ (point ℚ 0 k).centre := by
      intro eqw
      rcases hk with h|h|h <;> subst k <;> simp [marks,eqw] at hw
    obtain ⟨v,ev⟩ := away_from_zero ℚ (off 0 (by simp))
    have nd := no_factor v ev d (off d hd)
    have ne := no_factor v ev e (off e he)
    have nq : Q ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem (v.isPrime.mem_of_pow_mem m h)).elim nd ne
    apply Submodule.subset_span
    refine ⟨scalar d e ^ m, ?_, fun _ => t, fun _ => ?_, rfl⟩
    · rw [rep,←ev]; exact regular_fraction_at ℚ 1 v P Q nq
    · rw [←ev]
      change inField ℚ 1 X ∈ @SmoothCurve.localRing (curve ℚ).X _ (chart ℚ 1 v)
      exact (by simpa only [map_one,div_one] using
        regular_fraction_at ℚ 1 v X 1 (v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top))
  · have hp : StalkValue ℚ (point ℚ 1 0).val (inField ℚ 1 P) ((e-d)^m) := by
      have v : StalkValue ℚ (point ℚ 1 0).val (inField ℚ 1 P) (P.eval 0) :=
        polynomial_value ℚ 1 (Polynomial.evalRingHom 0) P
      simpa only [P,eval_C] using v
    have hq : StalkValue ℚ (point ℚ 1 0).val (inField ℚ 1 Q) 1 := by
      have v : StalkValue ℚ (point ℚ 1 0).val (inField ℚ 1 Q) (Q.eval 0) :=
        polynomial_value ℚ 1 (Polynomial.evalRingHom 0) Q
      rwa [at0] at v
    have hv := value_div ℚ hp hq one_ne_zero
    obtain ⟨b,hb,eb⟩ := hv.witness
    rw [← rep] at hb
    rw [div_one] at eb
    let a0 := (e-d)^m
    apply (value_zero_iff ℚ (q:=(point ℚ 1 0).val) (a:=0) ?_).mpr rfl
    have hs : StalkValue ℚ (point ℚ 1 0).val (inField ℚ 1 (C a0)) ((C a0).eval 0) :=
      polynomial_value ℚ 1 (Polynomial.evalRingHom 0) (C a0)
    obtain ⟨s,hs,es⟩ := hs.witness
    have ec : inField ℚ 1 (C a0) = algebraMap ℚ K a0 := RingHom.congr_fun (inField_constants ℚ 1) a0
    refine ⟨⟨b-s, by rw [map_sub,hb,hs,ec], ?_⟩⟩
    change (AlgebraicGeometry.Scheme.stalkClosedPointTo _).hom (b-s) = 0
    rw [map_sub,eb,es]
    simp [a0]


private theorem poly_value (f : ℚ[X]) (hf : f.eval 0 ≠ 0) :
    (j (inField ℚ 1 f)).order = 0 ∧ (j (inField ℚ 1 f)).leadingCoeff = f.eval 0 := by
  rw [expansion_pol]
  have hc : (f : PowerSeries ℚ).constantCoeff = f.eval 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  simpa only [hc] using RemainingDiscForms.ps_zero_order (f : PowerSeries ℚ) (hc.trans_ne hf)

theorem expansion_value (d e : ℚ) (m : ℕ) (hne : e ≠ d) :
    (j (scalar d e ^ m)).order = 0 ∧ (j (scalar d e ^ m)).coeff 0 = (e-d)^m := by
  let P := C ((e-d)^m)
  let Q := (lin d * lin e)^m
  have p0 : P.eval 0 = (e-d)^m := eval_C
  have q0 : Q.eval 0 = 1 := by simp [Q,lin_eval]
  have hp := poly_value P (p0.trans_ne (pow_ne_zero _ (sub_ne_zero.mpr hne)))
  have hq := poly_value Q (q0.trans_ne one_ne_zero)
  have rep : scalar d e ^ m = inField ℚ 1 P / inField ℚ 1 Q := by simp [scalar,P,Q,div_pow]
  let U := j (inField ℚ 1 P)
  let V := j (inField ℚ 1 Q)
  have pu : U ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hp.2.trans_ne (p0.trans_ne (pow_ne_zero _ (sub_ne_zero.mpr hne))))
  have qv : V ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hq.2.trans_ne (q0.trans_ne one_ne_zero))
  have ho : (U / V).order = 0 := by
    rw [div_eq_mul_inv, HahnSeries.order_mul pu (inv_ne_zero qv), RemainingDiscForms.ord_inv qv,hp.1,hq.1]; norm_num
  rw [rep,map_div₀]
  refine ⟨ho,?_⟩
  change (U/V).coeff 0 = _
  rw [←ho,←HahnSeries.leadingCoeff_eq,RemainingDiscForms.lc_div,hp.2,hq.2,p0,q0,div_one]

/-- A valuation ring containing the constants and an element with a pole at
infinity contains the affine coordinate. No restriction on its rank is used. -/
private theorem affine_mem (W : ValuationSubring K) (const : ∀ a, algebraMap ℚ K a ∈ W)
    (trigger : ∃ y ∈ W, (j y).order < 0) : z ∈ W := by
  classical
  by_contra outside
  have reci : z*t=1 := reciprocal ℚ
  have ht : t ∈ W := (eq_inv_of_mul_eq_one_right reci) ▸ (W.mem_or_inv_mem z).resolve_left outside
  let φ := inField ℚ 1
  have const_eq (c : ℚ) : φ (C c) = algebraMap ℚ K c := RingHom.congr_fun (inField_constants ℚ 1) c
  have poly (f : ℚ[X]) : φ f ∈ W := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact W.toSubring.add_mem hf hg
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,const_eq]
      exact W.toSubring.mul_mem (const a) (W.pow_mem ht _)
  obtain ⟨y,hy,neg⟩ := trigger
  let _ := φ.toAlgebra
  let _ := field_fractions ℚ 1
  obtain ⟨P,Q,red,eq⟩ := IsFractionRing.exists_reduced_fraction ℚ[X] y
  rw [IsFractionRing.mk'_eq_div] at eq
  change φ P / φ Q = y at eq
  have qn : φ Q ≠ 0 := (map_ne_zero_iff _ (polynomial_injective ℚ 1)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp Q.property)
  have q0 : (Q:ℚ[X]).eval 0 = 0 := by
    by_contra h
    have val (f : ℚ[X]) : StalkValue ℚ (point ℚ 1 0).val (φ f) (f.eval 0) := polynomial_value ℚ 1 _ f
    obtain ⟨b,eb,_⟩ := (value_div ℚ (val P) (val Q) h).witness
    exact neg.not_ge (((expansion_isExpansion ℚ).2 y).mpr ⟨b,eb.trans eq⟩)
  have qx := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans q0)
  have p0 : P.eval 0 ≠ 0 := fun h => Polynomial.not_isUnit_X (R:=ℚ)
    (red (X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans h)) qx)
  obtain ⟨m,hm⟩ := qx
  have ep := congrArg φ (divX_mul_X_add P)
  simp only [map_add,map_mul,const_eq,coeff_zero_eq_eval_zero] at ep
  have cross := (div_eq_iff qn).mp eq
  rw [hm,map_mul] at cross
  have rel : algebraMap ℚ K (P.eval 0) = t*(y*φ m - φ P.divX) := by
    change φ P.divX * t + algebraMap ℚ K (P.eval 0) = φ P at ep
    change φ P = y*(t*φ m) at cross
    linear_combination ep + cross
  have zc : z*algebraMap ℚ K (P.eval 0) = y*φ m - φ P.divX := by
    rw [rel,←mul_assoc,reci,one_mul]
  apply outside
  rw [(eq_div_iff ((_root_.map_ne_zero (algebraMap ℚ K)).mpr p0)).mpr zc,div_eq_mul_inv,←map_inv₀]
  exact W.toSubring.mul_mem (W.toSubring.sub_mem (W.toSubring.mul_mem hy (poly m)) (poly _)) (const _)

theorem regularOff_eq : MilnorWood.regularOff j = RemainingDiscForms.lineRing ℚ := by
  apply le_antisymm
  · simpa only [RemainingDiscForms.lineRing,expansion_pole] using
      Wave16.LaneA.MarkedLine.regularOff_le_polynomials j (expansion_isExpansion ℚ)
  · rw [RemainingDiscForms.lineRing,← Algebra.adjoin_singleton_eq_range_aeval,Algebra.adjoin_le_iff,
      Set.singleton_subset_iff,←expansion_pole]
    exact Algebra.subset_adjoin ⟨z,affine_mem,rfl⟩

private theorem unit_over_base {L : Type} [Field L] [Algebra ℚ L] (v : AbsoluteValue ℚ ℝ)
    (q : ℚ) (hq : v q = 1) (W : ValuationSubring L) (ext : ∀ a, algebraMap ℚ L a ∈ W ↔ v a ≤ 1) :
    W.valuation (algebraMap ℚ L q) = 1 := by
  have qn : q ≠ 0 := fun h => zero_ne_one ((map_zero v).symm.trans (h ▸ hq))
  have hi := (ext q⁻¹).mpr (by rw [map_inv₀,hq,inv_one])
  apply (W.valuation_eq_one_iff ⟨_,(ext q).mpr hq.le⟩).mp
  apply IsUnit.of_mul_eq_one ⟨_,hi⟩
  apply Subtype.ext
  change algebraMap ℚ L q * algebraMap ℚ L q⁻¹ = 1
  rw [←map_mul,mul_inv_cancel₀ qn,map_one]

theorem laurent_identity (d e : ℚ) (m : ℕ) :
    j (scalar d e ^ m) = (LaurentSeries.derivative ℚ (j (u d e)) / j (u d e)) ^ m := by
  have E (f : ℚ[X]) : aeval (j t) f = j (inField ℚ 1 f) := by
    rw [aeval_algHom_apply]
    exact congrArg j (RingHom.congr_fun (inField_aeval ℚ 1) f)
  have linj (k : ℚ) : aeval (j t) (lin k) ≠ 0 := (E _).trans_ne ((map_ne_zero j).mpr (lin_field_ne k))
  have h := coefficient_identity (seriesDerivation ℚ) (j t) d e (linj d) (linj e)
  have dt : seriesDerivation ℚ (j t) = 1 := by
    change LaurentSeries.derivative ℚ (expansion ℚ (variableFn ℚ 1)) = 1
    rw [expansion_parameter]
    simp [LaurentSeries.derivative, ← HahnSeries.single_zero_one]
  simp only [E,dt,smul_eq_mul,mul_one,←map_div₀] at h
  change (j (u d e))⁻¹ * LaurentSeries.derivative ℚ (j (u d e)) = j (scalar d e) at h
  rw [map_pow,←h,div_eq_inv_mul]

theorem integral (d e : ℚ) (m : ℕ) (v : AbsoluteValue ℚ ℝ) :
    MilnorWood.IsIntegralForm m (MilnorWood.regularOff j) (j (scalar d e ^ m)) v := by
  rw [regularOff_eq]
  intro O _
  exact ⟨j (u d e),expansion_in_fraction_field ℚ _,by rw [laurent_identity,map_pow]⟩

theorem si10 (a b c : ℤ) (hab : a+b=c) (prim : IsCoprime a b)
    (ha : a ≠ 0) (hc : c ≠ 0) (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ∃ d e : ℚ, ((d,e) = ((c:ℚ),(0:ℚ)) ∨ (d,e) = ((a:ℚ),(0:ℚ)) ∨ (d,e) = ((c:ℚ),(a:ℚ))) ∧
      SmoothCurve.IsSection (point ℚ 1 0) (marks a c) m t (scalar d e ^ m) ((e-d)^m) ∧
      SmoothCurve.IsLogarithmic (SmoothCurve.power ℚ m ((u d e)⁻¹ • D ℚ K (u d e))) (Rat.AbsoluteValue.padic p) ∧
      MilnorWood.IsIntegralForm m (MilnorWood.regularOff j) (j (scalar d e ^ m)) (Rat.AbsoluteValue.padic p) ∧
      (j (scalar d e ^ m)).order = 0 ∧ (j (scalar d e ^ m)).coeff 0 = (e-d)^m ∧
      Rat.AbsoluteValue.padic p ((j (scalar d e ^ m)).coeff 0) = 1 ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] (W : ValuationSubring L),
        (∀ q, algebraMap ℚ L q ∈ W ↔ Rat.AbsoluteValue.padic p q ≤ 1) →
        W.valuation (algebraMap ℚ L ((j (scalar d e ^ m)).coeff 0)) = 1 := by
  have select : ∃ k : ℤ, (k=c ∨ k=a) ∧ ¬(p:ℤ) ∣ k := by
    by_cases h : (p:ℤ) ∣ c
    · refine ⟨a,Or.inr rfl,fun hpa => ?_⟩
      have hpb : (p:ℤ) ∣ b := by simpa [←hab] using dvd_sub h hpa
      exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).not_isUnit (prim.isUnit_of_dvd' hpa hpb)
    · exact ⟨c,Or.inl rfl,h⟩
  obtain ⟨k,hk,unit⟩ := select
  have kn : (0:ℚ) ≠ k := by rcases hk with rfl|rfl <;> exact_mod_cast Ne.symm (by assumption)
  have ev := expansion_value k 0 m kn
  have uk : Rat.AbsoluteValue.padic p (k:ℚ) = 1 := by
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast (padicNorm.int_eq_one_iff k).mpr unit
  have hv : Rat.AbsoluteValue.padic p ((j (scalar k 0 ^ m)).coeff 0) = 1 := by
    rw [ev.2,zero_sub,map_pow,AbsoluteValue.map_neg,uk,one_pow]
  refine ⟨k,0, ?_,section_at_marks a c k 0 m kn ?_ (by simp),?_,integral k 0 m (Rat.AbsoluteValue.padic p), ev.1, ev.2, hv, fun _ _ _ => unit_over_base _ _ hv⟩
  · rcases hk with rfl|rfl <;> simp
  · rcases hk with rfl|rfl <;> simp
  · exact fun W _ => ⟨1,W.one_mem,u k 0,(one_smul K _).symm⟩
end Wave16.M92.Line

/-! ## Weierstrass invariants and finite convolution bounds -/

open SharpMordellConjecture.Arithmetic MilnorWood NumberField
open scoped LaurentSeries PowerSeries Polynomial
namespace Wave16.M92.Elliptic
open Wave10Core
variable {F : Type} [Field F]

/-- The marked rational point of the affine curve in its Catalan expansion. -/
def value (a b : ℚ) (h : b^2=a^3-2*a) : A →ₐ[ℚ] ℚ := (pointMap a b h).comp coordEquiv.symm.toAlgHom
def ideal (a b : ℚ) (h : b^2=a^3-2*a) : Ideal A := RingHom.ker (value a b h).toRingHom
def w (a : ℚ) : ℝ := Height.logHeight₁ (a^2/2) / 4

theorem quotient_degree (a b : ℚ) (h : b^2=a^3-2*a) :
    Module.finrank ℚ (A ⧸ ideal a b h) = 1 := by
  have surj : Function.Surjective (value a b h) := fun q => ⟨algebraMap ℚ A q,(value a b h).commutes q⟩
  exact (Ideal.quotientKerAlgEquivOfSurjective surj).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

def transformed {R : Type} [CommRing R] (r β σ τ : R) : WeierstrassCurve R :=
  ⟨-2*σ, -3*β-σ^2, -2*τ, 3*β^2-2*r^4-2*σ*τ, -β^3+2*r^4*β-τ^2⟩

theorem invariants {R : Type} [CommRing R] (r β σ τ : R) :
    (transformed r β σ τ).b₂ = -12*β ∧ (transformed r β σ τ).c₄ = 96*r^4 ∧
    (transformed r β σ τ).Δ = 512*r^12 := by
  simp only [transformed,WeierstrassCurve.b₂,WeierstrassCurve.c₄,WeierstrassCurve.Δ,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,WeierstrassCurve.b₂]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem change_equation {R : Type} [CommRing R] (x y r β σ τ : R) (eq : y^2=x^3-2*x) :
    let U := r^2*x+β
    let V := -r^3*y+σ*U+τ
    let W := transformed r β σ τ
    V^2+W.a₁*U*V+W.a₃*V = U^3+W.a₂*U^2+W.a₄*U+W.a₆ := by
  dsimp [transformed]
  linear_combination r^6 * eq

private abbrev L {K : Type} [Field K] := algebraMap K K⸨X⸩

/- At orders 1, 2, 3, 4 and 6 the normalized series equation determines each new coefficient. -/
section Coefficients
variable {E : Type} [Field E]
open PowerSeries

private theorem series_equation (W : WeierstrassCurve E) (f g : E⸨X⸩)
    (hf : f.order = -2) (hg : g.order = -3)
    (he : g^2 + algebraMap E _ W.a₁ * f*g + algebraMap E _ W.a₃*g =
      f^3 + algebraMap E _ W.a₂ * f^2 + algebraMap E _ W.a₄ * f + algebraMap E _ W.a₆) :
    let P := f.powerSeriesPart
    let Q := g.powerSeriesPart
    Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6 := by
  dsimp only
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simp only [map_add,map_mul,map_pow,LaurentSeries.ofPowerSeries_powerSeriesPart,hf,hg,
    neg_neg,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_C]
  let t : E⸨X⸩ := HahnSeries.single 1 1
  have hpow (n : ℕ) : t^n = HahnSeries.single (n:ℤ) 1 := by
    simp [t,HahnSeries.single_pow]
  have h₂ : (HahnSeries.single (2:ℤ) (1:E)) = t^2 := (hpow 2).symm
  have h₃ : (HahnSeries.single (3:ℤ) (1:E)) = t^3 := (hpow 3).symm
  rw [h₂,h₃]
  change (t^3*g)^2 + _ + _ = _
  simp only [← LaurentSeries.algebraMap_apply]
  linear_combination t^6 * he

private theorem product_coeff (R S : E⟦X⟧) (n : ℕ) :
    coeff n (R*S) = ∑ i ∈ Finset.range (n+1), coeff i R * coeff (n-i) S := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coefficient_rows (W : WeierstrassCurve E) (P Q : E⟦X⟧)
    (h : Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6) (n : ℕ) :
    coeff n (Q^2) + (if 1 ≤ n then W.a₁ * coeff (n-1) (P*Q) else 0) +
      (if 3 ≤ n then W.a₃ * coeff (n-3) Q else 0) =
    coeff n (P^3) + (if 2 ≤ n then W.a₂ * coeff (n-2) (P^2) else 0) +
      (if 4 ≤ n then W.a₄ * coeff (n-4) P else 0) + (if n=6 then W.a₆ else 0) := by
  have h' := congrArg (coeff n) h
  simp only [map_add] at h'
  rw [coeff_C_mul_X_pow] at h'
  simpa only [coeff_mul_X_pow',coeff_C_mul] using h'

end Coefficients
section Invariants
open PowerSeries
variable {E : Type} [Field E]

private theorem coefficients_of_equation (W : WeierstrassCurve E) (P Q : E⟦X⟧)
    (hP : coeff 0 P = 1) (hQ : coeff 0 Q = 1)
    (h : Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6) :
    W.a₁ = coeff 1 (P^3) - coeff 1 (Q^2) ∧
    W.a₂ = coeff 2 (Q^2) + W.a₁ * coeff 1 (P*Q) - coeff 2 (P^3) ∧
    W.a₃ = coeff 3 (P^3) + W.a₂ * coeff 1 (P^2) - coeff 3 (Q^2) - W.a₁ * coeff 2 (P*Q) ∧
    W.a₄ = coeff 4 (Q^2) + W.a₁ * coeff 3 (P*Q) + W.a₃ * coeff 1 Q -
      coeff 4 (P^3) - W.a₂ * coeff 2 (P^2) ∧
    W.a₆ = coeff 6 (Q^2) + W.a₁ * coeff 5 (P*Q) + W.a₃ * coeff 3 Q -
      coeff 6 (P^3) - W.a₂ * coeff 4 (P^2) - W.a₄ * coeff 2 P := by
  have hPQ : coeff 0 (P*Q) = 1 := by simp [product_coeff,hP,hQ]
  have hP₂ : coeff 0 (P^2) = 1 := by simp [pow_two,product_coeff,hP]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    first
    | (have he := coefficient_rows W P Q h 1; norm_num [hPQ] at he; linear_combination he)
    | (have he := coefficient_rows W P Q h 2; norm_num [hP₂] at he; linear_combination -he)
    | (have he := coefficient_rows W P Q h 3; norm_num [hQ] at he; linear_combination he)
    | (have he := coefficient_rows W P Q h 4; norm_num [hP] at he; linear_combination -he)
    | (have he := coefficient_rows W P Q h 6; norm_num at he; linear_combination -he)

private theorem integral_invariants (O : Subring E) (W : WeierstrassCurve E) (P Q : E⟦X⟧)
    (hP : coeff 0 P = 1) (hQ : coeff 0 Q = 1)
    (p : ∀ n, coeff n P ∈ O) (q : ∀ n, coeff n Q ∈ O)
    (h : Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6) : W.b₂ ∈ O ∧ W.Δ ∈ O := by
  have mulClosed {U V : E⟦X⟧} (u : ∀ n, coeff n U ∈ O) (v : ∀ n, coeff n V ∈ O)
      (n : ℕ) : coeff n (U*V) ∈ O := by
    rw [coeff_mul]
    exact O.sum_mem (fun i _ => O.mul_mem (u i.1) (v i.2))
  have pp (n : ℕ) : coeff n (P^2) ∈ O := by simpa [pow_two] using mulClosed p p n
  have qq (n : ℕ) : coeff n (Q^2) ∈ O := by simpa [pow_two] using mulClosed q q n
  have ppp (n : ℕ) : coeff n (P^3) ∈ O := by simpa [pow_succ] using mulClosed pp p n
  have pq := mulClosed p q
  obtain ⟨h1,h2,h3,h4,h6⟩ := coefficients_of_equation W P Q hP hQ h
  have a1 : W.a₁ ∈ O := h1 ▸ O.sub_mem (ppp 1) (qq 1)
  have a2 : W.a₂ ∈ O := h2 ▸ O.sub_mem (O.add_mem (qq 2) (O.mul_mem a1 (pq 1))) (ppp 2)
  have a3 : W.a₃ ∈ O := by
    rw [h3]; exact O.sub_mem (O.sub_mem (O.add_mem (ppp 3) (O.mul_mem a2 (pp 1))) (qq 3)) (O.mul_mem a1 (pq 2))
  have a4 : W.a₄ ∈ O := by
    rw [h4]; exact O.sub_mem (O.sub_mem (O.add_mem (O.add_mem (qq 4) (O.mul_mem a1 (pq 3)))
      (O.mul_mem a3 (q 1))) (ppp 4)) (O.mul_mem a2 (pp 2))
  have a6 : W.a₆ ∈ O := by
    rw [h6]; exact O.sub_mem (O.sub_mem (O.sub_mem (O.add_mem (O.add_mem (qq 6) (O.mul_mem a1 (pq 5)))
      (O.mul_mem a3 (q 3))) (ppp 6)) (O.mul_mem a2 (pp 4))) (O.mul_mem a4 (p 2))
  let W₀ : WeierstrassCurve O := ⟨⟨_,a1⟩,⟨_,a2⟩,⟨_,a3⟩,⟨_,a4⟩,⟨_,a6⟩⟩
  have he : W₀.map O.subtype = W := rfl
  rw [← he,WeierstrassCurve.map_b₂,WeierstrassCurve.map_Δ]
  exact ⟨W₀.b₂.property,W₀.Δ.property⟩

private theorem convolution (v : AbsoluteValue E ℝ) (P Q : E⟦X⟧)
    (hp : ∀ n, v (coeff n P) ≤ 1) (hq : ∀ n, v (coeff n Q) ≤ 1) (n : ℕ) :
    v (coeff n (P*Q)) ≤ (n:ℝ)+1 := by
  rw [product_coeff]
  refine (v.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), (1:ℝ)*1 :=
      Finset.sum_le_sum fun i _ => (map_mul v ..).le.trans (mul_le_mul (hp i) (hq _) (v.nonneg _) zero_le_one)
    _ = _ := by simp

private theorem cube_bound (v : AbsoluteValue E ℝ) (P : E⟦X⟧)
    (hp : ∀ n, v (coeff n P) ≤ 1) (n : ℕ) :
    v (coeff n (P^3)) ≤ ∑ i ∈ Finset.range (n+1), ((i:ℝ)+1) := by
  rw [pow_succ,product_coeff]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul,← mul_one ((i:ℝ)+1)]
  exact mul_le_mul (by simpa [sq] using convolution v P P hp hp i) (hp _) (v.nonneg _) (by positivity)

/-- The bounds come from the Laurent coefficients of orders −2 and −3 with unit leading terms. -/
theorem convolution_bounds (v : AbsoluteValue E ℝ) (W : WeierstrassCurve E) (f g : E⸨X⸩)
    (hf : f.order = -2) (hg : g.order = -3) (lf : f.leadingCoeff = 1) (lg : g.leadingCoeff = 1)
    (bf : ∀ n, v (f.coeff n) ≤ 1) (bg : ∀ n, v (g.coeff n) ≤ 1)
    (eq : (W.map L).toAffine.Equation f g) :
    v W.a₁ ≤ 5 ∧ v W.a₂ ≤ 19 ∧ v W.a₃ ≤ 67 ∧ v W.a₄ ≤ 164 ∧ v W.a₆ ≤ 391 ∧
    v W.b₂ ≤ 101 ∧ v W.b₄ ≤ 663 ∧ v W.c₄ ≤ 26113 := by
  let P := f.powerSeriesPart
  let Q := g.powerSeriesPart
  have p (n : ℕ) : v (coeff n P) ≤ 1 := by simpa [P,LaurentSeries.powerSeriesPart_coeff] using bf (f.order+n)
  have q (n : ℕ) : v (coeff n Q) ≤ 1 := by simpa [Q,LaurentSeries.powerSeriesPart_coeff] using bg (g.order+n)
  obtain ⟨h1,h2,h3,h4,h6⟩ := coefficients_of_equation W P Q
    (by simpa [P,LaurentSeries.powerSeriesPart_coeff,←HahnSeries.leadingCoeff_eq] using lf)
    (by simpa [Q,LaurentSeries.powerSeriesPart_coeff,←HahnSeries.leadingCoeff_eq] using lg)
    (series_equation W f g hf hg (((W.map L).toAffine.equation_iff f g).mp eq))
  have pp (n : ℕ) : v (coeff n (P^2)) ≤ (n:ℝ)+1 := by simpa [sq] using convolution v P P p p n
  have qq (n : ℕ) : v (coeff n (Q^2)) ≤ (n:ℝ)+1 := by simpa [sq] using convolution v Q Q q q n
  have pq := convolution v P Q p q
  have cb := cube_bound v P p
  have Hsub {x y : E} {A B : ℝ} (hx : v x ≤ A) (hy : v y ≤ B) : v (x-y) ≤ A+B :=
    (v.sub_le_add ..).trans (add_le_add hx hy)
  have Hadd {x y : E} {A B : ℝ} (hx : v x ≤ A) (hy : v y ≤ B) : v (x+y) ≤ A+B :=
    (v.add_le ..).trans (add_le_add hx hy)
  have Hmul {x y : E} {A B : ℝ} (hx : v x ≤ A) (hy : v y ≤ B) : v (x*y) ≤ A*B := by
    rw [map_mul]; exact mul_le_mul hx hy (v.nonneg _) ((v.nonneg _).trans hx)
  have a1 : v W.a₁ ≤ 5 := by rw [h1]; exact (Hsub (cb 1) (qq 1)).trans (by norm_num [Finset.sum_range_succ])
  have a2 : v W.a₂ ≤ 19 := by rw [h2]; exact (Hsub (Hadd (qq 2) (Hmul a1 (pq 1))) (cb 2)).trans (by norm_num [Finset.sum_range_succ])
  have a3 : v W.a₃ ≤ 67 := by rw [h3]; exact (Hsub (Hsub (Hadd (cb 3) (Hmul a2 (pp 1))) (qq 3)) (Hmul a1 (pq 2))).trans (by norm_num [Finset.sum_range_succ])
  have a4 : v W.a₄ ≤ 164 := by rw [h4]; exact (Hsub (Hsub (Hadd (Hadd (qq 4) (Hmul a1 (pq 3))) (Hmul a3 (q 1))) (cb 4)) (Hmul a2 (pp 2))).trans (by norm_num [Finset.sum_range_succ])
  have a6 : v W.a₆ ≤ 391 := by rw [h6]; exact (Hsub (Hsub (Hsub (Hadd (Hadd (qq 6) (Hmul a1 (pq 5))) (Hmul a3 (q 3))) (cb 6)) (Hmul a2 (pp 4))) (Hmul a4 (p 2))).trans (by norm_num [Finset.sum_range_succ])
  have cn (n : ℕ) : v (n:E) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_succ,map_one] using Hadd ih (le_of_eq (map_one v))
  have b2 : v W.b₂ ≤ 101 := by
    rw [WeierstrassCurve.b₂,pow_two]
    exact (Hadd (Hmul a1 a1) (Hmul (cn 4) a2)).trans (by norm_num)
  have b4 : v W.b₄ ≤ 663 := by
    rw [WeierstrassCurve.b₄]
    exact (Hadd (Hmul (cn 2) a4) (Hmul a1 a3)).trans (by norm_num)
  refine ⟨a1,a2,a3,a4,a6,b2,b4,?_⟩
  rw [WeierstrassCurve.c₄,pow_two]
  exact (Hsub (Hmul b2 b2) (Hmul (cn 24) b4)).trans (by norm_num)

theorem numerical_constant : (26113/96:ℚ)*2^5*3^2=78339 ∧ (78339:ℕ)<17^4 := by norm_num
end Invariants
end Wave16.M92.Elliptic

/-! ## Catalan witnesses for every affine rational point -/

open SharpMordellConjecture.Arithmetic MilnorWood NumberField Wave10Core
open scoped LaurentSeries PowerSeries Polynomial
namespace Wave16.M92.Elliptic
variable {F : Type} [Field F]
/- These coefficient calculations use the existing Catalan series and chart. -/
private abbrev branch (F : Type) [Field F] : PowerSeries F := 1 - catSeries F * PowerSeries.X
private theorem coeff_branch_succ (n : ℕ) :
    PowerSeries.coeff (n+1) (branch F) = -(catalan n : F) := by
  rw [branch, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by simp), zero_sub,
    ← pow_one (PowerSeries.X : PowerSeries F), PowerSeries.coeff_mul_X_pow]
  simp [catSeries]

private theorem coeff_branch_zero : PowerSeries.coeff 0 (branch F) = 1 := by
  simp [branch]

private theorem unit_coeff (q : F) (n : ℤ) : (discUnit q).coeff n =
    if n < 0 then 0 else if 4 ∣ n.natAbs then
      (-q)^(n.natAbs/4) * PowerSeries.coeff (n.natAbs/4) (branch F) else 0 := by
  simp only [discUnit, PowerSeries.coeff_coe, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]
  rfl

private theorem window_coeff (d : ℕ) (q : F) (i : ℤ) :
    (window d q).coeff i = (discUnit q).coeff (i+d) := by
  simp [window, mon, HahnSeries.coeff_single_mul]

private theorem unit_four (q : F) (j : ℕ) :
    (discUnit q).coeff (4*(j:ℤ)) = (-q)^j * PowerSeries.coeff j (branch F) := by
  rw [unit_coeff]
  simp [Int.natAbs_mul]

private theorem unit_away (q : F) (i : ℤ) (hi : ¬∃ j : ℕ, i = 4*(j:ℤ)) :
    (discUnit q).coeff i = 0 := by
  rw [unit_coeff]
  split_ifs with hn hd
  · rfl
  · obtain ⟨j,hj⟩ := hd
    exfalso
    apply hi
    exact ⟨j, by omega⟩
  · rfl

private theorem chart_window {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0)
    (k : ℕ) : μ^k • chart μ hμ (window k 2) = window k (2*μ^4) := by
  ext i
  change μ^k * (μ^i * algebraMap ℚ S ((window k 2).coeff i)) = _
  simp only [window_coeff, ← mul_assoc, ← zpow_natCast μ k, ← zpow_add₀ hμ]
  rw [add_comm (k:ℤ) i]
  by_cases hi : ∃ j : ℕ, i+k = 4*(j:ℤ)
  · obtain ⟨j,hj⟩ := hi
    rw [hj, unit_four, unit_four, map_mul, map_pow, map_neg, map_ofNat,
      show (4:ℤ)*(j:ℤ) = ((4*j:ℕ):ℤ) by push_cast; rfl, zpow_natCast, pow_mul,
      show -(2*μ^4) = μ^4*(-2) by ring, mul_pow]
    have hc : algebraMap ℚ S (PowerSeries.coeff j (branch ℚ)) = PowerSeries.coeff j (branch S) := by
      cases j with
      | zero => simp [coeff_branch_zero]
      | succ j => simp [coeff_branch_succ]
    rw [hc]; ring
  · simp [unit_away _ _ hi]

private theorem window_bound (v : AbsoluteValue F ℝ) (q : F)
    (hb : ∀ j : ℕ, v q ^ (j+1) * v (catalan j : F) ≤ 1) (k : ℕ) (i : ℤ) :
    v ((window k q).coeff i) ≤ 1 := by
  rw [window_coeff]
  by_cases hi : ∃ j : ℕ, i+k = 4*(j:ℤ)
  · obtain ⟨j,hj⟩ := hi
    rw [hj, unit_four]
    cases j with
    | zero => simp [coeff_branch_zero]
    | succ j => simpa [coeff_branch_succ] using hb j
  · simp [unit_away _ _ hi]

private theorem point_X {S : Type} [CommRing S] [Algebra ℚ S] (u v : S) (h) :
    pointMap u v h Xc = u := by simp [pointMap,Xc]
private theorem point_Y {S : Type} [CommRing S] [Algebra ℚ S] (u v : S) (h) :
    pointMap u v h Yc = v := by simp [pointMap,Yc]

private theorem window_value (a b : ℚ) (h : b^2=a^3-2*a) (k : ℕ) (hk : k ∈ Set.Icc 2 4) :
    ∃ f : A, f.val = window k 2 ∧ value a b h f = (if k=2 then a else if k=3 then -b else a^2-2) := by
  have val (z : Coord) : value a b h (coordEquiv z) = pointMap a b h z := by simp [value]
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact ⟨coordEquiv Xc,point_X x y curve_equation,by simp [val,point_X]⟩
  · refine ⟨coordEquiv (-Yc),?_,by simp [val,point_Y]⟩
    change embed (-Yc) = _
    rw [map_neg,embed,point_Y,y,neg_neg]
  · refine ⟨coordEquiv (Xc^2-2),?_,by simp [val,point_X, map_ofNat]⟩
    change embed (Xc^2-2) = _
    rw [map_sub,map_pow,map_ofNat,embed,point_X,x,window_square]
    simp

/-- Explicit native divisorial witnesses at pole orders 2, 3 and 4. -/
theorem catalan_disc {E : Type} [Field E] [Algebra ℚ E] {n : ℕ}
    (a b : ℚ) (h : b^2=a^3-2*a) (v : AbsoluteValue E ℝ) (μ : E) (hm : μ ≠ 0)
    (cb : ∀ i : ℕ, v (2*μ^4)^(i+1)*v (catalan i : E) ≤ 1)
    (b2 : v (μ^2*(a:E)) ≤ 1) (b3 : v (μ^3*(b:E)) ≤ 1) (b4 : v (μ^4*((a:E)^2-2)) ≤ 1) :
    IsDivisorDisc 1 (fun _ : Fin n => (Algebra.ofId ℚ E).comp (value a b h)) v
      ((chart μ hm).comp A.val) μ := by
  classical
  refine ⟨hm,(isDisc_of_catalan v μ hm cb).2.1,?_⟩
  intro k hk
  obtain ⟨f,hf,hv⟩ := window_value a b h k hk
  refine ⟨Finsupp.single f (μ^k),window k (2*μ^4),?_,(window_initial ..).1,(window_initial ..).2,
    window_bound v _ cb k,?_⟩
  · simpa [hf] using (chart_window μ hm k).symm
  · intro i
    simp only [Finsupp.sum_single_index,zero_mul,AlgHom.comp_apply,Algebra.ofId_apply,hv]
    obtain ⟨hl,hu⟩ := hk
    change 2 ≤ k at hl
    change k ≤ 4 at hu
    interval_cases k
    · simpa using b2
    · simpa [mul_neg] using b3
    · simpa only [ite_false,show ¬(4:ℕ)=2 by decide,show ¬(4:ℕ)=3 by decide,
        map_sub,map_pow,map_ofNat,eq_ratCast] using b4

/-- Two fourth roots clear the denominator and realize the exact projective-height budget. -/
private theorem fourth_roots (D M : ℕ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (u v : E), u^4=D ∧ v^4=M := by
  let r (n : ℕ) := Real.sqrt (Real.sqrt n)
  have root (n : ℕ) : r n ^ 4 = n := by
    rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  have integral (n : ℕ) : IsIntegral ℚ (r n) :=
    ⟨Polynomial.X^4-Polynomial.C (n:ℚ),Polynomial.monic_X_pow_sub_C _ (by decide),by simp [root]⟩
  let E := IntermediateField.adjoin ℚ {r D,r M}
  let _ : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin_pair (integral D) (integral M)
  let _ : NumberField E := {}
  exact ⟨E,inferInstance,inferInstance,⟨r D,IntermediateField.subset_adjoin _ _ (by simp)⟩,
    ⟨r M,IntermediateField.subset_adjoin _ _ (by simp)⟩,Subtype.ext (root D),Subtype.ext (root M)⟩

private theorem log_product {E : Type} [Field E] [NumberField E] (x : E) (hx : x ≠ 0) :
    (∑ v : InfinitePlace E, v.mult * Real.log (v x)) + ∑ᶠ v : FinitePlace E, Real.log (v x) = 0 := by
  have hp := NumberField.prod_abs_eq_one hx
  have hnz := hp.trans_ne one_ne_zero
  have he := congrArg Real.log hp
  rw [Real.log_mul (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz),
    Real.log_prod (f := fun i : InfinitePlace E => (i x)^i.mult)
      (fun i _ => pow_ne_zero _ ((map_ne_zero i.1).mpr hx)),
    Real.log_finprod (fun (v : FinitePlace E) => FinitePlace.pos_iff.mpr hx),Real.log_one] at he
  simpa only [Real.log_pow] using he

private theorem finite_nat {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (n : ℕ) :
    v (n:E) ≤ 1 := (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (map_zero_le v.1 1) (map_one v.1)
private theorem finite_int {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (n : ℤ) :
    v (n:E) ≤ 1 := (show IsNonarchimedean v.1 from v.add_le).apply_intCast_le_one (map_zero_le v.1 1) (map_one v.1) (map_neg_eq_map v.1)

private theorem num_relation {E : Type} [Field E] [NumberField E] (a : ℚ) :
    let f := a^2/2
    (a:E)^2 * (f.den:E) = 2*(f.num:E) := by
  let f := a^2/2
  have h : f*(f.den:ℚ) = f.num := by
    exact ((div_eq_iff (by exact_mod_cast f.den_ne_zero)).mp (Rat.num_div_den f)).symm
  have eq : a^2 * (f.den:ℚ) = 2*(f.num:ℚ) := by dsimp [f] at h ⊢; linarith
  exact_mod_cast eq

private theorem budget_sum {E : Type} [Field E] [NumberField E] (u v : E) (M : ℕ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hM : v^4=M) :
    -(∑ w : InfinitePlace E, w.mult * Real.log (w (u/(2*v))) +
        ∑ᶠ w : FinitePlace E, Real.log (w u)) =
      Module.finrank ℚ E * (Real.log M / 4 + Real.log 2) := by
  have hl (w : InfinitePlace E) : Real.log (w v) = Real.log M / 4 := by
    have he : (w v)^4 = M := by rw [← map_pow,hM,w.map_natCast]
    have hh := congrArg Real.log he
    rw [Real.log_pow] at hh
    norm_num at hh; linarith
  have he (w : InfinitePlace E) : w.mult * Real.log (w (u/(2*v))) =
      w.mult * Real.log (w u) - w.mult * (Real.log M / 4 + Real.log 2) := by
    rw [map_div₀, map_mul, show w (2:E) = 2 from w.map_natCast 2,
      Real.log_div (show w u ≠ 0 from (InfinitePlace.pos_iff.mpr hu).ne') (mul_ne_zero (by norm_num) (show w v ≠ 0 from (InfinitePlace.pos_iff.mpr hv).ne')),
      Real.log_mul (by norm_num) (show w v ≠ 0 from (InfinitePlace.pos_iff.mpr hv).ne'), hl]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith [log_product u hu]

theorem upper (a b : ℚ) (eq : b^2=a^3-2*a) :
    DivisorHeightLe 1 (ideal a b eq) (w a + Real.log 2) := by
  classical
  let f := a^2/2
  let M := max f.num.natAbs f.den
  have hM : 0 < M := lt_of_lt_of_le f.pos (le_max_right ..)
  obtain ⟨E,_,_,u,v,hu,hv⟩ := fourth_roots f.den M
  have un : u ≠ 0 := by intro e; rw [e,zero_pow (by decide : 4 ≠ 0)] at hu; exact (Nat.cast_ne_zero.mpr f.den_ne_zero) hu.symm
  have vn : v ≠ 0 := by intro e; rw [e,zero_pow (by decide : 4 ≠ 0)] at hv; exact (Nat.cast_ne_zero.mpr hM.ne') hv.symm
  let ρ := u/(2*v)
  have rn : ρ ≠ 0 := div_ne_zero un (mul_ne_zero (by norm_num) vn)
  let χ := (Algebra.ofId ℚ E).comp (value a b eq)
  have deg := quotient_degree a b eq
  have ec : (b:E)^2 = (a:E)^3-2*(a:E) := by exact_mod_cast eq
  have red : u^4*(a:E)^2=2*(f.num:E) := by rw [hu,mul_comm]; exact num_relation a
  refine ⟨E,inferInstance,inferInstance,inferInstance,fun _ => χ,fun _ => ρ,fun _ => u,
    fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
    fun _ g hg => ?_, ?_, ?_, FinitePlace.hasFiniteMulSupport un,?_⟩
  · change algebraMap ℚ E (value a b eq g) = 0
    rw [show value a b eq g = 0 from hg,map_zero]
  · intro w
    have mu : w u ^ 4 = f.den := by rw [←map_pow,hu,w.map_natCast]
    have mv : w v ^ 4 = M := by rw [←map_pow,hv,w.map_natCast]
    have wp : 0 < w v := InfinitePlace.pos_iff.mpr vn
    have md : (f.den:ℝ) ≤ M := by exact_mod_cast le_max_right f.num.natAbs f.den
    have mm : (f.num.natAbs:ℝ) ≤ M := by exact_mod_cast le_max_left f.num.natAbs f.den
    have h2 : w (2:E)=2 := w.map_natCast 2
    have small : w ρ ≤ 1/2 := by
      change w (u/(2*v)) ≤ _
      rw [map_div₀,map_mul,h2,div_le_iff₀ (by positivity)]
      have le : w u ≤ w v := le_of_pow_le_pow_left₀ (n := 4) (by decide) wp.le (mu.le.trans (md.trans mv.ge))
      linarith
    have nr : w (f.num:E) = f.num.natAbs := by rw [w.map_intCast,Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs]
    have sx : w (ρ^2*(a:E)) ≤ 1/2 := by
      have e : (ρ^2*(a:E))^2 * (16*v^4) = 2*(f.num:E) := by
        dsimp [ρ]; field_simp [vn]; linear_combination 16 * red
      have ev : w (ρ^2*(a:E))^2 * (16*(M:ℝ)) = 2*f.num.natAbs := by
        calc
          _ = w ((ρ^2*(a:E))^2 * (16*v^4)) := by
            simp only [map_mul,map_pow,mv,show w (16:E)=16 from w.map_natCast 16]
          _ = _ := by rw [e,map_mul,h2,nr]
      have hpM : (0:ℝ)<M := by exact_mod_cast hM
      have hh : (w (ρ^2*(a:E)))^2 * (16*(M:ℝ)) ≤ (1/2:ℝ)^2*(16*M) := by rw [ev]; linarith
      have cut := (mul_le_mul_iff_of_pos_right (by positivity : (0:ℝ)<16*M)).mp hh
      nlinarith
    have cone (j : ℕ) : w (2*ρ^4)^(j+1)*w (catalan j : E) ≤ 1 := by
      have le : w (2*ρ^4) ≤ 1/4 := by
        rw [map_mul,map_pow,h2]
        calc
          _ ≤ 2*(1/2:ℝ)^4 := by gcongr
          _ ≤ _ := by norm_num
      have cat : (catalan j:ℝ) ≤ 4^j := by exact_mod_cast (catalan_eq_centralBinom_div j ▸ (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow j))
      rw [w.map_natCast]
      calc
        _ ≤ (1/4:ℝ)^(j+1)*4^j := by gcongr
        _ = 1/4 := by rw [pow_succ,mul_right_comm,←mul_pow]; norm_num
        _ ≤ 1 := by norm_num
    have sb : (ρ^3*(b:E))^2 = (ρ^2*(a:E))^3 - 2*ρ^4*(ρ^2*(a:E)) := by linear_combination ρ^6*ec
    have sy : w (ρ^3*(b:E)) ≤ 1 := by
      have h' : w (ρ^3*(b:E)) ^ 2 ≤ (1/2:ℝ)^3+2*(1/2)^4*(1/2) := calc
        _ = w ((ρ^3*(b:E))^2) := (map_pow w.1 _ _).symm
        _ ≤ w ((ρ^2*(a:E))^3) + w (2*ρ^4*(ρ^2*(a:E))) := sb ▸ w.1.sub_le_add _ _
        _ = w (ρ^2*(a:E))^3 + 2*w ρ^4*w (ρ^2*(a:E)) := by
          rw [map_pow, map_mul _ (2*ρ^4), map_mul _ 2, map_pow,h2]
        _ ≤ _ := by gcongr
      nlinarith
    have e4 : ρ^4*((a:E)^2-2)=(ρ^2*(a:E))^2-2*ρ^4 := by ring
    have s4 : w (ρ^4*((a:E)^2-2)) ≤ 1 := calc
      _ ≤ w ((ρ^2*(a:E))^2) + w (2*ρ^4) := e4 ▸ w.1.sub_le_add _ _
      _ = w (ρ^2*(a:E))^2 + 2*w ρ^4 := by simp only [map_pow,map_mul,h2]
      _ ≤ (1/2:ℝ)^2+2*(1/2)^4 := by gcongr
      _ ≤ 1 := by norm_num
    exact ⟨_,catalan_disc a b eq w.1 ρ rn cone (sx.trans (by norm_num)) sy s4⟩
  · intro w
    let v := w.val
    have ht : v (2:E) ≤ 1 := finite_nat w 2
    have hn : v (f.num:E) ≤ 1 := finite_int w f.num
    have ru : v u ≤ 1 := by
      have e : v u ^ 4 ≤ 1 := by rw [←map_pow,hu]; exact finite_nat w _
      exact le_of_not_gt fun h => (one_lt_pow₀ h (by decide : 4 ≠ 0)).not_ge e
    have mul {x y : E} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x*y) ≤ 1 := by
      rw [map_mul]; simpa using mul_le_mul hx hy (v.nonneg _) zero_le_one
    have pow {x : E} (hx : v x ≤ 1) (n : ℕ) : v (x^n) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) hx
    have sub {x y : E} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x-y) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (show IsNonarchimedean v from w.add_le) x (-y) |>.trans (max_le hx ((v.map_neg y).le.trans hy))
    have sx : v (u^2*(a:E)) ≤ 1 := by
      have e : (u^2*(a:E))^2 = 2*(f.num:E) := by linear_combination red
      have h := mul ht hn; rw [←e,map_pow] at h
      exact le_of_not_gt fun g => (one_lt_pow₀ g (by decide : 2 ≠ 0)).not_ge h
    have sy : v (u^3*(b:E)) ≤ 1 := by
      have e : (u^3*(b:E))^2=(u^2*(a:E))^3-2*u^4*(u^2*(a:E)) := by linear_combination u^6*ec
      have h := sub (pow sx 3) (mul (mul ht (pow ru 4)) sx)
      rw [←e,map_pow] at h
      exact le_of_not_gt fun g => (one_lt_pow₀ g (by decide : 2 ≠ 0)).not_ge h
    have equ : u^4*((a:E)^2-2)=(u^2*(a:E))^2-2*u^4 := by ring
    refine ⟨_,catalan_disc a b eq v u un (fun i => ?_) sx sy (equ ▸ sub (pow sx 2) (mul ht (pow ru 4)))⟩
    exact (mul_le_mul (pow_le_one₀ (v.nonneg _) (mul ht (pow ru 4))) (finite_nat w _) (v.nonneg _) zero_le_one).trans (by norm_num)
  · rw [budget_sum u v M un vn hv]
    apply le_of_eq
    rw [w,Rat.logHeight₁_eq_log_max]
end Wave16.M92.Elliptic

/-! ## Extracting a Weierstrass change from arbitrary disc witnesses -/

open SharpMordellConjecture.Arithmetic MilnorWood NumberField Wave10Core
open scoped LaurentSeries PowerSeries Polynomial
namespace Wave16.M92.Elliptic
section Pole
open Polynomial
variable {E : Type} [Field E] [Algebra ℚ E]
private abbrev L' {K : Type} [Field K] := algebraMap K K⸨X⸩
private abbrev xx : A := coordEquiv Xc
private abbrev yy : A := coordEquiv Yc

private theorem coords (f : A) : ∃ p q : ℚ[X], f = aeval xx p + aeval xx q * yy := by
  obtain ⟨z,rfl⟩ := coordEquiv.surjective f
  have C_aeval (p : Polynomial ℚ) : Polynomial.aeval Xc p = (.C p : Coord) := by
    let h := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) Coord
    change Polynomial.aeval (h Polynomial.X) p = h p
    rw [Polynomial.aeval_algHom, AlgHom.comp_apply, Polynomial.aeval_X_left_apply]
  have hz : z = aeval Xc z.re + aeval Xc z.im * Yc := by
    rw [C_aeval,C_aeval]
    apply QuadraticAlgebra.ext <;> simp [Yc]
  exact ⟨z.re,z.im, by simpa only [map_add,map_mul,←aeval_algHom_apply] using congrArg coordEquiv hz⟩

private theorem paired_polynomials (ι : A →ₐ[ℚ] E⸨X⸩) (φ : A →ₐ[ℚ] E) (c : A →₀ E) :
    ∃ p q : E[X], c.sum (fun f e => e • ι f) = aeval (ι xx) p + aeval (ι xx) q * ι yy ∧
      c.sum (fun f e => e * φ f) = p.eval (φ xx) + q.eval (φ xx) * φ yy := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | add c d hc hd =>
    obtain ⟨p,q,h1,h2⟩ := hc
    obtain ⟨r,s,h3,h4⟩ := hd
    refine ⟨p+r,q+s,?_,?_⟩
    · rw [Finsupp.sum_add_index' (h := fun f e => e • ι f) (fun _ => zero_smul ..) (fun _ _ _ => add_smul ..),h1,h3,map_add,map_add]
      ring
    · rw [Finsupp.sum_add_index' (h := fun f e => e * φ f) (fun _ => zero_mul _) (fun _ _ _ => add_mul ..),h2,h4,eval_add,eval_add]
      ring
  | single f e =>
    obtain ⟨p,q,hf⟩ := coords f
    let g := algebraMap ℚ E
    refine ⟨C e * p.map g, C e * q.map g, ?_, ?_⟩
    · have scalar : (algebraMap E E⸨X⸩).comp g = ι.toRingHom.comp (algebraMap ℚ A) := Subsingleton.elim _ _
      have at_x (p : ℚ[X]) : ι (aeval xx p) = aeval (ι xx) (p.map g) := map_aeval_eq_aeval_map scalar p xx
      simp only [Finsupp.sum_single_index,zero_smul]
      rw [hf,map_add,map_mul,at_x,at_x]
      simp only [map_mul,aeval_C,LaurentSeries.algebraMap_apply,← HahnSeries.C_mul_eq_smul]
      ring
    · simp only [Finsupp.sum_single_index,zero_mul]
      rw [hf,map_add,map_mul,←aeval_algHom_apply,
        ←aeval_algHom_apply,eval_mul,eval_mul,eval_C,eval_map_algebraMap,eval_map_algebraMap]
      ring

/- Distinct even and odd leading orders make these degree bounds valid after every embedding. -/
private theorem poly_order {K : Type} [Field K] (x : K⸨X⸩)
    (hx : x.order = -2) (p : K[X]) (hp : p ≠ 0) :
    (aeval x p).orderTop = ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hr : (aeval x (C p.leadingCoeff * X^p.natDegree)).orderTop =
      ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, aeval_C, map_pow, aeval_X, HahnSeries.orderTop_mul,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.orderTop_single (leadingCoeff_ne_zero.mpr hp), WithTop.coe_zero, zero_add,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ hx'), HahnSeries.order_pow, hx]
    congr 1
    simp [mul_comm]
  have he := congrArg (aeval x) p.eraseLead_add_C_mul_X_pow
  rw [map_add] at he
  rw [← he]
  by_cases hz : p.eraseLead = 0
  · simpa [hz] using hr
  · have hi := poly_order x hx p.eraseLead hz
    have hd := p.lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
    rw [HahnSeries.orderTop_add_eq_right, hr]
    rw [hr, hi, WithTop.coe_lt_coe]
    omega
termination_by p.natDegree
decreasing_by exact p.lt_natDegree_of_mem_eraseLead_support (Polynomial.natDegree_mem_support_of_nonzero hz)

private theorem small_degrees {K : Type} [Field K] (x y : K⸨X⸩)
    (hx : x.order = -2) (hy : y.order = -3) (p q : K[X]) (k : ℕ) (hk : k ≤ 3)
    (ho : (aeval x p + aeval x q*y).order = -(k : ℤ)) (hk' : 0 < k) :
    p.natDegree ≤ 1 ∧ (q = 0 ∨ (q.natDegree = 0 ∧ k = 3)) := by
  let f := aeval x p + aeval x q*y
  have hf : f ≠ 0 := by intro h; change f.order = _ at ho; simp [h] at ho; omega
  have ht : f.orderTop = ((-(k:ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]; exact_mod_cast ho
  have bounds : p.natDegree ≤ 1 ∧ (q = 0 ∨ (q.natDegree = 0 ∧ k = 3)) := by
    by_cases hq : q = 0
    · refine ⟨?_, Or.inl hq⟩
      by_cases hp : p = 0
      · simp [hp]
      · simp only [f,hq,map_zero,zero_mul,add_zero,poly_order x hx p hp,WithTop.coe_eq_coe] at ht
        omega
    · have hy' : y ≠ 0 := by rintro rfl; simp at hy
      have hqy : (aeval x q*y).orderTop = ((-2*(q.natDegree:ℤ)-3 : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, poly_order x hx q hq,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hy', hy, ← WithTop.coe_add]; rfl
      by_cases hp : p = 0
      · simp only [f,hp,map_zero,zero_add,hqy,WithTop.coe_eq_coe] at ht
        exact ⟨by simp [hp], Or.inr ⟨by omega,by omega⟩⟩
      · have hpo := poly_order x hx p hp
        change (aeval x p + aeval x q*y).orderTop = _ at ht
        by_cases hlt : -2*(p.natDegree:ℤ) < -2*(q.natDegree:ℤ)-3
        · rw [HahnSeries.orderTop_add_eq_left (by rw [hpo,hqy]; exact_mod_cast hlt),
            hpo,WithTop.coe_eq_coe] at ht
          omega
        · have hgt : -2*(q.natDegree:ℤ)-3 < -2*(p.natDegree:ℤ) := by omega
          rw [HahnSeries.orderTop_add_eq_right (by rw [hpo,hqy]; exact_mod_cast hgt),
            hqy,WithTop.coe_eq_coe] at ht
          exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
  exact bounds
omit [Algebra ℚ E] in
private theorem scaled_coeff (r : E) (z : E⸨X⸩) (i : ℤ) :
    (L' r * z).coeff i = r*z.coeff i := by
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_mul_eq_smul]; rfl

omit [Algebra ℚ E] in
private theorem const_coeff (r : E) (i : ℤ) (hi : i ≠ 0) : (L' r).coeff i = 0 := by
  simp [L',LaurentSeries.algebraMap_apply,HahnSeries.C_apply,hi]

/-- The image and the marked value use the same polynomial pair. At orders two and three,
the distinct even and odd pole orders force the allowed degrees. -/
private theorem short_sum (ι : A →ₐ[ℚ] E⸨X⸩) (φ : A →ₐ[ℚ] E) (c : A →₀ E) (k : ℕ)
    (hx : (ι xx).order = -2) (hy : (ι yy).order = -3)
    (hk : k ≤ 3) (hk' : 0 < k) (ho : (c.sum fun f e => e • ι f).order = -(k:ℤ)) :
    ∃ a b d : E, (c.sum fun f e => e • ι f) = L' a * ι xx + L' b + L' d * ι yy ∧
      (c.sum fun f e => e * φ f) = a * φ xx + b + d * φ yy ∧ (k=2 → d=0) := by
  obtain ⟨p,q,hf,hv⟩ := paired_polynomials ι φ c
  obtain ⟨pd,qd⟩ := small_degrees _ _ hx hy p q k hk (hf ▸ ho) hk'
  obtain ⟨a,b,hp⟩ := exists_eq_X_add_C_of_natDegree_le_one pd
  rcases qd with hz|⟨hq,hk3⟩
  · exact ⟨a,b,0,by simp [hf,hp,hz,L'],by simp [hv,hp,hz],by simp⟩
  · exact ⟨a,b,q.coeff 0,by conv_lhs => rw [hf,hp,eq_C_of_natDegree_eq_zero hq]
                            simp [L'],by conv_lhs => rw [hv,hp,eq_C_of_natDegree_eq_zero hq]
                                         simp,by omega⟩

private theorem xyval : xx.val = x ∧ yy.val = y := by
  change pointMap x y curve_equation Xc = x ∧ pointMap x y curve_equation Yc = y
  simp [pointMap,Xc,Yc]

private theorem base_eq (ι : A →ₐ[ℚ] E⸨X⸩) : ι yy ^2 = ι xx ^3 - 2*ι xx := by
  have h : yy^2 = xx^3-2*xx := Subtype.ext (by
    change yy.val^2 = xx.val^3-2*xx.val
    rw [xyval.1, xyval.2,curve_equation])
  simpa only [map_pow,map_sub,map_mul,map_ofNat] using congrArg ι h

private theorem agrees {a b : ℚ} {e : b^2=a^3-2*a} (φ : A →ₐ[ℚ] E)
    (hφ : ∀ f ∈ ideal a b e, φ f = 0) (f : A) : φ f = algebraMap ℚ E (value a b e f) := by
  let c := value a b e f
  have he : f - algebraMap ℚ A c ∈ ideal a b e := by
    change value a b e _ = 0
    rw [map_sub,(value a b e).commutes]
    simp [c]
  have h := hφ _ he
  rw [map_sub,φ.commutes,sub_eq_zero] at h
  exact h

/-- Extract one simultaneous change of coordinates from the two native finite sums.
The scalar β in the marked evaluation is the translation in the Weierstrass model. -/
theorem pole_elimination (a b : ℚ) (e : b^2=a^3-2*a) {n : ℕ}
    (χ : Fin n → A →ₐ[ℚ] E) (i : Fin n) (kill : ∀ f ∈ ideal a b e, χ i f = 0)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[ℚ] E⸨X⸩) (r : E) (hd : IsDivisorDisc 1 χ v ι r) :
    ∃ (β σ τ : E) (U V : E⸨X⸩),
      ((transformed r β σ τ).map L').toAffine.Equation U V ∧
      U.order = -2 ∧ V.order = -3 ∧ U.leadingCoeff = 1 ∧ V.leadingCoeff = 1 ∧
      (∀ m, v (U.coeff m) ≤ 1) ∧ (∀ m, v (V.coeff m) ≤ 1) ∧ v (r^2*(a:E)+β) ≤ 1 := by
  have hx : (ι xx).order = -2 ∧ (ι xx).leadingCoeff = r^(-2:ℤ) := by
    simpa [xyval.1,x,(window_initial 2 (2:ℚ)).1,(window_initial 2 (2:ℚ)).2] using hd.2.1 xx
  have hy : (ι yy).order = -3 ∧ (ι yy).leadingCoeff = -(r^(-3:ℤ)) := by
    simpa [xyval.2,y,HahnSeries.leadingCoeff_neg,(window_initial 3 (2:ℚ)).1,(window_initial 3 (2:ℚ)).2] using hd.2.1 yy
  obtain ⟨c,U,uc,uo,ul,ub,um⟩ := hd.2.2 2 (by decide)
  obtain ⟨d,V,vc,vo,vl,vb,_⟩ := hd.2.2 3 (by decide)
  change U.order = -2 at uo
  change V.order = -3 at vo
  obtain ⟨l,β,z,cu,cm,cz⟩ := short_sum ι (χ i) c 2 hx.1 hy.1 (by decide) (by decide) (uc ▸ uo)
  obtain ⟨g,k,j,dv,_,_⟩ := short_sum ι (χ i) d 3 hx.1 hy.1 (by decide) (by decide) (vc ▸ vo)
  rw [cz rfl,map_zero,zero_mul,add_zero] at cu
  rw [cz rfl,zero_mul,add_zero] at cm
  have Ueq := uc.trans cu
  have Veq := vc.trans dv
  have xu : (ι xx).coeff (-2) = r^(-2:ℤ) := by simpa only [HahnSeries.leadingCoeff_eq,hx.1] using hx.2
  have yv : (ι yy).coeff (-3) = -(r^(-3:ℤ)) := by simpa only [HahnSeries.leadingCoeff_eq,hy.1] using hy.2
  have xl : (ι xx).coeff (-3)=0 := HahnSeries.coeff_eq_zero_of_lt_order (hx.1 ▸ (by decide))
  have c2 := congrArg (fun f : E⸨X⸩ => f.coeff (-2)) Ueq
  have c3 := congrArg (fun f : E⸨X⸩ => f.coeff (-3)) Veq
  have u2 : U.coeff (-2) = 1 := by rw [←uo,←HahnSeries.leadingCoeff_eq,ul]
  have v3 : V.coeff (-3) = 1 := by rw [←vo,←HahnSeries.leadingCoeff_eq,vl]
  change U.coeff (-2) = _ at c2
  change V.coeff (-3) = _ at c3
  simp only [u2,HahnSeries.coeff_add,scaled_coeff,xu,const_coeff _ _ (by decide : (-2:ℤ) ≠ 0),add_zero] at c2
  simp only [v3,HahnSeries.coeff_add,scaled_coeff,yv,xl,mul_zero,const_coeff _ _ (by decide : (-3:ℤ) ≠ 0),zero_add] at c3
  norm_num at c2 c3
  have el : l = r^2 := by field_simp [hd.1] at c2; linear_combination -c2
  have ej : j = -r^3 := by field_simp [hd.1] at c3; linear_combination c3
  let σ := g/r^2
  let τ := k-σ*β
  have Vform : V = -(L' r)^3*ι yy + L' σ * U + L' τ := by
    rw [Veq,Ueq,el,ej]
    simp only [τ,σ,map_sub,map_mul,map_div₀,map_pow,map_neg]
    have nz : L' r ≠ 0 := (_root_.map_ne_zero _).mpr hd.1
    field_simp [nz]; ring
  have trans_map : (transformed r β σ τ).map L' = transformed (L' r) (L' β) (L' σ) (L' τ) := by
    ext1 <;> simp [transformed,map_ofNat]
  have H := change_equation (ι xx) (ι yy) (L' r) (L' β) (L' σ) (L' τ) (base_eq ι)
  refine ⟨β,σ,τ,U,V,?_,uo,vo,ul,vl,ub,vb,?_⟩
  · rw [trans_map,WeierstrassCurve.Affine.equation_iff,Vform,Ueq,el,map_pow]
    exact H
  · have hxv : value a b e xx = a := by simp [xx,value,pointMap,Xc]
    have hχ := agrees (χ i) kill xx
    simpa only [cm,el,hχ,hxv,eq_ratCast] using um i
end Pole
end Wave16.M92.Elliptic

/-! ## The all-place lower bound and the two-sided height theorem -/

open SharpMordellConjecture.Arithmetic MilnorWood NumberField Wave10Core
open scoped LaurentSeries PowerSeries Polynomial
namespace Wave16.M92.Elliptic
section LowerComparison
variable {E : Type} [Field E] [NumberField E]

omit [NumberField E] in
private theorem rat_num_abs (v : InfinitePlace E) (q : ℚ) : v (q.num:E) = q.num.natAbs := by
  rw [v.map_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

/-- At a finite place the denominator is removed using the Bézout relation
for the actual reduced numerator and denominator of x²/2. -/
theorem finite_radius (v : FinitePlace E) (a b : ℚ) (e : b^2=a^3-2*a) {n : ℕ}
    (χ : Fin n → A →ₐ[ℚ] E) (i : Fin n) (kill : ∀ f ∈ ideal a b e, χ i f = 0)
    (ι : A →ₐ[ℚ] E⸨X⸩) (r : E) (hd : IsDivisorDisc 1 χ v.1 ι r) :
    v (r^4 * (288/(↑(a^2/2:ℚ).den:E))) ≤ 1 := by
  obtain ⟨β,σ,τ,U,V,eq,uo,vo,ul,vl,ub,vb,mark⟩ := pole_elimination a b e χ i kill v.1 ι r hd
  let O : Subring E := {
    carrier := {x | v x ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := fun {x y} hx hy => (v.add_le x y).trans (max_le hx hy)
    neg_mem' := fun {x} hx => by simpa using hx
    mul_mem' := fun {x y} hx hy => by
      change v (x*y) ≤ 1
      rw [map_mul]; exact (mul_le_mul_of_nonneg_right hx (show 0 ≤ v y from v.1.nonneg y)).trans (by rw [one_mul]; exact hy) }
  let W := transformed r β σ τ
  have hi : W.b₂ ∈ O ∧ W.Δ ∈ O := by
    apply integral_invariants O W U.powerSeriesPart V.powerSeriesPart
    · simpa [LaurentSeries.powerSeriesPart_coeff,←HahnSeries.leadingCoeff_eq] using ul
    · simpa [LaurentSeries.powerSeriesPart_coeff,←HahnSeries.leadingCoeff_eq] using vl
    · intro n; change v _ ≤ 1; rw [LaurentSeries.powerSeriesPart_coeff]; exact ub _
    · intro n; change v _ ≤ 1; rw [LaurentSeries.powerSeriesPart_coeff]; exact vb _
    · exact series_equation W U V uo vo (((W.map (algebraMap E E⸨X⸩)).toAffine.equation_iff U V).mp eq)
  obtain ⟨ib,idisc⟩ := hi
  rw [show W.b₂ = -12*β from (invariants ..).1] at ib
  rw [show W.Δ = 512*r^12 from (invariants ..).2.2] at idisc
  have m : r^2*(a:E)+β ∈ O := mark
  have m12 : (12:E)*(r^2*(a:E)) ∈ O := by
    convert O.add_mem (O.mul_mem (natCast_mem O 12) m) ib using 1
    push_cast
    ring
  let G := (288:E)*r^4
  have gmem : G ∈ O := by
    have eqc : G^3 = (46656:E)*(512*r^12) := by dsimp [G]; ring
    have mem : G^3 ∈ O := eqc ▸ O.mul_mem (natCast_mem O 46656) idisc
    change v (G^3) ≤ 1 at mem
    rw [map_pow] at mem
    exact le_of_not_gt fun h => (one_lt_pow₀ h (by decide : 3 ≠ 0)).not_ge mem
  let f := a^2/2
  have gf : G*(f:E) ∈ O := by
    have eqf : G*(f:E) = (12*(r^2*(a:E)))^2 := by dsimp [G,f]; push_cast; ring
    exact eqf ▸ O.pow_mem m12 2
  obtain ⟨s,t,hst⟩ := f.isCoprime_num_den
  have coef : (s:E)*(f.num:E)+(t:E)*(f.den:E)=1 := by exact_mod_cast hst
  have dn : (f.den:E) ≠ 0 := by exact_mod_cast f.den_ne_zero
  have fd : (f:E) = (f.num:E)/(f.den:E) := by exact_mod_cast f.num_div_den.symm
  have eqr : r^4*(288/(f.den:E)) = (s:E)*(G*(f:E)) + (t:E)*G := by
    rw [fd]; dsimp [G]; field_simp [dn]; linear_combination -(r^4)*coef
  exact eqr ▸ O.add_mem (O.mul_mem (intCast_mem O s) gf) (O.mul_mem (intCast_mem O t) gmem)

/-- The archimedean inequality keeps the marked value from the same finite
sum as the normalized double-pole witness. -/
theorem infinite_radius (v : InfinitePlace E) (a b : ℚ) (e : b^2=a^3-2*a) {n : ℕ}
    (χ : Fin n → A →ₐ[ℚ] E) (i : Fin n) (kill : ∀ f ∈ ideal a b e, χ i f = 0)
    (ι : A →ₐ[ℚ] E⸨X⸩) (r : E) (hd : IsDivisorDisc 1 χ v.1 ι r) :
    let f := a^2/2
    v (r^4 * (288/(f.den:E))) ≤ 78339 / (max f.num.natAbs f.den : ℕ) := by
  obtain ⟨β,σ,τ,U,V,eq,uo,vo,ul,vl,ub,vb,mark⟩ := pole_elimination a b e χ i kill v.1 ι r hd
  obtain ⟨_,_,_,_,_,b2,_,c4⟩ := convolution_bounds v.1 _ U V uo vo ul vl ub vb eq
  obtain ⟨i2,i4,_⟩ := invariants r β σ τ
  rw [i2] at b2
  rw [i4] at c4
  change v (-12*β) ≤ 101 at b2
  change v (96*r^4) ≤ 26113 at c4
  have ab : v (-12*β) = 12*v β := by
    calc
      _ = v (12*β) := neg_mul (12:E) β ▸ v.1.map_neg _
      _ = _ := by rw [map_mul,show v (12:E)=12 from v.map_natCast 12]
  rw [ab] at b2
  rw [map_mul,map_pow,show v (96:E)=96 from v.map_natCast 96] at c4
  have hβ : v β ≤ 101/12 := by linarith
  have hx : v (r^2*(a:E)) ≤ 113/12 := calc
    _ = v ((r^2*(a:E)+β)-β) := by rw [add_sub_cancel_right]
    _ ≤ v (r^2*(a:E)+β) + v β := v.1.sub_le_add _ _
    _ ≤ _ := by change v (r^2*(a:E)+β) ≤ 1 at mark; linarith
  let f := a^2/2
  have dn : (0:ℝ) < f.den := by exact_mod_cast f.pos
  have id : (r^2*(a:E))^2*(f.den:E) = 2*(f.num:E)*r^4 := by
    linear_combination r^4 * num_relation (E:=E) a
  have num : (v (r^2*(a:E)))^2*(f.den:ℝ) = 2*(f.num.natAbs:ℝ)*(v r)^4 := calc
    _ = v ((r^2*(a:E))^2*(f.den:E)) := by simp only [map_mul,map_pow,v.map_natCast]
    _ = _ := by rw [id]; simp only [map_mul,map_pow,rat_num_abs,show v (2:E)=2 from v.map_natCast 2]
  have nr : (v r)^4*(f.num.natAbs:ℝ) ≤ (26113/96:ℝ)*f.den := by
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (v.1.nonneg _) hx 2) dn.le
    change v (r^2*(a:E))^2 * (f.den:ℝ) ≤ (113/12:ℝ)^2 * f.den at b
    nlinarith only [b,num,dn]
  have dr : (v r)^4*(f.den:ℝ) ≤ (26113/96:ℝ)*f.den :=
    mul_le_mul_of_nonneg_right (by linarith only [c4]) dn.le
  let M := max f.num.natAbs f.den
  have hM : (0:ℝ) < M := by exact_mod_cast lt_of_lt_of_le f.pos (le_max_right f.num.natAbs f.den)
  have all : (v r)^4*(M:ℝ) ≤ (26113/96:ℝ)*f.den := by
    dsimp [M]; rcases le_total f.num.natAbs f.den with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  change v (r^4*(288/(f.den:E))) ≤ 78339 / (M:ℝ)
  rw [map_mul,map_pow,map_div₀,v.map_natCast,show v (288:E)=288 from v.map_natCast 288,le_div_iff₀ hM]
  field_simp [dn.ne']
  linarith only [all]

/-- Every feasible native height allows its own number field and its own
higher-order embeddings at every place. -/
theorem lower (a b : ℚ) (e : b^2=a^3-2*a) (h : ℝ) (H : DivisorHeightLe 1 (ideal a b e) h) :
    w a ≤ h + (1/4)*Real.log 78339 := by
  classical
  obtain ⟨E,fieldE,nfE,algE,χ,μ,ν,_,kill,hi,hf,support,budget⟩ := H
  have sameAlg : algE = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst algE
  let f := a^2/2
  let M := max f.num.natAbs f.den
  let G := 288/(f.den:E)
  have deg := quotient_degree a b e
  let i : Fin (Module.finrank ℚ (A ⧸ ideal a b e)) := ⟨0, by omega⟩
  have gp : G ≠ 0 := div_ne_zero (by norm_num) (by exact_mod_cast f.den_ne_zero)
  have mp : (0:ℝ) < M := by exact_mod_cast lt_of_lt_of_le f.pos (le_max_right f.num.natAbs f.den)
  have arch (v : InfinitePlace E) :
      4*Real.log (v (μ v)) + Real.log (v G) ≤ Real.log 78339 - Real.log M := by
    obtain ⟨ι,hv⟩ := hi v
    have hr := infinite_radius v a b e χ i (kill i) ι (μ v) hv
    have nz := mul_ne_zero (pow_ne_zero 4 hv.1) gp
    have hvv := Real.log_le_log (v.1.pos nz) hr
    change Real.log (v ((μ v)^4*G)) ≤ Real.log (78339/(M:ℝ)) at hvv
    rw [map_mul,map_pow,Real.log_mul (pow_ne_zero 4 (show v (μ v) ≠ 0 from (InfinitePlace.pos_iff.mpr hv.1).ne'))
      (show v G ≠ 0 from (InfinitePlace.pos_iff.mpr gp).ne'),
      Real.log_pow,Real.log_div (by norm_num) mp.ne'] at hvv
    exact hvv
  have fin (v : FinitePlace E) : 4*Real.log (v (ν v)) ≤ - Real.log (v G) := by
    obtain ⟨ι,hv⟩ := hf v
    have hr := finite_radius v a b e χ i (kill i) ι (ν v) hv
    have nz := mul_ne_zero (pow_ne_zero 4 hv.1) gp
    have hvv := Real.log_le_log (v.1.pos nz) hr
    change Real.log (v ((ν v)^4*G)) ≤ Real.log 1 at hvv
    rw [map_mul,map_pow,Real.log_mul (pow_ne_zero 4 (show v (ν v) ≠ 0 from (FinitePlace.pos_iff.mpr hv.1).ne'))
      (show v G ≠ 0 from (FinitePlace.pos_iff.mpr gp).ne'),
      Real.log_pow, Real.log_one] at hvv
    change 4*Real.log (v (ν v)) + Real.log (v G) ≤ 0 at hvv
    linarith only [hvv]
  have suppν : Function.HasFiniteSupport (fun v : FinitePlace E => Real.log (v (ν v))) :=
    support.subset (by intro i hi' he; exact hi' (by simp [he]))
  have suppG : Function.HasFiniteSupport (fun v : FinitePlace E => Real.log (v G)) :=
    (FinitePlace.hasFiniteMulSupport gp).subset (by intro i hi' he; exact hi' (by simp [he]))
  have hs := finsum_le_finsum (f:=fun v : FinitePlace E => 4*Real.log (v (ν v)))
    (g:=fun v => -Real.log (v G)) (suppν.mul_right (fun _ => 4)) suppG.neg fin
  rw [←mul_finsum,finsum_neg_distrib] at hs
  have atot := Finset.sum_le_sum (s:=Finset.univ) (fun (v : InfinitePlace E) _ =>
    mul_le_mul_of_nonneg_left (arch v) (Nat.cast_nonneg v.mult : (0:ℝ) ≤ v.mult))
  simp only [mul_add,show ∀ v : InfinitePlace E, (v.mult:ℝ)*(4*Real.log (v (μ v))) =
    4*(v.mult*Real.log (v (μ v))) from fun _ => by ring, Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq] at atot
  have product := log_product G gp
  have dd : (0:ℝ)<Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=E)
  have bound : (Module.finrank ℚ E:ℝ)*Real.log M ≤ (Module.finrank ℚ E:ℝ)*(4*h+Real.log 78339) := by
    linarith only [budget,atot,hs,product]
  have final := (mul_le_mul_iff_of_pos_left dd).mp bound
  rw [w,Rat.logHeight₁_eq_log_max]
  change Real.log (M:ℝ)/4 ≤ _
  linarith

theorem two_sided (a b : ℚ) (e : b^2=a^3-2*a) :
    (∀ h, DivisorHeightLe 1 (ideal a b e) h → w a ≤ h+(1/4)*Real.log 78339) ∧
    DivisorHeightLe 1 (ideal a b e) (w a + Real.log 2) := ⟨lower a b e,upper a b e⟩
end LowerComparison

/-- Mathlib's rational Weierstrass points include one distinguished point at infinity. -/
def rationalModel : WeierstrassCurve ℚ := ⟨0,0,0,-2,0⟩

theorem all_nonzero_points (q : rationalModel.toAffine.Point) (hq : q ≠ 0) :
    ∃ (a b : ℚ) (ns : rationalModel.toAffine.Nonsingular a b) (e : b^2 = a^3-2*a),
      q = .some a b ns ∧
      (∀ h, DivisorHeightLe 1 (ideal a b e) h → w a ≤ h+(1/4)*Real.log 78339) ∧
      DivisorHeightLe 1 (ideal a b e) (w a + Real.log 2) := by
  cases q with
  | zero => exact False.elim (hq rfl)
  | some a b ns =>
    have eq := (rationalModel.toAffine.equation_iff a b).mp ns.1
    change b^2 + 0*a*b + 0*b = a^3 + 0*a^2 + (-2)*a + 0 at eq
    have e : b^2 = a^3-2*a := by linarith only [eq]
    exact ⟨a,b,ns,e,rfl,two_sided a b e⟩

end Wave16.M92.Elliptic
