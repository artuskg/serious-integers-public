-- Wave5_Geom_K3ADE_R8R9_Brody.lean
import MordellPlaneCurves
import EffectiveMordell
import UniformBombieriLang
import UniformMordellCount
import BombieriLangHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2048

noncomputable section

namespace Wave5Geometry

/-- The two archive copies of the valuation-theoretic predicate are definitionally equal. -/
theorem planeModel_predicates_agree
    (G : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :
    MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight G ↔
      EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G := Iff.rfl

/-- This is the complete height component of R8, using the unmodified archive. -/
theorem mordellPlaneCurves_implies_plane
    (h : MordellPlaneCurves.Statement) :
    EffectiveMordell.Arithmetic.CurveHeights.Plane := by
  intro d δ K _ _ i G H hd hδ hG hH P hP j
  subst d
  have hcoordinates : ![P 0, P 1] = P := by
    funext k
    fin_cases k <;> rfl
  have hpoint : MvPolynomial.eval ![P 0, P 1] G = 0 := by
    simpa only [hcoordinates] using hP
  have hmax := h δ K i G H hδ hG hH (P 0) (P 1) hpoint
  fin_cases j
  · exact (le_max_left _ _).trans hmax
  · exact (le_max_right _ _).trans hmax

theorem mordellPlaneCurves_and_planeGenus_implies_effectiveMordell
    (h : MordellPlaneCurves.Statement)
    (hgenus : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) :
    EffectiveMordell.Statement :=
  ⟨mordellPlaneCurves_implies_plane h, hgenus⟩

/-- The residual obligation is exactly PlaneGenus, not a smooth-plane special case. -/
theorem r8_iff_planeGenus_arrow :
    (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
      (MordellPlaneCurves.Statement →
        EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) := by
  constructor
  · intro h hm
    exact (h hm).2
  · intro h hm
    exact mordellPlaneCurves_and_planeGenus_implies_effectiveMordell hm (h hm)

/-- Eventual Riemann--Roch constants are unique once divisor degrees are unbounded.
For a curve field, multiples of any closed point supply the last hypothesis. -/
theorem valuation_genus_unique
    {Ω : Type} [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω]
    {g h : ℕ}
    (hg : EffectiveMordell.Arithmetic.PlaneModel.Genus Ω g)
    (hh : EffectiveMordell.Arithmetic.PlaneModel.Genus Ω h)
    (hdeg : ∀ N : ℤ, ∃ D : EffectiveMordell.Arithmetic.PlaneModel.Place Ω →₀ ℤ,
      N ≤ D.degree) : g = h := by
  obtain ⟨Ng, hg⟩ := hg
  obtain ⟨Nh, hh⟩ := hh
  obtain ⟨D, hD⟩ := hdeg (max Ng Nh)
  have eg := hg D ((le_max_left Ng Nh).trans hD)
  have eh := hh D ((le_max_right Ng Nh).trans hD)
  omega

/-- Integral Riemann--Roch forces parity; no unrelated analytic domain is introduced. -/
theorem even_of_k3_riemann_roch {L : Type} (q χ : L → ℤ)
    (hRR : ∀ v, q v = 2 * (χ v - 2)) : ∀ v, Even (q v) := by
  intro v
  refine ⟨χ v - 2, ?_⟩
  rw [hRR v]
  ring

/-- A square of one is incompatible with the integral K3 Riemann--Roch identity. -/
theorem square_one_excludes_k3_RR (χ : ℤ) : (1 : ℤ) ≠ 2 * (χ - 2) := by
  omega

/-- Orthogonal projection gives the exact one-positive-direction decomposition.
For a finite-dimensional space, strict negativity on H-perp makes this a
signature-(1,dim-1) decomposition. The Hodge hypothesis is explicit. -/
theorem hodge_orthogonal_decomposition
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, B u v = B v u)
    (H : V) (hH : 0 < B H H)
    (hindex : ∀ v, v ≠ 0 → B H v = 0 → B v v < 0)
    (v : V) :
    ∃ (a : ℝ) (w : V), v = a • H + w ∧ B H w = 0 ∧
      B v v = a ^ 2 * B H H + B w w ∧ (w = 0 ∨ B w w < 0) := by
  let a : ℝ := B H v / B H H
  let w : V := v - a • H
  have hHne : B H H ≠ 0 := ne_of_gt hH
  have ha : a * B H H = B H v := by
    dsimp [a]
    exact div_mul_cancel₀ _ hHne
  have hw : B H w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul]
    linarith
  have hv : v = a • H + w := by
    dsimp [w]
    abel
  refine ⟨a, w, hv, hw, ?_, ?_⟩
  · have hwh : B w H = 0 := by rw [hsym w H, hw]
    calc
      B v v = B (a • H + w) (a • H + w) := by simp only [← hv]
      _ = a ^ 2 * B H H + B w w := by
        simp only [map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hw, hwh]
        ring
  · by_cases h : w = 0
    · exact Or.inl h
    · exact Or.inr (hindex w h hw)

/-- Positive lattice control: the integral hyperbolic plane is even. -/
theorem hyperbolic_plane_even (x y : ℤ) : Even (2 * x * y) := by
  exact ⟨x * y, by ring⟩

/-- The displayed basis exhibits signature (1,1) exactly. -/
theorem hyperbolic_plane_signature (a b : ℝ) :
    2 * (a + b) * (a - b) = 2 * a ^ 2 - 2 * b ^ 2 := by ring

/-- H=(1,1); a nonzero vector orthogonal to H has negative square. -/
theorem hyperbolic_plane_hodge (x y : ℝ)
    (hne : (x, y) ≠ (0, 0)) (horth : x + y = 0) : 2 * x * y < 0 := by
  have hx : x ≠ 0 := by
    intro hx
    have hy : y = 0 := by linarith
    exact hne (by simp [hx, hy])
  have hy : y = -x := by linarith
  rw [hy]
  nlinarith [sq_pos_of_ne_zero hx]

theorem positive_plane_even (x y : ℤ) : Even (2 * x ^ 2 + 2 * y ^ 2) := by
  exact ⟨x ^ 2 + y ^ 2, by ring⟩

/-- Evenness alone is insufficient: diag(2,2) violates the Hodge condition. -/
theorem even_positive_plane_fails_hodge :
    ¬ (∀ x y : ℝ, (x, y) ≠ (0, 0) → x = 0 →
      2 * x ^ 2 + 2 * y ^ 2 < 0) := by
  intro h
  have hh := h 0 1 (by norm_num) rfl
  norm_num at hh

namespace E8Model

def Equation (x y z w : ℂ) : Prop := w ^ 2 = z ^ 3 + x * y ^ 5

/-- These are weighted-projective representatives, not affine coordinates on U. -/
def chart (u v : ℂ) : Fin 4 → ℂ := ![u ^ 2 - v ^ 3, 1, v, u]
def entire (t : ℂ) : Fin 4 → ℂ := ![t ^ 2, 1, 0, t]
def rational (t : ℂ) : Fin 4 → ℂ := ![0, 1, t ^ 2, t ^ 3]
def hitsSingularity (t : ℂ) : Fin 4 → ℂ := ![1, 0, t ^ 2, t ^ 3]

theorem chart_equation (u v : ℂ) :
    Equation (chart u v 0) (chart u v 1) (chart u v 2) (chart u v 3) := by
  dsimp [Equation, chart]
  ring

theorem entire_equation (t : ℂ) :
    Equation (entire t 0) (entire t 1) (entire t 2) (entire t 3) := by
  dsimp [Equation, entire]
  ring

theorem entire_avoids (t : ℂ) : entire t 1 ≠ 0 := by simp [entire]

theorem entire_injective : Function.Injective entire := by
  intro s t h
  have hw := congrFun h (3 : Fin 4)
  simpa [entire] using hw

theorem entire_differentiable : Differentiable ℂ entire := by
  refine differentiable_pi.mpr fun i => ?_
  fin_cases i <;> dsimp [entire] <;> fun_prop

/-- Weighted scaling has weights (1,1,2,3); the normalization y=1 fixes it. -/
theorem entire_weighted_nonconstant (s t c : ℂ)
    (hy : entire t 1 = c * entire s 1)
    (hw : entire t 3 = c ^ 3 * entire s 3) : t = s := by
  have hc : c = 1 := by simpa [entire] using hy.symm
  simpa [entire, hc] using hw

theorem rational_equation (t : ℂ) :
    Equation (rational t 0) (rational t 1) (rational t 2) (rational t 3) := by
  dsimp [Equation, rational]
  ring

theorem rational_avoids (t : ℂ) : rational t 1 ≠ 0 := by simp [rational]

theorem bad_control_equation (t : ℂ) :
    Equation (hitsSingularity t 0) (hitsSingularity t 1)
      (hitsSingularity t 2) (hitsSingularity t 3) := by
  dsimp [Equation, hitsSingularity]
  ring

theorem bad_control_hits : hitsSingularity 0 = ![1, 0, 0, 0] := by
  simp [hitsSingularity]

end E8Model

/-- The numerical genus formula gives genus at least three for degree at least four. -/
theorem plane_genus_formula_lower_bound (d : ℕ) (hd : 4 ≤ d) :
    6 ≤ (d - 1) * (d - 2) := by
  have h1 : 3 ≤ d - 1 := by omega
  have h2 : 2 ≤ d - 2 := by omega
  simpa using Nat.mul_le_mul h1 h2

theorem plane_genus_at_least_three (d : ℕ) (hd : 4 ≤ d) :
    3 ≤ (d - 1) * (d - 2) / 2 := by
  have h := plane_genus_formula_lower_bound d hd
  omega

/-- Polynomial identity only; the geometric section-space identification is separate. -/
theorem plane_hilbert_polynomial (n d : ℚ) :
    ((n + 2) * (n + 1) - (n - d + 2) * (n - d + 1)) / 2 =
      d * n + 1 - (d - 1) * (d - 2) / 2 := by ring

end Wave5Geometry

namespace Wave5Geometry

open UniformBombieriLang.BirationalTypes

/-- The one-dimensional regularity condition in the unmodified archive.
The hypothesis is the local expression of a regular differential as a multiple
of a local parameter differential. -/
theorem regular_one_of_local_expression
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (D : Derivation k K K) (f : K)
    (h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) →
      ∃ a u : O, f = (a : K) * D (u : K)) :
    Regular (fun _ : Fin 1 => D) 1 f := by
  intro O hO hk
  obtain ⟨a, u, hu⟩ := h O hO hk
  refine ⟨a, (fun _ : Fin 1 => u), ?_⟩
  simpa using hu

/-- Direct construction of the exact archive's GeneralType predicate.
For a smooth proper curve, take z = omega_2 / omega_1 and omega_1 = f dz.
The displayed local expressions are the precise geometric bridge still needed
from SmoothCurve.forms, not an assumption of GeneralType. -/
theorem generalType_of_two_local_differentials
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (z f : K) (D : Derivation k K K)
    (hz : IsTranscendenceBasis k (fun _ : Fin 1 => z))
    (hDz : D z = 1) (hf : f ≠ 0)
    (hfirst : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) →
      ∃ a u : O, f = (a : K) * D (u : K))
    (hsecond : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) →
      ∃ a u : O, f * z = (a : K) * D (u : K)) :
    GeneralType k K := by
  refine ⟨hfg, 1, (fun _ : Fin 1 => z), (fun _ : Fin 1 => D),
    1, f, hz, ?_, by norm_num, hf,
    regular_one_of_local_expression D f hfirst, ?_⟩
  · ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simpa using hDz
  · intro i
    exact regular_one_of_local_expression D (f * z) hsecond

/-- A version with genuine Kahler differentials. The map `evaluate` is the
universal evaluation map associated with D. The still-required scheme bridge
is spelled out by `hloc1`, `hloc2`, and the separating coordinate `hz`. -/
theorem generalType_of_two_regular_forms
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (omega1 omega2 : Ω[K⁄k])
    (hind : LinearIndependent k ![omega1, omega2])
    (z f : K) (D : Derivation k K K)
    (hz : IsTranscendenceBasis k (fun _ : Fin 1 => z))
    (hDz : D z = 1)
    (evaluate : Ω[K⁄k] →ₗ[K] K)
    (hevaluate : ∀ u : K, evaluate (KaehlerDifferential.D k K u) = D u)
    (hfirst : omega1 = f • KaehlerDifferential.D k K z)
    (hratio : omega2 = z • omega1)
    (hloc1 : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) →
      ∃ a u : O, omega1 = (a : K) • KaehlerDifferential.D k K (u : K))
    (hloc2 : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) →
      ∃ a u : O, omega2 = (a : K) • KaehlerDifferential.D k K (u : K)) :
    GeneralType k K := by
  have hnonzero : omega1 ≠ 0 := by
    simpa using hind.ne_zero (0 : Fin 2)
  have hf : f ≠ 0 := by
    intro h
    apply hnonzero
    simpa [h] using hfirst
  have hv1 : evaluate omega1 = f := by
    simp [hfirst, hevaluate, hDz, smul_eq_mul]
  have hv2 : evaluate omega2 = f * z := by
    simp [hratio, hv1, mul_comm, smul_eq_mul]
  apply generalType_of_two_local_differentials hfg z f D hz hDz hf
  · intro O hO hk
    obtain ⟨a, u, hu⟩ := hloc1 O hO hk
    refine ⟨a, u, ?_⟩
    have h := congrArg evaluate hu
    simpa [hv1, hevaluate, smul_eq_mul] using h
  · intro O hO hk
    obtain ⟨a, u, hu⟩ := hloc2 O hO hk
    refine ⟨a, u, ?_⟩
    have h := congrArg evaluate hu
    simpa [hv2, hevaluate, smul_eq_mul] using h

/-- The zero-dimensional specialization case required by Count. -/
theorem generalType_of_empty_transcendence_basis
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (hz : IsTranscendenceBasis k (Fin.elim0 : Fin 0 → K)) :
    GeneralType k K := by
  refine ⟨hfg, 0, Fin.elim0, Fin.elim0, 1, 1, hz, ?_,
    by norm_num, one_ne_zero, ?_, ?_⟩
  · ext i
    exact Fin.elim0 i
  · intro O hO hk
    refine ⟨1, Fin.elim0, ?_⟩
    simp
  · intro i
    exact Fin.elim0 i

/-- Linear independence of two differential coefficients forces the ratio
outside the constant field. Over an algebraically closed constant field, this
is the elementary input for transcendence of the ratio. -/
theorem independent_coefficients_ratio_nonconstant
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (a b : K)
    (hind : ∀ x y : k,
      algebraMap k K x * a + algebraMap k K y * b = 0 → x = 0 ∧ y = 0) :
    a ≠ 0 ∧ ∀ c : k, b / a ≠ algebraMap k K c := by
  have ha : a ≠ 0 := by
    intro h
    have hrel := hind 1 0 (by simp [h])
    exact one_ne_zero hrel.1
  refine ⟨ha, ?_⟩
  intro c h
  have hb : b = algebraMap k K c * a := (div_eq_iff ha).mp h
  have hrel : algebraMap k K (-c) * a + algebraMap k K 1 * b = 0 := by
    rw [map_neg, map_one, hb]
    ring
  exact one_ne_zero (hind (-c) 1 hrel).2

/-- Normalizes a derivation at the ratio b/a and constructs the exact archive
GeneralType witness with m=1. If omega_1=a dt and omega_2=b dt, the local
expressions are precisely their regularity. `htb` and `hD` isolate the remaining
separating-function-field bridge; no GeneralType hypothesis is assumed. -/
theorem generalType_from_ratio_coefficients
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (a b : K) (D0 : Derivation k K K)
    (hind : ∀ x y : k,
      algebraMap k K x * a + algebraMap k K y * b = 0 → x = 0 ∧ y = 0)
    (htb : IsTranscendenceBasis k (fun _ : Fin 1 => b / a))
    (hD : D0 (b / a) ≠ 0)
    (hloc1 : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ x : k, algebraMap k K x ∈ O) →
      ∃ alpha u : O, a = (alpha : K) * D0 (u : K))
    (hloc2 : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ x : k, algebraMap k K x ∈ O) →
      ∃ beta u : O, b = (beta : K) * D0 (u : K)) :
    GeneralType k K := by
  have ha : a ≠ 0 := (independent_coefficients_ratio_nonconstant a b hind).1
  let c : K := D0 (b / a)
  have hc : c ≠ 0 := hD
  have hnormalized : ((c⁻¹ • D0 : Derivation k K K) (b / a)) = 1 := by
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc
  apply generalType_of_two_local_differentials hfg (b / a) (a / c)
    (c⁻¹ • D0) htb hnormalized (div_ne_zero ha hc)
  · intro O hO hk
    obtain ⟨alpha, u, hu⟩ := hloc1 O hO hk
    refine ⟨alpha, u, ?_⟩
    change a / c = (alpha : K) * (c⁻¹ * D0 (u : K))
    rw [hu]
    simp only [div_eq_mul_inv]
    ring
  · intro O hO hk
    obtain ⟨beta, u, hu⟩ := hloc2 O hO hk
    refine ⟨beta, u, ?_⟩
    change (a / c) * (b / a) = (beta : K) * (c⁻¹ * D0 (u : K))
    calc
      (a / c) * (b / a) = b / c := by field_simp [ha, hc]
      _ = (beta : K) * (c⁻¹ * D0 (u : K)) := by
        rw [hu]
        simp only [div_eq_mul_inv]
        ring

/-- R9 uses precisely the Count conjunct. -/
theorem count_of_uniformBombieriLang
    (h : UniformBombieriLang.Statement) :
    UniformBombieriLang.UniformPoints.PointBounds.Count := h.2.2

/- The following Ackermann argument uses only the defining recurrences. -/
private theorem ack_zero_rec (n : ℕ) : ack 0 n = n + 1 := by simp
private theorem ack_succ_zero_rec (m : ℕ) : ack (m + 1) 0 = ack m 1 := by simp
private theorem ack_succ_succ_rec (m n : ℕ) :
    ack (m + 1) (n + 1) = ack m (ack (m + 1) n) := by simp

private theorem ack_gt_argument (m n : ℕ) : n < ack m n := by
  induction m generalizing n with
  | zero => rw [ack_zero_rec]; omega
  | succ m hm =>
    induction n with
    | zero =>
      rw [ack_succ_zero_rec]
      have h := hm 1
      omega
    | succ n hn =>
      rw [ack_succ_succ_rec]
      have h := hm (ack (m + 1) n)
      omega

private theorem ack_lt_next_argument (m n : ℕ) :
    ack m n < ack m (n + 1) := by
  cases m with
  | zero => rw [ack_zero_rec, ack_zero_rec]; omega
  | succ m =>
    rw [ack_succ_succ_rec]
    exact ack_gt_argument m (ack (m + 1) n)

private theorem ack_argument_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) :
    ack m a ≤ ack m b := by
  induction h with
  | refl => exact le_rfl
  | @step b h ih => exact ih.trans (le_of_lt (ack_lt_next_argument m b))

private theorem ack_row_step (m n : ℕ) : ack m n ≤ ack (m + 1) n := by
  cases n with
  | zero =>
    rw [ack_succ_zero_rec]
    exact ack_argument_mono m (by omega)
  | succ n =>
    rw [ack_succ_succ_rec]
    exact ack_argument_mono m (by have h := ack_gt_argument (m + 1) n; omega)

private theorem ack_row_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    ack a n ≤ ack b n := by
  induction h with
  | refl => exact le_rfl
  | @step b h ih => exact ih.trans (ack_row_step b n)

private theorem ack_one_formula (n : ℕ) : ack 1 n = n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ack 1 (n + 1) = ack 0 (ack 1 n) := ack_succ_succ_rec 0 n
      _ = (n + 1) + 2 := by
        rw [ack_zero_rec, ih]

private theorem ack_two_formula (n : ℕ) : ack 2 n = 2 * n + 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ack 2 (n + 1) = ack 1 (ack 2 n) := ack_succ_succ_rec 1 n
      _ = 2 * (n + 1) + 3 := by
        rw [ack_one_formula, ih]
        omega

private theorem ack_double_argument (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ack m (2 * n + 1) ≤ ack (m + 1) n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ack_succ_succ_rec]
    apply ack_argument_mono
    have h := ack_row_mono (show 2 ≤ m + 1 by omega) n
    rw [ack_two_formula] at h
    omega

/-- Three row shifts absorb the linear affine-encoding weight. -/
theorem ack23_linear_weight_le_base (b σ : ℕ) (hb : 2 ≤ b)
    (hσ : σ ≤ 5 * b) :
    ack 23 (σ + 1) ≤ ack (4 * b + 21) (b + 5) := by
  calc
    ack 23 (σ + 1) ≤ ack 23 (8 * b + 47) :=
      ack_argument_mono 23 (by omega)
    _ ≤ ack 24 (4 * b + 23) := by
      have h := ack_double_argument 23 (4 * b + 23) (by omega) (by omega)
      have heq : 2 * (4 * b + 23) + 1 = 8 * b + 47 := by omega
      simpa only [heq] using h
    _ ≤ ack 25 (2 * b + 11) := by
      have h := ack_double_argument 24 (2 * b + 11) (by omega) (by omega)
      have heq : 2 * (2 * b + 11) + 1 = 4 * b + 23 := by omega
      simpa only [heq] using h
    _ ≤ ack 26 (b + 5) := by
      have h := ack_double_argument 25 (b + 5) (by omega) (by omega)
      have heq : 2 * (b + 5) + 1 = 2 * b + 11 := by omega
      simpa only [heq] using h
    _ ≤ ack (4 * b + 21) (b + 5) := ack_row_mono (by omega) _

private theorem iterate_ge_start (G : ℕ → ℕ) (hG : ∀ b, b ≤ G b)
    (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using ih.trans (hG (G^[n] b))

private theorem iterate_ge_first (G : ℕ → ℕ) (hG : ∀ b, b ≤ G b)
    (n b : ℕ) (hn : 1 ≤ n) : G b ≤ G^[n] b := by
  cases n with
  | zero => omega
  | succ n =>
    simpa only [Function.iterate_succ_apply] using iterate_ge_start G hG n (G b)

private theorem jump_ge_function (G : ℕ → ℕ) (hG : ∀ b, b < G b)
    (b : ℕ) :
    G b ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G b := by
  have hle : ∀ x, x ≤ G x := fun x => le_of_lt (hG x)
  have h99 := iterate_ge_first G hle 99 b (by omega)
  have hpos : 1 ≤ G^[99] b := by have h := hG b; omega
  exact iterate_ge_first G hle (G^[99] b) b hpos

private theorem jump_gt_argument (G : ℕ → ℕ) (hG : ∀ b, b < G b)
    (b : ℕ) :
    b < UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G b :=
  (hG b).trans_le (jump_ge_function G hG b)

private theorem iterated_jump_bounds (G : ℕ → ℕ) (hG : ∀ b, b < G b)
    (n : ℕ) :
    (∀ b, b < ((UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[n]) G) b) ∧
    (∀ b, G b ≤ ((UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[n]) G) b) := by
  induction n with
  | zero => exact ⟨hG, fun _ => le_rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨jump_gt_argument _ ih.1,
      fun b => (ih.2 b).trans (jump_ge_function _ ih.1 b)⟩

/-- The exact comparison needed for the tricanonical affine-chart encoding. -/
theorem ack23_le_degreeBound (b σ : ℕ) (hb : 2 ≤ b) (hσ : σ ≤ 5 * b) :
    ack 23 (σ + 1) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  have hbase : ∀ x : ℕ, x < ack (4 * x + 21) (x + 5) := by
    intro x
    have h := ack_gt_argument (4 * x + 21) (x + 5)
    omega
  exact (ack23_linear_weight_le_base b σ hb hσ).trans
    ((iterated_jump_bounds (fun x => ack (4 * x + 21) (x + 5)) hbase 16).2 b)

end Wave5Geometry

-- This structure isolates the geometric input; its cardinal field is the
-- inequality induced by the intended injection into the affine encoding.

namespace Wave5Geometry


structure CurveCountEncoding
    (F : Type) [Field F] [NumberField F]
    (C : UniformMordellCount.Arithmetic.SmoothCurve F) : Type 1 where
  k : Type
  [field : Field k]
  [closed : IsAlgClosed k]
  [charZero : CharZero k]
  sigma : ℕ
  N : ℕ
  dimension_le : N ≤ sigma
  t : Set k
  independent : AlgebraicIndepOn ℚ id t
  K : IntermediateField (IntermediateField.adjoin ℚ t) k
  rank_le : Module.rank (IntermediateField.adjoin ℚ t) K ≤ sigma
  X : Set (Fin N → k)
  cutout : UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight sigma X
  general_type : ∀ (L : Type) [Field L] [Algebra k L] (xi : Fin N → L),
    (∀ P : MvPolynomial (Fin N) k,
      (∀ x ∈ X, MvPolynomial.eval x P = 0) → MvPolynomial.aeval xi P = 0) →
      UniformBombieriLang.BirationalTypes.GeneralType k
        (IntermediateField.adjoin k (Set.range xi))
  weight_le : sigma ≤ 5 * (C.genus + Module.finrank ℚ F)
  card_le : ENat.card C.Point ≤
    (UniformBombieriLang.UniformBounds.GeneralPosition.points (K : Set k) X).encard

attribute [instance] CurveCountEncoding.field CurveCountEncoding.closed
  CurveCountEncoding.charZero

/-- Exact conditional R9 reduction. The remaining hypothesis is a geometric
encoding with all Count inputs displayed; it does not assume an arithmetic
point bound or UniformMordellCount.Statement. -/
theorem uniformBombieriLang_and_curveEncodings_implies_uniformMordellCount
    (h : UniformBombieriLang.Statement)
    (hgeo : ∀ (F : Type) [Field F] [NumberField F]
      (C : UniformMordellCount.Arithmetic.SmoothCurve F),
      2 ≤ C.genus → Nonempty (CurveCountEncoding F C)) :
    UniformMordellCount.Statement := by
  intro F _ _ C hg
  obtain ⟨e⟩ := hgeo F C hg
  have hpoints := h.2.2 e.k e.sigma e.N e.dimension_le e.t e.independent
    e.K e.rank_le e.X e.cutout e.general_type
  have hb : 2 ≤ C.genus + Module.finrank ℚ F := by omega
  have hbound := ack23_le_degreeBound (C.genus + Module.finrank ℚ F)
    e.sigma hb e.weight_le
  exact e.card_le.trans (hpoints.trans (by exact_mod_cast hbound))

end Wave5Geometry

namespace Wave5Brody

open BombieriLangHeights.Arithmetic
open Metric

/-- The parameter is explicit: t = epsilon / (2 * epsilon + 4). -/
theorem exists_short_disc_parameter (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Real.log ((1 + t) / (1 - t)) < ε := by
  let t : ℝ := ε / (2 * ε + 4)
  have hden : 0 < 2 * ε + 4 := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ hden).2
    linarith
  have hmul : t * (2 * ε + 4) = ε := by
    dsimp [t]
    field_simp [ne_of_gt hden]
  have hd : 0 < 1 - t := by linarith
  have hr : 0 < (1 + t) / (1 - t) := div_pos (by linarith) hd
  have hrat : (1 + t) / (1 - t) < ε + 1 := by
    apply (div_lt_iff₀ hd).2
    nlinarith [hmul]
  refine ⟨t, ht, ht1, ?_⟩
  have hlog := Real.log_le_sub_one_of_pos hr
  linarith

/-- Any entire curve gives zero chain separation between its values at 0 and 1. -/
theorem entire_short_chains {N : ℕ} (S : Set (Hyperbolic.Space N))
    (f : ℂ → Hyperbolic.Space N) (hf : Differentiable ℂ f)
    (hS : ∀ z, f z ∈ S) :
    ∀ ε > 0, ∃ L < ε, Hyperbolic.Chain S L (f 0) (f 1) := by
  intro ε hε
  obtain ⟨t, ht, ht1, hlog⟩ := exists_short_disc_parameter ε hε
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have hnorm : ‖(t : ℂ)‖ = t := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  let X : ℂ → Hyperbolic.Space N := fun z => f (z / (t : ℂ))
  have hX : Differentiable ℂ X := by
    dsimp [X]
    fun_prop
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S := by
    intro z _
    exact hS (z / (t : ℂ))
  have hstart : Hyperbolic.Chain S 0 (f 0) (X 0) := by
    simpa [X] using
      (Hyperbolic.Chain.refl (S := S) (f 0) (1 : ℂ) one_ne_zero)
  have hchain := Hyperbolic.Chain.step (S := S) 0 (f 0) X (t : ℂ) 1
    hX.differentiableOn hmem (by rw [hnorm]; exact ht1) one_ne_zero hstart
  refine ⟨Real.log ((1 + t) / (1 - t)), hlog, ?_⟩
  rw [hnorm] at hchain
  simpa [X, htC] using hchain

/-- A nonradial entire curve with one endpoint outside the exceptional locus
    contradicts the archive's actual chain definition. -/
theorem not_hyperbolicModulo_of_entire {N : ℕ}
    {S Δ : Set (Hyperbolic.Space N)} (f : ℂ → Hyperbolic.Space N)
    (hf : Differentiable ℂ f) (hS : ∀ z, f z ∈ S)
    (hoff : f 0 ∉ Δ) (hnonradial : ¬ ∃ c : ℂ, f 1 = c • f 0) :
    ¬ Hyperbolic.HyperbolicModulo S Δ := by
  intro h
  rcases h (f 0) (hS 0) (f 1) (hS 1) (entire_short_chains S f hf hS) with h | h
  · exact hnonradial h
  · exact hoff h.1

abbrev ConePolynomial : Type := MvPolynomial (Option (Fin 2)) ℤ

def emptyEquations : Fin 0 → ConePolynomial := Fin.elim0

def affineBoundary : Fin 1 → ConePolynomial :=
  fun _ => MvPolynomial.X (some (0 : Fin 2))

def affineCone : Set (Fin 2 → ℂ) :=
  Brody.cone (M := 1) (0 : ℂ) emptyEquations affineBoundary

def affineEntire (z : ℂ) : Fin 2 → ℂ := ![1, z]

theorem affineEntire_mem (z : ℂ) : affineEntire z ∈ affineCone := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    simp [affineEntire] at h0
  · intro i
    exact Fin.elim0 i
  · refine ⟨0, ?_⟩
    simp [Brody.value, affineBoundary, affineEntire]

theorem affineEntire_differentiable : Differentiable ℂ affineEntire := by
  refine differentiable_pi.mpr fun i => ?_
  fin_cases i <;> dsimp [affineEntire] <;> fun_prop

theorem affineEntire_nonradial :
    ¬ ∃ c : ℂ, affineEntire 1 = c • affineEntire 0 := by
  rintro ⟨c, h⟩
  have h1 := congrFun h (1 : Fin 2)
  simp [affineEntire, Pi.smul_apply] at h1

/-- Literal archive cone and literal value-zero exceptional locus, with h = 1. -/
theorem affineCone_not_hyperbolicModulo :
    ¬ Hyperbolic.HyperbolicModulo affineCone
      {x | Brody.value (M := 1) (0 : ℂ) x (1 : ConePolynomial) = 0} := by
  apply not_hyperbolicModulo_of_entire affineEntire
    affineEntire_differentiable affineEntire_mem
  · simp [Brody.value]
  · exact affineEntire_nonradial

/-- The same curve already violates the archive's weaker projective Brody test. -/
theorem affineCone_not_noEntireCurve :
    ¬ Hyperbolic.NoEntireCurve affineCone := by
  intro h
  have h01 := h affineEntire affineEntire_differentiable affineEntire_mem
    (0 : ℂ) (1 : ℂ) (0 : Fin 2) (1 : Fin 2)
  norm_num [affineEntire] at h01

def radialEquations : Fin 1 → ConePolynomial :=
  fun _ => MvPolynomial.X (some (1 : Fin 2))

def radialCone : Set (Fin 2 → ℂ) :=
  Brody.cone (M := 1) (0 : ℂ) radialEquations affineBoundary

/-- Positive control: a genuine homogeneous cone consisting of one projective
    point. Its nonconstant radial curves do not obstruct HyperbolicModulo. -/
theorem radialCone_hyperbolicModulo (Δ : Set (Fin 2 → ℂ)) :
    Hyperbolic.HyperbolicModulo radialCone Δ := by
  intro p hp q hq _
  have hp0 : p 0 ≠ 0 := by
    obtain ⟨j, hj⟩ := hp.2.2
    simpa [Brody.value, affineBoundary] using hj
  have hp1 : p 1 = 0 := by
    simpa [Brody.value, radialEquations] using hp.2.1 (0 : Fin 1)
  have hq1 : q 1 = 0 := by
    simpa [Brody.value, radialEquations] using hq.2.1 (0 : Fin 1)
  left
  refine ⟨q 0 / p 0, ?_⟩
  funext i
  fin_cases i
  · simp [Pi.smul_apply, smul_eq_mul, hp0]
  · simp [Pi.smul_apply, smul_eq_mul, hp1, hq1]

end Wave5Brody

end
