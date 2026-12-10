import Mathlib
import SharpMordellConjecture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

/-!
Target: Lean 4.34.1 / Mathlib v4.34.1.
Source status: not compiled in the preparation environment.
Only archive definitions are used; its terminal admitted theorem is not used.
The concrete predicate examples use an affine-line algebra.
They are not a formal realization of the CM elliptic curve.
-/

open scoped LaurentSeries BigOperators
open Polynomial

noncomputable section
open SharpMordellConjecture.Arithmetic.MilnorWood

namespace Wave7

section Direct

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {A : Subalgebra F F⸨X⸩}

/-- The whole pole-window clause at genus zero is automatic. -/
theorem genus_zero_pole_window (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) :
    ∀ k ∈ Set.Icc (2 * 0 : ℕ) (4 * 0),
      ∃ f ∈ Submodule.span E (Set.range ι),
        f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
          ∀ m, v (f.coeff m) ≤ 1 := by
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst k
  refine ⟨1, ?_, ?_, ?_, ?_⟩
  · exact Submodule.subset_span ⟨(1 : A), map_one ι⟩
  · simp
  · simp
  · intro m
    by_cases hm : m = 0
    · subst m
      simp
    · simp [hm]

/-- This is an equivalence for the unmodified archive definition. -/
theorem isDisc_zero_iff (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsDisc 0 v ι μ ↔
      μ ≠ 0 ∧ ∀ f : A, (ι f).order = f.1.order ∧
        (ι f).leadingCoeff =
          μ ^ f.1.order * algebraMap F E f.1.leadingCoeff := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    exact ⟨h.1, h.2, genus_zero_pole_window v ι⟩

/-- Extraction of the actual archive witness, with no substitute structure. -/
theorem marked_genus_one_witness
    {n k : ℕ} {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc 1 χ v ι μ) (hk : k ∈ Set.Icc 2 4) :
    ∃ (c : A →₀ E) (f : E⸨X⸩),
      f = (c.sum fun a e => e • ι a) ∧
      f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
      (∀ m, v (f.coeff m) ≤ 1) ∧
      ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1 := by
  exact h.2.2 k (by simpa using hk)

/-- Monic normalization determines the coefficient of the pole basis vector. -/
theorem coefficient_of_monic_normalization (μ a : E) (k : ℕ)
    (hμ : μ ≠ 0) (ha : a * μ ^ (-(k : ℤ)) = 1) :
    a = μ ^ k := by
  have hpow : μ ^ k ≠ 0 := pow_ne_zero k hμ
  have ha' : a * (μ ^ k)⁻¹ = 1 := by simpa using ha
  have hm := congrArg (fun z : E => z * μ ^ k) ha'
  simpa [mul_assoc, hpow] using hm

end Direct

section LiteralTwoTerm

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {A : Subalgebra F F⸨X⸩}

noncomputable def twoTerm (x : A) (a b : E) : A →₀ E := by
  classical
  exact Finsupp.single 1 b + Finsupp.single x a

omit [Algebra F E] in
theorem twoTerm_support (x : A) (a b : E) :
    (↑(twoTerm x a b).support : Set A) ⊆ {1, x} := by
  classical
  intro u hu
  by_contra hm
  have hu1 : u ≠ 1 := by
    intro h
    subst u
    simp at hm
  have hux : u ≠ x := by
    intro h
    subst u
    simp at hm
  have hz : twoTerm x a b u = 0 := by
    simp [twoTerm, hu1, hux]
  exact (Finsupp.mem_support_iff.mp hu) hz

theorem twoTerm_expansion (ι : A →ₐ[F] E⸨X⸩)
    (x : A) (a b : E) :
    (twoTerm x a b).sum (fun u e => e • ι u) =
      b • (1 : E⸨X⸩) + a • ι x := by
  classical
  simp [twoTerm, Finsupp.sum_add_index, add_smul]

theorem twoTerm_evaluation (χ : A →ₐ[F] F)
    (x : A) (a b : E) :
    (twoTerm x a b).sum (fun u e => e * algebraMap F E (χ u)) =
      b + a * algebraMap F E (χ x) := by
  classical
  simp [twoTerm, Finsupp.sum_add_index, add_mul]

/-- Literal two-term witness normalization, using the actual archive scaling. -/
theorem marked_twoTerm_normalization
    {n k : ℕ} {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc 1 χ v ι μ) (hk : k ∈ Set.Icc 2 4)
    (x : A) (hxo : x.1.order = -(k : ℤ)) (hxl : x.1.leadingCoeff = 1)
    (hx0 : (ι x).coeff 0 = 0)
    (a b : E) (f : E⸨X⸩)
    (hf : f = (twoTerm x a b).sum (fun u e => e • ι u))
    (hfo : f.order = -(k : ℤ)) (hfl : f.leadingCoeff = 1) :
    a = μ ^ k ∧ f.coeff 0 = b := by
  have hkn : -(k : ℤ) ≠ 0 := by
    have hkp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk.1
    omega
  have hxord : (ι x).order = -(k : ℤ) := (h.2.1 x).1.trans hxo
  have hxlc : (ι x).leadingCoeff = μ ^ (-(k : ℤ)) := by
    simpa [hxo, hxl] using (h.2.1 x).2
  have hxc : (ι x).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) := by
    simpa only [HahnSeries.leadingCoeff_eq, hxord] using hxlc
  have hfc : f.coeff (-(k : ℤ)) = 1 := by
    rw [← hfo, ← HahnSeries.leadingCoeff_eq]
    exact hfl
  have hrep : f = b • (1 : E⸨X⸩) + a • ι x :=
    hf.trans (twoTerm_expansion ι x a b)
  have ha : a * μ ^ (-(k : ℤ)) = 1 := by
    simpa [hrep, HahnSeries.coeff_add, hkn, hxc, smul_eq_mul] using hfc
  refine ⟨coefficient_of_monic_normalization μ a k h.1 ha, ?_⟩
  simp [hrep, HahnSeries.coeff_add, hx0, smul_eq_mul]

/--
This is the requested support-{1,x} version. The explicit f is normalized and bounded, and its evaluation at i is bounded;
no universal assertion about all archive witnesses is used.
-/
theorem marked_twoTerm_collision_ultrametric
    {n k : ℕ} {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc 1 χ v ι μ) (hk : k ∈ Set.Icc 2 4)
    (i : Fin n) (x : A)
    (hxo : x.1.order = -(k : ℤ)) (hxl : x.1.leadingCoeff = 1)
    (hx0 : (ι x).coeff 0 = 0)
    (a b : E) (f : E⸨X⸩)
    (hf : f = (twoTerm x a b).sum (fun u e => e • ι u))
    (hfo : f.order = -(k : ℤ)) (hfl : f.leadingCoeff = 1)
    (hcoeff : ∀ m, v (f.coeff m) ≤ 1)
    (heval : v ((twoTerm x a b).sum
      (fun u e => e * algebraMap F E (χ i u))) ≤ 1)
    (hultra : ∀ u w : E, v (u + w) ≤ max (v u) (v w)) :
    v μ ^ k * v (algebraMap F E (χ i x)) ≤ 1 := by
  obtain ⟨ha, hb⟩ := marked_twoTerm_normalization h hk x hxo hxl hx0 a b f hf hfo hfl
  have hbc : v b ≤ 1 := by simpa [hb] using hcoeff 0
  have hev : v (b + μ ^ k * algebraMap F E (χ i x)) ≤ 1 := by
    simpa [twoTerm_evaluation, ha] using heval
  have hid : μ ^ k * algebraMap F E (χ i x) =
      (b + μ ^ k * algebraMap F E (χ i x)) + -b := by ring
  have hh : v (μ ^ k * algebraMap F E (χ i x)) ≤ 1 := by
    rw [hid]
    exact (hultra _ _).trans (max_le hev (by simpa using hbc))
  simpa using hh

theorem marked_twoTerm_collision_triangle
    {n k : ℕ} {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc 1 χ v ι μ) (hk : k ∈ Set.Icc 2 4)
    (i : Fin n) (x : A)
    (hxo : x.1.order = -(k : ℤ)) (hxl : x.1.leadingCoeff = 1)
    (hx0 : (ι x).coeff 0 = 0)
    (a b : E) (f : E⸨X⸩)
    (hf : f = (twoTerm x a b).sum (fun u e => e • ι u))
    (hfo : f.order = -(k : ℤ)) (hfl : f.leadingCoeff = 1)
    (hcoeff : ∀ m, v (f.coeff m) ≤ 1)
    (heval : v ((twoTerm x a b).sum
      (fun u e => e * algebraMap F E (χ i u))) ≤ 1) :
    v μ ^ k * v (algebraMap F E (χ i x)) ≤ 2 := by
  obtain ⟨ha, hb⟩ := marked_twoTerm_normalization h hk x hxo hxl hx0 a b f hf hfo hfl
  have hbc : v b ≤ 1 := by simpa [hb] using hcoeff 0
  have hev : v (b + μ ^ k * algebraMap F E (χ i x)) ≤ 1 := by
    simpa [twoTerm_evaluation, ha] using heval
  have hid : μ ^ k * algebraMap F E (χ i x) =
      (b + μ ^ k * algebraMap F E (χ i x)) + -b := by ring
  have hh : v (μ ^ k * algebraMap F E (χ i x)) ≤ 2 := by
    calc
      v (μ ^ k * algebraMap F E (χ i x)) =
          v ((b + μ ^ k * algebraMap F E (χ i x)) + -b) := congrArg v hid
      _ ≤ v (b + μ ^ k * algebraMap F E (χ i x)) + v (-b) := v.add_le _ _
      _ ≤ 1 + 1 := add_le_add hev (by simpa using hbc)
      _ = 2 := by norm_num
  simpa using hh

end LiteralTwoTerm

/-!
These examples instantiate the unmodified archive predicate. The positive
example is an affine-line algebra, not an elliptic curve or IsPointedCurve 1.
-/
namespace ConcretePredicate

open Polynomial

noncomputable def embed : ℝ[X] →ₐ[ℝ] ℝ⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℝ))

theorem embed_monomial (n : ℕ) (a : ℝ) :
    embed (Polynomial.monomial n a) = HahnSeries.single (-(n : ℤ)) a := by
  have hneg : n • (-1 : ℤ) = -(n : ℤ) := by simp
  rw [embed, Polynomial.aeval_monomial, HahnSeries.single_pow, one_pow, hneg,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

theorem embed_coeff (P : ℝ[X]) (n : ℕ) :
    (embed P).coeff (-(n : ℤ)) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp only [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, hP, hQ]
  | monomial m a =>
      by_cases h : m = n
      · subst m
        simp [embed_monomial]
      · have hn : -(m : ℤ) ≠ -(n : ℤ) := by omega
        simp [embed_monomial, Polynomial.coeff_monomial, h, Ne.symm hn]

theorem embed_injective : Function.Injective embed := by
  intro P Q h
  apply Polynomial.ext
  intro n
  simpa only [embed_coeff] using
    congrArg (fun f : ℝ⸨X⸩ => f.coeff (-(n : ℤ))) h

noncomputable def A : Subalgebra ℝ ℝ⸨X⸩ := embed.range
noncomputable def polyEquiv : ℝ[X] ≃ₐ[ℝ] A :=
  AlgEquiv.ofInjective embed embed_injective

@[simp] theorem coe_polyEquiv (P : ℝ[X]) :
    (polyEquiv P).1 = embed P := by
  exact AlgEquiv.ofInjective_apply embed embed_injective P

noncomputable def χ (q : ℝ) : Fin 1 → A →ₐ[ℝ] ℝ :=
  fun _ => (Polynomial.aeval q).comp polyEquiv.symm.toAlgHom

@[simp] theorem χ_polyEquiv (q : ℝ) (i : Fin 1) (P : ℝ[X]) :
    χ q i (polyEquiv P) = Polynomial.aeval q P := by
  simp [χ]

noncomputable def monomial (k : ℕ) : A := polyEquiv (Polynomial.X ^ k)

@[simp] theorem coe_monomial (k : ℕ) :
    (monomial k).1 = HahnSeries.single (-(k : ℤ)) (1 : ℝ) := by
  rw [monomial, coe_polyEquiv]
  simp [embed, HahnSeries.single_pow]

theorem monomial_coeff_bound (v : AbsoluteValue ℝ ℝ) (k : ℕ) (m : ℤ) :
    v ((monomial k).1.coeff m) ≤ 1 := by
  rw [coe_monomial]
  by_cases hm : -(k : ℤ) = m
  · subst m
    simp
  · simp [Ne.symm hm]

/-- A nonvacuous IsMarkedDisc 1 instance with one actual marked evaluation. -/
theorem positive (v : AbsoluteValue ℝ ℝ) :
    IsMarkedDisc 1 (χ 1) v A.val (1 : ℝ) := by
  classical
  refine ⟨by norm_num, ?_, ?_⟩
  · intro f
    constructor
    · rfl
    · simp
  · intro k hk
    refine ⟨Finsupp.single (monomial k) 1, (monomial k).1, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · exact monomial_coeff_bound v k
    · intro i
      simp [monomial]

/-- The k=2 witness satisfies the literal two-term theorem's structural hypotheses. -/
theorem positive_sparse (v : AbsoluteValue ℝ ℝ) :
    let x := monomial 2
    let c := twoTerm x (1 : ℝ) 0
    let f := x.1
    IsMarkedDisc 1 (χ 1) v A.val (1 : ℝ) ∧
    x.1.order = -2 ∧ x.1.leadingCoeff = 1 ∧
    (A.val x).coeff 0 = 0 ∧ (↑c.support : Set A) ⊆ {1, x} ∧
    f = c.sum (fun u e => e • A.val u) ∧
    f.order = -2 ∧ f.leadingCoeff = 1 ∧
    (∀ m, v (f.coeff m) ≤ 1) ∧
    ∀ i, v (c.sum (fun u e => e * algebraMap ℝ ℝ (χ 1 i u))) ≤ 1 := by
  classical
  dsimp only
  refine ⟨positive v, ?_, ?_, ?_, twoTerm_support _ _ _, ?_, ?_, ?_,
    monomial_coeff_bound v 2, ?_⟩
  · simp
  · simp
  · simp
  · rw [twoTerm, Finsupp.single_zero, zero_add,
      Finsupp.sum_single_index (zero_smul ℝ (A.val (monomial 2)))]
    simp
  · simp
  · simp
  · intro i
    simp [twoTerm, monomial]

/-- An explicit invocation of the direct archive collision theorem. -/
theorem positive_collision_instantiation (v : AbsoluteValue ℝ ℝ) :
    v (1 : ℝ) ^ 2 * v (algebraMap ℝ ℝ (χ 1 0 (monomial 2))) ≤ 2 := by
  exact marked_twoTerm_collision_triangle (positive v) (by norm_num)
    0 (monomial 2) (by simp) (by simp) (by simp)
    1 0 (monomial 2).1 (by simp [twoTerm]) (by simp) (by simp)
    (monomial_coeff_bound v 2) (by simp [twoTerm, monomial])

/-- The same normalized pole witness fails the marked condition at U=3. -/
theorem negative_sparse :
    let c : A →₀ ℝ := twoTerm (monomial 2) (1 : ℝ) 0
    let f := (monomial 2).1
    f = c.sum (fun u e => e • A.val u) ∧
    f.order = -2 ∧ f.leadingCoeff = 1 ∧
    (∀ m, (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) (f.coeff m) ≤ 1) ∧
    (AbsoluteValue.abs : AbsoluteValue ℝ ℝ)
      (c.sum (fun u e => e * algebraMap ℝ ℝ (χ 3 0 u))) = 9 ∧
    ¬ ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ)
      (c.sum (fun u e => e * algebraMap ℝ ℝ (χ 3 0 u))) ≤ 1) := by
  classical
  dsimp only
  refine ⟨by rw [twoTerm, Finsupp.single_zero, zero_add,
      Finsupp.sum_single_index (zero_smul ℝ (A.val (monomial 2)))]; simp,
    by simp, by simp, monomial_coeff_bound AbsoluteValue.abs 2, ?_, ?_⟩
  · norm_num [twoTerm, monomial]
  · norm_num [twoTerm, monomial]

/-- The pole-window condition cannot hold on the concrete constant subalgebra. -/
theorem negative_constants {F E : Type} [Field F] [Field E] [Algebra F E]
    {n : ℕ}
    (χ₀ : Fin n → (⊥ : Subalgebra F F⸨X⸩) →ₐ[F] F)
    (v : AbsoluteValue E ℝ)
    (ι : (⊥ : Subalgebra F F⸨X⸩) →ₐ[F] E⸨X⸩) (μ : E) :
    ¬ IsMarkedDisc 1 χ₀ v ι μ := by
  classical
  intro h
  obtain ⟨c, f, hf, ho, hl, hc, he⟩ := h.2.2 2 (by norm_num)
  have ha : ∀ a : (⊥ : Subalgebra F F⸨X⸩), (ι a).coeff (-2) = 0 := by
    intro a
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp a.2
    have har : a = algebraMap F (⊥ : Subalgebra F F⸨X⸩) r := by
      apply Subtype.ext
      simpa using hr.symm
    rw [har, ι.commutes, HahnSeries.algebraMap_apply']
    exact HahnSeries.embDomain_notin_image_support (by
      rintro ⟨n, _, hn⟩
      change (n : ℤ) = -2 at hn
      omega)
  have hzero : f.coeff (-2) = 0 := by
    rw [hf]
    simp [Finsupp.sum, ha]
  have hone : f.coeff (-2) = 1 := by
    simpa only [HahnSeries.leadingCoeff_eq, ho, Nat.cast_ofNat] using hl
  exact zero_ne_one (hzero.symm.trans hone)

/-- Fully specified marked evaluation and inclusion on the constant algebra. -/
theorem negative (v : AbsoluteValue ℝ ℝ) :
    ¬ IsMarkedDisc 1
      (fun _ : Fin 1 => (Algebra.botEquiv ℝ ℝ⸨X⸩).toAlgHom)
      v (⊥ : Subalgebra ℝ ℝ⸨X⸩).val (1 : ℝ) := by
  exact negative_constants _ _ _ _

end ConcretePredicate

/-! Exact rational certificates.  Index n means the multiple nQ. -/

def qx : ℕ → ℚ
  | 1 => -1
  | 2 => 9 / 4
  | 3 => -1 / 169
  | 4 => 12769 / 7056
  | 5 => -1803649 / 2325625
  | 6 => 3263037129 / 38613796
  | _ => 0

def qy : ℕ → ℚ
  | 1 => 1
  | 2 => -21 / 8
  | 3 => 239 / 2197
  | 4 => 900271 / 592704
  | 5 => -3693595151 / 3546578125
  | 6 => 186368366079819 / 239946128344
  | _ => 0

def qd : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 13
  | 4 => 84
  | 5 => 1525
  | 6 => 6214
  | _ => 1

def qa : ℕ → ℤ
  | 1 => -1
  | 2 => 9
  | 3 => -1
  | 4 => 12769
  | 5 => -1803649
  | 6 => 3263037129
  | _ => 0

def qb : ℕ → ℤ
  | 1 => 1
  | 2 => -21
  | 3 => 239
  | 4 => 900271
  | 5 => -3693595151
  | 6 => 186368366079819
  | _ => 0

def qSlope : ℕ → ℚ
  | 1 => 1 / 2
  | 2 => -29 / 26
  | 3 => -979 / 1092
  | 4 => 23659 / 128100
  | 5 => -86192539 / 9476350
  | _ => 0

theorem points_on_curve (n : ℕ) (hn : n ∈ Finset.Icc 1 6) :
    qy n ^ 2 = qx n ^ 3 - 2 * qx n := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn6⟩
  interval_cases n <;> norm_num [qx, qy]

theorem tangent_certificate :
    qy 1 ≠ 0 ∧
    qSlope 1 = (3 * qx 1 ^ 2 - 2) / (2 * qy 1) ∧
    qx 2 = qSlope 1 ^ 2 - 2 * qx 1 ∧
    qy 2 = qSlope 1 * (qx 1 - qx 2) - qy 1 := by
  norm_num [qx, qy, qSlope]

theorem chord_certificates (n : ℕ) (hn : n ∈ Finset.Icc 2 5) :
    qx n ≠ qx 1 ∧
    qSlope n = (qy n - qy 1) / (qx n - qx 1) ∧
    qx (n + 1) = qSlope n ^ 2 - qx n - qx 1 ∧
    qy (n + 1) = qSlope n * (qx n - qx (n + 1)) - qy n := by
  rcases Finset.mem_Icc.mp hn with ⟨hn2, hn5⟩
  interval_cases n <;> norm_num [qx, qy, qSlope]

theorem reduced_coordinates (n : ℕ) (hn : n ∈ Finset.Icc 1 6) :
    qx n = (qa n : ℚ) / (qd n : ℚ) ^ 2 ∧
    qy n = (qb n : ℚ) / (qd n : ℚ) ^ 3 ∧
    Nat.Coprime (qa n).natAbs (qd n) ∧ 0 < qd n := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn6⟩
  interval_cases n <;> norm_num [qx, qy, qa, qb, qd, Nat.Coprime]

theorem denominator_factorizations :
    qd 4 = 2 ^ 2 * 3 * 7 ∧
    qd 5 = 5 ^ 2 * 61 ∧
    qd 6 = 2 * 13 * 239 ∧
    5 ^ 2 ∣ qd 5 ∧ ¬ 5 ^ 3 ∣ qd 5 := by
  norm_num [qd]

theorem curve_discriminant_certificate :
    (-16 : ℤ) * (4 * (-2) ^ 3 + 27 * 0 ^ 2) = 512 := by
  norm_num

/-! The determinant is an actual 3-by-3 determinant, in the ordered
principal-part basis x, -y, x^2. -/

theorem principal_part_det {K : Type*} [Field K] (μ : K) :
    Matrix.det !![μ⁻¹ ^ 2, 0, 0;
                 0, μ⁻¹ ^ 3, 0;
                 0, 0, μ⁻¹ ^ 4] = μ⁻¹ ^ 9 := by
  rw [Matrix.det_fin_three]
  simp; ring

theorem principal_part_det_zpow {K : Type*} [Field K] (μ : K) :
    Matrix.det !![μ ^ (-2 : ℤ), 0, 0;
                 0, μ ^ (-3 : ℤ), 0;
                 0, 0, μ ^ (-4 : ℤ)] = μ ^ (-9 : ℤ) := by
  simpa only [zpow_neg, zpow_ofNat, inv_pow] using principal_part_det μ

private theorem twice_sum_range (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, i) + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem pole_window_weight (g : ℕ) :
    (∑ k ∈ Finset.Icc (2 * g) (4 * g), k) = 3 * g * (2 * g + 1) := by
  have hd : Disjoint (Finset.range (2 * g)) (Finset.Icc (2 * g) (4 * g)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc] at hj
    omega
  have hu : Finset.range (4 * g + 1) =
      Finset.range (2 * g) ∪ Finset.Icc (2 * g) (4 * g) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hs := twice_sum_range (4 * g + 1)
  rw [hu, Finset.sum_union hd] at hs
  have ht := twice_sum_range (2 * g)
  nlinarith

theorem genus_one_window_weight :
    (∑ k ∈ Finset.Icc 2 4, k) = (9 : ℕ) := by
  decide

/-! These certificates concern the actual evaluation map at 5Q.
They do not identify that lattice with a disc metric. -/

theorem fifth_formal_parameter_certificate :
    -qx 5 / qy 5 = (-2048075 : ℚ) / 2750257 ∧
    5 ^ 2 ∣ (2048075 : ℕ) ∧ ¬ 5 ^ 3 ∣ (2048075 : ℕ) ∧
    Nat.Coprime 2750257 5 := by
  norm_num [qx, qy, Nat.Coprime]

theorem evaluation_basis_at_fifth_point :
    qx 5 + (2325625 : ℚ) / 1803649 * qx 5 ^ 2 = 0 ∧
    -qy 5 - (4194141925 : ℚ) / 2422300607 * qx 5 ^ 2 = 0 ∧
    (5408531640625 : ℚ) / 3253149715201 * qx 5 ^ 2 = 1 := by
  norm_num [qx, qy]

theorem evaluation_lattice_determinant :
    Matrix.det !![(1 : ℚ), 0, 0;
                 0, 1, 0;
                 2325625 / 1803649, -4194141925 / 2422300607,
                   5408531640625 / 3253149715201] =
      (5408531640625 : ℚ) / 3253149715201 := by
  norm_num [Matrix.det_fin_three]

theorem evaluation_lattice_index_certificate :
    5408531640625 = (5 : ℕ) ^ 8 * 61 ^ 4 ∧
    3253149715201 = (17 : ℕ) ^ 4 * 79 ^ 4 ∧
    ¬ 5 ∣ (61 : ℕ) ∧ ¬ 5 ∣ (3253149715201 : ℕ) ∧
    4 * 2 = (8 : ℕ) ∧ (2 + 3 + 4) * 2 = (18 : ℕ) ∧ 8 < (18 : ℕ) := by
  norm_num

/- [lean-helper] Exact CM arithmetic, not a formalization of the full isogeny. -/

def cmPi : ℂ := 2 + Complex.I

def cmFrobenius : ℂ := -2 - Complex.I

theorem cm_pi_norm_trace :
    cmPi.re ^ 2 + cmPi.im ^ 2 = 5 ∧
      cmFrobenius + (-2 + Complex.I) = (-4 : ℂ) ∧
      cmFrobenius * (-2 + Complex.I) = (5 : ℂ) := by
  constructor
  · norm_num [cmPi]
  constructor
  · unfold cmFrobenius
    ring
  · apply Complex.ext <;>
      norm_num [cmFrobenius, Complex.mul_re, Complex.mul_im]

theorem cm_kernel_factorization (u : ℂ) :
    (5 * u - 2 - 4 * Complex.I) * (5 * u - 2 + 4 * Complex.I) =
      5 * (5 * u ^ 2 - 4 * u + 4) := by
  calc
    _ = 25 * u ^ 2 - 20 * u + 4 - 16 * Complex.I ^ 2 := by ring
    _ = _ := by norm_num [Complex.I_sq]; ring

/-- The denominator of the displayed x-pullback has no cancellation at
    any root of its kernel polynomial. -/
theorem cm_kernel_numerator_nonzero (x : ℂ)
    (hx : 5 * x ^ 2 = 2 + 4 * Complex.I) :
    5 * x ^ 2 - 2 - 4 * Complex.I = 0 ∧
      (3 - 4 * Complex.I) * x * (x ^ 2 - 2 + 4 * Complex.I) ^ 2 ≠ 0 := by
  constructor
  · rw [hx]
    ring
  · have hx0 : x ≠ 0 := by
      intro h
      subst x
      have h' := congrArg Complex.re hx
      norm_num at h'
    have hc : (3 - 4 * Complex.I : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      norm_num at h'
    have hf : x ^ 2 - 2 + 4 * Complex.I ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re hx
      have h2 := congrArg Complex.re h
      norm_num [Complex.mul_re] at h1 h2
      linarith
    exact mul_ne_zero (mul_ne_zero hc hx0) (pow_ne_zero 2 hf)

theorem cm_fiveQ_kernel_denominator :
    5 * (-1803649 : ℤ) ^ 2 - 2 * 1525 ^ 4 = 5448685294755 ∧
      -4 * (1525 : ℤ) ^ 4 = -21634126562500 := by
  norm_num

theorem cm_fiveQ_kernel_norm_factorization :
    (5448685294755 : ℤ) ^ 2 + (-21634126562500 : ℤ) ^ 2 =
      5 ^ 2 * 277 * 521 * 1553 * 1025621 * 86610864881 := by
  norm_num

theorem cm_contracted_frobenius_polynomial (a c mu t : ℂ) :
    a * (mu * t) + c * (mu * t) ^ 5 =
      mu * (a * t + c * mu ^ 4 * t ^ 5) := by
  ring

/-- The residue i=3 is the prime (2+i). -/
theorem cm_frobenius_coefficients_mod_five :
    (-(2 : ZMod 5) - 3) = 0 ∧ (32 : ZMod 5) * (1 - 3) = 1 := by
  decide

/-- At mu=25 the rescaled linear and degree-five terms both reduce to zero. -/
theorem cm_contracted_frobenius_mod_five (t : ZMod 5) :
    (-(2 : ZMod 5) - 3) * t +
      (32 : ZMod 5) * (1 - 3) * (25 : ZMod 5) ^ 4 * t ^ 5 = 0 := by
  have h1 : (-(2 : ZMod 5) - 3) = 0 := by decide
  have h2 : (25 : ZMod 5) = 0 := by decide
  rw [h1, h2]
  ring

theorem cm_fiveQ_depth_comparison :
    min (2 + 1 : ℕ) (5 * 2) = 3 ∧ (3 : ℕ) < 5 * 2 := by
  norm_num

theorem cm_pooled_dimensions :
    4 * (1 + (5 - 1) + (61 - 1) : ℕ) = 260 ∧
      (1 + 3 * 3 : ℕ) = 10 ∧ (10 : ℕ) < 260 := by
  norm_num

theorem cm_fiveQ_lattice_indices :
    (1525 : ℕ) ^ 4 = 5 ^ 8 * 61 ^ 4 ∧
      (1525 : ℕ) ^ 9 = 5 ^ 18 * 61 ^ 9 ∧
      (1525 : ℕ) ^ 9 = 1525 ^ 4 * 1525 ^ 5 := by
  norm_num

/-- The ordinary triangle-inequality constant cannot be decreased to one. -/
theorem triangle_constant_two_is_sharp :
    |(-1 : ℚ)| ≤ 1 ∧
    |(-1 : ℚ) + (1 : ℚ) ^ 2 * 2| ≤ 1 ∧
    |(1 : ℚ)| ^ 2 * |(2 : ℚ)| = 2 ∧
    ¬ (|(1 : ℚ)| ^ 2 * |(2 : ℚ)| ≤ 1) := by
  norm_num

/-- A split degree-p Gaussian norm is impossible for p congruent to 3 mod 4. -/
theorem no_gaussian_norm_three_mod_four :
    ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by
  decide

end Wave7

end
