import Mathlib
import BogomolovMiyaokaYau

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

section RhoTauPart

namespace W9Audit

open BogomolovMiyaokaYau.Arithmetic
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField
open scoped ENNReal NNReal Topology

private theorem genus_real_ge_two {g : ℕ} (hg : 2 ≤ g) : (2 : ℝ) ≤ g := by
  exact_mod_cast hg

theorem rho_nonneg {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ rho g s := by
  have hg' := genus_real_ge_two hg
  unfold rho
  split_ifs with h
  · positivity
  · have hd : 0 < 3 * s := by linarith
    have hq : (g - 1 : ℝ) ^ 2 / (3 * s) ≤ g - 1 := by
      apply (div_le_iff₀ hd).2
      nlinarith
    linarith

theorem rho_le_three_mul {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (_hs : 0 ≤ s) :
    rho g s ≤ 3 * s := by
  have hg' := genus_real_ge_two hg
  unfold rho
  split_ifs with h
  · exact le_rfl
  · have hd : 0 < 3 * s := by linarith
    have hq : 2 * g - 2 - 3 * s ≤ (g - 1 : ℝ) ^ 2 / (3 * s) := by
      apply (le_div_iff₀ hd).2
      nlinarith [sq_nonneg (3 * s - (g - 1))]
    linarith

theorem rho_le_two_mul_sub_two {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    rho g s ≤ 2 * g - 2 := by
  have hg' := genus_real_ge_two hg
  unfold rho
  split_ifs with h
  · linarith
  · have : 0 ≤ (g - 1 : ℝ) ^ 2 / (3 * s) := by positivity
    linarith

theorem rho_le_min {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    rho g s ≤ min (2 * g - 2 : ℝ) (3 * s) :=
  le_min (rho_le_two_mul_sub_two hg hs) (rho_le_three_mul hg hs)

theorem rho_eq_three_mul {g : ℕ} {s : ℝ} (hs : 3 * s ≤ g - 1) :
    rho g s = 3 * s := by simp [rho, hs]

theorem rho_strict_gap {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : g - 1 < 3 * s) :
    rho g s < min (2 * g - 2 : ℝ) (3 * s) := by
  have hg' := genus_real_ge_two hg
  have hd : 0 < 3 * s := by linarith
  rw [rho, ite_eq_right (not_le.mpr hs)]
  apply lt_min
  · have hp : 0 < (g - 1 : ℝ) ^ 2 / (3 * s) := div_pos (sq_pos_of_pos (by linarith)) hd
    linarith
  · have hq : 2 * g - 2 - 3 * s < (g - 1 : ℝ) ^ 2 / (3 * s) := by
      apply (lt_div_iff₀ hd).2
      nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]
    linarith

theorem rho_mono {g : ℕ} (hg : 2 ≤ g) : MonotoneOn (rho g) (Set.Ici 0) := by
  intro s hs t ht hst
  have hg' := genus_real_ge_two hg
  unfold rho
  split_ifs with hs' ht' ht'
  · linarith
  · have hd : 0 < 3 * t := by linarith
    have hq : (g - 1 : ℝ) ^ 2 / (3 * t) ≤ g - 1 := by
      apply (div_le_iff₀ hd).2
      nlinarith
    linarith
  · exfalso
    linarith
  · have hds : 0 < 3 * s := by linarith
    have hdt : 3 * s ≤ 3 * t := by linarith
    exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) hds hdt) _

theorem rho_min_max_formula {g : ℕ} (hg : 2 ≤ g) (s : ℝ) :
    rho g s = min (3 * s) (g - 1) + (g - 1) -
      (g - 1 : ℝ) ^ 2 / max (g - 1 : ℝ) (3 * s) := by
  have hg' := genus_real_ge_two hg
  have hn : (g - 1 : ℝ) ≠ 0 := by linarith
  unfold rho
  by_cases hs : 3 * s ≤ g - 1
  · rw [ite_eq_left hs, min_eq_left hs, max_eq_left hs]
    field_simp
    ring
  · rw [ite_eq_right hs, min_eq_right (le_of_not_ge hs), max_eq_right (le_of_not_ge hs)]
    ring

theorem rho_continuous {g : ℕ} (hg : 2 ≤ g) : Continuous (rho g) := by
  have hg' := genus_real_ge_two hg
  have heq : rho g = fun s : ℝ => min (3 * s) (g - 1) + (g - 1) -
      (g - 1 : ℝ) ^ 2 / max (g - 1 : ℝ) (3 * s) := funext (rho_min_max_formula hg)
  rw [heq]
  apply Continuous.sub
  · fun_prop
  · apply Continuous.div
    · fun_prop
    · fun_prop
    · intro s
      have : 0 < max (g - 1 : ℝ) (3 * s) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact ne_of_gt this

theorem rho_continuousAt_threshold {g : ℕ} (hg : 2 ≤ g) :
    ContinuousAt (rho g) ((g - 1 : ℝ) / 3) :=
  (rho_continuous hg).continuousAt

theorem rho_continuousOn {g : ℕ} (hg : 2 ≤ g) :
    ContinuousOn (rho g) (Set.Ici 0) :=
  (rho_continuous hg).continuousOn

theorem rho_at_threshold (g : ℕ) : rho g ((g - 1 : ℝ) / 3) = g - 1 := by
  rw [rho_eq_three_mul (by linarith : 3 * ((g - 1 : ℝ) / 3) ≤ g - 1)]
  ring

theorem rho_zero {g : ℕ} (hg : 2 ≤ g) : rho g 0 = 0 := by
  have hg' := genus_real_ge_two hg
  rw [rho_eq_three_mul (by linarith : (3 : ℝ) * 0 ≤ g - 1)]
  ring

theorem rho_at_genus_sub_one {g : ℕ} (hg : 2 ≤ g) :
    rho g (g - 1) = (5 / 3 : ℝ) * (g - 1) := by
  have hg' := genus_real_ge_two hg
  have hs : ¬3 * (g - 1 : ℝ) ≤ g - 1 := by linarith
  have hn : (g - 1 : ℝ) ≠ 0 := by linarith
  rw [rho, ite_eq_right hs]
  field_simp
  ring

theorem rho_at_genus_sub_one_strict {g : ℕ} (hg : 2 ≤ g) :
    rho g (g - 1) < 2 * g - 2 ∧
      min (2 * g - 2 : ℝ) (3 * (g - 1)) = 2 * g - 2 := by
  have hg' := genus_real_ge_two hg
  rw [rho_at_genus_sub_one hg]
  constructor
  · linarith
  · exact min_eq_left (by linarith)

private theorem rho_eq_right {g : ℕ} (hg : 2 ≤ g) {s : ℝ}
    (hs : (g - 1 : ℝ) ≤ 3 * s) :
    rho g s = 2 * g - 2 - (g - 1 : ℝ) ^ 2 / (3 * s) := by
  have hg' := genus_real_ge_two hg
  have hd : (3 * s) ≠ 0 := by linarith
  unfold rho
  split_ifs with h
  · have he : 3 * s = g - 1 := le_antisymm h hs
    have hn : (g - 1 : ℝ) ≠ 0 := by linarith
    rw [he]
    field_simp
    ring
  · rfl

private theorem rho_right_hasDerivAt (g : ℕ) {s : ℝ} (hs : 3 * s ≠ 0) :
    HasDerivAt (fun u : ℝ => 2 * g - 2 - (g - 1 : ℝ) ^ 2 / (3 * u))
      (3 * (g - 1 : ℝ) ^ 2 / (3 * s) ^ 2) s := by
  convert (((hasDerivAt_const s ((g - 1 : ℝ) ^ 2)).div
    ((hasDerivAt_id s).const_mul 3) hs).const_sub (2 * g - 2 : ℝ)) using 1
  · ext u
    simp
  · simp only [id_eq]
    ring

theorem rho_hasDerivAt {g : ℕ} (hg : 2 ≤ g) (s : ℝ) :
    HasDerivAt (rho g)
      (3 * (g - 1 : ℝ) ^ 2 / (max (g - 1 : ℝ) (3 * s)) ^ 2) s := by
  have hg' := genus_real_ge_two hg
  have hn : (g - 1 : ℝ) ≠ 0 := by linarith
  have hl : HasDerivAt (fun u : ℝ => 3 * u) 3 s := by
    simpa using (hasDerivAt_id s).const_mul 3
  rcases lt_trichotomy (3 * s) (g - 1 : ℝ) with hs | hs | hs
  · have he : 3 * (g - 1 : ℝ) ^ 2 / (max (g - 1 : ℝ) (3 * s)) ^ 2 = 3 := by
      rw [max_eq_left hs.le]
      field_simp
    rw [he]
    apply hl.congr_of_eventuallyEq
    have hh : ∀ᶠ u : ℝ in 𝓝 s, 3 * u < g - 1 :=
      (show Continuous (fun u : ℝ => 3 * u) by fun_prop).continuousAt.eventually_lt_const hs
    filter_upwards [hh] with u hu
    exact rho_eq_three_mul hu.le
  · have he : 3 * (g - 1 : ℝ) ^ 2 / (max (g - 1 : ℝ) (3 * s)) ^ 2 = 3 := by
      rw [hs, max_self]
      field_simp
    rw [he]
    have hleft : HasDerivWithinAt (rho g) 3 (Set.Iic s) s := by
      apply hl.hasDerivWithinAt.congr_of_mem
      · intro u hu
        apply rho_eq_three_mul
        change u ≤ s at hu
        linarith
      · simp
    have hr0 := rho_right_hasDerivAt g (show 3 * s ≠ 0 by rw [hs]; exact hn)
    have hr : HasDerivAt (fun u : ℝ => 2 * g - 2 - (g - 1 : ℝ) ^ 2 / (3 * u)) 3 s := by
      convert hr0 using 1
      rw [hs]
      field_simp
    have hright : HasDerivWithinAt (rho g) 3 (Set.Ici s) s := by
      apply hr.hasDerivWithinAt.congr_of_mem
      · intro u hu
        apply rho_eq_right hg
        change s ≤ u at hu
        linarith
      · simp
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [max_eq_right hs.le]
    apply (rho_right_hasDerivAt g (by linarith)).congr_of_eventuallyEq
    have hh : ∀ᶠ u : ℝ in 𝓝 s, g - 1 < 3 * u :=
      (show Continuous (fun u : ℝ => 3 * u) by fun_prop).continuousAt.eventually_const_lt hs
    filter_upwards [hh] with u hu
    exact rho_eq_right hg hu.le

theorem rho_deriv {g : ℕ} (hg : 2 ≤ g) (s : ℝ) :
    deriv (rho g) s = 3 * (g - 1 : ℝ) ^ 2 / (max (g - 1 : ℝ) (3 * s)) ^ 2 :=
  (rho_hasDerivAt hg s).deriv

theorem rho_C1 {g : ℕ} (hg : 2 ≤ g) : ContDiff ℝ 1 (rho g) := by
  apply contDiff_one_iff_deriv.2
  constructor
  · intro s
    exact (rho_hasDerivAt hg s).differentiableAt
  · have he : deriv (rho g) = fun s : ℝ =>
        3 * (g - 1 : ℝ) ^ 2 / (max (g - 1 : ℝ) (3 * s)) ^ 2 := funext (rho_deriv hg)
    rw [he]
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro s
      have hg' := genus_real_ge_two hg
      apply pow_ne_zero
      exact ne_of_gt (lt_of_lt_of_le (by linarith) (le_max_left _ _))

theorem rho_concave {g : ℕ} (hg : 2 ≤ g) : ConcaveOn ℝ (Set.Ici 0) (rho g) := by
  have hg' := genus_real_ge_two hg
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (rho_continuous hg).continuousOn
  · intro s hs
    exact (rho_hasDerivAt hg s).differentiableAt.differentiableWithinAt
  · intro s hs t ht hst
    rw [rho_deriv hg, rho_deriv hg]
    have hsp : 0 < max (g - 1 : ℝ) (3 * s) :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hst' : max (g - 1 : ℝ) (3 * s) ≤ max (g - 1 : ℝ) (3 * t) :=
      max_le_max_left _ (by linarith)
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hsp)
    nlinarith

private theorem tau_set_nonnegative {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hg : 2 ≤ C.genus) :
    ∀ r ∈ insert (2 * C.genus - 2 : ℝ)
      {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l)))
        (i : C.X ⟶ 𝒳), IsModel C f i ∧
        r = rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))},
      0 ≤ r := by
  intro r hr
  rcases hr with rfl | ⟨𝒳, f, i, hf, rfl⟩
  · have := genus_real_ge_two hg
    linarith
  · apply rho_nonneg hg
    apply finsum_nonneg
    intro q
    positivity

theorem tau_nonneg {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hg : 2 ≤ C.genus) : 0 ≤ tau C l := by
  unfold tau
  apply le_csInf
  · exact Set.insert_nonempty _ _
  · exact tau_set_nonnegative C l hg

theorem tau_le_two_mul_sub_two {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hg : 2 ≤ C.genus) : tau C l ≤ 2 * C.genus - 2 := by
  unfold tau
  apply csInf_le
  · exact ⟨0, tau_set_nonnegative C l hg⟩
  · exact Set.mem_insert _ _

theorem tau_le_model {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hg : 2 ≤ C.genus) {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳) (hf : IsModel C f i) :
    tau C l ≤ rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ)) := by
  unfold tau
  apply csInf_le
  · exact ⟨0, tau_set_nonnegative C l hg⟩
  · exact Set.mem_insert_of_mem _ ⟨𝒳, f, i, hf, rfl⟩

end W9Audit

end RhoTauPart

section NodeNuPart

open CategoryTheory AlgebraicGeometry Module NumberField
open BogomolovMiyaokaYau.Arithmetic
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped ENNReal NNReal TensorProduct
namespace W9Audit

theorem nodeRing_xy {A : Type} [CommRing A] (b : A) :
    (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)) : NodeRing b) *
      Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)) =
      Ideal.Quotient.mk _ (MvPolynomial.C b) := by
  apply sub_eq_zero.mp
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem not_isNode_one {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (y : X) : ¬ IsNode f y (1 : A) := by
  rintro ⟨Y, u, v, z, hu, hv, hc, hy, hxy⟩
  have hmem := (v z).asIdeal.mul_mem_right
    (Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))) (hxy 0)
  rw [nodeRing_xy] at hmem
  have heq : (Ideal.Quotient.mk _ (MvPolynomial.C (1 : A)) : NodeRing (1 : A)) = 1 := by
    exact map_one ((Ideal.Quotient.mk
      (Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (1 : A)})).comp
        (MvPolynomial.C : A →+* MvPolynomial (Fin 2) A))
  rw [heq] at hmem
  have hone : (1 : NodeRing (1 : A)) ∈ (v z).asIdeal := hmem
  exact (v z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

theorem isThick_pos {A : Type} [CommRing A] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of A)} {P : Ideal A} {y : X} {m : ℕ}
    (hm : IsThick f P y m) : 0 < m := by
  by_contra hn
  have hm0 : m = 0 := by omega
  rcases hm with ⟨π, hπ, hπ2, hnode⟩
  rw [hm0, pow_zero] at hnode
  exact not_isNode_one f y hnode

theorem node_thickness_pos {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (P : Ideal A) [P.IsPrime] (q : Node f P) :
    1 ≤ q.1.2 := isThick_pos q.2.2

theorem node_reciprocal_le_one {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (P : Ideal A) [P.IsPrime] (q : Node f P) :
    (1 / q.1.2 : ℝ) ≤ 1 := by
  have h : (1 : ℝ) ≤ q.1.2 := by exact_mod_cast node_thickness_pos f P q
  exact (div_le_one (by linarith : (0 : ℝ) < q.1.2)).2 h

theorem node_reciprocal_sum_le_card {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (P : Ideal A) [P.IsPrime] [Finite (Node f P)] :
    (∑ᶠ q : Node f P, (1 / q.1.2 : ℝ)) ≤ Nat.card (Node f P) := by
  let := Fintype.ofFinite (Node f P)
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  calc
    ∑ q : Node f P, (1 / q.1.2 : ℝ) ≤ ∑ _q : Node f P, (1 : ℝ) :=
      Finset.sum_le_sum fun q _ => node_reciprocal_le_one f P q
    _ = Fintype.card (Node f P) := by simp

section Nu
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
  (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

theorem nu_attained_of_ne_top (hn : nu C l ≠ ⊤) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of (Local l))) (i : C.X ⟶ X),
      IsModel C f i ∧ ENat.card (Node f (IsLocalRing.maximalIdeal _)) = nu C l := by
  have he : nu C l = ((nu C l).toNat : ℕ∞) := (ENat.natCast_toNat hn).symm
  unfold nu at he
  obtain ⟨X, hX⟩ := (ENat.iInf_eq_natCast_iff.mp he).1
  obtain ⟨f, hf⟩ := (ENat.iInf_eq_natCast_iff.mp hX).1
  obtain ⟨i, hi⟩ := (ENat.iInf_eq_natCast_iff.mp hf).1
  obtain ⟨hm, hcard⟩ := (ENat.iInf_eq_natCast_iff.mp hi).1
  exact ⟨X, f, i, hm, hcard.trans (ENat.natCast_toNat hn)⟩

theorem tau_le_three_mul_nu (hg : 2 ≤ C.genus) (hn : nu C l ≠ ⊤) :
    tau C l ≤ 3 * (nu C l).toNat := by
  obtain ⟨X, f, i, hm, hcard⟩ := nu_attained_of_ne_top C l hn
  have : Finite (Node f (IsLocalRing.maximalIdeal _)) :=
    ENat.card_lt_top.mp (lt_top_iff_ne_top.mpr (hcard ▸ hn))
  have hc : Nat.card (Node f (IsLocalRing.maximalIdeal _)) = (nu C l).toNat := by
    rw [ENat.card_eq_coe_natCard] at hcard
    simpa using congrArg ENat.toNat hcard
  calc
    tau C l ≤ rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ)) :=
      tau_le_model C l hg f i hm
    _ ≤ 3 * (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ)) :=
      rho_le_three_mul hg (finsum_nonneg fun _ => by positivity)
    _ ≤ 3 * (Nat.card (Node f (IsLocalRing.maximalIdeal _)) : ℝ) :=
      mul_le_mul_of_nonneg_left (node_reciprocal_sum_le_card f _) (by norm_num)
    _ = 3 * (nu C l).toNat := by rw [hc]

theorem tau_le_cap_nu (hg : 2 ≤ C.genus) :
    tau C l ≤ ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) := by
  have hgR : (2 : ℝ) ≤ C.genus := by exact_mod_cast hg
  have hc : ((2 * C.genus - 2 : ℕ) : ℝ) = 2 * (C.genus : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * C.genus)]
    push_cast
    rfl
  by_cases hn : nu C l = ⊤
  · have he : (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat =
        2 * C.genus - 2 := by
      rw [hn, show (3 : ℕ∞) * ⊤ = ⊤ by simp, min_eq_left le_top,
        ENat.toNat_natCast]
    rw [he, hc]
    exact tau_le_two_mul_sub_two C l hg
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hn
    have he : (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat =
        min (2 * C.genus - 2) (3 * k) := by
      rw [← hk]
      norm_cast
    rw [he, Nat.cast_min, hc, Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    apply le_min (tau_le_two_mul_sub_two C l hg)
    simpa [← hk] using tau_le_three_mul_nu C l hg hn

theorem cap_pos_of_nu_ne_zero (hg : 2 ≤ C.genus) (hn : nu C l ≠ 0) :
    1 ≤ (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat := by
  by_cases ht : nu C l = ⊤
  · rw [ht, show (3 : ℕ∞) * ⊤ = ⊤ by simp, min_eq_left le_top,
      ENat.toNat_natCast]
    omega
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ht
    have hkpos : 1 ≤ k := by
      by_contra h
      have : k = 0 := by omega
      apply hn
      rw [← hk, this]
      rfl
    have he : (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat =
        min (2 * C.genus - 2) (3 * k) := by
      rw [← hk]
      norm_cast
    rw [he]
    exact le_min (by omega) (by omega)

theorem tau_eq_zero_of_nu_eq_zero (hg : 2 ≤ C.genus) (hn : nu C l = 0) :
    tau C l = 0 := by
  apply le_antisymm
  · simpa [hn] using tau_le_cap_nu C l hg
  · exact tau_nonneg C l hg

theorem nu_eq_top_of_no_model
    (hn : ¬ ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of (Local l)))
      (i : C.X ⟶ X), IsModel C f i) : nu C l = ⊤ := by
  by_contra htop
  obtain ⟨X, f, i, hm, _⟩ := nu_attained_of_ne_top C l htop
  exact hn ⟨X, f, i, hm⟩

theorem tau_eq_cap_of_no_model
    (hn : ¬ ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of (Local l)))
      (i : C.X ⟶ X), IsModel C f i) : tau C l = 2 * C.genus - 2 := by
  unfold tau
  have he : {r : ℝ | ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of (Local l)))
      (i : C.X ⟶ X), IsModel C f i ∧
        r = rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨X, f, i, hm, _⟩
    exact hn ⟨X, f, i, hm⟩
  rw [he]
  simp

end Nu

theorem node_finite_of_NodeIdentities (hn : NodeIdentities)
    (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A]
    [Algebra A E] [IsFractionRing A E] (C : SmoothCurve E) (X : Scheme.{0})
    (f : X ⟶ Spec (.of A)) (i : C.X ⟶ X) (hm : IsModel C f i)
    (P : PrimeSpectrum A) : Finite (Node f P.asIdeal) := by
  have : Finite (Σ Q : PrimeSpectrum A, Node f Q.asIdeal) := (hn E A C X f i hm).2
  exact Finite.of_injective
    (fun q : Node f P.asIdeal => (⟨P, q⟩ : Σ Q : PrimeSpectrum A, Node f Q.asIdeal))
    (by
      intro q r h
      exact (sigma_mk_injective (i := P)
        (β := fun Q : PrimeSpectrum A => Node f Q.asIdeal)) h)


end W9Audit

end NodeNuPart

section DegreePart

namespace W9Audit

open CategoryTheory AlgebraicGeometry Module NumberField
open BogomolovMiyaokaYau.Arithmetic
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped NNReal

section Degree

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurve E}
  {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳}

theorem detDegree_scale_to_one
    (hd : DegreeIdentities) (hm : IsModel C f i) {m n : ℕ} (hmpos : 0 < m)
    {ξ ξ' : Fin n → GlobalSections C f i m}
    {s s' : Fin n → C.field} {t t' : C.field} {a : ℝ≥0}
    (hξ : IsFrame C f i m ξ s t) (hξ' : IsFrame C f i m ξ' s' t')
    (ha : 0 < a) :
    detDegree C 1 ξ' s' t' = detDegree C a ξ s t +
      (finrank ℚ E : ℝ) * ((n : ℝ) * (m : ℝ) / 2 * Real.log a) := by
  exact (hd E C 𝒳 f i m hm hmpos).2 n ξ s t a hξ ha |>.2.2.2.2 ξ' s' t' hξ'

theorem detDegree_frame_independent
    (hd : DegreeIdentities) (hm : IsModel C f i) {m n n' : ℕ} (hmpos : 0 < m)
    {ξ : Fin n → GlobalSections C f i m}
    {ξ' : Fin n' → GlobalSections C f i m}
    {s : Fin n → C.field} {s' : Fin n' → C.field}
    {t t' : C.field} {a : ℝ≥0}
    (hξ : IsFrame C f i m ξ s t) (hξ' : IsFrame C f i m ξ' s' t')
    (ha : 0 < a) : detDegree C a ξ s t = detDegree C a ξ' s' t' := by
  have hn : n = n' := hξ.rank.symm.trans hξ'.rank
  subst n'
  have h1 := detDegree_scale_to_one hd hm hmpos hξ hξ' ha
  have h2 := detDegree_scale_to_one hd hm hmpos hξ' hξ' ha
  linarith

theorem kappa_frame_independent
    (hd : DegreeIdentities) (hm : IsModel C f i)
    {n₁ n₂ n₁' n₂' : ℕ}
    {ξ₁ : Fin n₁ → GlobalSections C f i 1}
    {ξ₂ : Fin n₂ → GlobalSections C f i 2}
    {ξ₁' : Fin n₁' → GlobalSections C f i 1}
    {ξ₂' : Fin n₂' → GlobalSections C f i 2}
    {s₁ : Fin n₁ → C.field} {s₂ : Fin n₂ → C.field}
    {s₁' : Fin n₁' → C.field} {s₂' : Fin n₂' → C.field}
    {t₁ t₂ t₁' t₂' : C.field} {a : ℝ≥0} (D : ℝ)
    (h₁ : IsFrame C f i 1 ξ₁ s₁ t₁) (h₂ : IsFrame C f i 2 ξ₂ s₂ t₂)
    (h₁' : IsFrame C f i 1 ξ₁' s₁' t₁') (h₂' : IsFrame C f i 2 ξ₂' s₂' t₂')
    (ha : 0 < a) :
    detDegree C a ξ₂ s₂ t₂ / D - detDegree C a ξ₁ s₁ t₁ / D =
      detDegree C a ξ₂' s₂' t₂' / D - detDegree C a ξ₁' s₁' t₁' / D := by
  rw [detDegree_frame_independent hd hm (by norm_num : 0 < (2 : ℕ)) h₂ h₂' ha,
    detDegree_frame_independent hd hm (by norm_num : 0 < (1 : ℕ)) h₁ h₁' ha]

theorem kappa_scale
    (hd : DegreeIdentities) (hm : IsModel C f i) {n₁ n₂ : ℕ}
    {ξ₁ : Fin n₁ → GlobalSections C f i 1}
    {ξ₂ : Fin n₂ → GlobalSections C f i 2}
    {s₁ : Fin n₁ → C.field} {s₂ : Fin n₂ → C.field}
    {t₁ t₂ : C.field} {a : ℝ≥0} (D : ℝ)
    (h₁ : IsFrame C f i 1 ξ₁ s₁ t₁) (h₂ : IsFrame C f i 2 ξ₂ s₂ t₂)
    (ha : 0 < a) :
    detDegree C a ξ₂ s₂ t₂ / D - detDegree C a ξ₁ s₁ t₁ / D =
      detDegree C 1 ξ₂ s₂ t₂ / D - detDegree C 1 ξ₁ s₁ t₁ / D -
        ((finrank ℚ E : ℝ) / D) * (((2 : ℝ) * n₂ - n₁) / 2 * Real.log a) := by
  have e₁ := detDegree_scale_to_one hd hm (by norm_num : 0 < (1 : ℕ)) h₁ h₁ ha
  have e₂ := detDegree_scale_to_one hd hm (by norm_num : 0 < (2 : ℕ)) h₂ h₂ ha
  rw [e₁, e₂]
  push_cast
  ring

theorem kappa_scale_genus
    (hd : DegreeIdentities) (hm : IsModel C f i) {n₁ n₂ g : ℕ}
    {ξ₁ : Fin n₁ → GlobalSections C f i 1}
    {ξ₂ : Fin n₂ → GlobalSections C f i 2}
    {s₁ : Fin n₁ → C.field} {s₂ : Fin n₂ → C.field}
    {t₁ t₂ : C.field} {a : ℝ≥0} (D : ℝ)
    (h₁ : IsFrame C f i 1 ξ₁ s₁ t₁) (h₂ : IsFrame C f i 2 ξ₂ s₂ t₂)
    (ha : 0 < a) (hg : 2 ≤ g) (hn₁ : n₁ = g) (hn₂ : n₂ = 3 * (g - 1)) :
    detDegree C a ξ₂ s₂ t₂ / D - detDegree C a ξ₁ s₁ t₁ / D =
      detDegree C 1 ξ₂ s₂ t₂ / D - detDegree C 1 ξ₁ s₁ t₁ / D -
        ((finrank ℚ E : ℝ) / D) * (((5 : ℝ) * g - 6) / 2 * Real.log a) := by
  rw [kappa_scale hd hm D h₁ h₂ ha]
  have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ g)
  have hc : (2 : ℝ) * n₂ - n₁ = 5 * g - 6 := by
    rw [hn₁, hn₂, Nat.cast_mul, hcast]
    push_cast
    ring
  rw [hc]

end Degree

section DegreeBaseChange

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {C : SmoothCurve F} {C' : SmoothCurve E}
  {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C'.X ⟶ 𝒳}

theorem kappa_scale_of_RankEq
    (hd : DegreeIdentities) (hr : RankEq) {p : C'.X ⟶ C.X}
    (hp : SmoothCurve.IsBaseChange p) (hm : IsModel C' f i) (hg : 2 ≤ C.genus)
    {n₁ n₂ : ℕ} {ξ₁ : Fin n₁ → GlobalSections C' f i 1}
    {ξ₂ : Fin n₂ → GlobalSections C' f i 2}
    {s₁ : Fin n₁ → C'.field} {s₂ : Fin n₂ → C'.field}
    {t₁ t₂ : C'.field} {a : ℝ≥0}
    (h₁ : IsFrame C' f i 1 ξ₁ s₁ t₁) (h₂ : IsFrame C' f i 2 ξ₂ s₂ t₂)
    (ha : 0 < a) :
    detDegree C' a ξ₂ s₂ t₂ / (finrank F E : ℝ) -
        detDegree C' a ξ₁ s₁ t₁ / (finrank F E : ℝ) =
      detDegree C' 1 ξ₂ s₂ t₂ / (finrank F E : ℝ) -
        detDegree C' 1 ξ₁ s₁ t₁ / (finrank F E : ℝ) -
          (finrank ℚ F : ℝ) * (((5 : ℝ) * C.genus - 6) / 2 * Real.log a) := by
  have ranks := hr F E C C' p 𝒳 f i hp hm hg
  have hn₁ : n₁ = C.genus := h₁.rank.symm.trans ranks.1
  have hn₂ : n₂ = 3 * (C.genus - 1) := by
    simpa using h₂.rank.symm.trans (ranks.2 2 (by norm_num))
  have scale := kappa_scale_genus hd hm (finrank F E : ℝ) h₁ h₂ ha hg hn₁ hn₂
  have hdim : (finrank ℚ E : ℝ) = (finrank ℚ F : ℝ) * (finrank F E : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have hne : (finrank F E : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Module.finrank_pos (R := F) (M := E)))
  rw [hdim, mul_div_cancel_right₀ _ hne] at scale
  exact scale

end DegreeBaseChange


end W9Audit

end DegreePart

section DominancePart

namespace W9Audit

open BogomolovMiyaokaYau.Arithmetic
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve
open scoped ENNReal NNReal Topology

theorem tau_delta_coefficient_le {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F)) (hg : 2 ≤ C.genus) :
    (2 * C.genus + 1 : ℝ) / (C.genus - 1) * tau C l ≤ 4 * C.genus + 2 := by
  have hg' : (2 : ℝ) ≤ C.genus := by exact_mod_cast hg
  have hn : (C.genus - 1 : ℝ) ≠ 0 := by linarith
  have hc : 0 ≤ (2 * C.genus + 1 : ℝ) / (C.genus - 1) :=
    div_nonneg (by positivity) (by linarith)
  calc
    _ ≤ (2 * C.genus + 1 : ℝ) / (C.genus - 1) * (2 * C.genus - 2) :=
      mul_le_mul_of_nonneg_left (tau_le_two_mul_sub_two C l hg) hc
    _ = 4 * C.genus + 2 := by field_simp; ring

theorem log_absNorm_nonneg {F : Type} [Field F] [NumberField F]
    (l : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm l.asIdeal) := by
  apply Real.log_nonneg
  exact_mod_cast (le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm l))

theorem inequality_two_of_four {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) (hg : 2 ≤ C.genus) (ε A δ Δ : ℝ)
    (N : HeightOneSpectrum (𝓞 F) → ℝ) (hN : ∀ l, 0 ≤ N l)
    (hb : {l | nu C l ≠ 0}.Finite)
    (h4 : δ ≤ (4 * C.genus + 2 + ε) * Δ +
      ∑ᶠ (l) (_ : nu C l ≠ 0),
        ((2 * C.genus + 1) / (C.genus - 1) * tau C l + ε) * N l + A) :
    δ ≤ (4 * C.genus + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A := by
  classical
  have hbad (w : HeightOneSpectrum (𝓞 F) → ℝ) :
      (∑ᶠ (l) (_ : nu C l ≠ 0), w l) = ∑ l ∈ hb.toFinset, w l := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro l hl
    simp
  have hsum : (∑ᶠ (l) (_ : nu C l ≠ 0),
        ((2 * C.genus + 1) / (C.genus - 1) * tau C l + ε) * N l) ≤
      (4 * C.genus + 2 + ε) * ∑ᶠ (l) (_ : nu C l ≠ 0), N l := by
    rw [hbad, hbad, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    apply mul_le_mul_of_nonneg_right _ (hN l)
    have := tau_delta_coefficient_le C l hg
    linarith
  nlinarith

theorem negative_epsilon_pointwise_counterexample :
    (7 / 6 : ℝ) ≤ rho 2 1 + (-1 / 2) ∧
      ¬(7 / 6 : ℝ) ≤ (1 + (-1 / 2)) * min (2 : ℝ) (3 * 1) := by
  norm_num [rho]

theorem inequalities_12_of_34 {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) (hg : 2 ≤ C.genus) (ε A κ δ Δ : ℝ)
    (N : HeightOneSpectrum (𝓞 F) → ℝ) (hε : 0 ≤ ε) (hN : ∀ l, 0 ≤ N l)
    (hb : {l | nu C l ≠ 0}.Finite)
    (h3 : κ ≤ (2 * C.genus - 2 + ε) * Δ +
      ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A)
    (h4 : δ ≤ (4 * C.genus + 2 + ε) * Δ +
      ∑ᶠ (l) (_ : nu C l ≠ 0),
        ((2 * C.genus + 1) / (C.genus - 1) * tau C l + ε) * N l + A) :
    κ ≤ (2 * C.genus - 2 + ε) * Δ +
      (1 + ε) * ∑ᶠ l, (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧
    δ ≤ (4 * C.genus + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A := by
  classical
  let B := hb.toFinset
  have hbad (w : HeightOneSpectrum (𝓞 F) → ℝ) :
      (∑ᶠ (l) (_ : nu C l ≠ 0), w l) = ∑ l ∈ B, w l := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro l hl
    simp [B]
  have hcap : (∑ᶠ l, (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l) =
      ∑ l ∈ B, (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l := by
    apply finsum_eq_sum_of_support_subset
    intro l hl
    apply hb.mem_toFinset.mpr
    intro hzero
    apply hl
    simp [hzero]
  have hle3 : (∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l) ≤
      (1 + ε) * ∑ᶠ l, (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l := by
    rw [hbad, hcap, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hlbad : nu C l ≠ 0 := hb.mem_toFinset.mp hl
    have hp : (1 : ℝ) ≤ (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat := by
      exact_mod_cast cap_pos_of_nu_ne_zero C l hg hlbad
    have ht := tau_le_cap_nu C l hg
    calc
      (tau C l + ε) * N l ≤
        ((1 + ε) * (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat) * N l := by
          apply mul_le_mul_of_nonneg_right _ (hN l)
          nlinarith
      _ = (1 + ε) * ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l) := by ring
  have hle4 : (∑ᶠ (l) (_ : nu C l ≠ 0),
        ((2 * C.genus + 1) / (C.genus - 1) * tau C l + ε) * N l) ≤
      (4 * C.genus + 2 + ε) * ∑ᶠ (l) (_ : nu C l ≠ 0), N l := by
    rw [hbad, hbad, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    apply mul_le_mul_of_nonneg_right _ (hN l)
    have := tau_delta_coefficient_le C l hg
    linarith
  constructor
  · linarith
  · nlinarith

theorem boundsWith_iff_sharp {g d : ℕ} {ε A : ℝ} (hg : 2 ≤ g) (hε : 0 ≤ ε) :
    BoundsWith g d ε A ↔
    ForCurves (fun {F E} _ _ _ _ _ C C' _ f i =>
      finrank ℚ F ≤ d → C.genus = g → IsStable C' f i →
      ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1)
        (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
        (N : HeightOneSpectrum (𝓞 F) → ℝ),
        IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
        κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E →
        δ = nodeSum f / finrank F E → Δ = Real.log |(discr F : ℝ)| →
        (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
        {l | nu C l ≠ 0}.Finite ∧
        κ ≤ (2 * g - 2 + ε) * Δ +
          ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧
        δ ≤ (4 * g + 2 + ε) * Δ +
          ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A) := by
  constructor
  · intro h F E _ _ _ _ _ C C' p 𝒳 f i hbase hd hgen hstable
      n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hf₁ hf₂ hκ hδ hΔ hN
    have hh := h F E C C' p 𝒳 f i hbase hd hgen hstable n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂
      κ δ Δ N hf₁ hf₂ hκ hδ hΔ hN
    exact ⟨hh.1, hh.2.2.2⟩
  · intro h F E _ _ _ _ _ C C' p 𝒳 f i hbase hd hgen hstable
      n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hf₁ hf₂ hκ hδ hΔ hN
    have hh := h F E C C' p 𝒳 f i hbase hd hgen hstable n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂
      κ δ Δ N hf₁ hf₂ hκ hδ hΔ hN
    have hgC : 2 ≤ C.genus := by omega
    have hN0 : ∀ l, 0 ≤ N l := by
      intro l
      rw [hN l]
      exact log_absNorm_nonneg l
    have hlow := inequalities_12_of_34 C hgC ε A κ δ Δ N hε hN0 hh.1
      (by simpa only [hgen] using hh.2.1) (by simpa only [hgen] using hh.2.2)
    exact ⟨hh.1, by simpa only [hgen] using hlow.1,
      by simpa only [hgen] using hlow.2, hh.2.1, hh.2.2⟩

end W9Audit

end DominancePart

section CurvePart

namespace W9Audit
open Polynomial

/-- The sextic obtained by completing the square for 277.a.277.1. -/
def curveSextic : ℚ[X] := X^6 + 2*X^5 + 3*X^4 + 4*X^3 - X^2 - 2*X + 1
private def p5 : ℚ[X] := X^5 + C (5/3)*X^4 + 2*X^3 + 2*X^2 - C (1/3)*X - C (1/3)
private def p4 : ℚ[X] := X^4 + 3*X^3 - 3*X^2 - C (7/2)*X + C (5/2)
private def p3 : ℚ[X] := X^3 + C (1/6)*X^2 - C (5/6)*X + C (1/3)
private def p2 : ℚ[X] := X^2 + C (53/95)*X - C (56/95)
private def p1 : ℚ[X] := X - C (309/77)

private theorem resStep (k : ℕ) (f g r q : ℚ[X]) (c : ℚ)
    (he : f = C c * r + g*q) (hq : q.natDegree + (k+1) ≤ k+2)
    (hg : g.natDegree ≤ k+1) (hr : (C c*r).natDegree ≤ k) :
    resultant f g (k+2) (k+1) =
      (-1)^((k+1)*2) * g.coeff (k+1)^2 *
      (c^(k+1) * ((-1)^(k*(k+1)) * resultant g r (k+1) k)) := by
  rw [he, resultant_add_mul_left _ _ _ _ _ hq hg,
    resultant_add_left_deg _ _ _ _ _ hr, resultant_C_mul_left, resultant_comm r g]

private theorem res10 : resultant p1 1 1 0 = 1 := by simp
private theorem res21 : resultant p2 p1 2 1 = 105260/5929 := by
  have h := resStep 0 p2 p1 1 (X + C (33436/7315)) (105260/5929)
    (by dsimp [p2,p1]; apply Polynomial.funext; intro x; simp; ring)
    (by have : (X + C (33436/7315) : ℚ[X]).natDegree ≤ 1 := by compute_degree!
        omega) (by dsimp [p1]; compute_degree!) (by compute_degree!)
  norm_num [p1, res10] at h
  exact h
private theorem res32 : resultant p3 p2 3 2 = (-231/9025)^2 * (105260/5929) := by
  have h := resStep 1 p3 p2 p1 (X - C (223/570)) (-231/9025)
    (by dsimp [p3,p2,p1]; apply Polynomial.funext; intro x; simp; ring)
    (by have : (X - C (223/570) : ℚ[X]).natDegree ≤ 1 := by compute_degree!
        omega) (by dsimp [p2]; compute_degree!) (by dsimp [p1]; compute_degree!)
  norm_num [p2, res21] at h ⊢
  exact h
private theorem res43 : resultant p4 p3 4 3 = (-95/36)^3 * ((-231/9025)^2 * (105260/5929)) := by
  have h := resStep 2 p4 p3 p2 (X + C (17/6)) (-95/36)
    (by dsimp [p4,p3,p2]; apply Polynomial.funext; intro x; simp; ring)
    (by have : (X + C (17/6) : ℚ[X]).natDegree ≤ 1 := by compute_degree!
        omega) (by dsimp [p3]; compute_degree!) (by dsimp [p2]; compute_degree!)
  norm_num [p3, res32] at h ⊢
  exact h
private theorem res54 : resultant p5 p4 5 4 = 9^4 * ((-95/36)^3 * ((-231/9025)^2 * (105260/5929))) := by
  have h := resStep 3 p5 p4 p3 (X - C (4/3)) 9
    (by dsimp [p5,p4,p3]; apply Polynomial.funext; intro x; simp; ring)
    (by have : (X - C (4/3) : ℚ[X]).natDegree ≤ 1 := by compute_degree!
        omega) (by dsimp [p4]; compute_degree!) (by dsimp [p3]; compute_degree!)
  norm_num [p4, res43] at h ⊢
  exact h
private theorem res65 : resultant curveSextic p5 6 5 = -1134592 / 46656 := by
  have h := resStep 4 curveSextic p5 p4 (X + C (1/3)) (4/9)
    (by dsimp [curveSextic,p5,p4]; apply Polynomial.funext; intro x; simp; ring)
    (by have : (X + C (1/3) : ℚ[X]).natDegree ≤ 1 := by compute_degree!
        omega) (by dsimp [p5]; compute_degree!) (by dsimp [p4]; compute_degree!)
  norm_num [p5, res54] at h ⊢
  exact h

theorem curve_discriminant : curveSextic.discr = 1134592 := by
  have hd : curveSextic.derivative = C 6 * p5 := by
    apply Polynomial.funext; intro x
    simp [curveSextic, p5, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  have hn : curveSextic.natDegree = 6 := by dsimp [curveSextic]; compute_degree!
  have hm : curveSextic.Monic := by dsimp [curveSextic]; monicity!
  have h := resultant_deriv (f := curveSextic) (by rw [← natDegree_pos_iff_degree_pos, hn]; norm_num)
  rw [hn, hd, hm.leadingCoeff, resultant_C_mul_right] at h
  norm_num [res65] at h
  linarith

theorem curve_discriminant_factorization : (1134592 : ℤ) = 2^12 * 277 := by norm_num

theorem curve_bad_prime : Nat.Prime 277 := by norm_num

/-- Affine equation and its two formal partial derivatives. -/
def curveF {R : Type*} [CommRing R] (x y : R) : R :=
  y^2 + (x^3+x^2+x+1)*y + x^2+x
def curveFx {R : Type*} [CommRing R] (x y : R) : R :=
  (3*x^2+2*x+1)*y + 2*x+1
def curveFy {R : Type*} [CommRing R] (x y : R) : R :=
  2*y+x^3+x^2+x+1
def curveD {R : Type*} [CommRing R] (x : R) : R :=
  x^6+2*x^5+3*x^4+4*x^3-x^2-2*x+1
def curveDp {R : Type*} [CommRing R] (x : R) : R :=
  6*x^5+10*x^4+12*x^3+12*x^2-2*x-2

theorem curve_complete_square {R : Type*} [CommRing R] (x y : R) :
    curveFy x y ^ 2 - 4*curveF x y = curveD x := by
  dsimp [curveFy,curveF,curveD]; ring

theorem curve_derivative_relation {R : Type*} [CommRing R] (x y : R) :
    2*(3*x^2+2*x+1)*curveFy x y - 4*curveFx x y = curveDp x := by
  dsimp [curveFy,curveFx,curveDp]; ring

theorem curve_mod277_factor {R : Type*} [CommRing R] [CharP R 277] (x : R) :
    curveD x = (x-22)^2*(x+1)*(x+123)*(x^2-78*x+12) := by
  have : CharP R 277 := inferInstance
  dsimp [curveD]; ring_nf; reduce_mod_char!; ring_nf; reduce_mod_char!

theorem curve_mod277_bezout {R : Type*} [CommRing R] [CharP R 277] (x : R) :
    (133*x^3+129*x^2+7*x-90)*curveD x +
      (24*x^4+125*x^3-90*x^2+127*x-34)*curveDp x = x-22 := by
  have : CharP R 277 := inferInstance
  dsimp [curveD,curveDp]; ring_nf; reduce_mod_char!

theorem curve_node_location {K : Type*} [Field K] [CharP K 277] (x y : K) :
    (curveF x y = 0 ∧ curveFx x y = 0 ∧ curveFy x y = 0) ↔
      (x = 22 ∧ y = 101) := by
  have : CharP K 277 := inferInstance
  constructor
  · rintro ⟨hF,hx,hy⟩
    have hD : curveD x = 0 := by
      have := curve_complete_square x y
      simp only [hF,hy,zero_pow (by norm_num : 2≠0),mul_zero,sub_zero] at this
      exact this.symm
    have hDp : curveDp x = 0 := by
      have := curve_derivative_relation x y
      simp only [hy,hx,mul_zero,sub_zero] at this
      exact this.symm
    have hxx : x=22 := by
      have := curve_mod277_bezout x
      simp only [hD,hDp,mul_zero,add_zero] at this
      exact sub_eq_zero.mp this.symm
    refine ⟨hxx, ?_⟩
    subst x
    norm_num [curveFy] at hy
    linear_combination (norm := skip) (139 : K) * hy
    ring_nf
    reduce_mod_char!
  · rintro ⟨rfl,rfl⟩; norm_num [curveF,curveFx,curveFy]; reduce_mod_char!; simp

theorem curve_node_translation (x y : ℤ) :
    curveF (x+22) (y+101) =
    x^3*y+101*x^3+67*x^2*y+6768*x^2+1497*x*y+151242*x+
      y^2+11357*y+1137362 := by dsimp [curveF]; ring

theorem curve_node_thickness_control :
    (277 : ℤ) ∣ 1137362 ∧ ¬(277^2 : ℤ) ∣ 1137362 := by norm_num

theorem curve_node_tangent_nondegenerate :
    (1497^2-4*6768 : ZMod 277) = 153 ∧ (153 : ZMod 277) ≠ 0 := by decide

theorem curve_char2_gradient {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    curveFx x y ^ 2 + (x+1)*y^2*curveFy x y = 1 := by
  have : CharP R 2 := inferInstance
  dsimp [curveFx,curveFy]; ring_nf; reduce_mod_char!

theorem curve_char2_no_singular {K : Type*} [Field K] [CharP K 2] (x y : K) :
    ¬(curveFx x y = 0 ∧ curveFy x y = 0) := by
  rintro ⟨hx,hy⟩
  have := curve_char2_gradient x y
  norm_num [hx,hy] at this

theorem curve_infinity_gradient {R : Type*} [CommRing R] (v : R) :
    (2*v+1)^2 - 4*(v^2+v) = 1 := by ring

theorem curve_discriminant_negative_control :
    (1134592 : ℚ) / 2^12 ≠ 169 ∧ (1134592 : ℚ) / 2^12 = 277 := by norm_num

def curveG {R : Type*} [CommRing R] (x : R) : R :=
  (x+1)*(x+123)*(x^2-78*x+12)
def curveGp {R : Type*} [CommRing R] (x : R) : R :=
  (x+123)*(x^2-78*x+12)+(x+1)*(x^2-78*x+12)+(x+1)*(x+123)*(2*x-78)

theorem curve_quartic_squarefree_certificate {R : Type*} [CommRing R] [CharP R 277] (x : R) :
    (-75*x^2-129*x+15)*curveG x + (88*x^3-133*x^2-68*x-61)*curveGp x = 1 := by
  have : CharP R 277 := inferInstance
  dsimp [curveG,curveGp]
  ring_nf
  reduce_mod_char!

theorem curve_node_not_quartic_root : curveG (22 : ZMod 277) = 153 := by
  norm_num [curveG]
  reduce_mod_char

theorem curve_nonsplit_control : (153 : ZMod 277)^138 = -1 := by reduce_mod_char

end W9Audit

namespace W9Audit
open Polynomial

/-- Coefficients in ascending X-degree of the literal completed-square sextic. -/
def sexticCoeffs (i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then -2 else if i = 2 then -1 else
  if i = 3 then 4 else if i = 4 then 3 else if i = 5 then 2 else if i = 6 then 1 else 0

/-- Normalized binary transvectant, represented by its coefficient of X^l Z^(m+n-2k-l). -/
def transvectantCoeff (m n k : ℕ) (f g : ℕ → ℚ) (l : ℕ) : ℚ :=
  ((m-k).factorial * (n-k).factorial : ℚ) / (m.factorial * n.factorial) *
  ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (n+1),
    if a+b = l+k then f a*g b *
      ∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j * (k.choose j : ℚ) *
        a.descFactorial (k-j) * (m-a).descFactorial j * b.descFactorial j * (n-b).descFactorial (k-j)
    else 0

theorem curve_sextic_coefficients (i : ℕ) : curveSextic.coeff i = sexticCoeffs i := by
  simp only [curveSextic, sexticCoeffs, coeff_add, coeff_sub]
  by_cases hi : i < 7
  · interval_cases i <;> norm_num [coeff_one, coeff_X]
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have h4 : i ≠ 4 := by omega
    have h5 : i ≠ 5 := by omega
    have h6 : i ≠ 6 := by omega
    simp [coeff_one, coeff_X, h0,h1,h2,h3,h4,h5,h6, Ne.symm h1]

def covI (i : ℕ) : ℚ :=
  if i = 0 then 24/25 else if i = 1 then 152/75 else if i = 2 then 72/25 else if i = 3 then -56/75 else if i = 4 then -32/75 else 0

def covDelta (i : ℕ) : ℚ :=
  if i = 0 then 2296/5625 else if i = 1 then -1056/625 else if i = 2 then -14512/5625 else if i = 3 then -2848/5625 else if i = 4 then -2696/5625 else 0

def covY1 (i : ℕ) : ℚ :=
  if i = 0 then -1216/1125 else if i = 1 then 1312/1125 else if i = 2 then 1168/1125 else 0

def covY2 (i : ℕ) : ℚ :=
  if i = 0 then -9536/84375 else if i = 1 then 28352/84375 else if i = 2 then 99328/84375 else 0

def covY3 (i : ℕ) : ℚ :=
  if i = 0 then 5730944/6328125 else if i = 1 then 1924864/2109375 else if i = 2 then 4277888/6328125 else 0

theorem curve_covariant_i (l : Fin 5) :
    transvectantCoeff 6 6 4 sexticCoeffs sexticCoeffs l = covI l := by
  fin_cases l <;> norm_num [transvectantCoeff, sexticCoeffs, sexticCoeffs, covI,
    Finset.sum_range_succ, Nat.factorial, Nat.descFactorial, Nat.choose]

theorem curve_covariant_delta (l : Fin 5) :
    transvectantCoeff 4 4 2 covI covI l = covDelta l := by
  fin_cases l <;> norm_num [transvectantCoeff, covI, covI, covDelta,
    Finset.sum_range_succ, Nat.factorial, Nat.descFactorial, Nat.choose]

theorem curve_covariant_y1 (l : Fin 3) :
    transvectantCoeff 6 4 4 sexticCoeffs covI l = covY1 l := by
  fin_cases l <;> norm_num [transvectantCoeff, sexticCoeffs, covI, covY1,
    Finset.sum_range_succ, Nat.factorial, Nat.descFactorial, Nat.choose]

theorem curve_covariant_y2 (l : Fin 3) :
    transvectantCoeff 4 2 2 covI covY1 l = covY2 l := by
  fin_cases l <;> norm_num [transvectantCoeff, covI, covY1, covY2,
    Finset.sum_range_succ, Nat.factorial, Nat.descFactorial, Nat.choose]

theorem curve_covariant_y3 (l : Fin 3) :
    transvectantCoeff 4 2 2 covI covY2 l = covY3 l := by
  fin_cases l <;> norm_num [transvectantCoeff, covI, covY2, covY3,
    Finset.sum_range_succ, Nat.factorial, Nat.descFactorial, Nat.choose]

def clebschA : ℚ := transvectantCoeff 6 6 6 sexticCoeffs sexticCoeffs 0
def clebschB : ℚ := transvectantCoeff 4 4 4 covI covI 0
def clebschC : ℚ := transvectantCoeff 4 4 4 covI covDelta 0
def clebschD : ℚ := transvectantCoeff 2 2 2 covY3 covY1 0

theorem curve_clebsch_values :
    clebschA = 32/15 ∧ clebschB = 7424/5625 ∧
    clebschC = -271616/140625 ∧ clebschD = -765433856/2373046875 := by
  norm_num [clebschA,clebschB,clebschC,clebschD,transvectantCoeff,
    sexticCoeffs,covI,covDelta,covY3,covY1,
    Finset.sum_range_succ, Nat.factorial, Nat.descFactorial, Nat.choose]

/-- Igusa-Clebsch convention applied to the literal sextic, without projective renormalization. -/
def curveIgusaClebsch : ℚ × ℚ × ℚ × ℚ :=
  (-120*clebschA,
    -720*clebschA^2+6750*clebschB,
    8640*clebschA^3-108000*clebschA*clebschB+202500*clebschC,
    -62208*clebschA^5+972000*clebschA^3*clebschB+1620000*clebschA^2*clebschC
      -3037500*clebschA*clebschB^2-6075000*clebschB*clebschC-4556250*clebschD)

theorem curve_igusa_clebsch_values :
    curveIgusaClebsch = (-256,5632,-611328,1134592) := by
  rcases curve_clebsch_values with ⟨hA,hB,hC,hD⟩
  norm_num [curveIgusaClebsch,hA,hB,hC,hD]

theorem curve_I10_is_discriminant : curveIgusaClebsch.2.2.2 = curveSextic.discr := by
  rw [curve_igusa_clebsch_values, curve_discriminant]

theorem curve_weighted_normalization :
    ((-256 : ℚ)*(-1/4), (5632 : ℚ)*(-1/4)^2,
      (-611328 : ℚ)*(-1/4)^3, (1134592 : ℚ)*(-1/4)^5) =
      (64,352,9552,-1108) := by norm_num

end W9Audit

end CurvePart

section WitnessBoundsPart

namespace W9Audit
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

theorem curve_model_discriminant : curveSextic.discr / 2^12 = 277 := by
  rw [curve_discriminant]
  norm_num

theorem curve_model_discriminant_prime_divisors (p : ℕ) (hp : Nat.Prime p) :
    p ∣ 277 ↔ p = 277 := by
  exact (Nat.dvd_prime curve_bad_prime).trans (by simp [hp.ne_one])

theorem curve_rho_value : rho 2 1 = (5 / 3 : ℝ) := by norm_num [rho]

theorem curve_kappa_log_majorant : (99 : ℝ) * Real.log 10 < 1000 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  linarith

/-- The scalar specialization at F=E=Q, g=2, epsilon=1, and A=1000.
The hypothesis is discharged classically in the accompanying analytic audit;
this theorem does not construct a scheme or identify its determinant metric. -/
theorem curve_four_inequalities_from_upper (κ : ℝ) (hκ : κ ≤ 1000) :
    κ ≤ 4 * Real.log 277 + 1000 ∧
    Real.log 277 ≤ 11 * Real.log 277 + 1000 ∧
    κ ≤ (rho 2 1 + 1) * Real.log 277 + 1000 ∧
    Real.log 277 ≤ (5 * rho 2 1 + 1) * Real.log 277 + 1000 := by
  have hL : 0 ≤ Real.log 277 := Real.log_nonneg (by norm_num)
  rw [curve_rho_value]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

end W9Audit

end WitnessBoundsPart

#print axioms W9Audit.rho_nonneg
#print axioms W9Audit.rho_le_three_mul
#print axioms W9Audit.rho_le_two_mul_sub_two
#print axioms W9Audit.rho_le_min
#print axioms W9Audit.rho_eq_three_mul
#print axioms W9Audit.rho_strict_gap
#print axioms W9Audit.rho_mono
#print axioms W9Audit.rho_min_max_formula
#print axioms W9Audit.rho_continuous
#print axioms W9Audit.rho_continuousAt_threshold
#print axioms W9Audit.rho_continuousOn
#print axioms W9Audit.rho_at_threshold
#print axioms W9Audit.rho_zero
#print axioms W9Audit.rho_at_genus_sub_one
#print axioms W9Audit.rho_at_genus_sub_one_strict
#print axioms W9Audit.rho_hasDerivAt
#print axioms W9Audit.rho_deriv
#print axioms W9Audit.rho_C1
#print axioms W9Audit.rho_concave
#print axioms W9Audit.tau_nonneg
#print axioms W9Audit.tau_le_two_mul_sub_two
#print axioms W9Audit.tau_le_model
#print axioms W9Audit.nodeRing_xy
#print axioms W9Audit.not_isNode_one
#print axioms W9Audit.isThick_pos
#print axioms W9Audit.node_thickness_pos
#print axioms W9Audit.node_reciprocal_le_one
#print axioms W9Audit.node_reciprocal_sum_le_card
#print axioms W9Audit.nu_attained_of_ne_top
#print axioms W9Audit.tau_le_three_mul_nu
#print axioms W9Audit.tau_le_cap_nu
#print axioms W9Audit.cap_pos_of_nu_ne_zero
#print axioms W9Audit.tau_eq_zero_of_nu_eq_zero
#print axioms W9Audit.nu_eq_top_of_no_model
#print axioms W9Audit.tau_eq_cap_of_no_model
#print axioms W9Audit.node_finite_of_NodeIdentities
#print axioms W9Audit.detDegree_scale_to_one
#print axioms W9Audit.detDegree_frame_independent
#print axioms W9Audit.kappa_frame_independent
#print axioms W9Audit.kappa_scale
#print axioms W9Audit.kappa_scale_genus
#print axioms W9Audit.kappa_scale_of_RankEq
#print axioms W9Audit.tau_delta_coefficient_le
#print axioms W9Audit.log_absNorm_nonneg
#print axioms W9Audit.inequality_two_of_four
#print axioms W9Audit.negative_epsilon_pointwise_counterexample
#print axioms W9Audit.inequalities_12_of_34
#print axioms W9Audit.boundsWith_iff_sharp
#print axioms W9Audit.curve_discriminant
#print axioms W9Audit.curve_discriminant_factorization
#print axioms W9Audit.curve_bad_prime
#print axioms W9Audit.curve_complete_square
#print axioms W9Audit.curve_derivative_relation
#print axioms W9Audit.curve_mod277_factor
#print axioms W9Audit.curve_mod277_bezout
#print axioms W9Audit.curve_node_location
#print axioms W9Audit.curve_node_translation
#print axioms W9Audit.curve_node_thickness_control
#print axioms W9Audit.curve_node_tangent_nondegenerate
#print axioms W9Audit.curve_char2_gradient
#print axioms W9Audit.curve_char2_no_singular
#print axioms W9Audit.curve_infinity_gradient
#print axioms W9Audit.curve_discriminant_negative_control
#print axioms W9Audit.curve_quartic_squarefree_certificate
#print axioms W9Audit.curve_node_not_quartic_root
#print axioms W9Audit.curve_nonsplit_control
#print axioms W9Audit.curve_sextic_coefficients
#print axioms W9Audit.curve_covariant_i
#print axioms W9Audit.curve_covariant_delta
#print axioms W9Audit.curve_covariant_y1
#print axioms W9Audit.curve_covariant_y2
#print axioms W9Audit.curve_covariant_y3
#print axioms W9Audit.curve_clebsch_values
#print axioms W9Audit.curve_igusa_clebsch_values
#print axioms W9Audit.curve_I10_is_discriminant
#print axioms W9Audit.curve_weighted_normalization
#print axioms W9Audit.curve_model_discriminant
#print axioms W9Audit.curve_model_discriminant_prime_divisors
#print axioms W9Audit.curve_rho_value
#print axioms W9Audit.curve_kappa_log_majorant
#print axioms W9Audit.curve_four_inequalities_from_upper
