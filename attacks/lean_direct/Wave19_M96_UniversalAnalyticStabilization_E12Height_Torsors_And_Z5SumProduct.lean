import Mathlib
import LangSilvermanConjecture
import UniformMordellCount
import ErdosSzemeredi
import ArtinHolomorphy
import Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode

/-! # Module 96
Finite-group character cones and critical-line order tests, tensor products of
the archive's top-form models, torsor shears, and integral localization and
sum–product bounds. The finite-place results state the cover and vertical
component hypotheses explicitly. The quartic argument uses the archive's
stalk-defined genus and the twofold sum and product sets. -/
noncomputable section
open scoped BigOperators Pointwise
namespace Wave19.M96

namespace Analytic
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Fintype G]
abbrev Cyclic (x : G) := Additive (Subgroup.zpowers x)
local instance (x : G) : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup
abbrev Frequency (x : G) := {θ : AddChar (Cyclic x) ℂ // θ ≠ 0}
def cyclicValue {x : G} (u : Cyclic x) : G := (Additive.toMul u).val

/-- Real Fourier coordinates of a reduced dual class function on each generated subgroup.
Only the nontrivial frequencies have a sign restriction. -/
structure CyclicDual (f : G → ℂ) where
  mean_zero : ∑ x, f x = 0
  constant : G → ℝ
  weight : (x : G) → Frequency x → ℝ
  nonneg : ∀ x θ, 0 ≤ weight x θ
  expansion : ∀ x (u : Cyclic x), f (cyclicValue u) =
    (constant x : ℂ) + ∑ θ : Frequency x, (weight x θ : ℂ) * θ.val u

namespace CyclicDual
variable {f : G → ℂ} (D : CyclicDual f)
include D

theorem identity_expansion (x : G) :
    f 1 = ((D.constant x + ∑ θ, D.weight x θ : ℝ) : ℂ) := by
  simpa [cyclicValue] using D.expansion x 0

theorem fourier_deficit (x : G) (u : Cyclic x) :
    (f 1).re - (f (cyclicValue u)).re =
      ∑ θ : Frequency x, D.weight x θ * (1 - (θ.val u).re) := by
  rw [D.expansion, D.identity_expansion x]
  simp [Complex.add_re, Complex.re_sum, Finset.sum_sub_distrib, mul_sub]

theorem deficit_nonnegative (x : G) : 0 ≤ (f 1).re - (f x).re := by
  let u : Cyclic x := Additive.ofMul ⟨x, Subgroup.mem_zpowers x⟩
  change 0 ≤ (f 1).re - (f (cyclicValue u)).re
  rw [D.fourier_deficit]
  exact sum_nonneg fun θ _ => mul_nonneg (D.nonneg _ _) (sub_nonneg.mpr
    ((Complex.re_le_norm _).trans (θ.val.norm_apply u).le))

theorem total_deficit : ∑ x : G, ((f 1).re - (f x).re) =
    (Fintype.card G : ℝ) * (f 1).re := by
  simp [Finset.sum_sub_distrib, ← Complex.re_sum, D.mean_zero]

theorem identity_nonnegative : 0 ≤ (f 1).re := by
  have h := (D.total_deficit ▸ (sum_nonneg (s := (univ : Finset G))
    fun x _ => D.deficit_nonnegative x))
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast Fintype.card_pos (α := G))

theorem cyclic_mass (x : G) :
    (Fintype.card (Cyclic x) : ℝ) * (∑ θ, D.weight x θ) ≤
      (Fintype.card G : ℝ) * (f 1).re := by
  let q := fun g : G => (f 1).re - (f g).re
  have inj : Function.Injective (@cyclicValue G _ x) := fun _ _ h => Subtype.ext h
  have ortho (θ : Frequency x) : ∑ u : Cyclic x, (θ.val u).re = 0 := by
    rw [← Complex.re_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr θ.property, Complex.zero_re]
  have hs : ∑ u : Cyclic x, q (cyclicValue u) =
      (Fintype.card (Cyclic x) : ℝ) * ∑ θ, D.weight x θ := by
    simp only [q, D.fourier_deficit]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro θ _
    rw [← mul_sum, sum_sub_distrib, ortho]
    simp [mul_comm]
  rw [← hs, ← D.total_deficit, ← sum_image inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => D.deficit_nonnegative g

theorem norm_bound {x : G} (hx : x ≠ 1) :
    ‖f x‖ ≤ (1 + Fintype.card G) * (f 1).re := by
  let u : Cyclic x := Additive.ofMul ⟨x, Subgroup.mem_zpowers x⟩
  have hc : 2 ≤ Fintype.card (Cyclic x) := Fintype.one_lt_card_iff.mpr
    ⟨u, 0, fun h => hx (congrArg cyclicValue h)⟩
  have hr : f 1 = ((f 1).re : ℂ) := by rw [D.identity_expansion x]; simp
  have hx' : f x = f 1 + ∑ θ : Frequency x, (D.weight x θ : ℂ) * (θ.val u - 1) := by
    change f (cyclicValue u) = _
    rw [D.expansion, D.identity_expansion x]
    simp [mul_sub, Finset.sum_sub_distrib]
  have term (θ : Frequency x) : ‖(D.weight x θ : ℂ) * (θ.val u - 1)‖ ≤ D.weight x θ * 2 := by
    rw [norm_mul, Complex.norm_of_nonneg (D.nonneg _ _)]
    apply mul_le_mul_of_nonneg_left _ (D.nonneg _ _)
    simpa [θ.val.norm_apply, ← one_add_one_eq_two] using norm_sub_le (θ.val u) 1
  have bound := D.cyclic_mass x
  have hmass : 0 ≤ ∑ θ, D.weight x θ := sum_nonneg fun θ _ => D.nonneg _ _
  have htwo : (2 : ℝ) ≤ Fintype.card (Cyclic x) := by exact_mod_cast hc
  calc
    ‖f x‖ ≤ ‖f 1‖ + ∑ θ : Frequency x, ‖(D.weight x θ : ℂ) * (θ.val u - 1)‖ := by
      rw [hx']; exact (norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le ..))
    _ ≤ (f 1).re + (∑ θ, D.weight x θ) * 2 := by
      conv_lhs => lhs; rw [hr, Complex.norm_of_nonneg D.identity_nonnegative]
      rw [sum_mul]; exact add_le_add le_rfl (sum_le_sum fun θ _ => term θ)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right htwo hmass]

theorem vanishes_of_identity_zero (h : f 1 = 0) : f = 0 := by
  funext x
  by_cases hx : x = 1
  · simpa [hx] using h
  · exact norm_le_zero_iff.mp (by simpa [h] using D.norm_bound hx)

end CyclicDual

theorem strict_interior_coordinates {ι : Type*} [Fintype ι] (χ : ι → G → ℂ)
    (hind : LinearIndependent ℝ χ) (w : ι → ℝ)
    (D : CyclicDual (∑ i, w i • χ i)) (h : (∑ i, w i • χ i) 1 = 0) :
    ∀ i, w i = 0 :=
  (Fintype.linearIndependent_iff.mp hind) w (D.vanishes_of_identity_zero h)

end Analytic

namespace Analytic
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Fintype G]
local instance cyclicComm (x : G) : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup

/-- Normalized cyclic restriction inner product. A character at minus v is its conjugate. -/
def coefficient (f : G → ℂ) (x : G) (θ : AddChar (Cyclic x) ℂ) : ℂ :=
  (∑ v : Cyclic x, f (cyclicValue v) * θ (-v)) / Fintype.card (Cyclic x)

theorem cyclic_inversion (f : G → ℂ) (x : G) (u : Cyclic x) :
    ∑ θ : AddChar (Cyclic x) ℂ, coefficient f x θ * θ u = f (cyclicValue u) := by
  have hc : (Fintype.card (Cyclic x) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (mul_left_inj' hc).mp
  rw [sum_mul]
  simp_rw [coefficient, mul_right_comm _ _ (Fintype.card (Cyclic x) : ℂ), div_mul_cancel₀ _ hc,
    sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero, mul_ite, mul_zero]
  simp

/-- The cyclic dual is recovered from the true Fourier coefficients. Real linear
combinations of ordinary characters have real degree at the identity. -/
def dualOfCoefficients (f : G → ℂ) (mean : ∑ g, f g = 0)
    (degree : (f 1).im = 0)
    (real : ∀ x (θ : Frequency x), (coefficient f x θ.val).im = 0)
    (nonneg : ∀ x (θ : Frequency x), 0 ≤ (coefficient f x θ.val).re) : CyclicDual f := by
  have split (x : G) (u : Cyclic x) :
      f (cyclicValue u) = coefficient f x 0 +
        ∑ θ : Frequency x, coefficient f x θ.val * θ.val u := by
    rw [← cyclic_inversion f x u]
    have h := Fintype.sum_subtype_add_sum_subtype (fun θ : AddChar (Cyclic x) ℂ => θ = 0)
      (fun θ => coefficient f x θ * θ u)
    have hz : ((default : {θ : AddChar (Cyclic x) ℂ // θ = 0}) : AddChar (Cyclic x) ℂ) = 0 := Subtype.property (default : {θ : AddChar (Cyclic x) ℂ // θ = 0})
    simpa [hz] using h.symm
  have re (x : G) (θ : Frequency x) : (↑(coefficient f x θ.val).re : ℂ) = coefficient f x θ.val :=
    Complex.ext rfl (by simp [real])
  have zeroim (x : G) : (coefficient f x 0).im = 0 := by
    have h := congrArg Complex.im (split x 0)
    simpa [cyclicValue, degree, Complex.add_im, Complex.im_sum, real] using h.symm
  refine ⟨mean, fun x => (coefficient f x 0).re, fun x θ => (coefficient f x θ.val).re,
    nonneg, fun x u => ?_⟩
  rw [show (↑(coefficient f x 0).re : ℂ) = coefficient f x 0 from
    Complex.ext rfl (by simp [zeroim])]
  simpa only [re] using split x u

end Analytic

namespace Analytic
open Finset
open scoped Classical
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)] (ρ : (i : ι) → Representation ℂ G (V i))
def classSum (w : ι → ℝ) (g : G) : ℂ := ∑ i, (w i : ℂ) * (ρ i).character g

theorem recover_order_coordinates [∀ i, (ρ i).IsIrreducible]
    (distinct : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j) (w : ι → ℝ) (j : ι) :
    (Nat.card G : ℂ)⁻¹ * (∑ g, classSum V ρ w g * (ρ j).character g⁻¹) = (w j : ℂ) := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have indicator (i : ι) : Nonempty ((ρ j).Equiv (ρ i)) ↔ i = j := by
    constructor
    · exact fun h => (distinct _ _ h).symm
    · rintro rfl; exact ⟨Representation.Equiv.refl _⟩
  unfold classSum
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ i, (w i : ℂ)*((Nat.card G : ℂ)⁻¹ * ∑ g, (ρ i).character g * (ρ j).character g⁻¹) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _
      rw [← mul_sum]; ring
    _ = _ := by simp_rw [Representation.char_orthonormal,indicator]; simp

/-- Strictness for a family of actual, pairwise inequivalent irreducibles. The
nontrivial summands have zero mean; Bcyc tests the normalized restriction
coefficients on precisely the nontrivial characters. -/
theorem strict_irreducible_dual [∀ i, (ρ i).IsIrreducible]
    (distinct : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j) (w : ι → ℝ)
    (mean : ∀ i, ∑ g, (ρ i).character g = 0)
    (orders : ∀ x (θ : Frequency x), (coefficient (classSum V ρ w) x θ.val).im = 0 ∧
      0 ≤ (coefficient (classSum V ρ w) x θ.val).re)
    (zero : classSum V ρ w 1 = 0) : ∀ i, w i = 0 := by
  have hmean : ∑ g, classSum V ρ w g = 0 := by
    unfold classSum; rw [sum_comm]; simp [← mul_sum,mean]
  let D := dualOfCoefficients (classSum V ρ w) hmean (by simp [zero])
    (fun x θ => (orders x θ).1) (fun x θ => (orders x θ).2)
  have null := D.vanishes_of_identity_zero zero
  intro j
  have h := recover_order_coordinates V ρ distinct w j
  rw [null] at h
  simpa using h.symm
end Analytic

namespace Slice
open Finset
open scoped Classical ComplexConjugate
variable {F : Type*} [Group F] [Fintype F]

def pairing (v f : F → ℂ) : ℝ :=
  (∑ g, (v g * conj (f g)).re) / Fintype.card F

def project (v : F → ℂ) (g : F) : ℂ := v g - (∑ h, v h) / Fintype.card F

omit [Group F] in
theorem projected_pairing (v f : F → ℂ) (h : ∑ g, f g = 0) :
    pairing (project v) f = pairing v f := by
  simp only [pairing, project, sub_mul, Complex.sub_re, sum_sub_distrib, ← Complex.re_sum,
    ← mul_sum, ← map_sum, h, map_zero, mul_zero, Complex.zero_re, sub_zero]

omit [Group F] [Fintype F] in
theorem normalized_tensor_margin (χ : F → ℂ) (n γ : ℝ) (d : ℕ) (g : F)
    (h : ‖χ g / (n : ℂ)‖ ≤ γ) : ‖(χ g / (n : ℂ)) ^ d‖ ≤ γ ^ d := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h d

/-- Lower margin in the faithful image. The subgroup is the scalar subgroup of the input
trace. The hypotheses describe its slice pairing and the two off-scalar norm bounds. -/
theorem scalar_sum_margin (C : Subgroup F) (χ f : F → ℂ) (n γ B : ℝ) (d : ℕ)
    (hmean : ∑ g, f g = 0)
    (scalar : ∀ g ∈ C, ((χ g / (n : ℂ)) ^ d * conj (f g)).re = (f 1).re)
    (gap : ∀ g ∉ C, ‖χ g / (n : ℂ)‖ ≤ γ)
    (hγ : 0 ≤ γ) (off : ∀ g ∉ C, ‖f g‖ ≤ B * (f 1).re) :
    (Fintype.card C : ℝ) * (f 1).re *
      (1 - (((C.index : ℝ)-1)*B) * γ^d) / Fintype.card F ≤
      pairing (project fun g => (χ g / (n : ℂ)) ^ d) f := by
  rw [projected_pairing _ _ hmean, pairing]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let term := fun g : F => ((χ g / (n : ℂ)) ^ d * conj (f g)).re
  let a : Finset F := (C : Set F).toFinset
  have hs : ∑ g ∈ a, term g = a.card * (f 1).re := by
    rw [sum_congr rfl (g := fun _ => (f 1).re) (fun g hg => scalar g (by simpa [a] using hg))]; simp
  have ho : ∀ g ∈ aᶜ, -(γ^d * (B * (f 1).re)) ≤ term g := by
    intro g hg
    have hmem : g ∉ C := by simpa [a] using hg
    have ht := normalized_tensor_margin χ n γ d g (gap g hmem)
    have hu := mul_le_mul ht (off g hmem) (norm_nonneg _) (pow_nonneg hγ _)
    have hv := Complex.abs_re_le_norm ((χ g / (n : ℂ))^d * conj (f g))
    simp only [norm_mul, Complex.norm_conj] at hv
    exact (abs_le.mp (hv.trans hu)).1
  have hsum := sum_le_sum ho
  change _ ≤ ∑ g, term g
  rw [← sum_add_sum_compl a, hs]
  have hic : Fintype.card F = C.index * Fintype.card C := by
    simpa only [Nat.card_eq_fintype_card] using C.index_mul_card.symm
  have hac : a.card = Fintype.card C := Set.toFinset_card _
  have hle : a.card ≤ Fintype.card F := a.card_le_univ
  simp only [sum_const, nsmul_eq_mul, card_compl] at hsum
  rw [Nat.cast_sub hle, hac, hic, Nat.cast_mul] at hsum
  rw [hac]
  linarith only [hsum]

theorem faithful_image_margin (C : Subgroup F) (χ f : F → ℂ) (n γ : ℝ) (d : ℕ)
    (hmean : ∑ g, f g = 0)
    (scalar : ∀ g ∈ C, ((χ g / (n : ℂ)) ^ d * conj (f g)).re = (f 1).re)
    (gap : ∀ g ∉ C, ‖χ g / (n : ℂ)‖ ≤ γ)
    (hγ : 0 ≤ γ) (off : ∀ g ∉ C, ‖f g‖ ≤ (1 + C.index) * (f 1).re) :
    (Fintype.card C : ℝ) * (f 1).re *
      (1 - ((C.index : ℝ)^2 - 1) * γ^d) / Fintype.card F ≤
      pairing (project fun g => (χ g / (n : ℂ)) ^ d) f := by
  simpa only [show ((C.index : ℝ)-1)*(1+C.index) = (C.index:ℝ)^2-1 by ring]
    using scalar_sum_margin C χ f n γ (1+C.index) d hmean scalar gap hγ off

theorem faithful_image_threshold (C : Subgroup F) (χ f : F → ℂ) (n γ : ℝ) (d : ℕ)
    (hmean : ∑ g, f g = 0) (hf : 0 ≤ (f 1).re)
    (scalar : ∀ g ∈ C, ((χ g / (n : ℂ)) ^ d * conj (f g)).re = (f 1).re)
    (gap : ∀ g ∉ C, ‖χ g / (n : ℂ)‖ ≤ γ) (hγ : 0 ≤ γ)
    (off : ∀ g ∉ C, ‖f g‖ ≤ (1 + C.index) * (f 1).re)
    (threshold : ((C.index : ℝ)^2 - 1) * γ^d ≤ 1) :
    0 ≤ pairing (project fun g => (χ g / (n : ℂ)) ^ d) f :=
  (by exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hf)
    (sub_nonneg.mpr threshold)) (by positivity) : (0 : ℝ) ≤ _).trans
      (faithful_image_margin C χ f n γ d hmean scalar gap hγ off)

abbrev S5 := Equiv.Perm (Fin 5)
def signLine : S5 →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)

private def cycleA : S5 := Equiv.swap 0 1 * Equiv.swap 1 2
private def cycleB : S5 := Equiv.swap 0 1 * Equiv.swap 1 3

theorem s5_abelian_index (H : Subgroup S5)
    (comm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : 3 ≤ H.index := by
  have hA : cycleA ∈ alternatingGroup (Fin 5) := by
    simp [cycleA, Equiv.Perm.mem_alternatingGroup]
  have hB : cycleB ∈ alternatingGroup (Fin 5) := by
    simp [cycleB, Equiv.Perm.mem_alternatingGroup]
  have bad (h : alternatingGroup (Fin 5) ≤ H) := congrArg
    (fun p : S5 => p 0) (comm _ (h hA) _ (h hB))
  have neq : (cycleA * cycleB) 0 ≠ (cycleB * cycleA) 0 := by decide
  have hp : 0 < H.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  by_contra! lt
  have cases : H.index = 1 ∨ H.index = 2 := by omega
  rcases cases with h | h
  · exact neq (bad (by rw [Subgroup.index_eq_one.mp h]; exact le_top))
  · exact neq (bad (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h).ge)

/-- Image of a projected monomial generator under dimension and sign multiplicity.
Frobenius reciprocity for two lines gives a 0/1 multiplicity by equality on H. -/
def signColumn (H : Subgroup S5) (θ : H →* ℂ) : ℝ × ℝ :=
  (H.index - (if θ = 1 then 1 else 0 : ℝ),
   if θ = signLine.comp H.subtype then 1 else 0)

theorem sign_outside_original_abelian_cone {ι : Type*} [Fintype ι]
    (H : ι → Subgroup S5) (θ : (i : ι) → H i →* ℂ) (w : ι → ℝ)
    (comm : ∀ i, ∀ x ∈ H i, ∀ y ∈ H i, x*y = y*x) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i • signColumn (H i) (θ i)) ≠ (1, 1) := by
  intro eqn
  have h (i : ι) : 2 * (signColumn (H i) (θ i)).2 ≤ (signColumn (H i) (θ i)).1 := by
    have hi : (3 : ℝ) ≤ (H i).index := by exact_mod_cast s5_abelian_index (H i) (comm i)
    unfold signColumn; split_ifs <;> dsimp <;> linarith only [hi]
  have t := sum_le_sum (s := (univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
  have a := congrArg Prod.fst eqn
  have b := congrArg Prod.snd eqn
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a b
  simp_rw [← mul_left_comm (2 : ℝ), ← mul_sum] at t
  linarith

/-- Testing m copies of the trivial representation plus one irreducible. -/
theorem reducible_square_test (order dualOrder squareOrder : ℤ)
    (h : ∀ m : ℕ, 0 ≤ (m : ℤ) * (order + dualOrder) + squareOrder) :
    0 ≤ order + dualOrder := by
  by_contra! neg
  specialize h (squareOrder.natAbs + 1)
  have hp : squareOrder ≤ (squareOrder.natAbs : ℤ) := Int.le_natAbs
  have hn : order + dualOrder ≤ -1 := by omega
  have t := mul_le_mul_of_nonneg_left hn (show 0 ≤ (↑(squareOrder.natAbs + 1) : ℤ) by positivity)
  push_cast at *; nlinarith

theorem self_dual_square_cancellation (order squareOrder : ℤ)
    (h : ∀ m : ℕ, 0 ≤ (m : ℤ) * (order + order) + squareOrder) : 0 ≤ order := by
  have := reducible_square_test order order squareOrder h; omega

/-- In the character ring of C₃ the two nontrivial characters have identical
multiplicities in every V times its dual. Orders -1,+1 cancel identically. -/
theorem cyclic_three_conjugate_orders (a b c : ℕ) :
    -(a*b + b*c + c*a : ℤ) + (a*c + c*b + b*a : ℤ) = 0 := by ring
end Slice

namespace Slice
open Polynomial Module
open scoped Classical

private theorem unit_sum_bound (t : Multiset ℂ) (unit : ∀ z ∈ t, ‖z‖ = 1) :
    ‖t.sum‖ ≤ (t.card : ℝ) := by
  have h := norm_multiset_sum_le t
  have eq : t.map (fun z => ‖z‖) = Multiset.replicate t.card (1:ℝ) :=
    (Multiset.map_congr rfl unit).trans (Multiset.map_const t 1)
  rw [eq] at h; simpa using h

private theorem aligned_root (t : Multiset ℂ) (unit : ∀ z ∈ t, ‖z‖ = 1)
    (eq : ‖t.sum‖ = (t.card : ℝ)) {z : ℂ} (hz : z ∈ t) :
    t.sum = (t.card : ℂ)*z := by
  classical
  let r := t.erase z
  have split : z ::ₘ r = t := Multiset.cons_erase hz
  have hs : t.sum = z+r.sum := by rw [← split, Multiset.sum_cons]
  have hc : (t.card : ℝ) = r.card + 1 := by rw [← split, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
  have rest := unit_sum_bound r (fun u hu => unit u (Multiset.mem_of_mem_erase hu))
  have tri := norm_add_le z r.sum
  rw [← hs,eq, hc, unit z hz] at tri
  have nr : ‖r.sum‖ = (r.card : ℝ) := by linarith
  have same : ‖z+r.sum‖ = ‖z‖ + ‖r.sum‖ := by rw [← hs,eq,hc,nr,unit z hz]; ring
  have line := norm_add_eq_iff_real.mp same
  rw [unit z hz, one_smul, nr, Complex.real_smul] at line
  have cardC : (t.card : ℂ) = r.card+1 := by exact_mod_cast hc
  rw [hs, ← line, cardC]; push_cast; ring

/-- Equality in the trace bound for a finite-order endomorphism forces a scalar.
Semisimplicity follows from the separable polynomial Xᵐ−1. -/
theorem finite_order_trace {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) {m : ℕ} (hm : 0 < m) (order : T^m = 1) :
    ‖LinearMap.trace ℂ V T‖ ≤ Module.finrank ℂ V ∧
    (‖LinearMap.trace ℂ V T‖ = Module.finrank ℂ V →
      ∃ z : ℂ, T = z • 1) := by
  let t := T.charpoly.roots
  have spl := IsAlgClosed.splits T.charpoly
  have card : t.card = Module.finrank ℂ V := spl.natDegree_eq_card_roots.symm.trans T.charpoly_natDegree
  have tr : LinearMap.trace ℂ V T = t.sum := Module.End.trace_eq_sum_roots_charpoly_of_splits spl
  have eigen (z : ℂ) : z ∈ t ↔ T.HasEigenvalue z :=
    (Polynomial.mem_roots T.charpoly_monic.ne_zero).trans (T.hasEigenvalue_iff_isRoot_charpoly z).symm
  have unit (z : ℂ) (hz : z ∈ t) : ‖z‖ = 1 := by
    have h := ((eigen z).mp hz).pow m
    rw [order] at h
    obtain ⟨v,hv,hne⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv
    have he : (z^m - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv]; simp
    exact Complex.norm_eq_one_of_pow_eq_one (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hne)) hm.ne'
  rw [tr, ← card]
  refine ⟨unit_sum_bound _ unit, fun he => ?_⟩
  let z := t.sum / (t.card : ℂ)
  refine ⟨z, ?_⟩
  have semi : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero).squarefree
    (by simp [order])
  have top : T.eigenspace z = ⊤ := by
    apply top_unique; rw [← semi.iSup_eigenspace_eq_top]
    apply iSup_le; intro y
    by_cases hy : T.HasEigenvalue y
    · have root := (eigen y).mpr hy
      have hn : t.card ≠ 0 := fun h => by rw [Multiset.card_eq_zero.mp h] at root; exact Multiset.notMem_zero _ root
      have eq : z = y := by
        apply (div_eq_iff (Nat.cast_ne_zero.mpr hn)).mpr
        rw [aligned_root t unit he root, mul_comm]
      rw [eq]
    · have hh : T.eigenspace y = ⊥ := not_ne_iff.mp hy
      rw [hh]; exact bot_le
  ext v
  have hv : v ∈ T.eigenspace z := by simp [top]
  exact Module.End.mem_eigenspace_iff.mp hv

variable {F V : Type*} [Group F] [Fintype F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem strict_off_scalars (ρ : Representation ℂ F V) (g : F)
    (h : ¬ ∃ z : ℂ, ρ g = z • 1) :
    ‖ρ.character g‖ < Module.finrank ℂ V := by
  have ord : (ρ g)^(Fintype.card F) = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  obtain ⟨le,eq⟩ := finite_order_trace (ρ g) Fintype.card_pos ord
  exact lt_of_le_of_ne le (fun he => h (eq he))

/-- Uniform gap over the complement of the scalar subgroup, also for a reducible
representation. When the complement is empty, zero is a valid bound. -/
theorem uniform_scalar_gap (ρ : Representation ℂ F V) (hdim : 0 < Module.finrank ℂ V)
    (C : Subgroup F) (scalar : ∀ g, (∃ z : ℂ, ρ g = z • 1) → g ∈ C) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ g ∉ C, ‖ρ.character g / (Module.finrank ℂ V : ℂ)‖ ≤ γ := by
  classical
  let a := Finset.univ.filter (fun g : F => g ∉ C)
  let f := fun g => ‖ρ.character g / (Module.finrank ℂ V : ℂ)‖
  by_cases ha : a.Nonempty
  · refine ⟨a.sup' ha f, ?_, (Finset.sup'_lt_iff ..).mpr ?_, fun g hg => Finset.le_sup' f (by simpa [a] using hg)⟩
    · obtain ⟨g,hg⟩ := ha
      exact (norm_nonneg _).trans (Finset.le_sup' f hg)
    · intro g hg
      have hout : g ∉ C := (Finset.mem_filter.mp hg).2
      have hn : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast hdim
      simpa [f, norm_div, Complex.norm_natCast, div_lt_one hn] using
        strict_off_scalars ρ g (fun h => hout (scalar g h))
  · exact ⟨0,le_rfl,zero_lt_one, fun g hg => (ha ⟨g,by simp [a,hg]⟩).elim⟩
end Slice

namespace Slice
open Finset
open scoped Classical ComplexConjugate
variable {F : Type*} [Group F] [Fintype F]

local instance (x : F) : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup

theorem positive_restriction_norm {f : F → ℂ} (D : Analytic.CyclicDual f)
    (trivial_frequency : ∀ x, 0 ≤ D.constant x) (x : F) : ‖f x‖ ≤ (f 1).re := by
  let u : Analytic.Cyclic x := Additive.ofMul ⟨x,Subgroup.mem_zpowers x⟩
  change ‖f (Analytic.cyclicValue u)‖ ≤ _
  rw [D.expansion, D.identity_expansion x, Complex.ofReal_re]
  calc
    _ ≤ ‖(D.constant x : ℂ)‖ + ∑ θ, ‖(D.weight x θ : ℂ) * θ.val u‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le ..))
    _ = _ := by simp only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (trivial_frequency x), Real.norm_of_nonneg (D.nonneg x _)]

/-- Trivial central-character slice descends to the quotient. In a nontrivial
central-character slice all constituents of each eligible abelian restriction have
nonnegative coefficients; further restricting to a cyclic group preserves this. -/
def SliceDual (C : Subgroup F) [C.Normal] (f : F → ℂ) : Prop :=
  (∃ v : F ⧸ C → ℂ, Nonempty (Analytic.CyclicDual v) ∧ f = v ∘ QuotientGroup.mk) ∨
    (∃ D : Analytic.CyclicDual f, ∀ x, 0 ≤ D.constant x)

theorem slice_controls (C : Subgroup F) [C.Normal] {f : F → ℂ} (h : SliceDual C f) :
    (∑ g, f g = 0) ∧ 0 ≤ (f 1).re ∧ ∀ g ∉ C, ‖f g‖ ≤ (1 + C.index)*(f 1).re := by
  rcases h with ⟨v,⟨D⟩,rfl⟩ | ⟨D,hn⟩
  · have sum : ∑ g : F, v (QuotientGroup.mk g) = ∑ q : F ⧸ C, ∑ _ : C, v q := by
      rw [← Fintype.sum_prod_type (fun p : (F ⧸ C) × C => v p.1)]
      exact (Subgroup.groupEquivQuotientProdSubgroup (s := C)).sum_comp (fun p => v p.1)
    refine ⟨?_,D.identity_nonnegative,?_⟩
    · simp [sum,← Finset.mul_sum,D.mean_zero]
    · intro g hg
      have bound := D.norm_bound (x := QuotientGroup.mk g) (by simpa using hg)
      simpa [Subgroup.index, Nat.card_eq_fintype_card] using bound
  · refine ⟨D.mean_zero,D.identity_nonnegative,fun g _ => (positive_restriction_norm D hn g).trans ?_⟩
    nlinarith [D.identity_nonnegative, mul_nonneg (Nat.cast_nonneg C.index : (0:ℝ) ≤ C.index) D.identity_nonnegative]

/-- Threshold theorem at the trace of an actual representation. Its scalar subgroup
is specified by its character on the representing space. No irreducibility is used. -/
theorem representation_threshold {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ F V) (hdim : 0 < Module.finrank ℂ V) (C : Subgroup F) [C.Normal]
    (contains : ∀ g, (∃ z : ℂ, ρ g = z • 1) → g ∈ C)
    (ω : C →* Circle) (onC : ∀ c : C, ρ c.val = (ω c : ℂ) • 1) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ g ∉ C, ∀ d : ℕ, ‖(ρ.character g / (Module.finrank ℂ V : ℂ))^d‖ ≤ γ^d) ∧
      ∀ d : ℕ, ((C.index : ℝ)^2-1)*γ^d ≤ 1 → ∀ f : F → ℂ, SliceDual C f →
        (∀ c : C, f c.val = (ω c : ℂ)^d*f 1) →
          0 ≤ pairing (project fun g => (ρ.character g/(Module.finrank ℂ V : ℂ))^d) f := by
  obtain ⟨γ,hγ,lt,gap⟩ := uniform_scalar_gap ρ hdim C contains
  refine ⟨γ,hγ,lt,fun g hg d => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (gap g hg) d,
    fun d hd f dual equiv => ?_⟩
  obtain ⟨mean,positive,off⟩ := slice_controls C dual
  apply faithful_image_threshold C ρ.character f (Module.finrank ℂ V : ℝ) γ d mean positive _ _ hγ off hd
  · intro g hg
    let c : C := ⟨g,hg⟩
    have v : ρ.character g / (Module.finrank ℂ V : ℂ) = (ω c : ℂ) := by
      unfold Representation.character
      rw [onC c, map_smul, LinearMap.trace_one, smul_eq_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hdim.ne')]
    push_cast
    rw [v, equiv c, map_mul, ← mul_assoc, Complex.mul_conj', norm_pow, Circle.norm_coe]
    simp
  · push_cast; exact gap

theorem eventually_threshold (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (lt : γ < 1) :
    ∃ k : ℕ, ∀ d ≥ k, ((N : ℝ)^2-1)*γ^d < 1 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ lt).const_mul ((N : ℝ)^2-1)
  rw [mul_zero] at t
  exact Filter.eventually_atTop.mp (t.eventually_lt_const (by norm_num : (0:ℝ)<1))

end Slice

namespace Slice
open scoped Classical
variable {F V : Type*} [Group F] [Fintype F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype F] [FiniteDimensional ℂ V] in
/-- The faithful image has its actual action by invertible linear maps. -/
def imageRep (ρ : Representation ℂ F V) : Representation ℂ (ρ.asGroupHom.range) V :=
  (Units.coeHom _).comp ρ.asGroupHom.range.subtype

omit [Fintype F] [FiniteDimensional ℂ V] in
theorem imageRep_injective (ρ : Representation ℂ F V) : Function.Injective (imageRep ρ) :=
  fun _ _ h => Subtype.ext (Units.ext h)

omit [Fintype F] [FiniteDimensional ℂ V] in
def scalarGroup (ρ : Representation ℂ F V) : Subgroup F where
  carrier := {g | ∃ z : Circle, ρ g = (z : ℂ) • 1}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨z,hz⟩ ⟨y,hy⟩
    exact ⟨z*y,by rw [map_mul,hz,hy]; simp [Algebra.mul_smul_comm,smul_smul,mul_comm (y:ℂ) (z:ℂ)]⟩
  inv_mem' := by
    rintro g ⟨z,hz⟩
    have t : (z : ℂ) • ρ g⁻¹ = 1 := by simpa [hz,Algebra.smul_mul_assoc] using (map_mul ρ g g⁻¹).symm
    refine ⟨z⁻¹,?_⟩
    rw [← t,smul_smul]; simp

omit [Fintype F] [FiniteDimensional ℂ V] in
instance scalarGroup_normal (ρ : Representation ℂ F V) : (scalarGroup ρ).Normal where
  conj_mem := by
    rintro g ⟨z,hz⟩ x
    refine ⟨z,?_⟩
    rw [map_mul,map_mul,hz,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_one,← map_mul]
    simp

private theorem scalar_unique (n : 0 < Module.finrank ℂ V) {z y : ℂ}
    (eq : z • (1 : Module.End ℂ V) = y • 1) : z = y := by
  have h := congrArg (LinearMap.trace ℂ V) eq
  simpa [map_smul,LinearMap.trace_one,smul_eq_mul, Nat.cast_ne_zero.mpr n.ne'] using h

def scalarCharacter (ρ : Representation ℂ F V) (n : 0 < Module.finrank ℂ V) : scalarGroup ρ →* Circle where
  toFun c := c.2.choose
  map_one' := by apply Circle.coe_injective; apply scalar_unique n; simpa using (1 : scalarGroup ρ).2.choose_spec.symm
  map_mul' c d := by
    apply Circle.coe_injective; apply scalar_unique n
    rw [← (c*d).2.choose_spec]
    change ρ (c.val*d.val) = _
    exact (map_mul ρ _ _).trans ((congrArg₂ (· * ·) c.2.choose_spec d.2.choose_spec).trans
      (by simp [Algebra.mul_smul_comm,smul_smul,mul_comm ((d.2.choose : Circle):ℂ) ((c.2.choose : Circle):ℂ)]))

omit [Fintype F] in
theorem faithful_scalars {ρ : Representation ℂ F V} (faithful : Function.Injective ρ)
    (n : 0 < Module.finrank ℂ V) : Function.Injective (scalarCharacter ρ n) ∧
      scalarGroup ρ ≤ Subgroup.center F := by
  constructor
  · intro c d h
    exact Subtype.ext (faithful (c.2.choose_spec.trans ((congrArg (fun v : Circle => (v:ℂ) • (1 : Module.End ℂ V)) h).trans d.2.choose_spec.symm)))
  · rintro c ⟨z,hz⟩
    apply Subgroup.mem_center_iff.mpr
    intro x; apply faithful
    simp [map_mul,hz,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]

theorem exact_scalar_group (ρ : Representation ℂ F V) (n : 0 < Module.finrank ℂ V) (g : F) :
    g ∈ scalarGroup ρ ↔ ∃ z : ℂ, ρ g = z • 1 := by
  constructor
  · rintro ⟨z,h⟩; exact ⟨z,h⟩
  · rintro ⟨z,h⟩
    have hp := congrArg ρ (pow_card_eq_one (x := g))
    rw [map_pow,map_one,h,smul_pow,one_pow] at hp
    have unit : z^(Fintype.card F) = 1 := scalar_unique n (hp.trans (one_smul ℂ _).symm)
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one unit Fintype.card_ne_zero)⟩,h⟩

theorem canonical_threshold (ρ : Representation ℂ F V) (n : 0 < Module.finrank ℂ V) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ g ∉ scalarGroup ρ, ∀ d : ℕ, ‖(ρ.character g/(Module.finrank ℂ V : ℂ))^d‖ ≤ γ^d) ∧
      ∀ d : ℕ, (((scalarGroup ρ).index : ℝ)^2-1)*γ^d ≤ 1 → ∀ f : F → ℂ,
        SliceDual (scalarGroup ρ) f →
        (∀ c : scalarGroup ρ, f c.val = (scalarCharacter ρ n c : ℂ)^d*f 1) →
        0 ≤ pairing (project fun g => (ρ.character g/(Module.finrank ℂ V : ℂ))^d) f :=
  representation_threshold ρ n (scalarGroup ρ) (fun g => (exact_scalar_group ρ n g).mpr)
    (scalarCharacter ρ n) (fun c => c.2.choose_spec)
end Slice

namespace Slice
open Finset
open scoped Classical

private theorem sum_line {G : Type*} [Group G] [Fintype G] (θ : G →* ℂ) :
    ∑ g, θ g = if θ = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨a,ha⟩ : ∃ a, θ a ≠ 1 := not_forall.mp (fun H => h (MonoidHom.ext H))
    have perm := Equiv.sum_comp (Equiv.mulLeft a) (fun x => θ x)
    have eq : θ a * (∑ g, θ g) = ∑ g, θ g := by simpa [← mul_sum] using perm
    by_contra ne
    exact ha (mul_right_cancel₀ ne (eq.trans (one_mul _).symm))

/-- Induced line as an ordinary complex class function, using its conjugacy sum. -/
def inducedLine {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (θ : H →* ℂ) (g : G) : ℂ :=
  (∑ x : G, ∑ h : H, if x * h.val * x⁻¹ = g then θ h else 0) / Fintype.card H

private theorem induced_degree {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (θ : H →* ℂ) :
    inducedLine H θ 1 = H.index := by
  have iff (x : G) (h : H) : x*h.val*x⁻¹ = 1 ↔ h = 1 := by
    rw [mul_inv_eq_one, mul_eq_left]; exact (@Subtype.val_injective G (fun g => g ∈ H)).eq_iff (a := h) (b := (1:H))
  simp only [inducedLine, iff, sum_ite_eq', mem_univ, ite_true, map_one,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
  exact_mod_cast (show Fintype.card G = H.index * Fintype.card H by
    simpa only [Nat.card_eq_fintype_card] using H.index_mul_card.symm)

private theorem line_induction_pair {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (θ : H →* ℂ) (μ : G →* ℂ) :
    (∑ g, inducedLine H θ g * μ g) / Fintype.card G =
      if θ * μ.comp H.subtype = 1 then 1 else 0 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have pair (x : G) (h : H) :
      ∑ g : G, (if x*h.val*x⁻¹ = g then θ h else 0)*μ g = θ h*μ h.val := by
    have hx : μ x ≠ 0 := ((Group.isUnit x).map μ).ne_zero
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, map_mul, map_inv]
    field_simp
  unfold inducedLine
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]; simp_rw [sum_comm (γ := _) (s := (univ : Finset G)) (t := (univ : Finset H)), pair]
  have eq : ∑ h : H, θ h * μ h.val = ∑ h : H, (θ * μ.comp H.subtype) h := rfl
  rw [Finset.sum_comm (s := (univ : Finset H)) (t := (univ : Finset G)),eq,sum_line]
  split_ifs <;> simp [hh,hc]

theorem signLine_square (g : S5) : signLine g * signLine g = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [signLine,h]

private theorem sign_nontrivial : signLine ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h (Equiv.swap (0 : Fin 5) 1)
  norm_num [signLine] at e

private theorem sign_induction_pair (H : Subgroup S5) (θ : H →* ℂ) :
    (∑ g, inducedLine H θ g * signLine g) / Fintype.card S5 =
      if θ = signLine.comp H.subtype then 1 else 0 := by
  rw [line_induction_pair]
  congr 1
  apply propext
  constructor
  · intro h; ext x
    have hx := DFunLike.congr_fun h x
    change θ x * signLine x.val = 1 at hx
    calc θ x = θ x * (signLine x.val * signLine x.val) := by rw [signLine_square,mul_one]
         _ = signLine x.val := by rw [← mul_assoc,hx,one_mul]
  · intro h; ext x; simp [h,signLine_square]

/-- Separation of the actual projected induced class functions on S₅. -/
theorem sign_not_projected_induction {ι : Type*} [Fintype ι]
    (H : ι → Subgroup S5) (θ : (i : ι) → H i →* ℂ) (a : ι → ℝ)
    (comm : ∀ i, ∀ x ∈ H i, ∀ y ∈ H i, x*y = y*x) (pos : ∀ i, 0 ≤ a i) :
    (fun g => ∑ i, (a i : ℂ) * project (inducedLine (H i) (θ i)) g) ≠ ⇑signLine := by
  intro eq
  have hor (i : ι) : (∑ g, inducedLine (H i) (θ i) g) / Fintype.card S5 =
      if θ i = 1 then 1 else 0 := by simpa using line_induction_pair (H i) (θ i) 1
  have dim := congrFun eq 1
  simp only [project, induced_degree,hor,map_one] at dim
  have hsign : ∑ g, signLine g = 0 := by simp [sum_line,sign_nontrivial]
  have hs (i : ι) : (∑ g, project (inducedLine (H i) (θ i)) g * signLine g) / Fintype.card S5 =
      if θ i = signLine.comp (H i).subtype then 1 else 0 := by
    simp only [project,sub_mul,sum_sub_distrib,← mul_sum,hsign,mul_zero,sub_zero,sign_induction_pair]
  have freq := congrArg (fun f : S5 → ℂ => (∑ g, f g * signLine g) / Fintype.card S5) eq
  simp_rw [sum_mul, mul_assoc] at freq
  rw [sum_comm] at freq
  simp only [← mul_sum, sum_div, mul_div_assoc, hs,signLine_square,sum_const,
    card_univ,nsmul_eq_mul,mul_one,div_self (show (Fintype.card S5 : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at freq
  apply sign_outside_original_abelian_cone H θ a comm pos
  apply Prod.ext
  · have hh := congrArg Complex.re dim
    simpa [Prod.fst_sum,Prod.smul_fst,signColumn,Complex.re_sum,apply_ite Complex.re] using hh
  · have hh := congrArg Complex.re freq
    simpa [Prod.snd_sum,Prod.smul_snd,signColumn,Complex.re_sum,apply_ite Complex.re] using hh
end Slice

namespace Analytic
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [Group G] [Fintype G]

/-- Frobenius reciprocity for a line and a class function, with the inverse
in the induced line supplying the conjugate root of unity. -/
theorem induced_test (H : Subgroup G) (θ : H →* ℂ) (f : G → ℂ)
    (central : ∀ x g, f (x*g*x⁻¹) = f g) :
    (∑ g : G, Slice.inducedLine H θ g * f g) / Fintype.card G =
      (∑ h : H, f h.val * θ h) / Fintype.card H := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have inner (x : G) (h : H) :
      ∑ g : G, (if x*h.val*x⁻¹ = g then θ h else 0)*f g = f h.val * θ h := by
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,central]
    ring
  unfold Slice.inducedLine
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset H)),inner]
  simp only [sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
  field_simp

/-- The genuine dual tests are against inductions from nontrivial lines on
each cyclic subgroup. The regular character pairs to f(1) on the reduced space. -/
def CyclicTests (f : G → ℂ) : Prop :=
  ∀ x : G, ∀ θ : Subgroup.zpowers x →* ℂ, θ ≠ 1 →
    ∃ b : ℝ, 0 ≤ b ∧
      (∑ g : G, Slice.inducedLine (Subgroup.zpowers x) θ g * f g) / Fintype.card G = (b : ℂ)

local instance recipCyclicComm (x : G) : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup

theorem restriction_from_induction {f : G → ℂ} (central : ∀ x g, f (x*g*x⁻¹) = f g)
    (tests : CyclicTests f) (x : G) (θ : Frequency x) :
    ∃ b : ℝ, 0 ≤ b ∧ coefficient f x θ.val = (b : ℂ) := by
  let L : Subgroup.zpowers x →* ℂ := (-θ.val).toMonoidHom
  have ne : L ≠ 1 := by
    intro h
    have hθ : -θ.val = 0 := by
      ext u; exact DFunLike.congr_fun h (Additive.toMul u)
    exact θ.2 (neg_eq_zero.mp hθ)
  obtain ⟨b,hb,H⟩ := tests x L ne
  rw [induced_test _ _ f central] at H
  refine ⟨b,hb,?_⟩
  let e : Cyclic x ≃ Subgroup.zpowers x := Additive.toMul
  have term (v : Cyclic x) : f (cyclicValue v) * θ.val (-v) = f (e v).val * L (e v) := by
    change _ = _ * (-θ.val) v
    rw [AddChar.neg_apply]; rfl
  unfold coefficient
  simp_rw [term]
  rw [e.sum_comp (fun h : Subgroup.zpowers x => f h.val * L h),Fintype.card_congr e,H]

def dualOfInductions {f : G → ℂ} (central : ∀ x g, f (x*g*x⁻¹) = f g)
    (mean : ∑ g, f g = 0) (degree : (f 1).im = 0) (tests : CyclicTests f) : CyclicDual f :=
  dualOfCoefficients f mean degree
    (fun x θ => by obtain ⟨b,_,hb⟩ := restriction_from_induction central tests x θ; simp [hb])
    (fun x θ => by obtain ⟨b,hb,eq⟩ := restriction_from_induction central tests x θ; simpa [eq] using hb)

def reducedRegular (g : G) : ℂ := (if g = 1 then (Fintype.card G : ℂ) else 0) - 1

theorem regular_pair (f : G → ℂ) (mean : ∑ x, f x = 0) :
    Slice.pairing reducedRegular f = (f 1).re := by
  simp only [Slice.pairing,reducedRegular,sub_mul,one_mul,Complex.sub_re,sum_sub_distrib,
    ite_mul,zero_mul,apply_ite Complex.re,Complex.zero_re,sum_ite_eq',mem_univ,ite_true,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.conj_re]
  rw [← Complex.re_sum,mean,Complex.zero_re,sub_zero]
  field_simp

theorem interior_of_cyclic_inductions {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : (i : ι) → Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (distinct : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i=j)
    (mean : ∀ i, ∑ g, (ρ i).character g = 0) (w : ι → ℝ)
    (tests : CyclicTests (classSum V ρ w)) (nonzero : ∃ j, w j ≠ 0) :
    0 < Slice.pairing reducedRegular (classSum V ρ w) := by
  have m : ∑ g, classSum V ρ w g = 0 := by unfold classSum; rw [sum_comm]; simp [← mul_sum,mean]
  have central : ∀ x g, classSum V ρ w (x*g*x⁻¹) = classSum V ρ w g := by simp [classSum,Representation.char_conj]
  have real : (classSum V ρ w 1).im = 0 := by simp [classSum,Complex.im_sum,Complex.mul_im]
  let D := dualOfInductions central m real tests
  rw [regular_pair _ m]
  apply lt_of_le_of_ne D.identity_nonnegative
  intro hz
  have zero : classSum V ρ w 1 = 0 := Complex.ext hz.symm real
  have vanish := D.vanishes_of_identity_zero zero
  obtain ⟨j,hj⟩ := nonzero
  have ord := recover_order_coordinates V ρ distinct w j
  rw [vanish] at ord
  exact hj (by simpa using ord.symm)
end Analytic

namespace Analytic
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [Group G] [Fintype G]

def AbelianTests (f : G → ℂ) : Prop :=
  ∀ (H : Subgroup G), IsMulCommutative H → ∀ θ : H →* ℂ, θ ≠ 1 →
    ∃ b : ℝ, 0 ≤ b ∧ (∑ g : G, Slice.inducedLine H θ g * f g) / Fintype.card G = (b : ℂ)

private def abCoeff {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℂ) (θ : AddChar A ℂ) :=
  (∑ v, u v * θ (-v)) / Fintype.card A

private theorem ab_invert {A : Type*} [AddCommGroup A] [Fintype A] (f : A → ℂ) (u : A) :
    ∑ θ : AddChar A ℂ, abCoeff f θ * θ u = f u := by
  have hc : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (mul_left_inj' hc).mp
  rw [sum_mul]
  simp_rw [abCoeff, mul_right_comm _ _ (Fintype.card A : ℂ), div_mul_cancel₀ _ hc,
    sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero, mul_ite, mul_zero]
  simp

private theorem local_norm {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℂ)
    (real : (u 0).im = 0)
    (pos : ∀ θ : AddChar A ℂ, θ ≠ 0 → ∃ b : ℝ, 0 ≤ b ∧ abCoeff u θ = b) (v : A) :
    ‖u v‖ ≤ (u 0).re ∨ (Fintype.card A:ℝ)*(‖u v‖+(u 0).re) ≤ 2*∑ h, ((u 0).re-(u h).re) := by
  let Freq := {θ : AddChar A ℂ // θ ≠ 0}
  let b := fun θ : Freq => (abCoeff u θ.val).re
  have nn (θ : Freq) : 0 ≤ b θ := by obtain ⟨t,ht,H⟩ := pos θ θ.2; simpa [b,H] using ht
  have eq (θ : Freq) : abCoeff u θ.val = (b θ : ℂ) := by
    obtain ⟨t,_,H⟩ := pos θ θ.2; simp [b,H]
  have extn (g : A) : u g = abCoeff u 0 + ∑ θ : Freq, (b θ : ℂ)*θ.val g := by
    rw [← ab_invert u g]
    have h := Fintype.sum_subtype_add_sum_subtype (fun θ : AddChar A ℂ => θ = 0)
      (fun θ => abCoeff u θ * θ g)
    have hz : ((default : {θ : AddChar A ℂ // θ = 0}) : AddChar A ℂ) = 0 := Subtype.property (default : {θ : AddChar A ℂ // θ = 0})
    simpa only [Fintype.sum_unique,hz,AddChar.zero_apply,mul_one,eq] using h.symm
  have delta (g : A) : (u 0).re-(u g).re = ∑ θ : Freq, b θ*(1-(θ.val g).re) := by
    rw [extn 0,extn g]; simp [Complex.add_re,Complex.re_sum,mul_sub,sum_sub_distrib]
  have mass : ∑ h, ((u 0).re-(u h).re) = (Fintype.card A:ℝ)*∑ θ, b θ := by
    simp_rw [delta]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl; intro θ _
    have zero : ∑ h, (θ.val h).re = 0 := by
      rw [← Complex.re_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr θ.2,Complex.zero_re]
    rw [← mul_sum,sum_sub_distrib,zero]; simp [mul_comm]
  have constant : abCoeff u 0 = (((u 0).re - ∑ θ, b θ : ℝ) : ℂ) := by
    have zr : u 0 = ((u 0).re : ℂ) := Complex.ext rfl (by simpa using real)
    push_cast
    rw [← zr]
    apply eq_sub_of_add_eq
    simpa using (extn 0).symm
  have normEstimate : ‖u v‖ ≤ |(u 0).re - ∑ θ, b θ| + ∑ θ, b θ := by
    calc
      ‖u v‖ ≤ ‖abCoeff u 0‖ + ∑ θ : Freq, ‖(b θ : ℂ)*θ.val v‖ := by
        rw [extn v]
        exact (norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le ..))
      _ = _ := by
        rw [constant,Complex.norm_real,Real.norm_eq_abs]
        congr 1
        apply sum_congr rfl; intro θ _
        rw [norm_mul,θ.val.norm_apply,mul_one,Complex.norm_of_nonneg (nn θ)]
  by_cases nonneg : 0 ≤ (u 0).re - ∑ θ, b θ
  · left; rw [abs_of_nonneg nonneg] at normEstimate; linarith
  · right; rw [abs_of_neg (lt_of_not_ge nonneg)] at normEstimate
    rw [mass]
    nlinarith only [mul_le_mul_of_nonneg_left normEstimate (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]

omit [Fintype G] in
/-- Restrict to the abelian subgroup generated by the central scalars and
one element. Its index is at most half the scalar index off that subgroup. -/
private theorem adjoin_scalar (C : Subgroup G) (cen : C ≤ Subgroup.center G) (g : G) :
    IsMulCommutative (C ⊔ Subgroup.zpowers g : Subgroup G) := by
  let _ := C.normal_of_le_center cen
  apply isMulCommutative_iff.mpr
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨a,ha,u,hu,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  obtain ⟨b,hb,v,hv,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
  apply Subtype.ext
  change (a*u)*(b*v) = (b*v)*(a*u)
  have ha' := Subgroup.mem_center_iff.mp (cen ha)
  have hb' := Subgroup.mem_center_iff.mp (cen hb)
  have huv := setLike_mul_comm hu hv
  calc _ = (a*b)*(u*v) := by simp only [mul_assoc]; rw [← mul_assoc u b v,hb' u,mul_assoc]
       _ = (b*a)*(v*u) := by rw [hb' a,huv]
       _ = _ := by simp only [mul_assoc]; rw [← mul_assoc v a u,ha' v,mul_assoc]

theorem sharp_abelian_slice_norm {f : G → ℂ} (central : ∀ x g, f (x*g*x⁻¹) = f g)
    (mean : ∑ g, f g = 0) (real : (f 1).im = 0) (tests : AbelianTests f)
    (C : Subgroup G) (cen : C ≤ Subgroup.center G) (g : G) (outside : g ∉ C) :
    ‖f g‖ ≤ ((C.index:ℝ)-1)*(f 1).re := by
  let D := dualOfInductions central mean real (fun x => tests _ (Subgroup.zpowers_isMulCommutative x))
  let H : Subgroup G := C ⊔ Subgroup.zpowers g
  have comm : IsMulCommutative H := adjoin_scalar C cen g
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := isMulCommutative_iff.mp comm }
  let A := Additive H
  let U := fun h : A => f (Additive.toMul h).val
  let e : A ≃ H := Additive.toMul
  have freq (θ : AddChar A ℂ) (ne : θ ≠ 0) : ∃ b : ℝ, 0 ≤ b ∧ abCoeff U θ = (b:ℂ) := by
    let L : H →* ℂ := (-θ).toMonoidHom
    have notone : L ≠ 1 := by
      intro h; apply ne; apply neg_eq_zero.mp; ext u
      exact DFunLike.congr_fun h (e u)
    obtain ⟨b,hb,h⟩ := tests H comm L notone
    rw [induced_test H L f central] at h
    refine ⟨b,hb,?_⟩
    have term (u : A) : U u * θ (-u) = f (e u).val * L (e u) := by
      change _ = _ * (-θ) u
      rw [AddChar.neg_apply]
    unfold abCoeff
    simp_rw [term]
    rw [e.sum_comp (fun h : H => f h.val * L h),Fintype.card_congr e,h]
  have hg : g ∈ H := (show Subgroup.zpowers g ≤ H from le_sup_right) (Subgroup.mem_zpowers g)
  have estimate := local_norm U real freq (Additive.ofMul (⟨g,hg⟩ : H))
  let q := fun x : G => (f 1).re-(f x).re
  change ‖f g‖ ≤ (f 1).re ∨ (Fintype.card A:ℝ)*(‖f g‖+(f 1).re) ≤ 2*∑ x : A, q (e x).val at estimate
  rw [e.sum_comp (fun h : H => q h.val), Fintype.card_congr e] at estimate
  have sub : ∑ h : H, q h.val ≤ ∑ x : G, q x := by
    have inj : Function.Injective (fun h : H => h.val) := Subtype.val_injective
    rw [← sum_image inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => D.deficit_nonnegative x)
  have size : (Fintype.card G : ℝ) = H.index*Fintype.card H := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using H.index_mul_card.symm :
      Fintype.card G = H.index*Fintype.card H)
  have index : 2*H.index ≤ C.index := by
    rw [← Subgroup.relIndex_mul_index (show C ≤ H from le_sup_left)]
    apply Nat.mul_le_mul_right
    have hz : C.relIndex H ≠ 0 := by
      intro eq; have hidx := Subgroup.relIndex_mul_index (show C ≤ H from le_sup_left)
      rw [eq,zero_mul] at hidx; exact (Subgroup.index_ne_zero_of_finite (H := C)) hidx.symm
    have ho : C.relIndex H ≠ 1 := fun h => outside (Subgroup.relIndex_eq_one.mp h hg)
    omega
  have hi : (2:ℝ)*H.index ≤ C.index := by exact_mod_cast index
  have hp : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hsub : ∑ h : H, q h.val ≤ (H.index*Fintype.card H : ℝ)*(f 1).re := sub.trans_eq (D.total_deficit.trans (by rw [size]))
  rcases estimate with small | estimate
  · have Hpos : 1 ≤ H.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H))
    have hN : (2:ℝ) ≤ C.index := by exact_mod_cast (show 2 ≤ C.index by omega)
    linarith only [small,mul_le_mul_of_nonneg_right hN D.identity_nonnegative]
  have hnorm : ‖f g‖+(f 1).re ≤ (2*H.index)*(f 1).re := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [estimate, show 2*(∑ h : H, q h.val) ≤ 2*((H.index*Fintype.card H : ℝ)*(f 1).re) from by linarith]
  linarith only [hnorm,mul_le_mul_of_nonneg_right hi D.identity_nonnegative]

theorem abelian_slice_norm {f : G → ℂ} (central : ∀ x g, f (x*g*x⁻¹) = f g)
    (mean : ∑ g, f g = 0) (real : (f 1).im = 0) (tests : AbelianTests f)
    (C : Subgroup G) (cen : C ≤ Subgroup.center G) (g : G) (outside : g ∉ C) :
    ‖f g‖ ≤ (1+C.index)*(f 1).re := by
  have nonneg := (dualOfInductions central mean real (fun x => tests _ (Subgroup.zpowers_isMulCommutative x))).identity_nonnegative
  have h := sharp_abelian_slice_norm central mean real tests C cen g outside
  linarith only [h,nonneg]
end Analytic

namespace Analytic
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- Strict positivity on every nonzero dual functional puts a point in the
ordinary Euclidean interior, including when the coordinate space is zero. -/
theorem interior_of_strict_dual (C : PointedCone ℝ (ι → ℝ)) (r : ι → ℝ)
    (positive : ∀ l : (ι → ℝ) →ₗ[ℝ] ℝ, l ≠ 0 → (∀ x ∈ C, 0 ≤ l x) → 0 < l r) :
    r ∈ interior (C : Set (ι → ℝ)) := by
  let S := affineSpan ℝ (C : Set (ι → ℝ))
  have zeroS : (0 : ι → ℝ) ∈ S := subset_affineSpan ℝ _ C.zero_mem
  have same : (S.direction : Set (ι → ℝ)) = (S : Set (ι → ℝ)) :=
    congrArg (fun A : AffineSubspace ℝ (ι → ℝ) => (A : Set (ι → ℝ)))
      (AffineSubspace.direction_eq_self_iff_zero_mem.mpr zeroS)
  have full : S.direction = ⊤ := by
    by_contra h
    obtain ⟨l,ne,k⟩ := S.direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    have zero (x : ι → ℝ) (hx : x ∈ C) : l x = 0 := by
      apply k
      change x ∈ (S.direction : Set (ι → ℝ))
      rw [same]; exact subset_affineSpan ℝ _ hx
    have plus := positive l ne (fun x hx => (zero x hx).ge)
    have neg := positive (-l) (neg_ne_zero.mpr ne) (fun x hx => by simp [zero x hx])
    simp only [LinearMap.neg_apply] at neg
    linarith
  have allS : S = ⊤ := by
    ext x
    change x ∈ (S : Set (ι → ℝ)) ↔ True
    rw [← same,full]; simp
  by_contra outside
  obtain ⟨l,ne,maximal⟩ := geometric_hahn_banach_of_nonempty_interior_point C.convex outside
    (C.convex.interior_nonempty_iff_affineSpan_eq_top.mpr allS)
  have nr : l.toLinearMap ≠ 0 := fun h => ne (ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x)
  have polar (x : ι → ℝ) (hx : x ∈ C) : 0 ≤ (-l.toLinearMap) x := by
    change 0 ≤ -l x
    by_contra! bad
    have pos : 0 < l x := by linarith
    let t := (|l r|+1)/(l x)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have v := maximal _ (PointedCone.smul_mem C ht hx)
    rw [map_smul,smul_eq_mul,show t*l x = |l r|+1 from div_mul_cancel₀ _ pos.ne'] at v
    linarith [le_abs_self (l r)]
  have neg := positive (-l.toLinearMap) (neg_ne_zero.mpr nr) polar
  have nonneg := maximal 0 C.zero_mem
  change 0 < -l r at neg
  simpa using nonneg.trans_lt (by linarith : l r < 0)

variable {G : Type*} [Group G] [Fintype G]
local instance cyclicTopology (x : G) : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup

/-- The true integral multiplicity of a nontrivial character on a cyclic restriction. -/
theorem integral_restriction {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x : G) (θ : Frequency x) :
    ∃ b : ℕ, coefficient ρ.character x θ.val = (b : ℂ) := by
  let H := Subgroup.zpowers x
  let τ : Representation ℂ H V := ρ.comp (Subgroup.zpowers x).subtype
  let χ : Representation ℂ H ℂ := (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp θ.val.toMonoidHom
  let _ : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  have line (a : H) : χ.character a = θ.val (Additive.ofMul a) := by
    change LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) _) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.trace_one]
    simp; rfl
  refine ⟨Module.finrank ℂ (Representation.IntertwiningMap χ τ),?_⟩
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank χ τ]
  let e : Cyclic x ≃ H := Additive.toMul
  rw [← e.sum_comp (fun a => τ.character a * χ.character a⁻¹)]
  unfold coefficient
  simp only [line,div_eq_inv_mul,Fintype.card_congr e,Fintype.card_eq_nat_card]
  rfl

variable (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)] (ρ : (i : ι) → Representation ℂ G (V i))

/-- By cyclic reciprocity, these are precisely the coordinates of the induced
nontrivial linear characters on the chosen irreducible basis. -/
def cyclicColumn (p : (x : G) × Frequency x) (i : ι) : ℝ :=
  (coefficient (ρ i).character p.1 p.2.val).re

def entireCyclicCone : PointedCone ℝ (ι → ℝ) :=
  PointedCone.hull ℝ (Set.range (cyclicColumn V ρ))

private theorem coefficient_class_sum (w : ι → ℝ) (x : G) (θ : Frequency x) :
    coefficient (classSum V ρ w) x θ.val =
      ((∑ i, w i * cyclicColumn V ρ ⟨x,θ⟩ i : ℝ) : ℂ) := by
  have real (i : ι) : ((cyclicColumn V ρ ⟨x,θ⟩ i : ℝ) : ℂ) = coefficient (ρ i).character x θ.val := by
    obtain ⟨b,eq⟩ := integral_restriction (ρ i) x θ
    simp [cyclicColumn,eq]
  push_cast
  simp_rw [real]
  unfold coefficient classSum
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm,sum_div]
  apply sum_congr rfl; intro i _
  rw [← mul_sum,mul_div_assoc]

/-- The multiplicities of reg − 1 in every family of distinct nontrivial
irreducibles form an interior point of the actual span by nonnegative scalars. -/
theorem regular_mem_interior [∀ i, (ρ i).IsIrreducible]
    (distinct : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    (mean : ∀ i, ∑ g, (ρ i).character g = 0) :
    (fun i => (Module.finrank ℂ (V i) : ℝ)) ∈ interior (entireCyclicCone V ρ : Set (ι → ℝ)) := by
  apply interior_of_strict_dual
  intro l ne polar
  let w := fun i => l (Pi.single i 1)
  have rep (u : ι → ℝ) : l u = ∑ i, w i*u i := by
    have eq (i : ι) : u i • Pi.single i (1:ℝ) = Pi.single i (u i) := by
      ext j; by_cases h : j=i <;> simp [h]
    conv_lhs => rw [← univ_sum_single u]
    rw [map_sum]; simp_rw [← eq,map_smul,smul_eq_mul]; simp [w,mul_comm]
  have cert (x : G) (θ : Frequency x) : 0 ≤ ∑ i, w i * cyclicColumn V ρ ⟨x,θ⟩ i := by
    rw [← rep]
    apply polar
    change cyclicColumn V ρ ⟨x,θ⟩ ∈ PointedCone.hull ℝ (Set.range (cyclicColumn V ρ))
    exact Submodule.subset_span ⟨⟨x,θ⟩,rfl⟩
  let f := classSum V ρ w
  have m : ∑ g, f g = 0 := by unfold f classSum; rw [sum_comm]; simp [← mul_sum,mean]
  have identity : (f 1).im = 0 := by simp [f,classSum,Complex.im_sum,Complex.mul_im]
  let D := dualOfCoefficients f m identity
    (fun x θ => by rw [coefficient_class_sum]; simp)
    (fun x θ => by rw [coefficient_class_sum]; simpa using cert x θ)
  have R : l (fun i => (Module.finrank ℂ (V i) : ℝ)) = (f 1).re := by
    rw [rep]; simp [f,classSum,Complex.re_sum,Complex.mul_re]
  rw [R]; apply lt_of_le_of_ne D.identity_nonnegative
  intro zero
  have z := D.vanishes_of_identity_zero (Complex.ext zero.symm identity)
  have wz (j : ι) : w j = 0 := by
    have h := recover_order_coordinates V ρ distinct w j
    change _ * (∑ g, f g * _) = _ at h
    rw [z] at h; simpa using h.symm
  apply ne; apply LinearMap.ext; intro u
  rw [rep]; simp [wz]
end Analytic

namespace Slice
open Finset
open scoped Classical ComplexConjugate
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- On the faithful image, true induced-character tests on abelian subgroups
imply the margin on every scalar-character slice. -/
theorem image_abelian_threshold (ρ : Representation ℂ G V) (n : 0 < Module.finrank ℂ V) :
    let σ := imageRep ρ
    let C := scalarGroup σ
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ g ∉ C, ∀ d : ℕ, ‖(σ.character g/(Module.finrank ℂ V : ℂ))^d‖ ≤ γ^d) ∧
      ∀ d : ℕ, ∀ f : ρ.asGroupHom.range → ℂ,
        (∀ x g, f (x*g*x⁻¹) = f g) → (∑ g, f g) = 0 → (f 1).im = 0 →
        Analytic.AbelianTests f → (∀ c : C, f c.val = (scalarCharacter σ n c : ℂ)^d*f 1) →
        (Fintype.card C:ℝ)*(f 1).re*(1-((C.index:ℝ)^2-1)*γ^d)/Fintype.card ρ.asGroupHom.range ≤
          pairing (project fun g => (σ.character g/(Module.finrank ℂ V : ℂ))^d) f ∧
        (((C.index:ℝ)^2-1)*γ^d ≤ 1 →
          0 ≤ pairing (project fun g => (σ.character g/(Module.finrank ℂ V : ℂ))^d) f) := by
  let σ := imageRep ρ
  let C := scalarGroup σ
  have cen := (faithful_scalars (imageRep_injective ρ) n).2
  obtain ⟨γ,hγ,lt,gap⟩ := uniform_scalar_gap σ n C (fun g => (exact_scalar_group σ n g).mpr)
  refine ⟨γ,hγ,lt,fun g hg d => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (gap g hg) d,?_⟩
  intro d f central mean real tests scalar
  have onC (g) (hg : g ∈ C) :
      ((σ.character g/(Module.finrank ℂ V : ℂ))^d * conj (f g)).re = (f 1).re := by
    let c : C := ⟨g,hg⟩
    have v : σ.character g/(Module.finrank ℂ V : ℂ) = (scalarCharacter σ n c : ℂ) := by
      unfold Representation.character
      rw [show σ g = (scalarCharacter σ n c : ℂ) • 1 from c.property.choose_spec,
        map_smul, LinearMap.trace_one, smul_eq_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n.ne')]
    rw [v,scalar c,map_mul,←mul_assoc,Complex.mul_conj',norm_pow,Circle.norm_coe]
    simp
  have off := Analytic.abelian_slice_norm central mean real tests C cen
  have pos := (Analytic.dualOfInductions central mean real
    (fun x => tests _ (Subgroup.zpowers_isMulCommutative x))).identity_nonnegative
  have h := faithful_image_margin C σ.character f (Module.finrank ℂ V) γ d mean
    (by push_cast; exact onC) (by push_cast; exact gap) hγ off
  push_cast at h
  exact ⟨h,fun hd => (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) pos) (sub_nonneg.mpr hd)) (Nat.cast_nonneg _)).trans h⟩
/-- On the matching nonzero scalar slice, the closed threshold already gives
strict positivity, even when the original trace gap is attained. -/
theorem positive_faithful_slice (ρ : Representation ℂ G V) (n : 0 < Module.finrank ℂ V) :
    let σ := imageRep ρ
    let C := scalarGroup σ
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ g ∉ C, ∀ d : ℕ, ‖(σ.character g/(Module.finrank ℂ V : ℂ))^d‖ ≤ γ^d) ∧
      ∀ d : ℕ, ∀ f : ρ.asGroupHom.range → ℂ,
        (∀ x g, f (x*g*x⁻¹) = f g) → (∑ g, f g) = 0 → (f 1).im = 0 →
        Analytic.AbelianTests f → (∀ c : C, f c.val = (scalarCharacter σ n c : ℂ)^d*f 1) →
        f ≠ 0 → ((C.index:ℝ)^2-1)*γ^d ≤ 1 →
          0 < pairing (project fun g => (σ.character g/(Module.finrank ℂ V : ℂ))^d) f := by
  let σ := imageRep ρ
  let C := scalarGroup σ
  have cen := (faithful_scalars (imageRep_injective ρ) n).2
  obtain ⟨γ,hγ,lt,gap⟩ := uniform_scalar_gap σ n C (fun g => (exact_scalar_group σ n g).mpr)
  refine ⟨γ,hγ,lt,fun g hg d => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (gap g hg) d,?_⟩
  intro d f central mean real tests scalar nonzero threshold
  have onC (g) (hg : g ∈ C) :
      ((σ.character g/(Module.finrank ℂ V : ℂ))^d * conj (f g)).re = (f 1).re := by
    let c : C := ⟨g,hg⟩
    have v : σ.character g/(Module.finrank ℂ V : ℂ) = (scalarCharacter σ n c : ℂ) := by
      unfold Representation.character
      rw [show σ g = (scalarCharacter σ n c : ℂ) • 1 from c.property.choose_spec,
        map_smul, LinearMap.trace_one, smul_eq_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n.ne')]
    rw [v,scalar c,map_mul,←mul_assoc,Complex.mul_conj',norm_pow,Circle.norm_coe]
    simp
  let D := Analytic.dualOfInductions central mean real
    (fun x => tests _ (Subgroup.zpowers_isMulCommutative x))
  have positive : 0 < (f 1).re := lt_of_le_of_ne D.identity_nonnegative (fun eq =>
    nonzero (D.vanishes_of_identity_zero (Complex.ext eq.symm real)))
  have off := Analytic.sharp_abelian_slice_norm central mean real tests C cen
  have h := scalar_sum_margin C σ.character f (Module.finrank ℂ V) γ ((C.index:ℝ)-1) d mean
    (by push_cast; exact onC) (by push_cast; exact gap) hγ off
  push_cast at h
  have strict : ((C.index:ℝ)-1)*((C.index:ℝ)-1)*γ^d < 1 := by
    by_cases one : C.index = 1
    · simp [one]
    have posIndex : 0 < C.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := C))
    have gt : (1:ℝ) < C.index := by exact_mod_cast (show 1 < C.index by omega)
    rcases (pow_nonneg hγ d).eq_or_lt with zero | pos
    · simp [← zero]
    · apply lt_of_lt_of_le _ threshold
      exact mul_lt_mul_of_pos_right (by nlinarith only [gt]) pos
  exact (div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) positive) (sub_pos.mpr strict))
    (Nat.cast_pos.mpr Fintype.card_pos)).trans_le h
end Slice

namespace Analytic
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [Group G] [Fintype G]

private def avg {A : Type*} [Fintype A] (f : A → ℂ) : ℂ := (∑ a, f a)/Fintype.card A

private theorem avg_mulLine {A : Type*} [Group A] [Fintype A] (L : A →* ℂ) :
    avg L = if L = 1 then 1 else 0 := by
  split_ifs with h
  · simp [avg,h]
  · obtain ⟨a,ha⟩ : ∃ a, L a ≠ 1 := not_forall.mp (fun h' => h (MonoidHom.ext h'))
    have perm := Equiv.sum_comp (Equiv.mulLeft a) (fun x => L x)
    have eq : L a * (∑ x, L x) = ∑ x, L x := by simpa [← mul_sum] using perm
    have zero : ∑ x, L x = 0 := by
      by_contra ne; exact ha (mul_right_cancel₀ ne (eq.trans (one_mul _).symm))
    simp [avg,zero]

private theorem avg_weight_sum {A ι : Type*} [Fintype A] [Fintype ι] (z : ι → ℂ) (v : ι → A → ℂ) :
    avg (fun a => ∑ i, z i*v i a) = ∑ i, z i*avg (v i) := by
  unfold avg; rw [sum_comm,sum_div]; simp only [← mul_sum,mul_div_assoc]

/-- Select the ω-isotypic part along the scalar subgroup. -/
def selectScalar (C : Subgroup G) (ω : C →* Circle) (f : G → ℂ) (g : G) :=
  avg (fun c : C => ((ω c : ℂ))⁻¹ * f (c.val*g))

private theorem shift_right (C : Subgroup G) (ω : C →* Circle) (f : G → ℂ) (c : C) (g : G) :
    selectScalar C ω f (c.val*g) = (ω c:ℂ) * selectScalar C ω f g := by
  have eq (j : C) : (ω j : ℂ)⁻¹*f (j.val*(c.val*g)) =
      (ω c : ℂ)*((ω (j*c):ℂ)⁻¹*f ((j*c).val*g)) := by
    rw [map_mul,Circle.coe_mul,Subgroup.coe_mul,mul_assoc (j:G)]
    field_simp
  unfold selectScalar avg
  simp_rw [eq]
  rw [← mul_sum, mul_div_assoc]
  congr 2
  exact Equiv.sum_comp (Equiv.mulRight c) (fun j : C => (ω j:ℂ)⁻¹*f (j.val*g))

private theorem avg_sum_shift (C : Subgroup G) (ω : C →* Circle) (f : G → ℂ) (mean : ∑ g, f g = 0) :
    ∑ g, selectScalar C ω f g = 0 := by
  unfold selectScalar avg
  rw [← sum_div,sum_comm]
  simp_rw [← mul_sum,show ∀ c : C, ∑ g, f (c.val*g) = ∑ g, f g from
    fun c => Equiv.sum_comp (Equiv.mulLeft c.val) f,mean,mul_zero,sum_const_zero,zero_div]

private theorem select_central (C : Subgroup G) (cen : C ≤ Subgroup.center G)
    (ω : C →* Circle) (f : G → ℂ) (central : ∀ x g, f (x*g*x⁻¹) = f g) :
    ∀ x g, selectScalar C ω f (x*g*x⁻¹) = selectScalar C ω f g := by
  intro x g
  unfold selectScalar avg
  congr 1
  apply sum_congr rfl; intro c _
  change _ * f (c.val*(x*g*x⁻¹)) = _ * f (c.val*g)
  rw [show c.val*(x*g*x⁻¹) = x*(c.val*g)*x⁻¹ by
    rw [← mul_assoc,← mul_assoc,← Subgroup.mem_center_iff.mp (cen c.property) x]; group,central]

private def inverseLine {A : Type*} [Group A] (ω : A →* Circle) : A →* ℂ :=
  Circle.coeHom.comp (ω⁻¹)

omit [Fintype G] in
private theorem extend_abelian (C H : Subgroup G) (cen : C ≤ Subgroup.center G)
    (comm : IsMulCommutative H) : IsMulCommutative (C ⊔ H : Subgroup G) := by
  let _ := C.normal_of_le_center cen
  let _ := comm
  apply isMulCommutative_iff.mpr
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨a,ha,u,hu,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  obtain ⟨b,hb,v,hv,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
  apply Subtype.ext
  change (a*u)*(b*v) = (b*v)*(a*u)
  have ha' := Subgroup.mem_center_iff.mp (cen ha)
  have hb' := Subgroup.mem_center_iff.mp (cen hb)
  calc _ = (a*b)*(u*v) := by simp only [mul_assoc]; rw [← mul_assoc u b v,hb' u,mul_assoc]
       _ = (b*a)*(v*u) := by rw [hb' a,setLike_mul_comm hu hv]
       _ = _ := by simp only [mul_assoc]; rw [← mul_assoc v a u,ha' v,mul_assoc]

private theorem choose_on_line {A ι : Type*} [Group A] [Fintype ι] (ψ : ι → A →* ℂ)
    (C H : Subgroup G) (ω : C →* Circle) (θ : H →* ℂ) (u : A → ℂ) (a : C →* A) (b : H →* A)
    (X : ι → ℂ)
    (decomp : ∀ k, u k = ∑ χ, X χ * ψ χ k) :
    avg (fun h : H => avg (fun c : C => (inverseLine ω c) * u (a c * b h)) * θ h) =
      ∑ χ : ι, (X χ * (if inverseLine ω * (ψ χ).comp a = 1 then 1 else 0)) *
        (if (ψ χ).comp b * θ = 1 then 1 else 0) := by
  have inside (h : H) : avg (fun c : C => inverseLine ω c * u (a c*b h)) =
    ∑ χ : ι, (X χ * (if inverseLine ω * (ψ χ).comp a = 1 then 1 else 0)) *
      ψ χ (b h) := by
    have e : (fun c : C => inverseLine ω c * u (a c*b h)) =
        fun c => ∑ χ : ι, (X χ * ψ χ (b h)) *
          ((inverseLine ω * (ψ χ).comp a) c) := by
      funext c; rw [decomp,mul_sum]
      apply sum_congr rfl; intro χ _
      change _ * (_ * ψ χ (a c*b h)) = _
      rw [map_mul]; simp only [MonoidHom.mul_apply,MonoidHom.comp_apply]; ring
    rw [e,avg_weight_sum]
    apply sum_congr rfl; intro χ _
    rw [avg_mulLine]; ring
  let Z := fun i => X i * (if inverseLine ω * (ψ i).comp a = 1 then 1 else 0)
  simp_rw [inside,sum_mul]
  change avg (fun h : H => ∑ i, (Z i * ψ i (b h))*θ h) = _
  simp_rw [mul_assoc (Z _) _ _]
  change avg (fun h => ∑ χ : ι,
    (X χ * (if inverseLine ω * (ψ χ).comp a = 1 then 1 else 0)) *
      (((ψ χ).comp b * θ) h)) = _
  rw [avg_weight_sum]; simp_rw [avg_mulLine]

end Analytic

namespace Analytic
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [Group G] [Fintype G]

private def asLine {A : Type*} [CommGroup A] (χ : AddChar (Additive A) ℂ) : A →* ℂ where
  toFun k := χ (Additive.ofMul k)
  map_one' := χ.map_zero_eq_one
  map_mul' x y := χ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)

private theorem coeff_from_tests {f : G → ℂ} (central : ∀ x g, f (x*g*x⁻¹) = f g)
    (tests : AbelianTests f) (H : Subgroup G) (comm : IsMulCommutative H)
    (A : Type*) [CommGroup A] [Fintype A] (e : A ≃* H) (χ : AddChar (Additive A) ℂ) (ne : χ ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ abCoeff (fun x : Additive A => f (e (Additive.toMul x)).val) χ = r := by
  let L := (asLine (-χ)).comp e.symm.toMonoidHom
  have hn : L ≠ 1 := by
    intro one
    apply ne; apply neg_eq_zero.mp; ext x
    have H := DFunLike.congr_fun one (e (Additive.toMul x))
    simpa [L,asLine] using H
  obtain ⟨r,hr,eq⟩ := tests H comm L hn
  rw [induced_test H L f central] at eq
  let E : Additive A ≃ H := Additive.toMul.trans e.toEquiv
  have term (x : Additive A) : f (e (Additive.toMul x)).val*χ (-x) = f (E x).val * L (E x) := by
    simp [E,L,asLine,AddChar.neg_apply]
  refine ⟨r,hr,?_⟩
  unfold abCoeff; simp_rw [term]
  rw [E.sum_comp (fun h : H => f h.val * L h),Fintype.card_congr E,eq]

theorem projected_dual_tests (C : Subgroup G) (cen : C ≤ Subgroup.center G) (ω : C →* Circle)
    (f : G → ℂ) (central : ∀ x g, f (x*g*x⁻¹) = f g) (tests : AbelianTests f) :
    AbelianTests (selectScalar C ω f) := by
  intro H hc θ nt
  let K := C ⊔ H
  have comm : IsMulCommutative K := extend_abelian C H cen hc
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := isMulCommutative_iff.mp comm }
  let a : C →* K := Subgroup.inclusion le_sup_left
  let b : H →* K := Subgroup.inclusion le_sup_right
  let U := fun k : K => f k.val
  let X := abCoeff (fun x : Additive K => U (Additive.toMul x))
  have invert (k : K) : U k = ∑ χ, X χ * asLine χ k := (ab_invert _ (Additive.ofMul k)).symm
  let Q := fun χ : AddChar (Additive K) ℂ =>
    (X χ * (if inverseLine ω * (asLine χ).comp a = 1 then 1 else 0)) *
      (if (asLine χ).comp b * θ = 1 then 1 else 0)
  have weights (χ : AddChar (Additive K) ℂ) : 0 ≤ (Q χ).re ∧ (Q χ).im = 0 := by
    by_cases hn : χ = 0
    · subst χ
      have triv : (asLine (0 : AddChar (Additive K) ℂ)).comp b = 1 := by ext; rfl
      simp [Q,triv,nt]
    · obtain ⟨r,hr,eq⟩ := coeff_from_tests central tests K comm K (MulEquiv.refl K) χ hn
      change X χ = (r:ℂ) at eq
      dsimp only [Q]; rw [eq]
      split_ifs <;> simp_all
  have identity := choose_on_line asLine C H ω θ U a b X invert
  rw [induced_test H θ _ (select_central C cen ω f central)]
  refine ⟨∑ χ, (Q χ).re,sum_nonneg (fun χ _ => (weights χ).1),?_⟩
  change avg (fun h : H => avg (fun c : C => inverseLine ω c * U (a c * b h)) * θ h) = _
  rw [identity]
  change ∑ χ, Q χ = (↑(∑ χ, (Q χ).re):ℂ)
  apply Complex.ext
  · simp [Complex.re_sum]
  · simp [Complex.im_sum,fun χ => (weights χ).2]

/-- Each finite-group real virtual character satisfies this inverse-conjugacy
law. It ensures reality of the identity of the selected central slice. -/
theorem selected_degree_real (C : Subgroup G) (ω : C →* Circle) (f : G → ℂ)
    (hermitian : ∀ g, conj (f g) = f g⁻¹) : (selectScalar C ω f 1).im = 0 := by
  have eq : conj (selectScalar C ω f 1) = selectScalar C ω f 1 := by
    unfold selectScalar avg; simp only [mul_one,map_div₀,map_sum,map_natCast,map_mul,hermitian]
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv C) (fun c : C => (ω c:ℂ)⁻¹*f c.val)]
    apply sum_congr rfl; intro c _
    change conj ((ω c:ℂ)⁻¹)*f c.val⁻¹ = (ω (c⁻¹):ℂ)⁻¹ * f c.val⁻¹
    rw [map_inv₀,map_inv,Circle.coe_inv,← Circle.coe_inv_eq_conj (ω c),Circle.coe_inv]
  have h := congrArg Complex.im eq
  simp at h; linarith

theorem select_pairing (C : Subgroup G) (ω : C →* Circle) (v f : G → ℂ)
    (equiv : ∀ c : C, ∀ g, v (c.val*g) = (ω c:ℂ)*v g) :
    Slice.pairing v (selectScalar C ω f) = Slice.pairing v f := by
  have one (c : C) : conj ((ω c:ℂ)⁻¹) = (ω c:ℂ) := by
    rw [map_inv₀,← Circle.coe_inv_eq_conj (ω c),Circle.coe_inv,inv_inv]
  have eq (c : C) (g : G) : v g * (conj ((ω c:ℂ)⁻¹)*conj (f (c.val*g))) =
      v (c.val*g) * conj (f (c.val*g)) := by rw [equiv,one]; ring
  have sums : (∑ g, v g * conj (selectScalar C ω f g)) = ∑ g, v g * conj (f g) := by
    simp only [selectScalar,avg,map_div₀,map_natCast,map_sum,map_mul,← mul_div_assoc,mul_sum,eq]
    rw [← sum_div,sum_comm]
    have perm (c : C) : (∑ g, v (c.val*g)*conj (f (c.val*g))) = ∑ g, v g*conj (f g) :=
      Equiv.sum_comp (Equiv.mulLeft c.val) (fun g => v g*conj (f g))
    simp_rw [perm]; simp
  simp only [Slice.pairing, ← Complex.re_sum,sums]
end Analytic

namespace Analytic
open scoped Classical ComplexConjugate
open Finset
variable {G : Type*} [Group G] [Fintype G]

theorem cyclic_hermitian {f : G → ℂ} (D : CyclicDual f) (x : G) : conj (f x) = f x⁻¹ := by
  let u : Cyclic x := Additive.ofMul ⟨x,Subgroup.mem_zpowers x⟩
  let _ : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup
  change conj (f (cyclicValue u)) = f (cyclicValue (-u))
  rw [D.expansion,D.expansion]
  simp only [map_add,map_sum,map_mul,Complex.conj_ofReal]
  congr 1; apply sum_congr rfl; intro θ _; rw [θ.val.map_neg_eq_conj]

/-- Pairing at a strict threshold is positive on a dual vector of positive
degree in the selected scalar slice. The closed threshold allows equality. -/
theorem strict_margin {F : Type*} [Group F] [Fintype F] (C : Subgroup F)
    (χ f : F → ℂ) (n γ : ℝ) (d : ℕ) (mean : ∑ g,f g = 0) (positive : 0 < (f 1).re)
    (scalar : ∀ g ∈ C, ((χ g/(n:ℂ))^d * conj (f g)).re = (f 1).re)
    (gap : ∀ g ∉ C, ‖χ g/(n:ℂ)‖ ≤ γ) (hγ : 0 ≤ γ)
    (off : ∀ g ∉ C, ‖f g‖ ≤ (1+C.index)*(f 1).re) (threshold : ((C.index:ℝ)^2-1)*γ^d < 1) :
    0 < Slice.pairing (Slice.project fun g => (χ g/(n:ℂ))^d) f :=
  (div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) positive) (sub_pos.mpr threshold))
    (Nat.cast_pos.mpr Fintype.card_pos)).trans_le
    (Slice.faithful_image_margin C χ f n γ d mean scalar gap hγ off)

open NumberField IsDedekindDomain ArtinHolomorphy.ArtinLSeries
/-- The archive Euler factor specializes on a scalar Frobenius by the exact
rank of its inertia-invariant space, with arbitrary reducible coefficients. -/
theorem scalar_frobenius_factor {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ)
    (factor : IsEulerFactor ρ v P) :
    P 0 = 1 ∧ ∃ (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L), Q.IsPrime ∧
      Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧ IsFrobeniusAt v σ Q ∧
      ∀ a : ℂ, ρ σ = a • 1 → ∀ z : ℂ, P z = (1-z*a)^Module.finrank ℂ (inertiaInvariants ρ Q) := by
  obtain ⟨Q,prime,above,σ,frob,A,acts,det⟩ := factor
  refine ⟨by simp [det],Q,σ,prime,above,frob,?_⟩
  intro a scalar z
  have eq : A = a • 1 := by
    apply LinearMap.ext; intro x; apply Subtype.ext; rw [acts,scalar]; rfl
  rw [det,eq]
  have h : (1 : Module.End ℂ (inertiaInvariants ρ Q)) - z • (a • 1) = (1-z*a) • 1 := by
    simpa only [one_smul,smul_smul] using (sub_smul (1:ℂ) (z*a) (1 : Module.End ℂ (inertiaInvariants ρ Q))).symm
  rw [h,LinearMap.det_smul]; simp
end Analytic

namespace Analytic
open Finset
open scoped Classical ComplexConjugate
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Full dual test with no compatibility hypothesis on the input class
function. The proof selects its central character and transfers the original
pairing to that slice. Equality at the threshold gives a nonnegative pairing. -/
theorem all_abelian_image_tests (ρ : Representation ℂ G V) (n : 0 < Module.finrank ℂ V) :
    let σ := Slice.imageRep ρ
    let C := Slice.scalarGroup σ
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ g ∉ C, ∀ d : ℕ, ‖(σ.character g/(Module.finrank ℂ V : ℂ))^d‖ ≤ γ^d) ∧
      ∀ d : ℕ, ((C.index:ℝ)^2-1)*γ^d ≤ 1 → ∀ f : ρ.asGroupHom.range → ℂ,
        (∀ x g, f (x*g*x⁻¹) = f g) → (f 1).im = 0 →
        ∑ g, f g = 0 → AbelianTests f →
          0 ≤ Slice.pairing (Slice.project fun g => (σ.character g/(Module.finrank ℂ V : ℂ))^d) f := by
  let σ := Slice.imageRep ρ
  let C := Slice.scalarGroup σ
  let phase := Slice.scalarCharacter σ n
  have cen := (Slice.faithful_scalars (Slice.imageRep_injective ρ) n).2
  obtain ⟨γ,hγ,lt,gap,estimate⟩ := Slice.image_abelian_threshold ρ n
  refine ⟨γ,hγ,lt,gap,?_⟩
  intro d hd f central real mean tests
  have herm := cyclic_hermitian (dualOfInductions central mean real
    (fun x => tests _ (Subgroup.zpowers_isMulCommutative x)))
  let ω : C →* Circle := phase^d
  let v := fun g => (σ.character g/(Module.finrank ℂ V : ℂ))^d
  have equiv (c : C) (g) : v (c.val*g) = (ω c:ℂ)*v g := by
    have scal : σ c.val = (phase c:ℂ) • 1 := c.property.choose_spec
    have h : σ.character (c.val*g) = (phase c:ℂ)*σ.character g := by
      simp only [Representation.character,map_mul,scal,Algebra.smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
    simp only [v,h,ω,MonoidHom.pow_apply,Circle.coe_pow, mul_div_assoc,mul_pow]
  have mean' := avg_sum_shift C ω f mean
  have on (c : C) : selectScalar C ω f c.val = (phase c:ℂ)^d*selectScalar C ω f 1 := by
    simpa [ω] using shift_right C ω f c 1
  have dual := projected_dual_tests C cen ω f central tests
  have h := (estimate d _ (select_central C cen ω f central) mean' (selected_degree_real C ω f herm) dual on).2 hd
  change 0 ≤ Slice.pairing (Slice.project v) (selectScalar C ω f) at h
  rw [Slice.projected_pairing _ _ mean',select_pairing C ω v f equiv] at h
  rwa [Slice.projected_pairing _ _ mean]
end Analytic

namespace Slice
open Finset
open scoped ComplexConjugate
/-- Even the faithful sign line on its own image has zero reduced square.
This is a nonzero test vector at a degree satisfying the closed threshold. -/
theorem sign_image_even_boundary :
    let χ : ℤˣ → ℂ := fun g => (g.val : ℂ)
    χ ≠ 0 ∧ ((⊤ : Subgroup ℤˣ).index^2 - 1 : ℝ)*(0:ℝ)^2 ≤ 1 ∧
      project (fun g => χ g^2) = 0 ∧ pairing (project fun g => χ g^2) χ = 0 := by
  dsimp only
  have sq (g : ℤˣ) : (g.val : ℂ)^2 = 1 := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> norm_num
  have pr : project (fun g : ℤˣ => (g.val : ℂ)^2) = 0 := by
    funext g
    simp [project,sq]
  exact ⟨fun h => (one_ne_zero : (1:ℂ) ≠ 0) (by simpa using congrFun h 1),by norm_num,pr,by rw [pr]; simp [pairing]⟩
end Slice

namespace Analytic
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Fintype G]

theorem linear_character_tests (χ : G →* ℂ) : AbelianTests (fun g => χ g) := by
  intro H _ θ _
  let ψ : H →* ℂ := χ.comp H.subtype * θ
  have central : ∀ x g : G, χ (x*g*x⁻¹) = χ g := by
    intro x g
    calc χ (x*g*x⁻¹) = χ g * (χ x * χ x⁻¹) := by simp only [map_mul]; ring
         _ = χ g := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
  rw [induced_test H θ _ central]
  change ∃ b : ℝ, 0 ≤ b ∧ avg ψ = (b:ℂ)
  rw [avg_mulLine]; split_ifs
  · exact ⟨1,by norm_num,by norm_num⟩
  · exact ⟨0,le_rfl,by norm_num⟩

theorem faithful_sign_zero_pair :
    ∃ f : ℤˣ → ℂ, f ≠ 0 ∧ (∑ g, f g) = 0 ∧ AbelianTests f ∧
      Slice.pairing (Slice.project fun g => (g.val : ℂ)^2) f = 0 := by
  let χ : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
  have h : χ ≠ 1 := by
    intro h
    have e := DFunLike.congr_fun h (-1)
    norm_num [χ] at e
  have H : avg χ = 0 := by simpa [h] using avg_mulLine χ
  have z : ∑ g, χ g = 0 := (div_eq_zero_iff.mp H).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact ⟨χ,Slice.sign_image_even_boundary.1,z,linear_character_tests χ,Slice.sign_image_even_boundary.2.2.2⟩
end Analytic

namespace Icosahedral
open Matrix
abbrev Row := Fin 5 → ℝ

/-- Tensor multiplication on the ordered basis 1, 3a, 3b, 4, 5. Each entry acts
on the dual order vector, so its first coordinate tests the tensor word. -/

def step {R : Type*} [Ring R] (i : Fin 4) (w : Fin 5 → R) : Fin 5 → R :=
  ![![w 1, w 0 + w 1 + w 4, w 3 + w 4, w 2 + w 3 + w 4, w 1 + w 2 + w 3 + w 4], ![w 2, w 3 + w 4, w 0 + w 2 + w 4, w 1 + w 3 + w 4, w 1 + w 2 + w 3 + w 4], ![w 3, w 2 + w 3 + w 4, w 1 + w 3 + w 4, w 0 + w 1 + w 2 + w 3 + w 4, w 1 + w 2 + w 3 + 2 * w 4], ![w 4, w 1 + w 2 + w 3 + w 4, w 1 + w 2 + w 3 + w 4, w 1 + w 2 + w 3 + 2 * w 4, w 0 + w 1 + w 2 + 2 * w 3 + 2 * w 4]] i

def powerOrder (i : Fin 4) (w : Row) : ℕ → Row
  | 0 => w
  | n + 1 => step i (powerOrder i w n)

def cutoff (entire : Bool) (i : Fin 4) : ℕ :=
  if entire then ![4, 4, 2, 1] i else ![4, 4, 1, 1] i

def safeDual (w : Row) : Prop :=
  w 0 = 0 ∧
  0 ≤ w 4 ∧
  0 ≤ w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2 ∧
  0 ≤ w 1 + w 2 + w 3

def safeColumns (w : Row) : Prop :=
  w 0 = 0 ∧
  0 ≤ w 4 ∧
  0 ≤ w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2 ∧
  0 ≤ w 1 + w 2 + w 3 ∧
  0 ≤ w 1 + w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2 + w 3 + 2 * w 4 ∧
  0 ≤ 2 * w 1 + 2 * w 2 + 2 * w 3 + 2 * w 4

theorem safe_all_columns (w : Row) : safeDual w ↔ safeColumns w := by
  unfold safeDual safeColumns
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    repeat' apply And.intro
    all_goals linarith


def projDual (w : Row) : Prop :=
  w 0 = 0 ∧
  0 ≤ w 4 ∧
  0 ≤ w 3 ∧
  0 ≤ w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2

def projColumns (w : Row) : Prop :=
  w 0 = 0 ∧
  0 ≤ w 4 ∧
  0 ≤ w 3 ∧
  0 ≤ w 3 + w 4 ∧
  0 ≤ w 3 + 2 * w 4 ∧
  0 ≤ w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2 ∧
  0 ≤ w 1 + w 2 + w 4 ∧
  0 ≤ w 1 + w 2 + w 3 ∧
  0 ≤ w 1 + w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2 + w 3 + 2 * w 4 ∧
  0 ≤ w 1 + w 2 + 2 * w 3 + w 4 ∧
  0 ≤ w 1 + w 2 + 2 * w 3 + 3 * w 4 ∧
  0 ≤ 2 * w 1 + 2 * w 2 + 2 * w 3 + 2 * w 4 ∧
  0 ≤ 3 * w 1 + 3 * w 2 + 4 * w 3 + 5 * w 4

theorem proj_all_columns (w : Row) : projDual w ↔ projColumns w := by
  unfold projDual projColumns
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    repeat' apply And.intro
    all_goals linarith


def Dual (entire : Bool) (w : Row) := if entire then safeDual w else projDual w

private theorem step_nonneg (i : Fin 4) (w : Row) (h : ∀ j, 0 ≤ w j) :
    ∀ j, 0 ≤ step i w j := by
  intro j; fin_cases i <;> fin_cases j <;> simp [step] <;> linarith [h 0, h 1, h 2, h 3, h 4]

private theorem tail_base (e : Bool) (i : Fin 4) (w : Row) (h : Dual e w) :
    ∀ j, 0 ≤ powerOrder i w (cutoff e i) j := by
  cases e <;> fin_cases i <;> intro j <;> fin_cases j <;>
    simp [Dual, safeDual, projDual] at h <;>
    rcases h with ⟨h0,h1,h2,h3,h4,h5⟩ <;>
    norm_num [powerOrder, step, cutoff] <;> linarith

theorem power_tail (e : Bool) (i : Fin 4) (w : Row) (h : Dual e w)
    {d : ℕ} (hd : cutoff e i ≤ d) : ∀ j, 0 ≤ powerOrder i w d j := by
  induction d, hd using Nat.le_induction with
  | base => exact tail_base e i w h
  | succ n _ ih => exact step_nonneg i _ ih


private theorem predecessor (e : Bool) (i : Fin 4) (h : 1 < cutoff e i) :
    ∃ w, Dual e w ∧ powerOrder i w (cutoff e i - 1) 0 < 0 := by
  cases e <;> fin_cases i

  · refine ⟨![0, -1, 1, 1, 0], ?_⟩
    norm_num [Dual, projDual, cutoff, powerOrder, step]

  · refine ⟨![0, 1, -1, 1, 0], ?_⟩
    norm_num [Dual, projDual, cutoff, powerOrder, step]

  · norm_num [cutoff] at h

  · norm_num [cutoff] at h

  · refine ⟨![0, -1, 1, 1, 0], ?_⟩
    norm_num [Dual, safeDual, cutoff, powerOrder, step]

  · refine ⟨![0, 1, -1, 1, 0], ?_⟩
    norm_num [Dual, safeDual, cutoff, powerOrder, step]

  · refine ⟨![0, 2, -1, -1, 2], ?_⟩
    norm_num [Dual, safeDual, cutoff, powerOrder, step]

  · norm_num [cutoff] at h

/-- Least positive exponent from which every subsequent exponent succeeds. -/
theorem sharp_threshold (e : Bool) (i : Fin 4) (k : ℕ) :
    (0 < k ∧ ∀ d ≥ k, ∀ w, Dual e w → 0 ≤ powerOrder i w d 0) ↔
      cutoff e i ≤ k := by
  have hp : 0 < cutoff e i := by cases e <;> fin_cases i <;> decide
  constructor
  · rintro ⟨hk,h⟩
    by_contra! lt
    obtain ⟨w,hw,hneg⟩ := predecessor e i (by omega)
    exact (h _ (by omega) w hw).not_gt hneg
  · intro h; exact ⟨hp.trans_le h, fun _ hd w hw => power_tail e i w hw (h.trans hd) 0⟩

def pole : Row := ![0,-1,1,0,1]

theorem pole_separates : projDual pole ∧ pole 1 < 0 := by norm_num [projDual, pole]

def wordOrder : List (Fin 4) → Row → Row
  | [], w => w
  | i :: t, w => step i (wordOrder t w)


private theorem word_base (i0 i1 : Fin 4) :
    ∀ j, 0 ≤ wordOrder [i0, i1] pole j := by
  intro j; fin_cases i0 <;> fin_cases i1 <;> fin_cases j <;> norm_num [wordOrder, step, pole]

private theorem prepend_nonneg (s t : List (Fin 4)) (h : ∀ j, 0 ≤ wordOrder t pole j) :
    ∀ j, 0 ≤ wordOrder (s ++ t) pole j := by
  induction s with
  | nil => exact h
  | cons i s ih => exact step_nonneg i _ ih

theorem nonlinear_words (s : List (Fin 4)) (i j : Fin 4) :
    0 ≤ wordOrder (s ++ [i,j]) pole 0 := prepend_nonneg s _ (word_base i j) 0

end Icosahedral

namespace Icosahedral
open Finset Equiv
open scoped Classical
abbrev A5 := alternatingGroup (Fin 5)
abbrev A4 := MulAction.stabilizer A5 (0 : Fin 5)

/-- The stabilizer is the image of the actual alternating group on the other four letters. -/
theorem point_stabilizer_is_A4 : A4 = (alternatingGroup.ofSubtype (univ.erase (0 : Fin 5))).range := by
  ext k
  rw [alternatingGroup.mem_range_ofSubtype_iff]
  change (k.val 0 = 0) ↔ k.val.support ⊆ univ.erase 0
  simp [Finset.subset_iff, Equiv.Perm.mem_support]
  constructor
  · intro h i hi eq; exact hi (eq ▸ h)
  · intro h; by_contra ne; exact h ne rfl

def fiveCosets : (A5 ⧸ A4) ≃ Fin 5 := by
  letI := alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
  exact Equiv.ofBijective (MulAction.ofQuotientStabilizer A5 (0:Fin 5))
    ⟨MulAction.injective_ofQuotientStabilizer .., fun x => by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq A5 (0:Fin 5) x
      exact ⟨QuotientGroup.mk g,hg⟩⟩

theorem fiveCosets_action (g : A5) (q : A5 ⧸ A4) : fiveCosets (g • q) = g.val (fiveCosets q) :=
  MulAction.ofQuotientStabilizer_smul A5 (0:Fin 5) g q

/-- Induction of the trivial line is the coset permutation character: its value
is the number of fixed cosets. The deleted permutation character is the four. -/
def indTrivial (g : A5) : ℤ := Nat.card {x : A5 ⧸ A4 // g • x = x}
def four (g : A5) : ℤ := (Nat.card {x : Fin 5 // g.val x = x}:ℤ) - 1

theorem four_eq_induced_minus_one (g : A5) : four g = indTrivial g - 1 := by
  let equiv := fiveCosets.subtypeEquiv (p := fun x => g • x = x) (q := fun i => g.val i = i)
    (fun x => by rw [← fiveCosets_action, fiveCosets.injective.eq_iff])
  rw [four,indTrivial,Nat.card_congr equiv]

theorem four_degree : four 1 = 4 := by simp [four, Nat.card_eq_fintype_card]
end Icosahedral

namespace Icosahedral
open Matrix
open scoped Classical
/-- The five irredundant induced columns in each cone, with nonnegative
coefficients t. Rows omit the trivial character. -/
def combine (entire : Bool) (t : Fin 5 → ℝ) : Fin 4 → ℝ :=
  if entire then
    ![t 2+t 3+t 4,t 1+t 3+t 4,t 1+t 2+t 4,t 0+t 1+t 2]
  else ![t 3+t 4,t 2+t 4,t 1+t 2+t 3,t 0+t 2+t 3]

def InCone (e : Bool) (a : Fin 4 → ℝ) := ∃ t, (∀ j, 0 ≤ t j) ∧ combine e t = a

def evaluate (a : Fin 4 → ℝ) (w : Row) := a 0*w 1+a 1*w 2+a 2*w 3+a 3*w 4

/-- Exact finite Farkas alternative for the two tables. The reverse implication
constructs the nonnegative inducing coefficients. -/
theorem primal_iff_dual (e : Bool) (a : Fin 4 → ℝ) :
    InCone e a ↔ ∀ w, Dual e w → 0 ≤ evaluate a w := by
  constructor
  · rintro ⟨t,ht,rfl⟩ w hw
    cases e <;> simp only [Dual, Bool.false_eq_true, ite_false, ite_true, projDual,safeDual] at hw <;>
      rcases hw with ⟨_,h0,h1,h2,h3,h4⟩
    all_goals
      unfold combine evaluate
      simp
      nlinarith only [mul_nonneg (ht 0) h0, mul_nonneg (ht 1) h1, mul_nonneg (ht 2) h2,
        mul_nonneg (ht 3) h3, mul_nonneg (ht 4) h4]
  · intro dual
    have bounds (w : Row) (hw : Dual e w) := dual w hw
    have h0 := bounds ![0,1,0,0,0] (by cases e <;> norm_num [Dual,safeDual,projDual])
    have h1 := bounds ![0,0,1,0,0] (by cases e <;> norm_num [Dual,safeDual,projDual])
    have h2 := bounds ![0,-1,1,1,0] (by cases e <;> norm_num [Dual,safeDual,projDual])
    have h3 := bounds ![0,1,-1,1,0] (by cases e <;> norm_num [Dual,safeDual,projDual])
    have h4 := bounds ![0,-1,1,0,1] (by cases e <;> norm_num [Dual,safeDual,projDual])
    have h5 := bounds ![0,1,-1,0,1] (by cases e <;> norm_num [Dual,safeDual,projDual])
    simp [evaluate] at h0 h1 h2 h3 h4 h5
    cases e with
    | false =>
      let t := min (a 0) (a 1)
      refine ⟨![a 3-a 0-a 1+2*t,a 2-a 0-a 1+2*t,a 1-t,a 0-t,t],?_,?_⟩
      · intro j; fin_cases j <;> simp [t,min_def] <;> split_ifs <;> linarith
      · funext j; fin_cases j <;> simp [combine] <;> ring
    | true =>
      have h6 := bounds ![0,1,1,-1,0] (by norm_num [Dual,safeDual])
      have h7 := bounds ![0,1,1,-2,1] (by norm_num [Dual,safeDual])
      simp [evaluate] at h6 h7
      let t := min (min (a 0) (a 1)) (a 0+a 1-a 2)
      refine ⟨![a 3-a 0-a 1+2*t,a 1-t,a 0-t,a 0+a 1-a 2-t,a 2-a 0-a 1+2*t],?_,?_⟩
      · intro j; fin_cases j <;> simp [t,min_def] <;> split_ifs <;> linarith
      · funext j; fin_cases j <;> simp [combine] <;> ring

private def tensorLinear (i : Fin 4) : Row →ₗ[ℝ] Row where
  toFun := step i
  map_add' x y := by funext j; fin_cases i <;> fin_cases j <;> simp [step] <;> ring
  map_smul' c x := by funext j; fin_cases i <;> fin_cases j <;> simp [step] <;> ring

private def powerLinear (i : Fin 4) : ℕ → Row →ₗ[ℝ] Row
  | 0 => LinearMap.id
  | n+1 => (tensorLinear i).comp (powerLinear i n)

private theorem powerLinear_eval (i : Fin 4) (n : ℕ) (w : Row) :
    powerLinear i n w = powerOrder i w n := by
  induction n with
  | zero => rfl
  | succ n ih => change step i (powerLinear i n w) = step i (powerOrder i w n); rw [ih]

def reducedPower (i : Fin 4) (d : ℕ) (k : Fin 4) : ℝ :=
  powerOrder i (Pi.single k.succ 1) d 0

theorem reduced_evaluation (i : Fin 4) (d : ℕ) (w : Row) (zero : w 0 = 0) :
    evaluate (reducedPower i d) w = powerOrder i w d 0 := by
  have eq : w = ∑ k : Fin 5, w k • Pi.single k (1:ℝ) := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← powerLinear_eval, eq, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, powerLinear_eval]
  simp [Fin.sum_univ_succ,zero,evaluate,reducedPower,mul_comm]; ring

theorem sharp_entire_and_projected (e : Bool) (i : Fin 4) (k : ℕ) :
    (0 < k ∧ ∀ d ≥ k, InCone e (reducedPower i d)) ↔ cutoff e i ≤ k := by
  rw [← sharp_threshold e i k]
  apply and_congr_right; intro _
  constructor <;> intro h d hd
  · intro w hw
    have zero : w 0 = 0 := by cases e <;> exact hw.1
    simpa only [reduced_evaluation i d w zero] using (primal_iff_dual e _).mp (h d hd) w hw
  · apply (primal_iff_dual e _).mpr; intro w hw
    rw [reduced_evaluation i d w (by cases e <;> exact hw.1)]
    exact h d hd w hw

theorem full_coordinates (i : Fin 4) (d : ℕ) (w : Row) :
    powerOrder i w d 0 = ∑ k : Fin 5, w k * powerOrder i (Pi.single k 1) d 0 := by
  have eq : w = ∑ k : Fin 5, w k • Pi.single k (1:ℝ) := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← powerLinear_eval,eq,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,powerLinear_eval]

end Icosahedral

namespace Binary
open Matrix Finset
open scoped BigOperators
/-- The two spin-doublet fusion matrices in the basis
1, 2a, 2b, 3a, 3b, 4, 4s, 5, 6s of the binary icosahedral table. -/
def spin : Fin 2 → Matrix (Fin 9) (Fin 9) ℕ :=
  ![!![0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 1, 0, 1, 0, 1, 0],
  !![0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0; 1, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 1, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 1, 0, 1, 0]]

/-- Distinct reduced inductions of nontrivial linear characters. -/
def columns : Fin 20 → Fin 8 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 2, 0, 2], ![0, 0, 0, 1, 1, 0, 1, 0], ![0, 0, 1, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 1, 0], ![0, 0, 1, 1, 1, 0, 2, 0], ![0, 0, 2, 2, 2, 0, 2, 0], ![0, 1, 0, 0, 0, 1, 0, 1], ![0, 1, 0, 1, 1, 1, 1, 1], ![1, 0, 0, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 1, 1, 1], ![1, 1, 0, 0, 0, 1, 0, 2], ![1, 1, 0, 0, 0, 2, 0, 3], ![1, 1, 1, 1, 1, 1, 2, 2], ![2, 2, 0, 0, 0, 4, 0, 6]]

/-- A common positive denominator gives literal nonnegative rational coefficients. -/
def InCone (v : Fin 8 → ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ t : Fin 20 → ℕ, ∀ k, q*v k = ∑ i, t i * columns i k

def reduced (i : Fin 2) (d : ℕ) (j : Fin 9) (k : Fin 8) : ℕ := (spin i ^ d) j k.succ

private def p2 : Fin 2 → Matrix (Fin 9) (Fin 9) ℕ :=
  ![!![1, 0, 0, 0, 1, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 1; 0, 0, 0, 1, 0, 1, 0, 1, 0; 1, 0, 0, 0, 2, 0, 0, 1, 0; 0, 0, 0, 1, 0, 2, 0, 1, 0; 0, 1, 0, 0, 0, 0, 2, 0, 1; 0, 0, 0, 1, 1, 1, 0, 2, 0; 0, 0, 1, 0, 0, 0, 1, 0, 3],
  !![1, 0, 0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 1; 0, 0, 2, 0, 0, 0, 1, 0, 0; 1, 0, 0, 2, 0, 0, 0, 1, 0; 0, 0, 0, 0, 1, 1, 0, 1, 0; 0, 0, 0, 0, 1, 2, 0, 1, 0; 0, 0, 1, 0, 0, 0, 2, 0, 1; 0, 0, 0, 1, 1, 1, 0, 2, 0; 0, 1, 0, 0, 0, 0, 1, 0, 3]]

private theorem value2 (i : Fin 2) : spin i ^ 2 = p2 i := by
  rw [show 2 = 1+1 by decide,pow_add,pow_one]
  exact (by decide : ∀ i : Fin 2, (spin i * spin i : Matrix (Fin 9) (Fin 9) ℕ) = p2 i) i

private def p4 : Fin 2 → Matrix (Fin 9) (Fin 9) ℕ :=
  ![!![2, 0, 0, 0, 3, 0, 0, 1, 0; 0, 5, 0, 0, 0, 0, 4, 0, 1; 0, 0, 2, 0, 0, 0, 1, 0, 4; 0, 0, 0, 3, 1, 4, 0, 4, 0; 3, 0, 0, 1, 6, 1, 0, 4, 0; 0, 0, 0, 4, 1, 6, 0, 5, 0; 0, 4, 1, 0, 0, 0, 6, 0, 5; 1, 0, 0, 4, 4, 5, 0, 7, 0; 0, 1, 4, 0, 0, 0, 5, 0, 11],
  !![2, 0, 0, 3, 0, 0, 0, 1, 0; 0, 2, 0, 0, 0, 0, 1, 0, 4; 0, 0, 5, 0, 0, 0, 4, 0, 1; 3, 0, 0, 6, 1, 1, 0, 4, 0; 0, 0, 0, 1, 3, 4, 0, 4, 0; 0, 0, 0, 1, 4, 6, 0, 5, 0; 0, 1, 4, 0, 0, 0, 6, 0, 5; 1, 0, 0, 4, 4, 5, 0, 7, 0; 0, 4, 1, 0, 0, 0, 5, 0, 11]]

private theorem value4 (i : Fin 2) : spin i ^ 4 = p4 i := by
  rw [show 4 = 2+2 by decide,pow_add,value2]
  exact (by decide : ∀ i : Fin 2, (p2 i * p2 i : Matrix (Fin 9) (Fin 9) ℕ) = p4 i) i

private def p8 : Fin 2 → Matrix (Fin 9) (Fin 9) ℕ :=
  ![!![14, 0, 0, 7, 28, 8, 0, 21, 0; 0, 42, 8, 0, 0, 0, 49, 0, 36; 0, 8, 21, 0, 0, 0, 28, 0, 57; 7, 0, 0, 42, 29, 57, 0, 64, 0; 28, 0, 0, 29, 63, 36, 0, 64, 0; 8, 0, 0, 57, 36, 78, 0, 85, 0; 0, 49, 28, 0, 0, 0, 78, 0, 93; 21, 0, 0, 64, 64, 85, 0, 107, 0; 0, 36, 57, 0, 0, 0, 93, 0, 163],
  !![14, 0, 0, 28, 7, 8, 0, 21, 0; 0, 21, 8, 0, 0, 0, 28, 0, 57; 0, 8, 42, 0, 0, 0, 49, 0, 36; 28, 0, 0, 63, 29, 36, 0, 64, 0; 7, 0, 0, 29, 42, 57, 0, 64, 0; 8, 0, 0, 36, 57, 78, 0, 85, 0; 0, 28, 49, 0, 0, 0, 78, 0, 93; 21, 0, 0, 64, 64, 85, 0, 107, 0; 0, 57, 36, 0, 0, 0, 93, 0, 163]]

private theorem value8 (i : Fin 2) : spin i ^ 8 = p8 i := by
  rw [show 8 = 4+4 by decide,pow_add,value4]
  exact (by decide : ∀ i : Fin 2, (p4 i * p4 i : Matrix (Fin 9) (Fin 9) ℕ) = p8 i) i

private def p10 : Fin 2 → Matrix (Fin 9) (Fin 9) ℕ :=
  ![!![42, 0, 0, 36, 91, 44, 0, 85, 0; 0, 133, 44, 0, 0, 0, 176, 0, 165; 0, 44, 78, 0, 0, 0, 121, 0, 220; 36, 0, 0, 163, 129, 220, 0, 256, 0; 91, 0, 0, 129, 218, 165, 0, 256, 0; 44, 0, 0, 220, 165, 298, 0, 341, 0; 0, 176, 121, 0, 0, 0, 298, 0, 385; 85, 0, 0, 256, 256, 341, 0, 427, 0; 0, 165, 220, 0, 0, 0, 385, 0, 639],
  !![42, 0, 0, 91, 36, 44, 0, 85, 0; 0, 78, 44, 0, 0, 0, 121, 0, 220; 0, 44, 133, 0, 0, 0, 176, 0, 165; 91, 0, 0, 218, 129, 165, 0, 256, 0; 36, 0, 0, 129, 163, 220, 0, 256, 0; 44, 0, 0, 165, 220, 298, 0, 341, 0; 0, 121, 176, 0, 0, 0, 298, 0, 385; 85, 0, 0, 256, 256, 341, 0, 427, 0; 0, 220, 165, 0, 0, 0, 385, 0, 639]]

private theorem value10 (i : Fin 2) : spin i ^ 10 = p10 i := by
  rw [show 10 = 8+2 by decide,pow_add,value8,value2]
  exact (by decide : ∀ i : Fin 2, (p8 i * p2 i : Matrix (Fin 9) (Fin 9) ℕ) = p10 i) i

private def p11 : Fin 2 → Matrix (Fin 9) (Fin 9) ℕ :=
  ![!![0, 133, 44, 0, 0, 0, 176, 0, 165; 133, 0, 0, 165, 309, 209, 0, 341, 0; 44, 0, 0, 220, 165, 298, 0, 341, 0; 0, 165, 220, 0, 0, 0, 385, 0, 639; 0, 309, 165, 0, 0, 0, 474, 0, 550; 0, 209, 298, 0, 0, 0, 506, 0, 859; 176, 0, 0, 385, 474, 506, 0, 683, 0; 0, 341, 341, 0, 0, 0, 683, 0, 1024; 165, 0, 0, 639, 550, 859, 0, 1024, 0],
  !![0, 44, 133, 0, 0, 0, 176, 0, 165; 44, 0, 0, 165, 220, 298, 0, 341, 0; 133, 0, 0, 309, 165, 209, 0, 341, 0; 0, 165, 309, 0, 0, 0, 474, 0, 550; 0, 220, 165, 0, 0, 0, 385, 0, 639; 0, 298, 209, 0, 0, 0, 506, 0, 859; 176, 0, 0, 474, 385, 506, 0, 683, 0; 0, 341, 341, 0, 0, 0, 683, 0, 1024; 165, 0, 0, 550, 639, 859, 0, 1024, 0]]

private theorem value11 (i : Fin 2) : spin i ^ 11 = p11 i := by
  rw [show 11 = 10+1 by decide,pow_add,value10,pow_one]
  exact (by decide : ∀ i : Fin 2, (p10 i * spin i : Matrix (Fin 9) (Fin 9) ℕ) = p11 i) i

private def p12 : Fin 2 → Matrix (Fin 9) (Fin 9) ℕ :=
  ![!![133, 0, 0, 165, 309, 209, 0, 341, 0; 0, 442, 209, 0, 0, 0, 650, 0, 715; 0, 209, 298, 0, 0, 0, 506, 0, 859; 165, 0, 0, 639, 550, 859, 0, 1024, 0; 309, 0, 0, 550, 783, 715, 0, 1024, 0; 209, 0, 0, 859, 715, 1157, 0, 1365, 0; 0, 650, 506, 0, 0, 0, 1157, 0, 1574; 341, 0, 0, 1024, 1024, 1365, 0, 1707, 0; 0, 715, 859, 0, 0, 0, 1574, 0, 2522],
  !![133, 0, 0, 309, 165, 209, 0, 341, 0; 0, 298, 209, 0, 0, 0, 506, 0, 859; 0, 209, 442, 0, 0, 0, 650, 0, 715; 309, 0, 0, 783, 550, 715, 0, 1024, 0; 165, 0, 0, 550, 639, 859, 0, 1024, 0; 209, 0, 0, 715, 859, 1157, 0, 1365, 0; 0, 506, 650, 0, 0, 0, 1157, 0, 1574; 341, 0, 0, 1024, 1024, 1365, 0, 1707, 0; 0, 859, 715, 0, 0, 0, 1574, 0, 2522]]

private theorem value12 (i : Fin 2) : spin i ^ 12 = p12 i := by
  rw [show 12 = 8+4 by decide,pow_add,value8,value4]
  exact (by decide : ∀ i : Fin 2, (p8 i * p4 i : Matrix (Fin 9) (Fin 9) ℕ) = p12 i) i

private def coeffs : Fin 2 → Fin 9 → Fin 20 → ℕ :=
  ![![![0, 0, 264, 0, 0, 353, 65, 265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 416, 0, 882, 0, 2, 0, 0, 0], ![704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 594, 0, 416, 0, 2, 0, 0, 0], ![0, 0, 330, 0, 0, 770, 948, 330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 618, 0, 0, 948, 482, 618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 416, 0, 0, 1013, 1301, 417, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![834, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1012, 0, 1300, 0, 0, 0, 0, 0], ![0, 0, 684, 0, 0, 1365, 1365, 683, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1718, 0, 1430, 0, 0, 0, 0, 0]],
  ![![0, 0, 264, 0, 0, 65, 353, 265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 416, 0, 594, 0, 2, 0, 0, 0], ![128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 882, 0, 416, 0, 2, 0, 0, 0], ![0, 0, 618, 0, 0, 482, 948, 618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 330, 0, 0, 948, 770, 330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 416, 0, 0, 1301, 1013, 417, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![834, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1300, 0, 1012, 0, 0, 0, 0, 0], ![0, 0, 684, 0, 0, 1365, 1365, 683, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1430, 0, 1718, 0, 0, 0, 0, 0]]]
private theorem twelve (i : Fin 2) (j : Fin 9) :
    ∀ k, 2*reduced i 12 j k = ∑ t, coeffs i j t * columns t k := by
  unfold reduced
  rw [value12]
  exact (by decide : ∀ i j k, 2*p12 i j k.succ = ∑ t, coeffs i j t * columns t k) i j

theorem spin_tail (i : Fin 2) {d : ℕ} (hd : 12 ≤ d) (j : Fin 9) : InCone (reduced i d j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  let a := fun l => (spin i ^ m) j l
  refine ⟨2,by decide,fun t => ∑ l, a l * coeffs i l t,?_⟩
  intro k
  change 2*((spin i ^ (12+m)) j k.succ) = _
  rw [Nat.add_comm 12 m,pow_add,Matrix.mul_apply, mul_sum]
  calc
    _ = ∑ l, a l * (2*reduced i 12 l k) := by apply sum_congr rfl; intro l _; dsimp [a,reduced]; ring
    _ = ∑ l, ∑ t, a l * (coeffs i l t * columns t k) := by simp_rw [twelve,mul_sum]
    _ = _ := by rw [sum_comm]; simp_rw [sum_mul,mul_assoc]

def separator : Fin 8 → ℤ := ![-1,-1,2,-1,-1,-1,2,2]

theorem spin_eleven (i : Fin 2) : ¬ InCone (reduced i 11 0) := by
  rintro ⟨q,hq,t,cert⟩
  have hcol : ∀ t, 0 ≤ ∑ k, (columns t k : ℤ)*separator k := by decide
  have hneg : ∑ k, (reduced i 11 0 k : ℤ)*separator k < 0 := by
    unfold reduced; rw [value11]
    exact (by decide : ∀ i : Fin 2, ∑ k, (p11 i 0 k.succ : ℤ)*separator k < 0) i
  have he (k : Fin 8) : (q : ℤ)*(reduced i 11 0 k : ℤ) = ∑ j, (t j : ℤ)*columns j k := by exact_mod_cast cert k
  have charge : 0 ≤ (q : ℤ)*∑ k, (reduced i 11 0 k : ℤ)*separator k := by
    rw [mul_sum]; simp_rw [← mul_assoc,he,sum_mul]; rw [sum_comm]
    simp_rw [mul_assoc,← mul_sum]
    exact sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (hcol j)
  exact charge.not_gt (mul_neg_of_pos_of_neg (by exact_mod_cast hq) hneg)

theorem sharp_spin_threshold (i : Fin 2) (k : ℕ) :
    (0 < k ∧ ∀ d ≥ k, InCone (reduced i d 0)) ↔ 12 ≤ k := by
  constructor
  · rintro ⟨_,h⟩; by_contra! small
    exact spin_eleven i (h 11 (by omega))
  · intro hk; exact ⟨by omega,fun _ hd => spin_tail i (hk.trans hd) 0⟩
end Binary

namespace Orders
open Matrix
def a5Raw (w : Fin 5 → ℤ) : Prop :=
  0 ≤ w 4 ∧
  0 ≤ w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2 ∧
  0 ≤ w 1 + w 2 + w 3 ∧
  0 ≤ w 1 + w 2 + w 3 + w 4 ∧
  0 ≤ w 1 + w 2 + w 3 + 2 * w 4 ∧
  0 ≤ 2 * w 1 + 2 * w 2 + 2 * w 3 + 2 * w 4 ∧
  0 ≤ w 0 ∧
  0 ≤ w 0 + w 4 ∧
  0 ≤ w 0 + w 3 ∧
  0 ≤ w 0 + w 3 + w 4 ∧
  0 ≤ w 0 + w 3 + 2 * w 4 ∧
  0 ≤ w 0 + w 1 + w 2 + w 4 ∧
  0 ≤ w 0 + w 1 + w 2 + 2 * w 3 + w 4 ∧
  0 ≤ w 0 + w 1 + w 2 + 2 * w 3 + 3 * w 4 ∧
  0 ≤ w 0 + 3 * w 1 + 3 * w 2 + 4 * w 3 + 5 * w 4

def binaryRaw (w : Fin 9 → ℤ) : Prop :=
  0 ≤ w 8 ∧
  0 ≤ 2 * w 8 ∧
  0 ≤ w 7 ∧
  0 ≤ w 6 + w 8 ∧
  0 ≤ 2 * w 6 + 2 * w 8 ∧
  0 ≤ w 4 + w 5 + w 7 ∧
  0 ≤ w 3 + w 5 + w 7 ∧
  0 ≤ w 3 + w 4 ∧
  0 ≤ w 3 + w 4 + w 5 ∧
  0 ≤ w 3 + w 4 + w 5 + w 7 ∧
  0 ≤ w 3 + w 4 + w 5 + 2 * w 7 ∧
  0 ≤ 2 * w 3 + 2 * w 4 + 2 * w 5 + 2 * w 7 ∧
  0 ≤ w 2 + w 6 + w 8 ∧
  0 ≤ w 2 + w 4 + w 5 + w 6 + w 7 + w 8 ∧
  0 ≤ w 1 + w 6 + w 8 ∧
  0 ≤ w 1 + w 3 + w 5 + w 6 + w 7 + w 8 ∧
  0 ≤ w 1 + w 2 + w 6 + 2 * w 8 ∧
  0 ≤ w 1 + w 2 + 2 * w 6 + 3 * w 8 ∧
  0 ≤ w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + 2 * w 7 + 2 * w 8 ∧
  0 ≤ 2 * w 1 + 2 * w 2 + 4 * w 6 + 6 * w 8 ∧
  0 ≤ w 0 ∧
  0 ≤ w 0 + w 7 ∧
  0 ≤ w 0 + w 5 ∧
  0 ≤ w 0 + w 5 + w 7 ∧
  0 ≤ w 0 + w 5 + 2 * w 7 ∧
  0 ≤ w 0 + w 3 + w 4 + w 7 ∧
  0 ≤ w 0 + w 3 + w 4 + w 7 + 2 * w 8 ∧
  0 ≤ w 0 + w 3 + w 4 + 2 * w 5 + w 7 ∧
  0 ≤ w 0 + w 3 + w 4 + 2 * w 5 + 3 * w 7 ∧
  0 ≤ w 0 + w 3 + w 4 + 2 * w 5 + 2 * w 6 + w 7 + 2 * w 8 ∧
  0 ≤ w 0 + 3 * w 3 + 3 * w 4 + 4 * w 5 + 5 * w 7 ∧
  0 ≤ w 0 + 2 * w 1 + 2 * w 2 + 3 * w 3 + 3 * w 4 + 4 * w 5 + 4 * w 6 + 5 * w 7 + 6 * w 8

def a5Tower (z a b c d : ℤ) : Prop :=
  0 ≤ z ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ a+b ∧ 0 ≤ a+c+d ∧ 0 ≤ b+c+d

def binaryTower (z a b c d e f h j : ℤ) : Prop :=
  0 ≤ z ∧ 0 ≤ e ∧ 0 ≤ h ∧ 0 ≤ c+d ∧ 0 ≤ c+e+h ∧ 0 ≤ d+e+h ∧
  0 ≤ j ∧ 0 ≤ f+j ∧ 0 ≤ a+f+j ∧ 0 ≤ b+f+j ∧ 0 ≤ a+b+f+2*j

theorem a5_compensation (z u b c d : ℤ)
    (h : a5Tower z (-u) b c d) :
    2*u ≤ z+b+c+d ∧ (z+b+c+d = 2*u ↔ z = 0 ∧ b = u ∧ c+d = u) := by
  obtain ⟨_,_,_,_,_,_⟩ := h; omega

theorem a5_raw_simple_pole (b c d : ℤ) (h : a5Raw ![0,-1,b,c,d]) :
    2 ≤ max b 0 + max c 0 + max d 0 := by
  simp [a5Raw] at h; omega

theorem a5_attainers :
    (a5Raw ![0,-1,1,1,0] ∧ a5Tower 0 (-1) 1 1 0) ∧
    (a5Raw ![0,-1,1,0,1] ∧ a5Tower 0 (-1) 1 0 1) := by norm_num [a5Raw, a5Tower]

theorem binary_compensation (z u b c d e f h j : ℤ)
    (H : binaryTower z (-u) b c d e f h j) : u ≤ max f 0 + max j 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := H; omega

theorem binary_raw_simple_pole (b c d e f h j : ℤ)
    (H : binaryRaw ![0,-1,b,c,d,e,f,h,j]) : 1 ≤ max f 0 + max j 0 := by
  simp [binaryRaw] at H; omega

theorem binary_attainer :
    binaryRaw ![0,-1,0,0,0,0,0,0,1] ∧
    binaryTower 0 (-1) 0 0 0 0 0 0 1 := by norm_num [binaryRaw, binaryTower]
end Orders

namespace Orders
open Finset Matrix
def a5Fusion : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]],
  ![![0, 1, 0, 0, 0], ![1, 1, 0, 0, 1], ![0, 0, 0, 1, 1], ![0, 0, 1, 1, 1], ![0, 1, 1, 1, 1]],
  ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 1], ![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1], ![0, 1, 1, 1, 1]],
  ![![0, 0, 0, 1, 0], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1], ![1, 1, 1, 1, 1], ![0, 1, 1, 1, 2]],
  ![![0, 0, 0, 0, 1], ![0, 1, 1, 1, 1], ![0, 1, 1, 1, 1], ![0, 1, 1, 1, 2], ![1, 1, 1, 2, 2]]]

def binaryFusion : Fin 9 → Fin 9 → Fin 9 → ℕ :=
  ![![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 1, 0]],
  ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 1, 0, 1, 0]],
  ![![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 2]],
  ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 2]],
  ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 0], ![1, 0, 0, 1, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 2], ![0, 0, 0, 1, 1, 1, 0, 2, 0], ![0, 1, 1, 0, 0, 0, 2, 0, 2]],
  ![![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 2], ![1, 0, 0, 1, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 0, 1, 0, 2], ![0, 0, 0, 1, 1, 2, 0, 2, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 1, 0, 1, 0], ![0, 0, 0, 1, 1, 1, 0, 1, 0], ![0, 0, 0, 1, 1, 1, 0, 2, 0], ![0, 1, 1, 0, 0, 0, 1, 0, 2], ![1, 0, 0, 1, 1, 2, 0, 2, 0], ![0, 1, 1, 0, 0, 0, 2, 0, 3]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 2], ![0, 0, 1, 0, 0, 0, 1, 0, 2], ![0, 1, 1, 0, 0, 0, 2, 0, 2], ![0, 0, 0, 1, 1, 2, 0, 2, 0], ![0, 1, 1, 0, 0, 0, 2, 0, 3], ![1, 0, 0, 2, 2, 2, 0, 3, 0]]]

/-- The coefficient of the trivial class detects duals. Both checked tables
have diagonal identity, so every irreducible in them is its own dual. -/
theorem tables_self_dual :
    (∀ i j, a5Fusion i j 0 = if i=j then 1 else 0) ∧
    (∀ i j, binaryFusion i j 0 = if i=j then 1 else 0) := by decide

theorem doublet_fusion (i : Fin 2) (j k : Fin 9) :
    Binary.spin i j k = binaryFusion (![1,2] i) j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

def tensorOrders {n : ℕ} (fusion : Fin n → Fin n → Fin n → ℕ) (w : Fin n → ℤ)
    (i j : Fin n) := ∑ k, (fusion i j k:ℤ)*w k

def pairOrder {n : ℕ} (M : Fin n → Fin n → ℤ) (a b : Fin n → ℤ) :=
  ∑ i, ∑ j, a i*b j*M i j

private theorem single_order {n : ℕ} (M : Fin n → Fin n → ℤ) (i j : Fin n) (a b : ℤ) :
    pairOrder M (Pi.single i a) (Pi.single j b) = a*b*M i j := by
  simp [pairOrder,Pi.single_apply,ite_mul,mul_ite]

private theorem add_first {n : ℕ} (M : Fin n → Fin n → ℤ) (a b c : Fin n → ℤ) :
    pairOrder M (a+b) c = pairOrder M a c + pairOrder M b c := by
  simp [pairOrder,add_mul,sum_add_distrib]

private theorem add_second {n : ℕ} (M : Fin n → Fin n → ℤ) (a b c : Fin n → ℤ) :
    pairOrder M a (b+c) = pairOrder M a b + pairOrder M a c := by
  simp [pairOrder,mul_add,add_mul,sum_add_distrib]

/-- Spectral positivity for every actual reducible square on a self-dual table
with base order zero forces all the individual irreducible orders nonnegative. -/
theorem square_table {n : ℕ} (o : Fin n) (M : Fin n → Fin n → ℤ)
    (base : M o o = 0) (self : ∀ i, M o i = M i o)
    (positive : ∀ a : Fin n → ℤ, (∀ i, 0 ≤ a i) → 0 ≤ pairOrder M a a)
    (i : Fin n) : 0 ≤ M o i := by
  apply Slice.self_dual_square_cancellation (M o i) (M i i)
  intro m
  let a : Fin n → ℤ := Pi.single o (m:ℤ) + Pi.single i (1:ℤ)
  have h := positive a (by intro j; simp [a,Pi.single_apply]; split_ifs <;> omega)
  simp only [a,add_first,add_second,single_order,base,mul_zero,zero_add,mul_one,one_mul,← self] at h
  linarith

theorem critical_self_squares :
    (∀ w : Fin 5 → ℤ, w 0 = 0 →
      (∀ a : Fin 5 → ℤ, (∀ i, 0 ≤ a i) → 0 ≤ pairOrder (tensorOrders a5Fusion w) a a) → ∀ i, 0 ≤ w i) ∧
    (∀ w : Fin 9 → ℤ, w 0 = 0 →
      (∀ a : Fin 9 → ℤ, (∀ i, 0 ≤ a i) → 0 ≤ pairOrder (tensorOrders binaryFusion w) a a) → ∀ i, 0 ≤ w i) := by
  have general {n : ℕ} (o : Fin n) (F : Fin n → Fin n → Fin n → ℕ)
      (unit : ∀ i k, F o i k = if i=k then 1 else 0)
      (right : ∀ i k, F i o k = if i=k then 1 else 0)
      (w : Fin n → ℤ) (hb : w o = 0) (h : ∀ a : Fin n → ℤ, (∀ i, 0 ≤ a i) → 0 ≤ pairOrder (tensorOrders F w) a a)
      (i : Fin n) : 0 ≤ w i := by
    have l (j : Fin n) : tensorOrders F w o j = w j := by simp [tensorOrders,unit,ite_mul]
    have r (j : Fin n) : tensorOrders F w j o = w j := by simp [tensorOrders,right,ite_mul]
    exact l i ▸ square_table o _ ((l o).trans hb) (fun j => (l j).trans (r j).symm) h i
  exact ⟨general 0 a5Fusion (by decide) (by decide),general 0 binaryFusion (by decide) (by decide)⟩
end Orders

namespace TableCharacters
set_option maxRecDepth 8192
open Matrix Finset
open scoped MatrixGroups

/-- Checked entries live in the exact real quadratic integer ring Z[φ]. -/
abbrev Golden := QuadraticAlgebra ℤ 1 1

private def digit (p j : ℕ) : Fin 5 := Fin.ofNat 5 (p / 5^j)
private def readFin (n : ℕ) [NeZero n] (a : Array Nat) (i : ℕ) : Fin n :=
  Fin.ofNat n (a[i]?.getD 0)

private def a5Codes : Array Nat := #[
  2930, 1830, 2230, 2410, 2710, 1110, 2790, 1190, 1490, 1670, 2070, 970, 2426, 2826, 1726, 2886, 586, 1986, 1766, 2566, 366, 2146,
  446, 1346, 2902, 1202, 2102, 2382, 2582, 482, 2642, 542, 742, 1022, 1922, 222, 1778, 2678, 978, 2758, 558, 1358, 1138, 2538,
  238, 1398, 298, 698, 2154, 1054, 1454, 1634, 1934, 334, 2014, 414, 714, 894, 1294, 194]

private def lookupKey (a : Array Nat) (x : ℕ) : ℕ := (a.toList.idxOf x)

private def swapWords : Array Nat := #[
  81380, 81842, 81817, 81836, 81686, 81811, 81661, 81841, 81816, 81786, 81791, 81696, 81830, 81680, 81805, 81530, 370280, 354655, 369655, 81655, 354030, 338405,
  81780, 279030, 81505, 370255, 354630, 81835, 81685, 81810, 81660, 369630, 354005, 81785, 338380, 279005, 369005, 81630, 353380, 81635, 81840, 81815, 366630, 81540,
  351005, 335380, 337755, 81790, 322130, 81755, 278380, 81760, 81765, 81695, 184755, 81545, 273005, 257380, 262755, 81670]

private def swapAt (i : Fin 60) (j : Fin 4) : Equiv.Perm (Fin 5) :=
  let w := swapWords[i.val]?.getD 0
  Equiv.swap (digit w (2*j.val)) (digit w (2*j.val+1))

private theorem swapSign (i : Fin 60) (j : Fin 4) : (swapAt i j).sign = -1 := by
  apply Equiv.Perm.sign_swap
  exact (by decide : ∀ (a : Fin 60) (b : Fin 4),
    digit (swapWords[a.val]?.getD 0) (2*b.val) ≠ digit (swapWords[a.val]?.getD 0) (2*b.val+1)) i j

private def permAt (i : Fin 60) := swapAt i 0 * swapAt i 1 * swapAt i 2 * swapAt i 3

def alternatingElement (i : Fin 60) : Icosahedral.A5 :=
  ⟨permAt i, Equiv.Perm.mem_alternatingGroup.mpr (by simp [permAt,swapSign])⟩

private def permKey (p : Equiv.Perm (Fin 5)) : ℕ :=
  (p 0).val + 5*((p 1).val + 5*((p 2).val + 5*((p 3).val + 5*(p 4).val)))

private def a5Index (p : Icosahedral.A5) : Fin 60 := Fin.ofNat 60 (lookupKey a5Codes (permKey p.val))

private theorem a5_left : Function.LeftInverse a5Index alternatingElement := by
  change ∀ i : Fin 60, a5Index (alternatingElement i) = i
  decide +kernel

def alternatingEnumeration : Fin 60 ≃ Icosahedral.A5 := by
  have size : Fintype.card (Fin 60) = Fintype.card Icosahedral.A5 := by
    rw [card_alternatingGroup]; decide
  have surj := Finite.injective_iff_surjective_of_equiv (f := alternatingElement)
    (Fintype.equivOfCardEq size)
  exact ⟨alternatingElement,a5Index,a5_left,fun x => by
    obtain ⟨i,rfl⟩ := surj.mp a5_left.injective x
    rw [a5_left i]⟩

private def a5Tags : Array Nat := #[
  0, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 1, 3, 4, 3, 1, 4, 4,
  1, 3, 1, 4, 3, 2, 1, 1, 2, 4, 4, 2, 3, 3, 4, 1, 3, 1, 1, 2, 3, 2,
  3, 4, 4, 2, 3, 1, 4, 1, 1, 2, 4, 2, 4, 3, 3, 2]

private def a5Heads : Array Nat := #[
  0, 1, 3, 16, 17]

private def a5Conjugators : Array Nat := #[
  0, 0, 12, 0, 48, 6, 9, 24, 1, 36, 3, 2, 24, 48, 36, 45, 0, 0, 1, 54, 1, 2,
  30, 2, 57, 4, 5, 12, 21, 39, 49, 3, 5, 37, 3, 4, 8, 33, 7, 51, 15, 13, 8, 50,
  6, 6, 7, 25, 11, 42, 10, 18, 27, 14, 11, 38, 9, 9, 10, 26]


def a5Class (g : Icosahedral.A5) : Fin 5 := readFin 5 a5Tags ((alternatingEnumeration).symm g).val

def a5Representative (j : Fin 5) : Icosahedral.A5 := alternatingElement (readFin 60 a5Heads j.val)

private theorem a5_represent (i : Fin 60) :
    let t := alternatingElement (readFin 60 a5Conjugators i.val)
    t * a5Representative (readFin 5 a5Tags i.val) = alternatingElement i * t := by
  exact (by decide +kernel : ∀ l : Fin 60,
    let h := alternatingElement (readFin 60 a5Conjugators l.val)
    h * a5Representative (readFin 5 a5Tags l.val) = alternatingElement l * h) i

private theorem a5_conjugates :
    ∀ (i : Fin 60) (j : Fin 5),
      a5Class (alternatingElement i * a5Representative j * (alternatingElement i)⁻¹) = j := by
  decide +kernel

theorem a5_class_iff (g : Icosahedral.A5) (j : Fin 5) :
    a5Class g = j ↔ ∃ h : Icosahedral.A5, h * a5Representative j * h⁻¹ = g := by
  obtain ⟨i,rfl⟩ := alternatingEnumeration.surjective g
  constructor
  · intro eq
    change readFin 5 a5Tags ((alternatingEnumeration).symm (alternatingEnumeration i)).val = j at eq
    rw [Equiv.symm_apply_apply] at eq
    subst j
    let h := alternatingElement (readFin 60 a5Conjugators i.val)
    exact ⟨h,(mul_inv_eq_iff_eq_mul).mpr (a5_represent i)⟩
  · rintro ⟨h,eq⟩
    obtain ⟨l,rfl⟩ := alternatingEnumeration.surjective h
    rw [← eq]
    exact a5_conjugates l j

def a5Values : Fin 5 → Fin 5 → Golden :=
  ![
  ![1, 1, 1, 1, 1],
  ![3, 0, -1, ⟨0,1⟩, ⟨1,-1⟩],
  ![3, 0, -1, ⟨1,-1⟩, ⟨0,1⟩],
  ![4, 1, 0, -1, -1],
  ![5, -1, 1, 0, 0]]


def a5Character (i : Fin 5) (g : Icosahedral.A5) : Golden := a5Values i (a5Class g)

theorem a5_tensor_values (i j : Fin 5) (g : Icosahedral.A5) :
    a5Character i g * a5Character j g =
      ∑ t, (Orders.a5Fusion i j t : Golden) * a5Character t g := by
  exact (by decide +kernel : ∀ a b v : Fin 5, a5Values a v * a5Values b v =
    ∑ t, (Orders.a5Fusion a b t : Golden) * a5Values t v) i j (a5Class g)

theorem a5_orthogonal (i j : Fin 5) :
    (∑ g : Icosahedral.A5, a5Character i g * a5Character j g) = if i = j then 60 else 0 := by
  classical
  rw [← alternatingEnumeration.sum_comp (fun g => a5Character i g * a5Character j g)]
  have inner : ∀ a b : Fin 5, (∑ q : Fin 60,
      a5Values a (readFin 5 a5Tags q.val) * a5Values b (readFin 5 a5Tags q.val)) =
      (if a=b then (60:Golden) else 0) := by decide +kernel
  simpa only [a5Character,a5Class,Equiv.symm_apply_apply] using inner i j

private def slCodes : Array Nat := #[
  126, 105, 230, 355, 480, 605, 60, 185, 310, 435, 560, 90, 215, 340, 465, 590, 45, 170, 295, 420, 545, 151,
  176, 201, 226, 131, 281, 431, 581, 106, 136, 411, 61, 336, 611, 141, 541, 316, 91, 491, 146, 46, 571, 471,
  371, 377, 402, 427, 452, 477, 382, 157, 557, 332, 107, 387, 537, 62, 212, 362, 392, 292, 192, 92, 617, 397,
  47, 322, 597, 247, 253, 278, 303, 328, 353, 258, 533, 183, 458, 108, 263, 163, 63, 588, 488, 268, 418, 568,
  93, 243, 273, 48, 448, 223, 623, 504, 529, 554, 579, 604, 509, 409, 309, 209, 109, 514, 289, 64, 464, 239,
  519, 169, 444, 94, 369, 524, 49, 199, 349, 499]

private def matAt (i : Fin 120) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  let v := slCodes[i.val]?.getD 0
  !![digit v 0, digit v 1; digit v 2, digit v 3]

private theorem matrix_det (i : Fin 120) : (matAt i).det = 1 := by
  rw [Matrix.det_fin_two]
  exact (by decide +kernel : ∀ j : Fin 120,
    matAt j 0 0 * matAt j 1 1 - matAt j 0 1 * matAt j 1 0 = 1) i

def binaryElement (i : Fin 120) : SL(2, ZMod 5) := ⟨matAt i,matrix_det i⟩

private def matKey (m : Matrix (Fin 2) (Fin 2) (ZMod 5)) : ℕ :=
  (m 0 0).val + 5*((m 0 1).val + 5*((m 1 0).val + 5*(m 1 1).val))

private def slIndex (g : SL(2, ZMod 5)) : Fin 120 := Fin.ofNat 120 (lookupKey slCodes (matKey g.val))

private theorem sl_left : Function.LeftInverse slIndex binaryElement := by
  change ∀ i : Fin 120, slIndex (binaryElement i) = i
  decide +kernel

private theorem sl_decode :
    ∀ a b c d : ZMod 5, a*d-b*c = 1 →
      let m : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![a,b;c,d]
      matAt (Fin.ofNat 120 (lookupKey slCodes (matKey m))) = m := by
  decide +kernel

def binaryEnumeration : Fin 120 ≃ SL(2, ZMod 5) where
  toFun := binaryElement
  invFun := slIndex
  left_inv := sl_left
  right_inv x := by
    let M := x.val
    have parts : !![M 0 0,M 0 1;M 1 0,M 1 1] = M := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have det := x.property
    rw [Matrix.det_fin_two] at det
    apply Subtype.ext
    change matAt (Fin.ofNat 120 (lookupKey slCodes (matKey M))) = M
    simpa only [parts] using sl_decode (M 0 0) (M 0 1) (M 1 0) (M 1 1) det

private def slTags : Array Nat := #[
  0, 1, 2, 3, 4, 5, 1, 2, 6, 7, 5, 1, 2, 6, 7, 5, 1, 2, 3, 4, 5, 3,
  6, 6, 3, 3, 4, 5, 1, 2, 6, 5, 2, 7, 1, 6, 1, 7, 2, 5, 3, 2, 1, 5,
  4, 1, 1, 1, 1, 1, 1, 4, 2, 5, 3, 1, 2, 6, 7, 5, 1, 5, 7, 6, 2, 1,
  3, 5, 2, 4, 1, 1, 1, 1, 1, 1, 3, 5, 2, 4, 1, 5, 7, 6, 2, 1, 2, 6,
  7, 5, 1, 4, 2, 5, 3, 8, 4, 7, 7, 4, 4, 3, 2, 1, 5, 7, 2, 5, 6, 1,
  7, 1, 6, 5, 2, 4, 5, 1, 2, 3]

private def slHeads : Array Nat := #[
  0, 1, 2, 3, 4, 5, 8, 9, 95]

private def slConjugators : Array Nat := #[
  0, 0, 0, 0, 0, 0, 27, 34, 0, 0, 36, 56, 28, 5, 2, 31, 6, 9, 7, 10, 8, 60,
  35, 50, 40, 2, 3, 4, 5, 1, 7, 38, 31, 8, 29, 3, 57, 5, 26, 34, 9, 6, 8, 10,
  7, 39, 38, 37, 36, 35, 4, 2, 5, 3, 1, 26, 33, 6, 7, 35, 58, 32, 3, 1, 29, 10,
  6, 7, 8, 9, 31, 32, 33, 34, 30, 3, 5, 2, 4, 1, 28, 37, 6, 10, 30, 59, 27, 4,
  1, 30, 7, 6, 10, 9, 8, 0, 55, 30, 65, 25, 5, 4, 3, 2, 1, 10, 32, 39, 9, 25,
  4, 55, 2, 33, 25, 8, 6, 9, 7, 10]


def slClass (g : SL(2, ZMod 5)) : Fin 9 := readFin 9 slTags ((binaryEnumeration).symm g).val

def slRepresentative (j : Fin 9) : SL(2, ZMod 5) := binaryElement (readFin 120 slHeads j.val)

private theorem sl_represent (i : Fin 120) :
    let t := binaryElement (readFin 120 slConjugators i.val)
    t * slRepresentative (readFin 9 slTags i.val) = binaryElement i * t := by
  exact (by decide +kernel : ∀ l : Fin 120,
    let h := binaryElement (readFin 120 slConjugators l.val)
    h * slRepresentative (readFin 9 slTags l.val) = binaryElement l * h) i

private theorem sl_conjugates :
    ∀ (i : Fin 120) (j : Fin 9),
      slClass (binaryElement i * slRepresentative j * (binaryElement i)⁻¹) = j := by
  decide +kernel

theorem sl_class_iff (g : SL(2, ZMod 5)) (j : Fin 9) :
    slClass g = j ↔ ∃ h : SL(2, ZMod 5), h * slRepresentative j * h⁻¹ = g := by
  obtain ⟨i,rfl⟩ := binaryEnumeration.surjective g
  constructor
  · intro eq
    change readFin 9 slTags ((binaryEnumeration).symm (binaryEnumeration i)).val = j at eq
    rw [Equiv.symm_apply_apply] at eq
    subst j
    let h := binaryElement (readFin 120 slConjugators i.val)
    exact ⟨h,(mul_inv_eq_iff_eq_mul).mpr (sl_represent i)⟩
  · rintro ⟨h,eq⟩
    obtain ⟨l,rfl⟩ := binaryEnumeration.surjective h
    rw [← eq]
    exact sl_conjugates l j

def slValues : Fin 9 → Fin 9 → Golden :=
  ![
  ![1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![2, 0, 1, ⟨-1,1⟩, ⟨1,-1⟩, -1, ⟨0,-1⟩, ⟨0,1⟩, -2],
  ![2, 0, 1, ⟨0,-1⟩, ⟨0,1⟩, -1, ⟨-1,1⟩, ⟨1,-1⟩, -2],
  ![3, -1, 0, ⟨0,1⟩, ⟨0,1⟩, 0, ⟨1,-1⟩, ⟨1,-1⟩, 3],
  ![3, -1, 0, ⟨1,-1⟩, ⟨1,-1⟩, 0, ⟨0,1⟩, ⟨0,1⟩, 3],
  ![4, 0, 1, -1, -1, 1, -1, -1, 4],
  ![4, 0, -1, -1, 1, 1, -1, 1, -4],
  ![5, 1, -1, 0, 0, -1, 0, 0, 5],
  ![6, 0, 0, 1, -1, 0, 1, -1, -6]]


def slCharacter (i : Fin 9) (g : SL(2, ZMod 5)) : Golden := slValues i (slClass g)

theorem sl_tensor_values (i j : Fin 9) (g : SL(2, ZMod 5)) :
    slCharacter i g * slCharacter j g =
      ∑ t, (Orders.binaryFusion i j t : Golden) * slCharacter t g := by
  exact (by decide +kernel : ∀ a b v : Fin 9, slValues a v * slValues b v =
    ∑ t, (Orders.binaryFusion a b t : Golden) * slValues t v) i j (slClass g)

theorem sl_orthogonal (i j : Fin 9) :
    (∑ g : SL(2, ZMod 5), slCharacter i g * slCharacter j g) = if i = j then 120 else 0 := by
  classical
  rw [← binaryEnumeration.sum_comp (fun g => slCharacter i g * slCharacter j g)]
  have inner : ∀ a b : Fin 9, (∑ q : Fin 120,
      slValues a (readFin 9 slTags q.val) * slValues b (readFin 9 slTags q.val)) =
      (if a=b then (120:Golden) else 0) := by decide +kernel
  simpa only [slCharacter,slClass,Equiv.symm_apply_apply] using inner i j

end TableCharacters

namespace TableCharacters
open Finset Matrix
open scoped Classical MatrixGroups

def goldenReal : Golden →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨(1+Real.sqrt 5)/2,by
    simp only [one_smul]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]⟩

def realA5 (j : Fin 5) (g : Icosahedral.A5) : ℝ := goldenReal (a5Character j g)

private theorem trivialA5 (g : Icosahedral.A5) : realA5 0 g = 1 := by
  have one : ∀ j, a5Values 0 j = 1 := by decide
  simp [realA5,a5Character,one]

private theorem a5Real_orthogonal (i j : Fin 5) :
    ∑ g, realA5 i g * realA5 j g = if i=j then 60 else 0 := by
  have h := congrArg goldenReal (a5_orthogonal i j)
  split_ifs with eq <;> simpa [realA5,eq,map_ofNat] using h

private theorem meanZero (i : Fin 4) : ∑ g, realA5 i.succ g = 0 := by
  simpa [trivialA5] using a5Real_orthogonal i.succ 0

private theorem step_fusion (i : Fin 4) (j : Fin 5) (w : Fin 5 → ℝ) :
    Icosahedral.step i w j = ∑ k, (Orders.a5Fusion i.succ j k : ℝ)*w k := by
  fin_cases i <;> fin_cases j <;> simp [Icosahedral.step,Orders.a5Fusion,Fin.sum_univ_succ] <;> ring

private theorem step_eigen (i : Fin 4) (g : Icosahedral.A5) (j : Fin 5) :
    Icosahedral.step i (fun t => realA5 t g) j = realA5 i.succ g * realA5 j g := by
  rw [step_fusion]
  simpa [realA5] using (congrArg goldenReal (a5_tensor_values i.succ j g)).symm

private theorem powered_eigen (i : Fin 4) (g : Icosahedral.A5) (d : ℕ) (j : Fin 5) :
    Icosahedral.powerOrder i (fun t => realA5 t g) d j = realA5 i.succ g^d*realA5 j g := by
  induction d generalizing j with
  | zero => simp [Icosahedral.powerOrder]
  | succ n ih =>
    rw [Icosahedral.powerOrder,step_fusion,pow_succ,mul_assoc,← step_eigen,step_fusion,mul_sum]
    apply sum_congr rfl; intro k _
    rw [ih]; ring

def reducedClassFunction (v : Fin 4 → ℝ) (g : Icosahedral.A5) : ℝ := ∑ k, v k * realA5 k.succ g

theorem reduced_coordinates_unique : Function.Injective reducedClassFunction := by
  have recover (v : Fin 4 → ℝ) (j : Fin 4) :
      ∑ g, reducedClassFunction v g * realA5 j.succ g = v j*60 := by
    simp only [reducedClassFunction,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,a5Real_orthogonal]
    simp [mul_ite]
  intro v u eq
  funext j
  have same := congrArg (fun f : Icosahedral.A5 → ℝ => ∑ g, f g * realA5 j.succ g) eq
  change (∑ g, reducedClassFunction v g * _) = ∑ g, reducedClassFunction u g * _ at same
  rw [recover,recover] at same; linarith

/-- Arithmetic projection of a true function on the 60 even permutations. -/
def removeMean (v : Icosahedral.A5 → ℝ) (g : Icosahedral.A5) : ℝ := v g-(∑ x, v x)/60

theorem actual_projected_powers (i : Fin 4) (d : ℕ) :
    removeMean (fun g => realA5 i.succ g ^ d) =
      reducedClassFunction (Icosahedral.reducedPower i d) := by
  let coeff := Icosahedral.powerOrder i (Pi.single 0 1) d 0
  let v := Icosahedral.reducedPower i d
  have expn (g : Icosahedral.A5) : realA5 i.succ g ^ d = coeff + reducedClassFunction v g := by
    have a := Icosahedral.full_coordinates i d (fun t => realA5 t g)
    rw [powered_eigen,trivialA5,mul_one,Fin.sum_univ_succ,trivialA5,one_mul] at a
    simpa only [coeff,v,reducedClassFunction,Icosahedral.reducedPower,mul_comm] using a
  have mass : ∑ g, reducedClassFunction v g = 0 := by
    simp only [reducedClassFunction]
    rw [sum_comm]; simp [← mul_sum,meanZero]
  have sz : Fintype.card Icosahedral.A5 = 60 := (Fintype.card_congr alternatingEnumeration).symm.trans (Fintype.card_fin _)
  funext g
  simp only [removeMean,expn,sum_add_distrib,mass,add_zero,sum_const,card_univ,sz,nsmul_eq_mul]
  ring

/-- The two column cones as sets of real class functions on actual group elements. -/
def a5ColumnCone (entire : Bool) : Set (Icosahedral.A5 → ℝ) :=
  reducedClassFunction '' {v | Icosahedral.InCone entire v}

theorem actual_power_threshold (entire : Bool) (i : Fin 4) (k : ℕ) :
    (0 < k ∧ ∀ d ≥ k, removeMean (fun g => realA5 i.succ g ^ d) ∈ a5ColumnCone entire) ↔
      Icosahedral.cutoff entire i ≤ k := by
  rw [← Icosahedral.sharp_entire_and_projected entire i k]
  apply and_congr_right; intro _
  apply forall_congr'; intro d
  apply forall_congr'; intro _
  rw [actual_projected_powers]
  constructor
  · rintro ⟨v,hv,eq⟩
    exact reduced_coordinates_unique eq ▸ hv
  · intro h; exact ⟨_,h,rfl⟩

theorem actual_pole_coordinates (i : Fin 5) :
    (∑ g, realA5 i g * (-realA5 1 g + realA5 2 g + realA5 4 g)) =
      (60:ℝ)*(![0,-1,1,0,1] i) := by
  simp only [mul_add,mul_neg,sum_add_distrib,sum_neg_distrib,a5Real_orthogonal]
  fin_cases i <;> norm_num

end TableCharacters

namespace Symmetric
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open Matrix
/-- Five successive dual order rows. The first slot is the current symmetric power. -/
abbrev State := Fin 5 → Fin 5 → ℤ
def start : State := ![![0,-1,1,0,1], 0, 0, 0, 0]
/-- Companion action for the inverse exterior polynomial of each A₅ irrep.
In dimensions 3,4,5 the exterior rows are respectively (V,V,1),
(4,3a+3b,4,1), and (5,3a+3b+4,3a+3b+4,5,1). -/
def advance (i : Fin 4) (y : State) : State :=
  let t := @Icosahedral.step ℤ _
  let first := ![
    t 0 (y 0) - t 0 (y 1) + y 2,
    t 1 (y 0) - t 1 (y 1) + y 2,
    t 2 (y 0) - (t 0 (y 1) + t 1 (y 1)) + t 2 (y 2) - y 3,
    t 3 (y 0) - (t 0 (y 1) + t 1 (y 1) + t 2 (y 1)) +
      (t 0 (y 2) + t 1 (y 2) + t 2 (y 2)) - t 3 (y 3) + y 4]
  ![first i, y 0, y 1, y 2, y 3]

private theorem tensor_sub (i : Fin 4) (x y : Fin 5 → ℤ) :
    Icosahedral.step i (x-y) = Icosahedral.step i x - Icosahedral.step i y := by
  funext j; fin_cases i <;> fin_cases j <;> simp [Icosahedral.step] <;> ring

private theorem advance_sub (i : Fin 4) (x y : State) : advance i (x-y) = advance i x - advance i y := by
  funext a; fin_cases a <;> fin_cases i <;> simp [advance,tensor_sub] <;> abel

def iter (i : Fin 4) (s : State) (n : ℕ) := (advance i)^[n] s

private theorem iter_sub (i : Fin 4) (x y : State) (n : ℕ) :
    iter i (x-y) n = iter i x n - iter i y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, Function.iterate_succ_apply'] at ih ⊢; rw [ih,advance_sub]

private theorem iter_add (i : Fin 4) (x : State) (n m : ℕ) :
    iter i x (n+m) = iter i (iter i x m) n := Function.iterate_add_apply ..

private def Positive (i : Fin 4) (s : State) := ∀ n, 0 ≤ iter i s n 0 0

private theorem positive_zero (i : Fin 4) : Positive i 0 := by
  have H : advance i 0 = 0 := by
    simpa using advance_sub i 0 0
  intro n; unfold iter; rw [Function.iterate_fixed H n]; rfl

private theorem positive_step (i : Fin 4) (x y : State) (p : ℕ) (hp : 0 < p)
    (step : iter i x p - x = y) (initial : ∀ k : Fin p, 0 ≤ iter i x k.val 0 0)
    (tail : Positive i y) : Positive i x := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < p
    · exact initial ⟨n,small⟩
    · let k := n-p
      have hk : k < n := by dsimp [k]; omega
      have he : k+p=n := by dsimp [k]; omega
      have diff := tail k
      rw [← step,iter_sub, ← iter_add, he] at diff
      change 0 ≤ iter i x n 0 0 - iter i x k 0 0 at diff
      linarith [ih k hk]

private def seed0_0 : State := ![![1, 5, 7, 7, 8], ![2, 3, 3, 5, 7], ![0, 3, 3, 3, 4], ![1, 0, 2, 2, 3], ![-1, 0, 1, 2, 1]]
private def seed0_1 : State := ![![1, 4, 4, 5, 6], ![0, 2, 3, 5, 6], ![1, 2, 4, 4, 4], ![1, 3, 1, 3, 4], ![1, 3, 2, 1, 3]]
private def seed0_2 : State := ![![1, 2, 2, 3, 5], ![1, 3, 3, 4, 3], ![1, 2, 2, 3, 5], ![0, 3, 3, 3, 4], ![2, 2, 2, 4, 4]]
private theorem sym0_tail : Positive 0 seed0_0 := by
  apply positive_step 0 seed0_0 seed0_1 2 (by decide) (by decide) (by decide)
  apply positive_step 0 seed0_1 seed0_2 5 (by decide) (by decide) (by decide)
  apply positive_step 0 seed0_2 0 6 (by decide) (by decide) (by decide)
  exact positive_zero _
private def seed1_0 : State := ![![1, 5, 7, 7, 8], ![2, 3, 3, 5, 7], ![0, 3, 3, 3, 4], ![1, 0, 2, 2, 3], ![1, 1, 2, 0, 1]]
private def seed1_1 : State := ![![1, 4, 4, 5, 6], ![2, 3, 4, 3, 6], ![1, 2, 4, 4, 4], ![1, 3, 1, 3, 4], ![-1, 2, 1, 3, 3]]
private def seed1_2 : State := ![![1, 2, 2, 3, 5], ![1, 3, 3, 4, 3], ![1, 2, 2, 3, 5], ![0, 3, 3, 3, 4], ![2, 2, 2, 4, 4]]
private theorem sym1_tail : Positive 1 seed1_0 := by
  apply positive_step 1 seed1_0 seed1_1 2 (by decide) (by decide) (by decide)
  apply positive_step 1 seed1_1 seed1_2 5 (by decide) (by decide) (by decide)
  apply positive_step 1 seed1_2 0 6 (by decide) (by decide) (by decide)
  exact positive_zero _
private def seed2_0 : State := ![![4, 13, 15, 18, 24], ![3, 8, 8, 11, 16], ![1, 5, 5, 6, 9], ![1, 2, 2, 3, 5], ![0, 2, 0, 1, 2]]
private def seed2_1 : State := ![![3, 8, 4, 9, 13], ![1, 5, 7, 7, 8], ![2, 3, 3, 5, 7], ![0, 3, 3, 3, 4], ![1, 0, 2, 2, 3]]
private def seed2_2 : State := ![![2, 2, 6, 6, 7], ![1, 4, 4, 5, 6], ![1, 5, 1, 4, 6], ![1, 2, 4, 4, 4], ![1, 3, 1, 3, 4]]
private def seed2_3 : State := ![![0, 2, 0, 1, 2], ![0, 2, 0, 1, 2], ![1, -3, 5, 2, 1], ![0, 2, 0, 1, 2], ![0, 2, 0, 1, 2]]
private def seed2_4 : State := ![![0, -5, 5, 0, 0], ![0, 0, 0, 0, 0], ![0, 5, -5, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
private theorem sym2_tail : Positive 2 seed2_0 := by
  apply positive_step 2 seed2_0 seed2_1 1 (by decide) (by decide) (by decide)
  apply positive_step 2 seed2_1 seed2_2 2 (by decide) (by decide) (by decide)
  apply positive_step 2 seed2_2 seed2_3 2 (by decide) (by decide) (by decide)
  apply positive_step 2 seed2_3 seed2_4 3 (by decide) (by decide) (by decide)
  apply positive_step 2 seed2_4 0 5 (by decide) (by decide) (by decide)
  exact positive_zero _
private def seed3_0 : State := ![![12, 29, 31, 42, 54], ![8, 16, 16, 24, 30], ![3, 8, 8, 11, 16], ![2, 3, 3, 5, 7], ![1, 1, 1, 2, 2]]
private def seed3_1 : State := ![![7, 21, 19, 27, 37], ![4, 13, 15, 18, 24], ![5, 8, 8, 13, 14], ![1, 5, 5, 6, 9], ![1, 2, 2, 3, 5]]
private def seed3_2 : State := ![![7, 19, 21, 27, 34], ![8, 17, 15, 24, 24], ![2, 13, 11, 14, 23], ![3, 8, 10, 12, 15], ![4, 6, 6, 10, 9]]
private def seed3_3 : State := ![![5, 18, 14, 21, 26], ![6, 12, 16, 20, 23], ![3, 12, 14, 16, 22], ![4, 11, 11, 15, 19], ![4, 11, 9, 14, 15]]
private def seed3_4 : State := ![![2, 1, 7, 6, 8], ![1, 7, 3, 6, 7], ![2, 6, 2, 6, 8], ![1, 7, 3, 6, 7], ![2, 1, 7, 6, 8]]
private def seed3_5 : State := ![![0, 0, 0, 0, 0], ![0, -5, 5, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 5, -5, 0, 0]]
private theorem sym3_tail : Positive 3 seed3_0 := by
  apply positive_step 3 seed3_0 seed3_1 1 (by decide) (by decide) (by decide)
  apply positive_step 3 seed3_1 seed3_2 2 (by decide) (by decide) (by decide)
  apply positive_step 3 seed3_2 seed3_3 3 (by decide) (by decide) (by decide)
  apply positive_step 3 seed3_3 seed3_4 3 (by decide) (by decide) (by decide)
  apply positive_step 3 seed3_4 seed3_5 6 (by decide) (by decide) (by decide)
  apply positive_step 3 seed3_5 0 5 (by decide) (by decide) (by decide)
  exact positive_zero _
theorem symmetric_powers (i : Fin 4) (d : ℕ) (hd : 2 ≤ d) :
    0 ≤ iter i start d 0 0 := by
  by_cases small : d < 5
  · interval_cases d <;> fin_cases i <;> decide
  · let n := d-5
    have he : d=n+5 := by dsimp [n]; omega
    rw [he, iter_add]
    fin_cases i
    · change 0 ≤ iter 0 (iter 0 start 5) n 0 0
      rw [show iter 0 start 5 = seed0_0 by decide]; exact sym0_tail n
    · change 0 ≤ iter 1 (iter 1 start 5) n 0 0
      rw [show iter 1 start 5 = seed1_0 by decide]; exact sym1_tail n
    · change 0 ≤ iter 2 (iter 2 start 5) n 0 0
      rw [show iter 2 start 5 = seed2_0 by decide]; exact sym2_tail n
    · change 0 ≤ iter 3 (iter 3 start 5) n 0 0
      rw [show iter 3 start 5 = seed3_0 by decide]; exact sym3_tail n
end Symmetric

namespace Orders
/-- Test actual sums of trivial and irreducible classes in a based representation
semiring. The order functional is additive. A duality-invariant order includes
every irreducible in the two real character tables considered here. -/
theorem all_reducible_squares {R : Type*} [CommSemiring R] [StarRing R]
    (b : R →+ ℤ) (actual : AddSubmonoid R) (trivial : (1 : R) ∈ actual)
    (base_regular : b 1 = 0) (squares : ∀ V ∈ actual, 0 ≤ b (V * star V))
    (ρ : R) (hρ : ρ ∈ actual) : 0 ≤ b ρ + b (star ρ) := by
  apply Slice.reducible_square_test _ _ (b (ρ * star ρ))
  intro m
  have h := squares (m • (1 : R) + ρ) (actual.add_mem (actual.nsmul_mem trivial m) hρ)
  have prod : (m • (1 : R) + ρ) * star (m • (1 : R) + ρ) =
      (m*m) • (1 : R) + m • ρ + m • (star ρ) + ρ * star ρ := by
    simp [nsmul_eq_mul, star_add]; ring
  rw [prod] at h
  simp only [map_add, map_nsmul, base_regular, nsmul_zero, zero_add] at h
  simpa only [nsmul_eq_mul, mul_add] using h

theorem no_self_dual_pole {R : Type*} [CommSemiring R] [StarRing R]
    (b : R →+ ℤ) (actual : AddSubmonoid R) (trivial : (1 : R) ∈ actual)
    (base_regular : b 1 = 0) (squares : ∀ V ∈ actual, 0 ≤ b (V * star V))
    (ρ : R) (hρ : ρ ∈ actual) (hdual : b (star ρ) = b ρ) : 0 ≤ b ρ := by
  have := all_reducible_squares b actual trivial base_regular squares ρ hρ
  omega

/-- The representation semiring of the cyclic group of order three in the
basis 1, λ, λ². The kth convolution coefficient of V times its dual counts
pairs of characters with difference k. -/
def cyc3Square (a : ZMod 3 → ℕ) (k : ZMod 3) : ℕ := ∑ i, a (k+i)*a i

theorem cyc3_all_squares (a : ZMod 3 → ℕ) :
    -(cyc3Square a 1 : ℤ) + cyc3Square a 2 = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod 3)) (fun i => a (2+i)*a i)
  change -((∑ i, a (1+i)*a i : ℕ) : ℤ) + ((∑ i, a (2+i)*a i : ℕ) : ℤ) = 0
  rw [← h]
  have shift (i : ZMod 3) : 2 + (i+1) = i := by rw [add_comm i 1, ← add_assoc, show (2+1 : ZMod 3) = 0 by decide, zero_add]
  change -((∑ i, a (1+i)*a i : ℕ) : ℤ) + ((∑ i, a (2+(i+1))*a (i+1) : ℕ) : ℤ) = 0
  simp_rw [shift]
  have same (i : ZMod 3) : a (1+i)*a i = a i*a (i+1) := by rw [add_comm 1, mul_comm]
  simp only [same, neg_add_cancel]

end Orders

namespace Arch
open LangSilvermanConjecture.Arithmetic.AbelianHeights
open scoped ENNReal TensorProduct
open MeasureTheory
variable {L K U V : Type} [Field L] [Field K] [Field U] [Field V]
  [Algebra L K] [Algebra L U] [Algebra L V] {k : ℕ}

abbrev Sheet {g : ℕ} (m : TopFormModel L K g) (s : L →+* ℂ) (z : Fin g → ℂ) :=
  {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j}

def density {g : ℕ} (m : TopFormModel L K g) (s : L →+* ℂ) (z : Fin g → ℂ) : ℝ≥0∞ :=
  ∑' φ : Sheet m s z, (‖φ.val m.coeff‖₊ : ℝ≥0∞)^2

structure ProductChart (m : TopFormModel L K 1) (p : TopFormModel L U k)
    (q : TopFormModel L V (k+1)) where
  tensor : (m.ring ⊗[L] p.ring) ≃ₐ[L] q.ring
  first : q.coord 0 = tensor (m.coord 0 ⊗ₜ[L] 1)
  next : ∀ i, q.coord i.succ = tensor (1 ⊗ₜ[L] p.coord i)
  coefficient : q.coeff = tensor (m.coeff ⊗ₜ[L] p.coeff)

namespace ProductChart
variable {m : TopFormModel L K 1} {p : TopFormModel L U k} {q : TopFormModel L V (k+1)}
variable (P : ProductChart m p q) (s : L →+* ℂ) (z : Fin (k+1) → ℂ)

private def leftMap := P.tensor.toAlgHom.comp
    (Algebra.TensorProduct.includeLeft : m.ring →ₐ[L] m.ring ⊗[L] p.ring)
private def rightMap := P.tensor.toAlgHom.comp
    (Algebra.TensorProduct.includeRight : p.ring →ₐ[L] m.ring ⊗[L] p.ring)

private def split (φ : Sheet q s z) :
    Sheet m s (fun _ => z 0) × Sheet p s (fun i => z i.succ) := by
  refine (⟨φ.val.comp P.leftMap.toRingHom, ?_, ?_⟩,
          ⟨φ.val.comp P.rightMap.toRingHom, ?_, ?_⟩)
  · ext a; exact (congrArg φ.val (P.leftMap.commutes a)).trans (RingHom.congr_fun φ.2.1 a)
  · intro i; have hi : i = 0 := Subsingleton.elim _ _; subst i
    exact (congrArg φ.val P.first.symm).trans (φ.2.2 0)
  · ext a; exact (congrArg φ.val (P.rightMap.commutes a)).trans (RingHom.congr_fun φ.2.1 a)
  · intro i; exact (congrArg φ.val (P.next i).symm).trans (φ.2.2 _)

private def asAlg {A : Type} [CommRing A] [Algebra L A]
    (φ : A →+* ℂ) (h : φ.comp (algebraMap L A) = s) :
    letI := s.toAlgebra; A →ₐ[L] ℂ := by
  letI := s.toAlgebra
  exact ⟨φ, RingHom.congr_fun h⟩

private theorem split_bijective : Function.Bijective (P.split s z) := by
  let _ := s.toAlgebra
  constructor
  · intro φ ψ eq
    have l := congrArg (fun b => (b.1 : m.ring →+* ℂ)) eq
    have r := congrArg (fun b => (b.2 : p.ring →+* ℂ)) eq
    let F := (asAlg s φ.val φ.2.1).comp P.tensor.toAlgHom
    let G := (asAlg s ψ.val ψ.2.1).comp P.tensor.toAlgHom
    have h : F = G := Algebra.TensorProduct.ext (AlgHom.ext <| RingHom.congr_fun l)
      (AlgHom.ext <| RingHom.congr_fun r)
    apply Subtype.ext; ext a
    obtain ⟨b,rfl⟩ := P.tensor.surjective a
    exact DFunLike.congr_fun h b
  · rintro ⟨a,b⟩
    let f := asAlg s a.val a.2.1
    let g := asAlg s b.val b.2.1
    let φ := (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp P.tensor.symm.toAlgHom
    have ev (u : m.ring) (v : p.ring) : φ (P.tensor (u ⊗ₜ[L] v)) = a.val u * b.val v := by
      simp [φ, f, g, asAlg]
    refine ⟨⟨φ.toRingHom, RingHom.ext φ.commutes, ?_⟩, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · rw [P.first]; change φ _ = _; rw [ev, map_one, mul_one]; exact a.2.2 0
      · rw [P.next]; change φ _ = _; rw [ev, map_one, one_mul]; exact b.2.2 j
    · apply Prod.ext
      · apply Subtype.ext; ext u
        change φ (P.tensor (u ⊗ₜ[L] 1)) = _
        rw [ev, map_one, mul_one]
      · apply Subtype.ext; ext v
        change φ (P.tensor (1 ⊗ₜ[L] v)) = _
        rw [ev, map_one, one_mul]

def sheetEquiv : Sheet q s z ≃ Sheet m s (fun _ => z 0) × Sheet p s (fun i => z i.succ) :=
  Equiv.ofBijective _ (P.split_bijective s z)

include P

theorem density_product : density q s z =
    density m s (fun _ => z 0) * density p s (fun i => z i.succ) := by
  have coeff (φ : Sheet q s z) : φ.val q.coeff =
      ((P.sheetEquiv s z φ).1.val m.coeff) * ((P.sheetEquiv s z φ).2.val p.coeff) := by
    change φ.val q.coeff = φ.val (P.tensor (m.coeff ⊗ₜ[L] 1)) * φ.val (P.tensor (1 ⊗ₜ[L] p.coeff))
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, P.coefficient]
  unfold density
  simp_rw [coeff, nnnorm_mul, ENNReal.coe_mul, mul_pow]
  rw [(P.sheetEquiv s z).tsum_eq (fun ab => (‖ab.1.val m.coeff‖₊ : ℝ≥0∞)^2 *
    (‖ab.2.val p.coeff‖₊ : ℝ≥0∞)^2), ENNReal.tsum_prod (f := fun (a : Sheet m s (fun _ => z 0)) (b : Sheet p s (fun i => z i.succ)) => (‖a.val m.coeff‖₊ : ℝ≥0∞)^2 * (‖b.val p.coeff‖₊ : ℝ≥0∞)^2)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

set_option backward.isDefEq.respectTransparency false in
theorem archSqNorm_step (hm : AEMeasurable (density m s) volume)
    (hp : AEMeasurable (density p s) volume) :
    q.archSqNorm s = m.archSqNorm s * p.archSqNorm s := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he := volume_preserving_funUnique (Fin 1) ℂ
  let f := fun x : ℂ => density m s (fun _ => x)
  have hf : AEMeasurable f volume := hm.comp_quasiMeasurePreserving he.symm.quasiMeasurePreserving
  have firstInt : ∫⁻ x, f x = m.archSqNorm s :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding (density m s))
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) 0
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℂ) 0
  change (∫⁻ z, density q s z) = _
  simp_rw [P.density_product]
  have hsplit : (∫⁻ z : Fin (k+1) → ℂ, f (z 0) * density p s (fun i => z i.succ)) =
      ∫⁻ b : ℂ × (Fin k → ℂ), f b.1 * density p s b.2 := by
    simpa [E, MeasurableEquiv.piFinSuccAbove, Fin.zero_succAbove, Fin.tail_def] using
      hE.lintegral_comp_emb E.measurableEmbedding (fun b => f b.1 * density p s b.2)
  rw [hsplit, ← firstInt]
  exact lintegral_prod_mul hf hp
end ProductChart

/-- A tower of tensor-product coordinate rings with their actual top forms. -/
theorem archSqNorm_power {K' : ℕ → Type} [∀ d, Field (K' d)] [∀ d, Algebra L (K' d)]
    (m : TopFormModel L K 1) (p : (n : ℕ) → TopFormModel L (K' n) (n+1))
    (charts : ∀ n, ProductChart m (p n) (p (n+1))) (s : L →+* ℂ)
    (base : (p 0).archSqNorm s = m.archSqNorm s) (hm : AEMeasurable (density m s) volume)
    (meas : ∀ n, AEMeasurable (density (p n) s) volume) (n : ℕ) :
    (p n).archSqNorm s = (m.archSqNorm s)^(n+1) := by
  induction n with
  | zero => simpa using base
  | succ n ih => rw [(charts n).archSqNorm_step s hm (meas n), ih, pow_succ _ (n+1), mul_comm]
end Arch

namespace Arch
open LangSilvermanConjecture.Arithmetic.AbelianHeights MeasureTheory Set Topology
open scoped ENNReal BigOperators Classical

private theorem fiber_sum_measurable {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (π : X → Y) (hπ : Continuous π)
    (weight : X → ℝ≥0∞) (hw : Continuous weight) :
    Measurable (fun y => ∑' x : {x // π x = y}, weight x.val) := by
  apply measurable_of_Ioi
  intro r
  let S (n : ℕ) : Set (Y × (Fin n → X)) := {v | (∀ i, π (v.2 i) = v.1) ∧
    Function.Injective v.2 ∧ r < ∑ i, weight (v.2 i)}
  have B (n : ℕ) : MeasurableSet (Prod.fst '' S n) := by
    have closed : IsClosed {v : Y × (Fin n → X) | ∀ i, π (v.2 i) = v.1} := by
      simp only [ofPred_forall]; apply isClosed_iInter; intro i
      exact isClosed_eq (hπ.comp ((continuous_apply i).comp continuous_snd)) continuous_fst
    have op : IsOpen {v : Y × (Fin n → X) | Function.Injective v.2} := by
      change IsOpen {v : Y × (Fin n → X) | ∀ i j, v.2 i = v.2 j → i = j}
      simp only [ofPred_forall]; apply isOpen_iInter_of_finite; intro i
      apply isOpen_iInter_of_finite; intro j
      by_cases h : i = j
      · simp [h]
      · simp only [h, imp_false]
        exact (isClosed_eq ((continuous_apply i).comp continuous_snd)
          ((continuous_apply j).comp continuous_snd)).isOpen_compl
    have ow : IsOpen {v : Y × (Fin n → X) | r < ∑ i, weight (v.2 i)} := by
      apply isOpen_lt continuous_const; fun_prop
    have loc : IsLocallyClosed (S n) := closed.isLocallyClosed.inter (op.inter ow).isLocallyClosed
    let _ := loc.locallyCompactSpace
    have sc : IsSigmaCompact (S n) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    obtain ⟨K,hK,eq⟩ := sc.image continuous_fst
    rw [← eq]; exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet
  have eq : (fun y => ∑' x : {x // π x = y}, weight x.val) ⁻¹' Ioi r = ⋃ n, Prod.fst '' S n := by
    ext y; simp only [mem_preimage, mem_Ioi, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff, mem_iUnion]
    constructor
    · rintro ⟨t,ht⟩
      let e := t.equivFin.symm
      let f := fun i => (e i).val.val
      refine ⟨t.card, (y,f), ⟨fun i => (e i).val.property,
        Subtype.val_injective.comp (Subtype.val_injective.comp e.injective), ?_⟩,rfl⟩
      have hs := e.sum_comp (fun a => weight a.val.val)
      change r < ∑ i, weight (e i).val.val
      rw [hs]; exact (Finset.sum_coe_sort t (fun x => weight x.val)).symm ▸ ht
    · rintro ⟨n,⟨y',f⟩,⟨hf,hinj,hw'⟩,rfl⟩
      let e : Fin n ↪ {x // π x = y'} :=
        ⟨fun i => ⟨f i,hf i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩
      refine ⟨Finset.univ.map e,?_⟩
      rw [Finset.sum_map]; exact hw'
  rw [eq]; exact MeasurableSet.iUnion B

private def rootsSpace {L A : Type} [Field L] [CommRing A] [Algebra L A] {n : ℕ}
    (p : MvPolynomial (Fin n) L →ₐ[L] A) (s : L →+* ℂ) : Set (Fin n → ℂ) :=
  {x | ∀ P, p P = 0 → MvPolynomial.eval₂ s x P = 0}

private theorem eval_cont {L : Type} [Field L] {n : ℕ} (s : L →+* ℂ) (P : MvPolynomial (Fin n) L) :
    Continuous fun x => MvPolynomial.eval₂ s x P := by
  simp_rw [MvPolynomial.eval₂_eq_eval_map]; exact MvPolynomial.continuous_eval _

private theorem roots_closed {L A : Type} [Field L] [CommRing A] [Algebra L A] {n : ℕ}
    (p : MvPolynomial (Fin n) L →ₐ[L] A) (s : L →+* ℂ) : IsClosed (rootsSpace p s) := by
  unfold rootsSpace; simp only [ofPred_forall]
  apply isClosed_iInter; intro P
  apply isClosed_iInter; intro _
  exact isClosed_eq (eval_cont s P) continuous_const

private def extendRoot {L A : Type} [Field L] [CommRing A] [Algebra L A] {n : ℕ}
    (p : MvPolynomial (Fin n) L →ₐ[L] A) (hp : Function.Surjective p) (s : L →+* ℂ)
    (x : rootsSpace p s) : A →+* ℂ :=
  p.toRingHom.liftOfSurjective hp ⟨MvPolynomial.eval₂Hom s x.val,fun P h => x.property P h⟩

private theorem extend_eval {L A : Type} [Field L] [CommRing A] [Algebra L A] {n : ℕ}
    (p : MvPolynomial (Fin n) L →ₐ[L] A) (hp : Function.Surjective p) (s : L →+* ℂ)
    (x : rootsSpace p s) (P : MvPolynomial (Fin n) L) :
    extendRoot p hp s x (p P) = MvPolynomial.eval₂ s x.val P :=
  p.toRingHom.liftOfSurjective_comp_apply hp _ P

theorem density_measurable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : TopFormModel L K g) (s : L →+* ℂ) : Measurable (density m s) := by
  obtain ⟨n,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (m.ring.fg_iff_finiteType.mp m.ring_fg)
  let X := rootsSpace p s
  let _ := (roots_closed p s).isLocallyClosed.locallyCompactSpace
  let F := extendRoot p hp s
  have hc (u : m.ring) : Continuous (fun x : X => F x u) := by
    obtain ⟨P,rfl⟩ := hp u
    simp only [F,extend_eval]; exact (eval_cont s P).comp continuous_subtype_val
  let π := fun x : X => fun i => F x (m.coord i)
  let w := fun x : X => (‖F x m.coeff‖₊ : ℝ≥0∞)^2
  have hπ : Continuous π := continuous_pi fun i => hc _
  have hw : Continuous w := by dsimp [w]; fun_prop (disch := apply hc)
  have total := fiber_sum_measurable π hπ w hw
  convert total using 1
  funext z
  let ev := fun (f : Sheet m s z) (i : Fin n) => f.val (p (MvPolynomial.X i))
  have evpoly (f : Sheet m s z) (P : MvPolynomial (Fin n) L) :
      f.val (p P) = MvPolynomial.eval₂ s (ev f) P := by
    have eq : f.val.comp p.toRingHom = MvPolynomial.eval₂Hom s (ev f) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        exact (congrArg f.val (p.commutes a)).trans (RingHom.congr_fun f.2.1 a)
      · intro i; simp [ev]
    exact RingHom.congr_fun eq P
  let root (f : Sheet m s z) : X := ⟨ev f, fun P h => by rw [← evpoly, h, map_zero]⟩
  have recover (f : Sheet m s z) (u : m.ring) : F (root f) u = f.val u := by
    obtain ⟨P,rfl⟩ := hp u; exact (extend_eval p hp s (root f) P).trans (evpoly f P).symm
  have base (x : X) : (F x).comp (algebraMap L m.ring) = s := by
    ext a
    change F x (algebraMap L m.ring a) = _
    rw [← p.commutes a]
    exact (extend_eval p hp s x (MvPolynomial.C a)).trans (MvPolynomial.eval₂_C ..)
  let e : Sheet m s z ≃ {x : X // π x = z} :=
    { toFun := fun f => ⟨root f,funext fun i => (recover f _).trans (f.2.2 i)⟩
      invFun := fun x => ⟨F x.val,base _,congrFun x.property⟩
      left_inv := fun f => Subtype.ext (RingHom.ext (recover f))
      right_inv := fun x => Subtype.ext <| Subtype.ext <| funext fun i =>
        (extend_eval p hp s x.val (MvPolynomial.X i)).trans (MvPolynomial.eval₂_X ..) }
  change (∑' f : Sheet m s z, (‖f.val m.coeff‖₊ : ℝ≥0∞)^2) = _
  rw [← e.tsum_eq (fun x => w x.val)]
  exact tsum_congr fun f => by change _ = (‖F (root f) m.coeff‖₊ : ℝ≥0∞)^2; rw [recover]
end Arch

namespace Arch
open LangSilvermanConjecture.Arithmetic.AbelianHeights MeasureTheory
open scoped ENNReal TensorProduct
variable {L K : Type} [Field L] [Field K] [Algebra L K]

/-- One affine product step, including the product function field. -/
structure ModelObject (L : Type) [Field L] (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [base : Algebra L K]
  form : TopFormModel L K d
attribute [instance] ModelObject.field ModelObject.base

/-- Recursive chart atlas with the original one-factor object as its actual initial term. -/
def prodModel (m : TopFormModel L K 1)
    (next : (d : ℕ) → (p : ModelObject L (d+1)) →
      {q : ModelObject L (d+1+1) // ProductChart m p.form q.form |> Nonempty}) :
    (n : ℕ) → ModelObject L (n+1)
  | 0 => { K := K, form := m }
  | n+1 => (next n (prodModel m next n)).val

theorem archSqNorm_prodModel (m : TopFormModel L K 1)
    (next : (d : ℕ) → (p : ModelObject L (d+1)) →
      {q : ModelObject L (d+1+1) // Nonempty (ProductChart m p.form q.form)})
    (s : L →+* ℂ) (n : ℕ) :
    (prodModel m next n).form.archSqNorm s = (m.archSqNorm s)^(n+1) := by
  induction n with
  | zero => exact (pow_one _).symm
  | succ n ih =>
    let p := prodModel m next n
    obtain ⟨P⟩ := (next n p).property
    rw [prodModel, P.archSqNorm_step s (density_measurable m s).aemeasurable
      (density_measurable p.form s).aemeasurable, pow_succ _ (n+1), ← ih]
    exact mul_comm _ _
end Arch

namespace Arch
open LangSilvermanConjecture.Arithmetic.AbelianHeights Algebra Set
open scoped TensorProduct Classical
variable {L : Type} [Field L]
private def both {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    {ι κ : Type} (x : ι → A) (y : κ → B) : ι ⊕ κ → A ⊗[L] B :=
  Sum.elim (fun i => x i ⊗ₜ[L] 1) (fun j => 1 ⊗ₜ[L] y j)

private theorem tensor_independent {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    {ι κ : Type} (x : ι → A) (y : κ → B) (hx : AlgebraicIndependent L x)
    (hy : AlgebraicIndependent L y) : AlgebraicIndependent L (both (L := L) x y) := by
  let e := MvPolynomial.tensorEquivSum L ι κ L
  let f := Algebra.TensorProduct.map (MvPolynomial.aeval x : MvPolynomial ι L →ₐ[L] A)
    (MvPolynomial.aeval y : MvPolynomial κ L →ₐ[L] B)
  have inj : Function.Injective f := TensorProduct.map_injective_of_flat_flat
    (MvPolynomial.aeval x).toLinearMap (MvPolynomial.aeval y).toLinearMap hx hy
  have eq : MvPolynomial.aeval (both (L := L) x y) = f.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i; cases i with
    | inl i =>
      have H : e.symm (MvPolynomial.X (.inl i)) = MvPolynomial.X i ⊗ₜ[L] 1 := by
        apply e.injective; simp [e]
      simp [H, f, both]
    | inr j =>
      have H : e.symm (MvPolynomial.X (.inr j)) = 1 ⊗ₜ[L] MvPolynomial.X j := by
        apply e.injective; simp [e]
      simp [H, f, both]
  rw [algebraicIndependent_iff_injective_aeval,eq]
  exact inj.comp e.symm.injective

/-- Transport an individual algebraic dependence along an embedding when all
basis coordinates land in the new coefficient subalgebra. -/
private theorem algebraic_image {A C : Type} [CommRing A] [CommRing C] [Algebra L A] [Algebra L C]
    {ι : Type} (x : ι → A) (hx : IsTranscendenceBasis L x) (f : A →ₐ[L] C)
    (hf : Function.Injective f) (S : Subalgebra L C) (mem : ∀ i, f (x i) ∈ S) (a : A) :
    IsAlgebraic S (f a) := by
  let P := Algebra.adjoin L (Set.range x)
  have le : P ≤ S.comap f := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact mem i)
  let j : P →+* S := (f.toRingHom.comp P.val.toRingHom).codRestrict S.toSubring fun b => le b.property
  have hj : Function.Injective j := fun u v h => Subtype.ext (hf (congrArg Subtype.val h))
  obtain ⟨p,ne,hp⟩ := hx.isAlgebraic.isAlgebraic a
  refine ⟨p.map j, fun hz => ne ((Polynomial.map_injective j hj) (hz.trans (Polynomial.map_zero j).symm)), ?_⟩
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
  change p.eval₂ (f.toRingHom.comp (algebraMap P A)) (f a) = 0
  exact (Polynomial.hom_eval₂ p (algebraMap P A) f.toRingHom a).symm.trans
    (show f ((Polynomial.aeval a) p) = 0 by rw [hp,map_zero])

private theorem tensor_basis {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    [Nontrivial A] [Nontrivial B] [IsDomain (A ⊗[L] B)] {ι κ : Type}
    (x : ι → A) (y : κ → B) (hx : IsTranscendenceBasis L x) (hy : IsTranscendenceBasis L y) :
    IsTranscendenceBasis L (both (L := L) x y) := by
  apply (tensor_independent x y hx.1 hy.1).isTranscendenceBasis_iff_isAlgebraic.mpr
  let S := Algebra.adjoin L (range (both (L := L) x y))
  let P := Subalgebra.algebraicClosure S (A ⊗[L] B)
  have left (a : A) : a ⊗ₜ[L] (1:B) ∈ P := by
    change IsAlgebraic S ((Algebra.TensorProduct.includeLeft : A →ₐ[L] A ⊗[L] B) a)
    exact algebraic_image x hx _
      (Algebra.TensorProduct.includeLeft_injective (S := L) (algebraMap L B).injective) S
      (fun i => Algebra.subset_adjoin ⟨Sum.inl i,rfl⟩) a
  have right (b : B) : (1:A) ⊗ₜ[L] b ∈ P := by
    change IsAlgebraic S ((Algebra.TensorProduct.includeRight : B →ₐ[L] A ⊗[L] B) b)
    exact algebraic_image y hy _
      (Algebra.TensorProduct.includeRight_injective (algebraMap L A).injective) S
      (fun j => Algebra.subset_adjoin ⟨Sum.inr j,rfl⟩) b
  constructor; intro c
  change c ∈ P
  induction c using TensorProduct.inductionOn with
  | tmul a b => simpa using P.mul_mem (left a) (right b)
  | add a b ha hb => exact P.add_mem ha hb

/-- Embed an affine finite-type domain, its coordinates and its coefficient
in its fraction field and build the archive's literal top-form record. -/
def affineModel (A : Type) [CommRing A] [IsDomain A] [Algebra L A] [Algebra.FiniteType L A]
    {d : ℕ} (x : Fin d → A) (hx : IsTranscendenceBasis L x) (c : A) (hc : c ≠ 0) :
    TopFormModel L (FractionRing A) d := by
  let f := IsScalarTower.toAlgHom L A (FractionRing A)
  let e := AlgEquiv.ofInjective f (IsFractionRing.injective ..)
  letI := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  exact {
    ring := f.range
    ring_fg := f.range.fg_iff_finiteType.mpr (Algebra.FiniteType.of_surjective e.toAlgHom e.surjective)
    isFractionRing := IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv (by intro v; exact (congrArg Subtype.val (e.apply_symm_apply v)).symm)
    coord := fun i => e (x i)
    isTranscendenceBasis := hx.algebraMap_comp
    coeff := e c
    coeff_ne_zero := (map_ne_zero_iff e e.injective).2 hc }

variable {K U : Type} [Field K] [Field U] [Algebra L K] [Algebra L U] {k : ℕ}
private def indices (k : ℕ) : Fin (k+1) ≃ Fin 1 ⊕ Fin k where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ => rfl) i
  right_inv i := by cases i with | inl j => fin_cases j; rfl | inr j => rfl

/-- A binary product with no pre-existing chart or transcendence-basis witness.
The tensor domain condition is exactly what permits taking a product function field. -/
def affineProduct (m : TopFormModel L K 1) (p : TopFormModel L U k) [IsDomain (m.ring ⊗[L] p.ring)] :
    TopFormModel L (FractionRing (m.ring ⊗[L] p.ring)) (k+1) := by
  letI := m.ring.fg_iff_finiteType.mp m.ring_fg
  letI := p.ring.fg_iff_finiteType.mp p.ring_fg
  letI : Algebra.FiniteType L (m.ring ⊗[L] p.ring) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType L m.ring) (inferInstance : Algebra.FiniteType m.ring (m.ring ⊗[L] p.ring))
  have hm := IsTranscendenceBasis.of_comp m.ring.val Subtype.val_injective m.isTranscendenceBasis
  have hp := IsTranscendenceBasis.of_comp p.ring.val Subtype.val_injective p.isTranscendenceBasis
  let t := both (L := L) m.coord p.coord
  have basis : IsTranscendenceBasis L (t ∘ indices k) := (tensor_basis m.coord p.coord hm hp).comp_equiv _
  apply affineModel _ (t ∘ indices k) basis (m.coeff ⊗ₜ[L] p.coeff)
  have a := Algebra.TensorProduct.includeLeft_injective (S := L) (A := m.ring) (algebraMap L p.ring).injective
  have b := Algebra.TensorProduct.includeRight_injective (B := p.ring) (A := m.ring) (algebraMap L m.ring).injective
  have h := mul_ne_zero ((map_ne_zero_iff _ a).mpr m.coeff_ne_zero) ((map_ne_zero_iff _ b).mpr p.coeff_ne_zero)
  change m.coeff ⊗ₜ[L] (1:p.ring) * ((1:m.ring) ⊗ₜ[L] p.coeff) ≠ 0 at h
  simpa using h

def affineProductChart (m : TopFormModel L K 1) (p : TopFormModel L U k) [IsDomain (m.ring ⊗[L] p.ring)] :
    ProductChart m p (affineProduct m p) where
  tensor := AlgEquiv.ofInjective (IsScalarTower.toAlgHom L (m.ring ⊗[L] p.ring) _) (IsFractionRing.injective ..)
  first := by rfl
  next := by intro i; rfl
  coefficient := rfl

theorem affine_product_norm (m : TopFormModel L K 1) (p : TopFormModel L U k) [IsDomain (m.ring ⊗[L] p.ring)]
    (s : L →+* ℂ) : (affineProduct m p).archSqNorm s = m.archSqNorm s * p.archSqNorm s :=
  (affineProductChart m p).archSqNorm_step s (density_measurable m s).aemeasurable (density_measurable p s).aemeasurable
end Arch

namespace Arch
open LangSilvermanConjecture.Arithmetic.AbelianHeights
open scoped TensorProduct
variable {L K : Type} [Field L] [Field K] [Algebra L K]

/-- Geometric integrality on the affine ring, expressed by extending the field
of constants. It permits the actual tensor chart to be constructed at each stage. -/
def IntegralAfterFieldChange (m : TopFormModel L K 1) : Prop :=
  ∀ (U : Type) [Field U] [Algebra L U], IsDomain (m.ring ⊗[L] U)

private theorem tensor_domain (m : TopFormModel L K 1) (h : IntegralAfterFieldChange m)
    {U : Type} [Field U] [Algebra L U] {d : ℕ} (p : TopFormModel L U d) :
    IsDomain (m.ring ⊗[L] p.ring) := by
  let _ := h U
  let f := Algebra.TensorProduct.map (AlgHom.id L m.ring) p.ring.val
  exact Function.Injective.isDomain f (TensorProduct.map_injective_of_flat_flat
    (AlgHom.id L m.ring).toLinearMap p.ring.val.toLinearMap Function.injective_id Subtype.val_injective)

def tensorPowerModel (m : TopFormModel L K 1) (h : IntegralAfterFieldChange m) :
    (n : ℕ) → ModelObject L (n+1) :=
  prodModel m (fun n p => by
    letI := tensor_domain m h p.form
    exact ⟨{ K := FractionRing (m.ring ⊗[L] p.form.ring), form := affineProduct m p.form },
      ⟨affineProductChart m p.form⟩⟩)

theorem archSqNorm_tensorPower (m : TopFormModel L K 1) (h : IntegralAfterFieldChange m)
    (s : L →+* ℂ) (n : ℕ) : (tensorPowerModel m h n).form.archSqNorm s = (m.archSqNorm s)^(n+1) :=
  archSqNorm_prodModel m _ s n

theorem twelvefold_arch (m : TopFormModel L K 1) (h : IntegralAfterFieldChange m)
    (s : L →+* ℂ) : (tensorPowerModel m h 11).form.archSqNorm s = (m.archSqNorm s)^12 :=
  archSqNorm_tensorPower m h s 11
end Arch

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential
variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem exact_twelfths (d : ℕ) :
    (∀ n : ℤ, (⌈(d : ℝ)*n/12⌉ : ℝ) = (d : ℝ)*n/12) ↔ 12 ∣ d := by
  constructor
  · intro h
    have H := h 1
    let k : ℤ := ⌈(d : ℝ)/12⌉
    have h' : (d : ℝ) = 12 * (k : ℝ) := by dsimp [k]; simp only [Int.cast_one, mul_one] at H; linarith
    have hi : (d : ℤ) = 12*k := by exact_mod_cast h'
    omega
  · rintro ⟨k,rfl⟩ n
    have eq : ((↑(12*k) : ℝ)*n/12) = ((k : ℤ)*n : ℤ) := by push_cast; ring
    rw [eq, Int.ceil_intCast]

theorem least_universal_exponent :
    IsLeast {d : ℕ | 6 ≤ d ∧ ∀ n : ℤ, (⌈(d : ℝ)*n/12⌉ : ℝ) = (d : ℝ)*n/12} 12 := by
  refine ⟨⟨by decide,(exact_twelfths 12).2 (dvd_refl _)⟩, ?_⟩
  rintro d ⟨hd,h⟩; have := (exact_twelfths d).1 h; omega

theorem sixfold_rounding (n : ℤ) :
    (⌈(6 : ℝ)*n/12⌉ : ℝ) - 6*n/12 = if 2 ∣ n then 0 else 1/2 := by
  let k := n / 2
  by_cases h : 2 ∣ n
  · obtain ⟨j,rfl⟩ := h
    have eq : 6*(↑(2*j) : ℝ)/12 = (j : ℝ) := by push_cast; ring
    rw [eq, Int.ceil_intCast]; simp
  · have hn : n = 2*k+1 := by dsimp [k]; omega
    have eq : (6 : ℝ)*n/12 = (k : ℝ)+1/2 := by
      have hi : (n : ℝ) = 2*k+1 := by exact_mod_cast hn
      linarith
    have ceil : ⌈(k : ℝ)+1/2⌉ = k+1 := Int.ceil_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [eq,ceil,ite_eq_right_iff.mpr (fun h' => (h h').elim)]; push_cast; ring

theorem e0_at_two : ⌈(6 : ℝ)*(3/4)⌉ = 5 ∧ (9/2 : ℝ) < 5 ∧
    (12 : ℝ)*(3/4) = 9 ∧ ⌈(12 : ℝ)*(3/4)⌉ = 9 := by norm_num

/-- Positive scaling of the archive scalar is inverse scaling of the top form. -/
theorem lattice_scalar {c : K} (hc : c ≠ 0) (W : ValuationSubring K)
    (ω : ⋀[K]^g Ω[K⁄L]) :
    InLogLattice (L' := L) W c ω ↔ InLogLattice W 1 (c⁻¹ • ω) := by
  constructor
  · rintro ⟨n,a,u,ha,eq⟩
    exact ⟨n,a,u,ha,by rw [eq, inv_smul_smul₀ hc, one_smul]⟩
  · rintro ⟨n,a,u,ha,eq⟩
    exact ⟨n,a,u,ha,by simpa [hc] using congrArg (c • ·) eq⟩

def logWedge (u : Fin g → Kˣ) : ⋀[K]^g Ω[K⁄L] :=
  exteriorPower.ιMulti K g (fun i => ((u i : K)⁻¹) • KaehlerDifferential.D L K (u i))

theorem singleton_cover (W : ValuationSubring K) (c a : K) (u : Fin g → Kˣ)
    (ha : a ∈ W) : InLogLattice (L' := L) W c (c • a • logWedge u) := by
  refine ⟨1,fun _ => a,fun _ => u,fun _ => ha,?_⟩
  simp [logWedge]

/-- An ultraweak bound on all ground logarithmic determinants obstructs every
finite integral combination, including tuples that mix the factors. -/
theorem divisor_obstruction (W : ValuationSubring K) (c : K) (ω : ⋀[K]^g Ω[K⁄L])
    (ell : (⋀[K]^g Ω[K⁄L]) →ₗ[K] K) (unit : ell ω = 1)
    (small : ∀ u, c * ell (logWedge u) ∈ W.nonunits) :
    ¬ InLogLattice (L' := L) W c ω := by
  rintro ⟨n,a,u,ha,eq⟩
  have eq' := congrArg ell eq
  change ell ω = ell (c • ∑ j, a j • logWedge (u j)) at eq'
  simp only [unit, map_smul, map_sum, smul_eq_mul, Finset.mul_sum] at eq'
  have term (j : Fin n) : c*(a j*ell (logWedge (u j))) ∈ W.nonunits := by
    rw [mul_left_comm]
    apply W.mem_nonunits_iff.mpr
    rw [map_mul]
    calc
      _ ≤ 1 * W.valuation (c * ell (logWedge (u j))) := mul_le_mul_of_nonneg_right ((W.valuation_le_one_iff _).mpr (ha j)) zero_le
      _ < 1 := by simpa using W.mem_nonunits_iff.mp (small _)
  have allterms : ∑ j, c*(a j*ell (logWedge (u j))) ∈ W.nonunits := by
    exact W.nonunits.sum_mem fun i _ => term i
  rw [← eq'] at allterms
  simpa using W.mem_nonunits_iff.mp allterms

variable [NumberField L]

theorem ground_normalization (w : HeightOneSpectrum (𝓞 L)) (c : L)
    (hn : placeOrder w (Ideal.absNorm w.asIdeal : L) ≠ 0) :
    normalizedLogAbs w w c = -(placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) := by
  simp [normalizedLogAbs, hn]

def Admissible (w : HeightOneSpectrum (𝓞 L)) (W : ValuationSubring K) : Prop :=
  (∀ c : L, algebraMap L K c ∈ W ↔ w.valuation L c ≤ 1) ∧
  ∀ a : K, ∃ k : ℕ, algebraMap L K ((Ideal.absNorm w.asIdeal : L)^k)*a ∈ W

def cost (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) : EReal :=
  ⨆ W : {W : ValuationSubring K // Admissible w W},
    sInf ((fun r : ℝ => (r : EReal)) '' m.logNormSet w w W.val)

/-- Ground-field endpoint from upper determinant covers and a single sharp divisor.
The scalar lies in L; tensor degree is one. -/
theorem literal_ceiling (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (s : ℝ)
    (hn : placeOrder w (Ideal.absNorm w.asIdeal : L) ≠ 0)
    (hq : 0 ≤ Real.log (Ideal.absNorm w.asIdeal)) (c : L) (hc : c ≠ 0)
    (ord : placeOrder w c = -⌈(g : ℝ)*s⌉)
    (cover : ∀ W, Admissible w W → ∃ (a : K) (u : Fin g → Kˣ),
      a ∈ W ∧ m.formIn L K = algebraMap L K c • a • logWedge u)
    (sharp : ∃ W, Admissible (K := K) w W ∧
      ∃ ell : (⋀[K]^g Ω[K⁄L]) →ₗ[K] K, ell (m.formIn L K) = 1 ∧
      ∀ b : L, b ≠ 0 → -(placeOrder w b : ℝ) < (g : ℝ)*s →
        ∀ u, algebraMap L K b * ell (logWedge u) ∈ W.nonunits) :
    cost m w = ((⌈(g : ℝ)*s⌉ : ℝ) * Real.log (Ideal.absNorm w.asIdeal) : ℝ) := by
  apply le_antisymm
  · apply iSup_le
    intro W
    obtain ⟨a,u,ha,eq⟩ := cover W.val W.2
    apply sInf_le
    refine ⟨_,⟨c,hc,?_,?_⟩,rfl⟩
    · rw [eq]; exact singleton_cover W.val _ _ _ ha
    · rw [ground_normalization _ _ hn,ord]; push_cast; ring
  · obtain ⟨W,hW,ell,hEll,hl⟩ := sharp
    apply le_trans _ (le_iSup (fun V : {V : ValuationSubring K // Admissible w V} =>
      sInf ((fun r : ℝ => (r : EReal)) '' m.logNormSet w w V.val)) ⟨W,hW⟩)
    apply le_sInf
    rintro _ ⟨r,⟨b,hb,mem,rfl⟩,rfl⟩
    rw [ground_normalization _ _ hn, EReal.coe_le_coe_iff]
    apply mul_le_mul_of_nonneg_right _ hq
    have low : (g : ℝ)*s ≤ -(placeOrder w b : ℝ) := by
      by_contra! lt; exact divisor_obstruction W _ _ ell hEll (hl b hb lt) mem
    exact_mod_cast (Int.ceil_le.mpr (show (g : ℝ)*s ≤ ((-placeOrder w b : ℤ) : ℝ) by simpa using low))

theorem e1_degree_one {d k : ℕ} (hd : 6 ≤ d) :
    Wave17.M95.E1.dyadicTest d 1 k ↔ ⌈(d : ℝ)/2⌉ ≤ (k : ℤ) := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
  rw [Wave17.M95.E1.power_scalar_exact,Int.ceil_le]
  push_cast
  have Hz : 4-n=0 := by omega
  rw [Hz]; simp only [Nat.add_zero, Nat.mul_one]
  constructor <;> intro h
  · have h' : 8*(2+(n:ℝ)) ≤ 16*k := by exact_mod_cast h
    linarith
  · have h' : 8*(2+(n:ℝ)) ≤ 16*k := by linarith
    exact_mod_cast h'
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential TensorProduct
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

omit [NumberField L] in
private theorem ground_tensor_injective :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K) = (Algebra.TensorProduct.rid L L K).toAlgHom := by
    ext; simp [Algebra.TensorProduct.rid_tmul, Algebra.smul_def]
  rw [h]; exact (Algebra.TensorProduct.rid L L K).injective

/-- Degree one is a member of the archive's outer infimum, including its tensor,
field-generation and place conditions. -/
theorem finLogNorm_le_ground (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) :
    m.finLogNorm w ≤ cost m w := by
  unfold TopFormModel.finLogNorm
  refine iInf_le_of_le L <| iInf_le_of_le (inferInstance : Field L) <|
    iInf_le_of_le (inferInstance : NumberField L) <| iInf_le_of_le (Algebra.id L) <|
    iInf_le_of_le K <| iInf_le_of_le (inferInstance : Field K) <|
    iInf_le_of_le (inferInstance : Algebra L K) <| iInf_le_of_le (inferInstance : Algebra L K) <|
    iInf_le_of_le (Algebra.id K) <| iInf_le_of_le (inferInstance : IsScalarTower L L K) <|
    iInf_le_of_le (inferInstance : IsScalarTower L K K) <| iInf_le_of_le w <|
    iInf_le_of_le (ground_tensor_injective (L := L) (K := K)) <|
    iInf_le_of_le (by simp : IntermediateField.adjoin L (Set.range (algebraMap K K)) = ⊤) <|
    iInf_le_of_le (show IsAbovePlace w w from fun _ => Iff.rfl) ?_
  refine iSup_le fun W => iSup_le fun hW => iSup_le fun cof => ?_
  exact le_iSup (fun W : {W : ValuationSubring K // Admissible w W} =>
    sInf ((fun r : ℝ => (r : EReal)) '' m.logNormSet w w W.val)) ⟨W,hW,cof⟩

/-- Geometric divisors required after each admissible constant-field extension.
The functional tests individual ground-field logarithmic tuples at that divisor. -/
def ExtensionDivisors (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (r : ℝ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
    ∃ W : ValuationSubring K',
      (∀ a : L', algebraMap L' K' a ∈ W ↔ w'.valuation L' a ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L)^k) * a ∈ W) ∧
      ∃ ell : (⋀[K']^g Ω[K'⁄L']) →ₗ[K'] K', ell (m.formIn L' K') = 1 ∧
        ∀ b : L', b ≠ 0 → normalizedLogAbs w w' b < r →
          ∀ u, algebraMap L' K' b * ell (logWedge u) ∈ W.nonunits

theorem extension_lower (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (r : ℝ)
    (divisors : ExtensionDivisors m w r) : (r : EReal) ≤ m.finLogNorm w := by
  unfold TopFormModel.finLogNorm
  repeat' apply le_iInf; intro
  rename_i L' _ _ _ K' _ _ _ _ _ _ w' inj gen above
  obtain ⟨W,hw,cof,ell,unit,sharp⟩ := divisors L' K' w' inj gen above
  refine le_iSup_of_le W <| le_iSup_of_le hw <| le_iSup_of_le cof <| le_sInf ?_
  rintro _ ⟨_,⟨b,hb,mem,rfl⟩,rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  by_contra! small
  exact divisor_obstruction W _ _ ell unit (sharp b hb small) mem

/-- If twelve copies admit the displayed ground cover and the sharp divisor in
each constant extension, the archive's full infimum is attained at degree one. -/
theorem twelvefold_degree_one (m : TopFormModel L K 12) (w : HeightOneSpectrum (𝓞 L))
    (n : ℤ) (divisors : ExtensionDivisors m w ((n : ℝ)*Real.log (Ideal.absNorm w.asIdeal)))
    (hn : placeOrder w (Ideal.absNorm w.asIdeal : L) ≠ 0)
    (c : L) (hc : c ≠ 0) (ord : placeOrder w c = -n)
    (cover : ∀ W, Admissible w W → ∃ (a : K) (u : Fin 12 → Kˣ),
      a ∈ W ∧ m.formIn L K = algebraMap L K c • a • logWedge u) :
    m.finLogNorm w = cost m w ∧
      cost m w = ((n : ℝ)*Real.log (Ideal.absNorm w.asIdeal) : ℝ) := by
  have upper : cost m w ≤ ((n : ℝ)*Real.log (Ideal.absNorm w.asIdeal) : ℝ) := by
    apply iSup_le; intro W
    obtain ⟨a,u,ha,eq⟩ := cover W.val W.2
    apply sInf_le
    refine ⟨_,⟨c,hc,?_,?_⟩,rfl⟩
    · rw [eq]; exact singleton_cover W.val _ _ _ ha
    · rw [ground_normalization _ _ hn, ord]; push_cast; ring
  have lower := extension_lower m w _ divisors
  have middle := finLogNorm_le_ground m w
  exact ⟨le_antisymm middle (upper.trans lower), le_antisymm upper (lower.trans middle)⟩
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

/-- A single endpoint scalar works with every more permissive ground scalar, in
the actual logarithmic lattice, with the same logarithmic tuple. -/
theorem all_ground_scalars (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (s : ℝ)
    (c : L) (hc : c ≠ 0) (ord : placeOrder w c = -⌈(g : ℝ)*s⌉)
    (cover : ∀ W, Admissible w W → ∃ (a : K) (u : Fin g → Kˣ),
      a ∈ W ∧ m.formIn L K = algebraMap L K c • a • logWedge u)
    (sharp : ∃ W, Admissible (K := K) w W ∧
      ∃ ell : (⋀[K]^g Ω[K⁄L]) →ₗ[K] K, ell (m.formIn L K) = 1 ∧
      ∀ b : L, b ≠ 0 → -(placeOrder w b : ℝ) < (g : ℝ)*s →
        ∀ u, algebraMap L K b * ell (logWedge u) ∈ W.nonunits)
    (b : L) (hb : b ≠ 0) :
    (∀ W, Admissible w W → InLogLattice (L' := L) W (algebraMap L K b) (m.formIn L K)) ↔
      ⌈(g : ℝ)*s⌉ ≤ -placeOrder w b := by
  constructor
  · intro h
    obtain ⟨W,hW,ell,unit,hl⟩ := sharp
    by_contra! lt
    have lt' : -(placeOrder w b : ℝ) < (g : ℝ)*s := by
      exact_mod_cast (Int.lt_ceil.mp lt : ((-placeOrder w b : ℤ) : ℝ) < _)
    exact divisor_obstruction W _ _ ell unit (hl b hb lt') (h W hW)
  · intro h W hW
    have hv : w.valuation L c ≤ w.valuation L b := by
      apply (WithZero.log_le_log (by simpa using hc) (by simpa using hb)).mp
      unfold placeOrder at h ord; omega
    have hr := (hW.1 (c/b)).mpr (by simpa [map_div₀, div_le_one₀ (show 0 < w.valuation L b from
      zero_lt_iff.mpr (by simpa using hb))] using hv)
    obtain ⟨a,u,ha,eq⟩ := cover W hW
    rw [eq]
    have ident : algebraMap L K b • ((algebraMap L K (c/b) * a) • logWedge (L := L) u) =
        algebraMap L K c • a • logWedge u := by
      rw [smul_smul, ← mul_assoc, ← map_mul, show b*(c/b)=c by field_simp, ← smul_smul]
    rw [← ident]
    exact singleton_cover W _ _ _ (W.mul_mem _ _ hr ha)

/-- The curve y² = x³ − 2x with its displayed ground differential. -/
def e0 : WeierstrassCurve ℚ := ⟨0,0,0,-2,0⟩

theorem e0_invariants : e0.Δ = (2 : ℚ)^9 ∧ e0.c₄ = 96 := by
  norm_num [e0, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem e0_slope : (padicValRat 2 e0.Δ - max 0 (-padicValRat 2 (e0.c₄^3/e0.Δ)) : ℤ) = 9 := by
  rw [e0_invariants.1,e0_invariants.2]
  have j : (96:ℚ)^3/2^9 = (2:ℚ)^6*3^3 := by norm_num
  rw [j]
  have two : padicValRat 2 2 = 1 := padicValRat.self (by decide)
  have three : padicValRat 2 3 = 0 := by
    change padicValRat 2 (3 : ℕ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]; rfl
  rw [padicValRat.mul (by norm_num) (by norm_num),padicValRat.pow,padicValRat.pow,padicValRat.pow,two,three]
  decide

/-- The formula for the archive height has only ground-place and archimedean
terms when the twelvefold ground scalars and extension divisors are supplied. -/
theorem global_twelvefold (m : TopFormModel L K 12) (n : HeightOneSpectrum (𝓞 L) → ℤ)
    (divisors : ∀ w, ExtensionDivisors m w ((n w : ℝ)*Real.log (Ideal.absNorm w.asIdeal)))
    (nonzero : ∀ w, placeOrder w (Ideal.absNorm w.asIdeal : L) ≠ 0)
    (covers : ∀ w, ∃ c : L, c ≠ 0 ∧ placeOrder w c = -n w ∧
      ∀ W, Admissible w W → ∃ (a : K) (u : Fin 12 → Kˣ), a ∈ W ∧
        m.formIn L K = algebraMap L K c • a • logWedge u)
    {K₁ : Type} [Field K₁] [Algebra L K₁] (one : TopFormModel L K₁ 1)
    (arch : ∀ s, m.archSqNorm s = (one.archSqNorm s)^12) :
    let localValue := fun w : HeightOneSpectrum (𝓞 L) =>
      (((n w : ℝ)*Real.log (Ideal.absNorm w.asIdeal) : ℝ) : EReal)
    m.relFaltingsHeight = -(((((∑' w, (localValue w).toENNReal) : ENNReal) : EReal) -
      (((∑' w, (-localValue w).toENNReal) : ENNReal) : EReal)) +
      ∑ s : L →+* ℂ, ((1/2 : ℝ) : EReal) * (12 * (one.archSqNorm s).log)) := by
  have localEq (w : HeightOneSpectrum (𝓞 L)) : m.finLogNorm w =
      (((n w : ℝ)*Real.log (Ideal.absNorm w.asIdeal) : ℝ) : EReal) := by
    obtain ⟨c,hc,ord,cover⟩ := covers w
    have eq := twelvefold_degree_one m w (n w) (divisors w) (nonzero w) c hc ord cover
    exact eq.1.trans eq.2
  simp only [TopFormModel.relFaltingsHeight,TopFormModel.finLogNormSum,localEq,arch,ENNReal.log_pow,
    Nat.cast_ofNat]
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential
variable {L : Type} [Field L] [NumberField L]

/-- Every integer order occurs for a nonzero scalar in the original number field. -/
theorem scalar_of_order (w : HeightOneSpectrum (𝓞 L)) (k : ℤ) :
    ∃ c : L, c ≠ 0 ∧ placeOrder w c = k := by
  obtain ⟨c,hc⟩ := w.valuation_surjective L (WithZero.exp (-k))
  refine ⟨c, fun h => ?_, by simp [placeOrder,hc]⟩
  exact WithZero.exp_ne_zero (Eq.symm (by simpa [h] using hc))

theorem norm_order_positive (w : HeightOneSpectrum (𝓞 L)) :
    0 < placeOrder w (Ideal.absNorm w.asIdeal : L) := by
  have n : w.asIdeal.absNorm ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have ne : w.valuation L (w.asIdeal.absNorm : L) ≠ 0 := by simpa using n
  have small : w.valuation L (w.asIdeal.absNorm : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (K := L) (w.asIdeal.absNorm : 𝓞 L)).mpr w.asIdeal.absNorm_mem
  have h := (WithZero.log_lt_log ne (one_ne_zero)).mpr small
  simpa [placeOrder] using neg_pos.mpr (show WithZero.log (w.valuation L (w.asIdeal.absNorm : L)) < 0 by simpa using h)

theorem norm_log_positive (w : HeightOneSpectrum (𝓞 L)) : 0 < Real.log (w.asIdeal.absNorm : ℝ) := by
  have n : w.asIdeal.absNorm ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h : w.asIdeal.absNorm ≠ 1 := fun eq => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp eq)
  exact Real.log_pos (by exact_mod_cast (show 1 < w.asIdeal.absNorm by omega))

theorem ground_scalar_norm (w : HeightOneSpectrum (𝓞 L)) (c : L) :
    normalizedLogAbs w w c = -(placeOrder w c : ℝ)*Real.log (w.asIdeal.absNorm : ℝ) :=
  ground_normalization w c (norm_order_positive w).ne'

end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

/-- A uniformizer identifies the restriction of every admissible, possibly
higher-rank valuation on K with the integer powers of its value at π. -/
theorem constant_value (w : HeightOneSpectrum (𝓞 L)) (π : L) (hπ : π ≠ 0)
    (ord : placeOrder w π = 1) (W : ValuationSubring K) (hW : Admissible w W)
    (b : L) (hb : b ≠ 0) :
    W.valuation (algebraMap L K b) = (W.valuation (algebraMap L K π))^(placeOrder w b) := by
  let k := placeOrder w b
  have nz : π^k ≠ 0 := zpow_ne_zero _ hπ
  have downstairs : w.valuation L b = w.valuation L (π^k) := by
    apply (WithZero.exp_log (by simpa using hb : w.valuation L b ≠ 0)).symm.trans
    apply Eq.trans _ (WithZero.exp_log (((w.valuation L).pos_iff.mpr nz).ne' : w.valuation L (π^k) ≠ 0))
    congr 1
    rw [map_zpow₀,WithZero.log_zpow]; unfold placeOrder at ord
    rw [show WithZero.log (w.valuation L π) = -1 by omega]
    simp [k,placeOrder]
  have unit (a c : L) (hc : c ≠ 0) (eq : w.valuation L a = w.valuation L c) :
      W.valuation (algebraMap L K a) ≤ W.valuation (algebraMap L K c) := by
    have hc' : 0 < W.valuation (algebraMap L K c) := W.valuation.pos_iff.mpr ((map_ne_zero (algebraMap L K)).mpr hc)
    have inW := (hW.1 (a/c)).mpr (by rw [map_div₀,eq,div_self (by simpa using hc)])
    simpa only [map_div₀,div_le_one₀ hc'] using (W.valuation_le_one_iff _).mpr inW
  simpa only [map_zpow₀] using le_antisymm (unit _ _ nz downstairs) (unit _ _ hb downstairs.symm)

/-- Actual log-Jacobian twelfth-power comparisons. The two premises contain
only valuations of rational functions; they involve neither a ground scalar,
an integral ceiling nor archive lattice membership. -/
structure UpperDeterminantCover (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (n : ℤ) where
  coordinate : (⋀[K]^g Ω[K⁄L]) ≃ₗ[K] K
  volume : coordinate (m.formIn L K) = 1
  cover : ∀ W, Admissible w W → ∃ u : Fin g → Kˣ,
    (W.valuation (algebraMap L K π))^((g : ℤ)*n) ≤ (W.valuation (coordinate (logWedge u)))^12

structure DeterminantBounds (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (n : ℤ) extends UpperDeterminantCover m w π n where
  divisor : ∃ W, Admissible w W ∧ ∀ u : Fin g → Kˣ,
    (W.valuation (coordinate (logWedge u)))^12 ≤ (W.valuation (algebraMap L K π))^((g : ℤ)*n)

private theorem uniformizer_small (w : HeightOneSpectrum (𝓞 L)) (π : L) (hπ : π ≠ 0)
    (ord : placeOrder w π = 1) (W : ValuationSubring K) (hW : Admissible w W) :
    W.valuation (algebraMap L K π) < 1 := by
  have down : w.valuation L π < 1 := by
    apply (WithZero.log_lt_log (by simpa using hπ) one_ne_zero).mp
    unfold placeOrder at ord; simp; omega
  have notmem : algebraMap L K π⁻¹ ∉ W := fun h =>
    down.not_ge (by simpa [map_inv₀, inv_le_one₀ ((w.valuation L).pos_iff.mpr hπ)] using (hW.1 _).mp h)
  by_contra! no
  exact notmem ((W.valuation_le_one_iff _).mp (by
    simpa [map_inv₀, inv_le_one₀ (W.valuation.pos_iff.mpr ((map_ne_zero (algebraMap L K)).mpr hπ))] using no))

theorem lattice_from_upper_cover (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (hπ : π ≠ 0) (ordπ : placeOrder w π = 1) (n : ℤ)
    (D : UpperDeterminantCover m w π n) (b : L) (hb : b ≠ 0)
    (admissible : ⌈(g:ℝ)*n/12⌉ ≤ -placeOrder w b) (W : ValuationSubring K) (hw : Admissible w W) :
    InLogLattice (L' := L) W (algebraMap L K b) (m.formIn L K) := by
  let k := -placeOrder w b
  have cut : ⌈(g:ℝ)*n/12⌉ ≤ k ↔ (g:ℤ)*n ≤ 12*k := by
    rw [Int.ceil_le,div_le_iff₀ (by norm_num : (0:ℝ)<12),mul_comm (k:ℝ)]
    exact_mod_cast Iff.rfl
  have high := cut.mp admissible
  obtain ⟨u,hu⟩ := D.cover W hw
  let J := D.coordinate (logWedge u)
  have pos := W.valuation.pos_iff.mpr ((map_ne_zero (algebraMap L K)).mpr hπ)
  have small := uniformizer_small w π hπ ordπ W hw
  have tame := zpow_le_zpow_right_of_le_one₀ pos small.le high
  have big : (W.valuation (algebraMap L K π)^k)^12 ≤ W.valuation J ^12 :=
    (by simpa only [mul_comm (12:ℤ) k,zpow_mul,zpow_natCast,zpow_ofNat] using tame : _ ≤ _).trans hu
  have size := (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 12≠0)).mp big
  let c := algebraMap L K b
  have has : 1 ≤ W.valuation (c*J) := by
    rw [map_mul,constant_value w π hπ ordπ W hw b hb,← neg_neg (placeOrder w b),zpow_neg]
    exact (one_le_inv_mul₀ (zpow_pos pos _)).mpr size
  have ne : c*J ≠ 0 := fun H => by simp [H] at has
  have mem := (W.valuation_le_one_iff _).mp (show W.valuation ((c*J)⁻¹) ≤ 1 by
    rw [map_inv₀, inv_le_one₀ (W.valuation.pos_iff.mpr ne)]; exact has)
  have eq : m.formIn L K = c • (c*J)⁻¹ • logWedge u := by
    apply D.coordinate.injective; rw [D.volume,map_smul,map_smul]
    change 1 = c*((c*J)⁻¹*J)
    calc 1 = (c*J)*(c*J)⁻¹ := (mul_inv_cancel₀ ne).symm
         _ = _ := by ring
  rw [eq]; exact singleton_cover W c _ u mem

theorem literal_determinant_ceiling (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (hπ : π ≠ 0) (ordπ : placeOrder w π = 1) (n : ℤ)
    (D : DeterminantBounds m w π n) (b : L) (hb : b ≠ 0) :
    (∀ W, Admissible w W → InLogLattice (L' := L) W (algebraMap L K b) (m.formIn L K)) ↔
      ⌈(g : ℝ)*n/12⌉ ≤ -placeOrder w b := by
  let k := -placeOrder w b
  have cut : ⌈(g:ℝ)*n/12⌉ ≤ k ↔ (g:ℤ)*n ≤ 12*k := by
    rw [Int.ceil_le,div_le_iff₀ (by norm_num : (0:ℝ)<12),mul_comm (k:ℝ)]
    exact_mod_cast Iff.rfl
  rw [cut]
  constructor
  · intro H
    obtain ⟨W,hw,hi⟩ := D.divisor
    have pos := W.valuation.pos_iff.mpr ((map_ne_zero (algebraMap L K)).mpr hπ)
    have small := uniformizer_small w π hπ ordπ W hw
    by_contra! low
    apply divisor_obstruction W _ _ D.coordinate.toLinearMap D.volume _ (H W hw)
    intro u
    let J := D.coordinate (logWedge u)
    have strict := zpow_lt_zpow_right_of_lt_one₀ pos small low
    have strict' : W.valuation J^12 < (W.valuation (algebraMap L K π)^k)^12 := by
      calc _ ≤ _ := hi u
           _ < _ := by simpa only [mul_comm (12:ℤ) k,zpow_mul,zpow_natCast,zpow_ofNat] using strict
    have plain := lt_of_not_ge (fun h => strict'.not_ge (pow_le_pow_left' h 12))
    apply W.mem_nonunits_iff.mpr
    change W.valuation (algebraMap L K b * J) < 1
    rw [map_mul,constant_value w π hπ ordπ W hw b hb,← neg_neg (placeOrder w b),zpow_neg]
    exact (inv_mul_lt_one₀ (zpow_pos pos _)).mpr plain
  · intro high
    exact lattice_from_upper_cover m w π hπ ordπ n D.toUpperDeterminantCover b hb (cut.mpr high)
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

private theorem transport_lattice (w : HeightOneSpectrum (𝓞 L)) (W : ValuationSubring K) (hw : Admissible w W)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) (ord : placeOrder w b ≤ placeOrder w a)
    (ω : ⋀[K]^g Ω[K⁄L]) (mem : InLogLattice (L' := L) W (algebraMap L K a) ω) :
    InLogLattice (L' := L) W (algebraMap L K b) ω := by
  have val : w.valuation L a ≤ w.valuation L b := by
    apply (WithZero.log_le_log ((w.valuation L).pos_iff.mpr ha).ne' ((w.valuation L).pos_iff.mpr hb).ne').mp
    unfold placeOrder at ord; omega
  have hab := (hw.1 (a/b)).mpr (by simpa [map_div₀,div_le_one₀ ((w.valuation L).pos_iff.mpr hb)] using val)
  obtain ⟨l,q,u,hq,eq⟩ := mem
  refine ⟨l,fun i => algebraMap L K (a/b)*q i,u,fun i => W.mul_mem _ _ hab (hq i),?_⟩
  rw [eq]
  simp_rw [← smul_smul (algebraMap L K (a/b)), ← Finset.smul_sum, smul_smul (algebraMap L K b)]
  rw [← map_mul,show b*(a/b) = a by field_simp]

/-- The previous integer k−1 fails at a particular valuation. At that same
valuation every smaller integer fails, so the supremum of local infima has
the asserted value even when the worst valuation was not given in advance. -/
theorem cost_of_integer_cut (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (k : ℤ)
    (cut : ∀ b : L, b ≠ 0 → ((∀ W, Admissible w W →
      InLogLattice (L' := L) W (algebraMap L K b) (m.formIn L K)) ↔ k ≤ -placeOrder w b)) :
    cost m w = ((k:ℝ)*Real.log (w.asIdeal.absNorm:ℝ) : ℝ) := by
  classical
  obtain ⟨c,hc,ord⟩ := scalar_of_order w (-k)
  obtain ⟨a,ha,prev⟩ := scalar_of_order w (1-k)
  have ok := (cut _ hc).mpr (by omega)
  have fail := (cut _ ha).not.mpr (show ¬ k ≤ -placeOrder w a by omega)
  push Not at fail
  obtain ⟨W,hW,test⟩ := fail
  apply le_antisymm
  · apply iSup_le; intro V
    apply sInf_le
    refine ⟨_,⟨c,hc,ok V V.2,?_⟩,rfl⟩
    rw [ground_scalar_norm,ord]; push_cast; ring
  · apply le_trans _ (le_iSup (fun V : {V : ValuationSubring K // Admissible w V} =>
      sInf ((fun r : ℝ => (r : EReal)) '' m.logNormSet w w V.val)) ⟨W,hW⟩)
    apply le_sInf
    rintro _ ⟨_,⟨b,hb,mem,rfl⟩,rfl⟩
    rw [ground_scalar_norm,EReal.coe_le_coe_iff]
    apply mul_le_mul_of_nonneg_right _ (norm_log_positive w).le
    have cmp : k ≤ -placeOrder w b := by
      by_contra! lt
      exact test (transport_lattice w W hW hb ha (by omega) _ mem)
    exact_mod_cast cmp

theorem ground_determinant_cost (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (hπ : π ≠ 0) (ordπ : placeOrder w π = 1) (n : ℤ) (D : DeterminantBounds m w π n) :
    cost m w = ((⌈(g:ℝ)*n/12⌉:ℝ)*Real.log (w.asIdeal.absNorm:ℝ) : ℝ) :=
  cost_of_integer_cut m w _ (literal_determinant_ceiling m w π hπ ordπ n D)
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential
variable {L : Type} [Field L] [NumberField L]

theorem order_mul (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    placeOrder w (a*b) = placeOrder w a + placeOrder w b := by
  simp only [placeOrder,map_mul,WithZero.log_mul ((w.valuation L).pos_iff.mpr ha).ne'
    ((w.valuation L).pos_iff.mpr hb).ne']; abel

theorem order_zpow (w : HeightOneSpectrum (𝓞 L)) (a : L) (n : ℤ) :
    placeOrder w (a^n) = n*placeOrder w a := by simp [placeOrder,WithZero.log_zpow]

theorem order_pos (w : HeightOneSpectrum (𝓞 L)) {b : L} (hb : b ≠ 0) :
    0 < placeOrder w b ↔ w.valuation L b < 1 := by
  rw [← WithZero.log_lt_log ((w.valuation L).pos_iff.mpr hb).ne' one_ne_zero]
  simp [placeOrder]

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']

/-- The ramification multiplier follows from the archive's strict comparison
of places. Both places use their own DVR normalization. -/
theorem order_base_change (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (above : IsAbovePlace w w') (π : L) (hp : π ≠ 0) (ord : placeOrder w π = 1)
    (b : L) (hb : b ≠ 0) : placeOrder w' (algebraMap L L' b) =
      placeOrder w' (algebraMap L L' π) * placeOrder w b := by
  have sign (x : L) (hx : x ≠ 0) : 0 < placeOrder w' (algebraMap L L' x) ↔ 0 < placeOrder w x :=
    (order_pos w' ((map_ne_zero _).2 hx)).trans ((above _).trans (order_pos w hx).symm)
  let k := placeOrder w b
  let x := b*π^(-k)
  have xne : x ≠ 0 := mul_ne_zero hb (zpow_ne_zero _ hp)
  have ux : placeOrder w x = 0 := by
    change placeOrder w (b*π^(-k)) = 0
    rw [order_mul w hb (zpow_ne_zero _ hp),order_zpow,ord]; simp [k]
  have uxinv : placeOrder w (x^(-1:ℤ)) = 0 := by simp only [order_zpow,ux,mul_zero]
  have nonpos := not_congr (sign x xne)
  have nonposinv := not_congr (sign _ (zpow_ne_zero (-1:ℤ) xne))
  rw [map_zpow₀,order_zpow] at nonposinv
  have zero : placeOrder w' (algebraMap L L' x) = 0 := by omega
  rw [show algebraMap L L' x = algebraMap L L' b * (algebraMap L L' π)^(-k) by simp [x],
    order_mul w' ((map_ne_zero _).2 hb) (zpow_ne_zero _ ((map_ne_zero _).2 hp)),order_zpow] at zero
  dsimp [k] at zero; linarith only [zero]

theorem normalized_extension (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (above : IsAbovePlace w w') (π : L) (hp : π ≠ 0) (ord : placeOrder w π = 1) (b : L') :
    normalizedLogAbs w w' b =
      -(placeOrder w' b : ℝ) / placeOrder w' (algebraMap L L' π) * Real.log (w.asIdeal.absNorm : ℝ) := by
  have hq : (w.asIdeal.absNorm : L) ≠ 0 := by exact_mod_cast fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have eq := order_base_change w w' above π hp ord _ hq
  have nz : (placeOrder w (w.asIdeal.absNorm : L) : ℝ) ≠ 0 := by exact_mod_cast (norm_order_positive w).ne'
  unfold normalizedLogAbs
  rw [eq, Int.cast_mul]; congr 1
  by_cases h : (placeOrder w' (algebraMap L L' π) : ℝ) = 0
  · simp [h]
  · field_simp

end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential TensorProduct
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

/-- A geometric lower divisor, in ground-uniformizer units. The hypothesis
bounds only the individual logarithmic determinants at a component. -/
def ComponentDivisors (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (π : L) (n : ℤ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
    ∃ W : ValuationSubring K',
      (∀ a : L', algebraMap L' K' a ∈ W ↔ w'.valuation L' a ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L)^k)*a ∈ W) ∧
      ∃ ell : (⋀[K']^g Ω[K'⁄L']) →ₗ[K'] K', ell (m.formIn L' K') = 1 ∧
        ∀ u, W.valuation (ell (logWedge u)) ≤ (W.valuation (algebraMap L K' π))^n

theorem component_lower (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (π : L)
    (hp : π ≠ 0) (ord : placeOrder w π = 1) (n : ℤ) (lower : ComponentDivisors m w π n) :
    ExtensionDivisors m w ((n:ℝ)*Real.log (w.asIdeal.absNorm:ℝ)) := by
  intro L' _ _ _ K' _ _ _ _ _ _ w' inj gen above
  obtain ⟨W,hw,cof,ell,volume,sz⟩ := lower L' K' w' inj gen above
  refine ⟨W,hw,cof,ell,volume,?_⟩
  intro b hb small u
  let π' := algebraMap L L' π
  have hp' : π' ≠ 0 := (map_ne_zero _).2 hp
  have ep : 0 < placeOrder w' π' := (order_pos w' hp').mpr ((above _).mpr ((order_pos w hp).mp (by omega)))
  rw [normalized_extension w w' above π hp ord] at small
  have lt : -(placeOrder w' b:ℝ) / placeOrder w' π' < n :=
    (mul_lt_mul_iff_left₀ (norm_log_positive w)).mp small
  have z : 0 < placeOrder w' (b*π'^n) := by
    rw [order_mul w' hb (zpow_ne_zero _ hp'),order_zpow]
    have eR : (0:ℝ) < placeOrder w' π' := by exact_mod_cast ep
    have Z : -placeOrder w' b < n*placeOrder w' π' := by exact_mod_cast (div_lt_iff₀ eR).mp lt
    omega
  let a := b*π'^n
  have hn : a ≠ 0 := mul_ne_zero hb (zpow_ne_zero _ hp')
  have down := (order_pos w' hn).mp z
  have val : W.valuation (algebraMap L' K' a) < 1 := by
    by_contra! no
    have has : algebraMap L' K' a⁻¹ ∈ W := (W.valuation_le_one_iff _).mp (by
      rw [map_inv₀,map_inv₀,inv_le_one₀ (W.valuation.pos_iff.mpr ((map_ne_zero _).2 hn))]; exact no)
    have h := (hw _).mp has
    rw [map_inv₀,inv_le_one₀ ((w'.valuation L').pos_iff.mpr hn)] at h
    exact down.not_ge h
  have eq : W.valuation (algebraMap L' K' a) =
      W.valuation (algebraMap L' K' b) * (W.valuation (algebraMap L K' π))^n := by
    simp only [a,π',map_mul,map_zpow₀,← IsScalarTower.algebraMap_apply L L' K']
  apply W.mem_nonunits_iff.mpr
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (sz u) zero_le).trans_lt (eq ▸ val)

/-- On the actual twelvefold, the upper cover uses the original field. The
lower comparison allows arbitrary ramification and residue degree. -/
theorem geometric_twelvefold (m : TopFormModel L K 12) (w : HeightOneSpectrum (𝓞 L)) (π : L)
    (hp : π ≠ 0) (ord : placeOrder w π = 1) (n : ℤ)
    (D : DeterminantBounds m w π n) (components : ComponentDivisors m w π n) :
    m.finLogNorm w = cost m w ∧ cost m w = ((n:ℝ)*Real.log (w.asIdeal.absNorm:ℝ):ℝ) := by
  have base := ground_determinant_cost m w π hp ord n D
  have scale : (12:ℝ)*n/12 = n := by ring
  rw [show ((12:ℕ):ℝ) = 12 by norm_num,scale,Int.ceil_intCast] at base
  have hi := finLogNorm_le_ground m w
  have lo := extension_lower m w _ (component_lower m w π hp ord n components)
  exact ⟨le_antisymm hi (base ▸ lo),base⟩

theorem tensor_power_global_height (one : TopFormModel L K 1) (integral : Arch.IntegralAfterFieldChange one)
    (π : HeightOneSpectrum (𝓞 L) → L) (n : HeightOneSpectrum (𝓞 L) → ℤ)
    (unit : ∀ w, π w ≠ 0 ∧ placeOrder w (π w) = 1)
    (ground : ∀ w, Nonempty (DeterminantBounds (Arch.tensorPowerModel one integral 11).form w (π w) (n w)))
    (components : ∀ w, ComponentDivisors (Arch.tensorPowerModel one integral 11).form w (π w) (n w)) :
    let value := fun w : HeightOneSpectrum (𝓞 L) => (((n w:ℝ)*Real.log (w.asIdeal.absNorm:ℝ):ℝ):EReal)
    (Arch.tensorPowerModel one integral 11).form.relFaltingsHeight =
      -(((((∑' w, (value w).toENNReal):ENNReal):EReal) - (((∑' w, (-value w).toENNReal):ENNReal):EReal)) +
       ∑ s : L →+* ℂ, ((1/2:ℝ):EReal)*(12*(one.archSqNorm s).log)) := by
  let m := (Arch.tensorPowerModel one integral 11).form
  have loc (w : HeightOneSpectrum (𝓞 L)) : m.finLogNorm w = (((n w:ℝ)*Real.log (w.asIdeal.absNorm:ℝ):ℝ):EReal) := by
    obtain ⟨D⟩ := ground w
    have eq := geometric_twelvefold m w (π w) (unit w).1 (unit w).2 (n w) D (components w)
    exact eq.1.trans eq.2
  simp only [TopFormModel.relFaltingsHeight,TopFormModel.finLogNormSum,show (Arch.tensorPowerModel one integral 11).form = m from rfl,
    loc,show ∀ s, m.archSqNorm s = (one.archSqNorm s)^12 from Arch.twelvefold_arch one integral,
    ENNReal.log_pow,Nat.cast_ofNat]
end Ground

namespace Ground
open Wave17.M95 LangSilvermanConjecture.Arithmetic.AbelianHeights
open scoped KaehlerDifferential
variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

/-- At a smooth vertical component whose uniformizer comes from the constants,
every rational function is a constant times a local unit. Regular tangent
derivations therefore have integral logarithmic Jacobian on every rational tuple. -/
theorem vertical_integrality (W : ValuationSubring K) (D : Fin g → Derivation L K K)
    (factor : ∀ a : Kˣ, ∃ c : L, ∃ v : Wˣ, (a : K) = algebraMap L K c * (v.val : K))
    (regular : ∀ (i : Fin g) (b : W), D i (b : K) ∈ W) (u : Fin g → Kˣ) :
    determinantCoordinate D (logWedge u) ∈ W := by
  have entry (j i : Fin g) : D i (u j) / (u j : K) ∈ W := by
    obtain ⟨c,v,h⟩ := factor (u j)
    have hc : algebraMap L K c ≠ 0 := (mul_ne_zero_iff.mp (h ▸ (u j).ne_zero)).1
    have hv : (v.val : K) ≠ 0 := (mul_ne_zero_iff.mp (h ▸ (u j).ne_zero)).2
    have hinv : (v.val : K)⁻¹ ∈ W := by
      have e : ((v⁻¹).val : K) * (v.val : K) = 1 := by exact_mod_cast v.inv_mul
      exact (inv_eq_of_mul_eq_one_left e) ▸ (v⁻¹).val.property
    have eq : D i (u j) / (u j : K) = D i (v.val : K) / (v.val : K) := by
      rw [h,Derivation.leibniz,D i |>.map_algebraMap]
      simp only [smul_eq_mul,mul_zero,add_zero]
      field_simp
    rw [eq,div_eq_mul_inv]
    exact W.toSubring.mul_mem (regular i v.val) hinv
  let M : Matrix (Fin g) (Fin g) W := Matrix.of fun j i => ⟨_,entry j i⟩
  have det := W.toSubring.subtype.map_det M
  change determinantCoordinate D (wedgeMap (K := L) W g (dlog ∘ u)) ∈ W
  rw [determinant_log]
  have mapped : W.toSubring.subtype.mapMatrix M = logJacobian D u := rfl
  rw [mapped] at det
  exact det ▸ M.det.property

/-- One comparison on the invariant volume implies every logarithmic determinant
inequality needed for the extension-field lower bound. -/
theorem vertical_component (W : ValuationSubring K) (D : Fin g → Derivation L K K)
    (factor : ∀ a : Kˣ, ∃ c : L, ∃ v : Wˣ, (a : K) = algebraMap L K c * (v.val : K))
    (regular : ∀ (i : Fin g) (b : W), D i (b : K) ∈ W)
    (ω : ⋀[K]^g Ω[K⁄L]) (π : K) (n : ℤ)
    (nz : determinantCoordinate D ω ≠ 0)
    (stable : W.valuation (determinantCoordinate D ω)⁻¹ ≤ (W.valuation π)^n) :
    ∃ ell : (⋀[K]^g Ω[K⁄L]) →ₗ[K] K, ell ω = 1 ∧
      ∀ u, W.valuation (ell (logWedge u)) ≤ (W.valuation π)^n := by
  refine ⟨(determinantCoordinate D ω)⁻¹ • determinantCoordinate D,by simp [nz],?_⟩
  intro u
  change W.valuation ((determinantCoordinate D ω)⁻¹ * determinantCoordinate D (logWedge u)) ≤ _
  rw [map_mul]
  have h := (W.valuation_le_one_iff _).mpr (vertical_integrality W D factor regular u)
  exact (mul_le_of_le_one_right' h).trans stable
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open Wave17.M95
open scoped KaehlerDifferential TensorProduct
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

/-- Vertical DVR frames over every allowed field change. Only the value
of the invariant form and regularity on the valuation ring enter the input. -/
def VerticalFrames (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (π : L) (n : ℤ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
    ∃ W : ValuationSubring K',
      (∀ a : L', algebraMap L' K' a ∈ W ↔ w'.valuation L' a ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L)^k)*a ∈ W) ∧
      ∃ D : Fin g → Derivation L' K' K',
        (∀ a : K'ˣ, ∃ c : L', ∃ v : Wˣ, (a : K') = algebraMap L' K' c * (v.val : K')) ∧
        (∀ (i : Fin g) (b : W), D i (b : K') ∈ W) ∧
        determinantCoordinate D (m.formIn L' K') ≠ 0 ∧
        W.valuation (determinantCoordinate D (m.formIn L' K'))⁻¹ ≤ (W.valuation (algebraMap L K' π))^n

theorem component_of_vertical_frames (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (n : ℤ) (frames : VerticalFrames m w π n) : ComponentDivisors m w π n := by
  intro L' _ _ _ K' _ _ _ _ _ _ w' inj gen above
  obtain ⟨W,hw,cof,D,fac,reg,nz,h⟩ := frames L' K' w' inj gen above
  exact ⟨W,hw,cof,vertical_component W D fac reg _ _ n nz h⟩

/-- At twelve the downstairs upper cover and vertical smooth frames suffice:
a second sharp witness over the ground field need not be postulated. -/
theorem twelvefold_from_frames (m : TopFormModel L K 12) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (hp : π ≠ 0) (ord : placeOrder w π = 1) (n : ℤ)
    (J : (⋀[K]^12 Ω[K⁄L]) ≃ₗ[K] K) (volume : J (m.formIn L K) = 1)
    (ground : ∀ W, Admissible w W → ∃ u : Fin 12 → Kˣ,
      (W.valuation (algebraMap L K π))^n ≤ W.valuation (J (logWedge u)))
    (frames : VerticalFrames m w π n) :
    m.finLogNorm w = cost m w ∧ cost m w = ((n:ℝ)*Real.log (w.asIdeal.absNorm:ℝ):ℝ) := by
  let b := π^(-n)
  have nz : b ≠ 0 := zpow_ne_zero _ hp
  have ordB : placeOrder w b = -n := by change placeOrder w (π^(-n)) = -n; rw [order_zpow,ord,mul_one]
  apply twelvefold_degree_one m w n (component_lower m w π hp ord n (component_of_vertical_frames m w π n frames))
    (norm_order_positive w).ne' b nz ordB
  intro W hw
  obtain ⟨u,hu⟩ := ground W hw
  let c := algebraMap L K b
  let z := J (logWedge u)
  have hpos : 0 < W.valuation (algebraMap L K π) := W.valuation.pos_iff.mpr ((map_ne_zero _).mpr hp)
  have big : 1 ≤ W.valuation (c*z) := by
    rw [map_mul,show W.valuation c = (W.valuation (algebraMap L K π)^n)⁻¹ by
      change W.valuation (algebraMap L K (π^(-n))) = _
      rw [map_zpow₀,map_zpow₀,zpow_neg]]
    exact (one_le_inv_mul₀ (zpow_pos hpos n)).mpr hu
  have ncz : c*z ≠ 0 := fun h => by simp [h] at big
  refine ⟨(c*z)⁻¹,u,(W.valuation_le_one_iff _).mp ?_,?_⟩
  · rw [map_inv₀,inv_le_one₀ (W.valuation.pos_iff.mpr ncz)]; exact big
  · apply J.injective; rw [volume,map_smul,map_smul]
    change 1 = c*((c*z)⁻¹*z)
    calc 1 = (c*z)*(c*z)⁻¹ := (mul_inv_cancel₀ ncz).symm
         _ = _ := by ring
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights
open scoped KaehlerDifferential TensorProduct

/-- Functorial change of constants and function field on the whole exterior
power. This map is linear over the original function field. -/
def changeWedge (L S K T : Type) [Field L] [Field S] [Field K] [Field T]
    [Algebra L S] [Algebra L K] [Algebra S T] [Algebra K T] [Algebra L T]
    [IsScalarTower L S T] [IsScalarTower L K T] (g : ℕ) :
    (⋀[K]^g Ω[K⁄L]) →ₗ[K] (⋀[T]^g Ω[T⁄S]) := by
  let w := exteriorPower.ιMulti T g (M := Ω[T⁄S])
  let a : (Ω[T⁄S]) [⋀^Fin g]→ₗ[K] (⋀[T]^g Ω[T⁄S]) :=
    { toMultilinearMap := w.toMultilinearMap.restrictScalars K
      map_eq_zero_of_eq' := w.map_eq_zero_of_eq' }
  exact exteriorPower.alternatingMapLinearEquiv (a.compLinearMap (KaehlerDifferential.map L S K T))

variable {L S K T : Type} [Field L] [Field S] [Field K] [Field T]
    [Algebra L S] [Algebra L K] [Algebra S T] [Algebra K T] [Algebra L T]
    [IsScalarTower L S T] [IsScalarTower L K T] {g : ℕ}

theorem change_wedge_on_tuple (v : Fin g → Ω[K⁄L]) :
    changeWedge L S K T g (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti T g (fun i => KaehlerDifferential.map L S K T (v i)) := by
  unfold changeWedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem change_log_wedge (u : Fin g → Kˣ) :
    changeWedge L S K T g (logWedge u) =
      logWedge (L := S) (fun i => Units.map (algebraMap K T).toMonoidHom (u i)) := by
  rw [logWedge,change_wedge_on_tuple,logWedge]
  congr 1
  funext i
  rw [map_smul,KaehlerDifferential.map_D,← IsScalarTower.algebraMap_smul T]
  simp

/-- Membership below pulls up to membership at every prolongation. The scalar
and coefficients are transported with the actual ring homomorphism. -/
theorem prolong_lattice (V : ValuationSubring T) (b : K) (ω : ⋀[K]^g Ω[K⁄L])
    (mem : InLogLattice (V.comap (algebraMap K T)) b ω) :
    InLogLattice (L' := S) V (algebraMap K T b) (changeWedge L S K T g ω) := by
  obtain ⟨n,a,u,ha,eq⟩ := mem
  refine ⟨n,fun j => algebraMap K T (a j),fun j i => Units.map (algebraMap K T).toMonoidHom (u j i),
    fun j => ha j,?_⟩
  change ω = b • ∑ j, a j • logWedge (u j) at eq
  change _ = algebraMap K T b • ∑ j, algebraMap K T (a j) •
    logWedge (L := S) (fun i => Units.map (algebraMap K T).toMonoidHom (u j i))
  rw [eq,map_smul,map_sum]
  simp only [map_smul,change_log_wedge,IsScalarTower.algebraMap_smul]

/-- A smooth vertical frame over a further semistable field obstructs small
scalars already on its restriction, regardless of the downstairs value group. -/
theorem prolongation_obstruction (V : ValuationSubring T) (D : Fin g → Derivation S T T)
    (factor : ∀ a : Tˣ, ∃ c : S, ∃ v : Vˣ, (a:T) = algebraMap S T c * (v.val:T))
    (regular : ∀ (i : Fin g) (v : V), D i (v:T) ∈ V)
    (b : K) (ω : ⋀[K]^g Ω[K⁄L])
    (nz : Wave17.M95.determinantCoordinate D (changeWedge L S K T g ω) ≠ 0)
    (tooSmall : V.valuation (algebraMap K T b) *
      V.valuation (Wave17.M95.determinantCoordinate D (changeWedge L S K T g ω))⁻¹ < 1) :
    ¬ InLogLattice (V.comap (algebraMap K T)) b ω := by
  intro mem
  have up := prolong_lattice (S := S) V b ω mem
  let vol := changeWedge L S K T g ω
  let co := Wave17.M95.determinantCoordinate D vol
  let ell := co⁻¹ • Wave17.M95.determinantCoordinate D
  have unit : ell vol = 1 := by change co⁻¹*co = 1; exact inv_mul_cancel₀ nz
  apply divisor_obstruction V (algebraMap K T b) vol ell unit _ up
  intro u
  apply V.mem_nonunits_iff.mpr
  change V.valuation (algebraMap K T b * (co⁻¹ * Wave17.M95.determinantCoordinate D (logWedge u))) < 1
  rw [← mul_assoc,map_mul,map_mul]
  exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr (vertical_integrality V D factor regular u))).trans_lt tooSmall
end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights NumberField IsDedekindDomain
open scoped KaehlerDifferential TensorProduct

/-- Smooth vertical data may be given over a further extension of constants.
No ramification restriction is placed on the valuation induced downstairs. -/
structure SmoothLift (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℕ) : Type 1 where
  S : Type
  T : Type
  [fieldS : Field S]
  [fieldT : Field T]
  [kS : Algebra k S]
  [FT : Algebra F T]
  [ST : Algebra S T]
  [kT : Algebra k T]
  [viaS : IsScalarTower k S T]
  [viaF : IsScalarTower k F T]
  ring : ValuationSubring T
  D : Fin g → Derivation S T T
  factor : ∀ a : Tˣ, ∃ c : S, ∃ v : ringˣ, (a:T) = algebraMap S T c * (v.val:T)
  regular : ∀ (i : Fin g) (v : ring), D i (v:T) ∈ ring

attribute [instance] SmoothLift.fieldS SmoothLift.fieldT SmoothLift.kS SmoothLift.FT
  SmoothLift.ST SmoothLift.kT SmoothLift.viaS SmoothLift.viaF

def SmoothLift.volume {k F : Type} [Field k] [Field F] [Algebra k F] {g : ℕ}
    (P : SmoothLift k F g) (ω : ⋀[F]^g Ω[F⁄k]) : P.T :=
  Wave17.M95.determinantCoordinate P.D (changeWedge k P.S F P.T g ω)

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

def ProlongedFrames (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (π : L) (n : ℤ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
    ∃ P : SmoothLift L' K' g,
      let W := P.ring.comap (algebraMap K' P.T)
      (∀ b : L', algebraMap L' K' b ∈ W ↔ w'.valuation L' b ≤ 1) ∧
      (∀ a : K', ∃ j : ℕ, algebraMap L K' ((w.asIdeal.absNorm:L)^j)*a ∈ W) ∧
      P.volume (m.formIn L' K') ≠ 0 ∧
      (P.ring.valuation (P.volume (m.formIn L' K'))⁻¹)^12 ≤
        (P.ring.valuation (algebraMap K' P.T (algebraMap L K' π)))^((g:ℤ)*n)

/-- An upstairs volume comparison in twelfth powers yields the rational lower
bound for every branch of the literal extension infimum. -/
theorem lower_from_prolonged_frames (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (hp : π ≠ 0) (ord : placeOrder w π = 1) (n : ℤ) (frames : ProlongedFrames m w π n) :
    (((g:ℝ)*n/12*Real.log (w.asIdeal.absNorm:ℝ):ℝ):EReal) ≤ m.finLogNorm w := by
  unfold TopFormModel.finLogNorm
  repeat' apply le_iInf; intro
  rename_i L' _ _ _ K' _ _ _ _ _ _ w' inj gen above
  obtain ⟨P,hw,cof,nz,cut⟩ := frames L' K' w' inj gen above
  let W := P.ring.comap (algebraMap K' P.T)
  refine le_iSup_of_le W <| le_iSup_of_le hw <| le_iSup_of_le cof <| le_sInf ?_
  rintro _ ⟨_,⟨b,hb,mem,rfl⟩,rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  by_contra! small
  let π' := algebraMap L L' π
  have hp' : π' ≠ 0 := (map_ne_zero _).mpr hp
  have ep : 0 < placeOrder w' π' := (order_pos w' hp').mpr ((above _).mpr ((order_pos w hp).mp (by omega)))
  rw [normalized_extension w w' above π hp ord] at small
  have q := (mul_lt_mul_iff_left₀ (norm_log_positive w)).mp small
  have epR : (0:ℝ) < placeOrder w' π' := by exact_mod_cast ep
  have lin := (div_lt_iff₀ epR).mp q
  have asReal : (0:ℝ) < 12*placeOrder w' b+((g:ℝ)*n)*placeOrder w' π' := by linarith only [lin]
  have asInt : (0:ℤ) < 12*placeOrder w' b+((g:ℤ)*n)*placeOrder w' π' := by exact_mod_cast asReal
  let a := b^(12:ℤ)*π'^((g:ℤ)*n)
  have ha : a ≠ 0 := mul_ne_zero (zpow_ne_zero _ hb) (zpow_ne_zero _ hp')
  have down : w'.valuation L' a < 1 := (order_pos w' ha).mp (by
    dsimp [a]; rw [order_mul w' (zpow_ne_zero _ hb) (zpow_ne_zero _ hp'),order_zpow,order_zpow]; exact asInt)
  let φ := (algebraMap K' P.T).comp (algebraMap L' K')
  have hn : φ a⁻¹ ∉ P.ring := fun h =>
    down.not_ge (by simpa only [map_inv₀,inv_le_one₀ ((w'.valuation L').pos_iff.mpr ha)] using (hw _).mp h)
  have up : P.ring.valuation (φ a) < 1 := by
    by_contra! large
    apply hn
    apply (P.ring.valuation_le_one_iff _).mp
    rw [map_inv₀,map_inv₀,inv_le_one₀ (P.ring.valuation.pos_iff.mpr ((map_ne_zero _).mpr ha))]
    exact large
  let β := P.ring.valuation (P.volume (m.formIn L' K'))⁻¹
  have hpow : (P.ring.valuation (φ b)*β)^12 < 1 := by
    rw [mul_pow]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left cut zero_le)
    simpa only [a,π',φ,map_mul,map_zpow₀,zpow_ofNat,map_pow,RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply L L' K'] using up
  apply prolongation_obstruction (S := P.S) P.ring P.D P.factor P.regular _ _ nz _ mem
  change P.ring.valuation (φ b)*β < 1
  by_contra! large
  exact hpow.not_ge (one_le_pow₀ large)

end Ground

namespace Ground
open LangSilvermanConjecture.Arithmetic.AbelianHeights IsDedekindDomain NumberField
open scoped KaehlerDifferential TensorProduct
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

/-- A single admissible semistable extension and a scalar whose logarithmic
tuples cover every valuation in that extension. -/
def AttainedCover (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (r : ℝ) : Prop :=
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
    (K' : Type) (_ : Field K') (_ : Algebra L K') (_ : Algebra L' K') (_ : Algebra K K')
    (_ : IsScalarTower L L' K') (_ : IsScalarTower L K K') (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) ∧
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ ∧ IsAbovePlace w w' ∧
    ∃ c : L', c ≠ 0 ∧ normalizedLogAbs w w' c = r ∧
      ∀ W : ValuationSubring K',
        (∀ a : L', algebraMap L' K' a ∈ W ↔ w'.valuation L' a ≤ 1) →
        (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L)^k)*a ∈ W) →
        ∃ (b : K') (u : Fin g → K'ˣ), b ∈ W ∧ m.formIn L' K' = algebraMap L' K' c • b • logWedge u

theorem norm_le_of_attained_cover (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (r : ℝ)
    (upper : AttainedCover m w r) : m.finLogNorm w ≤ (r : EReal) := by
  obtain ⟨L',fL,nL,aL,K',fK,aLK,aL'K,aKK',tL,tK,w',inj,gen,above,c,nz,norm,cover⟩ := upper
  unfold TopFormModel.finLogNorm
  refine iInf_le_of_le L' <| iInf_le_of_le fL <| iInf_le_of_le nL <| iInf_le_of_le aL <|
    iInf_le_of_le K' <| iInf_le_of_le fK <| iInf_le_of_le aLK <| iInf_le_of_le aL'K <|
    iInf_le_of_le aKK' <| iInf_le_of_le tL <| iInf_le_of_le tK <| iInf_le_of_le w' <|
    iInf_le_of_le inj <| iInf_le_of_le gen <| iInf_le_of_le above ?_
  refine iSup_le fun W => iSup_le fun hw => iSup_le fun cof => sInf_le ?_
  obtain ⟨b,u,hb,vol⟩ := cover W hw cof
  refine ⟨r, ⟨c,nz,?_,norm.symm⟩,rfl⟩
  rw [vol]
  exact singleton_cover W _ b u hb

/-- The archive takes the difference of the two nonnegative sums. A positive
finite multiplier scales this expression even for extended-valued inputs. -/
def signedFiniteSum {ι : Type*} (v : ι → EReal) : EReal :=
  (((∑' i, (v i).toENNReal) : ENNReal) : EReal) - (((∑' i, (-v i).toENNReal) : ENNReal) : EReal)

theorem signed_scale {ι : Type*} (v : ι → EReal) (d : ℕ) :
    signedFiniteSum (fun i => (d : EReal)*v i) = d*signedFiniteSum v := by
  have nonneg : 0 ≤ (d:EReal) := by exact_mod_cast (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have finite : (d:EReal) ≠ ⊤ := by exact_mod_cast (EReal.coe_ne_top (d:ℝ))
  have scale : (((d:EReal).toENNReal : ENNReal):EReal) = d := EReal.coe_toENNReal nonneg
  simp only [signedFiniteSum,← mul_neg,EReal.toENNReal_mul nonneg,ENNReal.tsum_mul_left,
    EReal.coe_ennreal_mul,scale,EReal.mul_sub_of_nonneg_of_ne_top nonneg finite]

/-- The fixed-field relative height uses the ground branch at each finite
place and exactly the archive's archimedean normalization. -/
def fixedRelativeHeight (m : TopFormModel L K g) : EReal :=
  -(signedFiniteSum (cost m) + ∑ s : L →+* ℂ, ((1/2:ℝ):EReal)*(m.archSqNorm s).log)

private theorem arch_scale {ι : Type*} [Fintype ι] (v : ι → EReal) (d : ℕ) :
    (∑ i, ((1/2:ℝ):EReal)*((d:EReal)*v i)) = d*∑ i, ((1/2:ℝ):EReal)*v i := by
  simp only [mul_left_comm ((1/2:ℝ):EReal) (d:EReal)]
  simpa only [EReal.nsmul_eq_mul] using
    (Finset.smul_sum (s := Finset.univ) (r := d) (f := fun i => ((1/2:ℝ):EReal)*v i)).symm

theorem fixed_height_power (m : TopFormModel L K g) {K₁ : Type} [Field K₁] [Algebra L K₁]
    (one : TopFormModel L K₁ 1) (d : ℕ)
    (finite : ∀ w, cost m w = (d:EReal)*one.finLogNorm w)
    (arch : ∀ s, m.archSqNorm s = (one.archSqNorm s)^d) :
    fixedRelativeHeight m = d*one.relFaltingsHeight := by
  have pos : 0 ≤ (d:EReal) := by exact_mod_cast (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have ne : (d:EReal) ≠ ⊤ := by exact_mod_cast (EReal.coe_ne_top (d:ℝ))
  change -(signedFiniteSum (cost m) + _) = (d:EReal) * -(signedFiniteSum one.finLogNorm + _)
  rw [show cost m = fun w => (d:EReal)*one.finLogNorm w from funext finite,signed_scale,mul_neg,
    EReal.left_distrib_of_nonneg_of_ne_top pos ne]
  simp only [arch,ENNReal.log_pow,arch_scale]

/-- Every small ground scalar is excluded by the prolongation lower bound;
the successful integer is represented by a downstairs logarithmic tuple. -/
theorem scalar_cut_from_prolongation (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (hp : π ≠ 0) (ord : placeOrder w π = 1) (n : ℤ)
    (upper : UpperDeterminantCover m w π n) (frames : ProlongedFrames m w π n)
    (b : L) (hb : b ≠ 0) :
    (∀ W, Admissible w W → InLogLattice (L' := L) W (algebraMap L K b) (m.formIn L K)) ↔
      ⌈(g:ℝ)*n/12⌉ ≤ -placeOrder w b := by
  refine ⟨?_,lattice_from_upper_cover m w π hp ord n upper b hb⟩
  intro good
  have ub : cost m w ≤ ((-(placeOrder w b:ℝ)*Real.log (w.asIdeal.absNorm:ℝ):ℝ):EReal) := by
    apply iSup_le; intro W
    exact sInf_le ⟨_,⟨b,hb,good W W.2,(ground_scalar_norm w b).symm⟩,rfl⟩
  have h := (lower_from_prolonged_frames m w π hp ord n frames).trans ((finLogNorm_le_ground m w).trans ub)
  rw [Int.ceil_le,Int.cast_neg]
  exact (mul_le_mul_iff_left₀ (norm_log_positive w)).mp (EReal.coe_le_coe_iff.mp h)

/-- The one-copy value may be fractional. At twelve copies both the actual cost
and the literal extension infimum equal the integer target times log Nw. -/
theorem fixed_twelve_at_place (m : TopFormModel L K 12) (w : HeightOneSpectrum (𝓞 L))
    (π : L) (hp : π ≠ 0) (ord : placeOrder w π = 1) (n : ℤ)
    (upper : UpperDeterminantCover m w π n) (frames : ProlongedFrames m w π n) :
    m.finLogNorm w = cost m w ∧ cost m w = (((n:ℝ)*Real.log (w.asIdeal.absNorm:ℝ):ℝ):EReal) := by
  have base := cost_of_integer_cut m w _ (scalar_cut_from_prolongation m w π hp ord n upper frames)
  have lower := lower_from_prolonged_frames m w π hp ord n frames
  have eq : ((12:ℕ):ℝ)*(n:ℝ)/12 = n := by push_cast; ring
  rw [eq,Int.ceil_intCast] at base
  rw [eq] at lower
  exact ⟨le_antisymm (finLogNorm_le_ground m w) (base ▸ lower),base⟩

/-- The ground-field twelvefold computes twelve times the archive height of
one factor. The one-factor upper witness may live in a ramified extension;
the twelvefold upper cover and every scalar used in its evaluation are downstairs. -/
theorem twelvefold_fixed_relative_height (one : TopFormModel L K 1) (integral : Arch.IntegralAfterFieldChange one)
    (π : HeightOneSpectrum (𝓞 L) → L) (n : HeightOneSpectrum (𝓞 L) → ℤ)
    (unit : ∀ w, π w ≠ 0 ∧ placeOrder w (π w) = 1)
    (ground : ∀ w, Nonempty (UpperDeterminantCover (Arch.tensorPowerModel one integral 11).form w (π w) (n w)))
    (frames : ∀ w, ProlongedFrames (Arch.tensorPowerModel one integral 11).form w (π w) (n w))
    (upper : ∀ w, AttainedCover one w ((n w:ℝ)/12*Real.log (w.asIdeal.absNorm:ℝ)))
    (lower : ∀ w, ProlongedFrames one w (π w) (n w)) :
    fixedRelativeHeight (Arch.tensorPowerModel one integral 11).form = 12*one.relFaltingsHeight := by
  let m := (Arch.tensorPowerModel one integral 11).form
  apply fixed_height_power m one 12 _ (Arch.twelvefold_arch one integral)
  intro w
  obtain ⟨D⟩ := ground w
  have lb := lower_from_prolonged_frames one w (π w) (unit w).1 (unit w).2 (n w) (lower w)
  simp only [Nat.cast_one,one_mul] at lb
  rw [(fixed_twelve_at_place m w (π w) (unit w).1 (unit w).2 (n w) D (frames w)).2,
    le_antisymm (norm_le_of_attained_cover one w _ (upper w)) lb]
  have scaled : (n w:ℝ)*Real.log (w.asIdeal.absNorm:ℝ) =
      (12:ℝ)*((n w:ℝ)/12*Real.log (w.asIdeal.absNorm:ℝ)) := by ring
  simpa only [EReal.coe_mul,show ((12:ℝ):EReal) = ((12:ℕ):EReal) from EReal.coe_natCast (n := 12),Nat.cast_ofNat] using congrArg ((↑) : ℝ → EReal) scaled
end Ground

namespace Ground
open Wave17.M95 Wave17.M95.E1 LangSilvermanConjecture.Arithmetic.AbelianHeights
open scoped KaehlerDifferential

/-- The cutoff for a genuine generated dyadic elliptic function field, in
tensor degree one, quantified over every valuation and every logarithmic tuple.
The inverse scalar is the argument of the literal archive predicate. -/
theorem e1_all_valuations (n k : ℕ) (stable : 4 ≤ n) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m := 2) (n := n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    (∀ W : ValuationSubring P.K, W.valuation 2 < 1 →
      InLogLattice W ((2:P.K)^k)⁻¹ ω) ↔ ⌈((2+n:ℕ):ℝ)/2⌉ ≤ (k:ℤ) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m := 2) (n := n)).symm
  let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
  obtain ⟨fd,rank⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fd
  have dim : Module.finrank P.K Ω[P.K⁄Q₂] = 2+n := by simpa using rank
  have nr : ((2:P.K)^k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k (by norm_num : (2:P.K) ≠ 0))
  have equiv (W : ValuationSubring P.K) :
      InLogLattice W ((2:P.K)^k)⁻¹ ω ↔ (2:P.K)^k ∈ tensorLattice W (P.D ∘ e) 1 := by
    rw [lattice_scalar nr, inv_inv, tensor_one_archive W dim (P.D ∘ e) ω (volume_coordinate P e)]
  change (∀ W : ValuationSubring P.K, W.valuation 2 < 1 → InLogLattice W ((2:P.K)^k)⁻¹ ω) ↔ _
  simp_rw [equiv]
  have solved := e1_degree_one (d := n+2) (k := k) (by omega)
  change (∀ W : ValuationSubring P.K, W.valuation 2 < 1 → (2:P.K)^k ∈ tensorLattice W (P.D ∘ e) 1) ↔ ⌈((n+2:ℕ):ℝ)/2⌉ ≤ (k:ℤ) at solved
  simpa only [Nat.add_comm n 2] using solved
end Ground

namespace Orders
/-- With a pair of non-self-dual characters the square test only sees
the sum of their orders. For C₃ the order vector (0,−1,1) kills every square. -/
theorem cyclic_three_counterexample :
    ∃ b : ZMod 3 → ℤ, b 0 = 0 ∧ b 1 < 0 ∧
      ∀ a : ZMod 3 → ℕ, ∑ k, b k * (cyc3Square a k : ℤ) = 0 := by
  let b : ZMod 3 → ℤ := fun k => if k = 1 then -1 else if k = 2 then 1 else 0
  refine ⟨b,by decide,by decide,?_⟩
  intro a
  have U : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  simp [U,b,cyc3_all_squares,show (0:ZMod 3) ≠ 1 by decide,show (0:ZMod 3) ≠ 2 by decide,
    show (1:ZMod 3) ≠ 2 by decide,show (2:ZMod 3) ≠ 1 by decide]
end Orders

namespace Ground
/-- Type II at five and the dyadic quartic twist already force the universal
denominator twelve when tested on actual rational Weierstrass discriminants. -/
def typeIIAtFive : WeierstrassCurve ℚ := ⟨0,0,0,0,5⟩

theorem typeII_slope : typeIIAtFive.Δ = -10800 ∧ typeIIAtFive.c₄ = 0 ∧
    padicValRat 5 typeIIAtFive.Δ = 2 := by
  norm_num [typeIIAtFive,WeierstrassCurve.Δ,WeierstrassCurve.c₄,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,padicValRat]
  change (padicValNat 5 10800 : ℤ) = 2
  have lo : 2 ≤ padicValNat 5 10800 := (Nat.pow_dvd_iff_le_padicValNat (by decide) (by decide)).mp (by decide)
  have hi : ¬3 ≤ padicValNat 5 10800 := fun h => (by decide : ¬5^3 ∣ 10800) ((Nat.pow_dvd_iff_le_padicValNat (by decide) (by decide)).mpr h)
  omega

theorem two_curve_denominators (d : ℕ) :
    ((⌈(d : ℝ)*(3/4)⌉ : ℝ) = d*(3/4) ∧ (⌈(d : ℝ)*(1/6)⌉ : ℝ) = d*(1/6)) ↔ 12 ∣ d := by
  constructor
  · rintro ⟨h,k⟩
    have four : (4:ℝ)*⌈(d : ℝ)*(3/4)⌉ = 3*d := by linarith only [h]
    have six : (6:ℝ)*⌈(d : ℝ)*(1/6)⌉ = d := by linarith only [k]
    have a : (4:ℤ)*⌈(d : ℝ)*(3/4)⌉ = 3*d := by exact_mod_cast four
    have b : (6:ℤ)*⌈(d : ℝ)*(1/6)⌉ = d := by exact_mod_cast six
    omega
  · intro h
    have e := (exact_twelfths d).mpr h
    constructor
    · have eq : (d:ℝ)*(3/4) = (d:ℝ)*(9:ℤ)/12 := by push_cast;ring
      rw [eq]; exact e 9
    · have eq : (d:ℝ)*(1/6) = (d:ℝ)*(2:ℤ)/12 := by push_cast;ring
      rw [eq]; exact e 2
end Ground

namespace Torsor
open Finset
open scoped Classical

/-- The two torsor identities suffice even on a field over which the point set is empty. -/
def shear {T E : Type*} (sub : T → T → E) (add : E → T → T)
    (cancel : ∀ a b, add (sub a b) b = a) (recover : ∀ v b, sub (add v b) b = v)
    (m : ℕ) : (Fin (m+1) → T) ≃ T × (Fin m → E) where
  toFun t := (t 0, fun j => sub (t j.succ) (t 0))
  invFun p := Fin.cons p.1 (fun j => add (p.2 j) p.1)
  left_inv t := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [cancel]
  right_inv p := by ext <;> simp [recover]

def abelianShear (E T : Type*) [AddCommGroup E] [AddTorsor E T] (m : ℕ) :
    (Fin (m+1) → T) ≃ T × (Fin m → E) :=
  shear (fun a b => a -ᵥ b) (fun v b => v +ᵥ b) vsub_vadd vadd_vsub m

theorem shear_natural {T E U A : Type*} {m : ℕ} (sub : T → T → E) (dif : U → U → A)
    (f : T → U) (g : E → A) (h : ∀ t s, g (sub t s) = dif (f t) (f s))
    (t : Fin (m+1) → T) :
    (f (t 0), fun j : Fin m => g (sub (t j.succ) (t 0))) =
    (f (t 0), fun j : Fin m => dif (f (t j.succ)) (f (t 0))) := by simp [h]

def jacobian (R : Type*) [CommRing R] (κ : Type*) [DecidableEq κ] (m : ℕ) :
    Matrix (κ ⊕ (Fin m × κ)) (κ ⊕ (Fin m × κ)) R :=
  Matrix.fromBlocks 1 0 (fun j k => if j.2 = k then -1 else 0) 1

theorem jacobian_one (R κ : Type*) [CommRing R] [Fintype κ] [DecidableEq κ] (m : ℕ) :
    (jacobian R κ m).det = 1 := by
  unfold jacobian
  exact (Matrix.det_fromBlocks_zero₁₂ _ _ _).trans (by simp)

abbrev Slots (κ : Type*) (m : ℕ) := κ ⊕ (Fin m × κ)

def shearRows {κ M : Type*} [AddGroup M] {m : ℕ} (v : Slots κ m → M)
    (s : Finset (Fin m × κ)) : Slots κ m → M
  | .inl k => v (.inl k)
  | .inr j => if j ∈ s then v (.inr j) - v (.inl j.2) else v (.inr j)

theorem invariant_wedge {R κ M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] {m : ℕ} (ω : M [⋀^Slots κ m]→ₗ[R] V)
    (v : Slots κ m → M) (s : Finset (Fin m × κ)) : ω (shearRows v s) = ω v := by
  classical
  induction s using Finset.induction_on with
  | empty => convert rfl using 2; funext i; cases i <;> simp [shearRows]
  | @insert i s hi ih =>
    have he : shearRows v (insert i s) = Function.update (shearRows v s) (.inr i)
        (shearRows v s (.inr i) - shearRows v s (.inl i.2)) := by
      funext u; cases u with
      | inl k => simp [shearRows, Function.update_of_ne]
      | inr j => by_cases h : j = i <;> simp_all [shearRows, Function.update]
    rw [he, ω.map_update_sub, Function.update_eq_self, ω.map_update_self _ (by simp), sub_zero, ih]

theorem wedge_lattice_preserved {R κ M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] [Fintype κ] {m : ℕ}
    (ω : M [⋀^Slots κ m]→ₗ[R] V) (v : Slots κ m → M) (L : Submodule R V) :
    ω (shearRows v univ) ∈ L ↔ ω v ∈ L := by rw [invariant_wedge]

/-- Generic-divisor lower bounds and arbitrarily accurate upper covers determine
the power cost even when the one-copy supremum is not a maximum. -/
theorem good_cost (α : ℕ → ℝ) (a s : ℝ) (m : ℕ)
    (lower : ∀ ε : ℝ, 0 < ε → a - ε + m*s ≤ α (m+1))
    (upper : ∀ ε : ℝ, 0 < ε → α (m+1) ≤ a + ε + m*s) :
    α (m+1) = a + m*s := by
  apply le_antisymm <;> by_contra! h
  · have := upper ((α (m+1) - (a + m*s))/2) (by linarith); linarith
  · have := lower (((a + m*s) - α (m+1))/2) (by linarith); linarith

theorem semistable_residual (α : ℕ → ℝ) (a s : ℝ) (D : ℕ)
    (stable : ∀ m ≥ D, α (m+1) = a + m*s) :
    Filter.Tendsto (fun d : ℕ => α d - d*s) Filter.atTop (nhds (a-s)) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop (D+1)] with d hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [stable k (by omega)]; push_cast; ring

def raynaudBudget (u e eK v Np : ℕ) := (u-1) + Np*e*(e-1)*max 1 (u*eK*v)

theorem mixed_budget_covers {u e eK v Np m : ℕ} (h : raynaudBudget u e eK v Np ≤ m) :
    Np*e*(e-1) ≤ m-(u-1) ∧ Np*(e-1)*e*(u*eK*v) ≤ m-(u-1) := by
  have t : Np*e*(e-1)*max 1 (u*eK*v) ≤ m-(u-1) := by unfold raynaudBudget at h; omega
  constructor
  · simpa using (mul_le_mul_of_nonneg_left (le_max_left 1 (u*eK*v)) (Nat.zero_le (Np*e*(e-1)))).trans t
  · convert (mul_le_mul_of_nonneg_left (le_max_right 1 (u*eK*v)) (Nat.zero_le (Np*e*(e-1)))).trans t using 1; ring

/-- Least positive stabilization index of an actual cost sequence. -/
def Stabilizes (α : ℕ → ℝ) (s : ℝ) (k : ℕ) := 0 < k ∧ ∀ m ≥ k, α m = m*s

theorem mixed_index_bound (α : ℕ → ℝ) (s : ℝ) {e eK v Np : ℕ} (he : 1 < e)
    (descend : ∀ m, Np*e*(e-1) ≤ m-(e-1) → Np*(e-1)*e*(e*eK*v) ≤ m-(e-1) →
      e-1 ≤ m → α m = m*s) :
    ∃ h : ∃ k, Stabilizes α s k, Nat.find h ≤ raynaudBudget e e eK v Np := by
  have H : Stabilizes α s (raynaudBudget e e eK v Np) := by
    constructor
    · unfold raynaudBudget; omega
    · intro m hm
      obtain ⟨a,b⟩ := mixed_budget_covers hm
      apply descend m a b
      unfold raynaudBudget at hm; omega
  exact ⟨⟨_,H⟩, Nat.find_min' _ H⟩

theorem tame_index_one (α : ℕ → ℝ) (s : ℝ) (splitCost : α 1 = s)
    (splitProduct : ∀ m, α (m+1) = α 1 + m*s) :
    ∃ h : ∃ k, Stabilizes α s k, Nat.find h = 1 := by
  have H : Stabilizes α s 1 := by
    refine ⟨by decide, ?_⟩
    rintro (_ | m) hm
    · omega
    · rw [splitProduct,splitCost]; push_cast; ring
  let h : ∃ k, Stabilizes α s k := ⟨1,H⟩
  have low := (Nat.find_spec h).1
  exact ⟨h, by have := Nat.find_min' h H; omega⟩

theorem mixed_dyadic_examples :
    raynaudBudget 2 2 1 1 4 = 17 ∧ raynaudBudget 8 8 1 3 4 = 5383 := by decide
end Torsor

namespace Torsor
open Finset LangSilvermanConjecture.Arithmetic.AbelianHeights
open scoped KaehlerDifferential Classical

/-- Preservation for the archive's integral scalar and top wedge under the
block shear of invariant differential rows. -/
theorem shear_log_lattice {L K κ : Type} [Field L] [Field K] [Algebra L K] [Fintype κ]
    {m g : ℕ} (order : Fin g ≃ Slots κ m) (v : Slots κ m → Ω[K⁄L]) (W : ValuationSubring K) (c : K) :
    InLogLattice W c (exteriorPower.ιMulti K g ((shearRows v univ) ∘ order)) ↔
      InLogLattice W c (exteriorPower.ιMulti K g (v ∘ order)) := by
  have h := invariant_wedge ((exteriorPower.ιMulti K g (M := Ω[K⁄L])).domDomCongr order) v univ
  change exteriorPower.ιMulti K g ((shearRows v univ) ∘ order) = exteriorPower.ιMulti K g (v ∘ order) at h
  rw [h]
end Torsor

namespace Torsor
open CategoryTheory CategoryTheory.Limits
open scoped Classical
/-- The shear as a morphism over the base, in any category with the indicated
products (in particular schemes over a field). Its formulas work on S-points
for every test object, including those with no points of the torsor. -/
def productIso {C : Type*} [Category C] (T E : C) (m : ℕ)
    [HasFiniteProducts C] (sub : T ⨯ T ⟶ E) (add : E ⨯ T ⟶ T)
    (cancel : ∀ {S : C} (a b : S ⟶ T), prod.lift (prod.lift a b ≫ sub) b ≫ add = a)
    (recover : ∀ {S : C} (v : S ⟶ E) (b : S ⟶ T), prod.lift (prod.lift v b ≫ add) b ≫ sub = v) :
    (∏ᶜ (fun _ : Fin (m+1) => T)) ≅ T ⨯ (∏ᶜ (fun _ : Fin m => E)) := by
  let t := fun i : Fin (m+1) => Pi.π (fun _ : Fin (m+1) => T) i
  let e := fun i : Fin m => Pi.π (fun _ : Fin m => E) i
  let f := prod.lift (t 0) (Pi.lift (fun i : Fin m => prod.lift (t i.succ) (t 0) ≫ sub))
  let b : T ⨯ (∏ᶜ (fun _ : Fin m => E)) ⟶ T := prod.fst
  let v (i : Fin m) : T ⨯ (∏ᶜ (fun _ : Fin m => E)) ⟶ E := prod.snd ≫ e i
  let r : (T ⨯ (∏ᶜ (fun _ : Fin m => E))) ⟶ (∏ᶜ (fun _ : Fin (m+1) => T)) := Pi.lift (Fin.cons b (fun i => prod.lift (v i) b ≫ add))
  refine ⟨f,r,?_,?_⟩
  · apply Pi.hom_ext; intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [r,f,b,t]
    · simp [r,f,b,v,t,e]
      rw [← Category.assoc,prod.comp_lift]
      simp [cancel]
  · apply prod.hom_ext
    · simp [r,f,b,t]
    · apply Pi.hom_ext; intro i
      simp [r,f,b,v,t,e]
      rw [← Category.assoc,prod.comp_lift]
      simp [recover]
end Torsor

namespace Torsor
open scoped Classical
/-- Local cost comparison on a torsor power. Each product valuation restricts to
a torsor valuation. Conversely, adjoining independent generic good components above
each torsor valuation supplies a lower test. Suprema need not be attained. -/
theorem good_product {I J : Type*} (one : I → ℝ) (power : J → ℝ) (a b s : ℝ) (m : ℕ)
    (one_cost : IsLUB (Set.range one) a) (pow_cost : IsLUB (Set.range power) b)
    (restrict : ∀ y, ∃ x, power y ≤ one x + m*s)
    (generic : ∀ x, ∃ y, one x + m*s ≤ power y) : b = a + m*s := by
  apply le_antisymm
  · apply pow_cost.2; rintro _ ⟨y,rfl⟩
    obtain ⟨x,h⟩ := restrict y
    exact h.trans (add_le_add_left (one_cost.1 ⟨x,rfl⟩) _)
  · have h : a ≤ b-m*s := by
      apply one_cost.2; rintro _ ⟨x,rfl⟩
      obtain ⟨y,h⟩ := generic x
      have := pow_cost.1 ⟨y,rfl⟩; linarith
    linarith

/-- Both full-wedge interpolation charges are paid by the same m−e+1 saving
factors. The cap b=π/e is in the units of the prolongation. -/
theorem raynaud_charge {m e eK v Np : ℕ} {π b loss : ℝ}
    (he : 1 < e) (hn : 0 < Np) (hb : 0 ≤ b) (hm : raynaudBudget e e eK v Np ≤ m)
    (cases : loss ≤ (e:ℝ)*(e-1)*b ∨
      (e:ℝ)*b = π ∧ loss ≤ (e-1:ℝ)*e*eK*v*π) :
    loss ≤ ((m-(e-1) : ℕ) : ℝ)*b/Np := by
  obtain ⟨h₁,h₂⟩ := mixed_budget_covers hm
  have E : 1 ≤ e := by omega
  have h₁' : (Np:ℝ)*e*(e-1) ≤ ((m-(e-1) : ℕ) : ℝ) := by
    have hh : ((Np*e*(e-1) : ℕ) : ℝ) ≤ ((m-(e-1) : ℕ) : ℝ) := by exact_mod_cast h₁
    simpa only [Nat.cast_mul,Nat.cast_sub E,Nat.cast_one] using hh
  have h₂' : (Np:ℝ)*(e-1)*e*(e*eK*v) ≤ ((m-(e-1) : ℕ) : ℝ) := by
    have hh : ((Np*(e-1)*e*(e*eK*v) : ℕ) : ℝ) ≤ ((m-(e-1) : ℕ) : ℝ) := by exact_mod_cast h₂
    simpa only [Nat.cast_mul,Nat.cast_sub E,Nat.cast_one] using hh
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<Np)).mpr
  rcases cases with h | ⟨rfl,h⟩
  · nlinarith only [mul_le_mul_of_nonneg_right h₁' hb,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Np : (0:ℝ)≤Np)]
  · nlinarith only [mul_le_mul_of_nonneg_right h₂' hb,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Np : (0:ℝ)≤Np)]

/-- The input is a valuationwise interpolation estimate, its dichotomy of
charges, and the generic-component lower bound. The conclusion bounds the
least positive dimension at which equality persists. -/
theorem mixed_raynaud_index (I : ℕ → Type*) (localCost : (m : ℕ) → I m → ℝ)
    (α : ℕ → ℝ) (s : ℝ) {e eK v Np : ℕ} (he : 1 < e) (hn : 0 < Np)
    (supremum : ∀ m, IsLUB (Set.range (localCost m)) (α m))
    (generic : ∀ m, m*s ≤ α m)
    (interpolate : ∀ m, e-1 ≤ m → ∀ y : I m, ∃ π b loss : ℝ, 0 ≤ b ∧
      (loss ≤ (e:ℝ)*(e-1)*b ∨ (e:ℝ)*b = π ∧ loss ≤ (e-1:ℝ)*e*eK*v*π) ∧
      localCost m y ≤ m*s + loss - ((m-(e-1) : ℕ):ℝ)*b/Np) :
    ∃ h : ∃ k, Stabilizes α s k, Nat.find h ≤
      (e-1)+Np*e*(e-1)*max 1 (e*eK*v) := by
  let D := raynaudBudget e e eK v Np
  have H : Stabilizes α s D := by
    constructor
    · dsimp [D,raynaudBudget]; omega
    · intro m hm
      apply le_antisymm _ (generic m)
      apply (supremum m).2; rintro _ ⟨y,rfl⟩
      have cut : e-1 ≤ m := by dsimp [D,raynaudBudget] at hm; omega
      obtain ⟨π,b,loss,hb,cases,estimate⟩ := interpolate m cut y
      have paid := raynaud_charge he hn hb hm cases
      linarith
  exact ⟨⟨D,H⟩,Nat.find_min' _ H⟩

/-- In the tame case the one-factor descent suffices: arbitrary product valuations
can be bounded by the sum of the restrictions. -/
theorem tame_stabilization {p e : ℕ} (I : ℕ → Type*) (c : (m : ℕ) → I m → ℝ)
    (α : ℕ → ℝ) (s : ℝ) (tame : padicValNat p e = 0)
    (local_tame : padicValNat p e = 0 → ∀ i, c 1 i ≤ s)
    (product : ∀ m, 0 < m → ∀ i : I m, ∃ q : Fin m → I 1, c m i ≤ ∑ j, c 1 (q j))
    (supremum : ∀ m, IsLUB (Set.range (c m)) (α m)) (generic : ∀ m, m*s ≤ α m) :
    ∃ h : ∃ k, Stabilizes α s k, Nat.find h = 1 := by
  have H : Stabilizes α s 1 := by
    refine ⟨by decide,fun m hm => le_antisymm ((supremum m).2 ?_) (generic m)⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨q,hq⟩ := product m hm i
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => local_tame tame (q j))
    exact hq.trans (by simpa using hsum)
  let h : ∃ k, Stabilizes α s k := ⟨1,H⟩
  have lo := (Nat.find_spec h).1
  exact ⟨h, by have := Nat.find_min' h H; omega⟩
end Torsor

namespace Torsor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LangSilvermanConjecture.Arithmetic.AbelianHeights

/-- A torsor over the base field, expressed by the isomorphism (u,t) ↦ (u+t,t).
No rational torsor point is used. The second-coordinate identity recovers
the difference morphism from that single isomorphism. -/
def archiveTorsorPower {L : Type} [Field L] (A : AbelianVariety L) (T : Over (Spec (.of L)))
    (action : A.toOver ⨯ T ≅ T ⨯ T) (overSecond : action.hom ≫ prod.snd = prod.snd) (m : ℕ) :
    (∏ᶜ (fun _ : Fin (m+1) => T)) ≅ T ⨯ (∏ᶜ (fun _ : Fin m => A.toOver)) := by
  have invSecond : action.inv ≫ prod.snd = prod.snd := by rw [← overSecond,action.inv_hom_id_assoc]
  apply productIso T A.toOver m (action.inv ≫ prod.fst) (action.hom ≫ prod.fst)
  · intro S a b
    have he : prod.lift (prod.lift a b ≫ action.inv ≫ prod.fst) b = prod.lift a b ≫ action.inv := by
      apply prod.hom_ext <;> simp [invSecond]
    rw [he]; simp
  · intro S u b
    have he : prod.lift (prod.lift u b ≫ action.hom ≫ prod.fst) b = prod.lift u b ≫ action.hom := by
      apply prod.hom_ext <;> simp [overSecond]
    rw [he]; simp

/-- The cost of the top log wedge as a supremum of infima. The witnesses
on the upper side are individual tuples. The lower comparison quantifies
over all tuples on a generic extension of a given torsor valuation. -/
theorem torsor_wedge_cost {I J : Type*} (U : I → Type*) (V : J → Type*)
    (t : ∀ i, U i → ℝ) (p : ∀ j, V j → ℝ) (tLocal : I → ℝ) (pLocal : J → ℝ)
    (a b s : ℝ) (m : ℕ)
    (tinf : ∀ i, IsGLB (Set.range (t i)) (tLocal i))
    (pinf : ∀ j, IsGLB (Set.range (p j)) (pLocal j))
    (supT : IsLUB (Set.range tLocal) a) (supP : IsLUB (Set.range pLocal) b)
    (lift : ∀ j, ∃ i, ∀ u : U i, ∃ v : V j, p j v ≤ t i u + m*s)
    (generic : ∀ i, ∃ j, ∀ v : V j, ∃ u : U i, t i u + m*s ≤ p j v) :
    b = a + m*s := by
  apply good_product tLocal pLocal a b s m supT supP
  · intro j
    obtain ⟨i,hi⟩ := lift j
    refine ⟨i,?_⟩
    have bound : pLocal j - m*s ≤ tLocal i := by
      apply (tinf i).2; rintro _ ⟨u,rfl⟩
      obtain ⟨v,h⟩ := hi u
      have := (pinf j).1 (Set.mem_range_self v); linarith
    linarith
  · intro i
    obtain ⟨j,hj⟩ := generic i
    refine ⟨j,(pinf j).2 ?_⟩
    rintro _ ⟨v,rfl⟩; obtain ⟨u,h⟩ := hj v
    exact (add_le_add_left ((tinf i).1 (Set.mem_range_self u)) _).trans h

/-- Mixed semistable interpolation applied to the whole torsor wedge. A
torsor valuation is retained; all the saving terms come from abelian factors. -/
theorem semistable_torsor (I : Type*) (J : ℕ → Type*) (t : I → ℝ) (p : (m : ℕ) → J m → ℝ)
    (a s : ℝ) (α : ℕ → ℝ) {e eK v Np : ℕ} (he : 1 < e) (hn : 0 < Np)
    (supT : IsLUB (Set.range t) a) (supP : ∀ m, IsLUB (Set.range (p m)) (α (m+1)))
    (generic : ∀ m i, ∃ j, t i + m*s ≤ p m j)
    (descend : ∀ m, e-1 ≤ m → ∀ j : J m, ∃ i : I, ∃ π b loss : ℝ, 0 ≤ b ∧
      (loss ≤ (e:ℝ)*(e-1)*b ∨ (e:ℝ)*b = π ∧ loss ≤ (e-1:ℝ)*e*eK*v*π) ∧
      p m j ≤ t i + m*s + loss - ((m-(e-1) : ℕ):ℝ)*b/Np) :
    (∀ m ≥ raynaudBudget e e eK v Np, α (m+1) = a+m*s) ∧
      Filter.Tendsto (fun d : ℕ => α d-d*s) Filter.atTop (nhds (a-s)) := by
  have stable (m : ℕ) (hm : raynaudBudget e e eK v Np ≤ m) : α (m+1) = a+m*s := by
    apply good_product t (p m) a _ s m supT (supP m) _ (generic m)
    intro j
    obtain ⟨i,π,b,loss,hb,cases,h⟩ := descend m (by unfold raynaudBudget at hm; omega) j
    have paid := raynaud_charge he hn hb hm cases
    exact ⟨i,by linarith⟩
  exact ⟨stable,semistable_residual α a s _ stable⟩
end Torsor

namespace Torsor
open Matrix Finset
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A single exceptional direction costs at most one extra copy of a.
Bordering by a single row makes this independent of the size of the matrix. -/
theorem one_direction (W : ValuationSubring K) (a : W) (B : Matrix ι ι W)
    (Q : Matrix ι (Fin 1) W) (U : Matrix (Fin 1) ι K)
    (integral : ∀ j, (a:K)*U 0 j ∈ W) :
    (a:K) * (B.map Subtype.val + Q.map Subtype.val * U).det ∈ W := by
  let M := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) U (-(Q.map Subtype.val)) (B.map Subtype.val)
  let i : Fin 1 ⊕ ι := .inl 0
  let N := M.updateRow i ((a:K) • M i)
  have H (j k) : N j k ∈ W := by
    cases j with
    | inl j =>
      have eq : j = 0 := Fin.eq_zero j
      subst j
      cases k with
      | inl k =>
        have e : k=0 := Fin.eq_zero k
        subst k; simp [N,M,i,Matrix.updateRow_self]
      | inr k => simpa [N,M,i,Matrix.updateRow_self] using integral k
    | inr j =>
      cases k with
      | inl k => simp [N,M,i,Matrix.updateRow_ne]
      | inr k => simp [N,M,i,Matrix.updateRow_ne]
  let P : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) W := .of fun j k => ⟨N j k,H j k⟩
  have det := W.toSubring.subtype.map_det P
  change (P.det:K) = N.det at det
  have need : N.det ∈ W := det ▸ P.det.property
  simpa only [N,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,M,Matrix.det_fromBlocks_one₁₁,
    Matrix.neg_mul,sub_neg_eq_add] using need

/-- Clearing precisely the exceptional rows contributes their count to the
exponent. All of their residuals can share the same interpolating direction. -/
theorem exceptional_rows (W : ValuationSubring K) (a : W) (s : Finset ι)
    (M : Matrix ι ι K) (B : Matrix ι ι W) (Q : Matrix ι (Fin 1) W) (U : Matrix (Fin 1) ι K)
    (integral : ∀ j, (a:K)*U 0 j ∈ W)
    (rows : Matrix.diagonal (fun i => if i ∈ s then (a:K) else 1) * M =
      B.map Subtype.val + Q.map Subtype.val * U) :
    (a:K)^(s.card+1)*M.det ∈ W := by
  have H := one_direction W a B Q U integral
  rw [← rows,Matrix.det_mul,Matrix.det_diagonal] at H
  simpa [pow_succ,mul_left_comm,mul_comm,mul_assoc] using H
end Torsor

namespace Localization
open scoped Pointwise
def multiples (n : ℕ) : Submodule ℤ ℤ := Ideal.span ({(n : ℤ)} : Set ℤ)
def within (g n : ℕ) := (multiples n).comap (multiples g).subtype

theorem lattice_sequence (g h U : ℕ) (hgh : g ∣ h) (hhU : h ∣ U) :
    ∃ le : within g U ≤ within g h,
    ∃ j : ((within g h) ⧸ (within g U).comap (within g h).subtype) →ₗ[ℤ]
            (multiples g) ⧸ (within g U),
      Function.Injective j ∧ Function.Exact j (Submodule.factor le) ∧
        Function.Surjective (Submodule.factor le) ∧ multiples h ≤ multiples g := by
  have nested {a b : ℕ} (h : a ∣ b) : multiples b ≤ multiples a := by
    apply Ideal.span_singleton_le_span_singleton.mpr; exact_mod_cast h
  have le : within g U ≤ within g h := Submodule.comap_mono (nested hhU)
  obtain ⟨j,hi,he,hs⟩ := Wave17.M95.four_lattice_exact _ _ le
  exact ⟨le,j,hi,he,hs,nested hgh⟩

theorem branch_indices (g h U component : ℕ) (gpos : 0 < g)
    (gh : g ∣ h) (hU : h ∣ U) (gc : g ∣ component) :
    U/g = (h/g)*(U/h) ∧ component*(U/g) = g*((component/g)*(h/g)*(U/h)) := by
  have hh := Nat.div_mul_cancel gh
  have hu := Nat.div_mul_cancel hU
  have hc := Nat.div_mul_cancel gc
  have he : h/g * (U/h) * g = U := by calc
    _ = (U/h) * (h/g*g) := by ring
    _ = U := by rw [hh,hu]
  have eq := congrArg (fun n : ℕ => n/g) he
  simp only [Nat.mul_div_cancel _ gpos] at eq
  constructor
  · exact eq.symm
  · rw [← eq]; nlinarith only [congrArg (fun n : ℕ => n * (h/g) * (U/h)) hc]

theorem modular_degree (g h U c m : ℕ) (hg : 0 < g)
    (gh : g ∣ h) (hU : h ∣ U) (gc : g ∣ c) (comparison : g*m = c*(U/g)) :
    m = (c/g)*(h/g)*(U/h) := by
  exact Nat.eq_of_mul_eq_mul_left hg (comparison.trans (branch_indices g h U c hg gh hU gc).2)

/-- The exponent loss is (1+δ)(ε+2η), with leading constant C₂η²/C₁. -/
theorem abc_localization (N c δ ε η C₁ C₂ comp old newIndex m : ℝ)
    (hN : 1 ≤ N) (hc : 1 < c) (hη : 0 < η)
    (hexp : ε+2*η ≤ 1) (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hr : 0 ≤ newIndex)
    (growth : N ^ (1+δ) ≤ c) (upper : comp*old ≤ C₁*c^ε)
    (lower : C₂*N*c / (Real.log c)^2 ≤ m) (factorization : m = comp*old*newIndex) :
    (C₂*η^2/C₁) * N ^ (2+δ-(1+δ)*(ε+2*η)) ≤ newIndex := by
  have hn : 0 < N := by linarith
  have cc : 0 < c := by linarith
  have hl := Real.log_pos hc
  have logbound := Real.log_le_rpow_div cc.le hη
  have logSq := pow_le_pow_left₀ hl.le logbound 2
  have mass := (div_le_iff₀ (sq_pos_of_pos hl)).mp lower
  rw [factorization] at mass
  have up := mul_le_mul_of_nonneg_right upper hr
  have step : C₂*N*c ≤ (C₁*c^ε*newIndex) * ((c^η / η)^2) :=
    mass.trans (mul_le_mul (up) logSq (sq_nonneg _) (by positivity))
  have eq : c^ε * (c^η)^2 = c^(ε+2*η) := by
    rw [Real.rpow_add cc, two_mul, Real.rpow_add cc, pow_two]
  have bound : C₂*η^2*N*c^(1-(ε+2*η)) ≤ C₁*newIndex := by
    apply (mul_le_mul_iff_left₀ (show 0 < c^(ε+2*η) by positivity)).mp
    rw [mul_assoc, ← Real.rpow_add cc, sub_add_cancel, Real.rpow_one]
    field_simp at step
    rw [← eq]
    nlinarith only [step]
  have powers := Real.rpow_le_rpow (Real.rpow_nonneg hn.le _) growth (sub_nonneg.mpr hexp)
  rw [← Real.rpow_mul hn.le] at powers
  have htarget : N ^ (2+δ-(1+δ)*(ε+2*η)) = N * N^((1+δ)*(1-(ε+2*η))) := by
    rw [show 2+δ-(1+δ)*(ε+2*η) = 1+(1+δ)*(1-(ε+2*η)) by ring, Real.rpow_add hn, Real.rpow_one]
  rw [htarget, div_mul_eq_mul_div, div_le_iff₀ h₁]
  nlinarith only [bound, mul_le_mul_of_nonneg_left powers (show 0 ≤ C₂*η^2*N by positivity)]
end Localization

namespace Localization
/-- The number of cosets in the literal lattice quotient. The formula allows
U = 0, in which case Nat.card assigns zero to an infinite quotient. -/
theorem quotient_card (g U : ℕ) (hg : 0 < g) (h : g ∣ U) :
    Nat.card ((multiples g) ⧸ within g U) = U/g := by
  change (multiples U).toAddSubgroup.relIndex (multiples g).toAddSubgroup = U/g
  simp only [multiples,Ideal.span_singleton_toAddSubgroup_eq_zmultiples]
  have hi := Int.relIndex_zmultiples_mul U g
  rw [Nat.gcd_eq_right h] at hi
  exact (Nat.div_eq_of_eq_mul_left hg hi.symm).symm

theorem index_factorization (g h U c m : ℕ) (hg : 0 < g) (hh : 0 < h)
    (gh : g ∣ h) (hU : h ∣ U) (gc : g ∣ c)
    (comparison : g*m = c*Nat.card ((multiples g) ⧸ within g U)) :
    Nat.card ((multiples g) ⧸ within g U) =
      Nat.card ((multiples g) ⧸ within g h) * Nat.card ((multiples h) ⧸ within h U) ∧
    m = (c/g)*Nat.card ((multiples g) ⧸ within g h)*Nat.card ((multiples h) ⧸ within h U) := by
  rw [quotient_card g U hg (gh.trans hU)] at comparison ⊢
  rw [quotient_card g h hg gh,quotient_card h U hh hU]
  exact ⟨(branch_indices g h U c hg gh hU gc).1,modular_degree _ _ _ _ _ hg gh hU gc comparison⟩
end Localization

namespace Localization
private theorem nested_multiples {g h : ℕ} (gh : g ∣ h) : multiples h ≤ multiples g := by
  apply Ideal.span_singleton_le_span_singleton.mpr; exact_mod_cast gh

/-- On representatives this sends the integer x divisible by h to the same x in gℤ/Uℤ. -/
def includeNew (g h U : ℕ) (gh : g ∣ h) :
    ((multiples h) ⧸ within h U) →ₗ[ℤ] ((multiples g) ⧸ within g U) :=
  (within h U).mapQ (within g U) (Submodule.inclusion (nested_multiples gh)) (fun _ h => h)

/-- The representative is kept and the modulus is reduced from U to h. -/
def reduceMod (g h U : ℕ) (hU : h ∣ U) :
    ((multiples g) ⧸ within g U) →ₗ[ℤ] ((multiples g) ⧸ within g h) :=
  Submodule.factor (Submodule.comap_mono (nested_multiples hU))

theorem integral_short_exact (g h U : ℕ) (gh : g ∣ h) (hU : h ∣ U) :
    Function.Injective (includeNew g h U gh) ∧
    Function.Exact (includeNew g h U gh) (reduceMod g h U hU) ∧
    Function.Surjective (reduceMod g h U hU) := by
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_), ?_, Submodule.factor_surjective (show within g U ≤ within g h from Submodule.comap_mono (nested_multiples hU))⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := (within h U).mkQ_surjective z
    change (within g U).mkQ (Submodule.inclusion (nested_multiples gh) x) = 0 at hz
    exact (Submodule.Quotient.mk_eq_zero (within h U)).mpr ((Submodule.Quotient.mk_eq_zero (within g U)).mp hz)
  · intro z
    obtain ⟨x,rfl⟩ := (within g U).mkQ_surjective z
    constructor
    · intro hx
      have mem : x.val ∈ multiples h := (Submodule.Quotient.mk_eq_zero (within g h)).mp hx
      exact ⟨(within h U).mkQ ⟨x.val,mem⟩,rfl⟩
    · rintro ⟨y,eq⟩
      obtain ⟨a,rfl⟩ := (within h U).mkQ_surjective y
      rw [← eq]
      exact (Submodule.Quotient.mk_eq_zero (within g h)).mpr a.property
end Localization

namespace SumProduct
open Finset
open scoped Classical
variable {F : Type*} [Field F]

/-- Uniform bound on finite sets of affine points of the diagonal plane quartics. -/
def QuarticBound (F : Type*) [Field F] (G : ℕ) : Prop :=
  ∀ α β t : F, α ≠ 0 → β ≠ 0 → t ≠ 0 → ∀ S : Finset (F × F),
    (∀ z ∈ S, α*z.1^4 - β*z.2^4 = t) → S.card ≤ G

def differences (A : Finset F) (t : F) := (A ×ˢ A).filter (fun x => x.1 - x.2 = t)

theorem quartic_collision {G : ℕ} (hG : QuarticBound F G) (A : Finset F) (nz : 0 ∉ A)
    (t : F) (ht : t ≠ 0) :
    (differences A t).card * A.card^2 ≤ G * (A^5).card^2 := by
  let U := differences A t ×ˢ (A ×ˢ A)
  let coeff := fun x : (F×F)×(F×F) => (x.2.1^4*x.1.1, x.2.2^4*x.1.2)
  let roots := fun x : (F×F)×(F×F) => (x.2.1⁻¹, x.2.2⁻¹)
  let T := (A^5) ×ˢ (A^5)
  have un {x} (hx : x ∈ U) : (x.1.1 ∈ A ∧ x.1.2 ∈ A) ∧ x.1.1-x.1.2 = t ∧ x.2.1 ∈ A ∧ x.2.2 ∈ A := by
    simpa only [U,differences,mem_product,mem_filter,and_assoc] using hx
  have zne {x : F} (hx : x ∈ A) : x ≠ 0 := fun h => nz (h ▸ hx)
  have mem5 {x y : F} (hx : x ∈ A) (hy : y ∈ A) : x^4*y ∈ A^5 := by
    rw [show (5:ℕ)=4+1 by decide, pow_succ]
    exact mul_mem_mul (pow_mem_pow hx) hy
  have maps : Set.MapsTo coeff U T := fun x hx => by
    obtain ⟨⟨ha,hb⟩,_,hc,hd⟩ := un hx
    exact mem_product.mpr ⟨mem5 hc ha,mem5 hd hb⟩
  have fiber (k : F×F) : (U.filter (fun x => coeff x = k)).card ≤ G := by
    let S := U.filter (fun x => coeff x = k)
    by_cases empty : S = ∅
    · change S.card ≤ _; simp [empty]
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨hyU,hyk⟩ := mem_filter.mp hy
    obtain ⟨⟨hy1,hy2⟩,_,hy3,hy4⟩ := un hyU
    have ne1 : k.1 ≠ 0 := by rw [← hyk]; exact mul_ne_zero (pow_ne_zero _ (zne hy3)) (zne hy1)
    have ne2 : k.2 ≠ 0 := by rw [← hyk]; exact mul_ne_zero (pow_ne_zero _ (zne hy4)) (zne hy2)
    have inj : Set.InjOn roots S := by
      rintro ⟨⟨a,b⟩,u,v⟩ hx ⟨⟨a',b'⟩,u',v'⟩ hx' eq
      obtain ⟨rfl,rfl⟩ : u=u' ∧ v=v' := by simpa [roots] using eq
      obtain ⟨_,_,hu,hv⟩ := un (mem_filter.mp hx).1
      have eqk := (mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm
      have eq' : u^4*a = u^4*a' ∧ v^4*b = v^4*b' := by simpa [coeff] using eqk
      obtain ⟨rfl,rfl⟩ := And.intro (mul_left_cancel₀ (pow_ne_zero 4 (zne hu)) eq'.1)
        (mul_left_cancel₀ (pow_ne_zero 4 (zne hv)) eq'.2)
      rfl
    change S.card ≤ _
    rw [← card_image_of_injOn inj]
    apply hG k.1 k.2 t ne1 ne2 ht
    rintro _ hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have ⟨_,he,hu,hv⟩ := un (mem_filter.mp hx).1
    rw [← (mem_filter.mp hx).2]
    dsimp [coeff,roots]; field_simp [zne hu,zne hv]; linear_combination he
  have hb := sum_le_sum (s := T) fun k _ => fiber k
  rw [← card_eq_sum_card_fiberwise maps] at hb
  simpa [U,T,pow_two,mul_comm,mul_left_comm,mul_assoc] using hb

private theorem zero_difference (A : Finset F) : (differences A 0).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun x hx => (mem_product.mp (mem_filter.mp hx).1).1
  · rintro ⟨a,b⟩ hx ⟨c,d⟩ hy eq
    have h : a=b := sub_eq_zero.mp (mem_filter.mp hx).2
    have k : c=d := sub_eq_zero.mp (mem_filter.mp hy).2
    exact Prod.ext eq (h ▸ k ▸ eq)

theorem energy_bound {G : ℕ} (hG : QuarticBound F G) (A B : Finset F) (nz : 0 ∉ A) :
    A.card^2 * addEnergy A B ≤ A.card^3 * B.card + G*(A^5).card^2*B.card^2 := by
  let S := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun x : (F×F)×(F×F) => x.1.1+x.2.1 = x.1.2+x.2.2
  have maps : Set.MapsTo Prod.snd (S : Set ((F×F)×(F×F))) ((B ×ˢ B : Finset (F×F)) : Set (F×F)) := fun x hx => (mem_product.mp (mem_filter.mp hx).1).2
  have fibre (b : F×F) : (S.filter (fun x => x.2 = b)).card ≤ (differences A (b.2-b.1)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have hxS : x ∈ S := (mem_filter.mp hx).1
      have hxb : x.2 = b := (mem_filter.mp hx).2
      have hh := (mem_filter.mp hxS).1
      have eqn := (mem_filter.mp hxS).2
      apply mem_filter.mpr
      refine ⟨(mem_product.mp hh).1, ?_⟩
      rw [← hxb]; linear_combination eqn
    · exact fun _ hx _ hy eq => Prod.ext eq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have each (b : F×F) : A.card^2 * (S.filter (fun x => x.2 = b)).card ≤
      (if b.1 = b.2 then A.card^3 else 0) + G*(A^5).card^2 := by
    apply (Nat.mul_le_mul_left _ (fibre b)).trans
    split_ifs with h
    · rw [h,sub_self]; have := Nat.mul_le_mul_left (A.card^2) (zero_difference A); nlinarith
    · rw [zero_add,mul_comm]; exact quartic_collision hG A nz _ (sub_ne_zero.mpr (Ne.symm h))
  have hs := sum_le_sum (s := B ×ˢ B) fun b _ => each b
  rw [← mul_sum, ← card_eq_sum_card_fiberwise maps] at hs
  simpa [S,addEnergy,sum_add_distrib,sum_product,pow_two,mul_comm,mul_assoc,mul_left_comm] using hs

end SumProduct

namespace SumProduct
open Finset
open scoped Classical
variable {F : Type*} [Field F]

private def unitSet (A : Finset F) (h : 0 ∉ A) : Finset Fˣ :=
  A.attach.image fun (a : ↥A) => Units.mk0 (a : F) (fun hz => h (by simpa only [← hz] using a.property))

private theorem unitSet_image (A : Finset F) (h : 0 ∉ A) :
    (unitSet A h).image (Units.coeHom F) = A := by
  ext x; simp [unitSet]

theorem fifth_product (A C : Finset F) (a0 : 0 ∉ A) (c0 : 0 ∉ C) (hc : C.Nonempty) :
    ((A^5).card : ℝ) ≤ (((A*C).card : ℝ)/C.card)^5*C.card := by
  let a := unitSet A a0
  let c := unitSet C c0
  have uc : c.Nonempty := by
    have := hc; rw [← unitSet_image C c0] at this
    exact image_nonempty.mp this
  have H := pluennecke_ruzsa_inequality_pow_mul uc a 5
  have cv (t : Finset Fˣ) : (t.image (Units.coeHom F)).card = t.card :=
    card_image_of_injective _ Units.val_injective
  rw [← cv (a^5), ← cv (c*a), ← cv c, image_pow, image_mul,
    unitSet_image A a0, unitSet_image C c0, mul_comm C A] at H
  have tr : ((↑((A^5).card) : ℚ≥0) : ℝ) ≤ (((((A*C).card : ℚ≥0)/C.card)^5*C.card : ℚ≥0) : ℝ) := by exact_mod_cast H
  simpa using tr

def loss (A B C : Finset F) : ℝ :=
  min ((A.card : ℝ)*B.card/(A+B).card) ((A.card : ℝ)*C.card/(A*C).card)

def lossConstant (G : ℕ) : ℝ := max 2 ((32*(G:ℝ))^(1/11 : ℝ))

private theorem exponent_bound (a b c p E T N G : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 ≤ p) (ht : 2 ≤ T)
    (hN : 1 ≤ N) (haN : a ≤ N) (hbN : b ≤ N) (hcN : c ≤ N) (hG : 0 ≤ G)
    (cs : a*b*T ≤ E) (energy : a^2*E ≤ a^3*b + G*p^2*b^2)
    (productBound : p*T^5 ≤ a^5*c) :
    T^11 ≤ 32*G*N^10 := by
  have tpos : 0 ≤ T := by linarith
  have pow0 := pow_nonneg tpos 10
  have step : (a^3*b)*(T-1) ≤ G*p^2*b^2 := by
    nlinarith only [energy, mul_le_mul_of_nonneg_left cs (sq_nonneg a)]
  have prodSq := pow_le_pow_left₀ (mul_nonneg hp (pow_nonneg tpos 5)) productBound 2
  have main : (a^3*b) * (T^10*(T-1)) ≤ (a^3*b)*(G*a^7*b*c^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right step pow0,
      mul_le_mul_of_nonneg_left prodSq (mul_nonneg hG (sq_nonneg b))]
  have low := (mul_le_mul_iff_right₀ (mul_pos (pow_pos ha 3) hb)).mp main
  have N0 : 0 ≤ N := by linarith
  have size : G*a^7*b*c^2 ≤ G*N^7*N*N^2 := by gcongr
  have nbound : 0 ≤ G*N^10 := mul_nonneg hG (pow_nonneg N0 _)
  nlinarith only [low, size, mul_le_mul_of_nonneg_left ht pow0, nbound]

theorem asymmetric (A B C : Finset F) (G N : ℕ) (quartics : QuarticBound F G)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (a0 : 0 ∉ A) (c0 : 0 ∉ C)
    (haN : A.card ≤ N) (hbN : B.card ≤ N) (hcN : C.card ≤ N) :
    loss A B C ≤ lossConstant G * (N : ℝ)^(10/11 : ℝ) := by
  have hA : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hB : (0:ℝ) < B.card := by exact_mod_cast hb.card_pos
  have hC : (0:ℝ) < C.card := by exact_mod_cast hc.card_pos
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := ha.card_pos; omega)
  have hsum : (0:ℝ) < (A+B).card := by exact_mod_cast (ha.add hb).card_pos
  have hprod : (0:ℝ) < (A*C).card := by exact_mod_cast (ha.mul hc).card_pos
  have t₁ : loss A B C * (A+B).card ≤ (A.card : ℝ)*B.card := (le_div_iff₀ hsum).mp (min_le_left _ _)
  have t₂ : loss A B C * (A*C).card ≤ (A.card : ℝ)*C.card := (le_div_iff₀ hprod).mp (min_le_right _ _)
  change loss A B C * (A+B).card ≤ (A.card : ℝ)*B.card at t₁
  change loss A B C * (A*C).card ≤ (A.card : ℝ)*C.card at t₂
  have tpos : 0 ≤ loss A B C := by unfold loss; positivity
  have one : 1 ≤ (N:ℝ)^(10/11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  by_cases large : 2 ≤ loss A B C
  · have e : ((A.card:ℝ)^2*B.card^2) ≤ (A+B).card*(addEnergy A B : ℝ) := by
      exact_mod_cast le_card_add_mul_addEnergy A B
    have cs : (A.card:ℝ)*B.card*loss A B C ≤ addEnergy A B := by
      apply (mul_le_mul_iff_left₀ hsum).mp
      nlinarith only [e,mul_le_mul_of_nonneg_left t₁ (mul_nonneg hA.le hB.le)]
    have en : (A.card:ℝ)^2*addEnergy A B ≤ A.card^3*B.card+(G:ℝ)*(A^5).card^2*B.card^2 := by
      exact_mod_cast energy_bound quartics A B a0
    have fp := fifth_product A C a0 c0 hc
    have rb : ((A*C).card : ℝ)/C.card*loss A B C ≤ A.card := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hC]; linarith
    have p5 := pow_le_pow_left₀ (mul_nonneg (by positivity) tpos) rb 5
    have pp : ((A^5).card:ℝ)*(loss A B C)^5 ≤ A.card^5*C.card := by
      rw [mul_pow] at p5
      nlinarith only [mul_le_mul_of_nonneg_right fp (pow_nonneg tpos 5),
        mul_le_mul_of_nonneg_right p5 hC.le]
    have h := exponent_bound _ _ _ _ _ _ _ _ hA hB hC (by positivity) large hN
      (by exact_mod_cast haN) (by exact_mod_cast hbN) (by exact_mod_cast hcN) (by positivity) cs en pp
    have root := Real.rpow_le_rpow (pow_nonneg tpos 11) h (by norm_num : 0 ≤ (1/11:ℝ))
    rw [← Real.rpow_natCast_mul tpos, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ N)] at root
    norm_num at root
    exact root.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact (le_of_not_ge large).trans ((le_max_left _ _ : (2:ℝ) ≤ lossConstant G).trans
      (le_mul_of_one_le_right (by positivity) one))

theorem balanced (A : Finset F) (G : ℕ) (quartics : QuarticBound F G)
    (ha : A.Nonempty) (a0 : 0 ∉ A) :
    (lossConstant G)⁻¹*(A.card : ℝ)^(12/11 : ℝ) ≤ max ((A+A).card : ℝ) ((A*A).card : ℝ) := by
  have h := asymmetric A A A G A.card quartics ha ha ha a0 a0 le_rfl le_rfl le_rfl
  have hA : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hs : (0:ℝ) < (A+A).card := by exact_mod_cast (ha.add ha).card_pos
  have hp : (0:ℝ) < (A*A).card := by exact_mod_cast (ha.mul ha).card_pos
  have hK : 0 < lossConstant G := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht : 0 < (A.card : ℝ)^(10/11 : ℝ) := Real.rpow_pos_of_pos hA _
  have sq : (A.card : ℝ)^(12/11 : ℝ)*(A.card:ℝ)^(10/11 : ℝ) = (A.card:ℝ)^2 := by
    rw [← Real.rpow_add hA]; norm_num
  rw [inv_mul_eq_div,div_le_iff₀ hK]
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [sq]
  unfold loss at h
  rcases le_total ((A+A).card : ℝ) ((A*A).card : ℝ) with H | H
  · rw [max_eq_right H]
    have := (div_le_iff₀ hp).mp ((le_min (div_le_div_of_nonneg_left (by positivity) hs H) le_rfl).trans h)
    nlinarith only [this]
  · rw [max_eq_left H]
    have := (div_le_iff₀ hs).mp ((le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hp H)).trans h)
    nlinarith only [this]

/-- Algebraic-geometric realization required to apply the archive's literal genus.
Each affine solution maps injectively into the F-rational points of the indicated curve. -/
def QuarticModels (F : Type) [Field F] : Prop :=
  ∀ α β t : F, α ≠ 0 → β ≠ 0 → t ≠ 0 →
    ∃ C : UniformMordellCount.Arithmetic.SmoothCurve F, C.genus = 3 ∧
      Nonempty ({z : F×F // α*z.1^4-β*z.2^4=t} ↪ C.Point)

theorem quartic_bound_of_uniform (F : Type) [Field F] [NumberField F]
    (um : UniformMordellCount.Statement) (models : QuarticModels F) :
    QuarticBound F (UniformMordellCount.Arithmetic.CurveBounds.degreeBound (3+Module.finrank ℚ F)) := by
  intro α β t ha hb ht S hS
  obtain ⟨C,gen,⟨emb⟩⟩ := models α β t ha hb ht
  have H := um F C (by omega)
  let i : S ↪ C.Point := (⟨fun z => ⟨z.val,hS z.val z.2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : {z : F×F // α*z.1^4-β*z.2^4=t} => z.val) h)⟩ :
    S ↪ {z : F×F // α*z.1^4-β*z.2^4=t}).trans emb
  have bound := (ENat.card_le_card_of_injective i.injective).trans H
  simpa only [gen,ENat.card_eq_coe_fintype_card,Fintype.card_coe,Nat.cast_le] using bound

end SumProduct

namespace SumProduct
open Finset
open scoped Classical
open UniformMordellCount.Arithmetic
open ErdosSzemeredi.Corollaries.SumProduct

def genusThreeBound (d : ℕ) : ℕ :=
  max 1 ((Icc 1 d).sup fun r => CurveBounds.degreeBound (3+r))

theorem degree_quartic_bound {F : Type} [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F ≤ d) (um : UniformMordellCount.Statement)
    (models : QuarticModels F) : QuarticBound F (genusThreeBound d) := by
  intro a b t ha hb ht S h
  apply (quartic_bound_of_uniform F um models a b t ha hb ht S h).trans
  exact (le_sup (f := fun r => CurveBounds.degreeBound (3+r))
    (mem_Icc.mpr ⟨Module.finrank_pos, hd⟩)).trans (le_max_right _ _)

theorem twofold_sets {F : Type} [Field F] (A : Finset F) :
    sums 2 A = A+A ∧ prods 2 A = A*A := by
  constructor
  · ext z
    constructor
    · rintro hz; obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      rw [Fin.sum_univ_two]
      exact add_mem_add (Fintype.mem_piFinset.mp hf 0) (Fintype.mem_piFinset.mp hf 1)
    · rintro hz; obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      apply mem_image.mpr
      exact ⟨![a,b],Fintype.mem_piFinset.mpr (by intro i; fin_cases i <;> assumption),by simp [Fin.sum_univ_two]⟩
  · ext z
    constructor
    · rintro hz; obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      rw [Fin.prod_univ_two]
      exact mul_mem_mul (Fintype.mem_piFinset.mp hf 0) (Fintype.mem_piFinset.mp hf 1)
    · rintro hz; obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
      apply mem_image.mpr
      exact ⟨![a,b],Fintype.mem_piFinset.mpr (by intro i; fin_cases i <;> assumption),by simp [Fin.prod_univ_two]⟩

theorem uniform_three_sets {F : Type} [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F ≤ d) (um : UniformMordellCount.Statement) (models : QuarticModels F)
    (A B C : Finset F) (N : ℕ) (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (a0 : 0 ∉ A) (c0 : 0 ∉ C) (aN : A.card ≤ N) (bN : B.card ≤ N) (cN : C.card ≤ N) :
    min ((A.card : ℝ)*B.card/(A+B).card) ((A.card : ℝ)*C.card/(A*C).card) ≤
      lossConstant (genusThreeBound d)*(N:ℝ)^(10/11 : ℝ) :=
  asymmetric A B C _ N (degree_quartic_bound d hd um models) ha hb hc a0 c0 aN bN cN

theorem uniform_twofold_archive {F : Type} [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F ≤ d) (um : UniformMordellCount.Statement)
    (models : QuarticModels F) (A : Finset F) (ha : A.Nonempty) (a0 : 0 ∉ A) :
    (lossConstant (genusThreeBound d))⁻¹*(A.card : ℝ)^(12/11 : ℝ) ≤
      max ((sums 2 A).card : ℝ) ((prods 2 A).card : ℝ) := by
  rw [(twofold_sets A).1,(twofold_sets A).2]
  exact balanced A _ (degree_quartic_bound d hd um models) ha a0
end SumProduct

namespace SumProduct
open Finset
open scoped Classical
variable {F : Type*} [Field F]

/-- Smoothness test for the homogeneous quartic over any characteristic-zero
extension. A simultaneous zero of the three partials has all coordinates zero. -/
theorem quartic_gradient [CharZero F] (α β t x y z : F) (hα : α ≠ 0) (hβ : β ≠ 0) (ht : t ≠ 0) :
    4*α*x^3 = 0 ∧ -(4*β*y^3) = 0 ∧ -(4*t*z^3) = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  simp [hα,hβ,ht]

/-- Strict alternative on the asymmetric domain of the archive, with its weaker
loss exponent and an explicit factor of two. -/
theorem strict_alternative (A B C : Finset F) (G N : ℕ) (quartics : QuarticBound F G)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (a0 : 0 ∉ A) (c0 : 0 ∉ C)
    (aN : A.card ≤ N) (bN : B.card ≤ N) (cN : C.card ≤ N) :
    (A.card : ℝ)*B.card / (2*lossConstant G*(N:ℝ)^(10/11:ℝ)) < (A+B).card ∨
    (A.card : ℝ)*C.card / (2*lossConstant G*(N:ℝ)^(10/11:ℝ)) < (A*C).card := by
  have h := asymmetric A B C G N quartics ha hb hc a0 c0 aN bN cN
  have hp : 0 < N := ha.card_pos.trans_le aN
  have hk : (0:ℝ) < lossConstant G := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have H : 0 < lossConstant G*(N:ℝ)^(10/11:ℝ) := by positivity
  have two : lossConstant G*(N:ℝ)^(10/11:ℝ) < 2*lossConstant G*(N:ℝ)^(10/11:ℝ) := by linarith
  have bound := h.trans_lt two
  have pos := H.trans two
  rw [loss, min_lt_iff] at bound
  rcases bound with hsum | hprod
  · left; apply (div_lt_iff₀ pos).mpr
    have hs : (0:ℝ)<(A+B).card := by exact_mod_cast (ha.add hb).card_pos
    linarith only [(div_lt_iff₀ hs).mp hsum]
  · right; apply (div_lt_iff₀ pos).mpr
    have hm : (0:ℝ)<(A*C).card := by exact_mod_cast (ha.mul hc).card_pos
    linarith only [(div_lt_iff₀ hm).mp hprod]
end SumProduct

namespace SumProduct
open Matrix
open scoped Classical
variable {F : Type*} [Field F]

/-- Projective points on the homogeneous diagonal quartic. The formula
uses an arbitrary nonzero representative, and is invariant under rescaling. -/
def ProjectiveQuartic (α β t : F) := {p : Projectivization F (Fin 3 → F) //
  ∃ v : Fin 3 → F, ∃ h : v ≠ 0, Projectivization.mk F v h = p ∧ α*v 0^4-β*v 1^4=t*v 2^4}

def affineQuarticChart (α β t : F) :
    {z : F×F // α*z.1^4-β*z.2^4=t} ↪ ProjectiveQuartic α β t := by
  let v := fun z : F×F => (![z.1,z.2,1] : Fin 3 → F)
  have nv (z : F×F) : v z ≠ 0 := fun h => one_ne_zero (congrFun h 2)
  refine ⟨fun z => ⟨Projectivization.mk F (v z.val) (nv _),
    ⟨v z.val,nv _,rfl,by simpa [v] using z.property⟩⟩,?_⟩
  intro z w eq
  have h := congrArg Subtype.val eq
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' F (v z.val) (v w.val) (nv _) (nv _)).mp h
  have one : c = 1 := by simpa [v] using congrFun hc 2
  rw [one,one_smul] at hc
  exact Subtype.ext (Prod.ext (congrFun hc.symm 0) (congrFun hc.symm 1))

/-- The projective genus-three point count alone is sufficient. The bridge
to the archive's smooth scheme is confined to obtaining this input. -/
theorem quartic_bound_of_projective (G : ℕ)
    (points : ∀ α β t : F, α ≠ 0 → β ≠ 0 → t ≠ 0 → ENat.card (ProjectiveQuartic α β t) ≤ G) :
    QuarticBound F G := by
  intro α β t ha hb ht S h
  let j : S ↪ {z : F×F // α*z.1^4-β*z.2^4=t} :=
    ⟨fun z => ⟨z.val,h z.val z.property⟩,fun _ _ eq => Subtype.ext (congrArg (fun z : {z : F×F // α*z.1^4-β*z.2^4=t} => z.val) eq)⟩
  have bound := (ENat.card_le_card_of_injective (j.trans (affineQuarticChart α β t)).injective).trans (points _ _ _ ha hb ht)
  simpa only [ENat.card_eq_coe_fintype_card,Fintype.card_coe,Nat.cast_le] using bound

/-- In the twofold printed operations, the same exponents apply directly to
every projective point-count bound on the homogeneous quartics. -/
theorem projective_sum_product {F : Type} [Field F] (G : ℕ)
    (points : ∀ α β t : F, α ≠ 0 → β ≠ 0 → t ≠ 0 → ENat.card (ProjectiveQuartic α β t) ≤ G)
    (A : Finset F) (ha : A.Nonempty) (a0 : 0 ∉ A) :
    (lossConstant G)⁻¹*(A.card:ℝ)^(12/11:ℝ) ≤
      max ((ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card:ℝ)
        ((ErdosSzemeredi.Corollaries.SumProduct.prods 2 A).card:ℝ) := by
  rw [(twofold_sets A).1,(twofold_sets A).2]
  exact balanced A _ (quartic_bound_of_projective G points) ha a0
end SumProduct

namespace SumProduct
open Finset
open ErdosSzemeredi.Corollaries.SumProduct
open scoped Classical Pointwise
variable {F : Type} [Field F]

/-- Padding by a fixed nonzero element injects the twofold sum and product
sets into each higher arity, even when the original set also contains zero. -/
theorem pad_sets (A : Finset F) (a : F) (ha : a ∈ A) (nz : a ≠ 0) (h : ℕ) :
    (sums 2 A).card ≤ (sums (2+h) A).card ∧ (prods 2 A).card ≤ (prods (2+h) A).card := by
  let pad (f : Fin 2 → F) := Fin.append f (fun _ : Fin h => a)
  have ok (f : Fin 2 → F) (hf : f ∈ Fintype.piFinset fun _ => A) :
      pad f ∈ Fintype.piFinset (fun _ : Fin (2+h) => A) := by
    apply Fintype.mem_piFinset.mpr
    intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [pad] using Fintype.mem_piFinset.mp hf j
    · simpa [pad] using ha
  constructor
  · apply card_le_card_of_injOn (fun x => x+h • a)
    · rintro _ hx; obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨pad f,ok f hf,by simp [pad, Fin.sum_univ_add]⟩
    · exact (add_left_injective _).injOn
  · apply card_le_card_of_injOn (fun x => x*a^h)
    · rintro _ hx; obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨pad f,ok f hf,by simp [pad,Fin.prod_univ_add]⟩
    · exact (mul_left_injective₀ (pow_ne_zero _ nz)).injOn

theorem manyfold_growth (A : Finset F) (G : ℕ) (quartics : QuarticBound F G) (h : ℕ)
    (hA : 2 ≤ A.card) :
    (lossConstant G)⁻¹*((A.card:ℝ)/2)^(12/11:ℝ) ≤
      max ((sums (2+h) A).card : ℝ) ((prods (2+h) A).card : ℝ) := by
  let X := A.erase 0
  have sub : X ⊆ A := erase_subset ..
  have n : A.card ≤ X.card+1 := by
    by_cases h0 : 0 ∈ A
    · exact (card_erase_add_one h0).symm.le
    · simp [X,erase_eq_of_notMem h0]
  have size : (A.card : ℝ)/2 ≤ X.card := by
    have k : A.card ≤ X.card*2 := by omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast k)
  obtain ⟨a,ha⟩ : X.Nonempty := by
    apply card_pos.mp
    omega
  have bound := balanced X G quartics ⟨a,ha⟩ (by simp [X])
  have countS : (X+X).card ≤ (A+A).card := card_le_card (add_subset_add sub sub)
  have countP : (X*X).card ≤ (A*A).card := card_le_card (mul_subset_mul sub sub)
  obtain ⟨ps,pp⟩ := pad_sets A a (sub ha) (mem_erase.mp ha).1 h
  rw [(twofold_sets A).1] at ps; rw [(twofold_sets A).2] at pp
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) size (by norm_num : 0 ≤ (12/11 : ℝ)))
    (inv_nonneg.mpr ((le_max_left 2 _).trans' (by norm_num)))).trans
  exact bound.trans (max_le_max (by exact_mod_cast countS.trans ps) (by exact_mod_cast countP.trans pp))
end SumProduct

namespace SumProduct
open Matrix MvPolynomial CategoryTheory AlgebraicGeometry
open scoped Classical
variable {F : Type} [Field F]

def quarticIdeal (α β t : F) : Ideal (MvPolynomial (Fin 2) F) :=
  Ideal.span {C α*X 0^4-C β*X 1^4-C t}

abbrev AffineRing (α β t : F) := MvPolynomial (Fin 2) F ⧸ quarticIdeal α β t

/-- Evaluation in the affine quartic coordinate algebra, including both recovered coordinates. -/
def affineEvaluation (α β t : F) :
    {z : F×F // α*z.1^4-β*z.2^4=t} ↪ (AffineRing α β t →ₐ[F] F) := by
  let ev (z : {z : F×F // α*z.1^4-β*z.2^4=t}) : MvPolynomial (Fin 2) F →ₐ[F] F := aeval (![z.val.1,z.val.2] : Fin 2 → F)
  have ker (z) : quarticIdeal α β t ≤ RingHom.ker (ev z).toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change ev z _ = 0
    simp [ev,z.property]
  let lift (z) := Ideal.Quotient.liftₐ (quarticIdeal α β t) (ev z) (ker z)
  refine ⟨lift,?_⟩
  intro z u eq
  have atX (k : Fin 2) := DFunLike.congr_fun eq (Ideal.Quotient.mk (quarticIdeal α β t) (X k))
  have e0 : ev z (X 0) = ev u (X 0) := atX 0
  have e1 : ev z (X 1) = ev u (X 1) := atX 1
  apply Subtype.ext; exact Prod.ext (by simpa [ev] using e0) (by simpa [ev] using e1)

/-- An affine chart of the completion supplies genuine scheme points over F. -/
def pointsOfAffineChart (α β t : F) (D : UniformMordellCount.Arithmetic.SmoothCurve F)
    (j : Spec (.of (AffineRing α β t)) ⟶ D.X) [Mono j]
    (overF : j ≫ D.hom = Spec.map (CommRingCat.ofHom (algebraMap F (AffineRing α β t)))) :
    {z : F×F // α*z.1^4-β*z.2^4=t} ↪ D.Point := by
  let Q := AffineRing α β t
  let h := affineEvaluation α β t
  let morph (a : Q →ₐ[F] F) := Spec.map (CommRingCat.ofHom a.toRingHom)
  refine ⟨fun z => ⟨morph (h z) ≫ j,?_⟩,?_⟩
  · rw [Category.assoc,overF]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have he : (h z).toRingHom.comp (algebraMap F Q) = RingHom.id F := (h z).comp_algebraMap
    rw [he]; exact Spec.map_id _
  · intro u v eq
    have t := congrArg Subtype.val eq
    change morph (h u) ≫ j = morph (h v) ≫ j at t
    have e := Spec.map_injective ((cancel_mono j).mp t)
    apply h.injective
    exact AlgHom.ext fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) a

theorem quartic_adjoint_dimension :
    Module.finrank F (MvPolynomial.homogeneousSubmodule (Fin 3) F 1) = 3 := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,finrank_span_eq_card (MvPolynomial.linearIndependent_X (Fin 3) F)]
  rfl

/-- The two geometric inputs are a smooth compactification with its affine chart
and plane adjunction in the archive's stalk-intersection definition of forms. -/
def QuarticCharts (F : Type) [Field F] : Prop :=
  ∀ α β t : F, α ≠ 0 → β ≠ 0 → t ≠ 0 →
    ∃ D : UniformMordellCount.Arithmetic.SmoothCurve F,
      (∃ j : Spec (.of (AffineRing α β t)) ⟶ D.X, Mono j ∧
        j ≫ D.hom = Spec.map (CommRingCat.ofHom (algebraMap F (AffineRing α β t)))) ∧
      Nonempty (D.forms ≃ₗ[F] MvPolynomial.homogeneousSubmodule (Fin 3) F 1)

theorem models_of_charts (charts : QuarticCharts F) : QuarticModels F := by
  intro α β t ha hb ht
  obtain ⟨D,⟨j,mono,overF⟩,⟨adj⟩⟩ := charts α β t ha hb ht
  let _ : Mono j := mono
  exact ⟨D,adj.finrank_eq.trans quartic_adjoint_dimension,⟨pointsOfAffineChart _ _ _ D j overF⟩⟩

theorem uniform_from_quartic_charts [NumberField F] (d : ℕ) (hd : Module.finrank ℚ F ≤ d)
    (um : UniformMordellCount.Statement) (charts : QuarticCharts F) :
    QuarticBound F (genusThreeBound d) := degree_quartic_bound d hd um (models_of_charts charts)
end SumProduct

end Wave19.M96
