import Mathlib
import FourTermEquation
import ZilberPinkConjecture
import ZilberPinkHeights
import HeightConjecture
import AbcInequalityFields

set_option autoImplicit false
set_option maxHeartbeats 1600000

/- W6-06. Offline source: compilation and warning status are unverified.
   The geometric arguments are in the companion report. The spectral lemmas
   below formalize their scalar obstruction, with all premises explicit.
   No archived lowercase `statement` theorem is used. -/

noncomputable section
namespace Wave6_Septic_ZilberPink_HeightDim1

namespace ArchiveSpecializations

open Matrix NumberField

theorem offLines_at_seven
    (h : FourTermEquation.Arithmetic.PlaneOctic.OffLines)
    (F : Type) [Field F] [NumberField F] (c x : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : ∑ i, c i * x i ^ 7 = 0)
    (hp : ∀ i j, i ≠ j → c i * x i ^ 7 + c j * x j ^ 7 ≠ 0) :
    FourTermEquation.Arithmetic.PlaneOctic.HeightLe 29 7 c x := by
  exact h F 7 (by decide) (by decide) c x hc heq hp

theorem heights_self_optimal {n : ℕ}
    (L : ZilberPinkHeights.PureShimura.LieLattice n)
    (J : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (V : Set (Fin n → ℝ))
    (hV : ZilberPinkHeights.PureShimura.Subvariety L J Γ V) :
    ZilberPinkHeights.PureShimura.Optimal L J Γ V V := by
  refine ⟨hV, Set.Subset.rfl, ?_⟩
  intro W _ hVW hWV
  exact (hVW.2 hWV).elim

end ArchiveSpecializations

namespace SepticAudit

-- Arithmetic consequences of the stated Wronskian balance, not its geometric derivation.
theorem rational_degree (d e s R : ℕ)
    (h : ((7 : ℤ) - 8) * (d : ℤ) = -6 - 2 * (e : ℤ) - (s : ℤ) - (R : ℤ)) :
    d = 6 + 2 * e + s + R := by omega

theorem sextic_zero_excess (e s R : ℕ)
    (h : ((7 : ℤ) - 8) * 6 = -6 - 2 * (e : ℤ) - (s : ℤ) - (R : ℤ)) :
    e = 0 ∧ s = 0 ∧ R = 0 := by omega

theorem elliptic_degree (d e s R : ℕ)
    (h : ((7 : ℤ) - 8) * (d : ℤ) = 6 - 6 - 2 * (e : ℤ) - (s : ℤ) - (R : ℤ)) :
    d = 2 * e + s + R := by omega

theorem quartic_partitions (e s R : ℕ) (h : 4 = 2 * e + s + R) :
    (e = 0 ∧ s = 0 ∧ R = 4) ∨ (e = 0 ∧ s = 1 ∧ R = 3) ∨
    (e = 0 ∧ s = 2 ∧ R = 2) ∨ (e = 0 ∧ s = 3 ∧ R = 1) ∨
    (e = 0 ∧ s = 4 ∧ R = 0) ∨ (e = 1 ∧ s = 0 ∧ R = 2) ∨
    (e = 1 ∧ s = 1 ∧ R = 1) ∨ (e = 1 ∧ s = 2 ∧ R = 0) ∨
    (e = 2 ∧ s = 0 ∧ R = 0) := by omega

theorem quartic_partitions_no_axis (e s R : ℕ)
    (h : 4 = 2 * e + s + R) (hs : s = 0) :
    (e = 0 ∧ R = 4) ∨ (e = 1 ∧ R = 2) ∨ (e = 2 ∧ R = 0) := by omega

example : 4 = 2 * (1 : ℕ) + 0 + 2 := by norm_num
example : ¬ (4 = 2 * (2 : ℕ) + 1 + 0) := by norm_num

open Polynomial

def pairW (f g : Polynomial ℚ) : Polynomial ℚ :=
  f * derivative g - g * derivative f

def wronskian3 (f g h : Polynomial ℚ) : Polynomial ℚ :=
  f * derivative g * derivative (derivative h) +
  g * derivative h * derivative (derivative f) +
  h * derivative f * derivative (derivative g) -
  h * derivative g * derivative (derivative f) -
  g * derivative f * derivative (derivative h) -
  f * derivative h * derivative (derivative g)

def reducedW (f g h : Polynomial ℚ) : Polynomial ℚ :=
  f * g * h * wronskian3 f g h + 6 * pairW f g * pairW f h * pairW g h

theorem seventh_power_wronskian (f g h : Polynomial ℚ) :
    wronskian3 (f ^ 7) (g ^ 7) (h ^ 7) =
      49 * (f * g * h) ^ 5 * reducedW f g h := by
  simp [wronskian3, reducedW, pairW, Polynomial.derivative_pow,
    Polynomial.derivative_mul, map_ofNat]
  ring

theorem reduced_example :
    reducedW 1 (X : Polynomial ℚ) (X ^ 2) = 14 * X ^ 3 := by
  simp [reducedW, wronskian3, pairW, Polynomial.derivative_pow, map_ofNat]
  ring

theorem ordinary_example :
    wronskian3 1 (X : Polynomial ℚ) (X ^ 2) = 2 := by
  simp [wronskian3, Polynomial.derivative_pow, map_ofNat]

theorem reduced_positive_witness :
    Polynomial.eval (1 : ℚ) (reducedW 1 X (X ^ 2)) = 14 := by
  rw [reduced_example]
  norm_num

theorem ordinary_comparison_witness :
    Polynomial.eval (1 : ℚ) (wronskian3 1 X (X ^ 2)) = 2 := by
  rw [ordinary_example]
  norm_num

theorem reduced_zero_witness : reducedW 1 1 1 = 0 := by
  simp [reducedW, wronskian3, pairW]

theorem reduced_not_ordinary :
    Polynomial.eval (1 : ℚ) (reducedW 1 X (X ^ 2)) ≠
      Polynomial.eval (1 : ℚ) (wronskian3 1 X (X ^ 2)) := by
  rw [reduced_positive_witness, ordinary_comparison_witness]
  norm_num

-- The following scalar certificate does not formalize Hodge theory or geometry.
-- The parameter p is arithmetic genus; replacing it with geometric genus is invalid.
theorem spectral_scalar_identity (d p T A B : ℝ)
    (hn : A + B = 21 * d + 2 * T - 3 * d ^ 2)
    (ha : d ^ 2 / 7 - A / 7 - B / 14 = 2 * p - 2 - 3 * d) :
    B = 4 * T - 8 * d ^ 2 + 28 * p - 28 := by nlinarith

theorem quartic_spectral_obstruction (T A B : ℝ) (hB : 0 ≤ B)
    (hn : A + B = 84 + 2 * T - 48)
    (ha : (16 : ℝ) / 7 - A / 7 - B / 14 = -12)
    (ht : T ≤ 24) : False := by nlinarith

theorem smooth_sextic_spectral_obstruction (T A B : ℝ) (hB : 0 ≤ B)
    (hn : A + B = 126 + 2 * T - 108)
    (ha : (36 : ℝ) / 7 - A / 7 - B / 14 = -20)
    (ht : T ≤ 75) : False := by nlinarith

theorem quartic_spectral_positive_witness :
    ∃ A B T : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      A + B = 84 + 2 * T - 48 ∧
      (16 : ℝ) / 7 - A / 7 - B / 14 = -12 ∧ T = 32 := by
  refine ⟨100, 0, 32, ?_⟩
  norm_num

theorem singular_sextic_numeric_witness :
    ∃ A B T : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      A + B = 126 + 2 * T - 108 ∧
      (36 : ℝ) / 7 - A / 7 - B / 14 = -18 ∧ T ≤ 75 := by
  refine ⟨162, 0, 72, ?_⟩
  norm_num

theorem sextic_arithmetic_genus_positive (p : ℕ) (T A B : ℝ) (hB : 0 ≤ B)
    (hn : A + B = 126 + 2 * T - 108)
    (ha : (36 : ℝ) / 7 - A / 7 - B / 14 = 2 * (p : ℝ) - 20)
    (ht : T ≤ 75) : 1 ≤ p := by
  have hp : (0 : ℝ) < (p : ℝ) := by nlinarith
  have hp' : 0 < p := by exact_mod_cast hp
  omega


end SepticAudit

namespace ZilberAudit

open Matrix ZilberPinkConjecture

theorem pure_closed_subset_domain {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (W : Set (Fin n → ℝ)) (hW : PureShimura.Closed L J₀ Γ W) :
    W ⊆ PureShimura.hermitianDomain L J₀ := by
  rcases hW with ⟨T, _, rfl⟩
  intro J hJ
  exact hJ.1

theorem pure_special_nonempty {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (S : Set (Fin n → ℝ)) (hS : PureShimura.Special L J₀ Γ S) :
    S.Nonempty := by
  rcases hS with ⟨U, _, ⟨J, hJ⟩, rfl⟩
  exact ⟨PureShimura.arithmeticAction (1 : GL (Fin n) ℤ) J,
    1, Γ.one_mem, J, hJ, rfl⟩

theorem pure_empty_not_special {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    ¬ PureShimura.Special L J₀ Γ ∅ := by
  intro h
  rcases pure_special_nonempty L J₀ Γ ∅ h with ⟨J, hJ⟩
  exact hJ

theorem pure_least_hull_unique {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (W S T : Set (Fin n → ℝ))
    (hS : IsLeast {U | PureShimura.Special L J₀ Γ U ∧ W ⊆ U} S)
    (hT : IsLeast {U | PureShimura.Special L J₀ Γ U ∧ W ⊆ U} T) : S = T := by
  exact le_antisymm (hS.2 hT.1) (hT.2 hS.1)

theorem pure_least_of_intersection_descent {n : ℕ}
    (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (W S : Set (Fin n → ℝ))
    (hS : PureShimura.Special L J₀ Γ S) (hWS : W ⊆ S)
    (hmin : ∀ T, PureShimura.Special L J₀ Γ T → W ⊆ T →
      PureShimura.krullDimension L J₀ Γ S ≤ PureShimura.krullDimension L J₀ Γ T)
    (hinter : ∀ T, PureShimura.Special L J₀ Γ T → W ⊆ T →
      ∃ U, PureShimura.Special L J₀ Γ U ∧ W ⊆ U ∧ U ⊆ S ∩ T)
    (hstrict : ∀ U, PureShimura.Special L J₀ Γ U → U ⊂ S →
      PureShimura.krullDimension L J₀ Γ U < PureShimura.krullDimension L J₀ Γ S) :
    IsLeast {T | PureShimura.Special L J₀ Γ T ∧ W ⊆ T} S := by
  refine ⟨⟨hS, hWS⟩, ?_⟩
  intro T hT
  rcases hinter T hT.1 hT.2 with ⟨U, hU, hWU, hUinter⟩
  have hUS : U ⊆ S := fun _ h => (hUinter h).1
  have hUT : U ⊆ T := fun _ h => (hUinter h).2
  by_cases hSU : S ⊆ U
  · exact Set.Subset.trans hSU hUT
  · exact (not_lt_of_ge (hmin U hU hWU) (hstrict U hU ⟨hUS, hSU⟩)).elim

theorem self_optimal {A : Type} (X : Set A) (F : Set (A → ℂ))
    (SpecialSet : Set A → Prop) (V : Set A)
    (hV : OptimalSubvarieties.Subvariety X F V) :
    OptimalSubvarieties.Optimal X F SpecialSet V V := by
  refine ⟨hV, Set.Subset.rfl, ?_⟩
  intro W _ hVW hWV
  exact (hVW.2 hWV).elim

theorem fin2_singleton_closed (p : Fin 2) :
    OptimalSubvarieties.Closed (Set.univ : Set (Fin 2)) Set.univ {p} := by
  classical
  refine ⟨{fun q : Fin 2 => if q = p then (0 : ℂ) else 1},
    Set.subset_univ _, ?_⟩
  ext q
  by_cases h : q = p <;> simp [h]

theorem fin2_singleton_subvariety (p : Fin 2) :
    OptimalSubvarieties.Subvariety (Set.univ : Set (Fin 2)) Set.univ {p} := by
  refine ⟨fin2_singleton_closed p, Set.singleton_nonempty p, ?_⟩
  intro Y Z _ _ h
  have hp : p ∈ Y ∪ Z := h (by simp)
  rcases hp with hY | hZ
  · exact Or.inl (by simpa only [Set.singleton_subset_iff] using hY)
  · exact Or.inr (by simpa only [Set.singleton_subset_iff] using hZ)

theorem fin2_univ_not_subvariety :
    ¬ OptimalSubvarieties.Subvariety (Set.univ : Set (Fin 2)) Set.univ Set.univ := by
  intro h
  have hc : (Set.univ : Set (Fin 2)) ⊆ {0} ∪ {1} := by
    intro p _
    fin_cases p <;> simp
  rcases h.2.2 {0} {1} (fin2_singleton_closed 0) (fin2_singleton_closed 1) hc with h0 | h1
  · have hx : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h0 (by simp)
    norm_num at hx
  · have hx : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h1 (by simp)
    norm_num at hx

theorem fin2_positive_optimal :
    OptimalSubvarieties.Optimal (Set.univ : Set (Fin 2)) Set.univ
      (fun _ => True) {0} {0} :=
  self_optimal Set.univ Set.univ (fun _ => True) {0} (fin2_singleton_subvariety 0)

theorem fin2_negative_optimal :
    ¬ OptimalSubvarieties.Optimal (Set.univ : Set (Fin 2)) Set.univ
      (fun _ => True) Set.univ Set.univ := by
  intro h
  exact fin2_univ_not_subvariety h.1

theorem pure_domain_top {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) :
    PureShimura.domain L J₀ (⊤ : Submodule ℚ (Fin n → ℚ)) =
      PureShimura.hermitianDomain L J₀ := by
  classical
  have hspan : ∀ v : Fin n → ℝ,
      v ∈ Submodule.span ℝ
        ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) ''
          ((⊤ : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℚ))) := by
    intro v
    have heq : v = ∑ i : Fin n, v i • (fun j : Fin n => if i = j then (1 : ℝ) else 0) := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
    rw [heq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨fun j : Fin n => if i = j then (1 : ℚ) else 0, by simp, ?_⟩
    ext j
    by_cases h : i = j <;> simp [h]
  ext J
  change (J ∈ PureShimura.hermitianDomain L J₀ ∧ _) ↔ _
  exact ⟨And.left, fun hJ => ⟨hJ, hspan J⟩⟩

theorem pure_ambient_special {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hD : (PureShimura.hermitianDomain L J₀).Nonempty)
    (hΓ : ∀ γ ∈ Γ, PureShimura.IsAut L J₀ γ) :
    PureShimura.Special L J₀ Γ (PureShimura.hermitianDomain L J₀) := by
  refine ⟨⊤, ?_, ?_, ?_⟩
  · intro x _ y _
    trivial
  · simpa only [pure_domain_top] using hD
  · rw [pure_domain_top]
    ext J
    constructor
    · intro hJ
      refine ⟨1, Γ.one_mem, J, hJ, ?_⟩
      simp [PureShimura.arithmeticAction]
    · rintro ⟨γ, hγ, J', hJ', rfl⟩
      have hm : PureShimura.arithmeticAction γ J' ∈
          PureShimura.arithmeticAction γ '' PureShimura.hermitianDomain L J₀ :=
        ⟨J', hJ', rfl⟩
      simpa only [(hΓ γ hγ).2] using hm

theorem pure_special_cover_exists {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hD : (PureShimura.hermitianDomain L J₀).Nonempty)
    (hΓ : ∀ γ ∈ Γ, PureShimura.IsAut L J₀ γ)
    (W : Set (Fin n → ℝ)) (hW : PureShimura.Closed L J₀ Γ W) :
    ∃ S, PureShimura.Special L J₀ Γ S ∧ W ⊆ S := by
  exact ⟨PureShimura.hermitianDomain L J₀,
    pure_ambient_special L J₀ Γ hD hΓ, pure_closed_subset_domain L J₀ Γ W hW⟩

theorem mixed_orbit_reflexive {n : ℕ} (D : MixedShimura.Datum n)
    (Γ : Subgroup (GL (Fin n) ℤ)) (μ : Fin n → ℂ) :
    MixedShimura.OrbitEquivalent D Γ μ μ := by
  refine ⟨1, Γ.one_mem, 0, Submodule.zero_mem _, ?_⟩
  simp [PureShimura.adjointMatrix]

theorem mixed_subset_hull {n : ℕ} (D : MixedShimura.Datum n)
    (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℂ)) :
    W ⊆ OptimalSubvarieties.hull (MixedShimura.OrbitEquivalent D Γ) W := by
  intro μ hμ
  exact ⟨μ, hμ, mixed_orbit_reflexive D Γ μ⟩

end ZilberAudit

namespace HeightEmptySetAudit

open NumberField IsDedekindDomain Module
open HeightConjecture.Arithmetic.AbelianHeights
open HeightConjecture.Arithmetic.AbelianHeights.Semiabelian

/-- In Lean 4.34.1 + Mathlib, `∑` binds tighter than `+`, so `Real.log |discr K|`
    is parsed OUTSIDE the bad-prime sum (refuting the offline prose's scoping claim). -/
theorem bad_budget_outside_sum
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) =
      (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)) + Real.log |(discr K : ℝ)| := rfl

/-- When `S = ∅`, the unmodified archive retains the full normalized discriminant term. -/
theorem empty_bad_budget_keeps_discriminant
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] :
    ((∑ w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))),
        Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
      finrank ℚ K) = Real.log |(discr K : ℝ)| / finrank ℚ K := by
  simp

/-- Direct consequence of the unmodified archive at `S = ∅`: the normalized
    discriminant term survives alongside the constant `C`. -/
theorem stableHeight_everywhere_good
    (C : ℕ → ℕ → ℕ → ℕ) (h : StableHeightWith C) (n : ℕ)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (hgood : ∀ w, A.HasGoodReductionAt w) (hreg : m.Regular) :
    IsGLB (bounds m) (stableHeight m) ∧
      stableHeight m ≤
        ((A.dim : ℝ) / 2 + 1 / ((n : ℝ) + 1)) *
          (Real.log |(discr K : ℝ)| / finrank ℚ K) +
        (C A.dim n (finrank ℚ K) : ℝ) := by
  have hs := h n K A (∅ : Finset (HeightOneSpectrum (𝓞 K)))
    (by intro w _; exact hgood w) m hreg
  simpa using hs

/-- Dimension-one specialization of the exact archive consequence at `S = ∅`. -/
theorem stableHeight_everywhere_good_dim_one
    (C : ℕ → ℕ → ℕ → ℕ) (h : StableHeightWith C) (n : ℕ)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (hgood : ∀ w, A.HasGoodReductionAt w) (hreg : m.Regular) (hdim : A.dim = 1) :
    IsGLB (bounds m) (stableHeight m) ∧
      stableHeight m ≤
        ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) *
          (Real.log |(discr K : ℝ)| / finrank ℚ K) +
        (C 1 n (finrank ℚ K) : ℝ) := by
  simpa only [hdim, Nat.cast_one] using stableHeight_everywhere_good C h n K A m hgood hreg

/-- Specialize the archive's printed Ackermann constant at `S = ∅` without using its
    archived lowercase `statement` theorem. -/
theorem statement_everywhere_good_dim_one
    (h : HeightConjecture.Statement) (n : ℕ)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (hgood : ∀ w, A.HasGoodReductionAt w) (hreg : m.Regular) (hdim : A.dim = 1) :
    IsGLB (bounds m) (stableHeight m) ∧
      stableHeight m ≤
        ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) *
          (Real.log |(discr K : ℝ)| / finrank ℚ K) +
        (ack 28 (1 + n + finrank ℚ K + 5) : ℝ) := by
  exact stableHeight_everywhere_good_dim_one
    (fun g n d => ack 28 (g + n + d + 5)) h.1 n K A m hgood hreg hdim

/-- Positive and negative concrete witnesses verifying `∑` binds tighter than `+`. -/
theorem singleton_discriminant_witness :
    (∑ i ∈ ({0} : Finset ℕ), (i : ℝ) + 7) = 7 := by norm_num

theorem empty_discriminant_preserved_witness :
    (∑ i ∈ (∅ : Finset ℕ), (i : ℝ) + 7) = 7 ∧
      ¬ ((∑ i ∈ (∅ : Finset ℕ), (i : ℝ) + 7) = 0) := by norm_num

end HeightEmptySetAudit

namespace HeightAudit

open HeightConjecture.Arithmetic.AbelianHeights
open HeightConjecture.Arithmetic.AbelianHeights.Neron
open HeightConjecture.Arithmetic.AbelianHeights.Semiabelian

theorem degreeBelow_mono
    {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [Field L'] [NumberField L'] {g : ℕ}
    (m : TopFormModel L K g) (I : Set L') {H H' : ℝ}
    (h : DegreeBelow m I H) (hHH' : H ≤ H') : DegreeBelow m I H' := by
  rcases h with ⟨J, hJ, hJI, hJH⟩
  exact ⟨J, hJ, hJI, le_trans hJH hHH'⟩

theorem stableHeight_has_glb
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (m : TopFormModel K A.functionField A.dim)
    (hne : (bounds m).Nonempty) (hbelow : BddBelow (bounds m)) :
    IsGLB (bounds m) (stableHeight m) := by
  change IsGLB (bounds m) (sInf (bounds m))
  exact isGLB_csInf hne hbelow

theorem stableHeight_le_bound
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (m : TopFormModel K A.functionField A.dim)
    (hbelow : BddBelow (bounds m)) {H : ℝ} (hH : H ∈ bounds m) :
    stableHeight m ≤ H := by
  exact csInf_le hbelow hH

theorem fixed_degree_abc_literal
    (h : AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree)
    (d n : ℕ) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt d (1 / (n + 1))
      (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) := by
  exact h d n

theorem elliptic_slope_strict (n : ℕ) :
    (1 / 2 : ℝ) + 1 / (2 * ((n : ℝ) + 1)) <
      1 / 2 + 1 / ((n : ℝ) + 1) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have hfrac : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
    apply (div_lt_div_iff₀ hden hpos).2
    nlinarith
  linarith

theorem elliptic_product_slope (n : ℕ) :
    2 * ((1 / 2 : ℝ) + 1 / (2 * ((n : ℝ) + 1))) =
      1 + 1 / ((n : ℝ) + 1) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

theorem elliptic_slope_positive_witness :
    ((1 / 2 : ℝ) + 1 / (2 * (0 + 1))) * 1 <
      (1 / 2 + 1 / (0 + 1)) * 1 := by norm_num

theorem elliptic_slope_negative_witness :
    ¬ (((1 / 2 : ℝ) + 1 / (2 * (0 + 1))) * (-1) ≤
      (1 / 2 + 1 / (0 + 1)) * (-1)) := by norm_num

theorem legendre_numerator (x : ℚ) :
    256 * (1 - x + x ^ 2) ^ 3 =
      256 * x ^ 6 - 768 * x ^ 5 + 1536 * x ^ 4 - 1792 * x ^ 3 +
        1536 * x ^ 2 - 768 * x + 256 := by ring

theorem legendre_denominator (x : ℚ) :
    x ^ 2 * (1 - x) ^ 2 = x ^ 4 - 2 * x ^ 3 + x ^ 2 := by ring

theorem legendre_nonsingular_parameter :
    (2 : ℚ) ^ 2 * (1 - 2) ^ 2 ≠ 0 := by norm_num

theorem legendre_singular_parameter :
    (1 : ℚ) ^ 2 * (1 - 1) ^ 2 = 0 := by norm_num

theorem constant_slack : (5 / 2 : ℝ) + 9 / 12 < 4 := by norm_num

theorem product_constant (B : ℝ) : 2 * (B / 2 + 4) = B + 8 := by ring

theorem product_constant_positive : 2 * ((10 : ℝ) / 2 + 4) = 18 := by norm_num

theorem product_constant_negative : ¬ (2 * ((10 : ℝ) / 2 + 4) ≤ 10) := by norm_num

end HeightAudit

#print axioms ArchiveSpecializations.offLines_at_seven
#print axioms ArchiveSpecializations.heights_self_optimal
#print axioms SepticAudit.rational_degree
#print axioms SepticAudit.sextic_zero_excess
#print axioms SepticAudit.elliptic_degree
#print axioms SepticAudit.quartic_partitions
#print axioms SepticAudit.quartic_partitions_no_axis
#print axioms SepticAudit.seventh_power_wronskian
#print axioms SepticAudit.reduced_not_ordinary
#print axioms SepticAudit.spectral_scalar_identity
#print axioms SepticAudit.quartic_spectral_obstruction
#print axioms SepticAudit.smooth_sextic_spectral_obstruction
#print axioms SepticAudit.singular_sextic_numeric_witness
#print axioms SepticAudit.sextic_arithmetic_genus_positive
#print axioms ZilberAudit.pure_closed_subset_domain
#print axioms ZilberAudit.pure_least_hull_unique
#print axioms ZilberAudit.pure_least_of_intersection_descent
#print axioms ZilberAudit.pure_special_cover_exists
#print axioms ZilberAudit.mixed_orbit_reflexive
#print axioms ZilberAudit.mixed_subset_hull
#print axioms ZilberAudit.fin2_positive_optimal
#print axioms ZilberAudit.fin2_negative_optimal
#print axioms HeightEmptySetAudit.bad_budget_outside_sum
#print axioms HeightEmptySetAudit.empty_bad_budget_keeps_discriminant
#print axioms HeightEmptySetAudit.stableHeight_everywhere_good
#print axioms HeightEmptySetAudit.stableHeight_everywhere_good_dim_one
#print axioms HeightEmptySetAudit.statement_everywhere_good_dim_one
#print axioms HeightAudit.degreeBelow_mono
#print axioms HeightAudit.stableHeight_has_glb
#print axioms HeightAudit.stableHeight_le_bound
#print axioms HeightAudit.fixed_degree_abc_literal
#print axioms HeightAudit.elliptic_slope_strict
#print axioms HeightAudit.elliptic_product_slope
#print axioms HeightAudit.legendre_numerator
#print axioms HeightAudit.product_constant

end Wave6_Septic_ZilberPink_HeightDim1
