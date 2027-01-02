import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Calendar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BandsTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank
import P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition
import P.ArtinLFunctions.ExplicitFormula.IicExpEqExp
import P.ArtinLFunctions.ExplicitFormula.FinitePlaceLeLog
import P.ArtinLFunctions.ExplicitFormula.ExistsExpBoundAnalyticOrderNatAt
import P.ArtinLFunctions.ExplicitFormula.FinsuppIdentity
import P.ArtinLFunctions.ExplicitFormula.TermIdx
import P.ArtinLFunctions.ExplicitFormula.HasSumGtLog
import P.ArtinLFunctions.ArtinLSeriesFactorization.ExistsDifferentiableExp

namespace Frozen
open NumberField ArtinLSeries
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
open scoped Classical
noncomputable section

def FiniteLaw : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M]
    (p : Nat.Primes) (j : ℕ) (f : Gal(M/ℚ) → ℝ),
    (if p ∈ clean M then (Common.frobLaw M p (j : ℤ)).expect f else 0) =
      ∑ g : Gal(M/ℚ), ZeroFreeHalfPlane.frobeniusWeight M g p.val * f (g ^ j)

def PrimeBridge : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M]
    (T : ℝ) (F : Gal(M/ℚ) → ℝ → ℝ), 0 < T → BVTest F →
    (∀ g t, t ∉ Set.Icc 0 T → F g t = 0) →
    dg M * pSum M (cut M) F F =
      iicExp (ZeroFreeHalfPlane.frobeniusWeight M) 0 T 0 (expInProof_33 F)

def ell (u : ℝ) : ℝ := Real.log ((3 / 2 + u) / (1 - u))
def massD (u : ℝ) : ℝ := 1 / (1 - u) - 1 / (3 / 2 + u)
def growTerm (u v x : ℝ) : ℝ := massD u * ell v * Real.exp (x / 2)
def decayTerm (u v x : ℝ) : ℝ := ell u * massD v * Real.exp (-x / 2)

def PoleProducts : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (a b : Gal(M/ℚ)) (U V : Window),
    (U.slot a).μ * (V.slot b).ell =
      U.amp * V.amp * growTerm U.θ V.θ (V.t - U.t) ∧
    (U.slot a).ell * (V.slot b).μ =
      U.amp * V.amp * decayTerm U.θ V.θ (V.t - U.t)

def J {G : Type} [Group G] [Fintype G] (sh : G → ℕ → ℝ) (c : G) (u v x : ℝ) : ℝ :=
  let U := unitBand u 1 (1 : G)
  let V := unitBand v (1 + x) c
  let q := fun F : G → ℝ → ℝ => iicExp sh 0 (x + 2) 0 (expInProof_33 F)
  q (U + V) - q U - q V - (growTerm u v x + decayTerm u v x) / Fintype.card G

def shape (u t : ℝ) : ℂ := bandMellin u (1 / 2 + t * Complex.I)
def W (u v t : ℝ) : ℂ := starRingEnd ℂ (shape u t) * shape v t

def Uniform {G : Type} (K : G → ℝ → ℝ → ℝ → ℝ) (θ : ℝ → G → ℂ) : Prop :=
  (∀ c : G, Summable (fun t : ℝ => ‖θ t c‖ / (1 + |t|) ^ 2)) ∧
  ∀ (A : Finset ℝ) (ε : ℝ), 0 < ε → ∃ (S : Finset ℝ) (X : ℝ),
    0 ∈ S ∧ A ⊆ S ∧ (∀ t ∈ S, -t ∈ S) ∧ 3 ≤ X ∧
    ∀ (c : G) (u v x : ℝ), u ∈ Set.Icc (0 : ℝ) (1 / 100) →
      v ∈ Set.Icc (0 : ℝ) (1 / 100) → X ≤ x →
      ‖(K c u v x : ℂ) + ∑ t ∈ S,
        θ t c * W u v t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤ ε

def Expansion : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (sh : G → ℕ → ℝ),
    ZeroFreeHalfPlane.PrimeCondition_3 sh →
    ∀ D : MatrixInProof_3 sh, Uniform (J sh) D.aevalIdentity_4

def bill {M : Type} [Field M] [NumberField M] [Places M] (C : Calendar M)
    (K : Gal(M/ℚ) → ℝ → ℝ → ℝ → ℝ) (s : Finset ℝ) (n : ℝ → ℕ) (g : ℝ → Gal(M/ℚ)) : ℝ :=
  let U := insert (0 : ℝ) s
  let L := C.plan n g
  let w := fun t => C.w t (n t)
  ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j),
    (w i).amp * (w j).amp * K ((L j).color * ((L i).color)⁻¹) (w i).θ (w j).θ (j - i)

def Budget {M : Type} [Field M] [NumberField M] [Places M] (C : Calendar M)
    (K : Gal(M/ℚ) → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (s : Finset ℝ) (n : ℝ → ℕ) (g : ℝ → Gal(M/ℚ)),
    (∀ t ∈ s, Allowed C.T t (n t)) → Calendar.Separate s →
    bill C K s n g ≤ (C.C + 22) * (1 + ∑ t ∈ s, t * amplitude t (n t) ^ 2)

def Accounting : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M] (C : Calendar M),
    Budget C (J (ZeroFreeHalfPlane.frobeniusWeight M)) ∧
    ∀ (s : Finset ℝ) (n : ℝ → ℕ) (g : ℝ → Gal(M/ℚ)),
      (∀ t ∈ s, Allowed C.T t (n t)) → Calendar.Separate s →
      let L := C.plan n g
      let U := insert (0 : ℝ) s
      bill C (J (ZeroFreeHalfPlane.frobeniusWeight M)) s n g =
        dg M * pSum M (cut M) (L.test U) (L.test U) - ∑ t ∈ U, (L t).pole (L.rate U)

def Selection : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M] (C : Calendar M)
    (K : Gal(M/ℚ) → ℝ → ℝ → ℝ → ℝ) (θ : ℝ → Gal(M/ℚ) → ℂ),
    Budget C K → Uniform K θ → (∑ c, θ 0 c) = 0 →
    ∀ γ : ℝ, StarRingEndCondition (θ γ)

def Sign : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M)),
    (∑ σ, D.aevalIdentity_4 0 σ) = 0 →
    ∀ γ : ℝ, StarRingEndCondition (D.aevalIdentity_4 γ)

def Statement : Prop :=
  FiniteLaw ∧ PrimeBridge ∧ PoleProducts ∧ Accounting ∧ Expansion ∧ Selection ∧ Sign

def Consumer : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
    NumberFieldDifferentiableCondition → NumberFieldIsGaloisCondition →
    NumberFieldDifferentiableCondition_2 → ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf →
    FiniteDimensionalCharZeroCondition_2 → SubgroupZpowersCondition_2 → SubgroupCardCondition_2 →
    ∀ {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
      (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ),
      (∀ g, χ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g) →
      ArtinLSeriesCondition_12 χ → ∀ m : ℕ, (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
        ∀ s : ℂ, 1 < s.re → Complex.exp (artinLSeries_6 χ s) = f s / (s - 1) ^ m

open ArtinLSeries.FiniteDimensionalSubalgebraCondition

theorem adapter : Statement → Consumer := by
  intro h M _ _ _ hH hR hZ hr hz ht hMI ι _ H ψ n χ hχ hpos m hm
  have sign : Sign := h.2.2.2.2.2.2
  have hE : ∀ D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M),
      ∑ σ, D.aevalIdentity_4 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.aevalIdentity_4 γ σ).re) →
      ∀ γ : ℝ, StarRingEndCondition (D.aevalIdentity_4 γ) :=
    fun D h0 _ γ => sign M D h0 γ
  exact expEqPow_2 hH hR hZ hr hz ht hMI hE H ψ n χ hχ hpos m hm

def Joint (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M] : Prop :=
  Nonempty (Calendar M) ∧
    ∃ D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M),
      (∑ σ, D.aevalIdentity_4 0 σ) = 0 ∧
      ∀ γ : ℝ, 0 ≤ (∑ σ, D.aevalIdentity_4 γ σ).re

theorem satisfier (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M]
    (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition)
    (hZ : NumberFieldDifferentiableCondition_2) (hr : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hz : FiniteDimensionalCharZeroCondition_2) (ht : SubgroupZpowersCondition_2)
    (hMI : SubgroupCardCondition_2) : Joint M := by
  obtain ⟨D⟩ := matrixPrimeDiscr (M := M) hH hR hZ hr hz ht hMI
  obtain ⟨F, hF, hsub, -⟩ := normBoundInProof_25 hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.aevalIdentity_4 γ σ =
      (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [orderIdentity_6 hR hMI D ⊤ 1 F hF hsub γ]
    simp [subgroupEqOne]
  refine ⟨Calendar.exists_calendar M, D, ?_, ?_⟩
  · rw [hθ 0]
    have hn : F (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using valueNeZero_270 F hF hsub
    have ho : analyticOrderNatAt F (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra hh
      exact hn (apply_eq_zero_of_analyticOrderNatAt_ne_zero hh)
    rw [ho]
    simp
  · intro γ
    rw [hθ γ]
    simp

example (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition)
    (hZ : NumberFieldDifferentiableCondition_2) (hr : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hz : FiniteDimensionalCharZeroCondition_2) (ht : SubgroupZpowersCondition_2)
    (hMI : SubgroupCardCondition_2) : Joint ℚ :=
  satisfier ℚ hH hR hZ hr hz ht hMI

theorem arithmeticInput : Nonempty (Calendar ℚ) ∧
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ clean ℚ ∧
    (∑ g : Gal(ℚ/ℚ), ZeroFreeHalfPlane.frobeniusWeight ℚ g 2) = 1 := by
  have hd : ¬ (2 : ℤ) ∣ discr ℚ := by rw [discr_rat]; norm_num
  exact ⟨Calendar.exists_calendar ℚ,
    (not_dvd_discr_iff_ramificationIdx ℚ ⟨2, Nat.prime_two⟩).mp hd,
    ZeroFreeHalfPlane.primeDiscrEqOne ℚ Nat.prime_two hd⟩

theorem excluded (C : Calendar ℚ) : ¬ Allowed C.T 0 1 ∧
    ¬ (∑ _c : Gal(ℚ/ℚ), (1 : ℂ)) = 0 := by
  refine ⟨fun h => C.Tpos.not_ge h.1, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

example (C : Calendar ℚ) : ¬ Allowed C.T 0 1 := (excluded C).1

theorem boundary : (Window.anchor.slot (1 : Gal(ℚ/ℚ))).μ = 1 / 3 ∧ shape 0 0 ≠ 0 := by
  refine ⟨Window.anchor_μ _, ?_⟩
  unfold shape
  exact bandMellin_ne_zero (by norm_num) (by norm_num)

example : shape 0 0 ≠ 0 := boundary.2

end
end Frozen
