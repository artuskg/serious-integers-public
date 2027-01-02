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
import P.ArtinLFunctions.GaloisRepresentations.ExtendedRiemannHypothesis
import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpEqDedekindZeta2
import P.ArtinLFunctions.ArtinLSeriesFactorization.MulIdentity
import P.ArtinLFunctions.BrauerInduction.HaveISubgroup2
import P.ArtinLFunctions.ArtinHolomorphy.Deduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Weil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location.Landau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API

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

def Primary : Prop :=
  FiniteLaw ∧ PrimeBridge ∧ PoleProducts ∧ Accounting ∧ Expansion ∧ Selection ∧ Sign

def SignConsumer : Prop :=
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

theorem signAdapter : Primary → SignConsumer := by
  intro h M _ _ _ hH hR hZ hr hz ht hMI ι _ H ψ n χ hχ hpos m hm
  have sign : Sign := h.2.2.2.2.2.2
  have hE : ∀ D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M),
      ∑ σ, D.aevalIdentity_4 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.aevalIdentity_4 γ σ).re) →
      ∀ γ : ℝ, StarRingEndCondition (D.aevalIdentity_4 γ) :=
    fun D h0 _ γ => sign M D h0 γ
  exact expEqPow_2 hH hR hZ hr hz ht hMI hE H ψ n χ hχ hpos m hm

end
end Frozen

namespace CalendarEndpoint

open NumberField ArtinLSeries
open ArtinLSeries.FiniteDimensionalSubalgebraCondition
open scoped Classical
noncomputable section

def PermutationNZ : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (H : Subgroup Gal(M/ℚ))
    (F : ℂ → ℂ), Differentiable ℂ F →
    (∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 (1 : H →* ℂˣ) *
      Complex.exp (artinLSeries_6 (artinLSeries_3 H 1) s)) →
    ∀ s : ℂ, 1 / 2 < s.re → F s ≠ 0

def CalendarStep : Prop := Frozen.Accounting → PermutationNZ

theorem rightOfHalf (p : PermutationNZ) :
    ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf := by
  intro K _ _
  have ex : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M)
      (_ : IsGalois ℚ M), IsGalois K M := by
    obtain ⟨M, f, n, a, _, _, g, h⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.isAlgebraicIdentity K K
    exact ⟨M, f, n, a, g, h⟩
  obtain ⟨M, _, _, _, _, _⟩ := ex
  obtain ⟨F, hF, hf, -⟩ := normBoundInProof_25 DeductionImpl.mvPolynomialMatrix.normBoundInProof_14
    DeductionImpl.mvPolynomialMatrix.infinitePlaceNormBound (subgroupGal K M) 1
  refine ⟨F, hF.differentiableOn, ?_, p M (subgroupGal K M) F hF hf⟩
  intro s hs
  have hc : artinLSeries_3 (subgroupGal K M) 1 =
      subtypeToMonoidHom (subgroupGal K M) (galInProof_3 (fun _ : Gal(M/K) => (1 : ℂ))) := by
    rfl
  rw [hf s hs, artinLSeriesEqOne, pow_one, hc,
    GalIsDedekindDomainTheory.keyHeightOneSpectrum _ hs,
    GalIsDedekindDomainTheory.expEqDedekindZeta hs]

theorem regular (invoke : Frozen.SignConsumer)
    (hG : ArtinLSeriesCondition_13) (hH : NumberFieldDifferentiableCondition)
    (hZ : NumberFieldDifferentiableCondition_2) (hR : NumberFieldIsGaloisCondition)
    (hr : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) : RegularizedArtinGRH := by
  obtain ⟨hB, hd, ht, hz, hMI, hMC, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.isAlgebraicIdentity K L
  obtain ⟨W, _, _, _, ρ', hchar, hdim⟩ :=
    MulLeMulOfNonnegLeftCeilMonoTheory.characterEqFinrank (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, hdec⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, galInProof_5 M ρ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g := fun g => by
    rw [← hchar g, hdec g]
  have hpos : ArtinLSeriesCondition_12 (galInProof_5 M ρ) := fun θ hθ => by
    have h := hd Gal(M/ℚ) W ρ' θ hθ
    simp_rw [hchar] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, galInProof_5 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← hMC Gal(M/ℚ) W ρ']
    simp_rw [hchar]
  obtain ⟨f, hf, hfz, hfe⟩ := invoke M hH hR hZ hr hz ht hMI H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := GalIsDedekindDomainTheory.hasProdGtIdeal ρ P hP hs
  rwa [unfoldEqInProof_13 (M := M) ρ hs, hfe s hs] at h

theorem toArtin (hg : RegularizedArtinGRH) : ArtinConjectureImpl := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => GalIsDedekindDomainTheory.existsIsEulerFactor ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := hg K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg'⟩ := hnt
      apply hg'
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

theorem withHalfPlane (h : Frozen.Primary)
    (hr : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) :
    RegularizedArtinGRH ∧ ArtinConjectureImpl := by
  have grh := regular (Frozen.signAdapter h) haveISubgroup DeductionImpl.mvPolynomialMatrix.normBoundInProof_14
    DeductionImpl.mvPolynomialMatrix.discrIdentity DeductionImpl.mvPolynomialMatrix.infinitePlaceNormBound hr
  exact ⟨grh, toArtin grh⟩

theorem full (h : Frozen.Primary) (step : CalendarStep) :
    RegularizedArtinGRH ∧ ArtinConjectureImpl :=
  withHalfPlane h (rightOfHalf (step h.2.2.2.1))

end
end CalendarEndpoint

namespace Frozen
open NumberField ArtinLSeries
open ArtinLSeries.FiniteDimensionalSubalgebraCondition
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
open scoped Classical
noncomputable section

def Statement : Prop := CalendarEndpoint.CalendarStep ∧ Primary

def Consumer : Prop := ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf ∧
  RegularizedArtinGRH ∧ ArtinConjectureImpl

theorem adapter : Statement → Consumer := by
  intro h
  exact ⟨CalendarEndpoint.rightOfHalf (h.1 h.2.2.2.2.1), CalendarEndpoint.full h.2 h.1⟩

def Match {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧
  ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 (1 : H →* ℂˣ) *
    Complex.exp (artinLSeries_6 (artinLSeries_3 H 1) s)

theorem satisfier (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M]
    (H : Subgroup Gal(M/ℚ)) :
    Nonempty (Calendar M) ∧ ∃ F : ℂ → ℂ, Match H F ∧ F 2 ≠ 0 := by
  obtain ⟨F, hF, hf, -⟩ := normBoundInProof_25 DeductionImpl.mvPolynomialMatrix.normBoundInProof_14
    DeductionImpl.mvPolynomialMatrix.infinitePlaceNormBound H 1
  exact ⟨Calendar.exists_calendar M, F, ⟨hF, hf⟩, valueNeZero_401 hf 2 (by norm_num)⟩

example : Nonempty (Calendar ℚ) ∧ ∃ F : ℂ → ℂ,
    Match (⊤ : Subgroup Gal(ℚ/ℚ)) F ∧ F 2 ≠ 0 :=
  satisfier ℚ ⊤

theorem excluded (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) : ¬ Match H (fun _ => 0) := by
  intro h
  exact valueNeZero_401 h.2 2 (by norm_num) rfl

example : ¬ Match (⊤ : Subgroup Gal(ℚ/ℚ)) (fun _ => 0) :=
  excluded ℚ ⊤

theorem boundary (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (F : ℂ → ℂ) (h : Match (⊤ : Subgroup Gal(M/ℚ)) F) :
    F (1 / 2) ≠ 0 ∧ ¬ ((1 : ℝ) / 2 < ((1 / 2 : ℂ)).re) := by
  exact ⟨valueNeZero_270 (M := M) F h.1 h.2, by norm_num⟩

example : ∃ F : ℂ → ℂ, Match (⊤ : Subgroup Gal(ℚ/ℚ)) F ∧ F (1 / 2) ≠ 0 := by
  obtain ⟨-, F, hF, -⟩ := satisfier ℚ ⊤
  exact ⟨F, hF, (boundary ℚ F hF).1⟩

end
end Frozen
