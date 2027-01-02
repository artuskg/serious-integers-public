import Mathlib
import GaussianModel.Foundations.Motives.GaloisCurves.Covers
import GaussianModel.Foundations.Motives.NumberFields.Main
import P.ArtinLFunctions.ArtinHolomorphy.ArtinConjecture

namespace Frozen

open ArtinLSeries MeasureTheory
noncomputable section

open Filter Topology

def RightProduct {ι : Type} (P : ℂ → ι → ℂ) (r : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 0 < s.re} ∧
    (∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2) ∧
    ∀ s : ℂ, 1 < s.re → HasProd (P s) (F s / (s - 1) ^ r)

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives
open GaussianFoundations.Motives.GaloisCurveConstruction

-- The determinant, fixed space and cutoff are those of GLN Zeros/Statement.
def localFactors {Z : GaussianFoundations.Flow} {d : ℕ} (k : ℕ) (Fr : ℕ → Z)
    (π : Z.ker →ₜ* Matrix (Fin d) (Fin d) ℂ) (s : ℂ)
    (p : {p : ℕ // p.Prime ∧ k ≤ p}) : ℂ :=
  (1 - (p.1 : ℂ) ^ (-s) • π ⟨Z.phase (Fr p.1), Z.pos_phase _⟩).det⁻¹

def fixedDim {Z : GaussianFoundations.Flow} {d : ℕ}
    (π : Z.ker →ₜ* Matrix (Fin d) (Fin d) ℂ) : ℕ :=
  Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')

-- One sequence for every representation and every compatible arithmetic projection.
def Hyp {Z : GaussianFoundations.Flow} (q : Onto (.prod GalQ) Z) (k : ℕ) (Fr : ℕ → Z) : Prop :=
  (∀ p, Z.pos (Fr p) = Real.log p) ∧
  (∀ (d : ℕ) (π : Z.ker →ₜ* Matrix (Fin d) (Fin d) ℂ),
    RightProduct (localFactors k Fr π) (fixedDim π)) ∧
  ∀ (H : Type) [Group H] (r : GalQ →* H) (pr : Z →* H),
    (r.ker : Set GalQ) ∈ 𝓝 1 → (∀ u, pr (q u) = r (Flow.snd GalQ u)) →
    ∀ᶠ p : Nat.Primes in cofinite, ∃ σ, IsFrobenius p σ ∧ IsConj (pr (Fr p)) (r σ)

def ArithmeticPackets {L : Lin} [World L] [Sheaves L] [Places L]
    {Θ : Integers.Theta L} (N : Cover Θ (.prod GalQ)) : Prop :=
  ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : GaussianFoundations.Ext L L')
      (D : PrimeDivisors L' Nat.Primes),
    φ.KeepsSlopes ∧ (Neutral : GaussianFoundations.Class L').HasSwaps ∧ (∀ p, D.div p = φ.div (Θ.primes.div p)) ∧
    ∀ {Z : GaussianFoundations.Flow} (q : Onto (.prod GalQ) Z), Z.Lie →
      ∃ (M : Cover Θ Z) (A : Z → L.Sub Unit) (θ : Classes Θ.primes Z) (p₀ : ℕ) (Fr : ℕ → Z),
        Restricts N M q ∧ fieldOf A = M.field ∧ (∀ u z, M.act u (A z) = A (z * u)) ∧
        θ.IsCode A ∧ θ.Full ∧ FiniteHeight A ∧
        (∃ c : GaussianFoundations.Curve L' Z, (∀ z, c.A z = φ (A z)) ∧
          (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X)) ∧
          GaussianFoundations.Statement.ClosedOrbits c D p₀ Fr) ∧
        Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ M.act.periods v, IsConj (Fr p) u})
          cofinite (𝓝 0) ∧
        Hyp q p₀ Fr

theorem commonPacket {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L]
    {Θ : Integers.Theta L} (N : Cover Θ (.prod GalQ))
    (h : GaussianFoundations.Statement.FieldOfIntegersStructure Θ)
    (mark : TrueFrobenius N) : ArithmeticPackets N := by
  obtain ⟨L', _, _, _, φ, D, keep, swaps, div, cov⟩ := h.cover
  refine ⟨L', _, ‹_›, ‹_›, φ, D, keep, swaps, div, ?_⟩
  intro Z q lie
  obtain ⟨M, rest⟩ := GaussianFoundations.Motives.GaloisCurveConstruction.exists_quotient N q
  obtain ⟨A, θ, k, Fr, fld, act, cd, full, ht, ⟨c, ce, cn, o⟩, t, lf⟩ := cov M lie
  refine ⟨M, A, θ, k, Fr, rest, fld, act, cd, full, ht, ⟨c, ce, cn, o⟩, t, o.pos, ?_, ?_⟩
  · intro d π
    obtain ⟨F, hF⟩ := lf d π
    exact ⟨F, hF.holomorphic, hF.riemann, hF.hasProd⟩
  intro H _ r pr ho compat
  have hp : ∀ᶠ x in likely Θ.primes, ∃ u ∈ M.act.periods x.2, IsConj (Fr x.1) u :=
    likely_iff.2 t
  have good : ∀ᶠ x in likely Θ.primes, ∃ σ, IsFrobenius x.1 σ ∧ IsConj (pr (Fr x.1)) (r σ) := by
    filter_upwards [hp, mark _ ho] with x ⟨u, hu, hc⟩ ⟨σ, hs, all⟩
    have height : Z.pos u = Real.log x.1 := by
      obtain ⟨y, rfl⟩ := isConj_iff.1 hc
      simp [o.pos]
    obtain ⟨w, hw, eq⟩ := rest.lift hu
    have he : r (σ⁻¹ * Flow.snd GalQ w) = 1 :=
      all w hw (by rw [← q.pos_hom, eq, height])
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    have hconj := pr.map_isConj hc
    rw [← eq, compat, ← he] at hconj
    exact ⟨σ, hs, hconj⟩
  exact (exists_of_likely good).mono fun _ h' => h'.elim fun _ e => e

-- Instantiate FieldOfIntegers on the very model carrying the arithmetic marking.
theorem markedPackets {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L]
    {Θ : Integers.Theta L} (N : Cover Θ (.prod GalQ)) (mark : TrueFrobenius N) :
    ArithmeticPackets N :=
  commonPacket N (Integers.fieldOfIntegers.2 L Θ).1 mark

-- The two deduction arguments are discharged by the actual ALP14 theorems below.
def Statement : Prop :=
  ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L)
    (N : Cover Θ (.prod GalQ)), ArithmeticPackets N →
    (ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf → NumberFieldIsGaloisCondition_32) →
    (ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf → NumberFieldDifferentiableCondition_3) →
    RegularizedArtinGRH ∧ NumberFieldDifferentiableCondition_3

def Consumer : Prop := RegularizedArtinGRH ∧ NumberFieldDifferentiableCondition_3

theorem adapter (h : Statement) : Consumer := by
  obtain ⟨L, _, _, _, _, Θ, N, mark⟩ := Fields.exists_trueFrobenius
  exact h L Θ N (markedPackets N mark) ArtinLSeries.Classical.cardGalDeduction
    ArtinLSeries.Classical.deductionInProof_7

-- Test a genuine Lie quotient of the marked cover.
def lineMap : Onto (.prod GalQ) Flow.line := Onto.ofHom (Flow.prod GalQ).toLine

theorem linePacket : ∃ (k : ℕ) (Fr : ℕ → Flow.line), Hyp lineMap k Fr := by
  obtain ⟨_, _, _, _, _, _, N, mark⟩ := Fields.exists_trueFrobenius
  obtain ⟨_, _, _, _, _, _, -, -, -, quotients⟩ := markedPackets N mark
  obtain ⟨_, _, _, k, Fr, -, -, -, -, -, -, -, -, h⟩ := quotients lineMap Flow.line.lie
  exact ⟨k, Fr, h⟩

def cutoff : ℕ := Classical.choose linePacket
def good : ℕ → Flow.line := Classical.choose (Classical.choose_spec linePacket)
def bad : ℕ → Flow.line := fun _ => 1
def NontrivialCase (Fr : ℕ → Flow.line) : Prop := Fr 2 ≠ 1

theorem nontrivialHeight {k : ℕ} {Fr : ℕ → Flow.line} (h : Hyp lineMap k Fr) :
    NontrivialCase Fr := by
  intro eq
  have ht := h.1 2
  rw [eq, Flow.pos_one] at ht
  exact (Real.log_pos (show 1 < ((2 : ℕ) : ℝ) by norm_num)).ne ht

theorem satisfier : NontrivialCase good ∧ Hyp lineMap cutoff good := by
  have h : Hyp lineMap cutoff good := Classical.choose_spec (Classical.choose_spec linePacket)
  exact ⟨nontrivialHeight h, h⟩

example : NontrivialCase good ∧ Hyp lineMap cutoff good := satisfier

theorem excluded : ¬ Hyp lineMap cutoff bad := fun h => nontrivialHeight h rfl

example : ¬ Hyp lineMap cutoff bad := excluded

-- Dimension zero is included even though the exponent vanishes.
def zeroRep : Flow.line.ker →ₜ* Matrix (Fin 0) (Fin 0) ℂ := ⟨1, continuous_const⟩

theorem boundary : fixedDim zeroRep = 0 ∧ RightProduct (localFactors cutoff good zeroRep) 0 := by
  have dim : fixedDim zeroRep = 0 := Module.finrank_zero_of_subsingleton
  have prod := satisfier.2.2.1 0 zeroRep
  rw [dim] at prod
  exact ⟨dim, prod⟩

example : fixedDim zeroRep = 0 ∧ RightProduct (localFactors cutoff good zeroRep) 0 := boundary

end
end Frozen
