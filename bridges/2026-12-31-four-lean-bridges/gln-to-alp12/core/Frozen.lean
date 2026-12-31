import Mathlib
import GaussianModel.Foundations.PlanarCrossing.Main
import P.Framework.TensorValuations.LiouvilleFlats.NonemptyLiouvilleFlatCertificate

-- Keep the cleanroom vocabulary in its own namespace. The consumer below is the
-- imported ALP12 theorem. The native lower-bound module is deliberately absent.
namespace Frozen

variable {ι : Type*}

-- GLN 9924a353 PlanarCrossing/Defs lines 7–39. Only the simp tag on line 9 is omitted.
def ofInt (K : Type*) [IntCast K] (Z : ι → ℤ) : ι → K := fun i => Z i

lemma ofInt_apply (K : Type*) [IntCast K] (Z : ι → ℤ) (i : ι) : ofInt K Z i = Z i := rfl

def Near (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε

def nearSpan (K : Type*) [Field K] (ε : ℝ) (𝓕 : Finset (ι → ℤ)) : Submodule K (ι → K) :=
  Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z)})

def Rounds (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∀ μ : ℝ, ∃ Z : ι → ℤ, Near ε 𝓕 (μ • v - ofInt ℝ Z)

def crossing (N : ℕ) (x : Fin 4 → Fin N) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def IsSquare {N : ℕ} (ab bc cd da ac bd : ℕ) (F : (Fin 4 → Fin N) → ℤ) : Prop :=
  ∃ (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool),
    ∀ x, F x = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      if A (x 0) l i p ∧ B (x 1) i j q ∧ C (x 2) j k p ∧ D (x 3) k l q then 1 else 0

def IsThin (δ : ℝ) (k : ℕ) (F : (Fin 4 → Fin (2 ^ k)) → ℤ) : Prop :=
  ∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F ∧
    (ab : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧ (cd : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧
    (bc : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧ (da : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧
    (ac : ℝ) ≤ 2 ^ (δ * k) ∧ (bd : ℝ) ≤ 2 ^ (δ * k)

def CrossingBuilt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧
    ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕

def Claim : Prop := ¬ CrossingBuilt

-- ALP12 d4095ece DyadicFourCycleTable lines 11–30.
def oppositePairIndicator (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure DyadicFourCycleTable (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def DyadicFourCycleTable.contract {N : ℕ} (t : DyadicFourCycleTable N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (t.table 0 (x 0) hAbel signType_10 : ℝ) * (t.table 1 (x 1) hAbel signType_9 : ℝ) *
    (t.table 2 (x 2) i₂₃ signType_9 : ℝ) * (t.table 3 (x 3) i₂₃ signType_10 : ℝ)) / 2 ^ t.h

def HasDyadicCycleApproximation (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → DyadicFourCycleTable N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * oppositePairIndicator N x - ∑ j, (t j).contract x - Z x| ≤ acc

def DyadicCycleLowerBound : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ HasDyadicCycleApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def Statement : Prop := Claim → DyadicCycleLowerBound

def Consumer : Prop := Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate

-- A single negative term at p = 0. The carry is essential already at N = C = 1.
def edgeTable : DyadicFourCycleTable 1 where
  p := 0
  hp := Nat.zero_le _
  h := 4
  table := fun a _ _ _ => if a = 0 then -1 else 1

abbrev Point (n : ℕ) := Fin 4 → Fin (2 ^ n)

def good : Point 1 → ℤ := oppositePairIndicator 1
def bad : Point 1 → ℤ := fun _ => 0

def NontrivialCase (Z : Point 1 → ℤ) : Prop :=
  Z (fun _ => 0) = 1 ∧ Z ![0, 0, 1, 0] = 0 ∧ edgeTable.contract (fun _ => 0) < 0

def Hyp (Z : Point 1 → ℤ) : Prop :=
  ∀ x, |(1 : ℝ) / 2 * oppositePairIndicator 1 x - edgeTable.contract x - Z x| ≤ 1 / 4

lemma edgeValue (x : Point 1) : edgeTable.contract x = -1 / 4 := by
  unfold DyadicFourCycleTable.contract edgeTable
  norm_num [Fin.sum_univ_one, Fin.sum_univ_two]

lemma tight (x : Point 1) :
    |(1 : ℝ) / 2 * oppositePairIndicator 1 x - edgeTable.contract x - good x| = 1 / 4 := by
  rw [edgeValue]
  unfold good oppositePairIndicator
  split <;> norm_num

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨rfl, rfl, ?_⟩, fun x => (tight x).le⟩
  rw [edgeValue]
  norm_num
example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro h
  have e := h (fun _ => 0)
  rw [edgeValue] at e
  norm_num [bad, oppositePairIndicator] at e
example : ¬ Hyp bad := excluded

theorem boundary : HasDyadicCycleApproximation 1 1 (1 / 2) (1 / 4) := by
  refine ⟨fun _ => edgeTable, good, fun x => ?_⟩
  simpa only [Fin.sum_univ_one] using satisfier.2 x
example : HasDyadicCycleApproximation 1 1 (1 / 2 ^ (1 * 1 : ℕ)) (1 / 2 ^ (2 * 1 * 1 : ℕ)) := by
  norm_num
  exact boundary

-- The unbundled GLN predicates compare by reduction, including nearSpan over ℚ.
theorem sourceIdentical : GaussianFoundations.Seed.Claim = Claim := rfl

-- The two table types have different constructors. Repack the four fields once.
theorem repack {N J : ℕ} {θ acc : ℝ}
    (h : ArithmeticProofFramework.HasDyadicCycleApproximation N J θ acc) :
    HasDyadicCycleApproximation N J θ acc := by
  obtain ⟨t, Z, ht⟩ := h
  exact ⟨fun j => ⟨(t j).p, (t j).hp, (t j).h, (t j).table⟩, Z, ht⟩

theorem realRoot (h : Statement) : ArithmeticProofFramework.DyadicCycleLowerBound := by
  obtain ⟨δ, C, hd, hf⟩ := h (sourceIdentical.mp GaussianFoundations.Seed.claim)
  refine ⟨δ, C, hd, hf.mono ?_⟩
  intro n hn J hJ ha
  exact hn J hJ (repack ha)

theorem adapter : Statement → Consumer := by
  intro h
  exact ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate
    (realRoot h)

end Frozen
