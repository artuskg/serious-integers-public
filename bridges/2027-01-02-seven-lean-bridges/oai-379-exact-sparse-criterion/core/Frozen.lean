import Mathlib
import GaussianModel.Ramanujan.HardFields.FarMatrices.CrossingSquare
import GaussianModel.Ramanujan.HardFields.WireCrossingDiagonalArgument.Main
import OAI.LinearAlgebra.SpectralBooks.FinitePlaneCriterion
import OAI.Hierarchy.NonlinearExpanders
import OAI.Hierarchy.CollapseOracle
import OAI.Hierarchy.CollapseDescent
import OAI.Hierarchy.TaggedWideCalendarReduction
import OAI.Hierarchy.GridTraceConstruction
import OAI.Hierarchy.MatrixBound
import OAI.LinearAlgebra.SpectralBooks.GaussianNumeric
import OAI.Hierarchy.Homogenization
import OAI.Hierarchy.GraphWitnessBounds
import OAI.Hierarchy.FixedGridCircuit
import OAI.Hierarchy.Inclusions

namespace Frozen

open OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open RamanujanBound.HardFields
open Filter
open scoped Classical

noncomputable section

section Prices

open Far SiteTensor

/-- Extend by zero from the product of the actual legs to the common disjoint union. -/
def pad {I K : Type} [Field K] (T : Raw.{0} I K) : (I → Σ i, T.Leg i) → K :=
  Function.extend (fun x : (∀ i, T.Leg i) => fun i => (⟨i, x i⟩ : Σ j, T.Leg j)) T.coeff 0

def common {I K A : Type} [Fintype A] (f : (I → A) → K) : Raw.{0} I K :=
  ⟨fun _ => A, fun _ => inferInstance, f⟩

def binaryScale {I K : Type} [Field K] [Fintype I] [DecidableEq I]
    (u : Stock K I → ℝ) : ℝ :=
  u (st (fun x : I → Bool => ind (∀ i j, x i = x j)))

/-- GLN assigns stock one to the zero array. Test the coefficients before taking the price. -/
def rawValue {I K : Type} [Field K] [Fintype I] [DecidableEq I]
    (u : Stock K I → ℝ) (T : Raw.{0} I K) : ℝ :=
  if T.coeff = 0 then 0 else (2 : ℝ) ^ (u (st (pad T)) / binaryScale u)

/-- The zero-scale case, a single normalized point for all formats, and the reverse price law. -/
def Normalization : Prop :=
  ∀ (K I : Type) [Field K] [Fintype I] [DecidableEq I] [Nonempty I], 2 ≤ Fintype.card I →
    (∀ u : Stock K I → ℝ, IsMonotoneAdditiveOnTensorsPrice u →
      (binaryScale u = 0 → ∀ T, u T = 0) ∧
      (binaryScale u ≠ 0 →
        ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
          ∀ T : Raw.{0} I K, (φ.val (ofRaw T) : ℝ) = rawValue u T)) ∧
    (∀ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ), 0 ≤ c →
      ∃ u : Stock K I → ℝ, IsMonotoneAdditiveOnTensorsPrice u ∧
        ∀ (A : Type) [Fintype A] (f : (I → A) → K), u (st f) = rawLogPrice φ c (common f))

end Prices

open Catalyst CatalystSubstitution CorrectionBatch

/-- The replication count is fixed at each height before the size, arities and input.
The call count is chosen before the replacement. All labelled ports and sockets are charged. -/
def PolynomialDescent (F : Type) [Field F] : Prop :=
  ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧ ∀ᶠ h : ℕ in atTop,
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ C * (h : ℝ)^2 ∧
      ∀ M : ℕ, 2^h ≤ M → M ≤ (2^h)^2 → ∀ {k p : ℕ} (X : Approximation F k p),
      10 * (X.size + 1) ≤ M → ∃ t : ℕ, ∀ Y : Approximation F k (Tagged.pins h h),
      let os := List.replicate t (CollapseOracle.tagCall h Y)
      ∃ H : Host F k (d*p) (Sockets os),
        Agrees (independentCopies d X) (tableApprox H.width (exactValue os H)) ∧
          (hostSize H : ℝ) ≤ C*d*((M : ℝ)/(h : ℝ)^a + Fintype.card (Port p X.width))

/-- The exact six conjuncts of the earlier lock. Neither side of the criterion
is an assumption of Statement. -/
def Original : Prop :=
  Normalization ∧
  (∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p →
    HasNonTreeWireMetric (ZMod p) ∧ HasSpectralFlat (ZMod p) 2) ∧
  (∀ (F : Type) [Field F] [Fintype F],
    NonlinearExpanders.SpectralFamily F → CollapseOracle.Descent F) ∧
  (∀ (F : Type) [Field F] [Fintype F],
    NonlinearExpanders.SpectralFamily F → PolynomialDescent F) ∧
  (∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 0 < k →
    HasSpectralFlat F k → HasSpectralFlat F (k+1)) ∧
  (∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p → ∀ D : ℕ, HasSpectralFlat (ZMod p) D)

def r5Eval {F : Type} [Field F] {p : ℕ}
    (h t : ℕ) (N : OAI.ThreeFlat.BitNetwork F p)
    (feed : Fin t → Fin (Tagged.pins h h) → OAI.ThreeFlat.BitSource N.internal p)
    (x : Fin p → Bool) : F :=
  ∑ y, N.weight x y * ∏ i, Tagged.coeff F h h (fun j => (feed i j).read y x)

open OAI.ThreeFlat

def r5Circuit {F : Type} [Field F] {p : ℕ}
    (h : ℕ) (cost : ℝ) (f : (Fin p → Bool) → F) : Prop :=
  ∃ (t : ℕ) (N : BitNetwork F p)
    (feed : Fin t → Fin (Tagged.pins h h) → BitSource N.internal p),
      (∀ x, f x = r5Eval h t N feed x) ∧
      ((N.cells + N.internal + t * Tagged.pins h h : ℕ) : ℝ) ≤ cost

def r5Copies {F : Type} [Field F] {e : ℕ}
    (d : ℕ) (X : BitNetwork F e) (x : Fin (d*e) → Bool) : F :=
  ∏ i : Fin d, X.eval (fun j => x (finProdFinEquiv (i,j)))

/-- Only untyped circuits in the sparse, expensive range are required.
At each height the same replication count works for every size and every network. -/
def r5Sparse (F : Type) [Field F] : Prop :=
  ∃ a C : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 1 ≤ C ∧ ∀ᶠ h : ℕ in atTop,
    ∃ d : ℕ, h^2 ≤ d ∧ (d:ℝ) ≤ C*(h:ℝ)^2 ∧
      ∀ M : ℕ, 2^h ≤ M → M ≤ (2^h)^2 → ∀ {e : ℕ} (X : BitNetwork F e),
      10 * (X.cells + X.internal + e + 1) ≤ M →
      (M:ℝ) * Real.sqrt h < (2:ℝ)^e →
      (M:ℝ)/(h:ℝ)^a + e < ((X.cells + X.internal : ℕ) : ℝ) →
      r5Circuit h (C*d*((M:ℝ)/(h:ℝ)^a + e)) (r5Copies d X)

def SparseObligation : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], NonlinearExpanders.SpectralFamily F → r5Sparse F

def Lookup (h M e : ℕ) : Prop := (2:ℝ)^e ≤ (M:ℝ) * Real.sqrt h

def Guard (a : ℝ) (h M e z : ℕ) : Prop :=
  Lookup h M e ∨ (M:ℝ)/10 ≤ (M:ℝ)/(h:ℝ)^a + e ∨ (z:ℝ) ≤ (M:ℝ)/(h:ℝ)^a + e

def Delivery {F : Type} [Field F] {k p : ℕ} (a C : ℝ) (h d M : ℕ)
    (X : Approximation F k p) : Prop :=
  ∃ t : ℕ, ∀ Y : Approximation F k (Tagged.pins h h),
    let os := List.replicate t (CollapseOracle.tagCall h Y)
    ∃ H : Host F k (d*p) (Sockets os),
      Agrees (independentCopies d X) (tableApprox H.width (exactValue os H)) ∧
        (hostSize H : ℝ) ≤ C*d*((M : ℝ)/(h : ℝ)^a + Fintype.card (Port p X.width))

def Restricted (F : Type) [Field F] : Prop :=
  let a : ℝ := 1/2
  let C : ℝ := 524416
  0 < a ∧ a < 1 ∧ 0 < C ∧ ∀ᶠ h : ℕ in atTop,
    let d := h^2
    0 < d ∧ (d : ℝ) ≤ C * (h : ℝ)^2 ∧
    ∀ M : ℕ, 2^h ≤ M → M ≤ (2^h)^2 → ∀ {k p : ℕ} (X : Approximation F k p),
      10 * (X.size + 1) ≤ M →
      Guard a h M (Fintype.card (Port p X.width)) (X.network.cells + X.network.internal) →
      Delivery a C h d M X

def Statement : Prop :=
  Normalization ∧
  (∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p →
    HasNonTreeWireMetric (ZMod p) ∧ HasSpectralFlat (ZMod p) 2) ∧
  (∀ (F : Type) [Field F] (D : ℕ), D ≤ 2 → HasSpectralFlat F D) ∧
  (∀ (F : Type) [Field F] [Fintype F], Restricted F) ∧
  (Original ↔ SparseObligation)

/-- The audit requires a closed proposition with no universe parameters.
The prime-field assertion makes the same dimension bound available in every universe. -/
def StatementAt.{u} : Prop :=
  Statement ∧ ∀ (F : Type u) [Field F] (D : ℕ), D ≤ 2 → HasSpectralFlat F D

theorem specification.{u} : Statement ↔ StatementAt.{u} := by
  refine ⟨fun s => ⟨s, ?_⟩, fun s => s.1⟩
  intro F _ D le
  exact HasSpectralFlat.of_le le (HasSpectralFlat.of_prime_fields
    (fun p _ => (s.2.1 p (not_crossingBuilt p)).2) F)

/-- A single ternary cell reads the same data port three times. One hidden bit is free.
One catalyst wire exposes both signs, even though this cell never reads them. -/
def trial (F : Type) [Field F] : Approximation F 1 1 where
  width := fun _ => 1
  network :=
    { internal := 1
      cells := 1
      source := fun _ _ =>
        .pin (Fintype.equivFin (Port 1 (fun _ : Fin 1 => 1)) (.inl 0))
      table := fun _ bits => if bits 0 then 1 else 0 }

theorem trialPortCard (F : Type) [Field F] : Fintype.card (Port 1 (trial F).width) = 3 := by
  change Fintype.card (Fin 1 ⊕ ((Σ _ : Fin 1, Fin 1) × Bool)) = 3
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]
  simp

theorem trialSize (F : Type) [Field F] : (trial F).size = 5 := by
  change 1 + 1 + Fintype.card (Port 1 (trial F).width) = 5
  rw [trialPortCard]

theorem trialCoeff (F : Type) [Field F] (b : Bool) :
    (trial F).coeff (fun _ => b) = if b then (2 : F) else 0 := by
  change (∑ _ : Fin 1 → Bool, ∏ _ : Fin 1, if b then (1 : F) else 0) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  cases b <;> norm_num

theorem trialCopies (F : Type) [Field F] :
    (independentCopies 2 (trial F)).coeff (fun _ => true) = (2 : F)^2 := by
  unfold independentCopies
  rw [copies_coeff]
  simp [trialCoeff]

open Far in
/-- Test both side matchings and the crossing, with GLN's actual labelling. -/
def SquarePrice (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ u : Stock (ZMod p) (Fin 4) → ℝ, IsMonotoneAdditiveOnTensorsPrice u ∧
    u (oneBitWire (ZMod p) 0 3) + u (oneBitWire (ZMod p) 1 2) ≤ 1 ∧
    u (oneBitWire (ZMod p) 0 1) + u (oneBitWire (ZMod p) 3 2) ≤ 1 ∧
    1 < u (oneBitWire (ZMod p) 0 2) + u (oneBitWire (ZMod p) 1 3)

def Hyp (p : ℕ) : Prop := p.Prime ∧ ¬ CrossingBuilt p

def Fits (F : Type) [Field F] (M : ℕ) : Prop :=
  2^5 ≤ M ∧ M ≤ (2^5)^2 ∧ 10 * ((trial F).size + 1) ≤ M

/-- Open the public ports of an arbitrary network with an empty list of calls. -/
def emptyHost {F : Type} {k p : ℕ} (X : Approximation F k p) : Host F k p Empty where
  width := X.width
  network := X.network.restrictPins fun i =>
    some (Fintype.equivFin (Port p X.width ⊕ Empty)
      (.inl ((Fintype.equivFin (Port p X.width)).symm i)))

theorem emptyAgreement {F : Type} [Field F] {k p : ℕ} (X : Approximation F k p) :
    Agrees X (tableApprox (emptyHost X).width (exactValue [] (emptyHost X))) ∧
      hostSize (emptyHost X) = X.size := by
  constructor
  · refine ⟨rfl, fun x => ?_⟩
    change Port p X.width → Bool at x
    refine Eq.trans ?_ (tableApprox_coeff (emptyHost X).width (exactValue [] (emptyHost X)) x).symm
    change X.coeff x = ∑ y : Empty → Bool, (emptyHost X).coeff x y * 1
    rw [Fintype.sum_unique]
    refine Eq.trans ?_ (mul_one _).symm
    unfold Approximation.coeff Host.coeff OAI.ThreeFlat.Routing.TypedWiring.value emptyHost
    erw [OAI.ThreeFlat.BitNetwork.restrictPins_eval]
    refine congrArg X.network.eval ?_
    funext i
    simp
  · have card : Fintype.card (Port p X.width ⊕ Empty) = Fintype.card (Port p X.width) := by
      rw [Fintype.card_sum, Fintype.card_empty, Nat.add_zero]
    exact congrArg (fun n => X.network.cells + X.network.internal + n) card

/-- A full instance of the guarded host clause, with the replication fixed to h². -/
def TrialRun (F : Type) [Field F] : Prop :=
  Guard (1/2) 5 60 (Fintype.card (Port 1 (trial F).width))
    ((trial F).network.cells + (trial F).network.internal) ∧
  Delivery (1/2) 524416 5 (5^2) 60 (trial F)

theorem trialRun (F : Type) [Field F] : TrialRun F := by
  constructor
  · right
    right
    change (((1 + 1 : ℕ) : ℝ)) ≤ _
    rw [trialPortCard]
    have h : (0 : ℝ) ≤ 60 / (5 : ℝ)^(1/2:ℝ) := by positivity
    push_cast
    linarith
  · refine ⟨0, fun Y => ?_⟩
    let X := independentCopies (5^2) (trial F)
    refine ⟨emptyHost X, (emptyAgreement X).1, ?_⟩
    change (hostSize (emptyHost X) : ℝ) ≤ _
    rw [(emptyAgreement X).2, show X.size = 125 by
      unfold X
      rw [independentCopies_size, trialSize]
      decide, trialPortCard]
    have h : (0 : ℝ) ≤ 60 / (5 : ℝ)^(1/2:ℝ) := by positivity
    push_cast
    linarith

def NontrivialCase (p : ℕ) [Fact p.Prime] : Prop :=
  SquarePrice p ∧ Fits (ZMod p) 60 ∧ TrialRun (ZMod p) ∧
  (trial (ZMod p)).coeff (fun _ => false) = 0 ∧
  (trial (ZMod p)).coeff (fun _ => true) ≠ 0 ∧
  (independentCopies 2 (trial (ZMod p))).coeff (fun _ => true) = 1

abbrev good : ℕ := 3
abbrev bad : ℕ := 4

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨?_, ?_, trialRun _, trialCoeff _ false, ?_, ?_⟩, Nat.prime_three, not_crossingBuilt 3⟩
  · exact Far.exists_square (K := ZMod 3) (p := 3) (not_crossingBuilt 3)
  · unfold Fits
    rw [trialSize]
    decide
  · rw [trialCoeff]
    decide
  · rw [trialCopies]
    decide

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := fun h => (by decide : ¬ Nat.Prime 4) h.1

example : ¬ Hyp bad := excluded

/-- A budget one below the exact threshold fails. Counting just one hidden history
also gives the wrong coefficient on the exposed all-true assignment. -/
theorem excludedNetwork :
    ¬ Fits (ZMod 3) 59 ∧
    ¬ Agrees (trial (ZMod 3)) (tableApprox (p := 1) (trial (ZMod 3)).width (fun _ => 1)) := by
  constructor
  · unfold Fits
    rw [trialSize]
    decide
  · rintro ⟨_, same⟩
    have eq : (trial (ZMod 3)).coeff (fun _ => true) = 1 :=
      (same (fun _ => true)).trans (tableApprox_coeff (p := 1) (trial (ZMod 3)).width
        (fun _ => (1 : ZMod 3)) (fun _ => true))
    rw [trialCoeff] at eq
    exact (by decide : (2 : ZMod 3) ≠ 1) eq

example : ¬ Fits (ZMod 3) 59 := excludedNetwork.1

theorem primeBoundary :
    Hyp 2 ∧ SquarePrice 2 ∧ Fits (ZMod 2) 60 ∧ 10 * ((trial (ZMod 2)).size + 1) = 60 ∧
      (trial (ZMod 2)).coeff (fun _ => true) = 0 ∧
      (independentCopies 2 (trial (ZMod 2))).coeff (fun _ => true) = 0 := by
  refine ⟨⟨Nat.prime_two, not_crossingBuilt 2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact Far.exists_square (K := ZMod 2) (p := 2) (not_crossingBuilt 2)
  · unfold Fits
    rw [trialSize]
    decide
  · rw [trialSize]
  · rw [trialCoeff]
    decide
  · rw [trialCopies]
    decide

example : Hyp 2 ∧ (trial (ZMod 2)).coeff (fun _ => true) = 0 :=
  ⟨primeBoundary.1, primeBoundary.2.2.2.2.1⟩

/-- This legal input has e = 260, z = M/16 + e + 1. At h = 256 the two
other guards fail strictly. No asymptotic threshold is assumed here. -/
def edgeInput : Approximation (ZMod 3) 0 260 where
  width := fun _ => 0
  network :=
    { internal := 0
      cells := 2^252 + 261
      source := fun _ _ =>
        .pin (Fintype.equivFin (Port 260 (fun _ : Fin 0 => 0)) (.inl 0))
      table := fun _ bits => if bits 0 then 1 else 0 }

theorem boundary :
    let h : ℕ := 256
    let M : ℕ := 2^256
    let e := Fintype.card (Port 260 edgeInput.width)
    let z := edgeInput.network.cells + edgeInput.network.internal
    let s := (M:ℝ)/(h:ℝ)^(1/2:ℝ) + e
    (2^h ≤ M ∧ M ≤ (2^h)^2 ∧ 10 * (edgeInput.size + 1) ≤ M) ∧
      (2:ℝ)^e = (M:ℝ)*Real.sqrt h ∧ s < (M:ℝ)/10 ∧ s < z ∧ Guard (1/2) h M e z := by
  intro h M e z s
  have he : e = 260 := by
    change Fintype.card (Fin 260 ⊕ ((Σ _ : Fin 0, Fin 0) × Bool)) = 260
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]
    simp
  have hz : z = 2^252 + 261 := rfl
  have hs : Real.sqrt (h:ℝ) = 16 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    norm_num [h]
  have eq : (2:ℝ)^e = (M:ℝ)*Real.sqrt h := by
    rw [he, hs, show (260:ℕ) = 256 + 4 from rfl, pow_add]
    norm_num [M]
  refine ⟨?_, eq, ?_, ?_, Or.inl eq.le⟩
  · change 2^h ≤ M ∧ M ≤ (2^h)^2 ∧ 10 * (z + e + 1) ≤ M
    rw [he, hz]
    decide
  · unfold s
    rw [← Real.sqrt_eq_rpow, hs, he]
    norm_num [M]
  · unfold s
    rw [← Real.sqrt_eq_rpow, hs, he, hz]
    norm_num [M]

example : Guard (1/2) 256 (2^256) (Fintype.card (Port 260 edgeInput.width))
    (edgeInput.network.cells + edgeInput.network.internal) := boundary.2.2.2.2

/-- Two labelled copies on the six public ports, with zero calls. -/
def trialBatch : Approximation (ZMod 3) 1 (2*1) := independentCopies 2 (trial (ZMod 3))

def trialHost : Host (ZMod 3) 1 (2*1) Empty := emptyHost trialBatch

theorem trialAgreement :
    Agrees trialBatch (tableApprox trialHost.width (exactValue [] trialHost)) ∧
      hostSize trialHost = 10 := by
  refine ⟨(emptyAgreement trialBatch).1, (emptyAgreement trialBatch).2.trans ?_⟩
  rw [trialBatch, independentCopies_size, trialSize]

example : ∀ Y : Approximation (ZMod 3) 1 (Tagged.pins 5 5),
    let os := List.replicate 0 (CollapseOracle.tagCall 5 Y)
    ∃ H : Host (ZMod 3) 1 (2*1) (Sockets os),
      Agrees (independentCopies 2 (trial (ZMod 3))) (tableApprox H.width (exactValue os H)) ∧
      (hostSize H : ℝ) ≤ 2 * 2 * ((60 : ℝ) / (5 : ℝ)^((1 : ℝ)/2) +
        Fintype.card (Port 1 (trial (ZMod 3)).width)) := by
  intro Y os
  refine ⟨trialHost, trialAgreement.1, ?_⟩
  change (hostSize trialHost : ℝ) ≤ _
  rw [trialAgreement.2, trialPortCard]
  have h : (0 : ℝ) ≤ 60 / (5 : ℝ)^((1 : ℝ)/2) := by positivity
  linarith

section TagControl

open TaggedShorterPair OAI.ThreeFlat.Routing

/-- Thirty-two equal payloads. Only the exposed address bits distinguish the rows. -/
def slotBits (σ : Tagged.Row 5 → Tagged.Row 5) : Fin (Tagged.pins 5 5) ⊕ Empty → Bool :=
  Sum.elim (callInput (encode σ) (fun _ _ _ => false)) Empty.elim

/-- One exact call uses all 480 sockets, independently of the supplied implementation. -/
theorem slotTest (Y : Approximation (ZMod 3) 1 (Tagged.pins 5 5)) :
    Fintype.card (Sockets [CollapseOracle.tagCall 5 Y]) = 480 ∧
    exactWeight [CollapseOracle.tagCall 5 Y] (slotBits id) = 1 ∧
    exactWeight [CollapseOracle.tagCall 5 Y] (slotBits (fun _ => 0)) = 0 := by
  have read (σ : Tagged.Row 5 → Tagged.Row 5) :
      exactWeight [CollapseOracle.tagCall 5 Y] (slotBits σ) =
        taggedSwitch (ZMod 3) σ (fun _ => fun _ : Fin 5 => false) (fun _ => fun _ : Fin 5 => false) := by
    change Tagged.coeff (ZMod 3) 5 5 (callInput (encode σ) (fun _ _ _ => false)) * 1 = _
    rw [mul_one, coeff_callInput, decode_encode]
  refine ⟨?_, ?_, ?_⟩
  · change Fintype.card (Fin (Tagged.pins 5 5) ⊕ Empty) = 480
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    rfl
  · rw [read, taggedSwitch, ite_eq_left]
    exact ⟨Function.bijective_id, fun _ => rfl⟩
  · rw [read, taggedSwitch, ite_eq_right]
    intro h
    exact (by decide : (0 : Tagged.Row 5) ≠ 1) (h.1.1 rfl)

example : ∃ Y : Approximation (ZMod 3) 1 (Tagged.pins 5 5),
    (∀ x, Y.coeff x = 0) ∧ exactWeight [CollapseOracle.tagCall 5 Y] (slotBits id) = 1 := by
  let Y : Approximation (ZMod 3) 1 (Tagged.pins 5 5) := tableApprox (fun _ => 0) (fun _ => 0)
  exact ⟨Y, fun x => tableApprox_coeff _ _ x, (slotTest Y).2.1⟩

end TagControl

example (s : Statement) : HasSpectralFlat (ZMod 2) 0 := s.2.2.1 _ 0 (by decide)
example (s : Statement) : HasSpectralFlat (ZMod 2) 2 := s.2.2.1 _ 2 le_rfl

/-- Install a supplied tag in the actual host returned by restricted descent. -/
def Installed (F : Type) [Field F] : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ M : ℕ, 2^h ≤ M → M ≤ (2^h)^2 →
    ∀ {k p : ℕ} (X : Approximation F k p), 10 * (X.size + 1) ≤ M →
    Guard (1/2) h M (Fintype.card (Port p X.width)) (X.network.cells + X.network.internal) →
    ∃ t : ℕ, ∀ Y : Approximation F k (Tagged.pins h h),
    let d := h^2
    let os := List.replicate t (CollapseOracle.tagCall h Y)
    ∃ H : Host F k (d*p) (Sockets os),
      (hostSize H : ℝ) ≤ 524416*d*((M:ℝ)/(h:ℝ)^(1/2:ℝ) + Fintype.card (Port p X.width)) ∧
      t * Tagged.pins h h ≤ hostSize H ∧
      ∀ (f : (Fin p → Bool) → F) (D S : ℝ), 0 < k → 0 ≤ D → X.PointwiseGap f D →
        Y.Gap (Tagged.coeff F h h) S →
        (install os H).PointwiseGap (CorrectionFrame.dataProduct d f) (min (D-2*k*d) S - 2*k*t) ∧
        (install os H).size + t * Tagged.pins h h = hostSize H + t * Y.size

theorem installRestricted (F : Type) [Field F] (r : Restricted F) : Installed F := by
  filter_upwards [r.2.2.2] with h goodHeight
  intro M lo hi k p X fit ok
  obtain ⟨t, useHost⟩ := goodHeight.2.2 M lo hi X fit ok
  refine ⟨t, fun Y => ?_⟩
  obtain ⟨H, agree, cost⟩ := useHost Y
  exact ⟨H, cost, CollapseOracle.incidences (CollapseOracle.tagCall h Y) t H,
    fun f _ _ hk hd gap tag => CollapseOracle.install_tags h (h^2) t Y X f hk hd gap tag H agree⟩

theorem cofinal (s : Original) : UnboundedPrimeFieldFlats :=
  UnboundedPrimeFieldFlats.of_all fun p _ D _ => s.2.2.2.2.2 p (not_crossingBuilt p) D

/-- Use the oracle at the field and family supplied, with the actual cheap-tag interface. -/
theorem collapse (s : Original) (F : Type) [Field F] [Fintype F]
    (family : NonlinearExpanders.SpectralFamily F) (m : ℕ)
    (cheap : ∀ r : ℝ, 0 < r → Tagged.Feasible F (m+1) 1 r) :
    HasPointwiseCollapse F (m+1) :=
  CollapseOracle.pointwise_collapse m (s.2.2.1 F family) cheap

/-- Both transfers use the same cofinal prime-field theorem. Only the graph branch
passes to the algebraic closure of the prime subfield. -/
theorem r7 (s : Original) (F : Type*) [Field F] :
    (VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F) ∧
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ formalOmega F 1 1 1 ∧
    (1097 : ℝ) / 500 < formalOmega F 1 1 1 := by
  have U := cofinal s
  have hom : AllHomogeneousFlats (AlgebraicClosure (⊥ : Subfield F)) := by
    apply allHomogeneousFlats_of_flats
    intro d _
    apply HasSpectralFlat.of_prime_fields _ (AlgebraicClosure (⊥ : Subfield F))
    intro p _
    obtain ⟨n, flat, large⟩ := ((U p).and_eventually (eventually_ge_atTop d)).exists
    exact HasSpectralFlat.of_le large flat
  obtain ⟨⟨abp, formula, _⟩, ⟨circuit, treeABP, _⟩⟩ := graph_witness_bounds F hom
  obtain ⟨vnp, gridVP, _⟩ := grid_witness_of_flats F hom
  have sep := strict_inclusions_of_witnesses F
    ⟨PolynomialFamily.ofFamily (contractionFamily F IncidenceGraph.path), abp, formula⟩
    ⟨PolynomialFamily.ofFamily (contractionFamily F completeBinaryTrees), circuit, treeABP⟩
    ⟨PolynomialFamily.ofFamily (contractionFamily F SquareGrid.graph), vnp, gridVP⟩
  have test := gaussianMatrixTest_of_prime_fields
    (fun p _ => gaussianMatrixTest_of_unbounded_flats (ZMod p) (U p)) F
  have square := (matrix_exponent_inequalities F test).2.1
  exact ⟨sep, square, gaussianSquareExponent_gt_2194.trans_le square⟩

def OriginalConsumer : Prop :=
  UnboundedPrimeFieldFlats ∧
  (∀ (F : Type) [Field F] [Fintype F], NonlinearExpanders.SpectralFamily F →
    ∀ m : ℕ, (∀ r : ℝ, 0 < r → Tagged.Feasible F (m+1) 1 r) → HasPointwiseCollapse F (m+1)) ∧
  (∀ (F : Type) [Field F],
    (VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F) ∧
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ formalOmega F 1 1 1 ∧
    (1097 : ℝ) / 500 < formalOmega F 1 1 1)

theorem originalAdapter : Original → OriginalConsumer := fun s => ⟨cofinal s, collapse s, r7 s⟩

open Far SiteTensor in
def Consumer : Prop :=
  (∀ (K I : Type) [Field K] [Fintype I] [DecidableEq I] [Nonempty I], 2 ≤ Fintype.card I →
    ∀ u : Stock K I → ℝ, IsMonotoneAdditiveOnTensorsPrice u → binaryScale u ≠ 0 →
      ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop), ∀ T : Raw.{0} I K,
        (φ.val (ofRaw T) : ℝ) = rawValue u T ∧ (T.coeff ≠ 0 → 1 ≤ φ.val (ofRaw T))) ∧
  (∀ (p : ℕ) [Fact p.Prime], ∃ P : SpectralPlacementPrices (ZMod p) (EuclideanSpace ℝ (Fin 2)),
    ∀ {I : Type} [Fintype I] (T : Raw.{0} I (ZMod p)), ConvexOn ℝ Set.univ (P.price T)) ∧
  (∀ (F : Type) [Field F] [Fintype F], Installed F) ∧
  (SparseObligation → OriginalConsumer)

theorem adapter : Statement → Consumer := by
  intro s
  refine ⟨?_, fun p _ => exists_jointly_convex_spectral_plane (s.2.1 p (not_crossingBuilt p)).1,
    fun F _ _ => installRestricted F (s.2.2.2.1 F),
    fun sparse => originalAdapter (s.2.2.2.2.mpr sparse)⟩
  intro K I _ _ _ _ hi u hu scale
  obtain ⟨φ, value⟩ := ((s.1 K I hi).1 u hu).2 scale
  exact ⟨φ, fun T => ⟨value T, SiteTensor.one_le_raw_spectralValue φ T⟩⟩

end
end Frozen
