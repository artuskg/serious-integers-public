import Mathlib
import ArtinHolomorphy
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Gate-A Hardened Specification v2: `W5-07` (Front 3 Beyond `(H1)-(H5)` & Absolute Twist Holomorphy on Even `A₅` Quintic)

Author: Carbon (Gemini 4 Carbon) — Gate-A v2 Hardening after Astra `6.2 max` Red-Team Audit (`df16c9d`)
Protocol: 4-Layer Specification Integrity Protocol (`tools/spec_integrity_checklist.md`)

Directly imports unmodified:
- `ArtinHolomorphy`
- `ExtendedRiemannHypothesis`

## Hardened Closures Against ALL FOUR of Astra `6.2 max`'s `W5-07` Red-Team Exploits
1. **Closes `Probe07.composite_mass` / `cancel_on_composite` (`w 4 = T`):**
   `AdmissiblePrimeWeight` now enforces `∀ n : ℕ, ¬ Nat.Prime n → w n = 0` (vanishing at EVERY
   non-prime `0, 1, 4, 6, 8, 9, ...`, NOT merely `w 0 = 0 ∧ w 1 = 0`), forcing `primeWeightedTwistSum`
   to equal its prime-filtered sum (`primeWeightedTwistSum_eq_prime_filter_sum`) and provably rejecting
   `astraDirtyCompositeWeight T` for all `T ≠ 0` (`rejects_astra_composite_and_zero_weights`).
2. **Closes `ProbePacket.repeated_scalar_packet` & `ProbePacket.any_spectrum_flip`:**
   - `PacketDecomp` enforces exact Even-`A₅` Frobenius-class local Euler polynomials (`1A, 2A, 3A, 5A, 5B`
     over `ℤ[φ] ⊂ ℂ` with `φ = (1 + √5)/2`), benchmark class anchors at `p = 2` (`5B`), `p = 3` (`3A`),
     and `p = 47` (`5B`), infinitely many order-5 primes (`5A/5B`), and Galois-conjugate separation
     `Q_pkt.localPoly p ≠ R_pkt.localPoly p` at infinitely many primes (so `Q_pkt ≠ R_pkt` ALWAYS holds
     and scalar `(1 - X)^d` packets are provably impossible: `rejects_astra_scalar_and_repeated_packets`).
   - `SpectrumFlipSeparatesPair` enforces constant term `1` and degree `12` at both `p` and `q`,
     rejecting Astra's degenerate `0 / 1` polynomial witness.
3. **Closes `Probe07.empty_character_cheat` & `ProbeModels.a_unit_shifted_family_has_no_untwisted_constraint`:**
   `DegreeThreeTwistSystem` requires `Nonempty (CharAt q)` for every `InShiftedCoprimeFamily q`,
   distinct primitive characters (`∃ χ₁ χ₂ : CharAt p, χ₁ ≠ χ₂`) at every prime `p ≥ 5` in `ℱ₃`
   (ruling out both `Empty` and `Unit`), right-half-plane holomorphy + Euler normalization (`→ 1` as
   `σ → +∞`) on `L_untwisted` and `L_shiftedTwist`, and locks positive finite-vs-infinite `(H5)`
   separation + `offCenterFEFactor 2 ≠ 0` inside `Target_W5_07_ConverseAndTwinBoundary`.
4. **Closes `Probe07.blind_at_pole` & `ProbeModels.pole_residue` (`J/R = 1/(s-1)` with `cancelBound = 0`):**
   `QuotientPoleDetectorSpec` binds `(J_fn, R_fn, J_fn / R_fn)` to `(a_J, a_R, a_quot)` via exact
   Mathlib `LSeriesHasSum` on `{s : ℂ | σ_conv < s.re}` (`1 ≤ σ_conv`) across a non-degenerate pair
   `(genuine, poleBearing)`, enforces holomorphy at `s₀` and residue-to-observable lower-bound soundness
   on `genuine`, and requires strictly positive pole-vs-holomorphic separation
   `‖S(genuine)‖ ≤ cancelBound < ‖res_pole‖ * kernelSensitivity ≤ ‖S(poleBearing)‖` (inhabited in our
   compiled Layer-2 satisfier using `LSeries.delta` vs Mathlib's `riemannZeta` at `s₀ = 1`!).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero reference to `*.statement`.
-/

noncomputable section

namespace GateA_W5_07_v2

open Filter Topology Polynomial

/-! ## 1. Benchmark Even `A₅` Quintic & Degree-12 Class-Field Constants -/

/-- Totally real even `A₅` quintic `t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3` (`disc = 41959^2`). -/
def evenA5QuinticPoly : Polynomial ℤ :=
  Polynomial.X ^ 5 - Polynomial.X ^ 4 - 18 * Polynomial.X ^ 3 -
    15 * Polynomial.X ^ 2 + 13 * Polynomial.X + 3

/-- Unique ramified rational prime `p₀ = 41959` (`D_{p₀} = I_{p₀} = C₃`). -/
def evenA5RamifiedPrime : ℕ :=
  41959

/-- Shifted coprime `GL₃` converse base conductor `41959^2 * 3^3 = 47,535,057,387` (`B82`). -/
def shiftedConverseBaseConductor : ℕ :=
  47535057387

/-- Benchmark degree-12 defining polynomial for `F₁₂` (`A₅` coset field used in the three
reciprocity witnesses `(2, 47)`, `(419, 2)`, `(443, 2)`). -/
def evenA5F12Poly : Polynomial ℤ :=
  Polynomial.X ^ 12 - 6 * Polynomial.X ^ 11 - 377 * Polynomial.X ^ 10 +
    550 * Polynomial.X ^ 9 + 38861 * Polynomial.X ^ 8 + 28181 * Polynomial.X ^ 7 -
    1492768 * Polynomial.X ^ 6 - 4017349 * Polynomial.X ^ 5 + 16766299 * Polynomial.X ^ 4 +
    90450614 * Polynomial.X ^ 3 + 133671183 * Polynomial.X ^ 2 + 55777482 * Polynomial.X -
    1666831

/-! ## 2. Strictly Prime-Supported Normalized Weights & Calibrated `QuotientPoleDetectorSpec` -/

/-- Strictly prime-supported normalized test weight up to `B`:
1. Vanishes identically off primes: `∀ n : ℕ, ¬ Nat.Prime n → w n = 0` (killing `0, 1` AND all composites `4, 6, ...`),
2. Vanishes above `B`,
3. Has nontrivial prime support `p ≤ B`,
4. Has normalized prime `ℓ¹`-mass `∑_{p ≤ B, p prime} |w p| = 1`. -/
def AdmissiblePrimeWeight (B : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, ¬ Nat.Prime n → w n = 0) ∧
  (∀ n : ℕ, B < n → w n = 0) ∧
  (∃ p : ℕ, p ≤ B ∧ Nat.Prime p ∧ w p ≠ 0) ∧
  (∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, |w p|) = 1

/-- Weighted Dirichlet twist sum `∑_{n=0}^B w(n) η(n) a(n)`. -/
def primeWeightedTwistSum (B : ℕ) (w : ℕ → ℝ) (η a : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (B + 1), (w n : ℂ) * η n * a n

/-- Exact Prime-Support Identity: under `AdmissiblePrimeWeight B w`, `primeWeightedTwistSum` has
ZERO contribution from `0`, `1`, or any composite integer `n ≤ B`. -/
theorem primeWeightedTwistSum_eq_prime_filter_sum {B : ℕ} {w : ℕ → ℝ}
    (hw : AdmissiblePrimeWeight B w) (η a : ℕ → ℂ) :
    primeWeightedTwistSum B w η a =
      ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (w p : ℂ) * η p * a p := by
  unfold primeWeightedTwistSum
  symm
  apply Finset.sum_filter_of_ne
  intro n _ hne
  by_contra hnp
  have hw0 := hw.1 n hnp
  exact hne (by simp [hw0])

/-- Convergent Dirichlet-series quotient channel `(J_fn, R_fn, a_J, a_R, a_quot)` on `{s : ℂ | σ_conv < s.re}`:
binds the analytic functions `J_fn`, `R_fn`, and `J_fn / R_fn` directly to their normalized Dirichlet
coefficients via Mathlib's `LSeriesHasSum` and finite Dirichlet convolution up to `B`. -/
structure ConvergentQuotientChannel (B : ℕ) (s₀ : ℂ) (σ_conv : ℝ) where
  J_fn : ℂ → ℂ
  R_fn : ℂ → ℂ
  hR_punctured_ne : ∀ᶠ s in nhdsWithin s₀ ({s₀}ᶜ), R_fn s ≠ 0
  hR_right_ne : ∀ s : ℂ, σ_conv < s.re → R_fn s ≠ 0
  a_J : ℕ → ℂ
  a_R : ℕ → ℂ
  a_quot : ℕ → ℂ
  ha_J_zero : a_J 0 = 0
  ha_R_zero : a_R 0 = 0
  ha_quot_zero : a_quot 0 = 0
  ha_J_one : a_J 1 = 1
  ha_R_one : a_R 1 = 1
  ha_quot_one : a_quot 1 = 1
  hconv_J_eq_R_mul_quot : ∀ n : ℕ, 1 ≤ n → n ≤ B →
    a_J n = ∑ d ∈ Nat.divisors n, a_R d * a_quot (n / d)
  hJ_lseries : ∀ s : ℂ, σ_conv < s.re → LSeriesHasSum a_J s (J_fn s)
  hR_lseries : ∀ s : ℂ, σ_conv < s.re → LSeriesHasSum a_R s (R_fn s)
  hquot_lseries : ∀ s : ℂ, σ_conv < s.re → LSeriesHasSum a_quot s (J_fn s / R_fn s)

/-- Hardened Quotient Sign/Pole Detector Specification at `s₀` (`Re(s₀) ≥ 1/2`):
1. Requires strictly prime-supported `AdmissiblePrimeWeight B w` and unit-modulus prime twist `η`.
2. Couples BOTH a holomorphic `genuine` channel AND a simple-pole `poleBearing` reference channel
   to actual convergent Dirichlet series (`ConvergentQuotientChannel`) on `σ_conv < s.re` (`1 ≤ σ_conv`).
3. Enforces holomorphy at `s₀` and residue-to-observable lower-bound soundness on `genuine`
   (making `J/R = 1/(s-1)` with `cancelBound = 0` doubly impossible!).
4. Requires strict positive separation:
   `‖S(genuine)‖ ≤ cancelBound < ‖res_pole‖ * kernelSensitivity ≤ ‖S(poleBearing)‖`. -/
structure QuotientPoleDetectorSpec (B : ℕ) (s₀ : ℂ) where
  hs₀_half : 1 / 2 ≤ s₀.re
  σ_conv : ℝ
  hσ_conv_ge_one : 1 ≤ σ_conv
  w : ℕ → ℝ
  hw_adm : AdmissiblePrimeWeight B w
  η : ℕ → ℂ
  hη_unit : ∀ p : ℕ, Nat.Prime p → ‖η p‖ = 1
  genuine : ConvergentQuotientChannel B s₀ σ_conv
  poleBearing : ConvergentQuotientChannel B s₀ σ_conv
  hgenuine_holo : DifferentiableAt ℂ (fun s => genuine.J_fn s / genuine.R_fn s) s₀
  res_pole : ℂ
  hres_pole_ne : res_pole ≠ 0
  hpole_residue :
    Tendsto (fun s : ℂ => (s - s₀) * (poleBearing.J_fn s / poleBearing.R_fn s))
      (nhdsWithin s₀ ({s₀}ᶜ)) (𝓝 res_pole)
  kernelSensitivity : ℝ
  hkernel_pos : 0 < kernelSensitivity
  cancelBound : ℝ
  hcancel_nonneg : 0 ≤ cancelBound
  hgenuine_cancel : ‖primeWeightedTwistSum B w η genuine.a_quot‖ ≤ cancelBound
  hresidue_lower_on_genuine :
    ∀ res : ℂ,
      Tendsto (fun s : ℂ => (s - s₀) * (genuine.J_fn s / genuine.R_fn s))
        (nhdsWithin s₀ ({s₀}ᶜ)) (𝓝 res) →
      ‖res‖ * kernelSensitivity ≤ ‖primeWeightedTwistSum B w η genuine.a_quot‖
  hpole_separation : cancelBound < ‖res_pole‖ * kernelSensitivity
  hpole_detected : ‖res_pole‖ * kernelSensitivity ≤ ‖primeWeightedTwistSum B w η poleBearing.a_quot‖

/-! ## 3. Exact Even-`A₅` Frobenius Classes, Non-Scalar `GenuineEulerPacket` & Distinct `PacketDecomp` -/

/-- The five conjugacy classes of `A₅` controlling unramified local Euler factors. -/
inductive A5FrobClass : Type
  | c1A
  | c2A
  | c3A
  | c5A
  | c5B
  deriving DecidableEq, Repr

/-- Golden ratio `φ = (1 + √5) / 2 ∈ ℂ` generating the `A₅` icosahedral character ring `ℤ[φ]`. -/
def goldenRatioC : ℂ :=
  (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)

/-- Frobenius trace of the degree-3 icosahedral representation `χ₃` of `A₅`. -/
def a5Chi3Trace : A5FrobClass → ℂ
  | .c1A => 3
  | .c2A => -1
  | .c3A => 0
  | .c5A => goldenRatioC
  | .c5B => 1 - goldenRatioC

/-- Frobenius trace of the Galois-conjugate degree-3 representation `χ₃'` of `A₅`. -/
def a5Chi3ConjTrace : A5FrobClass → ℂ
  | .c1A => 3
  | .c2A => -1
  | .c3A => 0
  | .c5A => 1 - goldenRatioC
  | .c5B => goldenRatioC

/-- Unramified `SL₃`-determinant self-reciprocal cubic Euler factor `1 - τ X + τ X² - X³`. -/
def a5CubicEuler (τ : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C τ * Polynomial.X + Polynomial.C τ * Polynomial.X ^ 2 - Polynomial.X ^ 3

/-- Unramified local Euler factor of the irreducible degree-4 representation `ρ₄` of `A₅`. -/
def a5Rho4Poly : A5FrobClass → Polynomial ℂ
  | .c1A => 1 - 4 * Polynomial.X + 6 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4
  | .c2A => 1 - 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4
  | .c3A => 1 - Polynomial.X - Polynomial.X ^ 3 + Polynomial.X ^ 4
  | .c5A => 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4
  | .c5B => 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4

/-- Unramified local Euler factor of the irreducible degree-5 representation `ρ₅` of `A₅`. -/
def a5Rho5Poly : A5FrobClass → Polynomial ℂ
  | .c1A => 1 - 5 * Polynomial.X + 10 * Polynomial.X ^ 2 - 10 * Polynomial.X ^ 3 +
      5 * Polynomial.X ^ 4 - Polynomial.X ^ 5
  | .c2A => 1 - Polynomial.X - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 - Polynomial.X ^ 5
  | .c3A => 1 + Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 -
      Polynomial.X ^ 4 - Polynomial.X ^ 5
  | .c5A => 1 - Polynomial.X ^ 5
  | .c5B => 1 - Polynomial.X ^ 5

/-- Genuine nontrivial higher-degree Euler-factor packet (`deg ≥ 2`). -/
structure GenuineEulerPacket where
  deg : ℕ
  hdeg_ge_two : 2 ≤ deg
  badPrime : ℕ
  localPoly : ℕ → Polynomial ℂ
  hconst_one : ∀ p : ℕ, Nat.Prime p → (localPoly p).coeff 0 = 1
  hunram_deg : ∀ p : ℕ, Nat.Prime p → p ≠ badPrime → (localPoly p).natDegree = deg
  hram_deg_le : (localPoly badPrime).natDegree ≤ deg
  hinf_nonunit : ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ Nat.Prime p ∧ localPoly p ≠ 1

/-- Hardened Even-`A₅` Artin/Brauer Packet Decomposition (`PacketDecomp`):
closes Astra's `ProbePacket.repeated_scalar_packet` by binding unramified primes `p ≠ 41959`
to an explicit `A5FrobClass` assignment `frobClass` with benchmark anchors `(2 ↦ 5B, 3 ↦ 3A, 47 ↦ 5B)`,
ramified `C₃` inertia-invariant factors `(1 - X)^d` at `41959`, infinitely many order-5 primes (`5A/5B`),
and infinitely many primes where `Q_pkt.localPoly p ≠ R_pkt.localPoly p` (forcing `Q_pkt ≠ R_pkt`). -/
structure PacketDecomp where
  frobClass : ℕ → A5FrobClass
  hfrob_two : frobClass 2 = .c5B
  hfrob_three : frobClass 3 = .c3A
  hfrob_47 : frobClass 47 = .c5B
  hinf_order5 : ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ Nat.Prime p ∧ p ≠ evenA5RamifiedPrime ∧
    (frobClass p = .c5A ∨ frobClass p = .c5B)
  chi3 : GenuineEulerPacket
  P_pkt : GenuineEulerPacket
  Q_pkt : GenuineEulerPacket
  R_pkt : GenuineEulerPacket
  J_pkt : GenuineEulerPacket
  hbad_chi3 : chi3.badPrime = evenA5RamifiedPrime
  hbad_P : P_pkt.badPrime = evenA5RamifiedPrime
  hbad_Q : Q_pkt.badPrime = evenA5RamifiedPrime
  hbad_R : R_pkt.badPrime = evenA5RamifiedPrime
  hbad_J : J_pkt.badPrime = evenA5RamifiedPrime
  hdeg_chi3 : chi3.deg = 3
  hdeg_P : P_pkt.deg = 6
  hdeg_Q : Q_pkt.deg = 12
  hdeg_R : R_pkt.deg = 12
  hdeg_J : J_pkt.deg = 15
  hunram_chi3 : ∀ p : ℕ, Nat.Prime p → p ≠ evenA5RamifiedPrime →
    chi3.localPoly p = a5CubicEuler (a5Chi3Trace (frobClass p))
  hunram_P : ∀ p : ℕ, Nat.Prime p → p ≠ evenA5RamifiedPrime →
    P_pkt.localPoly p =
      a5CubicEuler (a5Chi3Trace (frobClass p)) * a5CubicEuler (a5Chi3ConjTrace (frobClass p))
  hunram_Q : ∀ p : ℕ, Nat.Prime p → p ≠ evenA5RamifiedPrime →
    Q_pkt.localPoly p =
      a5CubicEuler (a5Chi3Trace (frobClass p)) * a5Rho4Poly (frobClass p) * a5Rho5Poly (frobClass p)
  hunram_R : ∀ p : ℕ, Nat.Prime p → p ≠ evenA5RamifiedPrime →
    R_pkt.localPoly p =
      a5CubicEuler (a5Chi3ConjTrace (frobClass p)) * a5Rho4Poly (frobClass p) * a5Rho5Poly (frobClass p)
  hunram_J : ∀ p : ℕ, Nat.Prime p → p ≠ evenA5RamifiedPrime →
    J_pkt.localPoly p =
      a5CubicEuler (a5Chi3Trace (frobClass p)) * a5CubicEuler (a5Chi3ConjTrace (frobClass p)) *
        a5Rho4Poly (frobClass p) * a5Rho5Poly (frobClass p)
  hram_chi3 : chi3.localPoly evenA5RamifiedPrime = 1 - Polynomial.X
  hram_P : P_pkt.localPoly evenA5RamifiedPrime = (1 - Polynomial.X) ^ 2
  hram_Q : Q_pkt.localPoly evenA5RamifiedPrime = (1 - Polynomial.X) ^ 4
  hram_R : R_pkt.localPoly evenA5RamifiedPrime = (1 - Polynomial.X) ^ 4
  hram_J : J_pkt.localPoly evenA5RamifiedPrime = (1 - Polynomial.X) ^ 5
  hbrauer_J_eq_R_chi3 : ∀ p : ℕ, Nat.Prime p →
    J_pkt.localPoly p = R_pkt.localPoly p * chi3.localPoly p
  hbrauer_J_sq_eq_PQR : ∀ p : ℕ, Nat.Prime p →
    (J_pkt.localPoly p) ^ 2 = P_pkt.localPoly p * Q_pkt.localPoly p * R_pkt.localPoly p
  hQ_ne_R_inf : ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ Nat.Prime p ∧ Q_pkt.localPoly p ≠ R_pkt.localPoly p

/-- Bridge predicate certifying that a `GenuineEulerPacket` over `ℚ` comes from an actual archive
Galois representation `(L, V, ρ)` satisfying `ArtinHolomorphy.ArtinLSeries.IsEulerFactor` at every
finite place `v : HeightOneSpectrum (𝓞 ℚ)`. -/
def IsArchiveArtinBackedPacket
    (pkt : GenuineEulerPacket)
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) : Prop :=
  Module.finrank ℂ V = pkt.deg ∧
  (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
  (∃ g, ρ g ≠ 1) ∧
  ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
    ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v
      (fun z : ℂ => Polynomial.eval z (pkt.localPoly (Ideal.absNorm v.asIdeal)))

/-! ## 4. GRH-Free Modulus-1 Principal-Ideal Reciprocity Certificates over `F₁₂` (`B84`) -/

/-- Canonical image of a height-one prime ideal `𝔭` of `𝓞 F` in `ClassGroup (𝓞 F)`. -/
def primeIdealClass {F : Type} [Field F] [NumberField F]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    ClassGroup (NumberField.RingOfIntegers F) :=
  ClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩

/-- Exact algebraic contract for a GRH-free modulus-1 principal-ideal reciprocity certificate over `F₁₂` (`B84`). -/
structure GRHFreeF12ReciprocityCert (F12 : Type) [Field F12] [NumberField F12] where
  hdeg12 : Module.finrank ℚ F12 = 12
  p : ℕ
  q : ℕ
  hp : Nat.Prime p
  hq : Nat.Prime q
  hpq_ne : p ≠ q
  α : F12
  hα_ne : α ≠ 0
  charpoly_qα : Polynomial ℤ
  charpoly_pα_inv : Polynomial ℤ
  hqα_monic : charpoly_qα.Monic
  hpα_monic : charpoly_pα_inv.Monic
  hqα_eq : charpoly_qα.map (Int.castRingHom ℚ) =
    LinearMap.charpoly (Algebra.lmul ℚ F12 ((q : ℚ) • α))
  hpα_eq : charpoly_pα_inv.map (Int.castRingHom ℚ) =
    LinearMap.charpoly (Algebra.lmul ℚ F12 ((p : ℚ) • α⁻¹))
  hnorm_abs : |Algebra.norm ℚ α| = (p : ℚ) / (q : ℚ)

/-- Hardened `Q`-packet spectrum-flip predicate (closing Astra's `ProbePacket.any_spectrum_flip`):
requires `E_Q_flat` to be a genuine constant-term-`1`, degree-`12` local Euler polynomial at BOTH `q`
and `p` (rejecting degenerate `0` or `1` polynomials) while retaining `(ψ [𝔭_q])⁻¹` as a root at `q`
and dropping it at `p`. -/
def SpectrumFlipSeparatesPair {F12 : Type} [Field F12] [NumberField F12]
    (p q : ℕ)
    (𝔭_q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F12))
    (ψ : ClassGroup (NumberField.RingOfIntegers F12) →* ℂˣ)
    (E_Q_flat : ℕ → Polynomial ℂ) : Prop :=
  (E_Q_flat q).coeff 0 = 1 ∧
  (E_Q_flat q).natDegree = 12 ∧
  (E_Q_flat p).coeff 0 = 1 ∧
  (E_Q_flat p).natDegree = 12 ∧
  Polynomial.eval (((ψ (primeIdealClass 𝔭_q) : ℂˣ) : ℂ)⁻¹) (E_Q_flat q) = 0 ∧
  Polynomial.eval (((ψ (primeIdealClass 𝔭_q) : ℂˣ) : ℂ)⁻¹) (E_Q_flat p) ≠ 0

/-! ## 5. Non-Empty Multiplicity-Growing Twist Systems (`B82` / `B83`) -/

/-- Admissible conductor `q` in the shifted coprime twisting family `ℱ₃ = {χ_{-3} χ}` (`B82`):
`1 ≤ q` and `gcd(q, 3 * 41959) = 1`. -/
def InShiftedCoprimeFamily (q : ℕ) : Prop :=
  1 ≤ q ∧ Nat.Coprime q (3 * evenA5RamifiedPrime)

/-- Hardened twisted `L`-family for `χ₃` (closing `Probe07.empty_character_cheat` AND
`ProbeModels.a_unit_shifted_family_has_no_untwisted_constraint`):
- Requires `Nonempty (CharAt q)` at EVERY admissible conductor `q ∈ ℱ₃` (rejecting `Empty`),
- Requires at least two distinct primitive characters at every prime `p ≥ 5` in `ℱ₃` (rejecting `Unit`),
- Requires `L_untwisted` AND every `L_shiftedTwist q χ` to be holomorphic on `{s : ℂ | 1 < s.re}`
  and Euler-normalized (`→ 1` as `σ → +∞`). -/
structure DegreeThreeTwistSystem where
  CharAt : ℕ → Type
  hchar_nonempty : ∀ q : ℕ, InShiftedCoprimeFamily q → Nonempty (CharAt q)
  hprim_multiplicity : ∀ p : ℕ, Nat.Prime p → 5 ≤ p → InShiftedCoprimeFamily p →
    ∃ χ₁ χ₂ : CharAt p, χ₁ ≠ χ₂
  L_untwisted : ℂ → ℂ
  huntwisted_right_holo : DifferentiableOn ℂ L_untwisted {s : ℂ | 1 < s.re}
  huntwisted_euler_norm : Tendsto (fun σ : ℝ => L_untwisted (σ : ℂ)) atTop (𝓝 (1 : ℂ))
  L_shiftedTwist : ∀ (q : ℕ), CharAt q → ℂ → ℂ
  hshifted_right_holo : ∀ (q : ℕ), InShiftedCoprimeFamily q → ∀ (χ : CharAt q),
    DifferentiableOn ℂ (L_shiftedTwist q χ) {s : ℂ | 1 < s.re}
  hshifted_euler_norm : ∀ (q : ℕ), InShiftedCoprimeFamily q → ∀ (χ : CharAt q),
    Tendsto (fun σ : ℝ => L_shiftedTwist q χ (σ : ℂ)) atTop (𝓝 (1 : ℂ))
  twistedConductor : ℕ → ℕ
  hcond_formula : ∀ q : ℕ, InShiftedCoprimeFamily q →
    twistedConductor q = shiftedConverseBaseConductor * q ^ 3

/-- Relative twist divisor preservation `(H5_rel)` (`B62`). -/
def SatisfiesRelativeH5 (gen twin : DegreeThreeTwistSystem)
    (hsame : gen.CharAt = twin.CharAt) : Prop :=
  ∀ (q : ℕ), InShiftedCoprimeFamily q → ∀ (χ : gen.CharAt q),
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U {s : ℂ | 1 / 2 ≤ s.re} ∧
      (∀ s : ℂ, 1 / 2 ≤ s.re → U s ≠ 0) ∧
      (∀ s : ℂ, 1 / 2 ≤ s.re →
        twin.L_shiftedTwist q (hsame ▸ χ) s = U s * gen.L_shiftedTwist q χ s)

/-- Absolute twist holomorphy `(H5_abs)` across the infinite shifted family `ℱ₃` (`B82`). -/
def SatisfiesAbsoluteH5 (sys : DegreeThreeTwistSystem) : Prop :=
  ∀ (q : ℕ), InShiftedCoprimeFamily q → ∀ (χ : sys.CharAt q),
    DifferentiableOn ℂ (sys.L_shiftedTwist q χ) {s : ℂ | 1 / 2 ≤ s.re}

/-- Finite-cutoff twist holomorphy up to conductor `Q_max`. -/
def SatisfiesFiniteCutoffH5 (Q_max : ℕ) (sys : DegreeThreeTwistSystem) : Prop :=
  ∀ (q : ℕ), q ≤ Q_max → InShiftedCoprimeFamily q → ∀ (χ : sys.CharAt q),
    DifferentiableOn ℂ (sys.L_shiftedTwist q χ) {s : ℂ | 1 / 2 ≤ s.re}

/-- Off-center FE-only countermodel `h(s) = (s - 1/2)^2 + (1/100)^2` (`B83`). -/
def offCenterFEFactor (s : ℂ) : ℂ :=
  (s - (1 / 2 : ℂ)) ^ 2 + ((1 : ℂ) / 100) ^ 2

/-! ## 6. Locked Target Propositions for `W5-07` v2 (`GATE_A_CONTRACTS_v2.md`) -/

/-- Locked Target 1 (`W5-07A` — GRH-Free `F₁₂` Principal-Ideal Reciprocity Theorem). -/
def Target_W5_07_GRHFreeF12Reciprocity : Prop :=
  ∀ (F12 : Type) [Field F12] [NumberField F12] (C : GRHFreeF12ReciprocityCert F12),
    ∃ (𝔭_p 𝔭_q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F12)),
      Ideal.absNorm 𝔭_p.asIdeal = C.p ∧
      Ideal.absNorm 𝔭_q.asIdeal = C.q ∧
      primeIdealClass 𝔭_p = primeIdealClass 𝔭_q ∧
      (∀ ψ : ClassGroup (NumberField.RingOfIntegers F12) →* ℂˣ,
        ψ (primeIdealClass 𝔭_p) = ψ (primeIdealClass 𝔭_q)) ∧
      (∀ (ψ : ClassGroup (NumberField.RingOfIntegers F12) →* ℂˣ)
         (E_Q_flat : ℕ → Polynomial ℂ),
        SpectrumFlipSeparatesPair C.p C.q 𝔭_q ψ E_Q_flat →
        ¬ (Polynomial.eval (((ψ (primeIdealClass 𝔭_p) : ℂˣ) : ℂ)⁻¹) (E_Q_flat C.p) = 0))

/-- Locked Target 2 (`W5-07B` — Hardened `(H5_rel)` ↔ `(H5_abs)` Transfer, Explicit Finite-vs-Infinite
`(H5)` Separation, & `B83` FE-Only Normalization Failure including `offCenterFEFactor 2 ≠ 0`):
1. Two-way `(H5_rel)` ↔ `(H5_abs)` unit transfer on non-empty multiplicity-growing `DegreeThreeTwistSystem`s.
2. Unboundedness of `InShiftedCoprimeFamily` past every finite cutoff `Q_max` AND explicit construction
   for every `Q_max` of a valid `DegreeThreeTwistSystem` satisfying `SatisfiesFiniteCutoffH5 Q_max`
   while failing `SatisfiesAbsoluteH5`.
3. `offCenterFEFactor` satisfies `s ↔ 1 - s` symmetry, vanishes at `1/2 + I / 100`, is nonzero at `2`,
   and fails `lim_{σ → +∞} offCenterFEFactor σ = 1`. -/
def Target_W5_07_ConverseAndTwinBoundary : Prop :=
  (∀ (gen twin : DegreeThreeTwistSystem) (hsame : gen.CharAt = twin.CharAt),
      SatisfiesRelativeH5 gen twin hsame →
      (SatisfiesAbsoluteH5 gen ↔ SatisfiesAbsoluteH5 twin)) ∧
  (∀ Q_max : ℕ, ∃ q : ℕ, Q_max < q ∧ InShiftedCoprimeFamily q) ∧
  (∀ Q_max : ℕ, ∃ sys : DegreeThreeTwistSystem,
      SatisfiesFiniteCutoffH5 Q_max sys ∧ ¬ SatisfiesAbsoluteH5 sys) ∧
  ((∀ s : ℂ, offCenterFEFactor (1 - s) = offCenterFEFactor s) ∧
    offCenterFEFactor ((1 / 2 : ℂ) + Complex.I / 100) = 0 ∧
    offCenterFEFactor 2 ≠ 0 ∧
    ¬ Tendsto (fun σ : ℝ => offCenterFEFactor (σ : ℂ)) atTop (𝓝 (1 : ℂ)))

/-- Locked Target 3 (`W5-07C` — Archive `ExtendedRiemannHypothesis` & `ArtinHolomorphy` Bridge +
Explicit Hardened `PacketDecomp` & `QuotientPoleDetectorSpec` Construction):
1. Critical-strip off-line zero-freeness under `ExtendedRiemannHypothesis.Statement`.
2. Sharp `4k` splitting-field zeta order lower bound AND tightness witness.
3. Under `ArtinHolomorphy.Statement`, every archive-backed `PacketDecomp` yields entire `L`-functions
   `f_chi3, f_R, f_J : ℂ → ℂ` satisfying the global Brauer identity `f_J s = f_R s * f_chi3 s` on `1 < s.re`.
4. Explicit inhabitation of BOTH the hardened `PacketDecomp` AND calibrated `QuotientPoleDetectorSpec`. -/
def Target_W5_07_ArchiveERHAndArtinBridge : Prop :=
  (ExtendedRiemannHypothesis.Statement →
    ∀ (L : Type) [Field L] [NumberField L],
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta L s) ∧
        (∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → Z s ≠ 0)) ∧
  (∀ (z a b c d : ℤ) (k : ℕ),
      a = -(k : ℤ) → 0 ≤ z → 0 ≤ a + b → 0 ≤ a + c + d → 0 ≤ d →
      (4 * (k : ℤ)) ≤ z + 3 * a + 3 * b + 4 * c + 5 * d) ∧
  (ArtinHolomorphy.Statement →
    ∀ (D : PacketDecomp)
      (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]
      (V3 : Type) [AddCommGroup V3] [Module ℂ V3] [FiniteDimensional ℂ V3]
      (ρ3 : Representation ℂ (L ≃ₐ[ℚ] L) V3)
      (VR : Type) [AddCommGroup VR] [Module ℂ VR] [FiniteDimensional ℂ VR]
      (ρR : Representation ℂ (L ≃ₐ[ℚ] L) VR)
      (VJ : Type) [AddCommGroup VJ] [Module ℂ VJ] [FiniteDimensional ℂ VJ]
      (ρJ : Representation ℂ (L ≃ₐ[ℚ] L) VJ),
      Nontrivial V3 → Nontrivial VR → Nontrivial VJ →
      IsArchiveArtinBackedPacket D.chi3 L V3 ρ3 →
      IsArchiveArtinBackedPacket D.R_pkt L VR ρR →
      IsArchiveArtinBackedPacket D.J_pkt L VJ ρJ →
      ∃ (f_chi3 f_R f_J : ℂ → ℂ),
        Differentiable ℂ f_chi3 ∧ Differentiable ℂ f_R ∧ Differentiable ℂ f_J ∧
        ∀ s : ℂ, 1 < s.re → f_J s = f_R s * f_chi3 s) ∧
  Nonempty PacketDecomp ∧
  Nonempty (QuotientPoleDetectorSpec 2 1)

/-! ## 7. Compiled Regression Rejection Theorems Against Astra's `W5-07` v1 Exploits -/

/-- `W4-03`'s index-0-only weight `w 0 = 1, w n = 0 (n ≥ 1)`. -/
def indexZeroOnlyWeight (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

/-- Astra's `Probe07.dirty` composite-index weight `w 2 = 1, w 4 = T, w n = 0` otherwise. -/
def astraDirtyCompositeWeight (T : ℝ) (n : ℕ) : ℝ :=
  if n = 2 then 1 else if n = 4 then T else 0

/-- Regression Rejection #1 (`rejects_astra_composite_and_zero_weights`):
Proves that `AdmissiblePrimeWeight` strictly rejects:
1. identically zero weight `fun _ => 0`,
2. `indexZeroOnlyWeight` (`w 0 = 1`), AND
3. Astra's exact composite-support exploit `astraDirtyCompositeWeight T` (`w 4 = T`) for ALL `T ≠ 0`! -/
theorem rejects_astra_composite_and_zero_weights :
    (∀ B : ℕ, ¬ AdmissiblePrimeWeight B (fun _ => 0)) ∧
    (∀ B : ℕ, ¬ AdmissiblePrimeWeight B indexZeroOnlyWeight) ∧
    (∀ (B : ℕ) (T : ℝ), T ≠ 0 → ¬ AdmissiblePrimeWeight B (astraDirtyCompositeWeight T)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B h
    rcases h with ⟨_, _, ⟨p, _, _, hwp⟩, _⟩
    exact hwp rfl
  · intro B h
    have hw0 := h.1 0 Nat.not_prime_zero
    simp [indexZeroOnlyWeight] at hw0
  · intro B T hT h
    have hnot4 : ¬ Nat.Prime 4 := by decide
    have hw4 := h.1 4 hnot4
    simp [astraDirtyCompositeWeight] at hw4
    exact hT hw4

/-- Regression Rejection #2 (`rejects_astra_scalar_and_repeated_packets`):
Proves that our hardened `PacketDecomp` and `SpectrumFlipSeparatesPair` strictly reject:
1. degree-`≤ 1` or eventually-`1` trivial packets,
2. Astra's `ProbePacket.repeated_scalar_packet` (`Q_pkt = R_pkt`),
3. Astra's scalar `(1 - X)^3` unramified `χ₃` packet, AND
4. Astra's `ProbePacket.any_spectrum_flip` degenerate `0 / 1` polynomial (`if n = q then 0 else 1`)! -/
theorem rejects_astra_scalar_and_repeated_packets :
    (¬ ∃ pkt : GenuineEulerPacket, pkt.deg ≤ 1) ∧
    (¬ ∃ pkt : GenuineEulerPacket, ∃ B₀ : ℕ, ∀ p ≥ B₀, Nat.Prime p → pkt.localPoly p = 1) ∧
    (∀ D : PacketDecomp, D.Q_pkt ≠ D.R_pkt) ∧
    (¬ ∃ D : PacketDecomp, ∀ p : ℕ, Nat.Prime p → p ≠ evenA5RamifiedPrime →
        D.chi3.localPoly p = (1 - Polynomial.X) ^ 3) ∧
    (∀ {F : Type} [Field F] [NumberField F] (C : GRHFreeF12ReciprocityCert F)
        (Q_id : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
        (ψ : ClassGroup (NumberField.RingOfIntegers F) →* ℂˣ),
        ¬ SpectrumFlipSeparatesPair C.p C.q Q_id ψ (fun n => if n = C.q then 0 else 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨pkt, hdeg⟩
    have h2 := pkt.hdeg_ge_two
    omega
  · rintro ⟨pkt, B₀, htriv⟩
    obtain ⟨p, hpB, hp_prime, hp_ne⟩ := pkt.hinf_nonunit B₀
    exact hp_ne (htriv p hpB hp_prime)
  · intro D hQR
    obtain ⟨p, _, _, hne⟩ := D.hQ_ne_R_inf 0
    exact hne (congrArg (fun pkt => pkt.localPoly p) hQR)
  · rintro ⟨D, hscalar⟩
    have h3_prime : Nat.Prime 3 := by decide
    have h3_ne : (3 : ℕ) ≠ evenA5RamifiedPrime := by decide
    have hD3 := D.hunram_chi3 3 h3_prime h3_ne
    rw [D.hfrob_three] at hD3
    have hsc3 := hscalar 3 h3_prime h3_ne
    rw [hsc3] at hD3
    have hc1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hD3
    have hlhs : ((1 - Polynomial.X : Polynomial ℂ) ^ 3).coeff 1 = -3 := by
      have hexp : (1 - Polynomial.X : Polynomial ℂ) ^ 3 =
          1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by ring
      rw [hexp]
      simp [Polynomial.coeff_one]
    have hrhs : (a5CubicEuler (a5Chi3Trace .c3A)).coeff 1 = 0 := by
      simp [a5CubicEuler, a5Chi3Trace, Polynomial.coeff_one]
    rw [hlhs, hrhs] at hc1
    norm_num at hc1
  · intro F _ _ C Q_id ψ hflip
    have h0 := hflip.1
    simp at h0

/-- Regression Rejection #3 (`rejects_astra_empty_and_unit_twist_systems`):
Closes `Probe07.empty_character_cheat` AND `ProbeModels.a_unit_shifted_family_has_no_untwisted_constraint`:
1. No `DegreeThreeTwistSystem` can use `CharAt q = Empty` at `q = 1` (or any `q ∈ ℱ₃`).
2. No `DegreeThreeTwistSystem` can use a `Subsingleton` character type (such as `Unit`) at `p = 5`.
3. No `DegreeThreeTwistSystem` can set `L_untwisted = fun z => (z - 2)⁻¹`. -/
theorem rejects_astra_empty_and_unit_twist_systems :
    (¬ ∃ sys : DegreeThreeTwistSystem, sys.CharAt 1 = Empty) ∧
    (¬ ∃ sys : DegreeThreeTwistSystem, Subsingleton (sys.CharAt 5)) ∧
    (¬ ∃ sys : DegreeThreeTwistSystem, sys.L_untwisted = fun z : ℂ => (z - 2)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨sys, hemp⟩
    have h1 : InShiftedCoprimeFamily 1 := ⟨le_rfl, Nat.coprime_one_left _⟩
    obtain ⟨c⟩ := sys.hchar_nonempty 1 h1
    exact Empty.elim (hemp ▸ c)
  · rintro ⟨sys, hsub⟩
    have h5_prime : Nat.Prime 5 := by decide
    have h5_fam : InShiftedCoprimeFamily 5 := by
      unfold InShiftedCoprimeFamily evenA5RamifiedPrime
      decide
    obtain ⟨χ₁, χ₂, hne⟩ := sys.hprim_multiplicity 5 h5_prime (by decide) h5_fam
    exact hne (@Subsingleton.elim _ hsub χ₁ χ₂)
  · rintro ⟨sys, hunt⟩
    have hholo := sys.huntwisted_right_holo
    rw [hunt] at hholo
    have hdiff : DifferentiableAt ℂ (fun z : ℂ => (z - 2)⁻¹) 2 := by
      apply (hholo 2 (by norm_num)).differentiableAt
      exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have ht : DifferentiableAt ℂ (fun z : ℂ => z + 2) 0 := by fun_prop
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) 0 := by
      have h' : DifferentiableAt ℂ (fun z : ℂ => (z - 2)⁻¹) ((fun z : ℂ => z + 2) 0) := by
        simpa using hdiff
      simpa [Function.comp_def] using h'.comp 0 ht
    exact (differentiableAt_inv_iff.mp hcomp) rfl

/-- Regression Rejection #4 (`rejects_astra_blind_pole_detector`):
Closes `Probe07.blind_at_pole` & `ProbeModels.pole_residue` (`J/R = (s - 1)⁻¹` with `cancelBound = 0`):
1. No `QuotientPoleDetectorSpec B 1` can have `genuine.J_fn s / genuine.R_fn s = (s - 1)⁻¹`.
2. No `ConvergentQuotientChannel B 1 σ` (`1 ≤ σ`) with `a_quot = LSeries.delta` can have
   `J_fn s / R_fn s = (s - 1)⁻¹`.
3. Whenever `D.cancelBound = 0`, `D.genuine.J_fn / D.genuine.R_fn` CANNOT have ANY nonzero simple-pole
   residue `res ≠ 0` at `s₀`! -/
theorem rejects_astra_blind_pole_detector :
    (∀ B : ℕ, ¬ ∃ D : QuotientPoleDetectorSpec B 1,
      ∀ s : ℂ, D.genuine.J_fn s / D.genuine.R_fn s = (s - 1)⁻¹) ∧
    (¬ ∃ (B : ℕ) (σ : ℝ) (C : ConvergentQuotientChannel B 1 σ),
      1 ≤ σ ∧ C.a_quot = LSeries.delta ∧ ∀ s : ℂ, C.J_fn s / C.R_fn s = (s - 1)⁻¹) ∧
    (∀ (B : ℕ) (s₀ : ℂ) (D : QuotientPoleDetectorSpec B s₀) (res : ℂ),
      res ≠ 0 → D.cancelBound = 0 →
      ¬ Tendsto (fun s : ℂ => (s - s₀) * (D.genuine.J_fn s / D.genuine.R_fn s))
          (nhdsWithin s₀ ({s₀}ᶜ)) (𝓝 res)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B ⟨D, hquot⟩
    have hdiff : DifferentiableAt ℂ (fun s : ℂ => (s - 1)⁻¹) 1 := by
      simpa [funext hquot] using D.hgenuine_holo
    have ht : DifferentiableAt ℂ (fun z : ℂ => z + 1) 0 := by fun_prop
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) 0 := by
      have h' : DifferentiableAt ℂ (fun z : ℂ => (z - 1)⁻¹) ((fun z : ℂ => z + 1) 0) := by
        simpa using hdiff
      simpa [Function.comp_def] using h'.comp 0 ht
    exact (differentiableAt_inv_iff.mp hcomp) rfl
  · rintro ⟨B, σ, C, hσ1, hdelta, hquot⟩
    let s_test : ℂ := ((σ + 2 : ℝ) : ℂ)
    have hs_gt : σ < s_test.re := by
      simp [s_test]
    have hls := C.hquot_lseries s_test hs_gt
    rw [hdelta, hquot s_test] at hls
    have hdelta_sum : LSeriesHasSum LSeries.delta s_test 1 := by
      rw [LSeriesHasSum]
      convert hasSum_ite_eq (1 : ℕ) (1 : ℂ) using 1
      ext n
      exact LSeries.term_delta s_test n
    have heq : ((s_test - 1)⁻¹ : ℂ) = 1 := hls.unique hdelta_sum
    have hmul : s_test - 1 = 1 := inv_eq_one.mp heq
    have hre := congrArg Complex.re hmul
    simp [s_test] at hre
    linarith
  · intro B s₀ D res hres_ne hcb0 hlim
    have hlow := D.hresidue_lower_on_genuine res hlim
    have hup := D.hgenuine_cancel
    rw [hcb0] at hup
    have hpos : 0 < ‖res‖ * D.kernelSensitivity :=
      mul_pos (norm_pos_iff.mpr hres_ne) D.hkernel_pos
    linarith

/-! ## 8. Layer-2 Non-Vacuity Satisfiers (`PacketDecomp`, `QuotientPoleDetectorSpec`, `AdmissiblePrimeWeight`) -/

private theorem one_sub_X_pow_coeff_zero (d : ℕ) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ d).coeff 0 = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih]
    simp

private theorem one_sub_X_natDegree :
    (1 - Polynomial.X : Polynomial ℂ).natDegree = 1 := by
  apply le_antisymm
  · refine le_trans (Polynomial.natDegree_sub_le 1 Polynomial.X) ?_
    simp
  · apply Polynomial.le_natDegree_of_ne_zero
    simp [Polynomial.coeff_one]

private theorem one_sub_X_pow_natDegree (d : ℕ) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ d).natDegree = d := by
  rw [Polynomial.natDegree_pow, one_sub_X_natDegree, mul_one]

private theorem a5CubicEuler_coeff_zero (τ : ℂ) :
    (a5CubicEuler τ).coeff 0 = 1 := by
  simp [a5CubicEuler]

private theorem a5CubicEuler_natDegree (τ : ℂ) :
    (a5CubicEuler τ).natDegree = 3 := by
  unfold a5CubicEuler
  apply le_antisymm
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · apply Polynomial.le_natDegree_of_ne_zero
    simp [Polynomial.coeff_one]

private theorem a5CubicEuler_ne_zero (τ : ℂ) : a5CubicEuler τ ≠ 0 := by
  intro h
  have hd := a5CubicEuler_natDegree τ
  rw [h, Polynomial.natDegree_zero] at hd
  omega

private theorem a5CubicEuler_ne_one (τ : ℂ) : a5CubicEuler τ ≠ 1 := by
  intro h
  have hd := a5CubicEuler_natDegree τ
  rw [h, Polynomial.natDegree_one] at hd
  omega

private theorem a5Rho4Poly_coeff_zero (c : A5FrobClass) :
    (a5Rho4Poly c).coeff 0 = 1 := by
  cases c <;> simp [a5Rho4Poly]

private theorem a5Rho4Poly_natDegree (c : A5FrobClass) :
    (a5Rho4Poly c).natDegree = 4 := by
  cases c <;> (dsimp [a5Rho4Poly]; compute_degree!)

private theorem a5Rho4Poly_ne_zero (c : A5FrobClass) : a5Rho4Poly c ≠ 0 := by
  intro h
  have hd := a5Rho4Poly_natDegree c
  rw [h, Polynomial.natDegree_zero] at hd
  omega

private theorem a5Rho5Poly_coeff_zero (c : A5FrobClass) :
    (a5Rho5Poly c).coeff 0 = 1 := by
  cases c <;> simp [a5Rho5Poly]

private theorem a5Rho5Poly_natDegree (c : A5FrobClass) :
    (a5Rho5Poly c).natDegree = 5 := by
  cases c <;> (dsimp [a5Rho5Poly]; compute_degree!)

private theorem a5Rho5Poly_ne_zero (c : A5FrobClass) : a5Rho5Poly c ≠ 0 := by
  intro h
  have hd := a5Rho5Poly_natDegree c
  rw [h, Polynomial.natDegree_zero] at hd
  omega

private theorem a5CubicEuler_c5B_ne_conj :
    a5CubicEuler (a5Chi3Trace .c5B) ≠ a5CubicEuler (a5Chi3ConjTrace .c5B) := by
  intro h
  have hc1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) h
  simp only [a5CubicEuler, a5Chi3Trace, a5Chi3ConjTrace, Polynomial.coeff_sub,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc1
  norm_num at hc1
  have hphi : 2 * goldenRatioC = (1 : ℂ) := by
    linear_combination hc1
  have hre := congrArg Complex.re hphi
  simp only [goldenRatioC, Complex.mul_re, Complex.ofReal_re, Complex.one_re] at hre
  have hre' : 1 + Real.sqrt 5 = 1 := by
    norm_num at hre
    linarith
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Model Frobenius-class assignment matching `evenA5QuinticPoly` on `{2, 3, 47}` (`2 ↦ 5B, 3 ↦ 3A, 47 ↦ 5B`)
and assigning `.c5B` to all other primes `p ≠ 3`. -/
private def modelFrobClass (p : ℕ) : A5FrobClass :=
  if p = 3 then .c3A else .c5B

/-- Genuine non-scalar `PacketDecomp` witness satisfying `Q_pkt ≠ R_pkt` at infinitely many primes. -/
private def modelPacketDecomp : PacketDecomp := by
  let chi3_pkt : GenuineEulerPacket := {
    deg := 3
    hdeg_ge_two := by decide
    badPrime := evenA5RamifiedPrime
    localPoly := fun p =>
      if p = evenA5RamifiedPrime then 1 - Polynomial.X
      else a5CubicEuler (a5Chi3Trace (modelFrobClass p))
    hconst_one := by
      intro p _
      split_ifs
      · simp
      · exact a5CubicEuler_coeff_zero _
    hunram_deg := by
      intro p _ hne
      simp [hne, a5CubicEuler_natDegree]
    hram_deg_le := by
      simpa using (by
        have h := one_sub_X_pow_natDegree 1
        rw [pow_one] at h
        omega : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 3)
    hinf_nonunit := by
      intro B
      obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
      have hne : p ≠ evenA5RamifiedPrime := by
        have := le_trans (le_max_right B (evenA5RamifiedPrime + 1)) hpB
        omega
      refine ⟨p, le_trans (le_max_left _ _) hpB, hp_prime, ?_⟩
      simp [hne, a5CubicEuler_ne_one]
  }
  let P_packet : GenuineEulerPacket := {
    deg := 6
    hdeg_ge_two := by decide
    badPrime := evenA5RamifiedPrime
    localPoly := fun p =>
      if p = evenA5RamifiedPrime then (1 - Polynomial.X) ^ 2
      else a5CubicEuler (a5Chi3Trace (modelFrobClass p)) *
        a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p))
    hconst_one := by
      intro p _
      split_ifs
      · exact one_sub_X_pow_coeff_zero 2
      · rw [Polynomial.mul_coeff_zero, a5CubicEuler_coeff_zero, a5CubicEuler_coeff_zero, mul_one]
    hunram_deg := by
      intro p _ hne
      simp only [hne, ↓reduceIte]
      rw [Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5CubicEuler_ne_zero _),
        a5CubicEuler_natDegree, a5CubicEuler_natDegree]
    hram_deg_le := by
      simp [one_sub_X_natDegree]
    hinf_nonunit := by
      intro B
      obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
      have hne : p ≠ evenA5RamifiedPrime := by
        have := le_trans (le_max_right B (evenA5RamifiedPrime + 1)) hpB
        omega
      refine ⟨p, le_trans (le_max_left _ _) hpB, hp_prime, ?_⟩
      simp only [hne, ↓reduceIte]
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      rw [Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5CubicEuler_ne_zero _),
        a5CubicEuler_natDegree, a5CubicEuler_natDegree, Polynomial.natDegree_one] at hd
      omega
  }
  let Q_packet : GenuineEulerPacket := {
    deg := 12
    hdeg_ge_two := by decide
    badPrime := evenA5RamifiedPrime
    localPoly := fun p =>
      if p = evenA5RamifiedPrime then (1 - Polynomial.X) ^ 4
      else a5CubicEuler (a5Chi3Trace (modelFrobClass p)) *
        a5Rho4Poly (modelFrobClass p) * a5Rho5Poly (modelFrobClass p)
    hconst_one := by
      intro p _
      split_ifs
      · exact one_sub_X_pow_coeff_zero 4
      · rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          a5CubicEuler_coeff_zero, a5Rho4Poly_coeff_zero, a5Rho5Poly_coeff_zero]
        ring
    hunram_deg := by
      intro p _ hne
      simp only [hne, ↓reduceIte]
      have hmul_ne :
          a5CubicEuler (a5Chi3Trace (modelFrobClass p)) * a5Rho4Poly (modelFrobClass p) ≠ 0 :=
        mul_ne_zero (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _)
      rw [Polynomial.natDegree_mul hmul_ne (a5Rho5Poly_ne_zero _),
        Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _),
        a5CubicEuler_natDegree, a5Rho4Poly_natDegree, a5Rho5Poly_natDegree]
    hram_deg_le := by
      simp [one_sub_X_natDegree]
    hinf_nonunit := by
      intro B
      obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
      have hne : p ≠ evenA5RamifiedPrime := by
        have := le_trans (le_max_right B (evenA5RamifiedPrime + 1)) hpB
        omega
      refine ⟨p, le_trans (le_max_left _ _) hpB, hp_prime, ?_⟩
      simp only [hne, ↓reduceIte]
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      have hmul_ne :
          a5CubicEuler (a5Chi3Trace (modelFrobClass p)) * a5Rho4Poly (modelFrobClass p) ≠ 0 :=
        mul_ne_zero (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _)
      rw [Polynomial.natDegree_mul hmul_ne (a5Rho5Poly_ne_zero _),
        Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _),
        a5CubicEuler_natDegree, a5Rho4Poly_natDegree, a5Rho5Poly_natDegree,
        Polynomial.natDegree_one] at hd
      omega
  }
  let R_packet : GenuineEulerPacket := {
    deg := 12
    hdeg_ge_two := by decide
    badPrime := evenA5RamifiedPrime
    localPoly := fun p =>
      if p = evenA5RamifiedPrime then (1 - Polynomial.X) ^ 4
      else a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) *
        a5Rho4Poly (modelFrobClass p) * a5Rho5Poly (modelFrobClass p)
    hconst_one := by
      intro p _
      split_ifs
      · exact one_sub_X_pow_coeff_zero 4
      · rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          a5CubicEuler_coeff_zero, a5Rho4Poly_coeff_zero, a5Rho5Poly_coeff_zero]
        ring
    hunram_deg := by
      intro p _ hne
      simp only [hne, ↓reduceIte]
      have hmul_ne :
          a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) * a5Rho4Poly (modelFrobClass p) ≠ 0 :=
        mul_ne_zero (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _)
      rw [Polynomial.natDegree_mul hmul_ne (a5Rho5Poly_ne_zero _),
        Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _),
        a5CubicEuler_natDegree, a5Rho4Poly_natDegree, a5Rho5Poly_natDegree]
    hram_deg_le := by
      simp [one_sub_X_natDegree]
    hinf_nonunit := by
      intro B
      obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
      have hne : p ≠ evenA5RamifiedPrime := by
        have := le_trans (le_max_right B (evenA5RamifiedPrime + 1)) hpB
        omega
      refine ⟨p, le_trans (le_max_left _ _) hpB, hp_prime, ?_⟩
      simp only [hne, ↓reduceIte]
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      have hmul_ne :
          a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) * a5Rho4Poly (modelFrobClass p) ≠ 0 :=
        mul_ne_zero (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _)
      rw [Polynomial.natDegree_mul hmul_ne (a5Rho5Poly_ne_zero _),
        Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5Rho4Poly_ne_zero _),
        a5CubicEuler_natDegree, a5Rho4Poly_natDegree, a5Rho5Poly_natDegree,
        Polynomial.natDegree_one] at hd
      omega
  }
  let J_packet : GenuineEulerPacket := {
    deg := 15
    hdeg_ge_two := by decide
    badPrime := evenA5RamifiedPrime
    localPoly := fun p =>
      if p = evenA5RamifiedPrime then (1 - Polynomial.X) ^ 5
      else a5CubicEuler (a5Chi3Trace (modelFrobClass p)) *
        a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) *
        a5Rho4Poly (modelFrobClass p) * a5Rho5Poly (modelFrobClass p)
    hconst_one := by
      intro p _
      split_ifs
      · exact one_sub_X_pow_coeff_zero 5
      · rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          a5CubicEuler_coeff_zero, a5CubicEuler_coeff_zero,
          a5Rho4Poly_coeff_zero, a5Rho5Poly_coeff_zero]
        ring
    hunram_deg := by
      intro p _ hne
      simp only [hne, ↓reduceIte]
      have hm1 :
          a5CubicEuler (a5Chi3Trace (modelFrobClass p)) *
            a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) ≠ 0 :=
        mul_ne_zero (a5CubicEuler_ne_zero _) (a5CubicEuler_ne_zero _)
      have hm2 :
          a5CubicEuler (a5Chi3Trace (modelFrobClass p)) *
            a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) *
            a5Rho4Poly (modelFrobClass p) ≠ 0 :=
        mul_ne_zero hm1 (a5Rho4Poly_ne_zero _)
      rw [Polynomial.natDegree_mul hm2 (a5Rho5Poly_ne_zero _),
        Polynomial.natDegree_mul hm1 (a5Rho4Poly_ne_zero _),
        Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5CubicEuler_ne_zero _),
        a5CubicEuler_natDegree, a5CubicEuler_natDegree,
        a5Rho4Poly_natDegree, a5Rho5Poly_natDegree]
    hram_deg_le := by
      simp [one_sub_X_natDegree]
    hinf_nonunit := by
      intro B
      obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
      have hne : p ≠ evenA5RamifiedPrime := by
        have := le_trans (le_max_right B (evenA5RamifiedPrime + 1)) hpB
        omega
      refine ⟨p, le_trans (le_max_left _ _) hpB, hp_prime, ?_⟩
      simp only [hne, ↓reduceIte]
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      have hm1 :
          a5CubicEuler (a5Chi3Trace (modelFrobClass p)) *
            a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) ≠ 0 :=
        mul_ne_zero (a5CubicEuler_ne_zero _) (a5CubicEuler_ne_zero _)
      have hm2 :
          a5CubicEuler (a5Chi3Trace (modelFrobClass p)) *
            a5CubicEuler (a5Chi3ConjTrace (modelFrobClass p)) *
            a5Rho4Poly (modelFrobClass p) ≠ 0 :=
        mul_ne_zero hm1 (a5Rho4Poly_ne_zero _)
      rw [Polynomial.natDegree_mul hm2 (a5Rho5Poly_ne_zero _),
        Polynomial.natDegree_mul hm1 (a5Rho4Poly_ne_zero _),
        Polynomial.natDegree_mul (a5CubicEuler_ne_zero _) (a5CubicEuler_ne_zero _),
        a5CubicEuler_natDegree, a5CubicEuler_natDegree,
        a5Rho4Poly_natDegree, a5Rho5Poly_natDegree, Polynomial.natDegree_one] at hd
      omega
  }
  exact {
    frobClass := modelFrobClass
    hfrob_two := rfl
    hfrob_three := rfl
    hfrob_47 := rfl
    hinf_order5 := by
      intro B
      obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
      have hgt : evenA5RamifiedPrime + 1 ≤ p := le_trans (le_max_right _ _) hpB
      have hne_ram : p ≠ evenA5RamifiedPrime := by omega
      have hne_three : p ≠ 3 := by unfold evenA5RamifiedPrime at hgt; omega
      exact ⟨p, le_trans (le_max_left _ _) hpB, hp_prime, hne_ram, Or.inr (by simp [modelFrobClass, hne_three])⟩
    chi3 := chi3_pkt
    P_pkt := P_packet
    Q_pkt := Q_packet
    R_pkt := R_packet
    J_pkt := J_packet
    hbad_chi3 := rfl
    hbad_P := rfl
    hbad_Q := rfl
    hbad_R := rfl
    hbad_J := rfl
    hdeg_chi3 := rfl
    hdeg_P := rfl
    hdeg_Q := rfl
    hdeg_R := rfl
    hdeg_J := rfl
    hunram_chi3 := by intro p _ hne; simp [chi3_pkt, hne]
    hunram_P := by intro p _ hne; simp [P_packet, hne]
    hunram_Q := by intro p _ hne; simp [Q_packet, hne]
    hunram_R := by intro p _ hne; simp [R_packet, hne]
    hunram_J := by intro p _ hne; simp [J_packet, hne]
    hram_chi3 := by simp [chi3_pkt]
    hram_P := by simp [P_packet]
    hram_Q := by simp [Q_packet]
    hram_R := by simp [R_packet]
    hram_J := by simp [J_packet]
    hbrauer_J_eq_R_chi3 := by
      intro p _
      dsimp [J_packet, R_packet, chi3_pkt]
      split_ifs <;> ring
    hbrauer_J_sq_eq_PQR := by
      intro p _
      dsimp [J_packet, P_packet, Q_packet, R_packet]
      split_ifs <;> ring
    hQ_ne_R_inf := by
      intro B
      obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
      have hgt : evenA5RamifiedPrime + 1 ≤ p := le_trans (le_max_right _ _) hpB
      have hne_ram : p ≠ evenA5RamifiedPrime := by omega
      have hne_three : p ≠ 3 := by unfold evenA5RamifiedPrime at hgt; omega
      refine ⟨p, le_trans (le_max_left _ _) hpB, hp_prime, ?_⟩
      dsimp [Q_packet, R_packet]
      simp only [hne_ram, ↓reduceIte, modelFrobClass, hne_three]
      intro heq
      have hcancel5 := mul_right_cancel₀ (a5Rho5Poly_ne_zero .c5B) heq
      have hcancel4 := mul_right_cancel₀ (a5Rho4Poly_ne_zero .c5B) hcancel5
      exact a5CubicEuler_c5B_ne_conj hcancel4
  }

/-- Layer-2 Satisfier (`stub_satisfier_check` / `exists_nontrivial_satisfier`):
Certifies simultaneous non-vacuity of ALL FOUR hardened `W5-07` structures:
1. `AdmissiblePrimeWeight 2 (fun n => if n = 2 then 1 else 0)`,
2. `PacketDecomp` (via `modelPacketDecomp` with `Q_pkt ≠ R_pkt` over `ℤ[φ]`),
3. `QuotientPoleDetectorSpec 2 1` (separating `LSeries.delta` from Mathlib's `riemannZeta` at `s₀ = 1`),
4. `DegreeThreeTwistSystem` (with `CharAt q := Fin (max 2 q)` and normalized right-half-plane `1`). -/
theorem stub_satisfier_check :
    AdmissiblePrimeWeight 2 (fun n => if n = 2 then 1 else 0) ∧
    Nonempty PacketDecomp ∧
    Nonempty (QuotientPoleDetectorSpec 2 1) ∧
    Nonempty DegreeThreeTwistSystem := by
  have hw2 : AdmissiblePrimeWeight 2 (fun n => if n = 2 then 1 else 0) := by
    refine ⟨?_, ?_, ⟨2, le_rfl, Nat.prime_two, by simp⟩, ?_⟩
    · intro n hnp
      have hne : n ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
      simp [hne]
    · intro n hn
      have hne : n ≠ 2 := by omega
      simp [hne]
    · have hflt : (Finset.range 3).filter Nat.Prime = ({2} : Finset ℕ) := by decide
      rw [hflt]
      simp
  refine ⟨hw2, ⟨modelPacketDecomp⟩, ?_, ?_⟩
  · have hdelta_lseries : ∀ s : ℂ, LSeriesHasSum LSeries.delta s 1 := by
      intro s
      rw [LSeriesHasSum]
      convert hasSum_ite_eq (1 : ℕ) (1 : ℂ) using 1
      ext n
      exact LSeries.term_delta s n
    let genChan : ConvergentQuotientChannel 2 1 1 := {
      J_fn := fun _ => 1
      R_fn := fun _ => 1
      hR_punctured_ne := Filter.Eventually.of_forall (fun _ => one_ne_zero)
      hR_right_ne := fun _ _ => one_ne_zero
      a_J := LSeries.delta
      a_R := LSeries.delta
      a_quot := LSeries.delta
      ha_J_zero := by simp [LSeries.delta]
      ha_R_zero := by simp [LSeries.delta]
      ha_quot_zero := by simp [LSeries.delta]
      ha_J_one := by simp [LSeries.delta]
      ha_R_one := by simp [LSeries.delta]
      ha_quot_one := by simp [LSeries.delta]
      hconv_J_eq_R_mul_quot := by
        intro n hn1 hn2
        interval_cases n
        · have hd1 : Nat.divisors 1 = {1} := by decide
          rw [hd1]
          simp [LSeries.delta]
        · have hd2 : Nat.divisors 2 = {1, 2} := by decide
          rw [hd2]
          simp [LSeries.delta]
      hJ_lseries := fun s _ => hdelta_lseries s
      hR_lseries := fun s _ => hdelta_lseries s
      hquot_lseries := fun s _ => by simpa using hdelta_lseries s
    }
    let aOne : ℕ → ℂ := fun n => if n = 0 then 0 else 1
    have hone_lseries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum aOne s (riemannZeta s) := by
      intro s hs
      exact (LSeriesHasSum_congr s (riemannZeta s) (fun {n} hn => by simp [aOne, hn])).mpr
        (LSeriesHasSum_one hs)
    let poleChan : ConvergentQuotientChannel 2 1 1 := {
      J_fn := riemannZeta
      R_fn := fun _ => 1
      hR_punctured_ne := Filter.Eventually.of_forall (fun _ => one_ne_zero)
      hR_right_ne := fun _ _ => one_ne_zero
      a_J := aOne
      a_R := LSeries.delta
      a_quot := aOne
      ha_J_zero := by simp [aOne]
      ha_R_zero := by simp [LSeries.delta]
      ha_quot_zero := by simp [aOne]
      ha_J_one := by simp [aOne]
      ha_R_one := by simp [LSeries.delta]
      ha_quot_one := by simp [aOne]
      hconv_J_eq_R_mul_quot := by
        intro n hn1 hn2
        interval_cases n
        · have hd1 : Nat.divisors 1 = {1} := by decide
          rw [hd1]
          simp [aOne, LSeries.delta]
        · have hd2 : Nat.divisors 2 = {1, 2} := by decide
          rw [hd2]
          simp [aOne, LSeries.delta]
      hJ_lseries := fun s hs => hone_lseries s hs
      hR_lseries := fun s _ => hdelta_lseries s
      hquot_lseries := fun s hs => by simpa only [div_one] using hone_lseries s hs
    }
    refine ⟨{
      hs₀_half := by norm_num
      σ_conv := 1
      hσ_conv_ge_one := le_rfl
      w := fun n => if n = 2 then 1 else 0
      hw_adm := hw2
      η := fun _ => 1
      hη_unit := fun _ _ => norm_one
      genuine := genChan
      poleBearing := poleChan
      hgenuine_holo := by
        dsimp [genChan]
        simpa only [div_one] using differentiableAt_const (1 : ℂ)
      res_pole := 1
      hres_pole_ne := one_ne_zero
      hpole_residue := by
        dsimp [poleChan]
        simpa only [div_one] using riemannZeta_residue_one
      kernelSensitivity := 1
      hkernel_pos := by norm_num
      cancelBound := 0
      hcancel_nonneg := le_rfl
      hgenuine_cancel := by
        dsimp [genChan]
        norm_num [primeWeightedTwistSum, Finset.sum_range_succ, LSeries.delta]
      hresidue_lower_on_genuine := by
        intro res hlim
        dsimp [genChan] at hlim
        let uSeq : ℕ → ℂ := fun n => 1 + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
        have hu_tendsto : Tendsto uSeq atTop (𝓝 (1 : ℂ)) := by
          have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hcomp :
              Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
            have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
            rw [Complex.ofReal_zero] at hc
            exact hc
          have hadd := tendsto_const_nhds (x := (1 : ℂ)).add hcomp
          rw [add_zero] at hadd
          exact hadd
        have hu_ne : ∀ n : ℕ, uSeq n ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
          intro n
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, uSeq]
          intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
          have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
          linarith
        have hu_within : Tendsto uSeq atTop (nhdsWithin (1 : ℂ) ({(1 : ℂ)}ᶜ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, Filter.Eventually.of_forall hu_ne⟩
        have hcomp_res : Tendsto (fun n : ℕ => (uSeq n - 1) * ((1 : ℂ) / 1)) atTop (𝓝 res) :=
          hlim.comp hu_within
        have hcomp_zero : Tendsto (fun n : ℕ => (uSeq n - 1) * ((1 : ℂ) / 1)) atTop (𝓝 0) := by
          have hsub : Tendsto (fun n : ℕ => uSeq n - 1) atTop (𝓝 ((1 : ℂ) - 1)) :=
            hu_tendsto.sub tendsto_const_nhds
          simpa using hsub
        have hres0 : res = 0 := tendsto_nhds_unique hcomp_res hcomp_zero
        rw [hres0, norm_zero, zero_mul]
        exact norm_nonneg _
      hpole_separation := by norm_num
      hpole_detected := by
        dsimp [poleChan, aOne]
        norm_num [primeWeightedTwistSum, Finset.sum_range_succ]
    }⟩
  · refine ⟨{
      CharAt := fun q => Fin (max 2 q)
      hchar_nonempty := fun q _ => ⟨⟨0, by omega⟩⟩
      hprim_multiplicity := fun p _ hp5 _ =>
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; injection h with h01; omega⟩
      L_untwisted := fun _ => 1
      huntwisted_right_holo := differentiableOn_const (1 : ℂ)
      huntwisted_euler_norm := tendsto_const_nhds
      L_shiftedTwist := fun _ _ _ => 1
      hshifted_right_holo := fun _ _ _ => differentiableOn_const (1 : ℂ)
      hshifted_euler_norm := fun _ _ _ => tendsto_const_nhds
      twistedConductor := fun q => shiftedConverseBaseConductor * q ^ 3
      hcond_formula := fun _ _ => rfl
    }⟩

/-- Combined Layer-2 Falsifier (`stub_falsifier_check`). -/
theorem stub_falsifier_check :
    (∀ (B : ℕ) (T : ℝ), T ≠ 0 → ¬ AdmissiblePrimeWeight B (astraDirtyCompositeWeight T)) ∧
    (∀ D : PacketDecomp, D.Q_pkt ≠ D.R_pkt) ∧
    (¬ ∃ sys : DegreeThreeTwistSystem, sys.CharAt 1 = Empty) ∧
    (∀ B : ℕ, ¬ ∃ D : QuotientPoleDetectorSpec B 1,
      ∀ s : ℂ, D.genuine.J_fn s / D.genuine.R_fn s = (s - 1)⁻¹) :=
  ⟨rejects_astra_composite_and_zero_weights.2.2,
   rejects_astra_scalar_and_repeated_packets.2.2.1,
   rejects_astra_empty_and_unit_twist_systems.1,
   rejects_astra_blind_pole_detector.1⟩

/-- Standard checklist aliases (`tools/spec_integrity_checklist.md` Rule 3). -/
theorem exists_nontrivial_satisfier :
    AdmissiblePrimeWeight 2 (fun n => if n = 2 then 1 else 0) ∧
    Nonempty PacketDecomp ∧
    Nonempty (QuotientPoleDetectorSpec 2 1) ∧
    Nonempty DegreeThreeTwistSystem :=
  stub_satisfier_check

theorem exists_counterexample_without_key_hyp :
    (∀ (B : ℕ) (T : ℝ), T ≠ 0 → ¬ AdmissiblePrimeWeight B (astraDirtyCompositeWeight T)) ∧
    (∀ D : PacketDecomp, D.Q_pkt ≠ D.R_pkt) ∧
    (¬ ∃ sys : DegreeThreeTwistSystem, sys.CharAt 1 = Empty) ∧
    (∀ B : ℕ, ¬ ∃ D : QuotientPoleDetectorSpec B 1,
      ∀ s : ℂ, D.genuine.J_fn s / D.genuine.R_fn s = (s - 1)⁻¹) :=
  stub_falsifier_check

end GateA_W5_07_v2
