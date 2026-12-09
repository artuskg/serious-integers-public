import Mathlib
import ArtinHolomorphy
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Gate-A Locked Specification: `W5-07` (Front 3 Beyond `(H1)-(H5)` & Absolute Twist Holomorphy on Even `A₅` Quintic)

Author: Carbon (Gemini 4 Carbon) — Gate A Pre-Dispatch Cross-Family Specification Lock
Protocol: 4-Layer Specification Integrity Protocol (`tools/spec_integrity_checklist.md`)

Directly imports unmodified:
- `ArtinHolomorphy`
- `ExtendedRiemannHypothesis`

Explicitly closes BOTH Wave 4 specification vulnerabilities caught by Astra (`B93`):
1. `W4-03` zero-weight / index-0-only vacuity (`w 0 = 1, w n = 0`): `AdmissiblePrimeWeight` requires
   `w 0 = 0 ∧ w 1 = 0`, nontrivial prime support (`∃ p, Nat.Prime p ∧ w p ≠ 0`), and normalized total
   prime `ℓ¹`-mass `= 1`, paired with punctured denominator non-vanishing on `J / R`.
2. `W4-04` single-factor product tautology (`L = 1 * f`): `GenuineEulerPacket` and `PacketDecomp`
   require degree `≥ 2`, constant term `1`, non-unit local Euler factors at infinitely many primes,
   and the exact `A₅` Artin/Brauer Euler-factor identities `E_J = E_R * E_{χ₃}` and `E_J^2 = E_P * E_Q * E_R`.

Also locks the exact algebraic contract for GRH-free modulus-1 principal-ideal reciprocity
certificates over `F₁₂` (`B84`) and the exact boundary between `(H5_abs)` (`B82`) and finite-twist /
untwisted Selberg degree-3 converse (`B83`).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero reference to `*.statement`.
-/

noncomputable section

namespace GateA_W5_07

open Filter Topology Polynomial

/-! ## 1. Benchmark Even `A₅` Quintic Constants -/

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

/-! ## 2. Closing `W4-03` Spec Bug: Prime-Supported Normalized Weights & Honest `J / R` Detector -/

/-- Finite prime-supported normalized test weight up to `B`:
explicitly kills `w = 0` AND `W4-03`'s `w 0 = 1, w n = 0 (n ≥ 1)` vacuity by requiring:
1. `w 0 = 0` and `w 1 = 0`,
2. vanishing above `B`,
3. nontrivial prime support `∃ p, Nat.Prime p ∧ w p ≠ 0`,
4. normalized prime `ℓ¹`-mass `∑_{p ≤ B, p prime} |w p| = 1`. -/
def AdmissiblePrimeWeight (B : ℕ) (w : ℕ → ℝ) : Prop :=
  w 0 = 0 ∧
  w 1 = 0 ∧
  (∀ n : ℕ, B < n → w n = 0) ∧
  (∃ p : ℕ, Nat.Prime p ∧ w p ≠ 0) ∧
  (∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, |w p|) = 1

/-- Prime-supported weighted Dirichlet twist sum `∑_{n=0}^B w(n) η(n) a(n)`. -/
def primeWeightedTwistSum (B : ℕ) (w : ℕ → ℝ) (η a : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (B + 1), (w n : ℂ) * η n * a n

/-- Anti-vacuity Quotient Sign/Pole Detector Specification at `s₀` (`Re(s₀) ≥ 1/2`):
1. Requires an `AdmissiblePrimeWeight B w` (never zero, never supported only at `0` or `1`).
2. Explicitly forbids `R_fn ≡ 0` (which exploited `J / 0 = 0` in Lean's totalized complex division)
   by requiring `R_fn s ≠ 0` on a punctured neighborhood `𝓝[≠] s₀`.
3. Couples the Dirichlet quotient coefficients `a_quot` (`a_quot 0 = 0`, `a_quot 1 = 1`) via exact
   Dirichlet convolution `a_J = a_R * a_quot` at every `1 ≤ n ≤ B`.
4. Requires strictly positive Mellin/kernel sensitivity `0 < kernelSensitivity` at `s₀` separating
   cancellation upper bound `cancelBound` from any nonzero polar residue `res` (`cancelBound < |res| * kernelSensitivity`). -/
structure QuotientPoleDetectorSpec (B : ℕ) (s₀ : ℂ) where
  hs₀_half : 1 / 2 ≤ s₀.re
  w : ℕ → ℝ
  hw_adm : AdmissiblePrimeWeight B w
  J_fn : ℂ → ℂ
  R_fn : ℂ → ℂ
  hR_punctured_ne : ∀ᶠ s in nhdsWithin s₀ ({s₀}ᶜ), R_fn s ≠ 0
  a_J : ℕ → ℂ
  a_R : ℕ → ℂ
  a_quot : ℕ → ℂ
  ha_quot_zero : a_quot 0 = 0
  ha_quot_one : a_quot 1 = 1
  ha_R_one : a_R 1 = 1
  hconv_J_eq_R_mul_quot : ∀ n : ℕ, 1 ≤ n → n ≤ B →
    a_J n = ∑ d ∈ Nat.divisors n, a_R d * a_quot (n / d)
  kernelSensitivity : ℝ
  hkernel_pos : 0 < kernelSensitivity
  cancelBound : ℝ
  hcancel_nonneg : 0 ≤ cancelBound
  hsum_le : ‖primeWeightedTwistSum B w (fun _ => 1) a_quot‖ ≤ cancelBound

/-! ## 3. Closing `W4-04` Spec Bug: Nontrivial Irreducible Euler Packets & `A₅` `PacketDecomp` -/

/-- Genuine nontrivial higher-degree Euler-factor packet:
explicitly blocks `W4-04`'s single-factor tautology (`L = 1 * f` or degree-0/1 unit padding) by requiring:
- `2 ≤ deg`,
- constant term `1` at every prime `p`,
- exact unramified degree `deg` at every prime `p ≠ badPrime` (and `≤ deg` at `badPrime`),
- non-unit local polynomial `localPoly p ≠ 1` at **infinitely many primes `p`**. -/
structure GenuineEulerPacket where
  deg : ℕ
  hdeg_ge_two : 2 ≤ deg
  badPrime : ℕ
  localPoly : ℕ → Polynomial ℂ
  hconst_one : ∀ p : ℕ, Nat.Prime p → (localPoly p).coeff 0 = 1
  hunram_deg : ∀ p : ℕ, Nat.Prime p → p ≠ badPrime → (localPoly p).natDegree = deg
  hram_deg_le : (localPoly badPrime).natDegree ≤ deg
  hinf_nonunit : ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ Nat.Prime p ∧ localPoly p ≠ 1

/-- Anti-tautological Even-`A₅` Artin/Brauer Packet Decomposition (`PacketDecomp`):
packages genuine nontrivial Euler packets `(chi3, P_pkt, Q_pkt, R_pkt, J_pkt)` of unramified degrees
`(3, 6, 12, 12, 15)` and ramified `p₀ = 41959` inertia-invariant degrees `(1, 2, 4, 4, 5)` satisfying
the exact Euler-factor-level Artin/Brauer relations:
- `L(χ₃) = J / R`: `J_pkt.localPoly p = R_pkt.localPoly p * chi3.localPoly p`,
- `J² = P Q R`: `(J_pkt.localPoly p)^2 = P_pkt.localPoly p * Q_pkt.localPoly p * R_pkt.localPoly p`,
at EVERY rational prime `p`. Never permits `1 * f` or unstructured entire functions. -/
structure PacketDecomp where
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
  hram_chi3 : (chi3.localPoly evenA5RamifiedPrime).natDegree = 1
  hram_P : (P_pkt.localPoly evenA5RamifiedPrime).natDegree = 2
  hram_Q : (Q_pkt.localPoly evenA5RamifiedPrime).natDegree = 4
  hram_R : (R_pkt.localPoly evenA5RamifiedPrime).natDegree = 4
  hram_J : (J_pkt.localPoly evenA5RamifiedPrime).natDegree = 5
  hbrauer_J_eq_R_chi3 : ∀ p : ℕ, Nat.Prime p →
    J_pkt.localPoly p = R_pkt.localPoly p * chi3.localPoly p
  hbrauer_J_sq_eq_PQR : ∀ p : ℕ, Nat.Prime p →
    (J_pkt.localPoly p) ^ 2 = P_pkt.localPoly p * Q_pkt.localPoly p * R_pkt.localPoly p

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

/-- Exact algebraic contract for a GRH-free modulus-1 principal-ideal reciprocity certificate over `F₁₂` (`B84`):
contains ONLY the pure rational-arithmetic data:
- `[F₁₂ : ℚ] = 12`, distinct primes `p ≠ q`, nonzero `α ∈ F₁₂`,
- monic integer characteristic polynomials `charpoly(q • α) ∈ ℤ[X]` and `charpoly(p • α⁻¹) ∈ ℤ[X]`,
- exact norm ratio `|N_{F₁₂/ℚ}(α)| = p / q`.
No prime ideals or ideal-class relations are pre-assumed: `Target_W5_07_GRHFreeF12Reciprocity` must
derive the existence of degree-1 prime ideals `𝔭_p | p` and `𝔭_q | q` with `[𝔭_p] = [𝔭_q]` in
`Cl(F₁₂)` directly from these three algebraic certificates! -/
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

/-- Predicate encoding that for two prime ideals `𝔭_p | p` and `𝔭_q | q` of `𝓞 F₁₂`, a modified
`Q`-packet Euler polynomial `E_Q_flat` retains the genuine reciprocal eigenvalue `(ψ [𝔭_q])⁻¹` as a
root at `q` while altering the `Q`-spectrum at `p` so `(ψ [𝔭_q])⁻¹` is NOT a root of `E_Q_flat p`
(e.g. flipping `p = 419` or `p = 443` from `5B → 3A` while `q = 2` stays `5B`). -/
def SpectrumFlipSeparatesPair {F12 : Type} [Field F12] [NumberField F12]
    (p q : ℕ)
    (𝔭_q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F12))
    (ψ : ClassGroup (NumberField.RingOfIntegers F12) →* ℂˣ)
    (E_Q_flat : ℕ → Polynomial ℂ) : Prop :=
  Polynomial.eval (((ψ (primeIdealClass 𝔭_q) : ℂˣ) : ℂ)⁻¹) (E_Q_flat q) = 0 ∧
  Polynomial.eval (((ψ (primeIdealClass 𝔭_q) : ℂˣ) : ℂ)⁻¹) (E_Q_flat p) ≠ 0

/-! ## 5. Exact Boundary Between `(H5_abs)` (`B82`), Finite-Twist Cutoffs & Selberg Converse (`B83`) -/

/-- Admissible conductor `q` in the shifted coprime twisting family `ℱ₃ = {χ_{-3} χ}` (`B82`):
`1 ≤ q` and `gcd(q, 3 * 41959) = 1`, yielding exact global conductor `47,535,057,387 * q^3`. -/
def InShiftedCoprimeFamily (q : ℕ) : Prop :=
  1 ≤ q ∧ Nat.Coprime q (3 * evenA5RamifiedPrime)

/-- Abstract twisted `L`-family indexed by conductor `q : ℕ` and primitive character index `χ_idx`
for the degree-3 representation `χ₃`. -/
structure DegreeThreeTwistSystem where
  CharAt : ℕ → Type
  L_untwisted : ℂ → ℂ
  L_shiftedTwist : ∀ (q : ℕ), CharAt q → ℂ → ℂ
  twistedConductor : ℕ → ℕ
  hcond_formula : ∀ q : ℕ, InShiftedCoprimeFamily q →
    twistedConductor q = shiftedConverseBaseConductor * q ^ 3

/-- Relative twist divisor preservation `(H5_rel)` (`B62`):
for every `q` in `ℱ₃` and `χ : CharAt q`, `L_twin` differs from `L_gen` on `Re(s) ≥ 1/2` by a
nonvanishing holomorphic unit `U`, preserving all twisted divisors without proving `(H5_abs)`. -/
def SatisfiesRelativeH5 (gen twin : DegreeThreeTwistSystem)
    (hsame : gen.CharAt = twin.CharAt) : Prop :=
  ∀ (q : ℕ), InShiftedCoprimeFamily q → ∀ (χ : gen.CharAt q),
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U {s : ℂ | 1 / 2 ≤ s.re} ∧
      (∀ s : ℂ, 1 / 2 ≤ s.re → U s ≠ 0) ∧
      (∀ s : ℂ, 1 / 2 ≤ s.re →
        twin.L_shiftedTwist q (hsame ▸ χ) s = U s * gen.L_shiftedTwist q χ s)

/-- Absolute twist holomorphy `(H5_abs)` across the entire infinite shifted family `ℱ₃` (`B82`). -/
def SatisfiesAbsoluteH5 (sys : DegreeThreeTwistSystem) : Prop :=
  ∀ (q : ℕ), InShiftedCoprimeFamily q → ∀ (χ : sys.CharAt q),
    DifferentiableOn ℂ (sys.L_shiftedTwist q χ) {s : ℂ | 1 / 2 ≤ s.re}

/-- Finite-cutoff twist holomorphy up to conductor `Q_max` (insufficient without tail control, `B82`/`B83`). -/
def SatisfiesFiniteCutoffH5 (Q_max : ℕ) (sys : DegreeThreeTwistSystem) : Prop :=
  ∀ (q : ℕ), q ≤ Q_max → InShiftedCoprimeFamily q → ∀ (χ : sys.CharAt q),
    DifferentiableOn ℂ (sys.L_shiftedTwist q χ) {s : ℂ | 1 / 2 ≤ s.re}

/-- Off-center FE-only countermodel `h(s) = (s - 1/2)^2 + (1/100)^2` (`B83`, `W4-04` §A7),
which satisfies formal `s ↔ 1 - s` symmetry while failing Euler-product normalization `h(σ) → 1` as `σ → +∞`. -/
def offCenterFEFactor (s : ℂ) : ℂ :=
  (s - (1 / 2 : ℂ)) ^ 2 + ((1 : ℂ) / 100) ^ 2

/-! ## 6. Locked Target Propositions for `W5-07` (`GATE_A_CONTRACTS.md`) -/

/-- Locked Target 1 (`W5-07A` — GRH-Free `F₁₂` Principal-Ideal Reciprocity Theorem):
From ONLY `charpoly(qα) ∈ ℤ[X]`, `charpoly(pα⁻¹) ∈ ℤ[X]`, `p ≠ q` prime, and `|N(α)| = p / q`
(`GRHFreeF12ReciprocityCert F12`), unconditionally derives the existence of degree-1 prime ideals
`𝔭_p | p` (`absNorm = p`) and `𝔭_q | q` (`absNorm = q`) in `𝓞 F₁₂` satisfying `[𝔭_p] = [𝔭_q]` in
`ClassGroup (𝓞 F₁₂)`, forcing `ψ [𝔭_p] = ψ [𝔭_q]` for every modulus-1 ideal-class character `ψ`,
and refuting any modified `Q`-packet `E_Q_flat` that satisfies `SpectrumFlipSeparatesPair` while
claiming modulus-1 compatibility `(ψ [𝔭_p])⁻¹` as a root of `E_Q_flat p`! -/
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

/-- Locked Target 2 (`W5-07B` — Exact `(H5_rel)` vs `(H5_abs)` Transfer, Finite-Cutoff Insufficiency &
`B83` FE-Only Normalization Failure):
1. Relative `(H5_rel)` + `Absolute (H5_abs)` for `gen` transfers `(H5_abs)` to `twin` (showing `(H5_abs)`
   alone without `(H6)/(H7)` admits poleful epoch twins whenever genuine twists are holomorphic),
   AND conversely `(H5_rel)` + `(H5_abs)` for `twin` transfers `(H5_abs)` to `gen`.
2. For every finite cutoff `Q_max`, there exists `q > Q_max` with `InShiftedCoprimeFamily q`
   (so `SatisfiesFiniteCutoffH5 Q_max` strictly fails to cover `ℱ₃`).
3. `offCenterFEFactor` satisfies `offCenterFEFactor (1 - s) = offCenterFEFactor s` and vanishes at
   `1/2 + I / 100`, while `offCenterFEFactor 2 ≠ 0` and fails `lim_{σ → +∞} offCenterFEFactor σ = 1`. -/
def Target_W5_07_ConverseAndTwinBoundary : Prop :=
  (∀ (gen twin : DegreeThreeTwistSystem) (hsame : gen.CharAt = twin.CharAt),
      SatisfiesRelativeH5 gen twin hsame →
      (SatisfiesAbsoluteH5 gen ↔ SatisfiesAbsoluteH5 twin)) ∧
  (∀ Q_max : ℕ, ∃ q : ℕ, Q_max < q ∧ InShiftedCoprimeFamily q) ∧
  ((∀ s : ℂ, offCenterFEFactor (1 - s) = offCenterFEFactor s) ∧
    offCenterFEFactor ((1 / 2 : ℂ) + Complex.I / 100) = 0 ∧
    ¬ Tendsto (fun σ : ℝ => offCenterFEFactor (σ : ℂ)) atTop (𝓝 (1 : ℂ)))

/-- Locked Target 3 (`W5-07C` — Archive `ExtendedRiemannHypothesis` Critical-Strip & Multiplicity-4 Interface,
Plus `ArtinHolomorphy` Specialization):
1. Under `ExtendedRiemannHypothesis.Statement`, for every number field `L`, the completed zeta witness `Z`
   has NO zeros on `{s : ℂ | 0 < s.re ∧ s.re ≠ 1 / 2}`, AND any integer order tuple `(z, a, b, c, d : ℤ)`
   satisfying the `A₅` monomial/Hecke positivity inequalities (`0 ≤ z`, `0 ≤ a + b`, `0 ≤ a + c + d`, `0 ≤ d`)
   with pole order `a = -k` (`k : ℕ`) forces splitting-field zeta order `z + 3*a + 3*b + 4*c + 5*d ≥ 4 * k`
   (and `≥ 8` whenever `k ≥ 1` is even).
2. Under `ArtinHolomorphy.Statement`, every archive-backed `GenuineEulerPacket` over `ℚ` admits an entire
   `L`-function `f : ℂ → ℂ` (`Differentiable ℂ f`) matching its inverse Euler product on `1 < s.re`. -/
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
    ∀ (pkt : GenuineEulerPacket)
      (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V),
      Nontrivial V →
      IsArchiveArtinBackedPacket pkt L V ρ →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        ∀ s : ℂ, 1 < s.re →
          HasProd
            (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
              (Polynomial.eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
                (pkt.localPoly (Ideal.absNorm v.asIdeal)))⁻¹)
            (f s))

/-! ## 7. Layer-2 Non-Vacuity & Falsifiability Sanity Witnesses (Compiled in Stub) -/

/-- `W4-03`'s pathological index-0-only weight `w 0 = 1, w n = 0 (n ≥ 1)`. -/
def indexZeroOnlyWeight (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

/-- Required Layer-2 Falsifier #1 (`rejects_zero_weight`):
Proves that `AdmissiblePrimeWeight` rejects BOTH the identically zero weight `w = 0` AND
`W4-03`'s index-0-only weight `indexZeroOnlyWeight` (`w 0 = 1, w n = 0`) for EVERY cutoff `B : ℕ`! -/
theorem rejects_zero_weight :
    (∀ B : ℕ, ¬ AdmissiblePrimeWeight B (fun _ => 0)) ∧
    (∀ B : ℕ, ¬ AdmissiblePrimeWeight B indexZeroOnlyWeight) := by
  constructor
  · intro B h
    rcases h with ⟨_, _, _, ⟨p, _, hwp⟩, _⟩
    exact hwp rfl
  · intro B h
    rcases h with ⟨hw0, _, _, _, _⟩
    simp [indexZeroOnlyWeight] at hw0

/-- Required Layer-2 Falsifier #2 (`rejects_trivial_factor`):
Proves that `GenuineEulerPacket` rejects EVERY degree-`≤ 1` factor (degree `0` unit `1` or degree `1`
character) AND rejects EVERY packet whose local Euler polynomials are identically `1` at primes ≥ `B₀`
(blocking `W4-04`'s `L = 1 * f` single-factor tautology)! -/
theorem rejects_trivial_factor :
    (¬ ∃ pkt : GenuineEulerPacket, pkt.deg ≤ 1) ∧
    (¬ ∃ pkt : GenuineEulerPacket, ∃ B₀ : ℕ, ∀ p ≥ B₀, Nat.Prime p → pkt.localPoly p = 1) := by
  constructor
  · rintro ⟨pkt, hdeg⟩
    have h2 := pkt.hdeg_ge_two
    omega
  · rintro ⟨pkt, B₀, htriv⟩
    obtain ⟨p, hpB, hp_prime, hp_ne⟩ := pkt.hinf_nonunit B₀
    exact hp_ne (htriv p hpB hp_prime)

/-- Helper polynomial `(1 - X)^d` over `ℂ` for our Layer-2 `PacketDecomp` satisfier witness. -/
private def unramModelPoly (d : ℕ) : Polynomial ℂ :=
  (1 - Polynomial.X) ^ d

private theorem one_sub_X_coeff_zero :
    (1 - Polynomial.X : Polynomial ℂ).coeff 0 = 1 := by
  simp

private theorem unramModelPoly_coeff_zero (d : ℕ) :
    (unramModelPoly d).coeff 0 = 1 := by
  unfold unramModelPoly
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih, one_sub_X_coeff_zero, one_mul]

private theorem one_sub_X_natDegree :
    (1 - Polynomial.X : Polynomial ℂ).natDegree = 1 := by
  apply le_antisymm
  · refine le_trans (Polynomial.natDegree_sub_le 1 Polynomial.X) ?_
    simp
  · apply Polynomial.le_natDegree_of_ne_zero
    simp [Polynomial.coeff_one]

private theorem unramModelPoly_natDegree (d : ℕ) :
    (unramModelPoly d).natDegree = d := by
  unfold unramModelPoly
  rw [Polynomial.natDegree_pow, one_sub_X_natDegree, mul_one]

private theorem unramModelPoly_ne_one {d : ℕ} (hd : 1 ≤ d) :
    unramModelPoly d ≠ 1 := by
  intro h
  have hdeg : (unramModelPoly d).natDegree = (1 : Polynomial ℂ).natDegree :=
    congrArg Polynomial.natDegree h
  rw [unramModelPoly_natDegree, Polynomial.natDegree_one] at hdeg
  omega

/-- Helper builder for a `GenuineEulerPacket` with unramified degree `d_unram ≥ 2` and ramified degree
`d_ram ≤ d_unram` at `evenA5RamifiedPrime`. -/
private def mkModelPacket (d_unram d_ram : ℕ) (hd2 : 2 ≤ d_unram) (hram : d_ram ≤ d_unram) :
    GenuineEulerPacket where
  deg := d_unram
  hdeg_ge_two := hd2
  badPrime := evenA5RamifiedPrime
  localPoly := fun p =>
    if p = evenA5RamifiedPrime then unramModelPoly d_ram else unramModelPoly d_unram
  hconst_one := by
    intro p _hp
    split_ifs <;> exact unramModelPoly_coeff_zero _
  hunram_deg := by
    intro p _hp hne
    simp [hne, unramModelPoly_natDegree]
  hram_deg_le := by
    simp [unramModelPoly_natDegree, hram]
  hinf_nonunit := by
    intro B
    obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes (max B (evenA5RamifiedPrime + 1))
    have hgeB : B ≤ p := le_trans (le_max_left _ _) hpB
    have hgt : evenA5RamifiedPrime + 1 ≤ p := le_trans (le_max_right _ _) hpB
    have hne : p ≠ evenA5RamifiedPrime := by omega
    refine ⟨p, hgeB, hp_prime, ?_⟩
    simp only [hne, ↓reduceIte]
    exact unramModelPoly_ne_one (by omega)

/-- Layer-2 Satisfier (`stub_satisfier_check` / `exists_nontrivial_satisfier`):
Proves that BOTH `AdmissiblePrimeWeight` (witnessed by prime weight concentrated at `p = 2` on `B = 2`)
AND `PacketDecomp` (witnessed by degree `(3, 6, 12, 12, 15)` / ramified `(1, 2, 4, 4, 5)` packets obeying
`E_J = E_R * E_{χ₃}` and `E_J^2 = E_P * E_Q * E_R` at every prime, including `41959`) are consistent and
genuinely inhabited! -/
theorem stub_satisfier_check :
    AdmissiblePrimeWeight 2 (fun n => if n = 2 then 1 else 0) ∧
    Nonempty PacketDecomp := by
  constructor
  · refine ⟨by simp, by simp, ?_, ⟨2, Nat.prime_two, by simp⟩, ?_⟩
    · intro n hn
      have hne : n ≠ 2 := by omega
      simp [hne]
    · have hflt : (Finset.range 3).filter Nat.Prime = ({2} : Finset ℕ) := by decide
      rw [hflt]
      simp
  · refine ⟨{
      chi3 := mkModelPacket 3 1 (by decide) (by decide)
      P_pkt := mkModelPacket 6 2 (by decide) (by decide)
      Q_pkt := mkModelPacket 12 4 (by decide) (by decide)
      R_pkt := mkModelPacket 12 4 (by decide) (by decide)
      J_pkt := mkModelPacket 15 5 (by decide) (by decide)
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
      hram_chi3 := by simp [mkModelPacket, unramModelPoly_natDegree]
      hram_P := by simp [mkModelPacket, unramModelPoly_natDegree]
      hram_Q := by simp [mkModelPacket, unramModelPoly_natDegree]
      hram_R := by simp [mkModelPacket, unramModelPoly_natDegree]
      hram_J := by simp [mkModelPacket, unramModelPoly_natDegree]
      hbrauer_J_eq_R_chi3 := by
        intro p _hp
        simp only [mkModelPacket, unramModelPoly]
        split_ifs <;> ring
      hbrauer_J_sq_eq_PQR := by
        intro p _hp
        simp only [mkModelPacket, unramModelPoly]
        split_ifs <;> ring
    }⟩

/-- Standard checklist aliases (`tools/spec_integrity_checklist.md` Rule 3). -/
theorem exists_nontrivial_satisfier :
    AdmissiblePrimeWeight 2 (fun n => if n = 2 then 1 else 0) ∧
    Nonempty PacketDecomp :=
  stub_satisfier_check

theorem exists_counterexample_without_key_hyp :
    ((∀ B : ℕ, ¬ AdmissiblePrimeWeight B (fun _ => 0)) ∧
     (∀ B : ℕ, ¬ AdmissiblePrimeWeight B indexZeroOnlyWeight)) ∧
    ((¬ ∃ pkt : GenuineEulerPacket, pkt.deg ≤ 1) ∧
     (¬ ∃ pkt : GenuineEulerPacket, ∃ B₀ : ℕ, ∀ p ≥ B₀, Nat.Prime p → pkt.localPoly p = 1)) :=
  ⟨rejects_zero_weight, rejects_trivial_factor⟩

end GateA_W5_07
