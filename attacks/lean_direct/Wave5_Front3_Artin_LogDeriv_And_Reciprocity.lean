-- Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean
import ArtinHolomorphy
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-
Offline source; not compiler-checked here.
The requested quintic is S5, and its stated mod-13 factorization is false.
This file proves corrected polynomial identities, a genuine conditional
archive Euler-product bridge, conditional analytic pole exclusion, and
actual ideal algebra plus polynomial reciprocity certificates.
It does not assert an unconditional Artin theorem, a finite-twist converse,
or the full NumberField norm-to-ClassGroup reciprocity theorem.
-/

noncomputable section

namespace Wave5Front3

open NumberField IsDedekindDomain Filter Topology

inductive A5Class where
  | one | two | three | fiveA | fiveB
  deriving DecidableEq

section RingIdentities

variable {A : Type*} [CommRing A]

def qA (a x : A) : A := 1 - (a - 1) * x + x ^ 2
def qB (a x : A) : A := 1 + a * x + x ^ 2
def c5 (x : A) : A := 1 + x + x ^ 2 + x ^ 3 + x ^ 4

def e3a (a x : A) : A5Class → A
  | .one => (1 - x) ^ 3
  | .two => (1 - x) * (1 + x) ^ 2
  | .three => 1 - x ^ 3
  | .fiveA => (1 - x) * qA a x
  | .fiveB => (1 - x) * qB a x

def e3b (a x : A) : A5Class → A
  | .one => (1 - x) ^ 3
  | .two => (1 - x) * (1 + x) ^ 2
  | .three => 1 - x ^ 3
  | .fiveA => (1 - x) * qB a x
  | .fiveB => (1 - x) * qA a x

def e4 (x : A) : A5Class → A
  | .one => (1 - x) ^ 4
  | .two => (1 - x ^ 2) ^ 2
  | .three => (1 - x) * (1 - x ^ 3)
  | .fiveA => c5 x
  | .fiveB => c5 x

def e5 (x : A) : A5Class → A
  | .one => (1 - x) ^ 5
  | .two => (1 - x) * (1 - x ^ 2) ^ 2
  | .three => (1 - x) * (1 + x + x ^ 2) ^ 2
  | .fiveA => 1 - x ^ 5
  | .fiveB => 1 - x ^ 5

def eR (a x : A) (c : A5Class) : A := e3b a x c * e4 x c * e5 x c

def eJ (x : A) : A5Class → A
  | .one => (1 - x) ^ 15
  | .two => (1 - x) ^ 7 * (1 + x) ^ 8
  | .three => (1 - x ^ 3) ^ 5
  | .fiveA => (1 - x ^ 5) ^ 3
  | .fiveB => (1 - x ^ 5) ^ 3

theorem qA_mul_qB (a x : A) (ha : a ^ 2 = a + 1) :
    qA a x * qB a x = c5 x := by
  unfold qA qB c5
  linear_combination -x ^ 2 * ha

theorem one_sub_fifth (a x : A) (ha : a ^ 2 = a + 1) :
    1 - x ^ 5 = (1 - x) * (qA a x * qB a x) := by
  rw [qA_mul_qB a x ha]
  unfold c5
  ring

/-- Abstract A5 identity for the explicitly chosen representation
    J = 3a tensor 5 = 3a + 3b + 4 + 5 and R = 3b + 4 + 5.
    This does not assert that the requested quintic has Galois group A5. -/
theorem all_five_euler_identities (a x : A) (ha : a ^ 2 = a + 1)
    (c : A5Class) : eJ x c = eR a x c * e3a a x c := by
  have hp := qA_mul_qB a x ha
  have hf := one_sub_fifth a x ha
  cases c with
  | one => simp only [eJ, eR, e3a, e3b, e4, e5]; ring
  | two => simp only [eJ, eR, e3a, e3b, e4, e5]; ring
  | three => simp only [eJ, eR, e3a, e3b, e4, e5]; ring
  | fiveA =>
      simp only [eJ, eR, e3a, e3b, e4, e5, hf, ← hp]
      ring
  | fiveB =>
      simp only [eJ, eR, e3a, e3b, e4, e5, hf, ← hp]
      ring

end RingIdentities

open Polynomial

def requestedF13 : (ZMod 13)[X] := X ^ 5 - X ^ 3 + X ^ 2 + X - 1
def correctCubic13 : (ZMod 13)[X] := X ^ 3 + X ^ 2 - 6 * X + 2

theorem corrected_mod13_factorization :
    requestedF13 = (X + 4) * (X - 5) * correctCubic13 := by
  unfold requestedF13 correctCubic13
  have h13 : (13 : (ZMod 13)[X]) = 0 := by
    change ((13 : ℕ) : (ZMod 13)[X]) = 0
    exact CharP.cast_eq_zero _ 13
  linear_combination
    (2 * (X : (ZMod 13)[X]) ^ 3 + X ^ 2 - 9 * X + 3) * h13

theorem corrected_cubic13_has_no_root :
    ∀ t : ZMod 13, t ^ 3 + t ^ 2 - 6 * t + 2 ≠ 0 := by
  decide

theorem original_claimed_mod13_factorization_is_false :
    requestedF13 ≠
      (X + 2) * (X + 5) * (X ^ 3 + 5 * X ^ 2 + 2 * X - 1) := by
  intro h
  have hc := congrArg (fun P : (ZMod 13)[X] => P.eval 0) h
  norm_num [requestedF13] at hc
  exact absurd hc (by decide)


/-! Genuine archive bridge. Every constituent is an actual representation
of a Galois group of number fields, with the archive irreducibility and
nontrivial-action hypotheses. No chosen constant functions occur. -/

abbrev QPlace := HeightOneSpectrum (𝓞 ℚ)

def localTerm (P : QPlace → ℂ → ℂ) (s : ℂ) (v : QPlace) : ℂ :=
  (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹

def productR (F : Fin 4 → ℂ → ℂ) (s : ℂ) : ℂ :=
  F 1 s * F 2 s * F 3 s

def productJ (F : Fin 4 → ℂ → ℂ) (s : ℂ) : ℂ :=
  productR F s * F 0 s

def localR (P : Fin 4 → QPlace → ℂ → ℂ) (s : ℂ) (v : QPlace) : ℂ :=
  localTerm (P 1) s v * localTerm (P 2) s v * localTerm (P 3) s v

def localJ (P : Fin 4 → QPlace → ℂ → ℂ) (s : ℂ) (v : QPlace) : ℂ :=
  localR P s v * localTerm (P 0) s v

section ArchiveBridge

variable {L : Type} [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]

theorem archive_four_constituents
    (hAH : ArtinHolomorphy.Statement)
    (V : Fin 4 → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (L ≃ₐ[ℚ] L) (V i))
    (hV : ∀ i, Nontrivial (V i))
    (hirr : ∀ i, ∀ W : Submodule ℂ (V i),
      (∀ g, ∀ x ∈ W, ρ i g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnt : ∀ i, ∃ g, ρ i g ≠ 1)
    (P : Fin 4 → QPlace → ℂ → ℂ)
    (hP : ∀ i v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor (ρ i) v (P i v)) :
    ∃ F : Fin 4 → ℂ → ℂ,
      (∀ i, Differentiable ℂ (F i)) ∧
      (∀ (i : Fin 4) (s : ℂ), 1 < s.re → HasProd (localTerm (P i) s) (F i s)) := by
  classical
  have hone : ∀ i : Fin 4, ∃ f : ℂ → ℂ,
      Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → HasProd (localTerm (P i) s) (f s) := by
    intro i
    exact (hAH ℚ L (V i) (ρ i) (hV i) (hirr i) (hnt i)).2 (P i) (hP i)
  choose F hF hprod using hone
  exact ⟨F, hF, hprod⟩

end ArchiveBridge

theorem constituent_product_bridge
    (P : Fin 4 → QPlace → ℂ → ℂ) (F : Fin 4 → ℂ → ℂ)
    (hF : ∀ i, Differentiable ℂ (F i))
    (hprod : ∀ (i : Fin 4) (s : ℂ), 1 < s.re → HasProd (localTerm (P i) s) (F i s)) :
    Differentiable ℂ (productR F) ∧
    Differentiable ℂ (productJ F) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (localR P s) (productR F s)) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (localJ P s) (productJ F s)) := by
  have hR : Differentiable ℂ (productR F) :=
    ((hF 1).mul (hF 2)).mul (hF 3)
  have hJ : Differentiable ℂ (productJ F) := hR.mul (hF 0)
  have hRP : ∀ s : ℂ, 1 < s.re → HasProd (localR P s) (productR F s) := by
    intro s hs
    exact ((hprod 1 s hs).mul (hprod 2 s hs)).mul (hprod 3 s hs)
  refine ⟨hR, hJ, hRP, ?_⟩
  intro s hs
  exact (hRP s hs).mul (hprod 0 s hs)

/-- Independent candidates LJ and LR must equal the actual products on
    the convergence half-plane, by uniqueness of HasProd. No division
    at common zeros is used. -/
theorem candidate_product_identity
    (P : Fin 4 → QPlace → ℂ → ℂ) (F : Fin 4 → ℂ → ℂ)
    (hprod : ∀ (i : Fin 4) (s : ℂ), 1 < s.re → HasProd (localTerm (P i) s) (F i s))
    (LR LJ : ℂ → ℂ)
    (hLR : ∀ s : ℂ, 1 < s.re → HasProd (localR P s) (LR s))
    (hLJ : ∀ s : ℂ, 1 < s.re → HasProd (localJ P s) (LJ s)) :
    ∀ s : ℂ, 1 < s.re → LJ s = LR s * F 0 s := by
  intro s hs
  have hR : HasProd (localR P s) (productR F s) :=
    ((hprod 1 s hs).mul (hprod 2 s hs)).mul (hprod 3 s hs)
  have hJ : HasProd (localJ P s) (productJ F s) :=
    hR.mul (hprod 0 s hs)
  have heqR : LR s = productR F s := (hLR s hs).unique hR
  have heqJ : LJ s = productJ F s := (hLJ s hs).unique hJ
  rw [heqJ, heqR]
  rfl

/-- A connected, open meromorphic continuation of the full Euler product.
    Assigned values at poles are irrelevant to its meromorphic germ. -/
structure EulerContinuation
    (P : QPlace → ℂ → ℂ) (F : ℂ → ℂ) (Ω : Set ℂ) : Prop where
  isOpen : IsOpen Ω
  isConnected : IsConnected Ω
  contains_halfplane : ∀ s : ℂ, 1 < s.re → s ∈ Ω
  meromorphic : MeromorphicOn F Ω
  euler : ∀ s : ℂ, 1 < s.re → HasProd (localTerm P s) (F s)

/-- A genuine simple pole, independent of the assigned value at its center. -/
def HasSimplePoleWithResidue (F : ℂ → ℂ) (s₀ r : ℂ) : Prop :=
  r ≠ 0 ∧ MeromorphicAt F s₀ ∧
    Tendsto (fun z : ℂ => (z - s₀) * F z) (𝓝[≠] s₀) (𝓝 r)

theorem residue_unique {F : ℂ → ℂ} {s₀ r r' : ℂ}
    (hr : HasSimplePoleWithResidue F s₀ r)
    (hr' : HasSimplePoleWithResidue F s₀ r') : r = r' := by
  exact tendsto_nhds_unique hr.2.2 hr'.2.2

/-- The estimate is on the actual germ of F. No regularity of F at s₀
    is a premise. Connectedness and the Euler product belong to the
    continuation data in the main file; they ensure which F is meant. -/
theorem exclude_simple_pole_of_punctured_bound
    {F : ℂ → ℂ} {s₀ r k : ℂ} {B : ℝ}
    (hbound : ∀ᶠ z : ℂ in 𝓝[≠] s₀, ‖((z - s₀) * F z) * k‖ ≤ B)
    (hgap : B < ‖r‖ * ‖k‖) :
    ¬ HasSimplePoleWithResidue F s₀ r := by
  intro hp
  have hlim : Tendsto (fun z : ℂ => ‖((z - s₀) * F z) * k‖)
      (𝓝[≠] s₀) (𝓝 ‖r * k‖) :=
    (hp.2.2.mul_const k).norm
  have hle : ‖r * k‖ ≤ B := le_of_tendsto hlim hbound
  have hle' : ‖r‖ * ‖k‖ ≤ B := by
    simpa only [norm_mul] using hle
  exact (not_lt_of_ge hle') hgap

/-- The elementary arithmetic step after an actual explicit-formula
    identity and all remainder bounds have been certified. -/
theorem detector_gap
    {D C residue kernel : ℂ} {A B : ℝ}
    (hidentity : D = residue * kernel + C)
    (hD : ‖D‖ ≤ A) (hC : ‖C‖ ≤ B)
    (hgap : A + B < ‖residue‖ * ‖kernel‖) : False := by
  have heq : residue * kernel = D - C := by
    rw [hidentity]
    ring
  have hle : ‖residue‖ * ‖kernel‖ ≤ A + B := by
    calc
      ‖residue‖ * ‖kernel‖ = ‖residue * kernel‖ := (norm_mul _ _).symm
      _ = ‖D - C‖ := congrArg norm heq
      _ ≤ ‖D‖ + ‖C‖ := norm_sub_le _ _
      _ ≤ A + B := add_le_add hD hC
  exact (not_lt_of_ge hle) hgap


/-- Positive integer residue supplies a unit lower bound, once an
    actual detector identity and remainder bounds are available. -/
theorem quantized_detector_gap
    (m : ℕ) (hm : 0 < m) {D C k : ℂ} {A B : ℝ}
    (hidentity : D = (m : ℂ) * k + C)
    (hD : ‖D‖ ≤ A) (hC : ‖C‖ ≤ B)
    (hgap : A + B < ‖k‖) : False := by
  have hmNat : 1 ≤ m := hm
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmNat
  have hmNorm : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    simpa using hmReal
  have hmul : ‖k‖ ≤ ‖(m : ℂ)‖ * ‖k‖ := by
    nlinarith [norm_nonneg k]
  exact detector_gap hidentity hD hC (lt_of_lt_of_le hgap hmul)

/-- The continuation is bound to an actual archive Euler factor family.
    The punctured-neighborhood estimate is an additional analytic
    certificate, not a consequence asserted from finitely many primes. -/
theorem genuine_continuation_excludes_simple_pole
    {L V : Type} [Field L] [NumberField L] [Algebra ℚ L]
    [IsGalois ℚ L] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V)
    (_hirr : ∀ W : Submodule ℂ V,
      (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (_hnt : ∃ g, ρ g ≠ 1)
    (P : QPlace → ℂ → ℂ)
    (_hP : ∀ v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v (P v))
    {F : ℂ → ℂ} {Ω : Set ℂ} {s₀ r k : ℂ} {B : ℝ}
    (_hcont : EulerContinuation P F Ω) (_hs₀ : s₀ ∈ Ω)
    (hbound : ∀ᶠ z : ℂ in 𝓝[≠] s₀, ‖((z - s₀) * F z) * k‖ ≤ B)
    (hgap : B < ‖r‖ * ‖k‖) :
    ¬ HasSimplePoleWithResidue F s₀ r :=
  exclude_simple_pole_of_punctured_bound hbound hgap

/-- A simple pole of L gives coefficient +1 in -L'/L. -/
theorem negative_log_derivative_pole_sign
    (s₀ z : ℂ) (hz : z - s₀ ≠ 0) :
    (z - s₀) *
      (-(deriv (fun w : ℂ => (w - s₀)⁻¹) z) / (z - s₀)⁻¹) = 1 := by
  have hd : HasDerivAt (fun w : ℂ => w - s₀) 1 z :=
    (hasDerivAt_id z).sub_const s₀
  have hdi : HasDerivAt (fun w : ℂ => (w - s₀)⁻¹) (-1 / (z - s₀) ^ 2) z :=
    hd.inv hz
  rw [hdi.deriv]
  field_simp [hz]

/-- A simple zero of L gives coefficient -1 in -L'/L. -/
theorem negative_log_derivative_zero_sign
    (s₀ z : ℂ) (hz : z - s₀ ≠ 0) :
    (z - s₀) *
      (-(deriv (fun w : ℂ => w - s₀) z) / (z - s₀)) = -1 := by
  have hd : HasDerivAt (fun w : ℂ => w - s₀) 1 z :=
    (hasDerivAt_id z).sub_const s₀
  rw [hd.deriv]
  field_simp [hz]

/-- Exact extraction from the ERH archive: its normalized zeta is
    nonzero at one. This is not an Artin-holomorphy implication. -/
theorem archive_erh_normalizer_nonzero_at_one
    (hERH : ExtendedRiemannHypothesis.Statement)
    (K : Type) [Field K] [NumberField K] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta K s) ∧
      Z 1 ≠ 0 := by
  obtain ⟨Z, hZ, hEq, hZeros⟩ := hERH K
  refine ⟨Z, hZ, hEq, ?_⟩
  intro hOne
  have hBad := hZeros 1 (by norm_num) hOne
  norm_num at hBad

section IdealIdentity

variable {A : Type*} [CommRing A]

def pairIdeal (a b : A) : Ideal A :=
  Ideal.span ({a} : Set A) ⊔ Ideal.span ({b} : Set A)

theorem principal_pair_relation (p q b c : A) (hbc : b * c = p * q) :
    Ideal.span ({c} : Set A) * pairIdeal p b =
      Ideal.span ({p} : Set A) * pairIdeal q c := by
  unfold pairIdeal
  rw [Ideal.mul_sup, Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton]
  rw [mul_comm c p, mul_comm c b, hbc]
  exact sup_comm _ _

end IdealIdentity

/-- The norm arithmetic remaining after the genuine ideal bounds and
norm relation have been proved.  It does not stand in for those bounds. -/
theorem prime_norm_recognition
    (p q A B : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hAp : A ∣ p) (hbalance : A * q = p * B) :
    A = p ∧ B = q := by
  rcases (Nat.dvd_prime hp).mp hAp with hA | hA
  · have hpdq : p ∣ q := by
      refine ⟨B, ?_⟩
      simpa [hA] using hbalance
    rcases (Nat.dvd_prime hq).mp hpdq with hp1 | heq
    · exact False.elim (hp.ne_one hp1)
    · exact False.elim (hpq heq)
  · refine ⟨hA, ?_⟩
    have hb : p * q = p * B := by simpa [hA] using hbalance
    exact (mul_left_cancel₀ hp.ne_zero hb).symm

section PolynomialCertificates

variable {A : Type*} [CommRing A]

def benchmark (t : A) : A := t ^ 5 - t ^ 3 + t ^ 2 + t - 1

def qaOne (t : A) : A :=
  -4 * t ^ 4 + 8 * t ^ 3 - 12 * t ^ 2 + 20 * t - 21

def piaOne (t : A) : A :=
  -4 * t ^ 4 - 8 * t ^ 3 - 12 * t ^ 2 - 28 * t - 31

def qaTwo (t : A) : A :=
  -6 * t ^ 4 + 18 * t ^ 3 - 48 * t ^ 2 + 138 * t - 209

def piaTwo (t : A) : A :=
  -6 * t ^ 4 - 18 * t ^ 3 - 48 * t ^ 2 - 150 * t - 229

def qaThree (t : A) : A :=
  -t ^ 4 - 3 * t ^ 3 - 8 * t ^ 2 - 25 * t + 151

def piaThree (t : A) : A :=
  t ^ 4 + 2 * t ^ 3 + 3 * t ^ 2 + 7 * t + 44

theorem certificate_one (t : A) (h : benchmark t = 0) :
    qaOne t * (t + 2) = 23 * (t - 2) ∧
    piaOne t * (t - 2) = 29 * (t + 2) ∧
    qaOne t * piaOne t = 667 := by
  dsimp [benchmark] at h
  dsimp [qaOne, piaOne]
  constructor
  · linear_combination (-4 : A) * h
  constructor
  · linear_combination (-4 : A) * h
  · linear_combination (16 * t ^ 3 + 48 * t + 16) * h

theorem certificate_two (t : A) (h : benchmark t = 0) :
    qaTwo t * (t + 3) = 211 * (t - 3) ∧
    piaTwo t * (t - 3) = 227 * (t + 3) ∧
    qaTwo t * piaTwo t = 47897 := by
  dsimp [benchmark] at h
  dsimp [qaTwo, piaTwo]
  constructor
  · linear_combination (-6 : A) * h
  constructor
  · linear_combination (-6 : A) * h
  · linear_combination (36 * t ^ 3 + 288 * t + 36) * h

theorem certificate_three (t : A) (h : benchmark t = 0) :
    qaThree t * (t - 3) = 227 * (t - 2) ∧
    piaThree t * (t - 2) = 29 * (t - 3) ∧
    qaThree t * piaThree t = 6583 := by
  dsimp [benchmark] at h
  dsimp [qaThree, piaThree]
  constructor
  · linear_combination (-1 : A) * h
  constructor
  · linear_combination h
  · linear_combination (-t ^ 3 - 5 * t ^ 2 - 18 * t - 61) * h

end PolynomialCertificates


theorem certificate_primes :
    Nat.Prime 23 ∧ Nat.Prime 29 ∧ Nat.Prime 211 ∧ Nat.Prime 227 := by
  norm_num

theorem integrality_does_not_fix_quintic_norm :
    (23 : ℚ) * (29 / 23) = 29 ∧
    (29 : ℚ) / (29 / 23) = 23 ∧
    (29 / 23 : ℚ) ^ 5 ≠ 29 / 23 := by
  norm_num

theorem rational_constant_not_an_integral_coefficient :
    ¬ ∃ z : ℤ, (z : ℚ) = 57 / 13 := by
  rintro ⟨z, hz⟩
  have hq : (13 : ℚ) * (z : ℚ) = 57 := by linarith
  have hi : (13 : ℤ) * z = 57 := by exact_mod_cast hq
  omega

end Wave5Front3
