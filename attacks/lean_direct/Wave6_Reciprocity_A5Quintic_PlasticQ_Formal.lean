import Mathlib
import ArtinHolomorphy
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-!
# W6-L3: partial offline source candidate

No Lean compiler was available or invoked. This file is not a completed or
kernel-verified implementation of the full requested batch.

Included:
* Exact integer-polynomial Bezout and finite-field arithmetic certificates.
* Three reciprocity numerator/denominator polynomial certificates.
* An all-rational cubic-obstruction proof in the actual three-coordinate
  algebra with rho^3 = rho + 1, including the square-69 step and controls.
* A conditional four-constituent bridge using the archive's actual
  Representation and IsEulerFactor definitions.

Missing formal bridges:
* Reduced fractional ideals, ideal norms, and ClassGroup.mk0 reciprocity.
* The resultant/discriminant determinant identities, polynomial
  irreducibility conclusions, and Galois-group identifications.
* Frobenius-orbit Vandermonde certificates and the specified E_J/E_R
  representation identities. Those W5 definitions were not supplied.

The two archive modules are imported unchanged. Their conjecture proof
constants are never used below; the Artin bridge takes its conjecture as
an explicit hypothesis. Audit the new declarations using the commands at
this file's end.

Exact offline SymPy checks, not Lean theorems in this file:
  disc(f)=1609; disc(g)=2209; disc(h)=1024000000.
  h has type (1,2,2) at 23,37 and type (1,1,3) at 7,11.
  h is irreducible at 31,47,3,13. For the orbit ordered by Frobenius,
  its Vandermonde has residues 8,40,1,6 at those four respective primes.
  Relative to +32000, the signs are +,+,-,-. These fix the names 5A,5B.

A Bezout constant alone does not determine a resultant. Modular cycle
patterns of D5 do not exclude A5, since D5 is a subgroup of A5.
-/

noncomputable section

namespace QuinticCertificates
open Polynomial

variable {R : Type*} [CommRing R]

def f (R : Type*) [CommRing R] : R[X] :=
  X ^ 5 - X ^ 3 + X ^ 2 + X - 1

def g (R : Type*) [CommRing R] : R[X] :=
  X ^ 5 - 2 * X ^ 4 + 2 * X ^ 3 - X ^ 2 + 1

def h (R : Type*) [CommRing R] : R[X] := X ^ 5 + 20 * X + 16

def df (R : Type*) [CommRing R] : R[X] := 5 * X ^ 4 - 3 * X ^ 2 + 2 * X + 1

def dg (R : Type*) [CommRing R] : R[X] :=
  5 * X ^ 4 - 8 * X ^ 3 + 6 * X ^ 2 - 2 * X

def dh (R : Type*) [CommRing R] : R[X] := 5 * X ^ 4 + 20


theorem f_reduction (p : ℕ) :
    (f ℤ).map (Int.castRingHom (ZMod p)) = f (ZMod p) := by simp [f]

theorem g_reduction (p : ℕ) :
    (g ℤ).map (Int.castRingHom (ZMod p)) = g (ZMod p) := by simp [g]

theorem h_reduction (p : ℕ) :
    (h ℤ).map (Int.castRingHom (ZMod p)) = h (ZMod p) := by simp [h]

theorem df_correct : (f ℤ).derivative = df ℤ := by
  simp [f, df]

theorem dg_correct : (g ℤ).derivative = dg ℤ := by
  simp [g, dg]; ring

theorem dh_correct : (h ℤ).derivative = dh ℤ := by
  simp [h, dh]

theorem f_bezout :
    (-1590 * X ^ 3 - 2135 * X ^ 2 - 66 * X - 1180) * f ℤ +
    (318 * X ^ 4 + 427 * X ^ 3 - 114 * X ^ 2 + 256 * X + 429) * df ℤ =
    (1609 : ℤ[X]) := by
  unfold f df
  ring

theorem g_bezout :
    (-470 * X ^ 3 + 517 * X ^ 2 + 282 * X + 2209) * g ℤ +
    (94 * X ^ 4 - 141 * X ^ 3 - 423 * X + 141) * dg ℤ =
    (2209 : ℤ[X]) := by
  unfold g dg
  ring

theorem h_bezout :
    (-12800000 * X ^ 3 + 12800000 * X ^ 2 - 12800000 * X + 12800000) * h ℤ +
    (2560000 * X ^ 4 - 2560000 * X ^ 3 + 2560000 * X ^ 2 - 2560000 * X +
      40960000) * dh ℤ = (1024000000 : ℤ[X]) := by
  unfold h dh
  ring

theorem prime_1609 : Nat.Prime 1609 := by decide

theorem square_47 : (47 : ℤ) ^ 2 = 2209 := by decide

theorem square_32000 : (32000 : ℤ) ^ 2 = 1024000000 := by decide

-- A nonzero Bezout constant need not be the exact resultant.
theorem bezout_negative_control :
    (0 : ℤ[X]) * X + 2 * (1 : ℤ[X]) = 2 := by ring

-- f modulo 2 has neither a root nor a quadratic divisor.  The latter
-- finite check is on the two coefficients of its quadratic remainder.
theorem f_mod2_no_root :
    ∀ t : ZMod 2, t ^ 5 - t ^ 3 + t ^ 2 + t - 1 ≠ 0 := by decide

theorem f_mod2_quadratic_remainders :
    ∀ a b : ZMod 2,
      ¬ (a ^ 4 - 3 * a ^ 2 * b - a ^ 2 - a + b ^ 2 + b + 1 = 0 ∧
         a ^ 3 * b - 2 * a * b ^ 2 - a * b - b - 1 = 0) := by decide

theorem f_mod2_division_by_unique_irreducible_quadratic :
    f (ZMod 2) =
      (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + X + 1) + X := by
  have hp : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  unfold f
  linear_combination (-X ^ 4 - 2 * X ^ 3 - X ^ 2 - X - 1) * hp

theorem unique_root_free_monic_quadratic_mod2 :
    ∀ a b : ZMod 2,
      (∀ t : ZMod 2, t ^ 2 + a * t + b ≠ 0) → a = 1 ∧ b = 1 := by decide

theorem f_mod7_factorization :
    f (ZMod 7) = (X ^ 2 + 2 * X + 2) * (X ^ 3 - 2 * X ^ 2 + X + 3) := by
  have hp : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
  unfold f
  linear_combination (-X - 1) * hp

theorem f_mod7_quadratic_no_root :
    ∀ t : ZMod 7, t ^ 2 + 2 * t + 2 ≠ 0 := by decide

theorem f_mod7_cubic_no_root :
    ∀ t : ZMod 7, t ^ 3 - 2 * t ^ 2 + t + 3 ≠ 0 := by decide

-- These g factorizations have A5-compatible type (1,2,2).
-- They DO NOT refute A5; the proper subgroup D5 has these same cycle types.
theorem g_mod11_factorization :
    g (ZMod 11) = (X - 5) * (X ^ 2 - 4 * X + 5) * (X ^ 2 - 4 * X - 4) := by
  have hp : (11 : (ZMod 11)[X]) = 0 := CharP.cast_eq_zero _ 11
  unfold g
  linear_combination (X ^ 4 - 5 * X ^ 3 + 8 * X ^ 2 - 9) * hp

theorem g_mod13_factorization :
    g (ZMod 13) = (X - 2) * (X ^ 2 + 2 * X - 1) * (X ^ 2 - 2 * X - 6) := by
  have hp : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  unfold g
  linear_combination (X ^ 3 - X ^ 2 - 2 * X + 1) * hp

theorem g_mod11_quadratics_no_roots :
    (∀ t : ZMod 11, t ^ 2 - 4 * t + 5 ≠ 0) ∧
    (∀ t : ZMod 11, t ^ 2 - 4 * t - 4 ≠ 0) := by decide

theorem g_mod13_quadratics_no_roots :
    (∀ t : ZMod 13, t ^ 2 + 2 * t - 1 ≠ 0) ∧
    (∀ t : ZMod 13, t ^ 2 - 2 * t - 6 ≠ 0) := by decide

-- Two representatives each of degree patterns (1,2,2) and (1,1,3).
theorem h_mod23_factorization :
    h (ZMod 23) = (X - 6) * (X ^ 2 - 11 * X - 9) * (X ^ 2 - 6 * X + 2) := by
  have hp : (23 : (ZMod 23)[X]) = 0 := CharP.cast_eq_zero _ 23
  unfold h
  linear_combination (X ^ 4 - 7 * X ^ 3 + 14 * X ^ 2 + 10 * X - 4) * hp

theorem h_mod37_factorization :
    h (ZMod 37) = (X - 1) * (X ^ 2 + 13 * X + 15) * (X ^ 2 - 12 * X - 6) := by
  have hp : (37 : (ZMod 37)[X]) = 0 := CharP.cast_eq_zero _ 37
  unfold h
  linear_combination (4 * X ^ 3 + 3 * X ^ 2 - 4 * X - 2) * hp

theorem h_mod7_factorization :
    h (ZMod 7) = (X + 2) * (X + 3) * (X ^ 3 + 2 * X ^ 2 - 2 * X - 2) := by
  have hp : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
  unfold h
  linear_combination (-X ^ 4 - 2 * X ^ 3 + 6 * X + 4) * hp

theorem h_mod11_factorization :
    h (ZMod 11) = (X - 3) * (X - 2) * (X ^ 3 + 5 * X ^ 2 - 3 * X - 1) := by
  have hp : (11 : (ZMod 11)[X]) = 0 := CharP.cast_eq_zero _ 11
  unfold h
  linear_combination (2 * X ^ 3 - 4 * X ^ 2 + 3 * X + 2) * hp

theorem h_mod23_quadratics_no_roots :
    (∀ t : ZMod 23, t ^ 2 - 11 * t - 9 ≠ 0) ∧
    (∀ t : ZMod 23, t ^ 2 - 6 * t + 2 ≠ 0) := by decide

theorem h_mod37_quadratics_no_roots :
    (∀ t : ZMod 37, t ^ 2 + 13 * t + 15 ≠ 0) ∧
    (∀ t : ZMod 37, t ^ 2 - 12 * t - 6 ≠ 0) := by decide

theorem h_mod7_cubic_no_root :
    ∀ t : ZMod 7, t ^ 3 + 2 * t ^ 2 - 2 * t - 2 ≠ 0 := by decide

theorem h_mod11_cubic_no_root :
    ∀ t : ZMod 11, t ^ 3 + 5 * t ^ 2 - 3 * t - 1 ≠ 0 := by decide

-- Universal quadratic-division identity.  This supplies the algebra behind
-- the finite no-quadratic checks below; it is a genuine polynomial identity.
theorem h_quadratic_division (a b : R) :
    h R =
      (X ^ 2 + C a * X + C b) *
        (X ^ 3 - C a * X ^ 2 + ((C a) ^ 2 - C b) * X - (C a) ^ 3 + 2 * C a * C b) +
      ((C a) ^ 4 - 3 * (C a) ^ 2 * C b + (C b) ^ 2 + 20) * X +
      ((C a) ^ 3 * C b - 2 * C a * (C b) ^ 2 + 16) := by
  unfold h
  ring

theorem h_mod3_no_root :
    ∀ t : ZMod 3, t ^ 5 + 20 * t + 16 ≠ 0 := by decide

theorem h_mod13_no_root :
    ∀ t : ZMod 13, t ^ 5 + 20 * t + 16 ≠ 0 := by decide

theorem h_mod31_no_root :
    ∀ t : ZMod 31, t ^ 5 + 20 * t + 16 ≠ 0 := by decide

theorem h_mod47_no_root :
    ∀ t : ZMod 47, t ^ 5 + 20 * t + 16 ≠ 0 := by decide

theorem h_mod3_no_quadratic_remainder :
    ∀ a b : ZMod 3,
      ¬ (a ^ 4 - 3 * a ^ 2 * b + b ^ 2 + 20 = 0 ∧
         a ^ 3 * b - 2 * a * b ^ 2 + 16 = 0) := by decide

theorem h_mod13_no_quadratic_remainder :
    ∀ a b : ZMod 13,
      ¬ (a ^ 4 - 3 * a ^ 2 * b + b ^ 2 + 20 = 0 ∧
         a ^ 3 * b - 2 * a * b ^ 2 + 16 = 0) := by decide

theorem h_mod31_no_quadratic_remainder :
    ∀ a b : ZMod 31,
      ¬ (a ^ 4 - 3 * a ^ 2 * b + b ^ 2 + 20 = 0 ∧
         a ^ 3 * b - 2 * a * b ^ 2 + 16 = 0) := by decide

theorem h_mod47_no_quadratic_remainder :
    ∀ a b : ZMod 47,
      ¬ (a ^ 4 - 3 * a ^ 2 * b + b ^ 2 + 20 = 0 ∧
         a ^ 3 * b - 2 * a * b ^ 2 + 16 = 0) := by decide

-- This factors the relevant degree-six resolvent *polynomial*.  Identifying
-- it with g's F20 resolvent is a separate invariant-theory theorem.
theorem g_resolvent_polynomial_factorization :
    (X ^ 6 - 4 * X ^ 5 + 2 * X ^ 4 + 52 * X ^ 3 - 95 * X ^ 2 - 2257 * X +
      2785 : ℤ[X]) =
      (X - 5) * (X ^ 5 + X ^ 4 + 7 * X ^ 3 + 87 * X ^ 2 + 340 * X - 557) := by
  ring

end QuinticCertificates

namespace ReciprocityCertificates

open Polynomial NumberField
open QuinticCertificates

/-- The concrete integral numerators at the start of the ideal argument. -/
theorem integral_numerators_product
    {K : Type*} [Field K] [NumberField K]
    (p q : ℕ) (α : K) (hα : α ≠ 0)
    (hqα : IsIntegral ℤ ((q : K) * α))
    (hpα : IsIntegral ℤ ((p : K) * α⁻¹)) :
    ∃ a b : 𝓞 K,
      (a : K) = (q : K) * α ∧
      (b : K) = (p : K) * α⁻¹ ∧
      a * b = (p : 𝓞 K) * (q : 𝓞 K) := by
  refine ⟨⟨(q : K) * α, hqα⟩, ⟨(p : K) * α⁻¹, hpα⟩,
    rfl, rfl, ?_⟩
  apply Subtype.ext
  change ((q : K) * α) * ((p : K) * α⁻¹) = (p : K) * (q : K)
  field_simp [hα]

-- These exact integral-polynomial identities supply the three numerator /
-- denominator certificates.  Their conversion to Algebra.norm and to ideal
-- classes is a separate missing formal bridge, not asserted here.

def a29_23 : ℤ[X] := 4 * X ^ 4 - 8 * X ^ 3 + 12 * X ^ 2 - 20 * X + 21
def b29_23 : ℤ[X] := 4 * X ^ 4 + 8 * X ^ 3 + 12 * X ^ 2 + 28 * X + 31

def a227_211 : ℤ[X] := 6 * X ^ 4 - 18 * X ^ 3 + 48 * X ^ 2 - 138 * X + 209
def b227_211 : ℤ[X] := 6 * X ^ 4 + 18 * X ^ 3 + 48 * X ^ 2 + 150 * X + 229

def a29_227 : ℤ[X] := -X ^ 4 - 3 * X ^ 3 - 8 * X ^ 2 - 25 * X + 151
def b29_227 : ℤ[X] := X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 7 * X + 44

theorem certificate_29_23_left :
    a29_23 * (X + 2) - 23 * (2 - X) = 4 * f ℤ := by
  unfold a29_23 f
  ring

theorem certificate_29_23_right :
    b29_23 * (2 - X) - 29 * (X + 2) = -4 * f ℤ := by
  unfold b29_23 f
  ring

theorem certificate_29_23_product :
    a29_23 * b29_23 - 29 * 23 = (16 * X ^ 3 + 48 * X + 16) * f ℤ := by
  unfold a29_23 b29_23 f
  ring

theorem certificate_227_211_left :
    a227_211 * (X + 3) - 211 * (3 - X) = 6 * f ℤ := by
  unfold a227_211 f
  ring

theorem certificate_227_211_right :
    b227_211 * (3 - X) - 227 * (X + 3) = -6 * f ℤ := by
  unfold b227_211 f
  ring

theorem certificate_227_211_product :
    a227_211 * b227_211 - 227 * 211 = (36 * X ^ 3 + 288 * X + 36) * f ℤ := by
  unfold a227_211 b227_211 f
  ring

theorem certificate_29_227_left :
    a29_227 * (3 - X) - 227 * (2 - X) = f ℤ := by
  unfold a29_227 f
  ring

theorem certificate_29_227_right :
    b29_227 * (2 - X) - 29 * (3 - X) = -f ℤ := by
  unfold b29_227 f
  ring

theorem certificate_29_227_product :
    a29_227 * b29_227 - 29 * 227 =
      (-X ^ 3 - 5 * X ^ 2 - 18 * X - 61) * f ℤ := by
  unfold a29_227 b29_227 f
  ring

theorem f_eval_two : (f ℤ).eval 2 = 29 := by norm_num [f]
theorem f_eval_neg_two : (f ℤ).eval (-2) = -23 := by norm_num [f]
theorem f_eval_three : (f ℤ).eval 3 = 227 := by norm_num [f]
theorem f_eval_neg_three : (f ℤ).eval (-3) = -211 := by norm_num [f]

theorem certificate_primes :
    Nat.Prime 23 ∧ Nat.Prime 29 ∧ Nat.Prime 211 ∧ Nat.Prime 227 := by decide

theorem certificate_pairs_distinct :
    (29 : ℕ) ≠ 23 ∧ (227 : ℕ) ≠ 211 ∧ (29 : ℕ) ≠ 227 := by decide

-- Arithmetic underlying the p=q=3 counterexample over Q(i): a norm-3
-- quotient would contain a root of X^2+1 in F_3, which this check excludes.
-- The identification of that quotient is not formalized in this file.
theorem gaussian_mod3_no_root : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide

-- Arithmetic for the dropped-integrality counterexample in the f-field.
-- A=theta^2+2theta+2, B=theta^3-2theta^2+theta+3,
-- alpha=(2-theta)A/B has norm 29/7 and 7alpha integral.
-- Showing OK=Z[theta], no norm-7 ideal, and nonintegrality of 29/alpha
-- requires the missing discriminant and ideal-factorization bridges.
theorem negative_control_inverse :
    (X ^ 3 - 2 * X ^ 2 + X + 3) * (X ^ 4 - X ^ 3 + 2 * X + 1) - 7 =
      (X ^ 2 - 3 * X + 4) * f ℤ := by
  unfold f
  ring

end ReciprocityCertificates

namespace Wave6PlasticQ

private theorem rat_num_den_not_both_even (t : ℚ) :
    ¬ ((t.num : ZMod 2) = 0 ∧ (t.den : ZMod 2) = 0) := by
  rintro ⟨hn, hd⟩
  have hn' : (2 : ℤ) ∣ t.num := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hn
  have hd' : 2 ∣ t.den := by
    exact (ZMod.natCast_eq_zero_iff t.den 2).mp hd
  have hnabs : 2 ∣ t.num.natAbs := by
    rcases hn' with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul]
    rfl
  have hg : Nat.gcd t.num.natAbs t.den = 1 := t.reduced
  have htwo : 2 ∣ 1 := by
    rw [← hg]
    exact Nat.dvd_gcd hnabs hd'
  norm_num at htwo

private theorem rat_num_as_mul_den (t : ℚ) :
    (t.num : ℚ) = t * (t.den : ℚ) := by
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  exact (div_eq_iff hd).mp (Rat.num_div_den t)

/-- The binary quadratic is anisotropic over Q, by primitive reduction mod 2. -/
theorem no_quadratic_root (t : ℚ) : 3 * t ^ 2 + 9 * t + 1 ≠ 0 := by
  intro h
  have hq : (3 : ℚ) * (t.num : ℚ) ^ 2 +
      9 * (t.num : ℚ) * (t.den : ℚ) + (t.den : ℚ) ^ 2 = 0 := by
    rw [rat_num_as_mul_den t]
    linear_combination (t.den : ℚ) ^ 2 * h
  have hi : (3 : ℤ) * t.num ^ 2 + 9 * t.num * (t.den : ℤ) +
      (t.den : ℤ) ^ 2 = 0 := by exact_mod_cast hq
  have hz : (3 : ZMod 2) * (t.num : ZMod 2) ^ 2 +
      9 * (t.num : ZMod 2) * (t.den : ZMod 2) +
      (t.den : ZMod 2) ^ 2 = 0 := by
    have hz0 := congrArg (fun z : ℤ => (z : ZMod 2)) hi
    push_cast at hz0
    exact hz0
  have hfinite : ∀ u v : ZMod 2,
      3 * u ^ 2 + 9 * u * v + v ^ 2 = 0 → u = 0 ∧ v = 0 := by
    decide
  exact rat_num_den_not_both_even t (hfinite _ _ hz)

/-- The cubic x^3-x-1 has no rational root, by primitive reduction mod 2. -/
theorem no_cubic_root (t : ℚ) : t ^ 3 - t - 1 ≠ 0 := by
  intro h
  have hq : (t.num : ℚ) ^ 3 - (t.num : ℚ) * (t.den : ℚ) ^ 2 -
      (t.den : ℚ) ^ 3 = 0 := by
    rw [rat_num_as_mul_den t]
    linear_combination (t.den : ℚ) ^ 3 * h
  have hi : t.num ^ 3 - t.num * (t.den : ℤ) ^ 2 - (t.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hq
  have hz : (t.num : ZMod 2) ^ 3 -
      (t.num : ZMod 2) * (t.den : ZMod 2) ^ 2 -
      (t.den : ZMod 2) ^ 3 = 0 := by
    have hz0 := congrArg (fun z : ℤ => (z : ZMod 2)) hi
    push_cast at hz0
    exact hz0
  have hfinite : ∀ u v : ZMod 2,
      u ^ 3 - u * v ^ 2 - v ^ 3 = 0 → u = 0 ∧ v = 0 := by
    decide
  exact rat_num_den_not_both_even t (hfinite _ _ hz)

theorem quadratic_anisotropic (b c : ℚ)
    (h : 3 * b ^ 2 + 9 * b * c + c ^ 2 = 0) : b = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · refine ⟨?_, hc⟩
    rw [hc] at h
    nlinarith [sq_nonneg b]
  · exfalso
    apply no_quadratic_root (b / c)
    field_simp [hc]
    nlinarith [h]

theorem cubic_anisotropic (b c : ℚ)
    (h : b ^ 3 - b * c ^ 2 - c ^ 3 = 0) : b = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · refine ⟨?_, hc⟩
    simpa [hc] using h
  · exfalso
    apply no_cubic_root (b / c)
    field_simp [hc]
    nlinarith [h]

/-- This is the requested 69-discriminant equation, over all rational coordinates. -/
theorem quadratic_to_square69 (b c : ℚ)
    (h : 3 * b ^ 2 + 9 * b * c + c ^ 2 = 0) :
    (6 * b + 9 * c) ^ 2 = 69 * c ^ 2 := by
  linear_combination 12 * h

/-- A homogeneous rational square69 equation has only its zero solution. -/
theorem square69_anisotropic (u v : ℚ) (h : u ^ 2 = 69 * v ^ 2) :
    u = 0 ∧ v = 0 := by
  have hq : 3 * ((u - 9 * v) / 6) ^ 2 +
      9 * ((u - 9 * v) / 6) * v + v ^ 2 = 0 := by
    nlinarith [h]
  obtain ⟨hu, hv⟩ := quadratic_anisotropic ((u - 9 * v) / 6) v hq
  exact ⟨by linarith, hv⟩

/-- Explicit multiplication in the rational algebra Q[T]/(T^3-T-1). -/
def mul (x y : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (x.1 * y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.1 * y.2.2 +
     x.2.2 * y.2.1 + x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1 + x.2.2 * y.2.2)

def cube (x : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := mul (mul x x) x

theorem mul_assoc (x y z : ℚ × ℚ × ℚ) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨d, e, f⟩
  rcases z with ⟨g, h, i⟩
  dsimp [mul]
  ext <;> ring

theorem mul_comm (x y : ℚ × ℚ × ℚ) : mul x y = mul y x := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨d, e, f⟩
  dsimp [mul]
  ext <;> ring

/-- Actual coordinate expansion; r is not restricted to integers. -/
theorem rational_cube_obstruction (a b c r : ℚ)
    (h : cube (a, b, c) = (r, 0, 0)) : b = 0 ∧ c = 0 := by
  have h1 : 3 * a ^ 2 * b + 6 * a * b * c + 3 * a * c ^ 2 +
      b ^ 3 + 3 * b ^ 2 * c + 3 * b * c ^ 2 + 2 * c ^ 3 = 0 := by
    have hcoord := congrArg (fun x : ℚ × ℚ × ℚ => x.2.1) h
    dsimp [cube, mul] at hcoord
    linear_combination hcoord
  have h2 : 3 * a ^ 2 * c + 3 * a * b ^ 2 + 3 * a * c ^ 2 +
      3 * b ^ 2 * c + 3 * b * c ^ 2 + c ^ 3 = 0 := by
    have hcoord := congrArg (fun x : ℚ × ℚ × ℚ => x.2.2) h
    dsimp [cube, mul] at hcoord
    linear_combination hcoord
  have hprod : (3 * b ^ 2 + 9 * b * c + c ^ 2) *
      (b ^ 3 - b * c ^ 2 - c ^ 3) = 0 := by
    linear_combination
      (3 * a * c + 3 * b ^ 2 + c ^ 2) * h1 -
      (3 * a * b + 4 * b * c + 3 * c ^ 2) * h2
  rcases mul_eq_zero.mp hprod with hq | hc
  · have hs := quadratic_to_square69 b c hq
    obtain ⟨hu, hv⟩ := square69_anisotropic (6 * b + 9 * c) c hs
    exact ⟨by linarith, hv⟩
  · exact cubic_anisotropic b c hc

theorem rational_cube_iff (a b c r : ℚ) :
    cube (a, b, c) = (r, 0, 0) ↔ b = 0 ∧ c = 0 ∧ a ^ 3 = r := by
  constructor
  · intro h
    obtain ⟨hb, hc⟩ := rational_cube_obstruction a b c r h
    refine ⟨hb, hc, ?_⟩
    have h0 := congrArg (fun x : ℚ × ℚ × ℚ => x.1) h
    dsimp [cube, mul] at h0
    rw [hb, hc] at h0
    nlinarith [h0]
  · rintro ⟨hb, hc, ha⟩
    subst b
    subst c
    dsimp [cube, mul]
    ext <;> simp_all [pow_succ]

/-- Positive control, including a nonintegral scalar. -/
theorem positive_control : cube ((1 / 2 : ℚ), 0, 0) = ((1 / 8 : ℚ), 0, 0) := by
  norm_num [cube, mul]

/-- Negative control: rho^3 = rho+1, not a rational scalar. -/
theorem rho_cube : cube (0, 1, 0) = ((1 : ℚ), 1, 0) := by
  norm_num [cube, mul]

theorem rho_cube_not_scalar (r : ℚ) : cube (0, 1, 0) ≠ (r, 0, 0) := by
  intro h
  have hb := (rational_cube_obstruction 0 1 0 r h).1
  norm_num at hb

end Wave6PlasticQ

namespace Wave6.ArchiveBridge

open NumberField IsDedekindDomain

-- This theorem uses only the archive definition and an explicit hypothesis.
-- It never invokes either imported theorem named `statement`.
theorem artin_constituent
    (hArtin : ArtinHolomorphy.Statement)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (hnonzero : Nontrivial V)
    (hirred : ∀ W : Submodule ℂ V,
      (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g, ρ g ≠ 1)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hP : ∀ v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd
        (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s) := by
  exact (hArtin K L V ρ hnonzero hirred hnontriv).2 P hP

-- Four genuine scalar Euler products can be multiplied without asserting
-- that they arise from a particular quintic or constructing proxy records.
theorem hasProd_four
    {ι : Type*} {f₁ f₂ f₃ f₄ : ι → ℂ} {a₁ a₂ a₃ a₄ : ℂ}
    (h₁ : HasProd f₁ a₁) (h₂ : HasProd f₂ a₂)
    (h₃ : HasProd f₃ a₃) (h₄ : HasProd f₄ a₄) :
    HasProd (fun i => ((f₁ i * f₂ i) * f₃ i) * f₄ i)
      (((a₁ * a₂) * a₃) * a₄) := by
  exact ((h₁.mul h₂).mul h₃).mul h₄

/-- A conditional four-constituent bridge with actual archive Euler factors.
It does not identify these representations with a particular quintic. -/
theorem artin_four_constituents
    (hArtin : ArtinHolomorphy.Statement)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (V : Fin 4 → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : (i : Fin 4) → Representation ℂ (L ≃ₐ[K] L) (V i))
    (hnonzero : ∀ i, Nontrivial (V i))
    (hirred : ∀ i, ∀ W : Submodule ℂ (V i),
      (∀ g, ∀ x ∈ W, ρ i g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∀ i, ∃ g, ρ i g ≠ 1)
    (P : Fin 4 → HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hP : ∀ i v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor (ρ i) v (P i v)) :
    ∃ F : Fin 4 → ℂ → ℂ,
      (∀ i, Differentiable ℂ (F i)) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd
          (fun v =>
            (((P 0 v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
              (P 1 v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) *
              (P 2 v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) *
              (P 3 v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (((F 0 s * F 1 s) * F 2 s) * F 3 s) := by
  classical
  have hex := fun i : Fin 4 =>
    artin_constituent hArtin K L (V i) (ρ i)
      (hnonzero i) (hirred i) (hnontriv i) (P i) (hP i)
  choose F hdiff hprod using hex
  refine ⟨F, hdiff, ?_⟩
  intro s hs
  exact hasProd_four (hprod 0 s hs) (hprod 1 s hs)
    (hprod 2 s hs) (hprod 3 s hs)

end Wave6.ArchiveBridge

end

#print axioms ReciprocityCertificates.integral_numerators_product
#print axioms QuinticCertificates.f_bezout
#print axioms QuinticCertificates.h_mod47_no_quadratic_remainder
#print axioms Wave6PlasticQ.rational_cube_obstruction
#print axioms Wave6PlasticQ.rational_cube_iff
#print axioms Wave6.ArchiveBridge.artin_constituent
#print axioms Wave6.ArchiveBridge.artin_four_constituents

