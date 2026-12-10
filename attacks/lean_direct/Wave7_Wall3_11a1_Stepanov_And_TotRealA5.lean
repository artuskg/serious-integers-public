/-
Wave7_Wall3_11a1_And_TotRealA5_Formal.lean

Scope: exact finite curve and prime-residue certificates, generic projection
and Gram lemmas, exponential-affine rigidity, and conditional archive bridges.
No compiler was available for this source candidate.

Not established here: geometric Frobenius on good reductions; conductor and
minimality theorems; the identification of character-table data with actual
A5 representations; Hadamard factorization and reflection gluing; the
Stepanov upper estimate; Artin holomorphy or a Riemann hypothesis.
The two imported conjectures are used only as explicit hypotheses.
-/
import Mathlib
import ArtinHolomorphy
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

open scoped BigOperators Topology
open Filter

namespace W7Elliptic

def E11 : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := -1
  a₃ := 1
  a₄ := -10
  a₆ := -20

theorem E11_invariants :
    E11.b₂ = -4 ∧ E11.b₄ = -20 ∧ E11.b₆ = -79 ∧ E11.b₈ = -21 ∧
    E11.c₄ = 496 ∧ E11.c₆ = 20008 ∧ E11.Δ = -(11 : ℤ) ^ 5 := by
  norm_num [E11, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆, WeierstrassCurve.Δ]

theorem E11_j_value :
    (E11.c₄ : ℚ) ^ 3 / (E11.Δ : ℚ) = -(122023936 : ℚ) / 161051 := by
  norm_num [E11, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄,
    WeierstrassCurve.Δ]

theorem E11_j_not_integer :
    ¬ ∃ n : ℤ, (n : ℚ) = -(122023936 : ℚ) / 161051 := by
  rintro ⟨n, hn⟩
  have hq : (161051 : ℚ) * (n : ℚ) = -122023936 := by linarith
  have hz : (161051 : ℤ) * n = -122023936 := by exact_mod_cast hq
  have hd : (161051 : ℤ) ∣ -122023936 := ⟨n, hz.symm⟩
  norm_num at hd

theorem E11_discriminant_arithmetic :
    E11.Δ ≠ 0 ∧ (11 : ℤ) ^ 5 ∣ E11.Δ ∧ ¬ (11 : ℤ) ^ 6 ∣ E11.Δ := by
  norm_num [E11, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.Δ]

theorem E11_c4_mod_11 : (E11.c₄ : ZMod 11) = 1 := by
  decide

def E11ResidueEquation (p : ℕ) (xy : Fin p × Fin p) : Prop :=
  (((xy.2.val : ℤ) ^ 2 + E11.a₁ * (xy.1.val : ℤ) * (xy.2.val : ℤ) +
    E11.a₃ * (xy.2.val : ℤ) - (xy.1.val : ℤ) ^ 3 -
    E11.a₂ * (xy.1.val : ℤ) ^ 2 - E11.a₄ * (xy.1.val : ℤ) - E11.a₆) %
    (p : ℤ)) = 0

instance (p : ℕ) (xy : Fin p × Fin p) : Decidable (E11ResidueEquation p xy) := by
  unfold E11ResidueEquation
  infer_instance

def E11PointCount (p : ℕ) : ℕ :=
  (Finset.univ.filter (E11ResidueEquation p)).card + 1

def E11Trace (p : ℕ) : ℤ := (p : ℤ) + 1 - (E11PointCount p : ℤ)

theorem E11_point_counts :
    [E11PointCount 2, E11PointCount 3, E11PointCount 5, E11PointCount 7,
      E11PointCount 11, E11PointCount 13, E11PointCount 17, E11PointCount 19,
      E11PointCount 23] = [5, 5, 5, 10, 11, 10, 20, 20, 25] := by decide

theorem E11_traces :
    [E11Trace 2, E11Trace 3, E11Trace 5, E11Trace 7, E11Trace 11,
      E11Trace 13, E11Trace 17, E11Trace 19, E11Trace 23] =
      [-2, -1, 1, -2, 1, 4, -2, 0, -1] := by decide

theorem E11_trace_19_zero : E11Trace 19 = 0 := by decide

theorem E11_finite_good_Weil_bounds :
    ∀ p ∈ ([2, 3, 5, 7, 13, 17, 19, 23] : List ℕ),
      E11Trace p ^ 2 < 4 * (p : ℤ) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def E11IntegralEquation (x y : ℤ) : ℤ :=
  y ^ 2 + y - x ^ 3 + x ^ 2 + 10 * x + 20

theorem E11_translated_node (u v : ℤ) :
    E11IntegralEquation (u + 5) (v + 5) =
      (v - 5 * u) * (v + 5 * u) - u ^ 3 + 11 * (u ^ 2 + v - 5 * u) := by
  unfold E11IntegralEquation
  ring

theorem E11_singular_point_11 :
    E11IntegralEquation 5 5 % 11 = 0 ∧
    (2 * (5 : ℤ) + 1) % 11 = 0 ∧
    (-3 * (5 : ℤ) ^ 2 + 2 * 5 + 10) % 11 = 0 := by decide

theorem E11_tangent_split_11 (u v : ZMod 11) :
    v ^ 2 - 3 * u ^ 2 = (v - 5 * u) * (v + 5 * u) := by
  have h22 : (22 : ZMod 11) = 0 := by decide
  calc
    v ^ 2 - 3 * u ^ 2 =
        (v - 5 * u) * (v + 5 * u) + (22 : ZMod 11) * u ^ 2 := by ring
    _ = (v - 5 * u) * (v + 5 * u) := by rw [h22]; simp

theorem E11_tangent_slopes_distinct : (5 : ZMod 11) ≠ -5 := by decide

theorem E11_no_scalar_Frobenius_at_2 (r : ℚ) : r ^ 2 + 2 * r + 2 ≠ 0 := by
  intro h
  nlinarith [sq_nonneg (r + 1)]

/-- Algebraic checks on the three diagnostic quadratic forms. -/
theorem diagnostic_gram_100 (x y : ℝ) :
    47*(x^2+y^2) ≤ 48*x^2-4*x*y+2098*y^2 := by
  nlinarith [sq_nonneg (x-2*y), sq_nonneg y]

theorem diagnostic_gram_200 (x y : ℝ) :
    89*(x^2+y^2) ≤ 90*x^2-8*x*y+8432*y^2 := by
  nlinarith [sq_nonneg (x-4*y), sq_nonneg y]

theorem diagnostic_gram_500 (x y : ℝ) :
    187*(x^2+y^2) ≤ 188*x^2+118*x*y+43050*y^2 := by
  nlinarith [sq_nonneg (x+59*y), sq_nonneg y]

end W7Elliptic

namespace W7Polynomial

def f (x : ℤ) : ℤ := x^5 - x^4 - 18*x^3 - 15*x^2 + 13*x + 3

def indexRemainder (x : ℤ) : ℤ :=
  -x^4 - 15158*x^3 - 103563753*x^2 - 327114706757*x - 390030778214043

theorem conductor_prime : Nat.Prime 41959 := by norm_num

theorem root_interval_signs :
    f (-3) = -9 ∧ f (-2) = 13 ∧ f (-1) = -9 ∧ f 0 = 3 ∧
    f 1 = -17 ∧ f 5 = -57 ∧ f 6 = 2133 := by norm_num [f]

theorem index_identity (x : ℤ) :
    f x - (x+12190)*(x+16862)*(x+4302)^3 = 41959*indexRemainder x := by
  unfold f indexRemainder
  ring

theorem repeated_root_index_test :
    indexRemainder (-4302) % 41959 = 40758 ∧ (40758 : ℤ) % 41959 ≠ 0 := by
  norm_num [indexRemainder]

theorem mod_two_no_roots :
    ∀ x : ZMod 2, x^5+x^4+x^2+x+1 ≠ 0 := by decide

theorem mod_two_quadratic_remainder (x : ZMod 2) :
    x^5+x^4+x^2+x+1 = (x^2+x+1)*(x^3+x)+1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    x^5+x^4+x^2+x+1 =
        (x^2+x+1)*(x^3+x)+1 - (2 : ZMod 2)*x^3 := by ring
    _ = (x^2+x+1)*(x^3+x)+1 := by rw [h2]; simp

theorem mod_three_cubic_no_roots :
    ∀ x : ZMod 3, x^3+x^2-x+1 ≠ 0 := by decide

end W7Polynomial

namespace W7Projection

/-- The character moment arithmetic, without asserting a representation bridge. -/
theorem character_moments (r : ℝ) (hr : r^2 = 5) :
    9 + 15 + 12*((1+r)/2)^2 + 12*((1-r)/2)^2 = 60 ∧
    12 + 12*((1+r)/2)*(-1-r) + 12*((1-r)/2)*(-1+r) = -60 := by
  constructor <;> nlinarith

def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

/-- This is a generic projection theorem, not an identification of an A5 kernel. -/
theorem projection_nonnegative {n : ℕ}
    (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hs : ∀ x y, dot (P x) y = dot x (P y))
    (hi : ∀ x, P (P x) = P x) (x : Fin n → ℝ) :
    0 ≤ dot x (P x) := by
  have h := hs x (P x)
  rw [hi x] at h
  rw [← h]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg ((P x) i))

theorem negative_block_survives {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P T : V →ₗ[ℝ] V) (v : V)
    (hp : P v = v) (ht : T v = (-20 : ℝ) • v) :
    P (T (P v)) = (-20 : ℝ) • v := by
  rw [hp, ht, map_smul, hp]

theorem negative_quadratic_value {n : ℕ}
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ)
    (ht : T v = (-20 : ℝ) • v) (hn : dot v v = 60) :
    dot v (T v) = -1200 := by
  calc
    dot v (T v) = (-20 : ℝ) * dot v v := by
      rw [ht]
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = -1200 := by rw [hn]; norm_num

theorem negative_kernel_not_positive {n : ℕ}
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ)
    (ht : T v = (-20 : ℝ) • v) (hn : dot v v = 60) :
    ¬ (∀ x, 0 ≤ dot x (T x)) := by
  intro h
  have hv := h v
  rw [negative_quadratic_value T v ht hn] at hv
  norm_num at hv

end W7Projection

namespace W7Gram

/-- Finite real Cauchy--Schwarz, proved using only a sum of squares. -/
theorem finite_cauchy_schwarz {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  let A : ℝ := ∑ i, a i ^ 2
  let B : ℝ := ∑ i, b i ^ 2
  let D : ℝ := ∑ i, a i * b i
  have hAnn : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  by_cases hA : A = 0
  · have ha : ∀ i, a i = 0 := by
      intro i
      have hi : a i ^ 2 ≤ A :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (a i)]
    simp [ha]
  · have hAp : 0 < A := by
      by_contra hp
      exact hA (le_antisymm (le_of_not_gt hp) hAnn)
    have hsum : 0 ≤ ∑ i, (A * b i - D * a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (A * b i - D * a i))
    have hid : (∑ i, (A * b i - D * a i) ^ 2) = A * (A * B - D ^ 2) := by
      calc
        (∑ i, (A * b i - D * a i) ^ 2) =
            ∑ i, (A ^ 2 * b i ^ 2 - (2 * A * D) * (a i * b i) + D ^ 2 * a i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = A ^ 2 * B - (2 * A * D) * D + D ^ 2 * A := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
        _ = A * (A * B - D ^ 2) := by ring
    rw [hid] at hsum
    change D ^ 2 ≤ A * B
    by_contra hbad
    have hneg : A * (A * B - D ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hAp (by linarith)
    linarith

/-- Explicit left inverses give a numerical lower bound for a finite real Gram energy. -/
theorem gram_inverse_bound {r m : ℕ}
    (v : Fin r → Fin m → ℝ) (B : Fin m → Fin r → ℝ)
    (w : Fin r → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hw : ∀ i, δ ≤ w i)
    (hleft : ∀ j k, (∑ i, B j i * v i k) = if j = k then 1 else 0)
    (c : Fin m → ℝ) :
    δ * (∑ j, c j ^ 2) ≤
      (∑ j, ∑ i, B j i ^ 2) *
        (∑ i, w i * (∑ j, v i j * c j) ^ 2) := by
  let y : Fin r → ℝ := fun i => ∑ j, v i j * c j
  let C : ℝ := ∑ j, ∑ i, B j i ^ 2
  have hC : 0 ≤ C :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg (B j i)))
  have hreconstruct : ∀ j, c j = ∑ i, B j i * y i := by
    intro j
    symm
    calc
      (∑ i, B j i * y i) = ∑ i, ∑ k, (B j i * v i k) * c k := by
        simp only [y, Finset.mul_sum, mul_assoc]
      _ = ∑ k, ∑ i, (B j i * v i k) * c k := Finset.sum_comm
      _ = ∑ k, (∑ i, B j i * v i k) * c k := by
        simp only [Finset.sum_mul]
      _ = c j := by simp [hleft, ite_mul]
  have hcs : (∑ j, c j ^ 2) ≤ C * (∑ i, y i ^ 2) := by
    calc
      (∑ j, c j ^ 2) ≤ ∑ j, (∑ i, B j i ^ 2) * (∑ i, y i ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hreconstruct j]
        exact finite_cauchy_schwarz (B j) y
      _ = C * (∑ i, y i ^ 2) := by simp only [C, Finset.sum_mul]
  have henergy : δ * (∑ i, y i ^ 2) ≤ ∑ i, w i * y i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (y i)))
  have h₁ := mul_le_mul_of_nonneg_left hcs hδ
  have h₂ := mul_le_mul_of_nonneg_left henergy hC
  change δ * (∑ j, c j ^ 2) ≤ C * (∑ i, w i * y i ^ 2)
  nlinarith

def twistModuli : Fin 12 → ℕ := ![3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
def samplePrimes : Fin 12 → ℕ := ![2, 5, 7, 11, 17, 23, 29, 41, 43, 47, 59, 67]

theorem twist_moduli_prime_and_coprime : ∀ j : Fin 12,
    Nat.Prime (twistModuli j) ∧ Nat.Coprime (twistModuli j) (41959 ^ 2) := by decide

theorem sample_primes_are_prime : ∀ i : Fin 12, Nat.Prime (samplePrimes i) := by decide

/-- Euler's criterion, including the zero value at a multiple of the modulus. -/
def quadraticValue (p q : ℕ) : ℤ :=
  if p % q = 0 then 0 else if p ^ ((q - 1) / 2) % q = 1 then 1 else -1

def twistRowsZ (i j : Fin 12) : ℤ :=
  quadraticValue (samplePrimes i) 3 * quadraticValue (samplePrimes i) (twistModuli j)

def rowTable : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
    ![1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 0, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1],
    ![1, -1, 0, 1, 1, -1, 1, 1, 1, -1, 1, -1],
    ![1, 1, 1, -1, 0, -1, 1, 1, 1, 1, 1, -1],
    ![1, -1, -1, -1, 1, -1, 0, -1, 1, 1, -1, -1],
    ![1, -1, 1, -1, 1, 1, -1, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 0, -1],
    ![1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 0],
    ![1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1],
    ![1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1],
    ![1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1]]

def scaledInverse : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![1668, -930, -36, 0, 1244, 760, -1716, -944, 2460, -822, -738, 442],
    ![-188, -20, 44, 0, 176, -312, -216, -80, 232, -152, 208, 308],
    ![730, -764, -540, 0, 616, 296, -756, -280, 812, -532, 34, 384],
    ![-751, 400, -186, 694, -744, -700, 850, 212, -1170, 264, 1045, 86],
    ![-1120, 944, 144, 0, -812, -264, 1312, 1000, -1512, 512, 176, -380],
    ![68, 22, 368, 0, 84, -212, -40, 88, 300, -388, -90, -200],
    ![636, -80, 176, 0, 704, 140, -864, -320, 928, -608, -556, -156],
    ![-776, 892, 536, 0, -632, -520, 1028, 792, -1464, 672, -116, -412],
    ![-69, -502, -6, 694, -24, -336, -286, -620, 410, -484, 571, 652],
    ![-1488, 1274, 112, 0, -940, -668, 2100, 932, -2564, 938, 908, -604],
    ![-644, 404, -56, 0, -224, -360, 1032, 228, -800, 572, 240, -392],
    ![552, -148, 48, 0, 192, -88, -488, -592, 884, -292, -404, 336]]

/-- The exact row matrix is computed from the actual prime residue tests. -/
theorem rows_match_residue_tests : ∀ i j : Fin 12, twistRowsZ i j = rowTable i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem scaled_inverse_table : ∀ j k : Fin 12,
    (∑ i : Fin 12, scaledInverse j i * rowTable i k) =
      (1388 : ℤ) * (if j = k then 1 else 0) := by decide

theorem scaled_inverse_twists (j k : Fin 12) :
    (∑ i : Fin 12, scaledInverse j i * twistRowsZ i k) =
      (1388 : ℤ) * (if j = k then 1 else 0) := by
  simpa only [rows_match_residue_tests] using scaled_inverse_table j k

theorem scaled_inverse_square_sum :
    (∑ j : Fin 12, ∑ i : Fin 12, scaledInverse j i ^ 2) = (72468716 : ℤ) := by decide

/-- Both zero and nonzero Dirichlet-character values occur in the selected rows. -/
theorem actual_residue_value_witnesses :
    twistRowsZ 0 0 = 1 ∧ twistRowsZ 0 1 = -1 ∧ twistRowsZ 0 2 = 1 ∧
      twistRowsZ 2 1 = 0 := by decide

def corruptInverse (j i : Fin 12) : ℤ :=
  scaledInverse j i + if j = 0 ∧ i = 0 then 1 else 0

/-- A changed integer certificate is detected on an off-diagonal entry. -/
theorem corrupt_inverse_witness :
    (∑ i : Fin 12, corruptInverse 0 i * rowTable i 1) = -1 := by decide

noncomputable section

def twistRows (i j : Fin 12) : ℝ := (twistRowsZ i j : ℝ)
def inverseRows (j i : Fin 12) : ℝ := (scaledInverse j i : ℝ) / 1388

theorem inverse_left (j k : Fin 12) :
    (∑ i : Fin 12, inverseRows j i * twistRows i k) =
      if j = k then 1 else 0 := by
  have hcast : (∑ i : Fin 12,
      (scaledInverse j i : ℝ) * (twistRowsZ i k : ℝ)) =
      (1388 : ℝ) * (if j = k then 1 else 0) := by
    exact_mod_cast scaled_inverse_twists j k
  calc
    (∑ i : Fin 12, inverseRows j i * twistRows i k) =
        (1 / 1388 : ℝ) * (∑ i : Fin 12,
          (scaledInverse j i : ℝ) * (twistRowsZ i k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [inverseRows, twistRows]
      ring
    _ = (1 / 1388 : ℝ) * (1388 * (if j = k then 1 else 0)) := by rw [hcast]
    _ = if j = k then 1 else 0 := by ring

theorem inverse_square_sum :
    (∑ j : Fin 12, ∑ i : Fin 12, inverseRows j i ^ 2) = (18117179 / 481636 : ℝ) := by
  have hcast : (∑ j : Fin 12, ∑ i : Fin 12,
      (scaledInverse j i : ℝ) ^ 2) = (72468716 : ℝ) := by
    exact_mod_cast scaled_inverse_square_sum
  calc
    (∑ j : Fin 12, ∑ i : Fin 12, inverseRows j i ^ 2) =
        (1 / 1926544 : ℝ) *
          (∑ j : Fin 12, ∑ i : Fin 12, (scaledInverse j i : ℝ) ^ 2) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [inverseRows]
      ring
    _ = (18117179 / 481636 : ℝ) := by rw [hcast]; norm_num

/-- These explicit weights use the externally checked Frobenius class list.
The finite-field identification is not constructed by this declaration. -/
def selectedWeights : Fin 12 → ℝ :=
  ![((1 - Real.sqrt 5) / 2)^2, ((1 - Real.sqrt 5) / 2)^2, ((1 + Real.sqrt 5) / 2)^2, ((1 - Real.sqrt 5) / 2)^2, 1, 1, ((1 + Real.sqrt 5) / 2)^2, ((1 + Real.sqrt 5) / 2)^2, ((1 + Real.sqrt 5) / 2)^2, ((1 - Real.sqrt 5) / 2)^2, ((1 + Real.sqrt 5) / 2)^2, ((1 - Real.sqrt 5) / 2)^2]

theorem selected_weights_lower : ∀ i : Fin 12, (3 / 8 : ℝ) ≤ selectedWeights i := by
  have hs : (Real.sqrt (5 : ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  have hu : Real.sqrt (5 : ℝ) < 9 / 4 := by nlinarith
  have hm : (3 / 8 : ℝ) ≤ ((1 - Real.sqrt 5) / 2)^2 := by nlinarith
  have hp : (3 / 8 : ℝ) ≤ ((1 + Real.sqrt 5) / 2)^2 := by nlinarith
  intro i
  fin_cases i <;> dsimp [selectedWeights] <;>
    first | exact hm | exact hp | norm_num

/-- Concrete prime-residue rows, an explicit rational inverse, and arbitrary
    weights above the certified minimum. -/
theorem concrete_gram_lower_bound
    (w : Fin 12 → ℝ) (hw : ∀ i, (3 / 8 : ℝ) ≤ w i)
    (c : Fin 12 → ℝ) :
    (361227 / 36234358 : ℝ) * (∑ j : Fin 12, c j ^ 2) ≤
      ∑ i : Fin 12, w i * (∑ j : Fin 12, twistRows i j * c j) ^ 2 := by
  have h := gram_inverse_bound twistRows inverseRows w
    (3 / 8) (by norm_num) hw inverse_left c
  rw [inverse_square_sum] at h
  nlinarith

/-- The actual twelve selected character-square weights satisfy the bound. -/
theorem selected_gram_lower_bound (c : Fin 12 → ℝ) :
    (361227 / 36234358 : ℝ) * (∑ j : Fin 12, c j ^ 2) ≤
      ∑ i : Fin 12, selectedWeights i *
        (∑ j : Fin 12, twistRows i j * c j) ^ 2 := by
  exact concrete_gram_lower_bound selectedWeights selected_weights_lower c

end
end W7Gram

namespace Wave7Analytic

/-- Rigidity after an exponential-affine representation has been established.
This does not formalize Hadamard factorization or the reflection/gluing step. -/
theorem exp_affine_rigidity (a b : ℂ)
    (hlim : Tendsto (fun x : ℝ => Complex.exp (a * (x : ℂ) + b))
      atTop (𝓝 1)) :
    ∀ z : ℂ, Complex.exp (a * z + b) = 1 := by
  have hshift (r : ℝ) :
      Tendsto (fun x : ℝ => x + r) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro t
    filter_upwards [eventually_ge_atTop (t - r)] with x hx
    linarith
  have hchar (r : ℝ) : Complex.exp (a * (r : ℂ)) = 1 := by
    have htranslated := hlim.comp (hshift r)
    have hmult :
        Tendsto
          (fun x : ℝ => Complex.exp (a * (r : ℂ)) *
            Complex.exp (a * (x : ℂ) + b))
          atTop (𝓝 (Complex.exp (a * (r : ℂ)))) := by
      simpa only [mul_one] using
        (tendsto_const_nhds.mul hlim :
          Tendsto
            (fun x : ℝ => Complex.exp (a * (r : ℂ)) *
              Complex.exp (a * (x : ℂ) + b))
            atTop (𝓝 (Complex.exp (a * (r : ℂ)) * 1)))
    have heq :
        (fun x : ℝ => Complex.exp (a * (r : ℂ)) *
          Complex.exp (a * (x : ℂ) + b)) =
        (fun x : ℝ => Complex.exp (a * ((x + r : ℝ) : ℂ) + b)) := by
      funext x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [heq] at hmult
    exact tendsto_nhds_unique hmult htranslated
  have hre : a.re = 0 := by
    have hn := congrArg (fun z : ℂ => ‖z‖) (hchar 1)
    have he : Real.exp a.re = 1 := by simpa [Complex.norm_exp] using hn
    exact Real.exp_injective (by simpa using he)
  have him : a.im = 0 := by
    by_contra hne
    have hex : a * ((Real.pi / a.im : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.mul_re, hre]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add,
          mul_one]
        field_simp [hne]
    have hbad := hchar (Real.pi / a.im)
    rw [hex, Complex.exp_pi_mul_I] at hbad
    norm_num at hbad
  have ha : a = 0 := by
    apply Complex.ext <;> simp [hre, him]
  have hb : Complex.exp b = 1 := by
    have hc : Tendsto (fun _ : ℝ => Complex.exp b) atTop (𝓝 1) := by
      simpa [ha] using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hc
  intro z
  simp [ha, hb]

/-- An immediately checkable positive control. -/
theorem exp_zero_affine_control (z : ℂ) :
    Complex.exp ((0 : ℂ) * z + 0) = 1 := by simp

/-- The real limit hypothesis is indispensable for exponential-affine units. -/
theorem exp_affine_nontrivial_control :
    Complex.exp ((1 : ℂ) * (Real.pi : ℂ) * Complex.I + 0) ≠ 1 := by
  simpa only [one_mul, add_zero, Complex.exp_pi_mul_I] using
    (show (-1 : ℂ) ≠ 1 by norm_num)

/-- An entire reflection-symmetric unit used to test the growth hypothesis. -/
noncomputable def reflectionUnit (s : ℂ) : ℂ :=
  Complex.exp (Complex.exp (-((s - 1 / 2) ^ 2)))

theorem reflectionUnit_differentiable : Differentiable ℂ reflectionUnit := by
  unfold reflectionUnit
  fun_prop

theorem reflectionUnit_ne_zero (s : ℂ) : reflectionUnit s ≠ 0 := by
  exact Complex.exp_ne_zero _

theorem reflectionUnit_reflection (s : ℂ) :
    reflectionUnit (1 - s) = reflectionUnit s := by
  unfold reflectionUnit
  congr 2
  ring

theorem reflectionUnit_center_ne_one : reflectionUnit (1 / 2) ≠ 1 := by
  intro h
  have hc : Complex.exp (1 : ℂ) = 1 := by
    simpa [reflectionUnit] using h
  have hn := congrArg (fun z : ℂ => ‖z‖) hc
  have he : Real.exp (1 : ℝ) = 1 := by
    rw [Complex.norm_exp, Complex.one_re, norm_one] at hn
    exact hn
  have hbad : (1 : ℝ) = 0 := Real.exp_injective (by rw [he, Real.exp_zero])
  norm_num at hbad


end Wave7Analytic

namespace W7Archive

open NumberField IsDedekindDomain

/-- This is the literal Frobenius predicate from the imported source. -/
theorem frobenius_definition
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) :
    ArtinHolomorphy.ArtinLSeries.IsFrobeniusAt v σ Q ↔
      ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q := Iff.rfl

/-- Anti-vacuity control: the bare predicate permits the top ideal. -/
theorem frobenius_at_top
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) :
    ArtinHolomorphy.ArtinLSeries.IsFrobeniusAt v σ (⊤ : Ideal (𝓞 L)) := by
  intro x
  simp

/-- Actual Euler factors carry the missing prime-ideal and lying-over data. -/
theorem euler_factor_has_prime_frobenius
    {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ)
    (hP : ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v P) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧
      Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
      ∃ σ : L ≃ₐ[K] L, ArtinHolomorphy.ArtinLSeries.IsFrobeniusAt v σ Q := by
  rcases hP with ⟨Q, hQ, hQv, σ, hσ, A, hA, hd⟩
  exact ⟨Q, hQ, hQv, σ, hσ⟩

theorem euler_factor_at_zero
    {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ)
    (hP : ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v P) : P 0 = 1 := by
  rcases hP with ⟨Q, hQ, hQv, σ, hσ, A, hA, hd⟩
  simpa using hd 0

theorem zero_not_euler_factor
    {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v (fun _ => 0) := by
  intro h
  have h0 := euler_factor_at_zero ρ v (fun _ => 0) h
  norm_num at h0

/-- A conditional use of the actual universal Artin proposition. -/
theorem artin_entire_from_hypothesis
    (hAH : ArtinHolomorphy.Statement)
    {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (hV : Nontrivial V)
    (hi : ∀ W : Submodule ℂ V,
      (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hn : ∃ g, ρ g ≠ 1)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hP : ∀ v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
  exact (hAH K L V ρ hV hi hn).2 P hP

/-- Conditional extraction of the exact imported ERH proposition. -/
theorem erh_from_hypothesis (hERH : ExtendedRiemannHypothesis.Statement)
    (F : Type) [Field F] [NumberField F] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s-1)*NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1/2) := by
  exact hERH F

end W7Archive

/- Dependency audit commands; their output requires actual Lean execution. -/
#print axioms W7Elliptic.E11_invariants
#print axioms W7Elliptic.E11_j_value
#print axioms W7Elliptic.E11_j_not_integer
#print axioms W7Elliptic.E11_discriminant_arithmetic
#print axioms W7Elliptic.E11_c4_mod_11
#print axioms W7Elliptic.E11_point_counts
#print axioms W7Elliptic.E11_traces
#print axioms W7Elliptic.E11_trace_19_zero
#print axioms W7Elliptic.E11_finite_good_Weil_bounds
#print axioms W7Elliptic.E11_translated_node
#print axioms W7Elliptic.E11_singular_point_11
#print axioms W7Elliptic.E11_tangent_split_11
#print axioms W7Elliptic.E11_tangent_slopes_distinct
#print axioms W7Elliptic.E11_no_scalar_Frobenius_at_2
#print axioms W7Elliptic.diagnostic_gram_100
#print axioms W7Elliptic.diagnostic_gram_200
#print axioms W7Elliptic.diagnostic_gram_500
#print axioms W7Polynomial.conductor_prime
#print axioms W7Polynomial.root_interval_signs
#print axioms W7Polynomial.index_identity
#print axioms W7Polynomial.repeated_root_index_test
#print axioms W7Polynomial.mod_two_no_roots
#print axioms W7Polynomial.mod_two_quadratic_remainder
#print axioms W7Polynomial.mod_three_cubic_no_roots
#print axioms W7Projection.character_moments
#print axioms W7Projection.projection_nonnegative
#print axioms W7Projection.negative_block_survives
#print axioms W7Projection.negative_quadratic_value
#print axioms W7Projection.negative_kernel_not_positive
#print axioms W7Gram.finite_cauchy_schwarz
#print axioms W7Gram.gram_inverse_bound
#print axioms W7Gram.twist_moduli_prime_and_coprime
#print axioms W7Gram.sample_primes_are_prime
#print axioms W7Gram.rows_match_residue_tests
#print axioms W7Gram.scaled_inverse_table
#print axioms W7Gram.scaled_inverse_twists
#print axioms W7Gram.scaled_inverse_square_sum
#print axioms W7Gram.actual_residue_value_witnesses
#print axioms W7Gram.corrupt_inverse_witness
#print axioms W7Gram.inverse_left
#print axioms W7Gram.inverse_square_sum
#print axioms W7Gram.selected_weights_lower
#print axioms W7Gram.concrete_gram_lower_bound
#print axioms W7Gram.selected_gram_lower_bound
#print axioms Wave7Analytic.exp_affine_rigidity
#print axioms Wave7Analytic.exp_zero_affine_control
#print axioms Wave7Analytic.exp_affine_nontrivial_control
#print axioms Wave7Analytic.reflectionUnit_differentiable
#print axioms Wave7Analytic.reflectionUnit_ne_zero
#print axioms Wave7Analytic.reflectionUnit_reflection
#print axioms Wave7Analytic.reflectionUnit_center_ne_one
#print axioms W7Archive.frobenius_definition
#print axioms W7Archive.frobenius_at_top
#print axioms W7Archive.euler_factor_has_prime_frobenius
#print axioms W7Archive.euler_factor_at_zero
#print axioms W7Archive.zero_not_euler_factor
#print axioms W7Archive.artin_entire_from_hypothesis
#print axioms W7Archive.erh_from_hypothesis
