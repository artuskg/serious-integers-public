import EffectiveRoth
import EffectiveSubspace
import AbcInequalityRelative
import VojtaConjecture

set_option autoImplicit false

namespace Wave6Wall1

noncomputable section

def alpha (s : ℝ) : ℝ := (9 + s) / 18
def beta (s : ℝ) : ℝ := (9 - s) / 18
def eps (s : ℝ) : ℝ := (25 + 3 * s) / 2
def epsBar (s : ℝ) : ℝ := (25 - 3 * s) / 2

theorem quadratic_cube (a b s : ℝ) (hs : s ^ 2 = 69) :
    (a + b * s) ^ 3 =
      (a ^ 3 + 207 * a * b ^ 2) + (3 * a ^ 2 * b + 69 * b ^ 3) * s := by
  calc
    (a + b * s) ^ 3 =
        a ^ 3 + 3 * a ^ 2 * b * s + 3 * a * b ^ 2 * s ^ 2 +
          b ^ 3 * s * s ^ 2 := by ring
    _ = _ := by rw [hs]; ring

theorem cardan_quadratic_data (s : ℝ) (hs : s ^ 2 = 69) :
    alpha s + beta s = 1 ∧
    alpha s * beta s = 1 / 27 ∧
    eps s * epsBar s = 1 ∧
    alpha s = beta s * eps s ∧
    eps s = 27 * alpha s ^ 2 := by
  dsimp [alpha, beta, eps, epsBar]
  constructor
  · ring
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem shifted_cube (s : ℝ) (hs : s ^ 2 = 69) :
    alpha s * eps s = (3 * alpha s) ^ 3 := by
  rw [(cardan_quadratic_data s hs).2.2.2.2]
  ring

theorem radical_positive_witness :
    alpha (Real.sqrt 69) * beta (Real.sqrt 69) = 1 / 27 ∧
    eps (Real.sqrt 69) * epsBar (Real.sqrt 69) = 1 := by
  have h := cardan_quadratic_data (Real.sqrt 69)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 69))
  exact ⟨h.2.1, h.2.2.1⟩

theorem wrong_radicand_negative_witness :
    alpha (Real.sqrt 23) * beta (Real.sqrt 23) ≠ 1 / 27 := by
  have hs : (Real.sqrt (23 : ℝ)) ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  dsimp [alpha, beta]
  nlinarith

theorem quadratic_cube_positive_witness :
    (1 + Real.sqrt 69) ^ 3 = 208 + 72 * Real.sqrt 69 := by
  have h := quadratic_cube 1 1 (Real.sqrt 69)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 69))
  norm_num at h
  exact h

theorem quadratic_cube_negative_witness :
    (1 + (8 : ℝ)) ^ 3 ≠ 208 + 72 * 8 := by norm_num

theorem real_cube_injective_at_third (z : ℝ) (hz : z ^ 3 = 1 / 27) :
    z = 1 / 3 := by
  have hp : 0 < z ^ 2 + z / 3 + 1 / 9 := by
    nlinarith [sq_nonneg (z + 1 / 6)]
  have hf : (z - 1 / 3) * (z ^ 2 + z / 3 + 1 / 9) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h
  · linarith
  · exact False.elim ((ne_of_gt hp) h)

theorem real_cube_positive_negative_witness :
    (1 / 3 : ℝ) ^ 3 = 1 / 27 ∧ (2 / 3 : ℝ) ^ 3 ≠ 1 / 27 := by norm_num

theorem cardan_sum (s u v : ℝ) (hs : s ^ 2 = 69)
    (hu : u ^ 3 = alpha s) (hv : v ^ 3 = beta s) :
    u * v = 1 / 3 ∧ (u + v) ^ 3 - (u + v) - 1 = 0 := by
  have hprod : (u * v) ^ 3 = 1 / 27 := by
    rw [mul_pow, hu, hv]
    exact (cardan_quadratic_data s hs).2.1
  have huv := real_cube_injective_at_third (u * v) hprod
  refine ⟨huv, ?_⟩
  calc
    (u + v) ^ 3 - (u + v) - 1 =
        (u ^ 3 + v ^ 3 - 1) + (3 * (u * v) - 1) * (u + v) := by ring
    _ = 0 := by rw [hu, hv, huv]; dsimp [alpha, beta]; ring

theorem nonnegative_cube_root (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
  calc
    (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        (x ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
    _ = x ^ (((1 : ℝ) / 3) * 3) := (Real.rpow_mul hx _ _).symm
    _ = x := by norm_num

theorem cube_root_positive_negative_witness :
    (2 : ℝ) ^ 3 = 8 ∧ (3 : ℝ) ^ 3 ≠ 8 := by norm_num

def plasticCardan : ℝ :=
  alpha (Real.sqrt 69) ^ ((1 : ℝ) / 3) +
    beta (Real.sqrt 69) ^ ((1 : ℝ) / 3)

theorem plasticCardan_equation : plasticCardan ^ 3 - plasticCardan - 1 = 0 := by
  have hs : (Real.sqrt (69 : ℝ)) ^ 2 = 69 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (69 : ℝ) := Real.sqrt_nonneg 69
  have ha : 0 ≤ alpha (Real.sqrt 69) := by dsimp [alpha]; positivity
  have hb : 0 ≤ beta (Real.sqrt 69) := by dsimp [beta]; nlinarith
  exact (cardan_sum (Real.sqrt 69) _ _ hs
    (nonnegative_cube_root _ ha) (nonnegative_cube_root _ hb)).2

theorem unit_shift_changes_target_witness :
    3 * alpha (Real.sqrt 69) + 3 * beta (Real.sqrt 69) = 3 ∧
    (3 : ℝ) ^ 3 - 3 - 1 ≠ 0 := by
  constructor
  · dsimp [alpha, beta]; ring
  · norm_num

theorem unit_norm_pell_witness :
    (25 : ℤ) ^ 2 - 69 * 3 ^ 2 = 4 ∧
    (24 : ℤ) ^ 2 - 69 * 3 ^ 2 ≠ 4 := by norm_num

theorem cubic_auxiliary_identity (t y : ℝ) (hy : y ^ 3 - t * y - 1 = 0) :
    y * (t + 3 - 3 * y) = (y - 1) ^ 3 := by nlinarith

theorem cubic_auxiliary_positive_negative_witness :
    (2 : ℝ) * (7 / 2 + 3 - 3 * 2) = (2 - 1) ^ 3 ∧
    (2 : ℝ) * (3 + 3 - 3 * 2) ≠ (2 - 1) ^ 3 := by norm_num

theorem plastic_unit_identities (r : ℝ) (hr : r ^ 3 - r - 1 = 0) :
    r ^ 4 * (r - 1) = 1 ∧ r ^ 13 * (4 - 3 * r) = 1 := by
  constructor
  · linear_combination (r ^ 2 - r + 1) * hr
  · linear_combination
      (-3 * r ^ 11 + 4 * r ^ 10 - 3 * r ^ 9 + r ^ 8 + r ^ 7 -
        2 * r ^ 6 + 2 * r ^ 5 - r ^ 4 + r ^ 2 - r + 1) * hr

theorem plastic_units_positive_witness :
    plasticCardan ^ 4 * (plasticCardan - 1) = 1 ∧
    plasticCardan ^ 13 * (4 - 3 * plasticCardan) = 1 :=
  plastic_unit_identities plasticCardan plasticCardan_equation

theorem plastic_units_negative_witness :
    (2 : ℝ) ^ 4 * (2 - 1) ≠ 1 ∧ (2 : ℝ) ^ 13 * (4 - 3 * 2) ≠ 1 := by
  norm_num

def hermiteMatrix (t : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![t + 3, 0, -3; -3, t + 3, -3 * t; 0, -3, t + 3]

def dualMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![7, 12, 9; 9, 16, 12; 12, 21, 16]

theorem hermite_determinant (t : ℤ) : (hermiteMatrix t).det = t ^ 3 := by
  simp [hermiteMatrix, Matrix.det_fin_three]
  ring

theorem hermite_determinant_witnesses :
    (hermiteMatrix 1).det = 1 ∧ (hermiteMatrix 2).det ≠ 1 ∧
    (hermiteMatrix 0).det = 0 := by
  simp [hermite_determinant]

theorem dual_determinant : dualMatrix.det = 1 := by
  norm_num [dualMatrix, Matrix.det_fin_three]

def dualSeed : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 28, 1081; 1, 37, 1432; 1, 49, 1897]

theorem dual_consecutive_determinant (n : ℕ) :
    (dualMatrix ^ n * dualSeed).det = -27 := by
  rw [Matrix.det_mul, Matrix.det_pow, dual_determinant]
  norm_num [dualSeed, Matrix.det_fin_three]

theorem dual_positive_negative_witness :
    dualSeed.det = -27 ∧
    ( !![1, 1, 1081; 1, 1, 1432; 1, 1, 1897] :
      Matrix (Fin 3) (Fin 3) ℤ).det = 0 := by
  norm_num [dualSeed, Matrix.det_fin_three]

def cubicNorm (a b c : ℤ) : ℤ :=
  a ^ 3 + 2 * a ^ 2 * c - a * b ^ 2 - 3 * a * b * c +
    a * c ^ 2 + b ^ 3 - b * c ^ 2 + c ^ 3

theorem cubic_norm_as_determinant (a b c : ℤ) :
    ( !![a, c, b; b, a + c, b + c; c, b, a + c] :
      Matrix (Fin 3) (Fin 3) ℤ).det = cubicNorm a b c := by
  simp [Matrix.det_fin_three, cubicNorm]
  ring

theorem hermite_preserves_norm (a b c : ℤ) :
    cubicNorm (4 * a - 3 * c) (-3 * a + 4 * b - 3 * c) (-3 * b + 4 * c) =
      cubicNorm a b c := by unfold cubicNorm; ring

theorem cubic_norm_witnesses :
    cubicNorm 1 (-2) 1 = 1 ∧ cubicNorm 1 (-14) 10 = 1 ∧
    cubicNorm 2 (-4) 2 = 8 ∧ cubicNorm 2 (-4) 2 ≠ 1 := by
  norm_num [cubicNorm]

def hermiteCoeffs : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, -2, 1)
  | n + 1 =>
      let v := hermiteCoeffs n
      (4 * v.1 - 3 * v.2.2,
       -3 * v.1 + 4 * v.2.1 - 3 * v.2.2,
       -3 * v.2.1 + 4 * v.2.2)

theorem hermite_coeffs_norm (n : ℕ) :
    cubicNorm (hermiteCoeffs n).1 (hermiteCoeffs n).2.1 (hermiteCoeffs n).2.2 = 1 := by
  induction n with
  | zero => norm_num [hermiteCoeffs, cubicNorm]
  | succ n ih => simpa only [hermiteCoeffs, hermite_preserves_norm] using ih

theorem hermite_recurrence_witnesses :
    hermiteCoeffs 1 = (1, -14, 10) ∧
    hermiteCoeffs 2 = (-26, -89, 82) ∧
    hermiteCoeffs 1 ≠ (1, -13, 10) := by norm_num [hermiteCoeffs]

theorem hermite_linear_form (r a b c : ℝ) (hr : r ^ 3 - r - 1 = 0) :
    (4 * a - 3 * c) + (-3 * a + 4 * b - 3 * c) * r +
        (-3 * b + 4 * c) * r ^ 2 =
      (4 - 3 * r) * (a + b * r + c * r ^ 2) := by
  linear_combination 3 * c * hr

theorem hermite_evaluation (n : ℕ) (r : ℝ) (hr : r ^ 3 - r - 1 = 0) :
    ((hermiteCoeffs n).1 : ℝ) + ((hermiteCoeffs n).2.1 : ℝ) * r +
        ((hermiteCoeffs n).2.2 : ℝ) * r ^ 2 =
      (r - 1) ^ 2 * (4 - 3 * r) ^ n := by
  induction n with
  | zero => norm_num [hermiteCoeffs]; ring
  | succ n ih =>
      simp only [hermiteCoeffs]
      push_cast
      rw [hermite_linear_form r _ _ _ hr, ih, pow_succ]
      ring

theorem hermite_linear_form_witnesses :
    (1 : ℝ) + (-14) * plasticCardan + 10 * plasticCardan ^ 2 =
        (4 - 3 * plasticCardan) * (1 - 2 * plasticCardan + plasticCardan ^ 2) ∧
    (1 : ℝ) + (-14) * 2 + 10 * 2 ^ 2 ≠
        (4 - 3 * 2) * (1 - 2 * 2 + 2 ^ 2) := by
  constructor
  · convert hermite_linear_form plasticCardan 1 (-2) 1 plasticCardan_equation using 1 <;> ring
  · norm_num

def falling : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => falling k * (Polynomial.X - Polynomial.C (k : ℚ))

def fallingJets (m : ℕ) (x : Fin m → ℚ) (orders : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℚ :=
  fun i j => ((Polynomial.derivative^[orders i]) (falling j.val)).eval (x i)

def mahlerJets (m : ℕ) (x : Fin m → ℚ) (orders : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℚ :=
  fun i j => fallingJets m x orders i j / (j.val.factorial : ℚ)

theorem jet_column_denominator_clearing (m : ℕ) (x : Fin m → ℚ)
    (orders : Fin m → ℕ) :
    mahlerJets m x orders * Matrix.diagonal (fun j : Fin m => (j.val.factorial : ℚ)) =
      fallingJets m x orders := by
  ext i j
  have hj : (j.val.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero j.val
  simp [Matrix.mul_diagonal, mahlerJets, hj]

theorem jet_determinant_conservation (m : ℕ) (x : Fin m → ℚ)
    (orders : Fin m → ℕ) :
    (fallingJets m x orders).det =
      (mahlerJets m x orders).det * ∏ j : Fin m, (j.val.factorial : ℚ) := by
  have h := congrArg Matrix.det (jet_column_denominator_clearing m x orders)
  rw [Matrix.det_mul, Matrix.det_diagonal] at h
  exact h.symm

theorem actual_jet_positive_witness :
    (fallingJets 3 ![0, 6, 12] (fun _ => 0)).det = 432 ∧
    (mahlerJets 3 ![0, 6, 12] (fun _ => 0)).det = 216 := by
  norm_num [fallingJets, mahlerJets, falling, Matrix.det_fin_three]

theorem actual_jet_negative_witness :
    (fallingJets 3 (fun _ => 6) (fun _ => 0)).det = 0 ∧
    (fallingJets 3 ![0, 6, 12] (fun _ => 0)).det ≠
      (mahlerJets 3 ![0, 6, 12] (fun _ => 0)).det := by
  norm_num [fallingJets, mahlerJets, falling, Matrix.det_fin_three]

def monomialValues (m : ℕ) (x : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => x i ^ j.val

theorem shared_different_scaling (m : ℕ) (x : Fin m → ℚ) (h : ℚ) :
    (monomialValues m (fun i => h * x i)).det =
      (monomialValues m x).det * ∏ j : Fin m, h ^ j.val := by
  have hm : monomialValues m (fun i => h * x i) =
      monomialValues m x * Matrix.diagonal (fun j : Fin m => h ^ j.val) := by
    ext i j
    simp [monomialValues, Matrix.mul_diagonal, mul_pow, mul_comm]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal]

theorem shared_different_witnesses :
    (monomialValues 3 ![0, 6, 12]).det = 6 ^ 3 * 2 ∧
    (monomialValues 3 ![0, 6, 12]).det ≠ 6 ^ 2 * 2 := by
  norm_num [monomialValues, Matrix.det_fin_three]

def mono3 (h : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 1, h, h ^ 2; 1, 2 * h, (2 * h) ^ 2]

def mahler3 (h : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 1, h, h * (h - 1) / 2;
      1, 2 * h, (2 * h) * (2 * h - 1) / 2]

theorem three_column_conservation (h : ℚ) :
    (mono3 h).det = 2 * h ^ 3 ∧ (mahler3 h).det = h ^ 3 := by
  constructor <;> simp [mono3, mahler3, Matrix.det_fin_three] <;> ring

theorem jet_positive_witness :
    (mono3 6).det = 432 ∧ (mahler3 6).det = 216 := by
  norm_num [mono3, mahler3, Matrix.det_fin_three]

theorem jet_negative_witness :
    (mono3 6).det ≠ (mahler3 6).det ∧ (mono3 0).det = 0 := by
  norm_num [mono3, mahler3, Matrix.det_fin_three]

theorem jet_exact_prime_power_witnesses :
    (432 : ℤ) = 2 ^ 4 * 3 ^ 3 ∧ (216 : ℤ) = 2 ^ 3 * 3 ^ 3 ∧
    ¬ (2 ^ 5 : ℤ) ∣ 432 ∧ ¬ (3 ^ 4 : ℤ) ∣ 432 ∧
    ¬ (2 ^ 4 : ℤ) ∣ 216 ∧ ¬ (3 ^ 4 : ℤ) ∣ 216 := by norm_num

theorem odd_prime_lifting_witness :
    (6 : ℤ) ^ 5 - 1 = 7775 ∧
    (5 ^ 2 : ℤ) ∣ ((6 : ℤ) ^ 5 - 1) ∧
    ¬ (5 ^ 3 : ℤ) ∣ ((6 : ℤ) ^ 5 - 1) := by norm_num

theorem two_adic_lifting_negative_witness :
    (3 : ℤ) ^ 2 - 1 = 8 ∧
    (2 ^ 3 : ℤ) ∣ ((3 : ℤ) ^ 2 - 1) ∧
    ¬ (2 ^ 4 : ℤ) ∣ ((3 : ℤ) ^ 2 - 1) ∧
    (1 + 1 : ℕ) ≠ 3 := by norm_num

theorem integer_determinant_divisor_bound (m : ℕ)
    (A : Matrix (Fin m) (Fin m) ℤ) (d : ℤ) (hd : 0 < d)
    (hdiv : d ∣ A.det) (hn : A.det ≠ 0) : d ≤ |A.det| := by
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : k ≠ 0 := by
    intro h
    apply hn
    simpa [h] using hk
  have hk1 : (1 : ℤ) ≤ |k| := by
    rcases le_total 0 k with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  calc
    d ≤ d * |k| := by nlinarith
    _ = |d * k| := by rw [abs_mul, abs_of_pos hd]
    _ = |A.det| := by rw [← hk]

theorem integer_bound_positive_negative_witness :
    (6 : ℤ) ≤ |(-30 : ℤ)| ∧ (6 : ℤ) ∣ (-30 : ℤ) ∧
    (6 : ℤ) ∣ 0 ∧ ¬ (6 : ℤ) ≤ |(0 : ℤ)| := by norm_num

def jointPolynomial : Polynomial ℤ :=
  Polynomial.X ^ 8 + Polynomial.X ^ 6 - Polynomial.X ^ 2 - 1

theorem joint_factor_certificates :
    jointPolynomial = (Polynomial.X ^ 6 - 1) * (Polynomial.X ^ 2 + 1) ∧
    jointPolynomial = (Polynomial.X ^ 4 - 1) *
      (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) ∧
    jointPolynomial = (Polynomial.X ^ 2 - 1) *
      (Polynomial.X ^ 6 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 1) := by
  dsimp [jointPolynomial]
  constructor
  · ring
  constructor <;> ring

theorem joint_three_thickening_certificate :
    jointPolynomial = (Polynomial.X ^ 2 - 1) ^ 3 * (Polynomial.X ^ 2 + 4) +
      9 * (Polynomial.X ^ 2 - 1) ^ 2 + 6 * (Polynomial.X ^ 2 - 1) := by
  unfold jointPolynomial
  ring

theorem joint_two_thickening_certificate :
    jointPolynomial = (Polynomial.X - 1) ^ 2 *
      (Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 +
        6 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 10 * Polynomial.X + 11) +
      12 * (Polynomial.X - 1) := by
  unfold jointPolynomial
  ring

theorem joint_archimedean_value (r : ℝ) (hr : r ^ 3 - r - 1 = 0) :
    r ^ 8 + r ^ 6 - r ^ 2 - 1 = 2 * r ^ 2 + 5 * r + 2 := by
  linear_combination (r ^ 5 + 2 * r ^ 3 + r ^ 2 + 2 * r + 3) * hr

theorem joint_positive_negative_witness :
    (1 : ℤ) ^ 8 + 1 ^ 6 - 1 ^ 2 - 1 = 0 ∧
    (2 : ℤ) ^ 8 + 2 ^ 6 - 2 ^ 2 - 1 ≠ 0 ∧
    (8 : ℕ) < (2 - 1) + (3 - 1) + (5 - 1) + (7 - 1) := by norm_num

theorem joint_three_certificate_witness :
    (2 : ℤ) ^ 8 + 2 ^ 6 - 2 ^ 2 - 1 =
      (2 ^ 2 - 1) ^ 3 * (2 ^ 2 + 4) + 9 * (2 ^ 2 - 1) ^ 2 + 6 * (2 ^ 2 - 1) ∧
    (2 : ℤ) ^ 8 + 2 ^ 6 - 2 ^ 2 - 1 ≠
      (2 ^ 2 - 1) ^ 3 * (2 ^ 2 + 4) := by norm_num

theorem rational_arch_border_witness :
    (3 * (4 / 3 : ℚ) - 4) = 0 ∧
    (3 * (5 / 3 : ℚ) - 4) ≠ 0 := by norm_num

theorem archive_subspace_signature (r R d t : ℕ) :
    EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound r R d t =
      2 ^ ((16 * (r + R + 1)) ^ (3 * r + 70) *
        ((d + 1) ^ 7 * (t + 1) ^ 6 *
          (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := rfl

theorem archive_vojta_signature (b j : ℕ) :
    VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials b =
      VojtaConjecture.AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5) ∧
    VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold b j =
      VojtaConjecture.AbcStatement.tower 3
        ((j + 2) ^ (2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))) := ⟨rfl, rfl⟩

end

end Wave6Wall1
