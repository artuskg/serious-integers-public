import SharpMordellConjecture
import AbcInequalityRelative
import AbcInequalityRationals

set_option autoImplicit false
set_option maxHeartbeats 1600000

/- Elementary cancellation, coordinate, and quotient certificates, together with
conditional specializations of the unmodified archive definitions.
No identification with an explicit NumberField or its ring of integers is made.
The source has not been elaborated in this environment. -/
-- Algebraic Target 1 component; it uses only Mathlib ring/ordered-ring tactics.
namespace Wave7

/-- Exact elimination of the intermediate column bound. -/
theorem cancellation_feasible_iff (d n M B L delta : ℝ) :
    (∃ C : ℝ, C ≤ n * (M - B + L) ∧
      d * (M - 3 * L) ≤ C + 2 * delta) ↔
    n * B + (d - n) * M - (n + 3 * d) * L ≤ 2 * delta := by
  constructor
  · rintro ⟨C, hupper, hlower⟩
    nlinarith
  · intro h
    refine ⟨n * (M - B + L), le_rfl, ?_⟩
    nlinarith

/-- The residual width coefficient is exactly the rank deficit. -/
theorem cancellation_decomposition (d n M B L : ℝ) :
    n * B + (d - n) * M - (n + 3 * d) * L =
      d * (B - 4 * L) + (d - n) * (M - B + L) := by
  ring

theorem width_shift_exact (d n M B L t : ℝ) :
    (n * B + (d - n) * (M + t) - (n + 3 * d) * L) -
      (n * B + (d - n) * M - (n + 3 * d) * L) =
      (d - n) * t := by
  ring

theorem near_full_rank_threshold (t : ℝ) :
    (t - 1) * 4 + (t - (t - 1)) * t ^ 2 -
      ((t - 1) + 3 * t) * 1 = t ^ 2 - 3 := by
  ring

/-- A full-rank pairing cancels width, but not its carrying-index threshold. -/
theorem full_rank_feasible_iff (d M B L delta : ℝ) :
    (∃ C : ℝ, C ≤ d * (M - B + L) ∧
      d * (M - 3 * L) ≤ C + 2 * delta) ↔
    d * (B - 4 * L) ≤ 2 * delta := by
  rw [cancellation_feasible_iff]
  constructor <;> intro h <;> nlinarith

/-- The exact algebraic threshold is attained simultaneously at both bounds. -/
theorem cancellation_threshold_attained (d n M B L : ℝ) :
    let C := n * (M - B + L)
    let delta := (n * B + (d - n) * M - (n + 3 * d) * L) / 2
    C = n * (M - B + L) ∧ d * (M - 3 * L) = C + 2 * delta := by
  dsimp
  constructor
  · rfl
  · ring

/-- Nonnegative carrying indices impose the maximum of zero and the raw threshold. -/
theorem nonnegative_threshold_iff (d n M B L delta : ℝ) (hdelta : 0 ≤ delta) :
    (∃ C : ℝ, C ≤ n * (M - B + L) ∧
      d * (M - 3 * L) ≤ C + 2 * delta) ↔
    max 0 ((n * B + (d - n) * M - (n + 3 * d) * L) / 2) ≤ delta := by
  rw [cancellation_feasible_iff]
  constructor
  · intro h
    apply max_le hdelta
    linarith
  · intro h
    have ht := (le_max_right (0 : ℝ)
      ((n * B + (d - n) * M - (n + 3 * d) * L) / 2)).trans h
    linarith

/-- With nonnegative short-column width, losing rank cannot improve the threshold. -/
theorem carrying_lower_bound (d n M B L C delta : ℝ)
    (hnd : n ≤ d) (hwidth : 0 ≤ M - B + L)
    (hupper : C ≤ n * (M - B + L))
    (hlower : d * (M - 3 * L) ≤ C + 2 * delta) :
    d * (B - 4 * L) ≤ 2 * delta := by
  have hp : 0 ≤ (d - n) * (M - B + L) :=
    mul_nonneg (sub_nonneg.mpr hnd) hwidth
  nlinarith

/-- A threshold violation rules out any intermediate column bound. -/
theorem cancellation_impossible (d n M B L delta : ℝ)
    (h : 2 * delta < n * B + (d - n) * M - (n + 3 * d) * L) :
    ¬ ∃ C : ℝ, C ≤ n * (M - B + L) ∧
      d * (M - 3 * L) ≤ C + 2 * delta := by
  intro hc
  have hb := (cancellation_feasible_iff d n M B L delta).mp hc
  linarith

/-- Positive control: full rank permits zero index at B = 4L. -/
theorem cancellation_positive_control (M : ℝ) :
    ∃ C : ℝ, C ≤ 2 * (M - 4 + 1) ∧ 2 * (M - 3) ≤ C := by
  refine ⟨2 * M - 6, ?_, ?_⟩ <;> linarith

/-- Negative control: B = 5L with L = 1 and delta = 0 is impossible. -/
theorem cancellation_negative_control (M : ℝ) :
    ¬ ∃ C : ℝ, C ≤ 2 * (M - 5 + 1) ∧ 2 * (M - 3) ≤ C := by
  rintro ⟨C, hu, hl⟩
  linarith

/-- A one-dimensional rank deficit leaves exactly (M-3)/2 of index here. -/
theorem rank_deficit_control (M delta : ℝ) :
    (∃ C : ℝ, C ≤ M - 3 ∧ 2 * (M - 3) ≤ C + 2 * delta) ↔
    (M - 3) / 2 ≤ delta := by
  constructor
  · rintro ⟨C, hu, hl⟩
    linarith
  · intro h
    refine ⟨M - 3, le_rfl, ?_⟩
    linarith

#print axioms cancellation_feasible_iff
#print axioms cancellation_decomposition
#print axioms width_shift_exact
#print axioms near_full_rank_threshold
#print axioms full_rank_feasible_iff
#print axioms cancellation_threshold_attained
#print axioms nonnegative_threshold_iff
#print axioms carrying_lower_bound
#print axioms cancellation_impossible
#print axioms cancellation_positive_control
#print axioms cancellation_negative_control
#print axioms rank_deficit_control

end Wave7

namespace Wave7Matrices

/-- Columns are the coordinates of 1 and x=u+q*sqrt(2). -/
def basisChange (u q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, u], ![0, q]]

def translateBack (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, -u], ![0, 1]]

def basisDiagonal (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, 0], ![0, q]]

def traceBase : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![2, 0], ![0, 4]]

def traceMoving (u q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![2, 2 * u], ![2 * u, 2 * u ^ 2 + 4 * q ^ 2]]

theorem basis_translation (u q : ℤ) :
    basisChange u q * translateBack u = basisDiagonal q := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [basisChange, translateBack, basisDiagonal]

theorem translateBack_det (u : ℤ) : Matrix.det (translateBack u) = 1 := by
  rw [Matrix.det_fin_two]
  simp [translateBack]

theorem basisChange_det (u q : ℤ) : Matrix.det (basisChange u q) = q := by
  rw [Matrix.det_fin_two]
  simp [basisChange]

theorem trace_pullback (u q : ℤ) :
    Matrix.transpose (basisChange u q) * traceBase * basisChange u q =
      traceMoving u q := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [basisChange, traceBase, traceMoving] <;> ring

theorem traceMoving_det (u q : ℤ) :
    Matrix.det (traceMoving u q) = 8 * q ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [traceMoving]; ring

/-- The symmetric-square change of coordinates before imposing theta^2=2. -/
def sym2Change (u q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, u, u ^ 2], ![0, q, 2 * u * q], ![0, 0, q ^ 2]]

def sym2TranslateBack (u : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, -u, u ^ 2], ![0, 1, -2 * u], ![0, 0, 1]]

def sym2Diagonal (q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 0, 0], ![0, q, 0], ![0, 0, q ^ 2]]

theorem sym2_translation (u q : ℤ) :
    sym2Change u q * sym2TranslateBack u = sym2Diagonal q := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [sym2Change, sym2TranslateBack, sym2Diagonal] <;> ring

theorem sym2TranslateBack_det (u : ℤ) :
    Matrix.det (sym2TranslateBack u) = 1 := by
  rw [Matrix.det_fin_three]
  simp [sym2TranslateBack]

theorem sym2Change_det (u q : ℤ) :
    Matrix.det (sym2Change u q) = q ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [sym2Change]; ring

/-- Multiplication in the fixed integral basis 1,theta with theta^2=2. -/
def multiplicationBase : Matrix (Fin 2) (Fin 3) ℤ :=
  ![![1, 0, 2], ![0, 1, 0]]

/-- Multiplication in the moving order basis 1,x. -/
def multiplicationMoving (u q : ℤ) : Matrix (Fin 2) (Fin 3) ℤ :=
  ![![1, 0, 2 * q ^ 2 - u ^ 2], ![0, 1, 2 * u]]

def relationMoving (u q : ℤ) : Fin 3 → ℤ :=
  ![u ^ 2 - 2 * q ^ 2, -2 * u, 1]

def relationBase : Fin 3 → ℤ := ![-2, 0, 1]

theorem multiplication_diagram (u q : ℤ) :
    multiplicationBase * sym2Change u q =
      basisChange u q * multiplicationMoving u q := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [multiplicationBase, sym2Change, basisChange, multiplicationMoving] <;> ring

/-- The relation line accounts for q^2 of the ambient symmetric-square index q^3. -/
theorem relation_scaling (u q : ℤ) :
    Matrix.mulVec (sym2Change u q) (relationMoving u q) =
      fun i => q ^ 2 * relationBase i := by
  ext i
  fin_cases i <;>
    simp [sym2Change, relationMoving, relationBase, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

theorem relationMoving_kernel (u q : ℤ) :
    Matrix.mulVec (multiplicationMoving u q) (relationMoving u q) = 0 := by
  ext i
  fin_cases i <;>
    simp [multiplicationMoving, relationMoving, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

theorem relationBase_kernel :
    Matrix.mulVec multiplicationBase relationBase = 0 := by
  ext i
  fin_cases i <;>
    norm_num [multiplicationBase, relationBase, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

/-- Trace pairing of the basis 1,rho,rho^2 for rho^3=rho+1. -/
def plasticTrace : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![3, 0, 2], ![0, 2, 3], ![2, 3, 2]]

theorem plasticTrace_det : Matrix.det plasticTrace = -23 := by
  rw [Matrix.det_fin_three]
  norm_num [plasticTrace]

/-- Ordinary scalar evaluation of the dyadic triple produces an outer product. -/
def dyadicVector (c : ℤ) : Fin 3 → ℤ := ![1, c - 1, c]

def dyadicGram (c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => dyadicVector c i * dyadicVector c j

def carryVector : Fin 3 → ℤ := ![1, 1, -1]

theorem dyadic_carry_kernel (c : ℤ) :
    Matrix.mulVec (dyadicGram c) carryVector = 0 := by
  ext i
  fin_cases i <;>
    simp [dyadicGram, dyadicVector, carryVector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

theorem carryVector_ne_zero : carryVector ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 3)
  norm_num [carryVector] at h0

theorem dyadicGram_det (c : ℤ) : Matrix.det (dyadicGram c) = 0 := by
  simp [dyadicGram, dyadicVector, Matrix.det_fin_three]; ring

#print axioms basis_translation
#print axioms translateBack_det
#print axioms basisChange_det
#print axioms trace_pullback
#print axioms traceMoving_det
#print axioms sym2_translation
#print axioms sym2TranslateBack_det
#print axioms sym2Change_det
#print axioms multiplication_diagram
#print axioms relation_scaling
#print axioms relationMoving_kernel
#print axioms relationBase_kernel
#print axioms plasticTrace_det
#print axioms dyadic_carry_kernel
#print axioms carryVector_ne_zero
#print axioms dyadicGram_det

end Wave7Matrices

namespace Wave7Order

def columns (u q a b : ℤ) : ℤ × ℤ := (a + u * b, q * b)

def pairMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem columns_one (u q : ℤ) : columns u q 1 0 = (1, 0) := by
  simp [columns]

theorem columns_generator (u q : ℤ) : columns u q 0 1 = (u, q) := by
  simp [columns]

theorem columns_mul (u q a b c d : ℤ) :
    pairMul (columns u q a b) (columns u q c d) =
      columns u q (a * c + (2 * q ^ 2 - u ^ 2) * b * d)
        (a * d + b * c + 2 * u * b * d) := by
  apply Prod.ext <;> dsimp [pairMul, columns] <;> ring

theorem columns_range (u q : ℤ) (x : ℤ × ℤ) :
    (∃ a b : ℤ, columns u q a b = x) ↔ q ∣ x.2 := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨b, ?_⟩
    exact (congrArg Prod.snd h).symm
  · rintro ⟨b, hb⟩
    refine ⟨x.1 - u * b, b, ?_⟩
    apply Prod.ext
    · dsimp [columns]
      ring
    · exact hb.symm

theorem remainder_eq_iff_dvd (a b q : ℤ) :
    a % q = b % q ↔ q ∣ a - b := by
  constructor
  · intro h
    refine ⟨a / q - b / q, ?_⟩
    have ha := Int.emod_add_mul_ediv a q
    have hb := Int.emod_add_mul_ediv b q
    nlinarith
  · rintro ⟨k, hk⟩
    have he : a = b + q * k := by linarith
    rw [he]
    simp [Int.add_emod]

def residueSetoid (q : ℕ) : Setoid (ℤ × ℤ) where
  r x y := x.2 % (q : ℤ) = y.2 % (q : ℤ)
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem residue_relation_is_lattice_coset
    (u : ℤ) (q : ℕ) (x y : ℤ × ℤ) :
    (residueSetoid q).r x y ↔
      ∃ a b : ℤ, columns u (q : ℤ) a b = x - y := by
  rw [columns_range]
  exact remainder_eq_iff_dvd x.2 y.2 (q : ℤ)

def residue (q : ℕ) (hq : 0 < q) (x : ℤ × ℤ) : Fin q :=
  ⟨(x.2 % (q : ℤ)).toNat, by
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hn := Int.emod_nonneg x.2 (ne_of_gt hq')
    have hl := Int.emod_lt_of_pos x.2 hq'
    omega⟩

theorem residue_section (q : ℕ) (hq : 0 < q) (r : Fin q) :
    residue q hq (0, (r.val : ℤ)) = r := by
  apply Fin.ext
  change (((r.val : ℤ) % (q : ℤ)).toNat) = r.val
  have hn : (0 : ℤ) ≤ r.val := by omega
  have hl : (r.val : ℤ) < q := by exact_mod_cast r.isLt
  rw [Int.emod_eq_of_lt hn hl]
  simp

def quotientEquivFin (q : ℕ) (hq : 0 < q) :
    Quotient (residueSetoid q) ≃ Fin q where
  toFun := Quotient.lift (residue q hq) (by
    intro x y h
    apply Fin.ext
    exact congrArg Int.toNat h)
  invFun := fun r => Quotient.mk (residueSetoid q) (0, (r.val : ℤ))
  left_inv := by
    intro z
    refine Quotient.inductionOn z ?_
    intro x
    apply Quotient.sound
    change (((x.2 % (q : ℤ)).toNat : ℤ) % (q : ℤ)) = x.2 % (q : ℤ)
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hn := Int.emod_nonneg x.2 (ne_of_gt hq')
    have he : ((x.2 % (q : ℤ)).toNat : ℤ) = x.2 % (q : ℤ) := by omega
    rw [he]
    simp
  right_inv := by
    intro r
    exact residue_section q hq r

theorem quotient_card (q : ℕ) (hq : 0 < q) :
    Nat.card (Quotient (residueSetoid q)) = q := by
  calc
    Nat.card (Quotient (residueSetoid q)) = Nat.card (Fin q) :=
      Nat.card_congr (quotientEquivFin q hq)
    _ = q := by simp

theorem order_seven_power_quotient_card (m : ℕ) :
    Nat.card (Quotient (residueSetoid (7 ^ m))) = 7 ^ m := by
  exact quotient_card (7 ^ m) (pow_pos (by decide) m)

theorem canonical_remainder
    (u : ℤ) (q : ℕ) (hq : 0 < q) (x : ℤ × ℤ) :
    ∃ r : Fin q, ∃ a b : ℤ,
      columns u (q : ℤ) a b = x - (0, (r.val : ℤ)) := by
  refine ⟨residue q hq x, ?_⟩
  apply (residue_relation_is_lattice_coset u q x
    (0, ((residue q hq x).val : ℤ))).mp
  change x.2 % (q : ℤ) =
    (((x.2 % (q : ℤ)).toNat : ℤ) % (q : ℤ))
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hn := Int.emod_nonneg x.2 (ne_of_gt hq')
  have he : ((x.2 % (q : ℤ)).toNat : ℤ) = x.2 % (q : ℤ) := by omega
  rw [he]
  simp

#print axioms columns_one
#print axioms columns_generator
#print axioms columns_mul
#print axioms columns_range
#print axioms remainder_eq_iff_dvd
#print axioms residue_relation_is_lattice_coset
#print axioms residue_section
#print axioms quotientEquivFin
#print axioms quotient_card
#print axioms order_seven_power_quotient_card
#print axioms canonical_remainder

end Wave7Order

/- Elementary coordinate certificates only. These declarations do not identify
`coordinateNorm` with `Algebra.norm`, compute a number-field discriminant, or prove
an equality for the archive `HeightOneSpectrum` / `finsum` radical definition. -/
namespace SplitCertificate

-- The parameter m here represents the original positive exponent m + 1.
def q (m : ℕ) : ℤ := 7 ^ (m + 1)

def coordinateNorm (a b : ℤ) : ℤ := a ^ 2 - 2 * b ^ 2

theorem coordinateNorm_mul (a b c d : ℤ) :
    coordinateNorm (a * c + 2 * b * d) (a * d + b * c) =
      coordinateNorm a b * coordinateNorm c d := by
  unfold coordinateNorm
  ring

#print axioms coordinateNorm_mul

theorem quadratic_relation (u q t : ℤ) :
    (u + q * t) ^ 2 - 2 * u * (u + q * t) + coordinateNorm u q =
      q ^ 2 * (t ^ 2 - 2) := by
  unfold coordinateNorm
  ring

#print axioms quadratic_relation

theorem quadratic_discriminant (u q : ℤ) :
    (2 * u) ^ 2 - 4 * coordinateNorm u q = 8 * q ^ 2 := by
  unfold coordinateNorm
  ring

#print axioms quadratic_discriminant

theorem q_ne_zero (m : ℕ) : q m ≠ 0 := by
  unfold q
  exact pow_ne_zero _ (by norm_num)

#print axioms q_ne_zero

theorem q_square_power (m : ℕ) :
    (q m) ^ 2 = (7 : ℤ) ^ (2 * (m + 1)) := by
  unfold q
  rw [← pow_mul]
  congr 1
  omega

#print axioms q_square_power

theorem zero_norm_exact_divisibility (m : ℕ) :
    (q m) ^ 2 ∣ coordinateNorm 0 (q m) ∧
      ¬ 7 * (q m) ^ 2 ∣ coordinateNorm 0 (q m) := by
  constructor
  · refine ⟨-2, ?_⟩
    unfold coordinateNorm
    ring
  · rintro ⟨k, hk⟩
    have hq : (q m) ^ 2 ≠ 0 := pow_ne_zero _ (q_ne_zero m)
    have hmul : (q m) ^ 2 * (-2) = (q m) ^ 2 * (7 * k) := by
      calc
        (q m) ^ 2 * (-2) = coordinateNorm 0 (q m) := by
          unfold coordinateNorm
          ring
        _ = (7 * (q m) ^ 2) * k := hk
        _ = (q m) ^ 2 * (7 * k) := by ring
    have hcancel : (-2 : ℤ) = 7 * k := mul_left_cancel₀ hq hmul
    have hres := congrArg (fun z : ℤ => (z : ZMod 7)) hcancel
    push_cast at hres
    have h7 : (7 : ZMod 7) = 0 := by decide
    have h20 : (-2 : ZMod 7) = 0 := by simpa [h7] using hres
    exact absurd h20 (by decide)

#print axioms zero_norm_exact_divisibility

theorem seven_dvd_q (m : ℕ) : (7 : ℤ) ∣ q m := by
  refine ⟨7 ^ m, ?_⟩
  simp [q, pow_succ, mul_comm]

#print axioms seven_dvd_q

theorem q_residue_zero (m : ℕ) : (q m : ZMod 7) = 0 := by
  rcases seven_dvd_q m with ⟨k, hk⟩
  rw [hk]
  push_cast
  have h7 : (7 : ZMod 7) = 0 := by decide
  simp [h7]

#print axioms q_residue_zero

theorem coordinateNorm_residue (u : ℤ) (m : ℕ) :
    (coordinateNorm u (q m) : ZMod 7) = (u : ZMod 7) ^ 2 := by
  unfold coordinateNorm
  push_cast
  rw [q_residue_zero]
  ring

#print axioms coordinateNorm_residue

def branchResidue (u : ℤ) (m : ℕ) (r : ZMod 7) : ZMod 7 :=
  (u : ZMod 7) + (q m : ZMod 7) * r

theorem branchResidue_eq (u : ℤ) (m : ℕ) (r : ZMod 7) :
    branchResidue u m r = (u : ZMod 7) := by
  simp [branchResidue, q_residue_zero]

#print axioms branchResidue_eq

theorem norm_residue_triple (m : ℕ) :
    (coordinateNorm 0 (q m) : ZMod 7) = 0 ∧
    (coordinateNorm 1 (q m) : ZMod 7) = 1 ∧
    (coordinateNorm 2 (q m) : ZMod 7) = 4 := by
  constructor
  · simpa using coordinateNorm_residue 0 m
  constructor
  · simpa using coordinateNorm_residue 1 m
  · norm_num [coordinateNorm_residue]

#print axioms norm_residue_triple

theorem split_simple_root_certificates :
    (3 : ZMod 7) ^ 2 = 2 ∧ (4 : ZMod 7) ^ 2 = 2 ∧
    (3 : ZMod 7) ≠ 4 ∧ 2 * (3 : ZMod 7) ≠ 0 ∧
    2 * (4 : ZMod 7) ≠ 0 := by
  decide

#print axioms split_simple_root_certificates

theorem eight_residue : (8 : ZMod 7) = 1 := by
  decide

#print axioms eight_residue

theorem marked_unit_certificates (m : ℕ) (r : ZMod 7) :
    (branchResidue 0 m r - 1) * (-1) = 1 ∧
    branchResidue 1 m r * 1 = 1 ∧
    branchResidue 2 m r * 4 = 1 ∧
    (branchResidue 2 m r - 1) * 1 = 1 := by
  simp only [branchResidue_eq]
  decide

#print axioms marked_unit_certificates

/-- A residue support indicator; not the archive logarithmic radical. -/
def markedSupportFlag (u : ℤ) (m : ℕ) (r : ZMod 7) : ℕ :=
  if branchResidue u m r = 0 ∨ branchResidue u m r - 1 = 0 then 1 else 0

theorem marked_support_triple (m : ℕ) (r : ZMod 7) :
    markedSupportFlag 0 m r = 1 ∧
    markedSupportFlag 1 m r = 1 ∧
    markedSupportFlag 2 m r = 0 := by
  simp only [markedSupportFlag, branchResidue_eq]
  decide

#print axioms marked_support_triple

theorem q_one_to_eight :
    [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] =
      [7, 49, 343, 2401, 16807, 117649, 823543, 5764801] := by
  norm_num [q]

#print axioms q_one_to_eight

theorem discriminants_one_to_eight :
    [8 * (q 0) ^ 2, 8 * (q 1) ^ 2, 8 * (q 2) ^ 2, 8 * (q 3) ^ 2,
      8 * (q 4) ^ 2, 8 * (q 5) ^ 2, 8 * (q 6) ^ 2, 8 * (q 7) ^ 2] =
      [392, 19208, 941192, 46118408, 2259801992, 110730297608,
        5425784582792, 265863444556808] := by
  norm_num [q]

#print axioms discriminants_one_to_eight

end SplitCertificate

namespace Wave7Separator

def coordinates (u q a b : ℚ) : ℚ × ℚ := (a + b * u, b * q)

def quadraticNorm (v : ℚ × ℚ) : ℚ := v.1 ^ 2 - 2 * v.2 ^ 2

theorem saturated_separator (u q : ℚ) (hq : q ≠ 0) :
    coordinates u q (-u / q) (1 / q) = (0, 1) := by
  apply Prod.ext
  · dsimp [coordinates]; field_simp [hq]; ring
  · dsimp [coordinates]; field_simp [hq]

theorem separator_unique (u q a b : ℚ) (hq : q ≠ 0) :
    (a + b * u = 0 ∧ b * q = 1) ↔
      (a = -u / q ∧ b = 1 / q) := by
  constructor
  · rintro ⟨ha, hb⟩
    have hb' : b = 1 / q := (eq_div_iff hq).2 hb
    refine ⟨?_, hb'⟩
    rw [hb'] at ha
    field_simp [hq] at ha ⊢
    linarith
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hq]; ring
    · field_simp [hq]

theorem separator_norm (u q : ℚ) (hq : q ≠ 0) :
    quadraticNorm (coordinates u q (-u / q) (1 / q)) = -2 := by
  rw [saturated_separator u q hq]
  norm_num [quadraticNorm]

theorem separator_norm_ne_zero (u q : ℚ) (hq : q ≠ 0) :
    quadraticNorm (coordinates u q (-u / q) (1 / q)) ≠ 0 := by
  rw [separator_norm u q hq]
  norm_num

theorem integral_separator_impossible (u : ℤ) (m : ℕ) :
    ¬ ∃ a b : ℤ, a + b * u = 0 ∧ b * 7 ^ (m + 1) = 1 := by
  rintro ⟨a, b, _ha, hb⟩
  have h := congrArg (fun z : ℤ => (z : ZMod 7)) hb
  push_cast at h
  have h7 : (7 : ZMod 7) = 0 := by decide
  rw [h7, zero_pow (Nat.succ_ne_zero m), mul_zero] at h
  exact absurd h (by decide)

theorem separator_arch_bound (u q : ℝ)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (hq : 7 ≤ q) :
    |(-u) / q| + |1 / q| ≤ 3 / 7 := by
  have hq0 : 0 < q := by linarith
  have hn : (-u) / q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0) hq0.le
  have hp : 0 ≤ (1 : ℝ) / q := div_nonneg zero_le_one hq0.le
  rw [abs_of_nonpos hn, abs_of_nonneg hp]
  calc
    -((-u) / q) + 1 / q = (u + 1) / q := by ring
    _ ≤ 3 / 7 := (div_le_iff₀ hq0).2 (by nlinarith)

theorem branch_product (u q r : ℝ) (hr : r ^ 2 = 2) :
    (u + q * r) * (u - q * r) = u ^ 2 - 2 * q ^ 2 := by
  calc
    (u + q * r) * (u - q * r) = u ^ 2 - q ^ 2 * r ^ 2 := by ring
    _ = u ^ 2 - 2 * q ^ 2 := by rw [hr]; ring

theorem determinant_norm_scaling (q r : ℝ) :
    |(-2) * q * r| = |q| * |(-2) * r| := by
  calc
    |(-2) * q * r| = |q * ((-2) * r)| := by congr 1; ring
    _ = |q| * |(-2) * r| := abs_mul _ _

theorem determinant_comparison_requires (q r K : ℝ)
    (hq : 0 ≤ q) (hr : r ≠ 0)
    (h : |(-2) * q * r| ≤ K * |(-2) * r|) : q ≤ K := by
  have hp : 0 < |(-2) * r| :=
    abs_pos.mpr (mul_ne_zero (by norm_num) hr)
  rw [determinant_norm_scaling, abs_of_nonneg hq] at h
  exact le_of_mul_le_mul_right h hp

#print axioms saturated_separator
#print axioms separator_unique
#print axioms separator_norm
#print axioms separator_norm_ne_zero
#print axioms integral_separator_impossible
#print axioms separator_arch_bound
#print axioms branch_product
#print axioms determinant_norm_scaling
#print axioms determinant_comparison_requires

end Wave7Separator

noncomputable section

namespace Wave7Archive

open NumberField Module
open scoped LaurentSeries

/- These are conditional uses of the archive definitions. They do not prove
   the global height inequality or construct a common arithmetic section. -/

theorem relative_specialization
    {r n C e : ℕ}
    (H : AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt r n C e)
    (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (hd : finrank k F = r)
    (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
      (1 + 1 / ((n : ℝ) + 1)) *
        (AbcInequalityRelative.AbcStatement.logarithmicRadical x +
          Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k +
        (1 + Real.log (finrank ℚ k)) ^ e) := by
  exact H k F hd x hx0 hx1

theorem relative_degree_two
    {n C e : ℕ}
    (H : AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt 2 n C e)
    (F : Type) [Field F] [NumberField F] (hd : finrank ℚ F = 2)
    (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
      (1 + 1 / ((n : ℝ) + 1)) *
        (AbcInequalityRelative.AbcStatement.logarithmicRadical x +
          Real.log |(discr F : ℝ)| / 2) +
      C * (Real.log |(discr ℚ : ℝ)| / finrank ℚ ℚ +
        (1 + Real.log (finrank ℚ ℚ)) ^ e) := by
  simpa only [hd, Nat.cast_ofNat] using H ℚ F hd x hx0 hx1

theorem dyadic_rational_specialization
    {ε K : ℝ}
    (H : AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε K)
    (m : ℕ) :
    ((2 ^ (m + 1) : ℕ) : ℝ) ≤ K *
      (AbcInequalityRationals.AbcStatement.naturalRadical
        ((2 ^ (m + 1) - 1) * 2 ^ (m + 1)) : ℝ) ^ (1 + ε) := by
  have hp : 0 < (2 : ℕ) ^ m := pow_pos (by decide) m
  have ht : 1 < (2 : ℕ) ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hb : 0 < (2 : ℕ) ^ (m + 1) - 1 := by omega
  have hs : 1 + ((2 : ℕ) ^ (m + 1) - 1) = 2 ^ (m + 1) := by omega
  simpa only [one_mul] using
    H 1 (2 ^ (m + 1) - 1) (2 ^ (m + 1)) (by decide) hb (by simp) hs

section Discs

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {A : Subalgebra F F⸨X⸩}

theorem disc_principal_part
    {g k : ℕ} {v : AbsoluteValue E ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (H : SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc g v ι μ)
    (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ f ∈ Submodule.span E (Set.range ι),
      f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
        ∀ j, v (f.coeff j) ≤ 1 := by
  exact H.2.2 k hk

theorem genus_zero_interval (k : ℕ) :
    k ∈ Set.Icc (2 * 0) (4 * 0) ↔ k = 0 := by
  simp

theorem genus_zero_disc_principal_part
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (H : SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc 0 v ι μ) :
    ∃ f ∈ Submodule.span E (Set.range ι),
      f.order = 0 ∧ f.leadingCoeff = 1 ∧
        ∀ j, v (f.coeff j) ≤ 1 := by
  simpa using H.2.2 0 (by simp)

theorem marked_disc_principal_part
    {g n k : ℕ} {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (H : SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc
      g χ v ι μ)
    (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ (c : A →₀ E) (f : E⸨X⸩),
      f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
      f.leadingCoeff = 1 ∧ (∀ j, v (f.coeff j) ≤ 1) ∧
      ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1 := by
  exact H.2.2 k hk

theorem height_from_placewise_discs
    [NumberField E] {g : ℕ} {h : ℝ}
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E)
    (hinf : ∀ v : InfinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩,
      SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc g v.1 ι (μ v))
    (hf : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩,
      SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc g v.1 ι (ν v))
    (hs : {v : FinitePlace E | v (ν v) ≠ 1}.Finite)
    (hb : -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) +
        ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h) :
    SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe g A h := by
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, hinf, hf, hs, hb⟩

end Discs

#print axioms relative_specialization
#print axioms relative_degree_two
#print axioms dyadic_rational_specialization
#print axioms disc_principal_part
#print axioms genus_zero_interval
#print axioms genus_zero_disc_principal_part
#print axioms marked_disc_principal_part
#print axioms height_from_placewise_discs

end Wave7Archive

end
