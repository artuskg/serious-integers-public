import Mathlib
import ArtinHolomorphy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

namespace Wave7Wall3

open scoped BigOperators

/-- `(a,b)` means `a + b * φ`, where `φ^2 = φ + 1`. -/
abbrev Golden := ℤ × ℤ
abbrev A5Class := Fin 5
abbrev A5Row := Fin 5

def goldenMul (x y : Golden) : Golden :=
  (x.1 * y.1 + x.2 * y.2,
   x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def goldenScale (n : ℤ) (x : Golden) : Golden := (n * x.1, n * x.2)
def goldenConj (x : Golden) : Golden := (x.1 + x.2, -x.2)
def sqrtFive : Golden := (-1, 2)

def classSize : A5Class → ℤ := ![1, 15, 20, 12, 12]
def centralizerSize : A5Class → ℤ := ![60, 4, 3, 5, 5]

/-- Rows: 1, 3, 3', 4, 5. Columns: 1, 2A, 3A, 5A, 5B. -/
def characterTable : A5Row → A5Class → Golden :=
  ![![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
    ![(3, 0), (-1, 0), (0, 0), (0, 1), (1, -1)],
    ![(3, 0), (-1, 0), (0, 0), (1, -1), (0, 1)],
    ![(4, 0), (0, 0), (1, 0), (-1, 0), (-1, 0)],
    ![(5, 0), (1, 0), (-1, 0), (0, 0), (0, 0)]]

/-- Sixty times the character inner product, in exact coordinates. -/
def goldenInner (F G : A5Class → Golden) : Golden :=
  ∑ c : A5Class, goldenScale (classSize c) (goldenMul (F c) (G c))

theorem sizes_times_centralizers :
    ∀ c : A5Class, classSize c * centralizerSize c = 60 := by decide

theorem exact_character_orthogonality :
    ∀ i j : A5Row, goldenInner (characterTable i) (characterTable j) =
      if i = j then (60, 0) else (0, 0) := by decide

/-- Sums of the nontrivial A4 linear character over each A5 class.
    The two order-three A4 classes contribute 4ω + 4ω² = -4. -/
def a4CharacterMass : A5Class → ℤ := ![1, 3, -4, 0, 0]
/-- Sums of the quadratic D5 character over each A5 class. -/
def d5CharacterMass : A5Class → ℤ := ![1, -5, 0, 2, 2]

/-- Exact induction class-value equation; subgroup order is 12. -/
theorem a4_induction_class_values :
    ∀ c : A5Class,
      (centralizerSize c * a4CharacterMass c, 0) =
        goldenScale 12 (characterTable 4 c) := by decide

/-- Exact induction class-value equation; subgroup order is 10. -/
theorem d5_induction_class_values :
    ∀ c : A5Class,
      (centralizerSize c * d5CharacterMass c, 0) =
        goldenScale 10 (characterTable 1 c + characterTable 2 c) := by decide

theorem three_plus_three_prime :
    (fun c => characterTable 1 c + characterTable 2 c) =
      ![(6, 0), (-2, 0), (0, 0), (1, 0), (1, 0)] := by
  funext c
  fin_cases c <;> decide

/-- A virtual character, with order vector (0,-1,1,1,0). -/
def counterfeitTheta (c : A5Class) : Golden :=
  characterTable 3 c - characterTable 1 c + characterTable 2 c

def counterfeitOrders : A5Row → ℤ := ![0, -1, 1, 1, 0]

theorem counterfeit_exact_values :
    counterfeitTheta = ![(4, 0), (0, 0), (1, 0), (0, -2), (-2, 2)] := by
  funext c
  fin_cases c <;> decide

theorem counterfeit_exact_orders :
    ∀ i : A5Row,
      goldenInner counterfeitTheta (characterTable i) =
        goldenScale (counterfeitOrders i) (60, 0) := by decide

theorem counterfeit_negative_order : counterfeitOrders 1 = -1 := by decide

/-- This actual fixed-point argument applies to every finite coset action.
    For an element of order five, squaring does not change its fixed points. -/
theorem fifth_power_fixed_square_iff {A : Type*} (g : A → A)
    (hfive : ∀ x, g (g (g (g (g x)))) = x) (x : A) :
    g (g x) = x ↔ g x = x := by
  constructor
  · intro h
    have hfour : g (g (g (g x))) = x := by
      calc
        g (g (g (g x))) = g (g x) := congrArg (fun y => g (g y)) h
        _ = x := h
    have h := hfive x
    rw [hfour] at h
    exact h
  · intro h
    simp only [h]

theorem fifth_power_fixed_point_sets {A : Type*} [Fintype A] [DecidableEq A] (g : A → A)
    (hfive : ∀ x, g (g (g (g (g x)))) = x) :
    (Finset.univ.filter (fun x => g (g x) = x)) =
      (Finset.univ.filter (fun x => g x = x)) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fifth_power_fixed_square_iff g hfive x

noncomputable section

def phi : ℝ := (1 + Real.sqrt 5) / 2
def goldenEval (x : Golden) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * phi

theorem phi_squared : phi * phi = phi + 1 := by
  have h : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [phi]
  nlinarith

theorem goldenEval_mul (x y : Golden) :
    goldenEval (goldenMul x y) = goldenEval x * goldenEval y := by
  dsimp [goldenEval, goldenMul]
  push_cast
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * phi_squared

theorem goldenEval_sqrtFive : goldenEval sqrtFive = Real.sqrt 5 := by
  norm_num [goldenEval, sqrtFive, phi]; ring

def realInner (F G : A5Class → ℝ) : ℝ :=
  (F 0 * G 0 + 15 * F 1 * G 1 + 20 * F 2 * G 2 +
    12 * F 3 * G 3 + 12 * F 4 * G 4) / 60

def realCharacter (i : A5Row) (c : A5Class) : ℝ := goldenEval (characterTable i c)
def realDifference : A5Class → ℝ := ![0, 0, 0, Real.sqrt 5, -Real.sqrt 5]

theorem real_character_difference :
    (fun c => realCharacter 1 c - realCharacter 2 c) = realDifference := by
  funext c
  fin_cases c <;> norm_num [realCharacter, characterTable, goldenEval, phi,
    realDifference] <;> ring

theorem difference_inner_formula (F : A5Class → ℝ) :
    realInner F realDifference = (Real.sqrt 5 / 5) * (F 3 - F 4) := by
  norm_num [realInner, realDifference]; ring

theorem difference_inner_zero_iff (F : A5Class → ℝ) :
    realInner F realDifference = 0 ↔ F 3 = F 4 := by
  rw [difference_inner_formula]
  have hcoeff : Real.sqrt 5 / 5 ≠ 0 :=
    div_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num))) (by norm_num)
  simp only [mul_eq_zero, hcoeff, false_or, sub_eq_zero]

/-- The required hypothesis is equality of the two class values. -/
theorem equal_five_values_blind (F : A5Class → ℝ) (h : F 3 = F 4) :
    realInner F realDifference = 0 := by
  rw [difference_inner_formula, h]
  ring

theorem counterfeit_blind (F : A5Class → ℝ) (h : F 3 = F 4) :
    realInner F (fun c => goldenEval (counterfeitTheta c)) =
      realInner F (realCharacter 3) := by
  norm_num [realInner, counterfeitTheta, goldenEval, realCharacter, characterTable]
  rw [h]
  ring

/-- An arbitrary rational-valued class function need not be blind. -/
theorem rational_valued_counterexample :
    ∃ F : A5Class → ℚ,
      realInner (fun c => (F c : ℝ)) realDifference ≠ 0 := by
  refine ⟨![0, 0, 0, 1, 0], ?_⟩
  have heq : realInner (fun c => ((![0, 0, 0, 1, 0] : A5Class → ℚ) c : ℝ))
      realDifference = Real.sqrt 5 / 5 := by
    norm_num [realInner, realDifference]; ring
  rw [heq]
  exact div_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num))) (by norm_num)

end

theorem exact_order_reduction (n3 n3' n4 n5 m : ℤ)
    (hsum : n3 + n3' = m) (_hm : 0 ≤ m) (h5 : 0 ≤ n5) :
    (0 ≤ n3 ∧ 0 ≤ n3' ∧ 0 ≤ n4 ∧ 0 ≤ n5) ↔
      (|n3 - n3'| ≤ m ∧ 0 ≤ n4) := by
  rw [abs_le]
  omega

theorem positive_order_witness :
    (1 : ℤ) + 2 = 3 ∧ 0 ≤ (4 : ℤ) ∧ |(1 : ℤ) - 2| ≤ 3 ∧ 0 ≤ (3 : ℤ) := by
  norm_num

theorem negative_order_witness :
    (-1 : ℤ) + 1 = 0 ∧ 0 ≤ (0 : ℤ) ∧ 0 ≤ (1 : ℤ) ∧
      ¬ |(-1 : ℤ) - 1| ≤ 0 ∧ (-1 : ℤ) < 0 := by norm_num

/-- Exact coefficient divisibility by sqrt(5) in Z[φ]. -/
theorem sqrtFive_multiple_iff (z : Golden) :
    (∃ k : ℤ, z = goldenScale k sqrtFive) ↔ z.2 = -2 * z.1 := by
  constructor
  · rintro ⟨k, rfl⟩
    dsimp [goldenScale, sqrtFive]
    ring
  · intro h
    refine ⟨-z.1, ?_⟩
    apply Prod.ext
    · dsimp [goldenScale, sqrtFive]
      ring
    · dsimp [goldenScale, sqrtFive]
      linarith

/-- Conjugate-balanced root bundles satisfy the divisibility condition. -/
theorem conjugate_difference_divisible (z : Golden) :
    z - goldenConj z = goldenScale z.2 sqrtFive := by
  apply Prod.ext <;> dsimp [goldenConj, goldenScale, sqrtFive] <;> ring

/-- If t/√5 is integral and t²-2q is also an integral multiple of √5,
    a single conjugate root pair forces 5 | q. -/
theorem single_pair_integrality_obstruction (q k ell : ℤ) (hq : q % 5 ≠ 0) :
    goldenMul (-k, 2 * k) (-k, 2 * k) - (2 * q, 0) ≠
      goldenScale ell sqrtFive := by
  intro h
  have hfirst := congrArg Prod.fst h
  have hsecond := congrArg Prod.snd h
  dsimp [goldenMul, goldenScale, sqrtFive] at hfirst hsecond
  have hell : ell = 0 := by nlinarith [hsecond]
  have hbalance : 5 * (k * k) = 2 * q := by nlinarith [hfirst]
  omega

def rootPairPowerSums (trace : Golden) (q : ℤ) : ℕ → Golden
  | 0 => (2, 0)
  | 1 => trace
  | n + 2 => goldenMul trace (rootPairPowerSums trace q (n + 1)) -
      goldenScale q (rootPairPowerSums trace q n)

theorem goldenConj_mul (x y : Golden) :
    goldenConj (goldenMul x y) = goldenMul (goldenConj x) (goldenConj y) := by
  apply Prod.ext <;> dsimp [goldenConj, goldenMul] <;> ring

theorem goldenConj_sub (x y : Golden) :
    goldenConj (x - y) = goldenConj x - goldenConj y := by
  apply Prod.ext <;> dsimp [goldenConj] <;> ring

theorem goldenConj_scale (n : ℤ) (x : Golden) :
    goldenConj (goldenScale n x) = goldenScale n (goldenConj x) := by
  apply Prod.ext <;> dsimp [goldenConj, goldenScale] <;> ring

theorem rootPairPowerSums_conjugate (trace : Golden) (q : ℤ) (r : ℕ) :
    rootPairPowerSums (goldenConj trace) q r =
      goldenConj (rootPairPowerSums trace q r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => norm_num [rootPairPowerSums, goldenConj]
    | succ r =>
      cases r with
      | zero => rfl
      | succ r =>
        have h1 := ih (r + 1) (by omega)
        have h0 := ih r (by omega)
        simp only [rootPairPowerSums, h1, h0, goldenConj_sub,
          goldenConj_mul, goldenConj_scale]

theorem all_power_sum_differences_integral (trace : Golden) (q : ℤ) (r : ℕ) :
    ∃ k : ℤ, rootPairPowerSums trace q r -
        rootPairPowerSums (goldenConj trace) q r = goldenScale k sqrtFive := by
  rw [rootPairPowerSums_conjugate]
  exact ⟨(rootPairPowerSums trace q r).2,
    conjugate_difference_divisible (rootPairPowerSums trace q r)⟩

theorem shifted_counts_nonnegative_iff (a b k : ℤ) :
    (0 ≤ a + k ∧ 0 ≤ b - k) ↔ (-a ≤ k ∧ k ≤ b) := by omega

/-- The exact all-r coefficient test, with no analytic hypotheses. -/
theorem all_r_sqrtFive_integrality_iff (z : ℕ → Golden) :
    (∀ r : ℕ, ∃ k : ℤ, z r = goldenScale k sqrtFive) ↔
      (∀ r : ℕ, (z r).2 = -2 * (z r).1) := by
  simp only [sqrtFive_multiple_iff]

/-- The coefficient of φ in the reciprocal-pair power sum. -/
def q11Shift (r : ℕ) : ℤ := (rootPairPowerSums (0, 1) 11 r).2

theorem q11_first_two_power_sums :
    rootPairPowerSums (0, 1) 11 1 = (0, 1) ∧
      rootPairPowerSums (0, 1) 11 2 = (-21, 1) := by decide

theorem q11_first_two_shifts : q11Shift 1 = 1 ∧ q11Shift 2 = 1 := by decide

def shiftFiveCounts (N : A5Class → ℤ) (k : ℤ) : A5Class → ℤ :=
  ![N 0, N 1, N 2, N 3 - k, N 4 + k]

/-- The first two independently computed unramified point-count rows. -/
def q11GenuineCounts : Fin 2 → A5Class → ℤ :=
  ![![0, 3, 5, 2, 0], ![3, 24, 35, 28, 28]]

def q11FakeCounts (i : Fin 2) : A5Class → ℤ :=
  shiftFiveCounts (q11GenuineCounts i) (q11Shift (i.val + 1))

theorem q11_fake_counts_exact :
    q11FakeCounts = ![![0, 3, 5, 1, 1], ![3, 24, 35, 27, 29]] := by
  funext i c
  fin_cases i <;> fin_cases c <;> decide

theorem q11_counts_nonnegative :
    ∀ (i : Fin 2) (c : A5Class),
      0 ≤ q11GenuineCounts i c ∧ 0 ≤ q11FakeCounts i c := by decide

noncomputable section

def rawCountTrace (N : A5Class → ℤ) (F : A5Class → ℝ) : ℝ :=
  (N 0 : ℝ) * F 0 + (N 1 : ℝ) * F 1 + (N 2 : ℝ) * F 2 +
    (N 3 : ℝ) * F 3 + (N 4 : ℝ) * F 4

theorem shift_preserves_equal_five_trace (N : A5Class → ℤ) (k : ℤ)
    (F : A5Class → ℝ) (h : F 3 = F 4) :
    rawCountTrace (shiftFiveCounts N k) F = rawCountTrace N F := by
  norm_num [rawCountTrace, shiftFiveCounts]
  rw [h]
  ring

theorem q11_fake_counts_blind (i : Fin 2) (F : A5Class → ℝ) (h : F 3 = F 4) :
    rawCountTrace (q11FakeCounts i) F = rawCountTrace (q11GenuineCounts i) F := by
  exact shift_preserves_equal_five_trace (q11GenuineCounts i)
    (q11Shift (i.val + 1)) F h

end

/-- Computable Legendre symbol at an odd prime, by its square-residue definition. -/
def legendreFinite (p : ℕ) (a : ℤ) : ℤ :=
  if a % (p : ℤ) = 0 then 0
  else if ∃ y : Fin p, ((y.val : ℤ) ^ 2) % (p : ℤ) = a % (p : ℤ)
    then 1 else -1

def ecCubic (x : ℤ) : ℤ := 4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79

def ecLegendreSum (p : ℕ) : ℤ :=
  ∑ x : Fin p, legendreFinite p (ecCubic (x.val : ℤ))

def ecAffineCount (p : ℕ) : ℕ :=
  ∑ x : Fin p, ∑ y : Fin p,
    if (((y.val : ℤ) ^ 2 + (y.val : ℤ) -
        ((x.val : ℤ) ^ 3 - (x.val : ℤ) ^ 2 - 10 * (x.val : ℤ) - 20)) %
        (p : ℤ)) = 0 then 1 else 0

def firstPrimes : Fin 7 → ℕ := ![3, 5, 7, 13, 17, 19, 23]
def firstTraces : Fin 7 → ℤ := ![-1, 1, -2, 4, -2, 0, -1]

theorem completed_square (x y : ℤ) :
    (2 * y + 1) ^ 2 - ecCubic x =
      4 * (y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20)) := by
  dsimp [ecCubic]
  ring

theorem first_prime_legendre_certificate :
    ∀ i : Fin 7,
      (firstPrimes i).Prime ∧ firstPrimes i ≠ 2 ∧ firstPrimes i ≠ 11 ∧
        ecLegendreSum (firstPrimes i) = -firstTraces i := by decide

/-- An independent count of actual affine solutions, with the point at infinity added. -/
theorem first_prime_point_count_certificate :
    ∀ i : Fin 7,
      ((ecAffineCount (firstPrimes i) : ℕ) : ℤ) + 1 =
        (firstPrimes i : ℤ) + 1 - firstTraces i := by decide

/-- The virtual order row at either newly introduced pole of the corrected counterfeit. -/
def newPoleVirtual (c : A5Class) : Golden :=
  -characterTable 1 c + characterTable 2 c

def newPoleOrders : A5Row → ℤ := ![0, -1, 1, 0, 0]

theorem new_pole_exact_orders :
    ∀ i : A5Row,
      goldenInner newPoleVirtual (characterTable i) =
        goldenScale (newPoleOrders i) (60, 0) := by decide

theorem new_pole_negative_order : newPoleOrders 1 = -1 ∧ newPoleOrders 1 < 0 := by
  decide

noncomputable section

theorem new_pole_blind (F : A5Class → ℝ) (h : F 3 = F 4) :
    realInner F (fun c => goldenEval (newPoleVirtual c)) = 0 := by
  norm_num [realInner, newPoleVirtual, goldenEval, characterTable]
  rw [h]
  ring

end

end Wave7Wall3
