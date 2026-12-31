import Frozen

-- Mask bits select strictly positive and strictly negative ports. Zero matches neither.
private def picks (a : SignType) (r : Bool) : Bool :=
  decide (a = if r then (1 : SignType) else -1)

private noncomputable def sg (r : Bool) : ℝ := if r then 1 else -1

private noncomputable def digit (a : SignType) (r : Bool) : ℝ :=
  if picks a r then sg r else 0

private lemma splitPort (a : SignType) : (∑ r, digit a r) = (a : ℝ) := by
  cases a <;> simp [digit, picks, sg]

private def entry (a b c d : SignType) (m : Bool × Bool × Bool × Bool) : ℤ :=
  if picks a m.1 ∧ picks b m.2.1 ∧ picks c m.2.2.1 ∧ picks d m.2.2.2 then 1 else 0

private noncomputable def weight (m : Bool × Bool × Bool × Bool) : ℝ :=
  sg m.1 * sg m.2.1 * sg m.2.2.1 * sg m.2.2.2

private lemma splitEntry (a b c d : SignType) (m : Bool × Bool × Bool × Bool) :
    weight m * (entry a b c d m : ℝ) =
      digit a m.1 * digit b m.2.1 * digit c m.2.2.1 * digit d m.2.2.2 := by
  by_cases ha : picks a m.1
  · by_cases hb : picks b m.2.1
    · by_cases hc : picks c m.2.2.1
      · by_cases hd : picks d m.2.2.2 <;> simp [weight, entry, digit, ha, hb, hc, hd]
      · simp [entry, digit, hc]
    · simp [entry, digit, hb]
  · simp [entry, digit, ha]

private lemma splitFour (a b c d : SignType) :
    (∑ m, weight m * (entry a b c d m : ℝ)) = (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) := by
  simp only [splitEntry, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, splitPort]

-- The initial order is ab, cd, da, bc as in the signed contraction.
private def piece {n : ℕ} (t : Frozen.DyadicFourCycleTable n) (m : Bool × Bool × Bool × Bool)
    (x : Frozen.Point n) : ℤ :=
  ∑ i, ∑ k, ∑ l, ∑ j, entry (t.table 0 (x 0) i l) (t.table 1 (x 1) i j)
    (t.table 2 (x 2) k j) (t.table 3 (x 3) k l) m

private lemma pieceSquare {n : ℕ} (t : Frozen.DyadicFourCycleTable n)
    (m : Bool × Bool × Bool × Bool) :
    Frozen.IsSquare (2 ^ t.p) (2 ^ (n - t.p)) (2 ^ t.p) (2 ^ (n - t.p)) 1 1 (piece t m) := by
  refine ⟨fun x l i _ => picks (t.table 0 x i l) m.1,
    fun x i j _ => picks (t.table 1 x i j) m.2.1,
    fun x j k _ => picks (t.table 2 x k j) m.2.2.1,
    fun x k l _ => picks (t.table 3 x k l) m.2.2.2, fun x => ?_⟩
  simp only [piece, entry, Fin.sum_univ_one]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle

private lemma moveMask {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → B → C → C → ℝ) :
    (∑ m, ∑ i, ∑ k, ∑ l, ∑ j, f m i k l j) = ∑ i, ∑ k, ∑ l, ∑ j, ∑ m, f m i k l j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma expansion {n : ℕ} (t : Frozen.DyadicFourCycleTable n) (x : Frozen.Point n) :
    t.contract x = ∑ m, (weight m / 2 ^ t.h) * (piece t m x : ℝ) := by
  calc
    t.contract x = (∑ m, weight m * (piece t m x : ℝ)) / 2 ^ t.h := by
      unfold Frozen.DyadicFourCycleTable.contract piece
      simp only [Int.cast_sum, Finset.mul_sum]
      rw [moveMask]
      simp only [splitFour]
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private lemma thin {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n)
    (t : Frozen.DyadicFourCycleTable n) (m : Bool × Bool × Bool × Bool) :
    Frozen.IsThin η n (piece t m) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hp : (t.p : ℝ) ≤ n := by exact_mod_cast t.hp
  let θ := (t.p : ℝ) / n
  have eq : θ * n = (t.p : ℝ) := div_mul_cancel₀ _ hn'.ne'
  have e := mul_nonneg hη.le hn'.le
  have e₁ : ((2 ^ t.p : ℕ) : ℝ) ≤ 2 ^ ((θ + η) * n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [eq, e]
  have e₂ : ((2 ^ (n - t.p) : ℕ) : ℝ) ≤ 2 ^ ((1 - θ + η) * n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub t.hp]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [eq, e]
  have e₃ : ((1 : ℕ) : ℝ) ≤ 2 ^ (η * n) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) e
  exact ⟨θ, _, _, _, _, _, _, div_nonneg (Nat.cast_nonneg _) hn'.le, (div_le_one hn').mpr hp,
    pieceSquare t m, e₁, e₁, e₂, e₂, e₃, e₃⟩

private lemma budget {η : ℝ} {n J : ℕ} (hbig : 8 ≤ (n : ℝ) * η)
    (hJ : (J : ℝ) ≤ 2 ^ ((η / 2) * n)) :
    ((J * 16 : ℕ) : ℝ) ≤ 2 ^ (η * n) := by
  have absorb : (16 : ℝ) ≤ 2 ^ ((η / 2) * n) := by
    calc
      _ = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith only [hbig]
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ ((η / 2) * n) * 2 ^ ((η / 2) * n) :=
      mul_le_mul hJ absorb (by norm_num) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

private lemma dictionary {η : ℝ} (hη : 0 < η) {n J : ℕ} (hn : 1 ≤ n)
    (hbig : 8 ≤ (n : ℝ) * η) (hJ : (J : ℝ) ≤ 2 ^ ((η / 2) * n))
    (t : Fin J → Frozen.DyadicFourCycleTable n) :
    ∃ F : Finset (Frozen.Point n → ℤ), (F.card : ℝ) ≤ 2 ^ (η * n) ∧
      (∀ f ∈ F, Frozen.IsThin η n f) ∧
      (fun x => ∑ j, (t j).contract x) ∈ Submodule.span ℝ (Frozen.ofInt ℝ '' (F : Set (Frozen.Point n → ℤ))) := by
  classical
  let f := fun q : Fin J × Bool × Bool × Bool × Bool => piece (t q.1) q.2
  let F := Finset.univ.image f
  let S := Submodule.span ℝ (Frozen.ofInt ℝ '' (F : Set (Frozen.Point n → ℤ)))
  refine ⟨F, ?_, ?_, ?_⟩
  · have card : F.card ≤ J * 16 := by
      refine Finset.card_image_le.trans ?_
      simp
    exact (Nat.cast_le.mpr card).trans (budget hbig hJ)
  · intro g hg
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hg
    exact thin hη hn (t q.1) q.2
  · have identity : (fun x => ∑ j, (t j).contract x) =
        ∑ j, ∑ m, (weight m / 2 ^ (t j).h) • Frozen.ofInt ℝ (piece (t j) m) := by
      funext x
      simp only [expansion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Frozen.ofInt_apply]
    rw [identity]
    refine S.sum_mem fun j _ => S.sum_mem fun m _ => S.smul_mem _ ?_
    apply Submodule.subset_span
    exact ⟨piece (t j) m, Finset.mem_image.mpr ⟨(j, m), Finset.mem_univ _, rfl⟩, rfl⟩

private lemma scaleRate {B : ℝ} {C n : ℕ} (hC : B + 1 < (C : ℝ)) (hn : 1 ≤ n) :
    2 * (1 / (2 : ℝ) ^ (C * n)) ≤ 2 ^ (-(B * n)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have gap := mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg n)
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
  calc
    _ = (2 : ℝ) ^ (1 + -((C : ℝ) * n)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [gap, hn'])

private lemma errors {q d l z ε : ℝ} (hq : 1 ≤ q) (hd : |d| ≤ 1) (he : 2 * (1 / q) ≤ ε)
    (hz : |1 / q * d - l - z| ≤ 1 / q ^ 2) :
    |z - -l| ≤ ε ∧ |d - q * z - q * l| ≤ ε := by
  have hpos : 0 < q := zero_lt_one.trans_le hq
  have hsmall : 1 / q ^ 2 ≤ 1 / q := one_div_le_one_div_of_le hpos (by nlinarith)
  have hd' : |1 / q * d| ≤ 1 / q := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
    exact mul_le_of_le_one_right (by positivity) hd
  constructor
  · rw [abs_le] at hd' hz ⊢
    constructor <;> linarith only [hz.1, hz.2, hd'.1, hd'.2, hsmall, he]
  · have scale : d - q * z - q * l = q * (1 / q * d - l - z) := by field_simp; ring
    rw [scale, abs_mul, abs_of_pos hpos]
    calc
      _ ≤ q * (1 / q ^ 2) := mul_le_mul_of_nonneg_left hz hpos.le
      _ = 1 / q := by field_simp
      _ ≤ ε := by linarith only [he, one_div_pos.mpr hpos]

-- Both near points are needed. The rational coefficient of the carry is exactly q.
private lemma twoPoints {ι : Type} {F : Finset (ι → ℤ)} {ε : ℝ}
    (q : ℤ) (D Z : ι → ℤ) (L : ι → ℝ)
    (hq : 1 ≤ (q : ℝ)) (hd : ∀ x, |(D x : ℝ)| ≤ 1) (he : 2 * (1 / (q : ℝ)) ≤ ε)
    (hL : L ∈ Submodule.span ℝ (Frozen.ofInt ℝ '' (F : Set (ι → ℤ))))
    (hz : ∀ x, |1 / (q : ℝ) * D x - L x - Z x| ≤ 1 / (q : ℝ) ^ 2) :
    Frozen.ofInt ℚ D ∈ Frozen.nearSpan ℚ ε F := by
  let S := Submodule.span ℝ (Frozen.ofInt ℝ '' (F : Set (ι → ℤ)))
  let U := Frozen.nearSpan ℚ ε F
  let Y := fun x => D x - q * Z x
  have both := fun x => errors hq (hd x) he (hz x)
  have nearZ : Frozen.Near ε F (Frozen.ofInt ℝ Z) :=
    ⟨-L, S.neg_mem hL, fun x => (both x).1⟩
  have nearY : Frozen.Near ε F (Frozen.ofInt ℝ Y) := by
    refine ⟨(q : ℝ) • L, S.smul_mem _ hL, fun x => ?_⟩
    simp only [Frozen.ofInt_apply, Y, Int.cast_sub, Int.cast_mul, Pi.smul_apply, smul_eq_mul]
    exact (both x).2
  have memZ : Frozen.ofInt ℚ Z ∈ U := Submodule.subset_span ⟨Z, nearZ, rfl⟩
  have memY : Frozen.ofInt ℚ Y ∈ U := Submodule.subset_span ⟨Y, nearY, rfl⟩
  have recover : Frozen.ofInt ℚ D = Frozen.ofInt ℚ Y + (q : ℚ) • Frozen.ofInt ℚ Z := by
    funext x
    simp only [Frozen.ofInt_apply, Y, Int.cast_sub, Int.cast_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel]
  rw [recover]
  exact U.add_mem memY (U.smul_mem _ memZ)

theorem frozenCore : Frozen.Statement := by
  intro seed
  by_contra h
  apply seed
  intro η hη B
  obtain ⟨C, hmax⟩ := exists_nat_gt (max (B + 1) 0)
  have hC := (le_max_left (B + 1) 0).trans_lt hmax
  have oftenFails : ∀ᶠ n : ℕ in Filter.atTop, ¬ ∀ J : ℕ, (J : ℝ) ≤ 2 ^ ((η / 2) * n) →
      ¬ Frozen.HasDyadicCycleApproximation n J (1 / 2 ^ (C * n)) (1 / 2 ^ (2 * C * n)) := by
    exact Filter.not_frequently.mp fun hf => h ⟨η / 2, C, half_pos hη, hf⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / η)
  refine (oftenFails.and ((Filter.eventually_ge_atTop 1).and (Filter.eventually_ge_atTop N))).mono ?_
  rintro n ⟨fail, hn, hnN⟩
  obtain ⟨J, hj⟩ := not_forall.mp fail
  obtain ⟨hJ, hA⟩ := Classical.not_imp.mp hj
  obtain ⟨t, Z, hz⟩ := not_not.mp hA
  have hbig : 8 ≤ (n : ℝ) * η :=
    (div_le_iff₀ hη).mp (hN.le.trans (Nat.cast_le.mpr hnN))
  obtain ⟨F, hF, ht, hL⟩ := dictionary hη hn hbig hJ t
  refine ⟨F, hF, ht, ?_⟩
  refine twoPoints ((2 : ℤ) ^ (C * n)) (Frozen.crossing (2 ^ n)) Z
    (fun x => ∑ j, (t j).contract x) ?_ ?_ ?_ hL ?_
  · push_cast
    exact one_le_pow₀ (by norm_num)
  · intro x
    unfold Frozen.crossing
    split <;> norm_num
  · push_cast
    exact scaleRate hC hn
  · intro x
    simp only [Int.cast_pow, Int.cast_ofNat, ← pow_mul]
    rw [show C * n * 2 = 2 * C * n by ring]
    exact hz x
