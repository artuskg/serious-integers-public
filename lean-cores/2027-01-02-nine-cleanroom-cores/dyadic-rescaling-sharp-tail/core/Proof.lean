import Frozen

-- Compare powers before taking any difference of natural exponents.
private lemma dyadicBudget (a k n : ℕ) (h : a + k ≤ n) :
    (2 : ℝ) ^ a / 2 ^ n ≤ 1 / 2 ^ k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

-- At the cutoff the term is still exact. The next height pays for the extra bit.
private lemma slotLoss (A w b h : ℕ) (v : ℝ) (hv : |v| ≤ 2 ^ (2 * w)) :
    |(2 : ℝ) ^ Frozen.scale A w * (v / 2 ^ h) - Frozen.part A w b h v| ≤
      1 / 2 ^ (b + (A * w + 1)) := by
  unfold Frozen.part
  split
  · rw [Frozen.expo, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
      div_mul_eq_mul_div, mul_div_assoc, sub_self, abs_zero]
    positivity
  · rename_i hd
    rw [sub_zero, ← mul_div_assoc, abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity))
      (by positivity)).trans ?_
    rw [← pow_add]
    apply dyadicBudget
    rw [Frozen.span, add_mul] at hd
    omega

theorem frozenCore : Frozen.Statement := by
  intro J d hd
  obtain ⟨hw, -, hj, hv, hfit⟩ := hd
  let S := (2 : ℝ) ^ Frozen.scale d.A d.w
  let f := fun j => d.v j / 2 ^ d.h j
  let g := fun j => Frozen.part d.A d.w d.b (d.h j) (d.v j)
  have tail : (∑ j, |S * f j - g j|) ≤ 1 / 2 ^ (d.A * d.w + 1) := by
    calc
      _ ≤ ∑ _ : Fin J, (1 : ℝ) / 2 ^ (d.b + (d.A * d.w + 1)) :=
        Finset.sum_le_sum fun j _ => slotLoss d.A d.w d.b (d.h j) (d.v j) (hv j)
      _ = (J : ℝ) * (1 / 2 ^ (d.b + (d.A * d.w + 1))) := by simp
      _ ≤ (2 : ℝ) ^ d.b * (1 / 2 ^ (d.b + (d.A * d.w + 1))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _ ≤ _ := by
        rw [mul_one_div]
        exact dyadicBudget _ _ _ le_rfl
  refine ⟨tail, ?_⟩
  let r := 1 / S * d.y - (∑ j, f j) - d.z
  have hS : 0 < S := by unfold S; positivity
  have scaled : |S * r| ≤ 1 / 2 ^ (d.A * d.w + 1) := by
    rw [abs_mul, abs_of_pos hS]
    refine (mul_le_mul_of_nonneg_left hfit hS.le).trans ?_
    rw [mul_one_div]
    apply dyadicBudget
    rw [Frozen.scale, mul_assoc, two_mul, add_mul, one_mul]
    omega
  have offset : (2 : ℝ) ^ (d.A * d.w) * ((2 ^ d.w * d.z : ℤ) : ℝ) = S * d.z := by
    push_cast
    rw [← mul_assoc, ← pow_add]
    simp [S, Frozen.scale, add_mul]
  have decomp : d.y - (∑ j, g j) - S * d.z = S * r + ∑ j, (S * f j - g j) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold r
    rw [mul_sub, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hS.ne', one_mul]
    ring
  change |d.y - (∑ j, g j) - _| ≤ _
  rw [offset, decomp]
  refine (abs_add_le _ _).trans ((add_le_add scaled
    ((Finset.abs_sum_le_sum_abs _ _).trans tail)).trans ?_)
  rw [pow_succ, ← div_div, add_halves, one_div]
