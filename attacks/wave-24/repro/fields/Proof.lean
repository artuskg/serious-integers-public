import Frozen

theorem frozenCore : Frozen.Statement := by
  intro X g a N n h
  obtain ⟨hX, ha, hN, h1, h2, htail⟩ := h
  dsimp only at hX ha hN h1 h2 htail
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hg : (1 : ℝ) ≤ g + 1 := le_add_of_nonneg_left (Nat.cast_nonneg g)
  have hgpos : (0 : ℝ) < g + 1 := zero_lt_one.trans_le hg

  -- Each tower step dominates its input, so it suffices to bound the seed.
  have tower_ge (k x : ℕ) : x ≤ ClassGroupsAndFields.AbcStatement.tower k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans Nat.lt_two_pow_self.le
  have hC : (2 : ℝ) ^ 19 * (g + 1 : ℝ) ≤
      (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
        3 g : ℝ) := by
    have hp := Nat.pow_le_pow_right (by decide : 2 > 0)
      (by decide : 19 ≤ 7 * (3 + 4) ^ 4)
    have hseed := Nat.mul_le_mul hp (Nat.le_self_pow (by decide : 6 ≠ 0) (g + 1))
    have hb := (Nat.cast_le (α := ℝ)).mpr (hseed.trans (tower_ge 5 _))
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hb
    exact hb
  generalize (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
    3 g : ℝ) = C at hC ⊢
  have hlarge : (2 : ℝ) ^ 19 ≤ C :=
    (le_mul_of_one_le_right (by positivity) hg).trans hC
  have hC0 : 0 ≤ C := le_trans (by positivity) hlarge
  have htotal : (N : ℝ) ≤ C * X ^ (1 + 1 / (g + 1 : ℝ)) := by
    exact hN.trans (mul_le_mul hlarge
      (Real.self_le_rpow_of_one_le hX (le_add_of_nonneg_right (by positivity))) hx.le hC0)
  refine ⟨htotal, ?_⟩
  obtain rfl | rfl | h3 : a = 1 ∨ a = 2 ∨ 3 ≤ a := by omega
  · rw [h1, Nat.cast_one, div_one]
    exact htotal
  · -- Absorb the logarithm into the extra power of X.
    have hlog : 1 + Real.log (Real.sqrt X) ≤ (g + 1 : ℝ) * X ^ (1 / (g + 1 : ℝ)) := by
      rw [Real.log_sqrt hx.le, Real.rpow_def_of_pos hx, mul_one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hgpos.le)
      rw [mul_add, mul_div_cancel₀ _ hgpos.ne', mul_one]
      linarith only [Real.log_nonneg hX, hg]
    have hcoef : 3 * (g + 1 : ℝ) ≤ C :=
      (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 2 ^ 19) hgpos.le).trans hC
    rw [Nat.cast_ofNat, Real.rpow_add hx, ← Real.sqrt_eq_rpow]
    refine h2.trans ?_
    calc
      _ ≤ 3 * Real.sqrt X * ((g + 1 : ℝ) * X ^ (1 / (g + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3 * (g + 1 : ℝ) * (Real.sqrt X * X ^ (1 / (g + 1 : ℝ))) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  · rw [htail a h3, Nat.cast_zero]
    exact mul_nonneg hC0 (Real.rpow_nonneg hx.le _)
