import TowerFrozen

theorem towerCore09 : Tower09.Statement := by
  intro g e he
  let n := g + 2
  have hn : 2 ≤ n := Nat.le_add_left 2 g
  have hpos : 0 < n := Nat.succ_pos _
  have he8 : (e + 4) ^ 4 ≤ n ^ 8 := by
    calc
      _ ≤ (n ^ 2) ^ 4 := Nat.pow_le_pow_left he 4
      _ = n ^ 8 := (pow_mul n 2 4).symm
  have hg8 : g ≤ n ^ 8 := by
    calc
      g ≤ n := Nat.le_add_right g 2
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 8 := Nat.pow_le_pow_right hpos (by decide)
  have hc : 13 ≤ n ^ 19 := by
    calc
      13 ≤ (2 : ℕ) ^ 4 := by decide
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
      _ ≤ n ^ 19 := Nat.pow_le_pow_right hpos (by decide)
  have hexp : 7 * (e + 4) ^ 4 + g * 6 ≤ n ^ 27 := by
    calc
      _ ≤ 7 * n ^ 8 + n ^ 8 * 6 :=
        Nat.add_le_add (Nat.mul_le_mul_left 7 he8) (Nat.mul_le_mul_right 6 hg8)
      _ = 13 * n ^ 8 := by ring
      _ ≤ n ^ 19 * n ^ 8 := Nat.mul_le_mul_right _ hc
      _ = n ^ 27 := (pow_add n 19 8).symm
  have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have seed : 2 ^ (7 * (e + 4) ^ 4) * (g + 1) ^ 6 ≤ (2 : ℕ) ^ (n ^ 27) := by
    calc
      _ ≤ 2 ^ (7 * (e + 4) ^ 4) * (2 ^ g) ^ 6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg 6)
      _ = 2 ^ (7 * (e + 4) ^ 4 + g * 6) := by rw [pow_add, pow_mul (2 : ℕ) g 6]
      _ ≤ 2 ^ (n ^ 27) := Nat.pow_le_pow_right (by decide) hexp
  let T := ClassGroupsAndFields.AbcStatement.tower
  have mono (h x y : ℕ) (hxy : x ≤ y) : T h x ≤ T h y := by
    induction h with
    | zero => exact hxy
    | succ h ih => exact Nat.pow_le_pow_right (show 0 < 2 by decide) ih
  have shift (h x : ℕ) : T h (2 ^ x) = T (h + 1) x := by
    induction h with
    | zero => rfl
    | succ h ih => exact congrArg (fun z : ℕ => (2 : ℕ) ^ z) ih
  exact (mono 5 _ _ seed).trans (le_of_eq (shift 5 (n ^ 27)))
