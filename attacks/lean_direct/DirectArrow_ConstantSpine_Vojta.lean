import EffectiveFaltingsCosets
import VojtaConjecture
import AbcInequalityRelative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

open scoped BigOperators
open Function

namespace ConstantSpineVojtaHelpers

abbrev T : ℕ → ℕ → ℕ := VojtaConjecture.AbcStatement.tower

theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  le_of_lt Nat.lt_two_pow_self

theorem nat_lt_two_pow (n : ℕ) (_hn : 1 ≤ n) : n < 2 ^ n :=
  Nat.lt_two_pow_self

theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem two_pow_strict {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) h

theorem pow_mono_exp {n a b : ℕ} (hn : 1 ≤ n) (hab : a ≤ b) : n ^ a ≤ n ^ b :=
  Nat.pow_le_pow_right hn hab

theorem one_le_pow_of_one_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : 1 ≤ n ^ r :=
  Nat.one_le_pow r n hn

theorem pow_self_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : a ^ a ≤ b ^ b :=
  (Nat.pow_le_pow_left hab a).trans (Nat.pow_le_pow_right (ha.trans hab) hab)

theorem mul_le_two_pow {a b A B : ℕ}
    (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ B) : a * b ≤ 2 ^ (A + B) := by
  calc
    a * b ≤ 2 ^ A * 2 ^ B := Nat.mul_le_mul ha hb
    _ = 2 ^ (A + B) := (pow_add 2 A B).symm

theorem add_le_two_pow {a b A B : ℕ}
    (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ B) : a + b ≤ 2 ^ (A + B + 1) := by
  calc
    a + b ≤ 2 ^ A + 2 ^ B := Nat.add_le_add ha hb
    _ ≤ 2 ^ (A + B) + 2 ^ (A + B) :=
      Nat.add_le_add (two_pow_mono (Nat.le_add_right A B)) (two_pow_mono (Nat.le_add_left B A))
    _ = 2 ^ (A + B + 1) := by
      rw [pow_succ]
      ring

theorem pow_le_two_pow {a A r : ℕ} (ha : a ≤ 2 ^ A) :
    a ^ r ≤ 2 ^ (A * r) := by
  calc
    a ^ r ≤ (2 ^ A) ^ r := Nat.pow_le_pow_left ha r
    _ = 2 ^ (A * r) := (pow_mul 2 A r).symm

theorem tower_mono (h : ℕ) : Monotone (T h) := by
  induction h with
  | zero =>
      intro a b hab
      exact hab
  | succ h ih =>
      intro a b hab
      exact two_pow_mono (ih hab)

theorem tower_strict (h : ℕ) : StrictMono (T h) := by
  induction h with
  | zero =>
      intro a b hab
      exact hab
  | succ h ih =>
      intro a b hab
      exact two_pow_strict (ih hab)

theorem tower_two_succ (x : ℕ) : T 2 (x + 1) = (T 2 x) ^ 2 := by
  change 2 ^ (2 ^ (x + 1)) = (2 ^ (2 ^ x)) ^ 2
  rw [pow_succ, ← pow_mul]

theorem diagonal_comparison_lower (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n <
      EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal n := by
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant
  dsimp only
  generalize hb_eq : n ^ 2 = b
  have hb : 1 ≤ b := by
    rw [← hb_eq]
    exact one_le_pow_of_one_le hn 2
  have hbn : n ≤ b := by
    rw [← hb_eq]
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := (pow_two n).symm
  generalize hE_eq : 100 * (b + 1) * n * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1) = E
  generalize hAb_eq : 4 * n * (5 + (b + 2) * E + 2 * b) = Ab
  generalize hH_eq : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * b) = H
  generalize hY_eq : 7 * n * H * b * E ^ 3 * Ab ^ 2 = Y
  have hpbase : 2 ^ b ≤ (2 * b) ^ b :=
    Nat.pow_le_pow_left (by omega : 2 ≤ 2 * b) b
  have hcoefInner : 1 ≤ 10 ^ 4 * b ^ 2 * n :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 10 ^ 4) (one_le_pow_of_one_le hb 2)) hn
  have hinner : (2 * b) ^ b ≤ 10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1 := by
    calc
      (2 * b) ^ b = 1 * (2 * b) ^ b := (Nat.one_mul _).symm
      _ ≤ (10 ^ 4 * b ^ 2 * n) * (2 * b) ^ b := Nat.mul_le_mul_right _ hcoefInner
      _ = 10 ^ 4 * b ^ 2 * (2 * b) ^ b * n := by ring
      _ ≤ 10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1 := Nat.le_succ _
  have houter : 1 ≤ 100 * (b + 1) * n :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 100) (Nat.succ_pos b)) hn
  have hpE : (2 * b) ^ b ≤ E := by
    rw [← hE_eq]
    calc
      (2 * b) ^ b ≤ 10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1 := hinner
      _ = 1 * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1) := (Nat.one_mul _).symm
      _ ≤ (100 * (b + 1) * n) * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1) :=
        Nat.mul_le_mul_right _ houter
  have h2b1 : 1 ≤ (2 * b) ^ b := one_le_pow_of_one_le (by omega : 1 ≤ 2 * b) b
  have hE : 1 ≤ E := h2b1.trans hpE
  have hAb : 1 ≤ Ab := by
    rw [← hAb_eq]
    exact Nat.mul_pos (by omega : 0 < 4 * n) (by omega : 0 < 5 + (b + 2) * E + 2 * b)
  have hH : 1 ≤ H := by
    rw [← hH_eq]
    apply one_le_pow_of_one_le
    exact Nat.mul_pos (one_le_pow_of_one_le (by decide : 1 ≤ 3) _) (one_le_pow_of_one_le hE _)
  have hY : 1 ≤ Y := by
    rw [← hY_eq]
    have h1 : 1 ≤ 7 * n * H * b :=
      Nat.mul_pos (Nat.mul_pos (by omega : 0 < 7 * n) hH) hb
    exact Nat.mul_pos (Nat.mul_pos h1 (one_le_pow_of_one_le hE 3)) (one_le_pow_of_one_le hAb 2)
  have hEpow : E ≤ E ^ 3 := by
    simpa only [pow_one] using pow_mono_exp hE (by decide : 1 ≤ 3)
  have hfactor : 1 ≤ 100 * b * n * Ab * Y ^ (2 * b) := by
    have h1 : 1 ≤ 100 * b * n * Ab :=
      Nat.mul_pos (Nat.mul_pos (by omega : 0 < 100 * b) hn) hAb
    exact Nat.mul_pos h1 (one_le_pow_of_one_le hY (2 * b))
  have hED : E ≤ 100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) := by
    calc
      E ≤ E ^ 3 := hEpow
      _ = 1 * E ^ 3 := (Nat.one_mul _).symm
      _ ≤ (100 * b * n * Ab * Y ^ (2 * b)) * E ^ 3 := Nat.mul_le_mul_right _ hfactor
      _ = 100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) := by ring
  calc
    2 ^ n ≤ 2 ^ b := two_pow_mono hbn
    _ ≤ (2 * b) ^ b := hpbase
    _ ≤ E := hpE
    _ ≤ 100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) := hED
    _ < 100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100 := by omega

theorem diagonal_comparison_upper (n : ℕ) (hn : 20 ≤ n) :
    EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal n ≤
      2 ^ (n ^ 22) := by
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn6 : 6 ≤ n := by omega
  have hn8 : 8 ≤ n := by omega
  have up {a b : ℕ} (hab : a ≤ b) : 2 ^ (n ^ a) ≤ 2 ^ (n ^ b) :=
    two_pow_mono (pow_mono_exp hn1 hab)
  have two_add_one_pow (k : ℕ) : n ^ k + n ^ k + 1 ≤ n ^ (k + 1) := by
    have hk1 : 1 ≤ n ^ k := one_le_pow_of_one_le hn1 k
    calc
      n ^ k + n ^ k + 1 ≤ 3 * n ^ k := by omega
      _ ≤ n * n ^ k := Nat.mul_le_mul_right (n ^ k) hn3
      _ = n ^ (k + 1) := by rw [pow_succ]; ring
  generalize hb_eq : n ^ 2 = b
  generalize hE_eq : 100 * (b + 1) * n * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1) = E
  generalize hAb_eq : 4 * n * (5 + (b + 2) * E + 2 * b) = Ab
  generalize hH_eq : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * b) = H
  generalize hY_eq : 7 * n * H * b * E ^ 3 * Ab ^ 2 = Y
  have hbase : n ≤ 2 ^ (n ^ 2) := by
    calc
      n ≤ 2 ^ n := nat_le_two_pow n
      _ ≤ 2 ^ (n ^ 2) := by
        apply two_pow_mono
        simpa only [pow_one] using pow_mono_exp hn1 (by decide : 1 ≤ 2)
  have hbpow : b ≤ 2 ^ (n ^ 2) := by
    rw [← hb_eq]
    exact nat_le_two_pow (n ^ 2)
  have hn2_ge_400 : 400 ≤ n ^ 2 := by
    calc
      400 = 20 ^ 2 := by decide
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have hsmall (c : ℕ) (hc : c ≤ 2 ^ 14) : c ≤ 2 ^ (n ^ 2) :=
    hc.trans (two_pow_mono (by omega : 14 ≤ n ^ 2))
  have h1 : 1 ≤ 2 ^ (n ^ 2) := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ (n ^ 2) := hsmall 2 (by decide)
  have h4 : 4 ≤ 2 ^ (n ^ 2) := hsmall 4 (by decide)
  have h5 : 5 ≤ 2 ^ (n ^ 2) := hsmall 5 (by decide)
  have h7 : 7 ≤ 2 ^ (n ^ 2) := hsmall 7 (by decide)
  have h100 : 100 ≤ 2 ^ (n ^ 2) := hsmall 100 (by decide)
  have h10000 : 10 ^ 4 ≤ 2 ^ (n ^ 2) := hsmall (10 ^ 4) (by decide)
  have h_b_add_one : b + 1 ≤ 2 ^ (n ^ 3) :=
    (add_le_two_pow hbpow h1).trans (two_pow_mono (two_add_one_pow 2))
  have h_two_b : 2 * b ≤ 2 ^ (n ^ 3) := by
    refine (mul_le_two_pow h2 hbpow).trans (two_pow_mono ?_)
    calc
      n ^ 2 + n ^ 2 = 2 * n ^ 2 := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn2
      _ = n ^ 3 := by ring
  have h_two_b_pow : (2 * b) ^ b ≤ 2 ^ (n ^ 5) := by
    refine (pow_le_two_pow h_two_b (r := b)).trans (two_pow_mono ?_)
    rw [← hb_eq]
    exact le_of_eq (by ring : n ^ 3 * n ^ 2 = n ^ 5)
  have h_b_sq : b ^ 2 ≤ 2 ^ (n ^ 5) := by
    refine (pow_le_two_pow hbpow (r := 2)).trans (two_pow_mono ?_)
    calc
      n ^ 2 * 2 ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hn2
      _ = n ^ 3 := by ring
      _ ≤ n ^ 5 := pow_mono_exp hn1 (by decide)
  have h10000_5 : 10 ^ 4 ≤ 2 ^ (n ^ 5) := h10000.trans (up (by decide))
  have hn_5 : n ≤ 2 ^ (n ^ 5) := hbase.trans (up (by decide))
  have hprodInner : 10 ^ 4 * b ^ 2 * (2 * b) ^ b * n ≤ 2 ^ (n ^ 6) := by
    have h12 := mul_le_two_pow h10000_5 h_b_sq
    have h123 := mul_le_two_pow h12 h_two_b_pow
    have h1234 := mul_le_two_pow h123 hn_5
    refine h1234.trans (two_pow_mono ?_)
    calc
      (n ^ 5 + n ^ 5 + n ^ 5) + n ^ 5 = 4 * n ^ 5 := by ring
      _ ≤ n * n ^ 5 := Nat.mul_le_mul_right (n ^ 5) hn4
      _ = n ^ 6 := by ring
  have hinner : 10 ^ 4 * b ^ 2 * (2 * b) ^ b * n + 1 ≤ 2 ^ (n ^ 7) := by
    have h1_0 : 1 ≤ 2 ^ 0 := by decide
    refine (add_le_two_pow hprodInner h1_0).trans (two_pow_mono ?_)
    have hp6 : 1 ≤ n ^ 6 := one_le_pow_of_one_le hn1 6
    calc
      n ^ 6 + 0 + 1 ≤ 2 * n ^ 6 := by omega
      _ ≤ n * n ^ 6 := Nat.mul_le_mul_right (n ^ 6) hn2
      _ = n ^ 7 := by ring
  have h100_7 : 100 ≤ 2 ^ (n ^ 7) := h100.trans (up (by decide))
  have h_b_add_one_7 : b + 1 ≤ 2 ^ (n ^ 7) := h_b_add_one.trans (up (by decide))
  have hn_7 : n ≤ 2 ^ (n ^ 7) := hbase.trans (up (by decide))
  have hE : E ≤ 2 ^ (n ^ 8) := by
    rw [← hE_eq]
    have h12 := mul_le_two_pow h100_7 h_b_add_one_7
    have h123 := mul_le_two_pow h12 hn_7
    have h1234 := mul_le_two_pow h123 hinner
    refine h1234.trans (two_pow_mono ?_)
    calc
      (n ^ 7 + n ^ 7 + n ^ 7) + n ^ 7 = 4 * n ^ 7 := by ring
      _ ≤ n * n ^ 7 := Nat.mul_le_mul_right (n ^ 7) hn4
      _ = n ^ 8 := by ring
  have h_b_add_two : b + 2 ≤ 2 ^ (n ^ 8) :=
    ((add_le_two_pow hbpow h2).trans (two_pow_mono (two_add_one_pow 2))).trans (up (by decide))
  have h_two_b_8 : 2 * b ≤ 2 ^ (n ^ 8) := h_two_b.trans (up (by decide))
  have h5_8 : 5 ≤ 2 ^ (n ^ 8) := h5.trans (up (by decide))
  have htermBE : (b + 2) * E ≤ 2 ^ (n ^ 9) := by
    refine (mul_le_two_pow h_b_add_two hE).trans (two_pow_mono ?_)
    calc
      n ^ 8 + n ^ 8 = 2 * n ^ 8 := by ring
      _ ≤ n * n ^ 8 := Nat.mul_le_mul_right (n ^ 8) hn2
      _ = n ^ 9 := by ring
  have hbracketAb : 5 + (b + 2) * E + 2 * b ≤ 2 ^ (n ^ 11) := by
    have h5_9 : 5 ≤ 2 ^ (n ^ 9) := h5_8.trans (up (by decide))
    have htb10 : 2 * b ≤ 2 ^ (n ^ 10) := h_two_b_8.trans (up (by decide))
    have hsum1' : 5 + (b + 2) * E ≤ 2 ^ (n ^ 10) :=
      (add_le_two_pow h5_9 htermBE).trans (two_pow_mono (two_add_one_pow 9))
    exact (add_le_two_pow hsum1' htb10).trans (two_pow_mono (two_add_one_pow 10))
  have h4_11 : 4 ≤ 2 ^ (n ^ 11) := h4.trans (up (by decide))
  have hn_11 : n ≤ 2 ^ (n ^ 11) := hbase.trans (up (by decide))
  have hAb : Ab ≤ 2 ^ (n ^ 12) := by
    rw [← hAb_eq]
    have h12 := mul_le_two_pow h4_11 hn_11
    have h123 := mul_le_two_pow h12 hbracketAb
    refine h123.trans (two_pow_mono ?_)
    calc
      n ^ 11 + n ^ 11 + n ^ 11 = 3 * n ^ 11 := by ring
      _ ≤ n * n ^ 11 := Nat.mul_le_mul_right (n ^ 11) hn3
      _ = n ^ 12 := by ring
  have hthreepow : 3 ^ (25 + b) ≤ 2 ^ (n ^ 4) := by
    have h3base : 3 ≤ 2 ^ 2 := by decide
    refine (pow_le_two_pow h3base (r := 25 + b)).trans (two_pow_mono ?_)
    rw [← hb_eq]
    calc
      2 * (25 + n ^ 2) ≤ 2 * (n ^ 2 + n ^ 2) := by omega
      _ = 4 * n ^ 2 := by ring
      _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) (by omega : 4 ≤ n ^ 2)
      _ = n ^ 4 := by ring
  have hEpowB : E ^ (b + 2) ≤ 2 ^ (n ^ 11) := by
    refine (pow_le_two_pow hE (r := b + 2)).trans (two_pow_mono ?_)
    have hb2 : b + 2 ≤ n ^ 3 := by
      rw [← hb_eq]
      calc
        n ^ 2 + 2 ≤ n ^ 2 + n ^ 2 := by omega
        _ = 2 * n ^ 2 := by ring
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn2
        _ = n ^ 3 := by ring
    calc
      n ^ 8 * (b + 2) ≤ n ^ 8 * n ^ 3 := Nat.mul_le_mul_left (n ^ 8) hb2
      _ = n ^ 11 := by ring
  have hinsideH : 3 ^ (25 + b) * E ^ (b + 2) ≤ 2 ^ (n ^ 12) := by
    have h3_11 : 3 ^ (25 + b) ≤ 2 ^ (n ^ 11) := hthreepow.trans (up (by decide))
    refine (mul_le_two_pow h3_11 hEpowB).trans (two_pow_mono ?_)
    calc
      n ^ 11 + n ^ 11 = 2 * n ^ 11 := by ring
      _ ≤ n * n ^ 11 := Nat.mul_le_mul_right (n ^ 11) hn2
      _ = n ^ 12 := by ring
  have hexpH : 8 * b ≤ n ^ 3 := by
    rw [← hb_eq]
    calc
      8 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn8
      _ = n ^ 3 := by ring
  have hH : H ≤ 2 ^ (n ^ 15) := by
    rw [← hH_eq]
    refine (pow_le_two_pow hinsideH (r := 8 * b)).trans (two_pow_mono ?_)
    calc
      n ^ 12 * (8 * b) ≤ n ^ 12 * n ^ 3 := Nat.mul_le_mul_left (n ^ 12) hexpH
      _ = n ^ 15 := by ring
  have hE3 : E ^ 3 ≤ 2 ^ (n ^ 15) := by
    refine (pow_le_two_pow hE (r := 3)).trans (two_pow_mono ?_)
    calc
      n ^ 8 * 3 ≤ n ^ 8 * n := Nat.mul_le_mul_left (n ^ 8) hn3
      _ = n ^ 9 := by ring
      _ ≤ n ^ 15 := pow_mono_exp hn1 (by decide)
  have hAb2 : Ab ^ 2 ≤ 2 ^ (n ^ 15) := by
    refine (pow_le_two_pow hAb (r := 2)).trans (two_pow_mono ?_)
    calc
      n ^ 12 * 2 ≤ n ^ 12 * n := Nat.mul_le_mul_left (n ^ 12) hn2
      _ = n ^ 13 := by ring
      _ ≤ n ^ 15 := pow_mono_exp hn1 (by decide)
  have h7_15 : 7 ≤ 2 ^ (n ^ 15) := h7.trans (up (by decide))
  have hn_15 : n ≤ 2 ^ (n ^ 15) := hbase.trans (up (by decide))
  have hb_15 : b ≤ 2 ^ (n ^ 15) := hbpow.trans (up (by decide))
  have hY : Y ≤ 2 ^ (n ^ 16) := by
    rw [← hY_eq]
    have h12 := mul_le_two_pow h7_15 hn_15
    have h123 := mul_le_two_pow h12 hH
    have h1234 := mul_le_two_pow h123 hb_15
    have h12345 := mul_le_two_pow h1234 hE3
    have h123456 := mul_le_two_pow h12345 hAb2
    refine h123456.trans (two_pow_mono ?_)
    calc
      ((((n ^ 15 + n ^ 15) + n ^ 15) + n ^ 15) + n ^ 15) + n ^ 15 = 6 * n ^ 15 := by ring
      _ ≤ n * n ^ 15 := Nat.mul_le_mul_right (n ^ 15) hn6
      _ = n ^ 16 := by ring
  have hYpow : Y ^ (2 * b) ≤ 2 ^ (n ^ 20) := by
    refine (pow_le_two_pow hY (r := 2 * b)).trans (two_pow_mono ?_)
    rw [← hb_eq]
    calc
      n ^ 16 * (2 * n ^ 2) = 2 * n ^ 18 := by ring
      _ ≤ n * n ^ 18 := Nat.mul_le_mul_right (n ^ 18) hn2
      _ = n ^ 19 := by ring
      _ ≤ n ^ 20 := pow_mono_exp hn1 (by decide)
  have h100_20 : 100 ≤ 2 ^ (n ^ 20) := h100.trans (up (by decide))
  have hb_20 : b ≤ 2 ^ (n ^ 20) := hbpow.trans (up (by decide))
  have hn_20 : n ≤ 2 ^ (n ^ 20) := hbase.trans (up (by decide))
  have hE3_20 : E ^ 3 ≤ 2 ^ (n ^ 20) := hE3.trans (up (by decide))
  have hAb_20 : Ab ≤ 2 ^ (n ^ 20) := hAb.trans (up (by decide))
  have hmainD : 100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) ≤ 2 ^ (n ^ 21) := by
    have h12 := mul_le_two_pow h100_20 hb_20
    have h123 := mul_le_two_pow h12 hn_20
    have h1234 := mul_le_two_pow h123 hE3_20
    have h12345 := mul_le_two_pow h1234 hAb_20
    have h123456 := mul_le_two_pow h12345 hYpow
    refine h123456.trans (two_pow_mono ?_)
    calc
      ((((n ^ 20 + n ^ 20) + n ^ 20) + n ^ 20) + n ^ 20) + n ^ 20 = 6 * n ^ 20 := by ring
      _ ≤ n * n ^ 20 := Nat.mul_le_mul_right (n ^ 20) hn6
      _ = n ^ 21 := by ring
  have h100_21 : 100 ≤ 2 ^ (n ^ 21) := h100.trans (up (by decide))
  have h22 : n ^ 21 + n ^ 21 + 1 ≤ n ^ 22 := two_add_one_pow 21
  exact (add_le_two_pow hmainD h100_21).trans (two_pow_mono h22)

theorem constantH_zero (F : ℕ → ℕ) :
    EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH F 0 = 0 := by
  simp [EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH]

theorem ten_mul_le_tower_three (m : ℕ) : 10 * m ≤ T 3 (m + 4) := by
  calc
    10 * m ≤ 16 * 2 ^ m := by
      have hm := nat_le_two_pow m
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    _ = 2 ^ (m + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide]
      ring
    _ ≤ T 3 (m + 4) := by
      change 2 ^ (m + 4) ≤ 2 ^ (2 ^ (2 ^ (m + 4)))
      apply two_pow_mono
      exact (nat_le_two_pow (m + 4)).trans (two_pow_mono (nat_le_two_pow (m + 4)))

theorem auxiliary_ge_two (x : ℕ) :
    2 ≤ EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant x := by
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant
  calc
    2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ (2 ^ (100000 * x + 100000)) := two_pow_mono Nat.one_le_two_pow

theorem auxiliary_eq_tower_two (x : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant x =
      T 2 (100000 * x + 100000) := rfl

theorem pow_ten_lt_tower_two_add_four (q : ℕ) :
    (T 2 q) ^ 10 < T 2 (q + 4) := by
  change (2 ^ (2 ^ q)) ^ 10 < 2 ^ (2 ^ (q + 4))
  rw [← pow_mul]
  apply two_pow_strict
  rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide]
  have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  omega

theorem constantZero_eq_expanded (k : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero k =
      (10000 * k ^ 8 *
        ((EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant
            (2 * T 3 (1000 * k ^ 8 + 4) *
              EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal
                (20 * (T 3 (1000 * k ^ 8 + 4)) ^ 4)) + 1) *
          T 3 (1000 * k ^ 8 + 4) + 1)) ^ 2 := by
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM
  have h10 : (10 : ℕ) ^ 4 = 10000 := by decide
  have hs : EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC (1000 * k ^ 8) =
      T 3 (1000 * k ^ 8 + 4) := rfl
  rw [h10, hs]

theorem fixed_exponent_lt : 24 ^ 160 * 4 < 2 ^ (2 * 10 ^ 15) := by
  have h24 : 24 < 2 ^ 5 := by decide
  have hpow : 24 ^ 160 < (2 ^ 5) ^ 160 := Nat.pow_lt_pow_left h24 (by decide)
  have hmul : 24 ^ 160 * 4 < (2 ^ 5) ^ 160 * 4 :=
    Nat.mul_lt_mul_of_pos_right hpow (by decide)
  have heq : (2 ^ 5) ^ 160 * 4 = 2 ^ 802 := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
  rw [heq] at hmul
  exact lt_trans hmul (two_pow_strict (by decide : 802 < 2 * 10 ^ 15))

-- Ackermann growth and iteration infrastructure.

theorem lt_ack : ∀ m n : ℕ, n < ack m n := by
  intro m
  induction m with
  | zero =>
      intro n
      rw [ack_zero]
      exact Nat.lt_succ_self n
  | succ m hm =>
      intro n
      induction n with
      | zero =>
          rw [ack_succ_zero]
          have h := hm 1
          omega
      | succ n hn =>
          rw [ack_succ_succ]
          have h₁ : n + 1 ≤ ack (m + 1) n := by omega
          have h₂ := hm (ack (m + 1) n)
          omega

theorem ack_step_lt (m n : ℕ) : ack m n < ack m (n + 1) := by
  cases m with
  | zero =>
      rw [ack_zero, ack_zero]
      omega
  | succ m =>
      rw [ack_succ_succ]
      exact lt_ack m (ack (m + 1) n)

theorem ack_col_mono (m : ℕ) : Monotone (ack m) := by
  intro a b hab
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact le_rfl
  | succ b ih =>
      by_cases h : a ≤ b
      · exact (ih h).trans (Nat.le_of_lt (ack_step_lt m b))
      · have : a = b + 1 := by omega
        subst a
        exact le_rfl

theorem ack_le_next_row (m n : ℕ) : ack m n ≤ ack (m + 1) n := by
  induction n with
  | zero =>
      rw [ack_succ_zero]
      exact ack_col_mono m (by omega)
  | succ n _ih =>
      rw [ack_succ_succ]
      apply ack_col_mono m
      have h := lt_ack (m + 1) n
      omega

theorem ack_row_mono {a b : ℕ} (hab : a ≤ b) (n : ℕ) : ack a n ≤ ack b n := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact le_rfl
  | succ b ih =>
      by_cases h : a ≤ b
      · exact (ih h).trans (ack_le_next_row b n)
      · have : a = b + 1 := by omega
        subst a
        exact le_rfl

theorem iterate_mono {f : ℕ → ℕ} (hf : Monotone f) (r : ℕ) :
    Monotone (f^[r]) := by
  induction r with
  | zero =>
      intro a b hab
      exact hab
  | succ r ih =>
      intro a b hab
      simp only [Function.iterate_succ_apply]
      exact ih (hf hab)

theorem iterate_inflationary {f : ℕ → ℕ}
    (hf : ∀ x, x ≤ f x) (r x : ℕ) : x ≤ f^[r] x := by
  induction r generalizing x with
  | zero => exact le_rfl
  | succ r ih =>
      simp only [Function.iterate_succ_apply]
      exact (hf x).trans (ih (f x))

theorem ack_iter_start (m n r : ℕ) :
    (ack m)^[r] (ack (m + 1) n) = ack (m + 1) (n + r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
      simp only [Function.iterate_succ_apply]
      rw [← ack_succ_succ m n, ih]
      exact congrArg (ack (m + 1)) (by omega)

theorem ack_iter_le (m r n : ℕ) :
    (ack m)^[r] n ≤ ack (m + 1) (n + r) := by
  calc
    (ack m)^[r] n ≤ (ack m)^[r] (ack (m + 1) n) :=
      iterate_mono (ack_col_mono m) r (Nat.le_of_lt (lt_ack (m + 1) n))
    _ = ack (m + 1) (n + r) := ack_iter_start m n r

theorem ack_one_eq (n : ℕ) : ack 1 n = n + 2 := by
  induction n with
  | zero => rw [ack_succ_zero, ack_zero]
  | succ n ih => rw [ack_succ_succ, ack_zero, ih]

theorem ack_two_eq (n : ℕ) : ack 2 n = 2 * n + 3 := by
  induction n with
  | zero =>
      rw [ack_succ_zero, ack_one_eq]
  | succ n ih =>
      rw [ack_succ_succ, ack_one_eq, ih]
      omega

theorem double_le_two_pow (n : ℕ) (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  revert hn
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      by_cases h : 2 ≤ n
      · have hi := ih h
        rw [pow_succ]
        omega
      · have : n = 1 := by omega
        subst n
        decide

theorem add_three_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n + 3 ≤ 2 ^ n := by
  revert hn
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      by_cases h : 4 ≤ n
      · have hi := ih h
        rw [pow_succ]
        omega
      · have : n = 3 := by omega
        subst n
        decide

theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  revert hn
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      by_cases h : 4 ≤ n
      · have hi := ih h
        calc
          (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hi
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
      · have : n = 3 := by omega
        subst n
        decide

theorem tower_add (a b x : ℕ) : T (a + b) x = T a (T b x) := by
  induction a with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      rw [Nat.succ_add]
      change 2 ^ T (a + b) x = 2 ^ T a (T b x)
      rw [ih]

theorem tower_four_lower (h : ℕ) : h + 4 ≤ T h 4 := by
  induction h with
  | zero =>
      change 4 ≤ 4
      exact le_rfl
  | succ h ih =>
      change h + 1 + 4 ≤ 2 ^ T h 4
      have hpos : 1 ≤ T h 4 := by omega
      have hg := nat_lt_two_pow (T h 4) hpos
      omega

theorem tower_four_step (h : ℕ) : T h 4 < T (h + 1) 4 := by
  change T h 4 < 2 ^ T h 4
  exact nat_lt_two_pow (T h 4) (by
    have := tower_four_lower h
    omega)

theorem tower_four_height_mono {a b : ℕ} (hab : a ≤ b) : T a 4 ≤ T b 4 := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact le_rfl
  | succ b ih =>
      by_cases h : a ≤ b
      · exact (ih h).trans (Nat.le_of_lt (tower_four_step b))
      · have : a = b + 1 := by omega
        subst a
        exact le_rfl

theorem tower_one_le (h x : ℕ) (hx : 1 ≤ x) : 1 ≤ T h x := by
  cases h with
  | zero => exact hx
  | succ h =>
      change 1 ≤ 2 ^ T h x
      exact Nat.one_le_two_pow

theorem tower_height_mono {x a b : ℕ} (hx : 1 ≤ x) (hab : a ≤ b) :
    T a x ≤ T b x := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact le_rfl
  | succ b ih =>
      by_cases h : a ≤ b
      · have hprev := ih h
        have hpos : 1 ≤ T b x := tower_one_le b x hx
        have hstep : T b x ≤ T (b + 1) x :=
          Nat.le_of_lt (nat_lt_two_pow (T b x) hpos)
        exact hprev.trans hstep
      · have : a = b + 1 := by omega
        subst a
        exact le_rfl

theorem tower_two_input_le_four_height (y : ℕ) (hy : 1 ≤ y) :
    T 2 y ≤ T (y + 1) 4 := by
  cases y with
  | zero => omega
  | succ r =>
      have hyr : r + 1 ≤ T r 4 := by
        have h := tower_four_lower r
        omega
      calc
        T 2 (r + 1) ≤ T 2 (T r 4) := tower_mono 2 hyr
        _ = T (2 + r) 4 := (tower_add 2 r 4).symm
        _ = T (r + 1 + 1) 4 := by rw [show 2 + r = r + 1 + 1 by omega]

theorem ack_three_shifted (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  induction n with
  | zero =>
      rw [ack_succ_zero 2, ack_two_eq]
      decide
  | succ n ih =>
      rw [ack_succ_succ 2 n, ack_two_eq, show (2 : ℕ) + 1 = 3 from rfl, pow_succ]
      omega

theorem ack_four_tower (n : ℕ) : ack 4 n + 3 = T (n + 1) 4 := by
  induction n with
  | zero =>
      rw [ack_succ_zero]
      exact ack_three_shifted 1
  | succ n ih =>
      rw [ack_succ_succ, ack_three_shifted]
      change 2 ^ (ack 4 n + 3) = 2 ^ T (n + 1) 4
      rw [ih]

theorem primitive_bound (t : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant t ≤
      2 ^ (4 + 3 * (t + 1)) := by
  unfold EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant
  have h16 : 16 ≤ 2 ^ 4 := by decide
  have ht := pow_le_two_pow (nat_le_two_pow (t + 1)) (r := 3)
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using mul_le_two_pow h16 ht

theorem norm_bound (t : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.normFormConstant t ≤
      2 ^ (4 + 5 * (t + 2)) := by
  unfold EffectiveFaltingsCosets.Arithmetic.normFormConstant
  have h16 : 16 ≤ 2 ^ 4 := by decide
  have ht := pow_le_two_pow (nat_le_two_pow (t + 2)) (r := 5)
  have h := mul_le_two_pow h16 ht
  simpa [Nat.mul_comm] using h

theorem crel_bound (t : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.cRel t t ≤
      2 ^ (7 + 7 * (t + 2)) := by
  unfold EffectiveFaltingsCosets.Arithmetic.cRel
  have h128 : 128 ≤ 2 ^ 7 := by decide
  have h2 := pow_le_two_pow (nat_le_two_pow (t + 2)) (r := 2)
  have h5 := pow_le_two_pow (nat_le_two_pow (t + 2)) (r := 5)
  have h12 := mul_le_two_pow h128 h2
  have h123 := mul_le_two_pow h12 h5
  exact h123.trans (two_pow_mono (by omega))

theorem blockSize_bound (t : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.blockSize t ≤ 2 ^ (100 * t + 1000) := by
  unfold EffectiveFaltingsCosets.Arithmetic.blockSize
  have hC := crel_bound t
  have hN := norm_bound t
  have hP := primitive_bound t
  have hCN := add_le_two_pow hC hN
  have hsum := add_le_two_pow hCN hP
  have hsum' :
      EffectiveFaltingsCosets.Arithmetic.cRel t t +
        EffectiveFaltingsCosets.Arithmetic.normFormConstant t +
        EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant t ≤
      2 ^ (20 * t + 100) :=
    hsum.trans (two_pow_mono (by omega))
  have h32 : 32 ≤ 2 ^ 5 := by decide
  have ht2 := pow_le_two_pow (nat_le_two_pow (t + 1)) (r := 2)
  have h12 := mul_le_two_pow h32 ht2
  have h123 := mul_le_two_pow h12 hsum'
  exact h123.trans (two_pow_mono (by omega))

theorem blockSize_pos (t : ℕ) :
    1 ≤ EffectiveFaltingsCosets.Arithmetic.blockSize t := by
  unfold EffectiveFaltingsCosets.Arithmetic.blockSize
  unfold EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant
  have h1 : 1 ≤ 32 * (t + 1) ^ 2 :=
    Nat.mul_pos (by decide : 0 < 32) (one_le_pow_of_one_le (Nat.succ_pos t) 2)
  have h2 : 1 ≤ 16 * (t + 1) ^ 3 :=
    Nat.mul_pos (by decide : 0 < 16) (one_le_pow_of_one_le (Nat.succ_pos t) 3)
  exact Nat.mul_pos h1 (by omega)

theorem constant_input_bound (t : ℕ) :
    1000 * (EffectiveFaltingsCosets.Arithmetic.blockSize t) ^ 8 + 5 ≤
      2 ^ (1000 * t + 10000) := by
  have hK := blockSize_bound t
  have hK8 := pow_le_two_pow hK (r := 8)
  have h1000 : 1000 ≤ 2 ^ 10 := by decide
  have hprod := mul_le_two_pow h1000 hK8
  have h5 : 5 ≤ 2 ^ 3 := by decide
  have hsum := add_le_two_pow hprod h5
  exact hsum.trans (two_pow_mono (by omega))

theorem linear_exp_le (b : ℕ) :
    1000 * b + 10006 ≤ 2 ^ (b + 20) := by
  have hb := nat_le_two_pow b
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  calc
    1000 * b + 10006 ≤ 11006 * 2 ^ b := by omega
    _ ≤ 2 ^ 14 * 2 ^ b := Nat.mul_le_mul_right (2 ^ b) (by decide : 11006 ≤ 2 ^ 14)
    _ = 2 ^ (14 + b) := (pow_add 2 14 b).symm
    _ ≤ 2 ^ (b + 20) := two_pow_mono (by omega)

theorem master_height_room (b : ℕ) :
    2 ^ (1000 * b + 10000) + 20 ≤ ack 4 (b + 20) := by
  have h23' : 23 ≤ 2 ^ 5 := by decide
  have hs := add_le_two_pow (le_rfl : 2 ^ (1000 * b + 10000) ≤ 2 ^ (1000 * b + 10000)) h23'
  have he : 1000 * b + 10000 + 5 + 1 ≤ 2 ^ (b + 20) := by
    simpa only [Nat.add_assoc] using linear_exp_le b
  have h23 : 2 ^ (1000 * b + 10000) + 23 ≤ T 2 (b + 20) := hs.trans (two_pow_mono he)
  have hytower : T 2 (b + 20) ≤ T (b + 20 + 1) 4 :=
    tower_two_input_le_four_height (b + 20) (by omega)
  have hack := ack_four_tower (b + 20)
  generalize 2 ^ (1000 * b + 10000) = P at h23 ⊢
  have hcomb : P + 23 ≤ ack 4 (b + 20) + 3 := by
    calc
      P + 23 ≤ T 2 (b + 20) := h23
      _ ≤ T (b + 20 + 1) 4 := hytower
      _ = ack 4 (b + 20) + 3 := hack.symm
  omega

theorem self_pow_le_tower_three (w : ℕ) (hw : 4 ≤ w) : w ^ w ≤ T 3 w := by
  have hw2 : w ^ 2 ≤ 2 ^ w := sq_le_two_pow w hw
  calc
    w ^ w ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left (nat_le_two_pow w) w
    _ = 2 ^ (w * w) := (pow_mul 2 w w).symm
    _ ≤ 2 ^ (2 ^ w) := two_pow_mono (by simpa only [pow_two] using hw2)
    _ ≤ 2 ^ (2 ^ (2 ^ w)) := two_pow_mono (nat_le_two_pow (2 ^ w))
    _ = T 3 w := rfl

end ConstantSpineVojtaHelpers

open ConstantSpineVojtaHelpers

theorem constantZero_zero :
   EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero 0 = 0 := by
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
  unfold EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant
  exact constantH_zero _

theorem constantZero_sandwich (k : ℕ) (hk : 1 ≤ k) :
   VojtaConjecture.AbcStatement.tower 6 (1000 * k ^ 8 + 4) <
     EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero k ∧
   EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero k <
     VojtaConjecture.AbcStatement.tower 6 (1000 * k ^ 8 + 5) := by
  rw [constantZero_eq_expanded k]
  generalize hm_eq : 1000 * k ^ 8 = m
  have hm1000 : 1000 ≤ m := by
    rw [← hm_eq]
    have hk8 : 1 ≤ k ^ 8 := one_le_pow_of_one_le hk 8
    omega
  have hkfront : 10000 * k ^ 8 ≤ T 3 (m + 4) := by
    have hmrel : 10000 * k ^ 8 = 10 * m := by rw [← hm_eq]; ring
    rw [hmrel]
    exact ten_mul_le_tower_three m
  generalize hx_eq : m + 4 = x at hkfront ⊢
  have hx1004 : 1004 ≤ x := by omega
  have hx1_eq : m + 5 = x + 1 := by omega
  rw [hx1_eq]
  have hs20_raw : 20 ≤ T 3 x := by
    change 20 ≤ 2 ^ (2 ^ (2 ^ x))
    calc
      20 ≤ 2 ^ 5 := by decide
      _ ≤ 2 ^ (2 ^ (2 ^ x)) := by
        apply two_pow_mono
        calc
          5 ≤ x := by omega
          _ ≤ 2 ^ x := nat_le_two_pow x
          _ ≤ 2 ^ (2 ^ x) := two_pow_mono (nat_le_two_pow x)
  have hu114_raw : 114 < T 2 x := by
    change 114 < 2 ^ (2 ^ x)
    calc
      114 < 2 ^ 7 := by decide
      _ ≤ 2 ^ (2 ^ x) := two_pow_mono ((by omega : 7 ≤ x).trans (nat_le_two_pow x))
  have hsucc2_raw : T 2 (x + 1) = (T 2 x) ^ 2 := tower_two_succ x
  have hT4_raw : T 4 x = 2 ^ (T 3 x) := rfl
  have hs_eq_raw : T 3 x = 2 ^ (T 2 x) := rfl
  generalize hs_def : T 3 x = s at hkfront hs20_raw hT4_raw hs_eq_raw ⊢
  generalize hu_def : T 2 x = u at hu114_raw hsucc2_raw hs_eq_raw
  have hs1 : 1 ≤ s := by omega
  generalize hn_def : 20 * s ^ 4 = n
  have hn20 : 20 ≤ n := by
    rw [← hn_def]
    have hs4 : 1 ≤ s ^ 4 := one_le_pow_of_one_le hs1 4
    omega
  have hns : s ≤ n := by
    rw [← hn_def]
    have hs3 : 1 ≤ s ^ 3 := one_le_pow_of_one_le hs1 3
    calc
      s = s * 1 := (Nat.mul_one s).symm
      _ ≤ s * (20 * s ^ 3) := Nat.mul_le_mul_left s (by omega)
      _ = 20 * s ^ 4 := by ring
  have hDlower_raw : 2 ^ n <
      EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal n :=
    diagonal_comparison_lower n (by omega)
  have hDupper_raw :
      EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal n ≤
        2 ^ (n ^ 22) :=
    diagonal_comparison_upper n hn20
  generalize hD_def :
    EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal n = D
    at hDlower_raw hDupper_raw ⊢
  have hDgt : 2 ^ s < D := lt_of_le_of_lt (two_pow_mono hns) hDlower_raw
  generalize hX_def : 2 * s * D = X
  have hXgt : 2 ^ s < X := by
    rw [← hX_def]
    calc
      2 ^ s < D := hDgt
      _ = 1 * D := (Nat.one_mul D).symm
      _ ≤ (2 * s) * D := Nat.mul_le_mul_right D (by omega : 1 ≤ 2 * s)
  have hAeq_raw :
      EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant X =
        T 2 (100000 * X + 100000) := auxiliary_eq_tower_two X
  have hA2_raw :
      2 ≤ EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant X := auxiliary_ge_two X
  generalize hA_def :
    EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant X = A
    at hAeq_raw hA2_raw ⊢
  generalize hq_def : 100000 * X + 100000 = q at hAeq_raw
  have hqgt : 2 ^ s < q := by
    rw [← hq_def]
    exact lt_of_lt_of_le hXgt (by omega)
  have hlowerA : T 6 x < A := by
    rw [hAeq_raw]
    have hq : T 4 x < q := by simpa only [hT4_raw] using hqgt
    have ht := tower_strict 2 hq
    have h64 : T 2 (T 4 x) = T 6 x := (tower_add 2 4 x).symm
    rwa [h64] at ht
  have hn_le_s5 : n ≤ s ^ 5 := by
    rw [← hn_def]
    calc
      20 * s ^ 4 ≤ s * s ^ 4 := Nat.mul_le_mul_right (s ^ 4) hs20_raw
      _ = s ^ 5 := by ring
  have hn22 : n ^ 22 ≤ s ^ 110 := by
    calc
      n ^ 22 ≤ (s ^ 5) ^ 22 := Nat.pow_le_pow_left hn_le_s5 22
      _ = s ^ 110 := (pow_mul s 5 22).symm
  have hDwide : D ≤ 2 ^ (s ^ 110) := hDupper_raw.trans (two_pow_mono hn22)
  have hs_to_pow : s ≤ 2 ^ (s ^ 110) := by
    calc
      s ≤ 2 ^ s := nat_le_two_pow s
      _ ≤ 2 ^ (s ^ 110) := by
        apply two_pow_mono
        simpa only [pow_one] using pow_mono_exp hs1 (by decide : 1 ≤ 110)
  have h2wide : 2 ≤ 2 ^ (s ^ 110) := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (s ^ 110) := two_pow_mono (one_le_pow_of_one_le hs1 110)
  have hXupper : X ≤ 2 ^ (s ^ 111) := by
    rw [← hX_def]
    have h12 := mul_le_two_pow h2wide hs_to_pow
    have h123 := mul_le_two_pow h12 hDwide
    refine h123.trans (two_pow_mono ?_)
    calc
      s ^ 110 + s ^ 110 + s ^ 110 = 3 * s ^ 110 := by ring
      _ ≤ s * s ^ 110 := Nat.mul_le_mul_right (s ^ 110) (by omega)
      _ = s ^ 111 := by ring
  have h100000wide : 100000 ≤ 2 ^ (s ^ 111) := by
    calc
      100000 ≤ 2 ^ 17 := by decide
      _ ≤ 2 ^ (s ^ 111) := by
        apply two_pow_mono
        calc
          17 ≤ s := by omega
          _ = s ^ 1 := (pow_one s).symm
          _ ≤ s ^ 111 := pow_mono_exp hs1 (by decide)
  have hqupper : q ≤ 2 ^ (s ^ 113) := by
    rw [← hq_def]
    have hprod' : 100000 * X ≤ 2 ^ (s ^ 112) := by
      refine (mul_le_two_pow h100000wide hXupper).trans (two_pow_mono ?_)
      calc
        s ^ 111 + s ^ 111 = 2 * s ^ 111 := by ring
        _ ≤ s * s ^ 111 := Nat.mul_le_mul_right (s ^ 111) (by omega)
        _ = s ^ 112 := by ring
    have h100000_112 : 100000 ≤ 2 ^ (s ^ 112) :=
      h100000wide.trans (two_pow_mono (pow_mono_exp hs1 (by decide)))
    refine (add_le_two_pow hprod' h100000_112).trans (two_pow_mono ?_)
    have hp112 : 1 ≤ s ^ 112 := one_le_pow_of_one_le hs1 112
    calc
      s ^ 112 + s ^ 112 + 1 ≤ 3 * s ^ 112 := by omega
      _ ≤ s * s ^ 112 := Nat.mul_le_mul_right (s ^ 112) (by omega)
      _ = s ^ 113 := by ring
  have hq4 : q + 4 ≤ 2 ^ (s ^ 114) := by
    have h4wide : 4 ≤ 2 ^ (s ^ 113) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (s ^ 113) := by
          apply two_pow_mono
          calc
            2 ≤ s := by omega
            _ = s ^ 1 := (pow_one s).symm
            _ ≤ s ^ 113 := pow_mono_exp hs1 (by decide)
    refine (add_le_two_pow hqupper h4wide).trans (two_pow_mono ?_)
    have hp113 : 1 ≤ s ^ 113 := one_le_pow_of_one_le hs1 113
    calc
      s ^ 113 + s ^ 113 + 1 ≤ 3 * s ^ 113 := by omega
      _ ≤ s * s ^ 113 := Nat.mul_le_mul_right (s ^ 113) (by omega)
      _ = s ^ 114 := by ring
  have hs114_lt : s ^ 114 < T 3 (x + 1) := by
    rw [hs_eq_raw, ← pow_mul]
    have hexp : u * 114 < u ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left hu114_raw (by omega : 0 < u)
    change 2 ^ (u * 114) < 2 ^ (T 2 (x + 1))
    rw [hsucc2_raw]
    exact two_pow_strict hexp
  have hq4lt : q + 4 < T 4 (x + 1) :=
    lt_of_le_of_lt hq4 (two_pow_strict hs114_lt)
  have hsA' : s ≤ A := by
    rw [hAeq_raw]
    change s ≤ 2 ^ (2 ^ q)
    calc
      s ≤ 2 ^ s := nat_le_two_pow s
      _ ≤ 2 ^ q := two_pow_mono ((nat_le_two_pow s).trans (Nat.le_of_lt hqgt))
      _ ≤ 2 ^ (2 ^ q) := two_pow_mono (nat_le_two_pow q)
  have hfrontA : 10000 * k ^ 8 ≤ A := hkfront.trans hsA'
  have hAplus : A + 1 ≤ A ^ 2 := by
    rw [pow_two]
    calc
      A + 1 ≤ A + A := by omega
      _ = 2 * A := by ring
      _ ≤ A * A := Nat.mul_le_mul_right A hA2_raw
  have hinnerA : (A + 1) * s + 1 ≤ A ^ 4 := by
    calc
      (A + 1) * s + 1 ≤ A ^ 2 * A + 1 :=
        Nat.add_le_add (Nat.mul_le_mul hAplus hsA') le_rfl
      _ = A ^ 3 + 1 := by ring
      _ ≤ A ^ 3 + A ^ 3 :=
        Nat.add_le_add le_rfl (one_le_pow_of_one_le (by omega : 1 ≤ A) 3)
      _ = 2 * A ^ 3 := by ring
      _ ≤ A * A ^ 3 := Nat.mul_le_mul_right (A ^ 3) hA2_raw
      _ = A ^ 4 := by ring
  have hzA : 10000 * k ^ 8 * ((A + 1) * s + 1) ≤ A ^ 5 := by
    calc
      10000 * k ^ 8 * ((A + 1) * s + 1) ≤ A * A ^ 4 :=
        Nat.mul_le_mul hfrontA hinnerA
      _ = A ^ 5 := by ring
  have hconstUpper : (10000 * k ^ 8 * ((A + 1) * s + 1)) ^ 2 ≤ A ^ 10 := by
    calc
      (10000 * k ^ 8 * ((A + 1) * s + 1)) ^ 2 ≤ (A ^ 5) ^ 2 :=
        Nat.pow_le_pow_left hzA 2
      _ = A ^ 10 := (pow_mul A 5 2).symm
  have hA10 : A ^ 10 < T 2 (q + 4) := by
    rw [hAeq_raw]
    exact pow_ten_lt_tower_two_add_four q
  have hupperTower : T 2 (q + 4) < T 6 (x + 1) := by
    have ht := tower_strict 2 hq4lt
    have h64 : T 2 (T 4 (x + 1)) = T 6 (x + 1) := (tower_add 2 4 (x + 1)).symm
    rwa [h64] at ht
  have hAzero : A < (10000 * k ^ 8 * ((A + 1) * s + 1)) ^ 2 := by
    have hkfac : 1 ≤ 10000 * k ^ 8 :=
      Nat.mul_pos (by decide : 0 < 10000) (one_le_pow_of_one_le hk 8)
    have hAs : A < (A + 1) * s + 1 := by
      calc
        A ≤ A + 1 := Nat.le_succ A
        _ = (A + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (A + 1) * s := Nat.mul_le_mul_left _ hs1
        _ < (A + 1) * s + 1 := Nat.lt_succ_self _
    have hzAgt : A < 10000 * k ^ 8 * ((A + 1) * s + 1) := by
      calc
        A < (A + 1) * s + 1 := hAs
        _ = 1 * ((A + 1) * s + 1) := (Nat.one_mul _).symm
        _ ≤ (10000 * k ^ 8) * ((A + 1) * s + 1) := Nat.mul_le_mul_right _ hkfac
    generalize 10000 * k ^ 8 * ((A + 1) * s + 1) = z at hzAgt ⊢
    calc
      A < z := hzAgt
      _ = z * 1 := (Nat.mul_one z).symm
      _ ≤ z * z := Nat.mul_le_mul_left z (by omega : 1 ≤ z)
      _ = z ^ 2 := (pow_two z).symm
  exact ⟨lt_trans hlowerA hAzero, lt_of_le_of_lt hconstUpper (lt_trans hA10 hupperTower)⟩

theorem vojta_threeFold_gt_relativeAbc_at_Q (b j : ℕ) :
   2 ^ 2 ^ ((1 + 3).factorial ^ 160 * (0 + 2) ^ 2) <
     VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold b j := by
  have hfac : (1 + 3).factorial = 24 := by decide
  have hsq : (0 + 2) ^ 2 = 4 := by decide
  rw [hfac, hsq]
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold
  have hb1 : 1 ≤ (b + 1) ^ 5 := one_le_pow_of_one_le (Nat.succ_pos b) 5
  generalize hN_def : 2 * 10 ^ 15 * (b + 1) ^ 5 = N
  have hN : 2 * 10 ^ 15 ≤ N := by
    rw [← hN_def]
    calc
      2 * 10 ^ 15 = 2 * 10 ^ 15 * 1 := (Nat.mul_one _).symm
      _ ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := Nat.mul_le_mul_left _ hb1
  have hN1 : 1 ≤ N := (by decide : 1 ≤ 2 * 10 ^ 15).trans hN
  have hNpow : N < 2 ^ N := nat_lt_two_pow N hN1
  generalize hR_def : (j + 2) ^ (2 ^ N) = R
  have hRlower : 2 ^ (2 ^ N) ≤ R := by
    rw [← hR_def]
    exact Nat.pow_le_pow_left (by omega : 2 ≤ j + 2) (2 ^ N)
  have hlarge : 2 * 10 ^ 15 < R := by
    calc
      2 * 10 ^ 15 ≤ N := hN
      _ < 2 ^ N := hNpow
      _ < 2 ^ (2 ^ N) := two_pow_strict hNpow
      _ ≤ R := hRlower
  have hexp : 24 ^ 160 * 4 < 2 ^ R :=
    lt_trans fixed_exponent_lt (two_pow_strict hlarge)
  have hT3 : VojtaConjecture.AbcStatement.tower 3 R = 2 ^ 2 ^ (2 ^ R) := rfl
  rw [hT3]
  exact two_pow_strict (two_pow_strict hexp)

namespace ConstantSpineVojtaHelpers

theorem baseBound_ack_four (b : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
        EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
        EffectiveFaltingsCosets.Arithmetic.blockSize b ≤
      (ack 4)^[2] (b + 20) := by
  have hroom_raw : 2 ^ (1000 * b + 10000) + 20 ≤ ack 4 (b + 20) := master_height_room b
  have hbP_raw : b + 2 ≤ 2 ^ (1000 * b + 10000) := by
    have hsmall : b + 2 ≤ 2 ^ (b + 1) := by
      cases b with
      | zero => decide
      | succ r =>
          rw [pow_succ]
          have hr := nat_le_two_pow (r + 1)
          omega
    exact hsmall.trans (two_pow_mono (by omega))
  have hQ_bound : ∀ t ≤ b,
      1000 * (EffectiveFaltingsCosets.Arithmetic.blockSize t) ^ 8 + 5 ≤
        2 ^ (1000 * b + 10000) := by
    intro t htb
    exact (constant_input_bound t).trans (two_pow_mono (by omega))
  generalize hP_def : 2 ^ (1000 * b + 10000) = P at hroom_raw hbP_raw hQ_bound
  have hP1 : 1 ≤ P := by omega
  have hW_lower_raw : P + 6 + 4 ≤ T (P + 6) 4 := tower_four_lower (P + 6)
  have hPembed : P ≤ T P 4 := (by omega : P ≤ P + 4).trans (tower_four_lower P)
  have htower_raw : T 6 P ≤ T (P + 6) 4 := by
    calc
      T 6 P ≤ T 6 (T P 4) := tower_mono 6 hPembed
      _ = T (6 + P) 4 := (tower_add 6 P 4).symm
      _ = T (P + 6) 4 := by rw [show 6 + P = P + 6 by omega]
  have h6W_raw : T 6 (T (P + 6) 4) = T (P + 12) 4 := by
    rw [← tower_add 6 (P + 6) 4, show 6 + (P + 6) = P + 12 by omega]
  generalize hW_def : T (P + 6) 4 = W at hW_lower_raw htower_raw h6W_raw
  have hW4 : 4 ≤ W := by omega
  have hPW : P ≤ W := by omega
  have hfirst : (b + 2) ^ (b + 2) ≤ T 3 W := by
    calc
      (b + 2) ^ (b + 2) ≤ P ^ P := pow_self_mono (by omega) hbP_raw
      _ ≤ W ^ W := pow_self_mono hP1 hPW
      _ ≤ T 3 W := self_pow_le_tower_three W hW4
  have hterm : ∀ t ∈ Finset.range (b + 1),
      (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
          (EffectiveFaltingsCosets.Arithmetic.blockSize t) + 1) *
        (EffectiveFaltingsCosets.Arithmetic.blockSize t + 1) ≤ T 2 W := by
    intro t ht
    have htb : t ≤ b := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using ht
    have hKpos : 1 ≤ EffectiveFaltingsCosets.Arithmetic.blockSize t := blockSize_pos t
    have hQ : 1000 * (EffectiveFaltingsCosets.Arithmetic.blockSize t) ^ 8 + 5 ≤ P :=
      hQ_bound t htb
    generalize EffectiveFaltingsCosets.Arithmetic.blockSize t = K at hKpos hQ ⊢
    have hcz := (constantZero_sandwich K hKpos).2
    have hTP : T 6 (1000 * K ^ 8 + 5) ≤ T 6 P := tower_mono 6 hQ
    have hc : EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero K < W :=
      lt_of_lt_of_le hcz (hTP.trans htower_raw)
    have hczW : EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero K + 1 ≤ W :=
      Nat.succ_le_of_lt hc
    have hKW : K + 1 ≤ W := by
      have hK8 : K ≤ K ^ 8 := by
        simpa only [pow_one] using pow_mono_exp hKpos (by decide : 1 ≤ 8)
      have hKQ : K + 1 ≤ 1000 * K ^ 8 + 5 := by omega
      exact hKQ.trans (hQ.trans hPW)
    have hprod :
        (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero K + 1) * (K + 1) ≤ W ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hczW hKW
    have hsq : W ^ 2 ≤ 2 ^ W := sq_le_two_pow W hW4
    exact hprod.trans (hsq.trans (two_pow_mono (nat_le_two_pow W)))
  have hsum :
      ∑ t ∈ Finset.range (b + 1),
        (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
            (EffectiveFaltingsCosets.Arithmetic.blockSize t) + 1) *
          (EffectiveFaltingsCosets.Arithmetic.blockSize t + 1) ≤ T 5 W := by
    have hWM_raw : W ≤ T 2 W := by
      change W ≤ 2 ^ (2 ^ W)
      exact (nat_le_two_pow W).trans (two_pow_mono (nat_le_two_pow W))
    have hident_raw : T 3 (T 2 W) = T 5 W := (tower_add 3 2 W).symm
    generalize hM_def : T 2 W = M at hterm hWM_raw hident_raw
    have hsum0 :
        ∑ t ∈ Finset.range (b + 1),
          (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
              (EffectiveFaltingsCosets.Arithmetic.blockSize t) + 1) *
            (EffectiveFaltingsCosets.Arithmetic.blockSize t + 1) ≤ (b + 1) * M := by
      calc
        _ ≤ ∑ _t ∈ Finset.range (b + 1), M := Finset.sum_le_sum hterm
        _ = (b + 1) * M := by simp
    have hbM : b + 1 ≤ M := ((by omega : b + 1 ≤ P).trans hPW).trans hWM_raw
    have hM4 : 4 ≤ M := hW4.trans hWM_raw
    have hprod : (b + 1) * M ≤ M ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hbM le_rfl
    have hMM : M ^ 2 ≤ M ^ M := pow_mono_exp (by omega : 1 ≤ M) (by omega : 2 ≤ M)
    have hself : M ^ M ≤ T 5 W := by
      rw [← hident_raw]
      exact self_pow_le_tower_three M hM4
    exact hsum0.trans (hprod.trans (hMM.trans hself))
  have hbaseTower :
      EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
          EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
          EffectiveFaltingsCosets.Arithmetic.blockSize b ≤ T 6 W := by
    unfold EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
    have hfirst5 : (b + 2) ^ (b + 2) ≤ T 5 W :=
      hfirst.trans (tower_height_mono (by omega : 1 ≤ W) (by decide : 3 ≤ 5))
    have hT5_ge2 : 2 ≤ T 5 W := by
      have h54 := tower_four_lower 5
      have hm := tower_mono 5 hW4
      omega
    have hdouble : 2 * T 5 W ≤ T 6 W :=
      double_le_two_pow (T 5 W) hT5_ge2
    calc
      (b + 2) ^ (b + 2) +
          ∑ t ∈ Finset.range (b + 1),
            (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
                (EffectiveFaltingsCosets.Arithmetic.blockSize t) + 1) *
              (EffectiveFaltingsCosets.Arithmetic.blockSize t + 1) ≤
          T 5 W + T 5 W := Nat.add_le_add hfirst5 hsum
      _ = 2 * T 5 W := by ring
      _ ≤ T 6 W := hdouble
  have hheight : P + 12 ≤ ack 4 (b + 20) := by omega
  have hM : T (P + 12) 4 ≤ T (ack 4 (b + 20)) 4 := tower_four_height_mono hheight
  have hfinalrel : (ack 4)^[2] (b + 20) + 3 = T (ack 4 (b + 20) + 1) 4 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact ack_four_tower (ack 4 (b + 20))
  have hM4' : 4 ≤ T (ack 4 (b + 20)) 4 :=
    (by omega : 4 ≤ ack 4 (b + 20) + 4).trans (tower_four_lower _)
  have hMplus : T (ack 4 (b + 20)) 4 + 3 ≤ T (ack 4 (b + 20) + 1) 4 :=
    add_three_le_two_pow _ hM4'
  have hbaseM :
      EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
          EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
          EffectiveFaltingsCosets.Arithmetic.blockSize b ≤
        T (ack 4 (b + 20)) 4 := by
    calc
      _ ≤ T 6 W := hbaseTower
      _ = T (P + 12) 4 := h6W_raw
      _ ≤ T (ack 4 (b + 20)) 4 := hM
  omega

theorem ack_iter_two_four_lower (m q : ℕ) (hm : 2 ≤ m) :
    4 * q ≤ (ack m)^[2] q := by
  have h1 : 2 * q + 3 ≤ ack m q := by
    rw [← ack_two_eq q]
    exact ack_row_mono hm q
  have h2 : 2 * ack m q + 3 ≤ ack m (ack m q) := by
    rw [← ack_two_eq (ack m q)]
    exact ack_row_mono hm (ack m q)
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  omega

theorem iterate_bounded_by_ack
    (G : ℕ → ℕ) (m C : ℕ) (hm : 2 ≤ m)
    (hG : ∀ x, G x ≤ (ack m)^[2] (x + C)) :
    ∀ r x, G^[r] x ≤ (ack m)^[3 * r] (x + C) := by
  intro r
  induction r with
  | zero =>
      intro x
      simp only [Nat.mul_zero, Function.iterate_zero_apply]
      omega
  | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply']
      have hiy : G^[r] x ≤ (ack m)^[3 * r] (x + C) := ih x
      have hyC : C ≤ (ack m)^[3 * r] (x + C) :=
        (by omega : C ≤ x + C).trans
          (iterate_inflationary (fun z => Nat.le_of_lt (lt_ack m z)) (3 * r) (x + C))
      have hshift : (ack m)^[3 * r] (x + C) + C ≤
          ack m ((ack m)^[3 * r] (x + C)) := by
        have h2row := ack_row_mono hm ((ack m)^[3 * r] (x + C))
        rw [ack_two_eq] at h2row
        omega
      calc
        G (G^[r] x) ≤ (ack m)^[2] (G^[r] x + C) := hG (G^[r] x)
        _ ≤ (ack m)^[2] ((ack m)^[3 * r] (x + C) + C) :=
          iterate_mono (ack_col_mono m) 2 (by omega)
        _ ≤ (ack m)^[2] (ack m ((ack m)^[3 * r] (x + C))) :=
          iterate_mono (ack_col_mono m) 2 hshift
        _ = (ack m)^[3] ((ack m)^[3 * r] (x + C)) := by
          simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
        _ = (ack m)^[3 + 3 * r] (x + C) := (Function.iterate_add_apply (ack m) 3 (3 * r) _).symm
        _ = (ack m)^[3 * (r + 1)] (x + C) := by
          rw [show 3 + 3 * r = 3 * (r + 1) by omega]

theorem jump_stable
    (G : ℕ → ℕ) (m C C' : ℕ) (hm : 2 ≤ m) (hshift : C + 300 ≤ C')
    (hG : ∀ x, G x ≤ (ack m)^[2] (x + C)) :
    ∀ b, EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump G b ≤
      (ack (m + 1))^[2] (b + C') := by
  intro b
  have hiter := iterate_bounded_by_ack G m C hm hG
  have hq0 : G^[99] b ≤ (ack m)^[297] (b + C) := by
    have h99 := hiter 99 b
    rwa [show 3 * 99 = 297 by decide] at h99
  have hq : G^[99] b ≤ ack (m + 1) (b + C + 297) :=
    hq0.trans (ack_iter_le m 297 (b + C))
  unfold EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump
  generalize G^[99] b = q at hq ⊢
  generalize hz_def : b + C + 297 = z at hq
  have hjump0 : G^[q] b ≤ (ack m)^[3 * q] (b + C) := hiter q b
  have hjump1 : (ack m)^[3 * q] (b + C) ≤ ack (m + 1) (b + C + 3 * q) :=
    ack_iter_le m (3 * q) (b + C)
  have hbase_q0 : b + C ≤ ack (m + 1) z := by
    have hlt := lt_ack (m + 1) z
    omega
  have harg : b + C + 3 * q ≤ (ack m)^[2] (ack (m + 1) z) := by
    have hfour := ack_iter_two_four_lower m (ack (m + 1) z) hm
    omega
  have hnext : (ack m)^[2] (ack (m + 1) z) = ack (m + 1) (z + 2) :=
    ack_iter_start m z 2
  have hz : z + 2 ≤ b + C' := by omega
  calc
    G^[q] b ≤ (ack m)^[3 * q] (b + C) := hjump0
    _ ≤ ack (m + 1) (b + C + 3 * q) := hjump1
    _ ≤ ack (m + 1) ((ack m)^[2] (ack (m + 1) z)) := ack_col_mono (m + 1) harg
    _ = ack (m + 1) (ack (m + 1) (z + 2)) := by rw [hnext]
    _ ≤ ack (m + 1) (ack (m + 1) (b + C')) :=
      ack_col_mono (m + 1) (ack_col_mono (m + 1) hz)
    _ = (ack (m + 1))^[2] (b + C') := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

theorem iterated_jump_base_bound (r b : ℕ) :
    EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[r]
        (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
          EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
          EffectiveFaltingsCosets.Arithmetic.blockSize) b ≤
      (ack (4 + r))^[2] (b + (20 + 300 * r)) := by
  induction r generalizing b with
  | zero =>
      simpa only [Nat.add_zero, Nat.mul_zero, Function.iterate_zero_apply] using
        baseBound_ack_four b
  | succ r ih =>
      let G : ℕ → ℕ :=
        EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[r]
          (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
            EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
            EffectiveFaltingsCosets.Arithmetic.blockSize)
      have hs := jump_stable G (4 + r) (20 + 300 * r) (20 + 300 * (r + 1))
        (by omega) (by omega) (fun x => ih x) b
      rw [Function.iterate_succ_apply', show 4 + (r + 1) = 4 + r + 1 by omega]
      exact hs

theorem ack_row_three_doubles (r : ℕ) (hr : 2 ≤ r) :
    2 * ack r 3 ≤ ack (r + 1) 3 := by
  have harg1 : 3 ≤ ack (r + 1) 1 := by
    calc
      3 ≤ ack 2 1 := by
        rw [ack_two_eq]
        decide
      _ ≤ ack (r + 1) 1 := ack_row_mono (by omega) 1
  have harg2 : ack r 3 ≤ ack (r + 1) 2 := by
    rw [ack_succ_succ r 1]
    exact ack_col_mono r harg1
  rw [ack_succ_succ r 2]
  have hrow := ack_row_mono hr (ack (r + 1) 2)
  rw [ack_two_eq] at hrow
  omega

theorem ack_four_one : ack 4 1 = 65533 := by
  have h31 : ack 3 1 = 13 := by
    have h := ack_three_shifted 1
    omega
  have h313 : ack 3 13 = 65533 := by
    have h := ack_three_shifted 13
    omega
  rw [ack_succ_succ 3 0, ack_succ_zero 3, h31, h313]

theorem ack_twelve_three : 65533 ≤ ack 12 3 := by
  have hrow : ack 4 1 ≤ ack 12 1 := ack_row_mono (by decide : 4 ≤ 12) 1
  have hright : ack 12 1 ≤ ack 12 3 := ack_col_mono 12 (by decide : 1 ≤ 3)
  rw [ack_four_one] at hrow
  omega

theorem linear_shift_numeric (j : ℕ) :
    2 * (2120 + 300 * j) ≤ 65533 * 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
      rw [pow_succ]
      have hp2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega

theorem final_shift_absorbed (j b : ℕ) :
    b + (20 + 300 * (7 + j)) ≤ ack (12 + j) (b + 3) := by
  have hdouble : 65533 * 2 ^ j ≤ ack (12 + j) 3 := by
    induction j with
    | zero =>
        simpa only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] using ack_twelve_three
    | succ j ih =>
        rw [pow_succ]
        have hd := ack_row_three_doubles (12 + j) (by omega)
        calc
          65533 * (2 ^ j * 2) = 2 * (65533 * 2 ^ j) := by ring
          _ ≤ 2 * ack (12 + j) 3 := Nat.mul_le_mul_left 2 ih
          _ ≤ ack (12 + j + 1) 3 := hd
          _ = ack (12 + (j + 1)) 3 := by rw [Nat.add_assoc]
  have hconst : 2 * (20 + 300 * (7 + j)) ≤ ack (12 + j) 3 := by
    have hn := linear_shift_numeric j
    have heq : 20 + 300 * (7 + j) = 2120 + 300 * j := by ring
    rw [heq]
    exact hn.trans hdouble
  by_cases hb : 20 + 300 * (7 + j) ≤ b + 9
  · have hrow := ack_row_mono (by omega : 2 ≤ 12 + j) (b + 3)
    rw [ack_two_eq] at hrow
    omega
  · have hright : ack (12 + j) 3 ≤ ack (12 + j) (b + 3) :=
      ack_col_mono (12 + j) (by omega)
    omega

end ConstantSpineVojtaHelpers

theorem effectiveFaltingsCosets_ackermann_conjunct :
   ∀ j b : ℕ,
     EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[j]
       EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst b ≤
     ack (12 + j) (b + 5) := by
  intro j b
  let base : ℕ → ℕ :=
    EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
      EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
      EffectiveFaltingsCosets.Arithmetic.blockSize
  have hcombine :
      EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[j]
          EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst b =
        EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[7 + j] base b := by
    change EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[j]
        (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[7] base) b =
      EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[7 + j] base b
    rw [show 7 + j = j + 7 by omega, Function.iterate_add_apply]
  rw [hcombine]
  have hmain := iterated_jump_base_bound (7 + j) b
  dsimp [base] at hmain
  have hshift := final_shift_absorbed j b
  have hmono := iterate_mono (ack_col_mono (11 + j)) 2 hshift
  have hid : (ack (11 + j))^[2] (ack (12 + j) (b + 3)) = ack (12 + j) (b + 5) := by
    have h := ack_iter_start (11 + j) (b + 3) 2
    have hm : 11 + j + 1 = 12 + j := by omega
    have hn : b + 3 + 2 = b + 5 := by omega
    simpa only [hm, hn] using h
  calc
    EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[7 + j] base b ≤
        (ack (4 + (7 + j)))^[2] (b + (20 + 300 * (7 + j))) := hmain
    _ = (ack (11 + j))^[2] (b + (20 + 300 * (7 + j))) := by
      rw [show 4 + (7 + j) = 11 + j by omega]
    _ ≤ (ack (11 + j))^[2] (ack (12 + j) (b + 3)) := hmono
    _ = ack (12 + j) (b + 5) := hid

#print axioms constantZero_zero
#print axioms constantZero_sandwich
#print axioms vojta_threeFold_gt_relativeAbc_at_Q
#print axioms effectiveFaltingsCosets_ackermann_conjunct
