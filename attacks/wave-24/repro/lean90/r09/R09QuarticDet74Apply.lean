import R09QuarticDet74
open Matrix Finset
namespace R09
noncomputable section

theorem commonEquation {I : Type} [Fintype I] (l p : ℕ) (hl : 2 ≤ l)
    (hp : p.Prime) (X : I → Point) (prim : ∀ i, Prim (X i)) (hc : Chart p l X)
    (A B Z : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (box : ∀ i, Box A B Z (X i)) (small : bound l A B Z < (p : ℝ)^q l) :
    (∀ i, Prim (X i)) ∧ Common l X :=
  consume certificate l p hl hp X prim hc A B Z ha hb hz box small

theorem growth {l : ℕ} (hl : 2 ≤ l) : (2*l)^3 ≤ 4^(2*l-1) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show 2*(k+1)-1 = 2*k-1+2 by omega, pow_add]
    calc
      _ ≤ (2*k*2)^3 := Nat.pow_le_pow_left (by omega) _
      _ = (2*k)^3 * 8 := by ring
      _ ≤ 4^(2*k-1) * 4^2 := Nat.mul_le_mul ih (by decide)

theorem factorialSix {l : ℕ} (hl : 2 ≤ l) :
    (((2*l).factorial : ℝ))^6 ≤ ((4 : ℝ)^4)^q l := by
  have hh : (2*l).factorial^6 ≤ (4^4)^q l := by
    calc
      _ ≤ ((2*l)^(2*l))^6 := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
      _ = ((2*l)^3)^(4*l) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (4^(2*l-1))^(4*l) := Nat.pow_le_pow_left (growth hl) _
      _ = _ := by rw [← pow_mul, ← pow_mul, q]; ring_nf
  exact_mod_cast hh

theorem sixthExponents {l : ℕ} (hl : 2 ≤ l) :
    e l * 6 ≤ 3 * q l ∧ (l-1)*((l-1)*6) ≤ 3*q l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  have h : 2+k ≤ (2+k)^2 := by nlinarith
  unfold e q
  rw [show 2+k-1 = k+1 by omega, show 2*(2+k)-1 = 3+2*k by omega]
  constructor <;> nlinarith [Nat.sub_add_cancel h]

theorem sizeStrict {l p : ℕ} (hl : 2 ≤ l) {A B Z : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hz : 0 < Z) (hlog : Real.log Z ≤ ((l-1 : ℕ) : ℝ))
    (hp : 4.2 * Real.sqrt (A*B) < p) :
    bound l A B Z < (p : ℝ)^q l := by
  have h1 : 1 ≤ A*B := one_le_mul_of_one_le_of_one_le ha hb
  have h2 : 0 ≤ A*B := zero_le_one.trans h1
  have h3 : q l ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hZ : Z ≤ (11/4 : ℝ)^(l-1) := by
    apply ((Real.log_le_iff_le_exp hz).mp hlog).trans
    rw [← mul_one (((l-1 : ℕ) : ℝ)), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  obtain ⟨he,hq⟩ := sixthExponents hl
  have hu : ((A*B)^e l)^6 ≤ ((A*B)^3)^q l := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ h1 he
  have hv : (Z^(l-1))^6 ≤ (((11/4 : ℝ)^3)^q l) := by
    rw [← pow_mul, ← pow_mul]
    apply (pow_le_pow_left₀ hz.le hZ _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hq
  have hs : (4.2 * Real.sqrt (A*B))^6 = (4.2:ℝ)^6 * (A*B)^3 := by
    rw [mul_pow, show Real.sqrt (A*B)^6 = (Real.sqrt (A*B)^2)^3 by ring, Real.sq_sqrt h2]
  apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
  calc
    _ ≤ ((4:ℝ)^4)^q l * ((A*B)^3)^q l * ((11/4:ℝ)^3)^q l := by
      rw [bound, mul_pow, mul_pow]
      exact mul_le_mul (mul_le_mul (factorialSix hl) hu (by positivity) (by positivity)) hv
        (by positivity) (by positivity)
    _ = ((4:ℝ)^4 * (11/4)^3 * (A*B)^3)^q l := by rw [← mul_pow, ← mul_pow, mul_right_comm]
    _ ≤ ((4.2 * Real.sqrt (A*B))^6)^q l := by
      rw [hs]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) _
    _ < ((p : ℝ)^6)^q l :=
      pow_lt_pow_left₀ (pow_lt_pow_left₀ hp (by positivity) (by decide)) (by positivity) h3
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]

theorem squareRootClass {I : Type} [Fintype I] (p : ℕ) (hp : p.Prime)
    (W : I → Point) (prim : ∀ i, Prim (W i))
    (f : Fin 5 → ℤ) (r : Bool) (a b : ZMod p) (h : SmoothClass p W f r a b)
    (curve : ∀ i, (W i).z ^ 2 = quartic f (W i))
    (A B Z : ℝ) (ha : 1 ≤ A) (hb : 1 ≤ B) (hz : 3 ≤ Z)
    (box : ∀ i, Box A B Z (W i)) (large : 4.2 * Real.sqrt (A*B) < p) :
    (∀ i, Prim (W i)) ∧ Common (⌈Real.log Z⌉₊ + 1) W := by
  have hlog := Nat.le_ceil (Real.log Z)
  have hl : 2 ≤ ⌈Real.log Z⌉₊ + 1 := by
    have hpos : 0 < Real.log Z := Real.log_pos (by linarith)
    have hh : 0 < ⌈Real.log Z⌉₊ := by exact_mod_cast hpos.trans_le hlog
    omega
  exact commonEquation _ p hl hp W prim (smoothChart hl W f r a b h curve)
    A B Z (by linarith) (by linarith) (by linarith) box
    (sizeStrict hl ha hb (by linarith) (by simpa using hlog) large)

end
end R09
