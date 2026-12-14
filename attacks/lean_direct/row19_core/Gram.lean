import row19_core.Tuples

/-! Natural-valued incidence operators. The moment argument uses no spectral decomposition. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19

variable {F : Type} [CommMonoid F]

def liftCount (A C : Finset F) (f : F → ℕ) (x : F) : ℕ :=
  ∑ a ∈ A, ∑ z ∈ C, if a*z = x then f z else 0

def reps (A C : Finset F) := liftCount A C (fun _ => 1)

def energy (A C : Finset F) : ℕ := ∑ x ∈ A * C, reps A C x ^ 2

def gram (A C : Finset F) (f : F → ℕ) (z : F) : ℕ :=
  ∑ a ∈ A, liftCount A C f (a*z)

def dotN (S : Finset F) (f g : F → ℕ) := ∑ z ∈ S, f z * g z

theorem reps_card (A C : Finset F) (x : F) :
    reps A C x = #{q ∈ A ×ˢ C | q.1 * q.2 = x} := by
  rw [← Nat.cast_id #_, ← sum_boole, sum_product]
  rfl

theorem sum_reps (A C : Finset F) : ∑ x ∈ A * C, reps A C x = #A * #C := by
  simp_rw [reps_card]
  rw [← card_product, sum_card_fiberwise_eq_card_filter _ _ (fun q : F × F => q.1*q.2), filter_true_of_mem]
  intro q hq
  exact mem_mul.mpr ⟨q.1, (mem_product.mp hq).1, q.2, (mem_product.mp hq).2, rfl⟩

theorem energy_cs (A C : Finset F) : (#A * #C)^2 ≤ #(A*C) * energy A C := by
  simpa [energy, sum_reps] using
    sum_mul_sq_le_sq_mul_sq (A*C) (fun _ => (1 : ℕ)) (reps A C)

theorem gram_dot (A C : Finset F) (f g : F → ℕ) :
    dotN C f (gram A C g) = dotN (A*C) (liftCount A C f) (liftCount A C g) := by
  unfold dotN
  simp only [gram, mul_sum]
  rw [sum_comm]
  conv_rhs =>
    enter [2,x,1]
    unfold liftCount
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := A*C)]
  refine sum_congr rfl fun z hz => ?_
  simp [ite_mul, mem_mul.mpr (show ∃ u ∈ A, ∃ v ∈ C, u*v = a*z from ⟨a,ha,z,hz,rfl⟩)]

theorem gram_symm (A C : Finset F) (f g : F → ℕ) :
    dotN C f (gram A C g) = dotN C (gram A C f) g := by
  rw [show dotN C (gram A C f) g = dotN C g (gram A C f) by simp [dotN, mul_comm],
    gram_dot, gram_dot]
  simp [dotN, mul_comm]

omit [CommMonoid F] in
theorem dot_cs (S : Finset F) (f g : F → ℕ) :
    dotN S f g ^ 2 ≤ dotN S f f * dotN S g g := by
  simpa only [dotN, sq] using sum_mul_sq_le_sq_mul_sq S f g

def moment (A C : Finset F) (n : ℕ) (f g : F → ℕ) :=
  dotN C f ((gram A C)^[n] g)

theorem moment_shift (A C : Finset F) (n : ℕ) (f g : F → ℕ) :
    moment A C (n+2) f g = moment A C n (gram A C f) (gram A C g) := by
  unfold moment
  rw [Function.iterate_succ_apply', gram_symm, Function.iterate_succ_apply]

theorem moment_cs (A C : Finset F) (n : ℕ) (f g : F → ℕ) :
    moment A C n f g ^ 2 ≤ moment A C n f f * moment A C n g g := by
  induction n using Nat.twoStepInduction generalizing f g with
  | zero => exact dot_cs C f g
  | one =>
    simp only [moment, Function.iterate_one, gram_dot]
    exact dot_cs _ _ _
  | more n ih _ => simp only [moment_shift]; exact ih _ _

theorem logconvex_power (s : ℕ → ℕ) (h : ∀ n, s (n+1)^2 ≤ s n * s (n+2))
    {p : ℕ} (hp : 0 < p) : s 1 ^ p ≤ s 0 ^ (p-1) * s p := by
  have step : ∀ n, s 1 * s n ≤ s 0 * s (n+1) := by
    intro n
    induction n with
    | zero => exact (mul_comm _ _).le
    | succ n ih =>
      by_cases hn : s (n+1) = 0
      · simp [hn]
      apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
      calc
        _ = s 1 * s (n+1)^2 := by ring
        _ ≤ s 1 * (s n * s (n+2)) := Nat.mul_le_mul_left _ (h n)
        _ = s 1 * s n * s (n+2) := by ring
        _ ≤ s 0 * s (n+1) * s (n+2) := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [pow_succ, Nat.add_sub_cancel, ← Nat.sub_add_cancel hp, pow_succ (s 0)]
    calc
      _ ≤ s 0 ^ (p-1) * s p * s 1 := by
        simpa only [Nat.sub_add_cancel hp] using Nat.mul_le_mul_right (s 1) ih
      _ = s 0 ^ (p-1) * (s 1 * s p) := by ring
      _ ≤ s 0 ^ (p-1) * (s 0 * s (p+1)) := Nat.mul_le_mul_left _ (step p)
      _ = _ := by rw [Nat.sub_add_cancel hp]; ring

theorem energy_moment (A C : Finset F) {p : ℕ} (hp : 0 < p) :
    energy A C ^ p ≤ #C ^ (p-1) * ∑ z ∈ C, (gram A C)^[p] (fun _ => 1) z := by
  let e := fun _ : F => (1 : ℕ)
  let s := fun n => moment A C n e e
  have h : ∀ n, s (n+1)^2 ≤ s n * s (n+2) := by
    intro n
    unfold s
    rw [moment_shift]
    have h₁ : moment A C (n+1) e e = moment A C n e (gram A C e) := by
      simp only [moment, Function.iterate_succ_apply]
    rw [h₁]
    exact moment_cs _ _ _ _ _
  have h₁ : s 1 = energy A C := by
    simp only [s, moment, Function.iterate_one, gram_dot]
    simp only [energy, reps, dotN, sq, e]
  have h₀ : s 0 = #C := by simp [s, moment, dotN, e]
  have hh := logconvex_power s h hp
  rw [h₀, h₁] at hh
  simpa only [s, moment, e, dotN, one_mul] using hh

end Row19
