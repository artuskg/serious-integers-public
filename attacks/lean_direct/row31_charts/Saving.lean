import row31_charts.Norm
import row31_charts.Margins
import row31_charts.Seed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped Classical

lemma log_sep (T : ℕ) : 1 / ((T : ℝ)+2) ≤ Real.log (sep T) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (sep_pos T))
  have he : sep T = ((T : ℝ)+2)/((T : ℝ)+1) := by unfold sep; field_simp; ring
  rw [he,inv_div]
  apply le_of_eq
  field_simp
  ring

/-- Archimedean saving on a small *nonzero* value. No group of finite
primes has been removed from the count on this account. -/
theorem log_saving {T m : ℕ} {ρ A x : ℝ} (hr : 0 < ρ) (ha : 0 < A) (hx : 0 < x)
    (h : x ≤ A * (ρ / sep T)^m) :
    Real.log x + (m : ℝ) / ((T : ℝ)+2) ≤ Real.log A + m * Real.log ρ := by
  have hs := sep_pos T
  have hu := Real.log_le_log hx h
  rw [Real.log_mul ha.ne' (by positivity), Real.log_pow, Real.log_div hr.ne' hs.ne'] at hu
  rw [div_eq_mul_one_div (m : ℝ)]
  linarith only [hu,mul_le_mul_of_nonneg_left (log_sep T) (Nat.cast_nonneg m)]

variable {F : Type} [Field F] [NumberField F]

def others (E : 𝓞 F) (v : InfinitePlace F) : ℝ :=
  ∑ w ∈ Finset.univ.erase v, (w.mult : ℝ) * Real.log (w (E : F))

theorem save_one {E : 𝓞 F} (hn : E ≠ 0) (v : InfinitePlace F)
    {T m : ℕ} {ρ A : ℝ} (hr : 0 < ρ) (ha : 0 < A) (h : v (E : F) ≤ A * (ρ / sep T)^m) :
    archSum E + (m : ℝ) / ((T : ℝ)+2) ≤
      (v.mult : ℝ) * (Real.log A + m * Real.log ρ) + others E v := by
  have hx := log_saving hr ha (InfinitePlace.pos_iff.mpr ((Subalgebra.coe_eq_zero _).not.mpr hn)) h
  have hp : (1 : ℝ) ≤ v.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := v))
  unfold archSum others
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  rw [add_right_comm]
  apply add_le_add_left
  have hh := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg v.mult)
  rw [mul_add] at hh
  exact (add_le_add_right (le_mul_of_one_le_left (by positivity) hp) _).trans hh

variable {P : Solvers.Problem}

lemma Lift.field_rank (u : Lift P) : Module.finrank ℚ u.field.F = Module.finrank ℚ P.K := by
  rw [← Module.finrank_mul_finrank ℚ P.K u.field.F,
    le_antisymm u.degree (Module.finrank_pos (R := P.K) (M := u.field.F)),mul_one]

/-- The exponent in the reply price is constant on the page. -/
def slope (T D : ℕ) := 2 * (T+2) * D - 1

lemma split_saving (T m D : ℕ) (hd : 0 < D) :
    (D : ℝ) * ((m : ℝ)/((slope T D : ℝ)+1)) = (m : ℝ) / ((T : ℝ)+2) / 2 := by
  have he : slope T D + 1 = 2 * (T+2) * D := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,he]
  push_cast
  field_simp

/-- Half of the saving can pay for height errors. All other archimedean
contributions and the divisor degree remain in the comparison. -/
theorem margin_of_saving {Z : Set P.X} {b T m : ℕ}
    (u : Lift P) (hu : supp u.x.val ∉ Z)
    {E : 𝓞 u.field.F} (hn : E ≠ 0) (v : InfinitePlace u.field.F)
    {ρ A : ℝ} (hr : 0 < ρ) (ha : 0 < A)
    (hs : v (E : u.field.F) ≤ A * (ρ / sep T)^m)
    (he : expense u ≤ archSum E / Module.finrank ℚ u.field.F)
    (hb : (v.mult : ℝ) * (Real.log A + m * Real.log ρ) + others E v ≤
      (Module.finrank ℚ P.K : ℝ) * (revenue u + b) + (m : ℝ) / ((T : ℝ)+2) / 2) :
    Margin P Z (slope T (Module.finrank ℚ P.K)) b m := by
  have hd := Module.finrank_pos (R := ℚ) (M := P.K)
  have hp : 0 < (Module.finrank ℚ P.K : ℝ) := by exact_mod_cast hd
  rw [u.field_rank,le_div_iff₀ hp] at he
  refine ⟨u,hu,(mul_le_mul_iff_right₀ hp).mp ?_⟩
  rw [mul_add,split_saving _ _ _ hd]
  linarith only [he,save_one hn v hr ha hs,hb]

end Row31.Ladder
end
