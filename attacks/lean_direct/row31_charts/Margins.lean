import row31_charts.Payment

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

variable {P : Solvers.Problem} {p : Patch P.π} {α : P.K} {q : Request}

/-- A linear margin after the actual truncated count, discriminant and
error height. No special assumption on contact support is built in. -/
def Margin (P : Solvers.Problem) (Z : Set P.X) (k b m : ℕ) : Prop :=
  ∃ u : Lift P, supp u.x.val ∉ Z ∧
    expense u + (m : ℝ) / ((k : ℝ) + 1) ≤ revenue u + b

theorem Paid.margin {Z : Set P.X} {k b m : ℕ} (h : Paid P Z k b m) : Margin P Z k b m := by
  obtain ⟨u,hu,N,hn,hs,hv⟩ := h
  exact ⟨u,hu,(add_le_add_left (count_radical _ _ hn hs) _).trans hv⟩

theorem margin_excess (hq : Realization q P α p) (h : Poly) {C : ℤ} {k b m : ℕ}
    (hm : limit k b C ≤ m) (hh : Margin P (P.exception α p h) k b m) :
    Excess P (P.exception α p h) C := by
  obtain ⟨u,hu,hv⟩ := hh
  exact (excess_iff hq h C).mpr ⟨u,hu,by linarith only [limit_strict hm,hv]⟩

/-- For any computable budget, use the already-correct first page
inequality as many times as its nonnegative weight allows. -/
theorem margin_after {P₀ : Solvers.Problem} {Z₀ : Set P₀.X} {Z : Set P.X}
    {C₀ : ℤ} (hc : P₀.Correct Z₀ C₀) (a : Lift P₀) (ha : supp a.x.val ∉ Z₀)
    {r : ℝ} (hr : 0 ≤ r) {k b m : ℕ} (u : Lift P) (hu : supp u.x.val ∉ Z)
    {R : ℝ} (he : expense u ≤ R)
    (h : r * (expense a + C₀) + R + (m : ℝ)/((k : ℝ)+1) ≤
      r * revenue a + revenue u + b) : Margin P Z k b m := by
  have h₀ := (hc a.x ha a.off a.field (a.degree.trans P₀.degree_pos)).2 a.y a.maps
  have hv : revenue a ≤ expense a + C₀ := by unfold revenue expense; linarith only [h₀]
  exact ⟨u,hu,by linarith only [h,he,mul_le_mul_of_nonneg_left hv hr]⟩

end Row31.Ladder
end
