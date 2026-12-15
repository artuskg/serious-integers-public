import row31_charts.Saving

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
open Phase
open scoped Classical

variable {P : Solvers.Problem} {d : Datum} {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → Polynomial ℂ} {m b : ℕ}

def Lift.down (u : Lift P) : P.X.pt u.field.F := ⟨u.field.desc.val⟩

/-- A sufficient pointwise estimate for one nonzero dominant value.
All local hypotheses concern representatives and values, not the truth
of the EV inequality. The reserve b is set before testing m. -/
theorem homogeneous_margin (g : Presented d β Q) (hs : Small d m)
    {Z : Set P.X} (u : Lift P) (hu : supp u.x.val ∉ Z)
    (t : Solvers.Homogeneous P.π P.D.support) (ht : P.contact = .inr t)
    {z : Fin t.embedding.n → u.field.F} (hz : t.embedding.HasCoordinates u.down z)
    {p : MvPolynomial (Fin t.embedding.n) P.K} (hp : p ∈ t.equations)
    {a : u.field.F} {E : 𝓞 u.field.F} (hn : E ≠ 0)
    (he : (E : u.field.F) = a * p.eval₂ (P.π.pt u.down).toRingHom z)
    (hi : ∀ w : FinPlace u.field.F, w.comap (P.π.pt u.down).toRingHom ∉ t.S →
      (∀ i, w.valuation u.field.F (z i) ≤ 1) ∧
      ∀ i, w.valuation u.field.F (a * (P.π.pt u.down).toRingHom (p.coeff i)) ≤ 1)
    (v : InfinitePlace u.field.F) {A : ℝ} (ha : 0 < A)
    (hv : v (E : u.field.F) ≤ A * |dominantPart β Q m m|)
    (hb : (v.mult : ℝ) * (Real.log A + m * Real.log (dominantModulus β)) + others E v ≤
      (Module.finrank ℚ P.K : ℝ) * (revenue u + b) + (m : ℝ) / ((scale d : ℝ)+2) / 2) :
    Margin P Z (slope (scale d) (Module.finrank ℚ P.K)) b m := by
  obtain ⟨_,_,_,_,g',hg⟩ := hs
  rw [part_eq g g'] at hv
  rw [same_radius g g'] at hb
  refine margin_of_saving u hu hn v (rho_pos (sampled g').1 (sampled g').2.2.1) ha
    (hv.trans (mul_le_mul_of_nonneg_left hg ha.le)) ?_ hb
  change P.contact.count u.down ≤ _
  rw [ht]
  exact count_homogeneous t u.down hz hp hn he hi

end Row31.Ladder
end
