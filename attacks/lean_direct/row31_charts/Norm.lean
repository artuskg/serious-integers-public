import row31_charts.Reduction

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

open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
variable {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

/-- The logarithm of the norm of the actual integral value keeps all
archimedean multiplicities, including the small distinguished place. -/
def archSum (E : 𝓞 F) : ℝ :=
  ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (E : F))

theorem log_norm {E : 𝓞 F} (hn : E ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {E})) = archSum E := by
  have h : (Ideal.absNorm (Ideal.span {E}) : ℝ) =
      ∏ v : InfinitePlace F, v (E : F) ^ v.mult := by
    rw [Ideal.absNorm_span_singleton,InfinitePlace.prod_eq_abs_norm,
      ← Algebra.coe_norm_int,Nat.cast_natAbs,Rat.cast_abs,Rat.cast_intCast,Int.cast_abs]
  rw [h,Real.log_prod (f := fun v : InfinitePlace F => v (E : F) ^ v.mult) (fun v _ =>
    (pow_pos (InfinitePlace.pos_iff.mpr ((Subalgebra.coe_eq_zero _).not.mpr hn)) _).ne')]
  simp only [archSum,Real.log_pow]

theorem count_by_value (t : Solvers.Contact π D) (x : X.pt F)
    {E : 𝓞 F} (hn : E ≠ 0) (h : ∀ v : FinPlace F, t.hit x v → E ∈ v.asIdeal) :
    t.count x ≤ archSum E / Module.finrank ℚ F := by
  let I := Ideal.span ({E} : Set (𝓞 F))
  have hi : I ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hn
  have hd (v : FinPlace F) (hv : t.hit x v) : v.asIdeal ∣ I :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (h v hv))
  have hf : {v : FinPlace F | t.hit x v}.Finite := (Ideal.finite_factors hi).subset hd
  let S := hf.toFinset
  have hs (v : FinPlace F) : v ∈ S ↔ t.hit x v := hf.mem_toFinset
  have hv : (∏ v ∈ S, v.asIdeal) ∣ I :=
    Finset.prod_dvd_of_coprime
      (fun v _ w _ hne => Ideal.isCoprime_of_isMaximal (fun he => hne (HeightOneSpectrum.ext he)))
      (fun v h' => hd v ((hs v).mp h'))
  have hp (v : FinPlace F) : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have hprod := map_dvd Ideal.absNorm hv
  rw [map_prod] at hprod
  have hle : (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ (I.absNorm : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)) hprod
  have hlog := Real.log_le_log (Finset.prod_pos fun v _ => hp v) hle
  rw [Real.log_prod (fun v _ => (hp v).ne'),show Real.log I.absNorm = _ from log_norm hn] at hlog
  unfold Solvers.Contact.count
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro v hv'
    exact (hs v).mpr (by by_contra he; exact hv' (ite_eq_right he)))]
  exact div_le_div_of_nonneg_right ((Finset.sum_le_sum fun v hv' =>
    le_of_eq (ite_eq_left ((hs v).mp hv'))).trans hlog) (Nat.cast_nonneg _)

/-- Genuine homogeneous contact bound, with no assumed support on an
index. The value E may be exponentially large. -/
theorem count_homogeneous (t : Solvers.Homogeneous π D) (x : X.pt F)
    {u : Fin t.embedding.n → F} (hu : t.embedding.HasCoordinates x u)
    {p : MvPolynomial (Fin t.embedding.n) K} (hp : p ∈ t.equations)
    {a : F} {E : 𝓞 F} (hne : E ≠ 0)
    (he : (E : F) = a * p.eval₂ (π.pt x).toRingHom u)
    (hi : ∀ v : FinPlace F, v.comap (π.pt x).toRingHom ∉ t.S →
      (∀ i, v.valuation F (u i) ≤ 1) ∧
      ∀ i, v.valuation F (a * (π.pt x).toRingHom (p.coeff i)) ≤ 1) :
    Solvers.Contact.count (.inr t) x ≤ archSum E / Module.finrank ℚ F :=
  count_by_value _ x hne (fun _ hv => support_value hu hp hne he hi hv)

end Row31.Ladder
end
