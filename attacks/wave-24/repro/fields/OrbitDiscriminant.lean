import CyclicOrbit

noncomputable section
open NumberField Module
open scoped nonZeroDivisors
namespace CubicFields.Rotation
variable {K : Type} [Field K] [NumberField K] (r : Rotation K)

private theorem integral_discr (hd : finrank ℚ K = 3) {x : K} (hi : IsIntegral ℤ x)
    (gen : ∀ y : K, IsIntegral ℤ y → ∃ a b c : ℤ, y = a + b*x + c*r.s x) :
    Algebra.discr ℚ ![1, x, r.s x] = (discr K : ℚ) := by
  let f := algebraMap (𝓞 K) K
  obtain ⟨u, hu⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp hi
  obtain ⟨v, hv⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hi.map r.s)
  let w : Fin 3 → 𝓞 K := ![1, u, v]
  have span : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro z _
    obtain ⟨a, b, c, he⟩ := gen (f z) (IsIntegralClosure.isIntegral_iff.mpr ⟨z, rfl⟩)
    have hz : z = a • w 0 + b • w 1 + c • w 2 := by
      apply IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K
      change f z = f (a • (1 : 𝓞 K) + b • u + c • v)
      simp only [zsmul_eq_mul, mul_one, map_add, map_mul, map_intCast, f, hu, hv]
      exact he
    rw [hz]
    have mem (i : Fin 3) : w i ∈ Submodule.span ℤ (Set.range w) :=
      Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem 0))
      (Submodule.smul_mem _ _ (mem 1))) (Submodule.smul_mem _ _ (mem 2))
  have hc : Fintype.card (Fin 3) = finrank ℤ (𝓞 K) := by
    rw [Fintype.card_fin, RingOfIntegers.rank, hd]
  let B := Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank span hc) span
  have hb : ⇑(Basis.localizationLocalization ℚ ℤ⁰ K B) = ![1, x, r.s x] := by
    funext i
    rw [Basis.localizationLocalization_apply]
    unfold B
    rw [Basis.mk_apply]
    fin_cases i
    · exact map_one f
    · exact hu
    · exact hv
  rw [← hb, Algebra.discr_localizationLocalization, NumberField.discr_eq_discr]
  simp

private theorem three_embeddings (hd : finrank ℚ K = 3)
    (j : K →ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ e : Fin 3 ≃ (K →ₐ[ℚ] AlgebraicClosure ℚ), ∀ t : K,
      e 0 t = j t ∧ e 1 t = j (r.s t) ∧ e 2 t = j (r.s (r.s t)) := by
  classical
  let f : Fin 3 → (K →ₐ[ℚ] AlgebraicClosure ℚ) :=
    ![j, j.comp r.s.toAlgHom, (j.comp r.s.toAlgHom).comp r.s.toAlgHom]
  obtain ⟨t, ht⟩ := r.moves
  have h01 : f 0 ≠ f 1 := fun h => ht (j.injective (DFunLike.congr_fun h t).symm)
  have h12 : f 1 ≠ f 2 := fun h =>
    ht (r.s.injective (j.injective (DFunLike.congr_fun h t).symm))
  have h02 : f 0 ≠ f 2 := by
    intro h
    have e : t = r.s (r.s t) := j.injective (DFunLike.congr_fun h t)
    exact ht ((congrArg r.s e).trans (r.cube t))
  have hinj : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      first | exact fun _ => rfl | exact fun h => (h01 h).elim |
        exact fun h => (h12 h).elim | exact fun h => (h02 h).elim |
        exact fun h => (h01 h.symm).elim | exact fun h => (h12 h.symm).elim |
        exact fun h => (h02 h.symm).elim
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, AlgHom.card, hd]⟩
  exact ⟨Equiv.ofBijective f bij, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The maximal-order discriminant is exactly the square of the orbit area. -/
theorem area_discr (hd : finrank ℚ K = 3) {x : K} {m : ℤ} (hi : IsIntegral ℤ x)
    (hm : (m : K) = r.area x)
    (gen : ∀ y : K, IsIntegral ℤ y → ∃ a b c : ℤ, y = a + b*x + c*r.s x) :
    discr K = m^2 := by
  let j : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨e, he⟩ := r.three_embeddings hd j
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ
    (AlgebraicClosure ℚ) ![1, x, r.s x] e
  rw [r.integral_discr hd hi gen, Matrix.det_fin_three] at h
  have eval (a b : Fin 3) :
      Algebra.embeddingsMatrixReindex ℚ (AlgebraicClosure ℚ) ![1, x, r.s x] e a b =
        e b (![1, x, r.s x] a) := rfl
  have hx : (discr K : AlgebraicClosure ℚ) = (j (r.area x)) ^ 2 := by
    have ev2 : (![1, x, r.s x] : Fin 3 → K) 2 = r.s x := rfl
    simp only [eval, Matrix.cons_val_zero, Matrix.cons_val_one, ev2,
      map_one, (he x).1, (he x).2.1, (he x).2.2, (he (r.s x)).1, (he (r.s x)).2.1,
      (he (r.s x)).2.2, r.cube, map_intCast] at h
    rw [h]
    simp only [area, diff, map_add, map_mul, map_sub, map_pow]
    ring
  rw [← hm, map_intCast] at hx
  exact_mod_cast hx

end CubicFields.Rotation
