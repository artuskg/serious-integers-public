import row19_core.Decoder

/-! From relaxed shifts and popular marks to (D) and the strict archive product inequality. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19
variable {F : Type} [Field F] {A C : Finset F} {s h M N n : ℕ}

omit [Field F] in
theorem popular_core (hs : 0 < s) (Q : Fin s → F → Prop)
    [∀ i, DecidablePred (fun x => ¬ Q i x)]
    (few : ∀ i, 4*s * #{x ∈ A | ¬ Q i x} < #A) :
    ∃ V ⊆ A, 3 * #A < 4 * #V ∧ ∀ x ∈ V, ∀ i, Q i x := by
  let B := fun i => A.filter fun x => ¬ Q i x
  let E := univ.biUnion B
  have es : E ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  have bound : 4 * #E < #A := by
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    calc
      _ = 4*s * #E := by ring
      _ ≤ 4*s * ∑ i, #(B i) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i, 4*s * #(B i) := mul_sum _ _ _
      _ < ∑ _i : Fin s, #A := sum_lt_sum_of_nonempty ⟨⟨0,hs⟩,mem_univ _⟩ (fun i _ => few i)
      _ = _ := by simp
  refine ⟨A \ E, sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card es; omega
  intro x hx i
  by_contra h
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩⟩)

set_option maxHeartbeats 1400000 in
theorem marks_decoder (hc : C.Nonempty) (hz : 0 ∉ C) (hs : 0 < s)
    (ν : F → Fin s → ℤ) (pop : Fin s → Finset ℤ) (marks plus : Fin s → F → Finset ℤ)
    (hpop : ∀ i, #(pop i) ≤ 8*s*h^2*M^2) (hplus : ∀ i x, x ∈ A → #(plus i x) ≤ M)
    (few : ∀ i, 4*s * #{x ∈ A | ¬ ∃ j ∈ pop i, j ∈ marks i x} < #A)
    (shift : ∀ x ∈ A, ∀ z ∈ C, ∀ y ∈ A, ∀ w ∈ C, x*z = y*w →
      ∀ i, ∀ j ∈ marks i y, ∃ k ∈ plus i x, ν w i = ν z i + k - j)
    (r : F → ℕ) (hr : ∀ z ∈ C, ∀ i, #(compatibleBin A C ν z i) ≤ r z)
    (price : 8 * (((8*s*h^2*M^3)^s * ∑ z ∈ C, r z : ℕ) : ℝ) ≤
      #C * (N : ℝ)^(1 / ((n : ℝ)+1))) (hn : 0 < N) :
    (#A * #C : ℝ) * (N : ℝ)^(-(1 / ((n : ℝ)+1))) < #(A*C) ∧
      2 * #(bad A C ((N : ℝ)^(1 / ((n : ℝ)+1)))) < #A := by
  obtain ⟨V,hv,hbig,hit⟩ := popular_core (A := A) hs (fun i x => ∃ j ∈ pop i, j ∈ marks i x) few
  have cand : Candidates A C V ν ((8*s*h^2*M^3)^s) := by
    intro x hx z hz'
    let D := fun i => (plus i x ×ˢ pop i).image (fun p => ν z i + p.1 - p.2)
    refine ⟨Fintype.piFinset D, ?_, ?_⟩
    · rw [Fintype.card_piFinset]
      calc
        _ ≤ ∏ _i : Fin s, (8*s*h^2*M^3) := by
          apply prod_le_prod
          intro i _
          apply card_image_le.trans
          rw [card_product]
          exact (Nat.mul_le_mul (hplus i x hx) (hpop i)).trans (by apply le_of_eq; ring)
        _ = _ := by simp
    · intro y hy w hw he
      apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨j,hj,hm⟩ := hit y hy i
      obtain ⟨k,hk,heq⟩ := shift x hx z hz' y (hv hy) w hw he i j hm
      exact mem_image.mpr ⟨(k,j),mem_product.mpr ⟨hk,hj⟩,heq.symm⟩
  obtain ⟨prod,bad'⟩ := decoder hc hz hv hbig cand hr price
  refine ⟨?_,bad'⟩
  let X := (N : ℝ)^(1 / ((n : ℝ)+1))
  let R := (8*s*h^2*M^3)^s * ∑ z ∈ C, r z
  have he : 3 * (#A : ℝ) * (#C : ℝ)^2 < 4 * (#(A*C) : ℝ) * R := by exact_mod_cast prod
  have hc' : (0 : ℝ) < #C := by exact_mod_cast card_pos.mpr hc
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hc'.le
  have hp : 8 * (R : ℝ) ≤ #C * X := price
  have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) #(A*C))
  change (#A : ℝ) * #C * #C < #(A*C) * X * #C
  linarith only [he, hh, show (0 : ℝ) ≤ #A * (#C : ℝ)^2 by positivity]
end Row19
