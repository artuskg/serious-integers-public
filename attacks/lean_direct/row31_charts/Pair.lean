import row31_charts.Bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


open SkolemPositivity.Arithmetic.Roth.Subspace
variable {d : Datum} {β : Fin 2 → ℂ} {Q : Fin 2 → ℂ[X]}

theorem ratio_free (h : Presented d β Q) {i j : Fin 2} (hne : i ≠ j) {n : ℤ}
    (he : (β i / β j) ^ n = 1) : n = 0 := by
  by_contra hn
  have hf := isOfFinOrder_iff_zpow_eq_one.mpr ⟨n,hn,he⟩
  obtain ⟨l,hl,he'⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  obtain ⟨_,_,_,_,_,hu,_,_,hq,_⟩ := h
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hq.2.1 j))] at he'
  exact hne (power_injective hu hq hl he')

/-- For equal polynomials the moving fibre contains the opposite
configuration for *either* choice of reference and for every real x. -/
theorem pair_fibre (h : Presented d β Q) (hd : dominantIndices β = Finset.univ)
    (hq : Q 0 = Q 1) (b : Fin 2) (x : ℝ) : (fibre d β Q b x).Nonempty := by
  let z : Fin 2 → ℂ := fun i => if i = b then 1 else -1
  refine ⟨z,⟨fun i => by unfold z; split <;> simp,?_⟩,?_⟩
  · intro e _ he
    have hn := (sampled h).2.2.1
    fin_cases b
    · simp [Walk.mono,Fin.prod_univ_two,phases,hd,div_self (hn 0)] at he
      have hz := ratio_free h (i := 1) (j := 0) (by decide) he
      simp [Walk.mono,Fin.prod_univ_two,z,hz]
    · simp [Walk.mono,Fin.prod_univ_two,phases,hd,div_self (hn 1)] at he
      have hz := ratio_free h (i := 0) (j := 1) (by decide) he
      simp [Walk.mono,Fin.prod_univ_two,z,hz]
  · fin_cases b <;> simp [form,hd,Fin.sum_univ_two,z,hq]

theorem pair_live (h : Presented d β Q) (hd : dominantIndices β = Finset.univ)
    (hq : Q 0 = Q 1) : live d = true := by
  obtain ⟨t,γ,R,b,g,_,_,ht⟩ := exponent_spec (presented_iff.mp h).1
  obtain ⟨e,he⟩ := same_form h g
  have hc : 2 = t := by simpa using Fintype.card_congr e
  subst t
  have hg : dominantIndices γ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have hh : j ∈ dominantIndices β := by rw [hd]; simp
    simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,
      (he j).1,same_radius h g] using hh
  have heq (i : Fin 2) : R i = Q 0 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← (he j).2]
    fin_cases j
    · rfl
    · exact hq.symm
  exact (ht _ le_rfl).mp (pair_fibre g hg ((heq 0).trans (heq 1).symm) b _)

theorem pair_test (h : Presented d β Q) (hd : dominantIndices β = Finset.univ)
    (hq : Q 0 = Q 1) (k m : ℕ) :
    test d (k,m) = true ↔ (Q 0).eval (m : ℂ) = 0 := by
  rw [no_tail_test h (by simp [subIndices,hd])]
  have hn : β 0 ^ m + β 1 ^ m ≠ 0 := by
    by_cases hz : m = 0
    · simp [hz]
    intro he
    obtain ⟨_,_,_,_,_,hu,_,_,hf,_⟩ := h
    have hp : β 0 ^ (m*2) = β 1 ^ (m*2) := by
      rw [pow_mul,pow_mul,eq_neg_of_add_eq_zero_left he,neg_sq]
    exact (by decide : (0 : Fin 2) ≠ 1) (power_injective hu hf (n := m*2) (by omega) hp)
  obtain ⟨_,_,_,_,_,hu,_,rfl,hf,_⟩ := h
  rw [value_dataOf hu.1,← Int.cast_eq_zero (α := ℂ),hf.2.2.2,expPolySum,
    Fin.sum_univ_two,← hq,← mul_add,mul_eq_zero,or_iff_left hn]

end Row31.Ladder
end
