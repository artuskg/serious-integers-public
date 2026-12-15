import row31_charts.Seed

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

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {b : Fin s}
    {v u : ℕ → ℝ} {p : Pattern} {off : ℕ}

/-- In the absence of lower-modulus rows it suffices to cover exact
integer zeros. This is stronger than testing for smallness alone. -/
def Restricted (d : Datum) (m : ℕ) : Prop :=
  Small d m ∧ ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    Presented d β Q → subIndices β = ∅ → value d m = 0

theorem exact_value (h : Presented d β Q) (he : subIndices β = ∅) (m : ℕ) :
    dominantPart β Q m m = (value d m : ℝ) := by
  have hd : dominantIndices β = Finset.univ :=
    Finset.eq_univ_of_forall fun i => by
      by_contra hn
      have : i ∈ subIndices β := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
      rw [he] at this
      exact Finset.notMem_empty _ this
  obtain ⟨k,H,a,u,r,hu,_,rfl,hf,_⟩ := h
  rw [dominantPart,hd,value_dataOf hu.1,← Complex.intCast_re,hf.2.2.2]
  simp only [expPolySum,Complex.ofReal_natCast]

theorem restrict_gap (h : Presented d β Q) :
    ∃ w : ℝ, Gap β Q (price d,scale d) w ∧
      ∀ m : ℕ, price d < m → |dominantPart β Q m m| ≤ w^m → Restricted d m := by
  let r := dominantModulus β / sep (scale d)
  have hg : Gap β Q (price d,scale d) r :=
    gap_spec h (by unfold price cut; omega)
  by_cases he : ∃ (t : ℕ) (γ : Fin t → ℂ) (R : Fin t → ℂ[X]), Presented d γ R ∧ subIndices γ = ∅
  · obtain ⟨t,γ,R,hg',he⟩ := he
    have hs : subIndices β = ∅ := by
      obtain ⟨e,he'⟩ := same_form h hg'
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hm : e i ∈ subIndices γ := by
        simpa only [subIndices,dominantIndices,Finset.mem_sdiff,Finset.mem_filter,
          Finset.mem_univ,(he' i).1,same_radius h hg'] using hi
      rw [he] at hm
      exact Finset.notMem_empty _ hm
    let w := min r (1/2)
    have hw : 0 < w := lt_min hg.1 (by norm_num)
    refine ⟨w,⟨hw,lt_of_le_of_lt (min_le_left _ _) hg.2.1,hg.2.2.1,?_⟩,?_⟩
    · simp [hs]
    intro m hm hl
    refine ⟨⟨hm,s,β,Q,h,hl.trans (pow_le_pow_left₀ hw.le (min_le_left _ _) _)⟩,
      fun _ _ _ _ _ => ?_⟩
    rw [exact_value h hs] at hl
    have hv : w < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hz := hl.trans_lt (pow_lt_one₀ hw.le hv ((price_pos d).trans hm).ne')
    by_contra hn
    have ha := abs_pos.mpr hn
    have hb : (1 : ℤ) ≤ |value d m| := by omega
    exact hz.not_ge (by exact_mod_cast hb)
  · exact ⟨r,hg,fun m hm hv => ⟨⟨hm,s,β,Q,h,hv⟩,fun t γ R hγ hR =>
      (he ⟨t,γ,R,hγ,hR⟩).elim⟩⟩

/-- A single dominant base never goes to geometry, even with arbitrarily
many lower-modulus rows. The polynomial may have earlier real zeros. -/
theorem singleton_clear (h : Presented d β Q) (hs : dominantIndices β = {b}) :
    live d = false := by
  apply Bool.eq_false_iff.mpr
  intro hl
  obtain ⟨_,γ,R,c,g,_,ht,_⟩ := persistent hl
  obtain ⟨e,he⟩ := same_form h g
  have hd : dominantIndices γ = {e b} := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Finset.mem_singleton,e.injective.eq_iff,← Finset.mem_singleton,← hs]
    simp only [dominantIndices,Finset.mem_filter,Finset.mem_univ,(he j).1,same_radius h g]
  have hr : R (e b) ≠ 0 := (sampled g).2.2.2.1 _
  obtain ⟨M,hM⟩ := ((R (e b)).roots.toFinset.finite_toSet.image Complex.re).bddAbove
  let x : ℝ := max (exponent d : ℝ) (M+1)
  obtain ⟨z,hz,hf⟩ := ht x (le_max_left _ _)
  have hn : z (e b) ≠ 0 := norm_ne_zero_iff.mp ((hz.1 _).trans_ne one_ne_zero)
  rw [form,hd,Finset.sum_singleton] at hf
  have hx : (x : ℂ) ∈ (R (e b)).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hr).mpr ((mul_eq_zero.mp hf).resolve_right hn))
  have : x ≤ M := hM ⟨_,hx,Complex.ofReal_re _⟩
  exact (lt_add_one M).not_ge ((le_max_right _ _).trans this)

theorem excluded {d : Datum} (h : ¬ CheckP5.guard d) : (seed d).2 = [] := by
  have hv := Bool.eq_false_iff.mpr (mt (valid_iff d).mp h)
  simp [seed,seedWith,live,hv]

end Row31.Ladder
end
