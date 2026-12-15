import row31_charts.Sharp
import row31_charts.Test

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


variable {d : Datum} {k m : ℕ}

theorem Threat.narrow (h : Threat d k m) (hk : scale d ≤ k) (hm : price d < m) :
    Narrow d k m := by
  obtain ⟨s,β,Q,g,hv⟩ := h
  obtain ⟨w,hw,hc⟩ := narrow_gap g hk
  apply hc m hm
  rcases hv with hz | ⟨i,hi,he⟩
  · rw [hz,abs_zero]; exact (pow_pos hw.1 _).le
  · exact he.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sep_pos _).le)
      (hw.2.2.2 i hi) m)

theorem test_mono {l : ℕ} (h : k ≤ l) (ht : test d (l,m) = true) :
    test d (k,m) = true := by
  obtain ⟨s,β,Q,g,hv⟩ := (test_iff d l m).mp ht
  apply (test_iff d k m).mpr
  refine ⟨s,β,Q,g,hv.imp_right ?_⟩
  rintro ⟨i,hi,hi'⟩
  exact ⟨i,hi,hi'.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sep_pos _).le)
    (mul_le_mul_of_nonneg_left (sep_anti h) (norm_nonneg _)) m)⟩

/-- One open uniform bound. The matrix has a certified decision procedure,
and contains no number field, geometric object, or externally supplied code. -/
def Last : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧ ∀ d m, B d < m → test d (B d,m) = false

theorem separation_iff : Separation ↔ Last := by
  constructor
  · rintro ⟨B,hb,hh⟩
    let G := fun d => max (B d) (max (scale d) (price d))
    refine ⟨G,Primrec.nat_max.to_comp.comp hb
      (Primrec.nat_max.to_comp.comp scale_comp price_computable),?_⟩
    intro d m hm
    apply Bool.eq_false_iff.mpr
    intro ht
    have hk : scale d ≤ G d := (le_max_left _ _).trans (le_max_right _ _)
    have hp : price d ≤ G d := (le_max_right _ _).trans (le_max_right _ _)
    have hu : B d ≤ G d := le_max_left _ _
    exact hh d m (hu.trans_lt hm) (((test_iff _ _ _).mp ht).narrow hk (hp.trans_lt hm) |>.anti hu)
  · rintro ⟨B,hb,hh⟩
    exact ⟨B,hb,fun d m hm hn => Bool.false_ne_true ((hh d m hm).symm.trans
      ((test_iff _ _ _).mpr hn.2))⟩

theorem charts_iff_last : ArithmeticCharts ↔ Last := sharp.trans separation_iff

theorem excluded_test (h : ¬CheckP5.guard d) (z : ℕ × ℕ) : test d z = false := by
  simp [test,Bool.eq_false_iff.mpr (mt (valid_iff d).mp h)]

theorem no_tail_test {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : Presented d β Q) (he : subIndices β = ∅) :
    test d (k,m) = true ↔ value d m = 0 := by
  rw [test_iff]
  constructor
  · rintro ⟨_,γ,R,g,hv⟩
    have hz : dominantPart β Q m m = 0 := by
      rw [part_eq h g]
      rcases hv with hz | ⟨j,hj,_⟩
      · exact hz
      obtain ⟨e,he'⟩ := same_form h g
      obtain ⟨i,rfl⟩ := e.surjective j
      have hu : i ∈ subIndices β := by
        simpa only [subIndices,dominantIndices,Finset.mem_sdiff,Finset.mem_filter,
          Finset.mem_univ,(he' i).1,same_radius h g] using hj
      rw [he] at hu
      exact (Finset.notMem_empty _ hu).elim
    rw [exact_value h he] at hz
    exact_mod_cast hz
  · intro hz
    exact ⟨s,β,Q,h,.inl (by rw [exact_value h he,hz,Int.cast_zero])⟩

end Row31.Ladder
end
