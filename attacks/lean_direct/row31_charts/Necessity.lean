import row31_charts.Narrow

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


open OAI.NumberTheory.EffectiveVojta

/-- A bound for the sharper residual is necessary even if the original
chart strategy uses a different seed, gap, rank, coding and list of roots. -/
theorem necessary (h : ArithmeticCharts) : Separation := by
  obtain ⟨seed,valid,rank,hit,ask,respond,hs,ha,hr,hi,ht⟩ := h
  obtain ⟨f,hf,hu⟩ := (Solvers.solve_correct : EVSpec)
  let step := expandEV f ask respond
  have hstep : Partrec step := expand_partrec hf ha hr
  have localStep (n : ℕ) (hn : valid n) : ∃ t ∈ step n,
      (∀ j ∈ t.2, valid j ∧ rank j < rank n) ∧
      ∀ m, t.1 ≤ m → hit n m → ∃ j ∈ t.2, hit j m := by
    obtain ⟨q,hq,P,α,p,hh,handle⟩ := ht n hn
    obtain ⟨e,C,he,hC,hs'⟩ :=
      hu _ P α ((encoded_iff q P α p hh.1).mpr hh)
    obtain ⟨_,hcl,hproper,hcorrect⟩ := cut_singleton hh.1 hs'
    obtain ⟨t,ht',drop,preserve,cover⟩ := handle e.2 C hC hcl hproper
    refine ⟨t,Part.mem_bind hq (Part.mem_bind he ht'),fun i h =>
      ⟨preserve hcorrect i h,drop i h⟩,?_⟩
    exact fun m hm hhit => (cover m hm hhit).resolve_right (no_excess hcorrect)
  let start (d : Datum) := (max (seed d).1.1 (seed d).1.2,(seed d).2)
  have hc : Computable start :=
    (Primrec.nat_max.to_comp.comp (Computable.fst.comp (Computable.fst.comp hs))
      (Computable.snd.comp (Computable.fst.comp hs))).pair (Computable.snd.comp hs)
  have term (d : Datum) := walk_total valid rank localStep (seed d).2 (hi.1 d) (start d).1
  choose B hb hb' hmiss using term
  refine ⟨B,((walk_partrec hstep).comp hc).of_eq_tot hb,?_⟩
  rintro d m hm ⟨_,s,β,Q,hp,hv⟩
  obtain ⟨w,hw,hh⟩ := hi.2 d s β Q hp
  have h₁ : (seed d).1.1 ≤ B d := (le_max_left _ _).trans (hb' d)
  have h₂ : (seed d).1.2 ≤ B d := (le_max_right _ _).trans (hb' d)
  have hsml : |dominantPart β Q m m| ≤ w^m := by
    rcases hv with hz | ⟨i,hj,hi'⟩
    · rw [hz,abs_zero]; exact (pow_pos hw.1 _).le
    · exact hi'.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sep_pos _).le)
        ((mul_le_mul_of_nonneg_left (sep_anti h₂) (norm_nonneg _)).trans (hw.2.2.2 _ hj)) _)
  obtain ⟨j,hj,hj'⟩ := hh m (h₁.trans_lt hm) hsml
  exact hmiss d j hj m hm.le hj'

end Row31.Ladder
end
