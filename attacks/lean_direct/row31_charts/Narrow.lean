import row31_charts.Integral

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


variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {k l m : ℕ}

/-- A late visit at a scale forced by a lower row, or an exact zero.
No real-valued tolerance has to be guessed in this predicate. -/
def Narrow (d : Datum) (k m : ℕ) : Prop :=
  Restricted d m ∧ ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    Presented d β Q ∧ (dominantPart β Q m m = 0 ∨
      ∃ i ∈ subIndices β, |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m)

lemma sep_anti (h : k ≤ l) : sep l ≤ sep k :=
  add_le_add_right (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)) _

lemma Narrow.anti (h : k ≤ l) (hn : Narrow d l m) : Narrow d k m := by
  obtain ⟨hr,s,β,Q,hp,he⟩ := hn
  refine ⟨hr,s,β,Q,hp,he.imp_right ?_⟩
  rintro ⟨i,hi,hi'⟩
  exact ⟨i,hi,hi'.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sep_pos _).le)
    (mul_le_mul_of_nonneg_left (sep_anti h) (norm_nonneg _)) m)⟩

theorem narrow_gap (h : Presented d β Q) (hk : scale d ≤ k) :
    ∃ w : ℝ, Gap β Q (price d,k) w ∧
      ∀ m : ℕ, price d < m → |dominantPart β Q m m| ≤ w^m → Narrow d k m := by
  obtain ⟨w,hw,hc⟩ := restrict_gap h
  have ha (i) (hi : i ∈ subIndices β) : ‖β i‖ * sep k ≤ w :=
    (mul_le_mul_of_nonneg_left (sep_anti hk) (norm_nonneg _)).trans (hw.2.2.2 _ hi)
  by_cases he : (subIndices β).Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (subIndices β) (fun j => ‖β j‖) he
    have hp := mul_pos (norm_pos_iff.mpr ((sampled h).2.2.1 i)) (sep_pos k)
    have hu := ha i hi
    refine ⟨_,⟨hp,hu.trans_lt hw.2.1,hw.2.2.1,fun j hj =>
      mul_le_mul_of_nonneg_right (hm j hj) (sep_pos _).le⟩,fun m hl hs => ?_⟩
    exact ⟨hc m hl (hs.trans (pow_le_pow_left₀ hp.le hu m)),s,β,Q,h,.inr ⟨i,hi,hs⟩⟩
  · have hz := Finset.not_nonempty_iff_eq_empty.mp he
    refine ⟨w,⟨hw.1,hw.2.1,hw.2.2.1,ha⟩,fun m hl hs => ?_⟩
    have hr := hc m hl hs
    exact ⟨hr,s,β,Q,h,.inl (by rw [exact_value h hz,hr.2 _ _ _ h hz,Int.cast_zero])⟩

/-- The same integer controls the cutoff and the relative gap. The
only quantified output of the algorithm is one natural per datum. -/
def Separation : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧ ∀ d m, B d < m → ¬ Narrow d (B d) m

end Row31.Ladder
end
