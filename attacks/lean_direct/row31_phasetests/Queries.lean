import row31_phasetests.Height
import row31_phasetests.Critical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000

/-! Semantic specifications for five closed queries. The guard is executed
separately. Each query binds the finite presentation afresh, including the
choice of reference. There is no algebraic parameter shared between queries. -/
noncomputable section
namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial

variable {s t : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {γ : Fin t → ℂ} {R : Fin t → ℂ[X]} {d : Datum}

lemma part_eq (h : Presented d β Q) (g : Presented d γ R) :
    dominantPart β Q = dominantPart γ R := by
  obtain ⟨e,he⟩ := same_form h g
  have hr : dominantModulus β = dominantModulus γ := by
    unfold dominantModulus
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [(he i).1]
      exact Finset.le_sup (f := fun j => ‖γ j‖₊) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro j _
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [← (he i).1]
      exact Finset.le_sup (f := fun a => ‖β a‖₊) (Finset.mem_univ _)
  funext x m
  unfold dominantPart
  congr 1
  apply Finset.sum_equiv e
  · intro i
    simp only [dominantIndices,Finset.mem_filter,Finset.mem_univ,true_and,(he i).1,hr]
  · intro i _
    rw [(he i).1,(he i).2]

def Ref (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) : Prop :=
  b ∈ dominantIndices β ∧ β b = (dominantModulus β : ℂ) ∧
    0 < ((Q b).coeff (dominantDegree β Q)).re

def linearTest (β : Fin s → ℂ) (c w : Fin s → ℂ) : ℝ :=
  (∑ i ∈ dominantIndices β, c i * w i).re

lemma linear_iff (h : Presented d β Q) {b : Fin s} (hb : Ref β Q b)
    (c : Fin s → ℂ) :
    (∀ w, Admissible (phases β b) (radius d s) w → 0 ≤ linearTest β c w) ↔
    ∀ m : ℕ, 0 ≤ (∑ i ∈ dominantIndices β, c i * β i ^ m).re := by
  have hr := rho_pos (sampled h).1 (sampled h).2.2.1
  let V := fun (m : ℕ) i => phases β b i ^ m
  have heq (m : ℕ) : (∑ i ∈ dominantIndices β, c i * β i ^ m).re =
      linearTest β c (V m) * dominantModulus β ^ m := by
    have he : (∑ i ∈ dominantIndices β, c i * β i ^ m) =
        (∑ i ∈ dominantIndices β, c i * V m i) * (dominantModulus β : ℂ)^m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hu : phases β b i * (dominantModulus β : ℂ) = β i := by
        simp only [phases,hi,↓reduceIte,← hb.2.1]
        exact div_mul_cancel₀ _ ((sampled h).2.2.1 b)
      rw [mul_assoc, show V m i = phases β b i ^ m from rfl,← mul_pow,hu]
    rw [he,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    rfl
  simp_rw [heq, mul_nonneg_iff_of_pos_right (pow_pos hr _)]
  constructor
  · exact fun g m => g (V m) ((phase_closure h b hb.1 _).mp (subset_closure ⟨m,rfl⟩))
  · intro g w hw
    have hc : IsClosed {y | 0 ≤ linearTest β c y} :=
      isClosed_le continuous_const (by unfold linearTest; fun_prop)
    exact closure_minimal (t := {y | 0 ≤ linearTest β c y}) (s := Set.range V)
      (Set.range_subset_iff.mpr g) hc ((phase_closure h b hb.1 w).mpr hw)

def NegativeLead (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) : Prop :=
  ∃ w, Admissible (phases β b) (radius d s) w ∧
    linearTest β (fun i => (Q i).coeff (dominantDegree β Q)) w < 0

def Lower (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) (y : ℝ) : Prop :=
  ∀ x : ℝ, y ≤ x → ∀ w, Admissible (phases β b) (radius d s) w →
    0 ≤ linearTest β (fun i => (Q i).eval (x : ℂ)) w

lemma lead_iff (h : Presented d β Q) {b : Fin s} (hb : Ref β Q b) :
    NegativeLead d β Q b ↔ IsOscillatingClass β Q := by
  apply not_iff_not.mp
  unfold NegativeLead IsOscillatingClass dominantLead
  push Not
  exact linear_iff h hb _

lemma lower_iff (h : Presented d β Q) {b : Fin s} (hb : Ref β Q b) (y : ℝ) :
    Lower d β Q b y ↔ ∀ x : ℝ, y ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m := by
  exact forall_congr' fun _ => forall_congr' fun _ => linear_iff h hb _

/-- Every finite sample is re-bound at the point of use, **including** threshold trials.
The length and each polynomial degree are bounded by the count inequality in Sample. -/
def bindSample (d : Datum) (test : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ s β Q, Sample d β Q ∧ test s β Q

def danger (A B E : ℝ) : Prop := E < 0 ∨ E = 0 ∧ 7*A ≤ B

def query (d : Datum) : ℕ → Prop
  | 0 => bindSample d (fun _ β Q => ¬FixedTop β Q)
  | 1 => bindSample d (fun _ β Q => ∃ b, Ref β Q b ∧ NegativeLead d β Q b)
  | 2 => bindSample d (fun _ β Q => ∃ b, Ref β Q b ∧ ∃ y, Lower d β Q b y)
  | 3 => bindSample d (fun _ β Q => dominantCount β Q = 6 ∧
      ∃ A B C E, Balanced β Q A B C E ∧ danger A B E)
  | n+4 => bindSample d (fun _ β Q => ∃ b, Ref β Q b ∧ Lower d β Q b n)

/-- Search succeeds for every affirmative stability query on guarded data. -/
theorem eventually_cut (hg : CheckP5.guard d) (hq : query d 2) : ∃ n : ℕ, query d (n+4) := by
  obtain ⟨s,β,Q,hs,b,hb,y,hy⟩ := hq
  have hp := presented_iff.mpr ⟨hg,hs⟩
  obtain ⟨n,hn⟩ := exists_nat_gt y
  exact ⟨n,s,β,Q,hs,b,hb,(lower_iff hp hb n).mpr
    (fun x hx => (lower_iff hp hb y).mp hy x (hn.le.trans hx))⟩

theorem cut_correct (hp : Presented d β Q) {n : ℕ} (hc : query d (n+4)) :
    ∀ x : ℝ, (n : ℝ) ≤ x → ∀ m, 0 ≤ dominantPart β Q x m := by
  obtain ⟨t,γ,R,hs,b,hb,hl⟩ := hc
  have hp' := presented_iff.mpr ⟨(presented_iff.mp hp).1,hs⟩
  rw [part_eq hp hp']
  exact (lower_iff hp' hb _).mp hl

theorem true_correct (hg : CheckP5.guard d) (h : query d 0 ∨ query d 1 ∨ query d 3) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q ∧
      (¬FixedTop β Q ∨ IsOscillatingClass β Q ∨
        ∃ A B C E ξ τ, CircleFormula β Q A B C E ξ τ ∧ 0 < A ∧ 0 ≤ B ∧
          Irrational ξ ∧ (E < 0 ∨ E = 0 ∧ 7*A ≤ B)) := by
  rcases h with h|h|h
  · obtain ⟨s,β,Q,hs,hf⟩ := h
    exact ⟨s,β,Q,presented_iff.mpr ⟨hg,hs⟩,.inl hf⟩
  · obtain ⟨s,β,Q,hs,b,hb,ho⟩ := h
    have hp := presented_iff.mpr ⟨hg,hs⟩
    exact ⟨s,β,Q,hp,.inr (.inl ((lead_iff hp hb).mp ho))⟩
  · obtain ⟨s,β,Q,hs,_,A,B,C,E,hb,he⟩ := h
    have hp := presented_iff.mpr ⟨hg,hs⟩
    obtain ⟨ha,hB,ξ,τ,hi,hc⟩ := balanced_circle hp hb
    exact ⟨s,β,Q,hp,.inr (.inr ⟨A,B,C,E,ξ,τ,hc,ha,hB,hi,he⟩)⟩

theorem residual_correct (hp : Presented d β Q)
    (h₀ : ¬query d 0) (h₁ : ¬query d 1) (h₂ : ¬query d 2) (h₃ : ¬query d 3) :
    (¬ (dominantDegree β Q = 1 ∧ dominantCount β Q = 6) ∧
        ¬IsStableClass β Q ∧ ¬IsOscillatingClass β Q) ∨
    ∃ A B C ξ τ, CircleFormula β Q A B C 0 ξ τ ∧ 0 < A ∧ 0 < B ∧ B < 7*A ∧
      Irrational ξ ∧ dominantCount β Q = 6 := by
  have hs := sampled hp
  have hf : FixedTop β Q := Classical.byContradiction fun hn => h₀ ⟨s,β,Q,hs,hn⟩
  obtain ⟨b,hb⟩ := (show ∃ b, Ref β Q b from hf)
  have hno : ¬IsOscillatingClass β Q :=
    fun h => h₁ ⟨s,β,Q,hs,b,hb,(lead_iff hp hb).mpr h⟩
  have hns : ¬IsStableClass β Q := by
    rintro ⟨y,hy⟩
    exact h₂ ⟨s,β,Q,hs,b,hb,y,(lower_iff hp hb _).mpr hy⟩
  by_cases hc : dominantDegree β Q = 1 ∧ dominantCount β Q = 6
  · obtain ⟨A,B,C,E,ht⟩ := balanced_exists hp hno hns hc.1 hc.2
    obtain ⟨ha,hB,ξ,τ,hi,cf⟩ := balanced_circle hp ht
    have hn : ¬danger A B E := fun h => h₃ ⟨s,β,Q,hs,hc.2,A,B,C,E,ht,h⟩
    have he : 0 ≤ E := le_of_not_gt fun h => hn (.inl h)
    have heq : E = 0 := le_antisymm
      (le_of_not_gt fun h => hns (circle_uniform cf ha he (.inl h))) he
    have hb' : 0 < B := lt_of_le_of_ne hB fun h => hns (circle_uniform cf ha he (.inr h.symm))
    have hlt : B < 7*A := lt_of_not_ge fun h => hn (.inr ⟨heq,h⟩)
    exact .inr ⟨A,B,C,ξ,τ,heq ▸ cf,ha,hb',hlt,hi,hc.2⟩
  · exact .inl ⟨hc,hns,hno⟩

end Row31.Phase
end
