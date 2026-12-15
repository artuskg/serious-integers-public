import row31_charts.Search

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

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}

/-- A bound per slot and a *double* separation. One factor pays for the
subdominant tail, the other for the subsequent small-value test. -/
def Bounds (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (n : ℕ) : Prop :=
  ∀ i, (∀ j < (Q i).natDegree+1, ‖(Q i).coeff j‖ ≤ (n : ℝ)) ∧
    (i ∉ dominantIndices β → ‖β i‖ * sep n ^ 2 ≤ dominantModulus β)

lemma sep_gt (n : ℕ) : 1 < sep n := by unfold sep; exact lt_add_of_pos_right _ (by positivity)

lemma sep_pos (n : ℕ) : 0 < sep n := lt_trans zero_lt_one (sep_gt n)

lemma bounds_eventually (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) :
    ∀ᶠ n in atTop, Bounds β Q n := by
  have ht : Tendsto sep atTop (𝓝 1) := by
    unfold sep
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  unfold Bounds
  rw [eventually_all]
  intro i
  have hc := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (coeffMass (Q i)))
  have hb : ∀ᶠ n in atTop, i ∉ dominantIndices β → ‖β i‖ * sep n ^ 2 ≤ dominantModulus β := by
    by_cases hi : i ∈ dominantIndices β
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have hle : ‖β i‖ ≤ dominantModulus β :=
      Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ i)
    have hlt := hle.lt_of_ne fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hlim := (ht.pow 2).const_mul ‖β i‖
    rw [one_pow,mul_one] at hlim
    exact (hlim.eventually (gt_mem_nhds hlt)).mono fun _ h _ => le_of_lt h
  filter_upwards [hc,hb] with n hn hh
  exact ⟨fun j hj => (Finset.single_le_sum (f := fun j => ‖(Q i).coeff j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)).trans hn,hh⟩

lemma bounds_transfer {t n : ℕ} {γ : Fin t → ℂ} {R : Fin t → ℂ[X]}
    (h : Presented d β Q) (g : Presented d γ R) (hb : Bounds β Q n) : Bounds γ R n := by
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
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,true_and,
    (he i).1,(he i).2,hr] using hb i

def square (a : Term) := times a a

def testBounds (d : Datum) (n : ℕ) (p : Pattern) : Formula :=
  let k := d.1.1.length
  allOf (idx p) fun i =>
    both (allOf (List.range (deg p i + 1)) fun j =>
      Encode.le (norm2 (Encode.coeff k 0 p i j)) (square (number n)))
      (if i ∈ dom p then ok else
        Encode.le (times (norm2 (base k 0 i)) (square (square (number (n+2)))))
          (square (times (.var 0) (square (number (n+1))))))

lemma sep_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a^2 * (((n : ℝ)+2)^2)^2 ≤ (b*((n : ℝ)+1)^2)^2 ↔ a * sep n ^ 2 ≤ b := by
  rw [← mul_pow, sq_le_sq₀ (by positivity) (by positivity)]
  have he : sep n = ((n : ℝ)+2)/((n : ℝ)+1) := by unfold sep; field_simp; ring
  rw [he,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]

lemma testBounds_iff {p : Pattern} {v : ℕ → ℝ} (f : Frame v d p β Q) (n : ℕ) :
    evalFormula v (testBounds d n p) ↔ Bounds β Q n := by
  rw [testBounds,idx_all f.len,Bounds]
  refine forall_congr' fun i => ?_
  have he (a : Term) : (square a).val v = (a.val v)^2 := by rw [square,val_times,sq]
  have hn (m : ℕ) : (number m).val v = (m : ℝ) := by simp [number,Term.val]
  rw [both_spec, f.deg]
  refine and_congr ?_ ?_
  · simp only [all_spec,List.mem_range,le_spec,norm_val,f.coeffs,he,hn]
    exact forall_congr' fun _ => forall_congr' fun _ =>
      sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)
  · by_cases hi : i ∈ dominantIndices β
    · simp [(f.dom i).mpr hi,ok,evalFormula,Term.val,hi]
    · simp only [mt (f.dom i).mp hi,↓reduceIte,hi,not_false_eq_true,true_implies,
        le_spec,val_times,norm_val,f.bases,he,hn,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
        Term.val,f.rho]
      exact sep_sq _ _ (norm_nonneg _) (NNReal.coe_nonneg _) _

lemma bounds_comp : Computable₂ (checkAll testBounds) := by
  apply checkAll_comp
  unfold testBounds square ok
  simp only [← Bool.cond_decide,d_mem]
  code_proof

def trialBounds (d : Datum) (n : ℕ) := bif Phase.valid d then checkAll testBounds d n else true

theorem trialBounds_total (d : Datum) : ∃ n, trialBounds d n = true := by
  cases hv : Phase.valid d with
  | false => exact ⟨0,by simp [trialBounds,hv]⟩
  | true =>
    have hg := (valid_iff d).mp hv
    obtain ⟨s,β,Q,h⟩ := (CheckP5.guard_iff d).mp hg
    obtain ⟨n,hn⟩ := (bounds_eventually β Q).exists
    refine ⟨n,?_⟩
    rw [trialBounds,hv,Bool.cond_true,checkAll_iff]
    intro p hp v _ ha
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    exact (testBounds_iff f n).mpr (bounds_transfer h (presented_iff.mpr ⟨hg,f.sample⟩) hn)

def scale (d : Datum) := Nat.find (trialBounds_total d)

theorem scale_comp : Computable scale :=
  least_comp (Computable.cond (valid_comp.comp Computable.fst)
    bounds_comp (Computable.const true)).to₂ trialBounds_total

theorem scale_spec (h : Presented d β Q) : Bounds β Q (scale d) := by
  have hv := (valid_iff d).mpr (presented_iff.mp h).1
  have ht : trialBounds d (scale d) = true := Nat.find_spec (trialBounds_total d)
  rw [trialBounds,hv,Bool.cond_true,checkAll_iff] at ht
  obtain ⟨v,hv',f,_⟩ := pack (sampled h) 0
  exact (testBounds_iff f _).mp (ht _ (sample_shape f.sample) v hv' f.presentation)

theorem gap_spec (h : Presented d β Q) {c : ℕ} (hc : d.1.1.length * scale d ≤ c) :
    Gap β Q (c,scale d) (dominantModulus β / sep (scale d)) := by
  have hr := rho_pos (sampled h).1 (sampled h).2.2.1
  have hp := sep_pos (scale d)
  have hb := scale_spec h
  refine ⟨div_pos hr hp,div_lt_self hr (sep_gt _),?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ subIndices β, (((Q i).natDegree+1 : ℕ) : ℝ) * (scale d : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [coeffMass,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.range ((Q i).natDegree+1))
            (f := fun j => ‖(Q i).coeff j‖) (g := fun _ => (scale d : ℝ))
            (fun j hj => (hb i).1 j (Finset.mem_range.mp hj))
      _ ≤ (c : ℝ) := by
        rw [← Finset.sum_mul]
        have hle := (Finset.sum_le_sum_of_subset (f := fun i => (Q i).natDegree+1)
          (Finset.subset_univ (subIndices β))).trans (sampled h).2.2.2.2.1
        exact_mod_cast (Nat.mul_le_mul_right (scale d) hle).trans hc
  · intro i hi
    rw [le_div_iff₀ hp,mul_assoc,← sq]
    exact (hb i).2 (Finset.mem_sdiff.mp hi).2

end Row31.Ladder
end
