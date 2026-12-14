import row31_phasetests.Slots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

def RowOK (v : ℕ → ℝ) (p : Pattern) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i : Fin s) : Prop :=
  β i ≠ 0 ∧ (Q i).coeff (deg p i) ≠ 0 ∧
    (if (i : ℕ) ∈ dom p then ‖β i‖ = v 0 else ‖β i‖ < v 0) ∧
    ∀ j : Fin s, j.val < i.val → β i ≠ β j

def Checks (v : ℕ → ℝ) (d : Datum) (p : Pattern) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  0 < v 0 ∧ v 0 * v 1 = 1 ∧ (∀ i, RowOK v p β Q i) ∧
    ∀ m < 2*d.1.1.length, (value d m : ℂ) = expPolySum β Q m

lemma idx_all (a : p.length = s) (f : ℕ → Formula) :
    evalFormula v (allOf (idx p) f) ↔ ∀ i : Fin s, evalFormula v (f i) := by
  simp only [all_spec,idx,List.mem_range,a]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

lemma row_distinct (a : ArraySpec v k p β Q) (i : Fin s) :
    evalFormula v (allOf (List.range i) fun j => .neg (equal (base k 0 i) (base k 0 j))) ↔
      ∀ j : Fin s, j.val < i.val → β i ≠ β j := by
  simp only [all_spec,List.mem_range,evalFormula,equal_spec,a.bases]
  constructor
  · intro h j hj
    simpa only [a.bases] using h j hj
  · intro h j hj
    rw [a.bases ⟨j,hj.trans i.isLt⟩]
    exact h _ hj

theorem checks_iff (a : ArraySpec v d.1.1.length p β Q) :
    evalFormula v (presentation d p) ↔ Checks v d p β Q := by
  unfold presentation Checks
  simp only [both_spec,evalFormula,Term.val,eq_spec,val_times,Int.cast_one]
  refine and_congr_right fun hpos => and_congr_right fun _ => and_congr ?_ ?_
  · rw [idx_all a.len]
    refine forall_congr' fun i => ?_
    rw [RowOK,both_spec,nz_spec,a.bases,both_spec,nz_spec,a.coeffs,both_spec,row_distinct a i]
    split
    · rw [eq_spec,norm_val,a.bases,val_times,Term.val,← sq,sq_eq_sq₀ (norm_nonneg _) hpos.le]
    · rw [lt_spec,norm_val,a.bases,val_times,Term.val,← sq,sq_lt_sq₀ (norm_nonneg _) hpos.le]
  · simp only [all_spec,List.mem_range,equal_spec,a.samples,real_val,Term.val,Complex.ofReal_intCast]
    exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

structure Frame (v : ℕ → ℝ) (d : Datum) (p : Pattern) (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    : Prop extends ArraySpec v d.1.1.length p β Q where
  sample : Sample d β Q
  shape : p = profile β Q
  rho : v 0 = dominantModulus β
  inv : v 1 = (dominantModulus β)⁻¹

lemma mask_spec (h : Checks v d p β Q) (hl : p.length = s) (hd : dom p ≠ []) :
    0 < s ∧ v 0 = dominantModulus β ∧
      ∀ i : Fin s, (i : ℕ) ∈ dom p ↔ i ∈ dominantIndices β := by
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hd
  let b : Fin s := ⟨m,hl ▸ dom_bound hm⟩
  have hb : ‖β b‖ = v 0 := by
    have hh : (b : ℕ) ∈ dom p := hm
    simpa only [hh,↓reduceIte] using (h.2.2.1 b).2.2.1
  have hs : 0 < s := Nat.zero_lt_of_lt b.isLt
  have hr : v 0 = dominantModulus β := by
    have : Nonempty (Fin s) := ⟨b⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => ‖β j‖₊)
    apply le_antisymm
    · rw [← hb]
      exact Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ b)
    · rw [dominantModulus,hi]
      have he := (h.2.2.1 i).2.2.1
      split at he
      · exact he.le
      · exact he.le
  refine ⟨hs,hr,fun i => ?_⟩
  simp only [dominantIndices,Finset.mem_filter,Finset.mem_univ,true_and,← hr]
  have he := (h.2.2.1 i).2.2.1
  split at he
  · exact iff_of_true (by assumption) he
  · exact iff_of_false (by assumption) he.ne

lemma make_frame (a : ArraySpec v d.1.1.length p β Q) (hp : Shape d.1.1.length p)
    (h : Checks v d p β Q) : Frame v d p β Q := by
  obtain ⟨hs,hr,hm⟩ := mask_spec h a.len hp.2
  have hi : Function.Injective β := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact ((h.2.2.1 j).2.2.2 i hl he.symm).elim
    · exact Fin.ext hl
    · exact ((h.2.2.1 i).2.2.2 j hl he).elim
  have hd (i : Fin s) : (Q i).natDegree = deg p i :=
    natDegree_eq_of_le_of_coeff_ne_zero (a.bound i) (h.2.2.1 i).2.1
  have he : p = profile β Q := by
    apply List.ext_getElem (by simp [profile,a.len])
    intro j hj h'
    let i : Fin s := ⟨j,a.len ▸ hj⟩
    have hd' : (Q i).natDegree = p[j].1 := by simpa [deg,i,hj] using hd i
    have hm' : p[j].2 = true ↔ i ∈ dominantIndices β := by simpa [dom,idx,i,hj] using hm i
    simp only [profile,List.getElem_ofFn]
    exact Prod.ext hd'.symm (Bool.eq_iff_iff.mpr (hm'.trans decide_eq_true_iff.symm))
  have hc := hp.1
  rw [he] at hc
  have hρ : v 1 = (dominantModulus β)⁻¹ := by
    rw [← hr]
    exact mul_left_cancel₀ h.1.ne' (h.2.1.trans (mul_inv_cancel₀ h.1.ne').symm)
  refine ⟨a,⟨hs,hi,fun i => (h.2.2.1 i).1,?_,?_,h.2.2.2⟩,he,hr,hρ⟩
  · exact fun i hq => (h.2.2.1 i).2.1 (by rw [hq,coeff_zero])
  · simpa [slots,profile,List.map_ofFn,List.sum_ofFn,Function.comp_def] using hc

theorem Frame.presentation (f : Frame v d p β Q) : evalFormula v (Encode.presentation d p) := by
  apply (checks_iff f.toArraySpec).mpr
  have hr := rho_pos f.sample.1 f.sample.2.2.1
  refine ⟨f.rho.symm ▸ hr,by rw [f.rho,f.inv,mul_inv_cancel₀ hr.ne'],?_,f.sample.2.2.2.2.2⟩
  intro i
  rw [RowOK,f.shape,profile_deg,coeff_natDegree,f.rho]
  refine ⟨f.sample.2.2.1 i,leadingCoeff_ne_zero.mpr (f.sample.2.2.2.1 i),?_,
    fun j hj e => hj.ne (congrArg Fin.val (f.sample.2.1 e.symm))⟩
  split
  next h => exact (Finset.mem_filter.mp ((profile_dom β Q i).mp h)).2
  next h =>
    have he : ‖β i‖ ≤ dominantModulus β := Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ i)
    exact he.lt_of_ne fun hz => h ((profile_dom β Q i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))

end Row31.Phase.Encode
end
