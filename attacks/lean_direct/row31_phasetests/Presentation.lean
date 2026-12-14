import row31_phasetests.Guard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

/-! Finite presentation tests. Use the actual class form (available after the
nonempty guard) as the other summand, so the same annihilator proof works twice. -/
noncomputable section
namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Module

variable {s t : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
  {γ : Fin t → ℂ} {R : Fin t → ℂ[X]} {d : Datum}

def kill (b : Fin s → ℂ) (q : Fin s → ℂ[X]) : ℂ[X] :=
  ∏ i, (X - C (b i))^((q i).natDegree + 1)

lemma kill_monic (b : Fin s → ℂ) (q : Fin s → ℂ[X]) : (kill b q).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

lemma kill_degree (b : Fin s → ℂ) (q : Fin s → ℂ[X]) :
    (kill b q).natDegree = ∑ i, ((q i).natDegree + 1) := by
  unfold kill
  rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

lemma annihilate (b : Fin s → ℂ) (q : Fin s → ℂ[X]) :
    aeval shift (kill b q) (expPolySum b q) = 0 := by
  have hs : expPolySum b q = ∑ i, term (b i) (q i) := by
    funext n
    simp [expPolySum,term]
  rw [hs, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hd : (X - C (b i))^((q i).natDegree+1) ∣ kill b q :=
    Finset.dvd_prod_of_mem (fun j => (X - C (b j))^((q j).natDegree+1)) hi
  obtain ⟨f,hf⟩ := hd
  have hh : ((shift - b i • 1)^((q i).natDegree+1)) (term (b i) (q i)) = 0 := by
    funext n
    rw [term_pow, (q i).fwdDiff_iter_degree_add_one_eq_zero]
    simp
  rw [hf, mul_comm, map_mul, Module.End.mul_apply, map_pow, map_sub, aeval_X, aeval_C,
    Module.algebraMap_end_eq_smul_id]
  exact (congrArg (aeval shift f) hh).trans (map_zero _)

lemma shift_read (n : ℕ) (v : SeqC) : (shift^n) v 0 = v n := by
  suffices ∀ j, (shift^n) v j = v (j+n) by simpa using this 0
  induction n with
  | zero => simp
  | succ n ih =>
    intro j
    rw [pow_succ',Module.End.mul_apply]
    change (shift^n) v (j+1) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

lemma initial_zero {f : SeqC} {p : ℂ[X]} (hp : p.Monic)
    (hk : aeval shift p f = 0) (hz : ∀ i < p.natDegree, f i = 0) : f = 0 := by
  by_cases h : p = 1
  · simpa [h] using hk
  funext n
  have hq := natDegree_modByMonic_lt (X^n) hp h
  have he : aeval shift (X^n %ₘ p) f = (shift^n) f := by
    have hu := congrArg (fun q => aeval shift q f) (modByMonic_add_div (X^n) p)
    simp only [mul_comm p, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hk,
      map_zero, add_zero, aeval_X_pow] at hu
    exact hu
  change f n = 0
  rw [← shift_read n f, ← he, aeval_eq_sum_range' hq]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [shift_read, hz i (Finset.mem_range.mp hi), smul_zero]

theorem agree {k : ℕ} (hb : ∑ i, ((Q i).natDegree+1) ≤ k)
    (hg : ∑ i, ((R i).natDegree+1) ≤ k)
    (h : ∀ j < 2*k, expPolySum β Q j = expPolySum γ R j) :
    expPolySum β Q = expPolySum γ R := by
  apply sub_eq_zero.mp
  apply initial_zero ((kill_monic β Q).mul (kill_monic γ R))
  · rw [map_sub]
    have hl : aeval shift (kill β Q * kill γ R) (expPolySum β Q) = 0 := by
      rw [mul_comm,map_mul,Module.End.mul_apply,annihilate,map_zero]
    rw [hl,map_mul,Module.End.mul_apply,annihilate,map_zero,sub_zero]
  · rw [(kill_monic β Q).natDegree_mul (kill_monic γ R),kill_degree,kill_degree]
    exact fun i hi => sub_eq_zero.mpr (h i (by omega))

def Sample (d : Datum) (b : Fin s → ℂ) (q : Fin s → ℂ[X]) : Prop :=
  0 < s ∧ Function.Injective b ∧ (∀ i, b i ≠ 0) ∧ (∀ i, q i ≠ 0) ∧
  (∑ i, ((q i).natDegree+1)) ≤ d.1.1.length ∧
  ∀ j < 2*d.1.1.length, (value d j : ℂ) = expPolySum b q j

lemma sampled (h : Presented d β Q) : Sample d β Q := by
  obtain ⟨k,H,a,u,r,hu,hr,rfl,hf,hs⟩ := h
  refine ⟨hs,hf.1,hf.2.1,hf.2.2.1,?_,fun j _ => ?_⟩
  · simpa only [dataOf,List.length_ofFn] using classFormCount k H a u hu r hr s β Q hf
  · rw [value_dataOf hu.1,hf.2.2.2]

theorem presented_iff : Presented d β Q ↔ CheckP5.guard d ∧ Sample d β Q := by
  refine ⟨fun h => ⟨(CheckP5.guard_iff d).mpr ⟨_,_,_,h⟩,sampled h⟩, ?_⟩
  rintro ⟨hg,hs,h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨t,b,q,hb⟩ := (CheckP5.guard_iff d).mp hg
  obtain ⟨_,_,_,_,hq,hv⟩ := sampled hb
  have he := agree (β := β) (γ := b) h₄ hq (fun i hi => (h₅ i hi).symm.trans (hv i hi))
  obtain ⟨k,H,a,u,r,hu,hr,hd,hf,_⟩ := hb
  exact ⟨k,H,a,u,r,hu,hr,hd,⟨h₁,h₂,h₃,fun j => (hf.2.2.2 j).trans (congrFun he.symm j)⟩,hs⟩

theorem same_form (h : Presented d β Q) (g : Presented d γ R) :
    ∃ e : Fin s ≃ Fin t, ∀ i, β i = γ (e i) ∧ Q i = R (e i) := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := sampled h
  obtain ⟨_,g₁,g₂,g₃,g₄,g₅⟩ := sampled g
  have he := agree (β := β) (γ := γ) h₄ g₄ (fun i hi => (h₅ i hi).symm.trans (g₅ i hi))
  obtain ⟨k,H,a,u,r,hu,hr,_,hf,_⟩ := h
  exact unique_form hf (show IsClassForm u (skolemPeriod k) r γ R from
    ⟨g₁,g₂,g₃,fun j => (hf.2.2.2 j).trans (congrFun he j)⟩)

end Row31.Phase
end
