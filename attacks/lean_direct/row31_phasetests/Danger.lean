import row31_phasetests.BalancedSlots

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

lemma degree_three (ht : ThreeLinear β Q) {i : Fin s} (hi : i ∈ dominantIndices β) :
    dominantDegree β Q = 1 := by
  apply le_antisymm
  · exact Finset.sup_le (fun j hj => (ht.2 j hj).le)
  · exact (ht.2 i hi).symm.trans_le (Finset.le_sup (f := fun j => (Q j).natDegree) hi)

lemma Frame.re_coeff (f : Frame v d p β Q) (i : Fin s) (j : ℕ) :
    (coeff d.1.1.length 0 p i j).1.val v = ((Q i).coeff j).re :=
  congrArg Complex.re (f.coeffs i j)

lemma slotCase_spec (f : Frame v d p β Q) (ht : ThreeLinear β Q) (i j l : Fin s)
    (hi : i ∈ dominantIndices β) (hj : j ∈ dominantIndices β) (hl : l ∈ dominantIndices β) :
    evalFormula v (slotCase d.1.1.length p i j l) ↔ Witness β Q i j l (decode v (pair 2)) := by
  unfold slotCase
  split
  next h =>
    refine iff_of_false (by simp [fail,evalFormula,Term.val]) ?_
    intro hw
    obtain ⟨h₁,h₂,h₃⟩ := hw.1.distinct
    rcases h with h|h|h
    · exact h₁ (Fin.ext h.symm)
    · exact h₂ (Fin.ext h.symm)
    · exact h₃ (Fin.ext h.symm)
  next h =>
    simp only [all_spec,List.forall_mem_cons,id_eq,f.fixed,degree_three ht hi,
      equal_spec,bar_val,f.bases,f.coeffs,unit_spec,mul_val,real_val,Term.val,
      val_minus,f.re_coeff,slotDanger_spec,Int.cast_ofNat,Complex.ofReal_ofNat,Complex.ofReal_neg]
    constructor
    · rintro ⟨⟨hr,ha⟩,hb,hc,hd,hu,he,hz,_⟩
      exact ⟨to_trio ht hi hj hl h hr ha hb hc hd,hu,he,hz⟩
    · rintro ⟨t,hu,he,hz⟩
      have hc := (same_poly (ht.2 j hj) (ht.2 l hl)).mpr t.pairPoly
      exact ⟨⟨t.realBase,t.positive⟩,t.pairBase,hc.1,hc.2,hu,he,hz,by simp⟩

lemma Frame.some_dom (f : Frame v d p β Q) (g : ℕ → Formula) :
    evalFormula v (someOf (Encode.dom p) g) ↔ ∃ i ∈ dominantIndices β, evalFormula v (g i) := by
  rw [some_spec,f.exists_dom]

def Risk (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (ν : ℂ) :=
  ∃ i j l, Witness β Q i j l ν

theorem critical_spec (f : Frame v d p β Q) :
    evalFormula v (critical d.1.1.length p) ↔ Risk β Q (decode v (pair 2)) := by
  change evalFormula v (if three p then fail else someOf (dom p) fun i =>
    someOf (dom p) fun j => someOf (dom p) fun l => slotCase d.1.1.length p i j l) ↔ _
  cases h : three p with
  | true =>
    refine iff_of_false (by simp [fail,evalFormula,Term.val]) ?_
    rintro ⟨i,j,l,hw⟩
    have he := (three_spec f).mpr (trio_three hw.1)
    simp [h] at he
  | false =>
    have ht := (three_spec f).mp h
    simp only [Bool.false_eq_true,↓reduceIte,f.some_dom]
    constructor
    · rintro ⟨i,hi,j,hj,l,hl,he⟩
      exact ⟨i,j,l,(slotCase_spec f ht i j l hi hj hl).mp he⟩
    · rintro ⟨i,j,l,hw⟩
      have hi : i ∈ dominantIndices β := by simp [hw.1.members]
      have hj : j ∈ dominantIndices β := by simp [hw.1.members]
      have hl : l ∈ dominantIndices β := by simp [hw.1.members]
      exact ⟨i,hi,j,hj,l,hl,(slotCase_spec f ht i j l hi hj hl).mpr hw⟩

lemma risk_iff (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) :
    (∃ ν, Risk β Q ν) ↔
      dominantCount β Q = 6 ∧ ∃ A B C E, Balanced β Q A B C E ∧ danger A B E := by
  constructor
  · rintro ⟨ν,i,j,l,t,hu,he,hz⟩
    let z := 2 * (Q j).coeff 0 * conj ν
    exact ⟨count_three (trio_three t),_,|z.im|,-z.re,((Q i).coeff 0).re + z.re,
      ⟨i,j,l,ν,t,rfl,hu,he,rfl,rfl,by rw [sub_neg_eq_add]⟩,hz⟩
  · rintro ⟨_,A,B,C,E,⟨i,j,l,ν,t,rfl,hu,he,rfl,rfl,rfl⟩,hz⟩
    rw [sub_neg_eq_add] at hz
    exact ⟨ν,i,j,l,t,hu,he,hz⟩

end Row31.Phase.Encode
end
