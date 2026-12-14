import row31_phasetests.Bindings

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

def three (p : Pattern) : Bool :=
  (dom p).length != 3 || (dom p).any (fun j => deg p j != 1)

lemma card_dom (f : Frame v d p β Q) : (dom p).length = (dominantIndices β).card := by
  rw [← List.toFinset_card_of_nodup (dom_nodup p)]
  have he : (dominantIndices β).image Fin.val = (dom p).toFinset := by
    ext i
    rw [Finset.mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (f.dom j).mpr hj
    · intro hi
      let j : Fin s := ⟨i,f.len ▸ dom_bound hi⟩
      exact ⟨j,(f.dom j).mp hi,rfl⟩
  rw [← he,Finset.card_image_of_injective _ Fin.val_injective]

def ThreeLinear (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  (dominantIndices β).card = 3 ∧ ∀ i ∈ dominantIndices β, (Q i).natDegree = 1

lemma three_spec (f : Frame v d p β Q) : three p = false ↔ ThreeLinear β Q := by
  simp only [three,Bool.or_eq_false_iff,bne_eq_false_iff_eq,List.any_eq_false,card_dom f,
    ThreeLinear]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i hi
    rw [← f.deg i]
    simpa using h i ((f.dom i).mpr hi)
  · intro h i hi
    let j : Fin s := ⟨i,f.len ▸ dom_bound hi⟩
    simpa using (show deg p i = 1 from (f.deg j).trans (h j ((f.dom j).mp hi)))

lemma count_three (h : ThreeLinear β Q) : dominantCount β Q = 6 := by
  rw [dominantCount,Finset.sum_congr rfl (g := fun _ => (1:ℕ)+1) (fun i hi => by rw [h.2 i hi])]
  simp [h.1]

variable {i j l : Fin s}

lemma trio_three (t : Trio β Q i j l) : ThreeLinear β Q := by
  obtain ⟨h₁,h₂,h₃⟩ := t.distinct
  have hi : (Q i).natDegree = 1 := by
    refine le_antisymm (le_trans (Finset.le_sup (s := dominantIndices β)
      (f := fun a => (Q a).natDegree) (by simp [t.members])) t.degree.le) ?_
    exact le_of_not_gt fun h => t.positive.ne' (by rw [coeff_eq_zero_of_natDegree_lt h,Complex.zero_re])
  have hl : (Q l).natDegree = 1 := by
    rw [t.pairPoly,natDegree_map_eq_of_injective (starRingEnd ℂ).injective,t.linear]
  rw [ThreeLinear,t.members]
  exact ⟨by simp [h₁.symm,h₂.symm,h₃.symm],by simp [hi,t.linear,hl]⟩

def slotDanger (a c : Term) (z : Z) :=
  let E := plus c z.1
  let price := times (.lit 7) a
  either (lt E (.lit 0)) (both (.zero E) (either (le price z.2) (le price (minus z.2))))

lemma slotDanger_spec (v : ℕ → ℝ) (a c : Term) (z : Z) :
    evalFormula v (slotDanger a c z) ↔
      danger (a.val v) |(decode v z).im| (c.val v + (decode v z).re) := by
  simp only [slotDanger,either_spec,both_spec,le_spec,lt_spec,evalFormula,val_times,val_plus,
    val_minus,Term.val,Int.cast_zero,Int.cast_ofNat,danger,abs_eq_max_neg,le_max_iff,decode]

def slotCase (k : ℕ) (p : Pattern) (i j l : ℕ) : Formula :=
  if i = j ∨ i = l ∨ j = l then fail else
  let a := (coeff k 0 p i 1).1
  let ν := pair 2
  let twice := mul (real (.lit 2))
  allOf [fixed k p i,equal (base k 0 l) (bar (base k 0 j)),
    equal (coeff k 0 p l 0) (bar (coeff k 0 p j 0)),
    equal (coeff k 0 p l 1) (bar (coeff k 0 p j 1)),eq (norm2 ν) (.lit 1),
    equal (twice (coeff k 0 p j 1)) (mul (real (minus a)) ν),
    slotDanger a (coeff k 0 p i 0).1 (mul (twice (coeff k 0 p j 0)) (bar ν))] id

def Witness (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i j l : Fin s) (ν : ℂ) :=
  let A := ((Q i).coeff 1).re
  let t := 2 * (Q j).coeff 0 * conj ν
  Trio β Q i j l ∧ ‖ν‖ = 1 ∧ 2 * (Q j).coeff 1 = -(A : ℂ)*ν ∧
    danger A |t.im| (((Q i).coeff 0).re + t.re)

lemma same_poly (hj : (Q j).natDegree = 1) (hl : (Q l).natDegree = 1) :
    ((Q l).coeff 0 = conj ((Q j).coeff 0) ∧ (Q l).coeff 1 = conj ((Q j).coeff 1)) ↔
      Q l = (Q j).map (starRingEnd ℂ) := by
  constructor
  · intro h
    ext n
    rw [coeff_map]
    match n with
    | 0 => exact h.1
    | 1 => exact h.2
    | n+2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (Q l).natDegree < n+2),
        coeff_eq_zero_of_natDegree_lt (by omega : (Q j).natDegree < n+2),map_zero]
  · intro h
    rw [h,coeff_map,coeff_map]
    exact ⟨rfl,rfl⟩

lemma to_trio (ht : ThreeLinear β Q) (hi : i ∈ dominantIndices β)
    (hj : j ∈ dominantIndices β) (hl : l ∈ dominantIndices β)
    (hne : ¬(i.val = j.val ∨ i.val = l.val ∨ j.val = l.val))
    (hr : β i = (dominantModulus β : ℂ)) (ha : 0 < ((Q i).coeff 1).re)
    (hb : β l = conj (β j)) (hc : (Q l).coeff 0 = conj ((Q j).coeff 0))
    (hd : (Q l).coeff 1 = conj ((Q j).coeff 1)) : Trio β Q i j l := by
  have h₁ : i ≠ j := fun he => hne (.inl (congrArg Fin.val he))
  have h₂ : i ≠ l := fun he => hne (.inr (.inl (congrArg Fin.val he)))
  have h₃ : j ≠ l := fun he => hne (.inr (.inr (congrArg Fin.val he)))
  have hm : dominantIndices β = {i,j,l} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · simp [ht.1,h₁,h₂,h₃]
  have hh : dominantDegree β Q = 1 := by
    unfold dominantDegree
    rw [hm,Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton,ht.2 _ hi,ht.2 _ hj,ht.2 _ hl]
    rfl
  exact ⟨⟨h₁.symm,h₂.symm,h₃.symm⟩,hm,hh,hr,hb,
    (same_poly (ht.2 _ hj) (ht.2 _ hl)).mp ⟨hc,hd⟩,ha,ht.2 _ hj⟩

end Row31.Phase.Encode
end
