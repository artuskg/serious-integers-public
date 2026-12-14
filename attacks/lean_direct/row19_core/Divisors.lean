import row19_core.Progression

/-! Product-fibre counting for P. The norm construction and the numerical divisor estimate
are separated from root counting, tuple counting and the strict product consequence. -/
open Finset Polynomial ErdosSzemeredi.Corollaries.SumProduct
open scoped Classical Pointwise
noncomputable section
namespace Row19

def signedRoots (P : ℤ[X]) (d : ℕ) :=
  (P - C (d : ℤ)).roots.toFinset ∪ (P - C (-(d : ℤ))).roots.toFinset

theorem signedRoots_card (P : ℤ[X]) (d : ℕ) : #(signedRoots P d) ≤ 2 * P.natDegree := by
  have aux (a : ℤ) : #(P - C a).roots.toFinset ≤ P.natDegree := by
    apply (Multiset.toFinset_card_le _).trans
    apply (card_roots' _).trans
    simpa only [natDegree_C, _root_.max_zero] using natDegree_sub_le P (C a)
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (aux _) (aux _))

theorem signedRoots_mem {P : ℤ[X]} (hp : 0 < P.natDegree) (i : ℤ) :
    i ∈ signedRoots P (P.eval i).natAbs := by
  have h (a : ℤ) (e : P.eval i = a) : i ∈ (P-C a).roots.toFinset := by
    have hn : P-C a ≠ 0 := sub_ne_zero.mpr fun eq => by rw [eq,natDegree_C] at hp; omega
    rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def, eval_sub,eval_C, e, sub_self]
  rcases Int.natAbs_eq (P.eval i) with he | he
  · exact mem_union_left _ (h _ he)
  · exact mem_union_right _ (h _ he)

variable {F : Type} [Field F] {A : Finset F} {α β : F} {N p L : ℕ}

def NormFactors (A : Finset F) (α β : F) (N p : ℕ) : Prop :=
  ∃ P : ℤ[X], 0 < P.natDegree ∧ P.natDegree ≤ p ∧ ∀ x : F,
    ∃ D : ℕ, 0 < D ∧ D ≤ N^(6*p^3) ∧ ∀ v ∈ tuples A p, (∏ i, v i) = x →
      ∀ j, ∃ i : ℤ, v j = β * (α + i) ∧ (P.eval i).natAbs ∣ D

def DivisorPrice (N p : ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → D ≤ N^(6*p^3) →
    (((2*p * #D.divisors)^p : ℕ) : ℝ) ≤ (N : ℝ)^(37/100 : ℝ)

theorem norm_fibre (hd : DivisorPrice N p) (hn : NormFactors A α β N p) (x : F) :
    (#{v ∈ tuples A p | (∏ i, v i) = x} : ℝ) ≤ (N : ℝ)^(37/100 : ℝ) := by
  obtain ⟨P,hp,hdeg,hx⟩ := hn
  obtain ⟨D,hpos,hD,hv⟩ := hx x
  let S := (D.divisors.biUnion (signedRoots P)).image fun i : ℤ => β * (α + i)
  have hs : #S ≤ 2*p * #D.divisors := by
    apply card_image_le.trans
    apply card_biUnion_le.trans
    rw [mul_comm (2*p), ← sum_const_nat (s := D.divisors) (m := 2*p)
      (f := fun _ => 2*p) (fun _ _ => rfl)]
    exact sum_le_sum fun d _ => (signedRoots_card _ d).trans (Nat.mul_le_mul_left _ hdeg)
  apply le_trans _ (hd D hpos hD)
  apply Nat.cast_le.mpr
  apply le_trans _ ((card_tuples S p).le.trans (Nat.pow_le_pow_left hs p))
  apply card_le_card
  intro v h
  obtain ⟨hm,he⟩ := mem_filter.mp h
  apply Fintype.mem_piFinset.mpr
  intro j
  obtain ⟨i,hi,hdiv⟩ := hv v hm he j
  exact mem_image.mpr ⟨i,mem_biUnion.mpr ⟨_,Nat.mem_divisors.mpr ⟨hdiv,hpos.ne'⟩,
    signedRoots_mem hp i⟩,hi.symm⟩

theorem ordered_products (A : Finset F) {p U : ℕ} (hf : FibreBound A p U) :
    #A ^ p ≤ U * #(prods p A) := by
  rw [← card_tuples]
  exact card_le_mul_card_image_of_maps_to (f := fun v : Fin p → F => ∏ i, v i)
    (fun v hv => mem_image_of_mem (fun w : Fin p → F => ∏ i, w i) hv) U (fun x _ => hf x)

variable [CharZero F]

theorem priced_progression (ha : Progression A α β L)
    (fac : (p.factorial : ℝ) ≤ (N : ℝ)^(37/100 : ℝ)) (hd : DivisorPrice N p)
    (numberTheory : Forced α L p → NormFactors A α β N p) :
    ∃ U, FibreBound A p U ∧ (U : ℝ) ≤ (N : ℝ)^(37/100 : ℝ) := by
  rcases progression_collision ha p with hf|hf
  · exact ⟨_,hf,fac⟩
  let U := ⌊(N : ℝ)^(37/100 : ℝ)⌋₊
  exact ⟨U,fun x => Nat.le_floor (norm_fibre hd (numberTheory hf) x),Nat.floor_le (by positivity)⟩

theorem progression_product {C : Finset F} {t : ℕ} (ha : A.Nonempty) (hc : C.Nonempty)
    (za : 0 ∉ A) (zc : 0 ∉ C) (hn : 1 < N) (ht : 0 < t) (hcN : #C ≤ N)
    (ap : Progression A α β L)
    (fac : ((2*t).factorial : ℝ) ≤ (N : ℝ)^(37/100 : ℝ)) (hd : DivisorPrice N (2*t))
    (numberTheory : Forced α L (2*t) → NormFactors A α β N (2*t)) :
    (#A * #C : ℝ) * (N : ℝ)^(-(1 / (t : ℝ))) < #(A*C) := by
  obtain ⟨_,hf,hu⟩ := priced_progression ap fac hd numberTheory
  exact progression_gain ha hc za zc hn ht hcN hf hu
end Row19
