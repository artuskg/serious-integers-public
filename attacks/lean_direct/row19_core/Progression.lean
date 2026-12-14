import row19_core.Growth

/-! A large fibre forces a low-degree, small integer polynomial annihilating the shift. -/
open Finset Polynomial
open scoped Classical Pointwise
noncomputable section
namespace Row19

variable {p L : ℕ}

def indexPoly (u : Fin p → ℕ) : ℤ[X] := ∏ i, (X + C (u i : ℤ))

theorem index_monic (u : Fin p → ℕ) : (indexPoly u).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

theorem index_degree (u : Fin p → ℕ) : (indexPoly u).degree = p := by
  rw [degree_eq_natDegree (index_monic u).ne_zero, indexPoly,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem index_coeff (u : Fin p → ℕ) (hu : ∀ i, u i ≤ L) (n : ℕ) :
    ((indexPoly u).coeff n).natAbs ≤ (L+1)^p := by
  have h (s : Finset (Fin p)) (j : ℕ) :
      ((∏ i ∈ s, (X + C (u i : ℤ))).coeff j).natAbs ≤ (L+1)^#s := by
    induction s using Finset.induction_on generalizing j with
    | empty =>
      simp only [prod_empty, coeff_one, card_empty, pow_zero]; split <;> simp
    | @insert a s ha ih =>
      let P : ℤ[X] := ∏ i ∈ s, (X + C (u i : ℤ))
      rw [prod_insert ha, mul_comm, mul_add, coeff_add, coeff_mul_C, card_insert_of_notMem ha,
        pow_succ, mul_add, mul_one, add_comm (_ * L)]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
      · cases j with
        | zero => simp
        | succ j => rw [coeff_mul_X]; exact ih _
      · rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul (ih _) (hu a)
  simpa only [indexPoly,card_univ,Fintype.card_fin] using h univ n

theorem index_perm {u v : Fin p → ℕ} (h : indexPoly u = indexPoly v) :
    ∃ σ : Equiv.Perm (Fin p), u = v ∘ σ := by
  have rootsOf (w : Fin p → ℕ) : (indexPoly w).roots =
      univ.val.map (fun i => -(w i : ℤ)) := by
    rw [← roots_multiset_prod_X_sub_C (univ.val.map (fun i => -(w i : ℤ))),
      Multiset.map_map, indexPoly,prod_eq_multiset_prod]
    simp
  have he := (rootsOf u).symm.trans ((congrArg roots h).trans (rootsOf v))
  have hc (m : ℕ) : Fintype.card {i // u i = m} = Fintype.card {i // v i = m} := by
    have hh := congrArg (Multiset.count (-(m : ℤ))) he
    rw [Multiset.count_map, Multiset.count_map] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype,card_def,card_def,filter_val,filter_val]
    simpa [eq_comm] using hh
  let e := fun m => Fintype.equivOfCardEq (hc m)
  refine ⟨Equiv.ofFiberEquiv e, funext fun i => ?_⟩
  rw [Function.comp_apply, Equiv.ofFiberEquiv_apply]
  exact (e (u i) ((Equiv.sigmaFiberEquiv u).symm i).snd).property.symm

variable {F : Type} [Field F] [CharZero F]

def Forced (α : F) (L p : ℕ) : Prop :=
  ∃ f : ℤ[X], f ≠ 0 ∧ 0 < f.natDegree ∧ f.natDegree < p ∧
    (∀ n, (f.coeff n).natAbs ≤ 2*(L+1)^p) ∧ eval₂ (Int.castRingHom F) α f = 0

theorem force_index {u v : Fin p → ℕ} (hu : ∀ i, u i ≤ L) (hv : ∀ i, v i ≤ L)
    {α : F} (he : (∏ i, (α + u i)) = ∏ i, (α + v i))
    (hne : indexPoly u ≠ indexPoly v) : Forced α L p := by
  have hn := sub_ne_zero.mpr hne
  have ht := degree_sub_lt_left ((index_degree u).trans (index_degree v).symm)
    (index_monic u).ne_zero ((index_monic u).leadingCoeff.trans (index_monic v).leadingCoeff.symm)
  rw [index_degree u] at ht
  have hz : eval₂ (Int.castRingHom F) α (indexPoly u - indexPoly v) = 0 := by
    change eval₂RingHom (Int.castRingHom F) α _ = 0
    unfold indexPoly
    rw [map_sub,map_prod,map_prod]
    simp [he]
  refine ⟨_, hn, ?_, (natDegree_lt_iff_degree_lt hn).mpr ht, ?_, hz⟩
  · by_contra! h
    have ec := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [ec, eval₂_C, Int.coe_castRingHom, Int.cast_eq_zero] at hz
    exact hn (ec.trans (by rw [hz,map_zero]))
  · intro n
    rw [coeff_sub, two_mul]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (index_coeff u hu n) (index_coeff v hv n))

def Progression (A : Finset F) (α β : F) (L : ℕ) : Prop :=
  β ≠ 0 ∧ ∀ x ∈ A, ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ x = β * (α + i)

/-- The polynomial branch is forced if even one ordered fibre exceeds p factorial. -/
theorem progression_collision {A : Finset F} {α β : F} (ha : Progression A α β L) (p : ℕ) :
    FibreBound A p p.factorial ∨ Forced α L p := by
  by_cases hf : Forced α L p
  · exact Or.inr hf
  left
  have ix (t : Fin p → F) (ht : t ∈ tuples A p) :
      ∃ u : Fin p → ℕ, (∀ i, u i ≤ L) ∧ ∀ i, t i = β * (α + u i) := by
    choose u _ hu he using fun i => ha.2 _ (Fintype.mem_piFinset.mp ht i)
    exact ⟨u,hu,he⟩
  intro x
  by_cases h : ∃ v ∈ tuples A p, (∏ i, v i) = x
  · obtain ⟨v,hv,rfl⟩ := h
    obtain ⟨w,hw,hew⟩ := ix v hv
    let S := univ.image (fun σ : Equiv.Perm (Fin p) => v ∘ σ)
    have hs : #S ≤ p.factorial := card_image_le.trans (by simp [Fintype.card_perm])
    apply le_trans _ hs
    apply card_le_card
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨u,hu,heu⟩ := ix t ht
    have hprod : (∏ i, (α + u i)) = ∏ i, (α + w i) := by
      simp only [hew,heu,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
      exact mul_left_cancel₀ (pow_ne_zero p ha.1) he
    have hh : indexPoly u = indexPoly w := by
      by_contra hne
      exact hf (force_index hu hw hprod hne)
    obtain ⟨σ,hσ⟩ := index_perm hh
    exact mem_image.mpr ⟨σ,mem_univ _,funext fun i => by simp [heu,hew,hσ]⟩
  · rw [filter_false_of_mem (fun v hv e => h ⟨v,hv,e⟩), card_empty]
    exact Nat.zero_le _

end Row19
