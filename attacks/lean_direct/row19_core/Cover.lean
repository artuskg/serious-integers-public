import row19_core.Divisors

/-! The stronger energy version of P′ permits overlaps and either product input.
Assign each point to one set before applying Cauchy–Schwarz. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19
variable {F ι : Type} [Field F] {A C : Finset F} {p U : ℕ}

theorem fibre_mono {B : Finset F} (hs : B ⊆ A) (hf : FibreBound A p U) : FibreBound B p U := by
  intro x
  apply le_trans _ (hf x)
  exact card_le_card (filter_subset_filter _ fun _ hv =>
    Fintype.mem_piFinset.mpr fun i => hs (Fintype.mem_piFinset.mp hv i))

theorem sum_ambient {B : Finset F} (hs : B ⊆ A) (C : Finset F) :
    ∑ x ∈ A*C, reps B C x ^ 2 = energy B C := by
  symm
  apply sum_subset (mul_subset_mul hs (Subset.refl C))
  intro x _ hx
  rw [reps_card, filter_false_of_mem, card_empty]
  · simp
  · intro q hq he
    exact hx (mem_mul.mpr ⟨_,(mem_product.mp hq).1,_,(mem_product.mp hq).2,he⟩)

theorem partition_cs (J : Finset ι) (f : F → ι) (hf : ∀ a ∈ A, f a ∈ J) (C : Finset F) :
    energy A C ≤ #J * ∑ i ∈ J, energy (A.filter fun a => f a = i) C := by
  let T := fun i => A.filter fun a => f a = i
  have reps_eq (x : F) : reps A C x = ∑ i ∈ J, reps (T i) C x :=
    (sum_fiberwise_of_maps_to hf
      (fun a => ∑ z ∈ C, if a*z = x then (1 : ℕ) else 0)).symm
  calc
    _ ≤ ∑ x ∈ A*C, #J * ∑ i ∈ J, reps (T i) C x ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      rw [reps_eq]
      simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℕ)) (fun i => reps (T i) C x)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      exact congrArg (#J * ·) (sum_congr rfl fun i _ => sum_ambient (filter_subset _ _) C)

theorem cover_energy {J : Finset ι} {S : ι → Finset F} (ha : A.Nonempty)
    (za : 0 ∉ A) (zc : 0 ∉ C) (cover : A ⊆ J.biUnion S) {Y : ℝ} (hy : 0 ≤ Y)
    (hp : 0 < p) (hf : ∀ i ∈ J, ∃ U, FibreBound (S i) p U ∧ (#C : ℝ) * U ≤ Y^p) :
    (energy A C : ℝ) ≤ (#A : ℝ) * #C * (#J * Y) := by
  obtain ⟨a,ha'⟩ := ha
  obtain ⟨j,_,_⟩ := mem_biUnion.mp (cover ha')
  have pick (x : F) : ∃ i, x ∈ A → i ∈ J ∧ x ∈ S i := by
    by_cases h : x ∈ A
    · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (cover h)
      exact ⟨i, fun _ => ⟨hi,hx⟩⟩
    · exact ⟨j,fun hx => (h hx).elim⟩
  choose f h using pick
  let T := fun i => A.filter fun x => f x = i
  have hm : ∀ x ∈ A, f x ∈ J := fun x hx => (h x hx).1
  have sumT : ∑ i ∈ J, (#(T i) : ℝ) = #A := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := A) (t := J) (f := f) hm).symm
  have bound (i : ι) (hi : i ∈ J) : (energy (T i) C : ℝ) ≤ (#(T i) : ℝ) * #C * Y := by
    obtain ⟨u,hu,hcost⟩ := hf i hi
    have sub : T i ⊆ S i := by
      intro x hx
      obtain ⟨hx',he⟩ := mem_filter.mp hx
      exact he ▸ (h x hx').2
    exact energy_le (fun e => za (mem_filter.mp e).1) zc hp (fibre_mono sub hu) hy hcost
  calc
    _ ≤ (#J : ℝ) * ∑ i ∈ J, (energy (T i) C : ℝ) := by exact_mod_cast partition_cs J f hm C
    _ ≤ (#J : ℝ) * ∑ i ∈ J, (#(T i) : ℝ) * #C * Y :=
      mul_le_mul_of_nonneg_left (sum_le_sum bound) (by positivity)
    _ = _ := by rw [← sum_mul, ← sum_mul, sumT]; ring

theorem priced_cover_energy {J : Finset ι} {S : ι → Finset F} {N t : ℕ}
    (ha : A.Nonempty) (za : 0 ∉ A) (zc : 0 ∉ C)
    (hn : 1 < N) (ht : 0 < t) (hcN : #C ≤ N)
    (cover : A ⊆ J.biUnion S) (cost : (#J : ℝ) ≤ ((N : ℝ)^(1 / (t : ℝ)))^(1/2 : ℝ))
    (hf : ∀ i ∈ J, ∃ U, FibreBound (S i) (4*t) U ∧ (U : ℝ) ≤ (N : ℝ)^(37/100 : ℝ)) :
    (energy A C : ℝ) ≤ (#A : ℝ) * #C * ((N : ℝ)^(1 / (t : ℝ)))^(337/400 : ℝ) := by
  let X := (N : ℝ)^(1 / (t : ℝ))
  have hx : 0 < X := by unfold X; positivity
  have h₁ (i : ι) (hi : i ∈ J) : ∃ U, FibreBound (S i) (4*t) U ∧
      (#C : ℝ) * U ≤ (X^(137/400 : ℝ))^(4*t) := by
    obtain ⟨u,hu,he⟩ := hf i hi
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    exact ⟨u,hu,price_pow (β := 137/400) hn hcN he (by push_cast; field_simp; norm_num)⟩
  apply (cover_energy ha za zc cover (by positivity) (by positivity) h₁).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ X^(137/400 : ℝ))).trans
  change X^(1/2 : ℝ) * X^(137/400 : ℝ) ≤ _
  rw [← Real.rpow_add hx, show (1/2 + 137/400 : ℝ) = 337/400 by norm_num]

theorem factorial_price {N : ℕ} (hn : 1 < N) (hd : DivisorPrice N p) :
    (p.factorial : ℝ) ≤ (N : ℝ)^(37/100 : ℝ) := by
  have h := hd 1 (by decide) (by exact Nat.one_le_pow _ _ (by omega))
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply (Nat.factorial_le_pow p).trans
  exact Nat.pow_le_pow_left (by simp; omega) _

theorem progression_cover [CharZero F] {J : Finset ι} {S : ι → Finset F} {N t : ℕ}
    (ha : A.Nonempty) (za : 0 ∉ A) (zc : 0 ∉ C)
    (hn : 1 < N) (ht : 0 < t) (hcN : #C ≤ N)
    (cover : A ⊆ J.biUnion S) (cost : (#J : ℝ) ≤ ((N : ℝ)^(1 / (t : ℝ)))^(1/2 : ℝ))
    (hd : DivisorPrice N (4*t))
    (ap : ∀ i ∈ J, ∃ α β L, Progression (S i) α β L ∧ L ≤ N ∧
      (Forced α L (4*t) → NormFactors (S i) α β N (4*t))) :
    (energy A C : ℝ) ≤ (#A : ℝ) * #C * ((N : ℝ)^(1 / (t : ℝ)))^(337/400 : ℝ) := by
  apply priced_cover_energy ha za zc hn ht hcN cover cost
  intro i hi
  obtain ⟨_,_,_,hp,_,h⟩ := ap i hi
  exact priced_progression hp (factorial_price hn hd) hd h
end Row19
