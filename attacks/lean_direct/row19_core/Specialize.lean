import row19_core.Energy

/-! Qualitative specialization for linear forms. One nonvanishing polynomial enforces every
inequality at once. No effective bound on the field or the conjugates is assumed here. -/
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Row19

abbrev Alg := AlgebraicClosure ℚ

theorem clear_model {ι : Type} (A : Finset ι) (g : ι → Alg) :
    ∃ b : ℤ, b ≠ 0 ∧ ∀ x ∈ A, IsIntegral ℤ ((b : Alg) * g x) := by
  have alg (x : ι) : IsAlgebraic ℤ (g x) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Alg).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  choose d hd he using fun x => (alg x).exists_integral_multiple
  refine ⟨∏ x ∈ A, d x, prod_ne_zero_iff.mpr fun x _ => hd x, ?_⟩
  intro x hx
  rw [← prod_erase_mul A d hx, Int.cast_mul, mul_assoc]
  exact (isIntegral_intCast _).mul (by simpa only [zsmul_eq_mul] using he x)

variable {F : Type} [Field F]

def Preserves (A : Finset F) (p : ℕ) {K : Type} [CommMonoid K] (g : F → K) : Prop :=
  ∀ u ∈ tuples A p, ∀ v ∈ tuples A p, (∏ i, u i) = ∏ i, v i →
    (∏ i, g (u i)) = ∏ i, g (v i)

def Model (A : Finset F) (g : F → Alg) : Prop :=
  Set.InjOn g ↑A ∧ (∀ x ∈ A, g x ≠ 0 ∧ IsIntegral ℤ (g x)) ∧ ∀ p, Preserves A p g

omit [Field F] in
theorem model_field {A : Finset F} (g : F → Alg) :
    ∃ K : IntermediateField ℚ Alg, FiniteDimensional ℚ K ∧ ∀ x ∈ A, g x ∈ K := by
  let S : Set Alg := ↑(A.image g)
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral), ?_⟩
  exact fun x hx => IntermediateField.subset_adjoin ℚ S (mem_image_of_mem g hx)

variable [CharZero F] {r : ℕ}

theorem specialize_polynomial (A : Finset F) (hz : 0 ∉ A) (θ : Fin r → F)
    (P : F → MvPolynomial (Fin r) ℚ) (he : ∀ x ∈ A, aeval θ (P x) = x) :
    ∃ g : F → Alg, Model A g := by
  let I := RingHom.ker (aeval θ : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F)
  have : I.IsPrime := RingHom.ker_isPrime _
  let T := (A ×ˢ A).filter (fun q => q.1 ≠ q.2)
  let diff := fun q : F × F => P q.1 - P q.2
  let bad := (∏ x ∈ A, P x) * ∏ q ∈ T, diff q
  have good : bad ∉ I := by
    rw [RingHom.mem_ker]
    unfold bad
    rw [map_mul,map_prod,map_prod]
    apply mul_ne_zero
    · exact prod_ne_zero_iff.mpr fun x hx => by rw [he x hx]; exact fun e => hz (e ▸ hx)
    · refine prod_ne_zero_iff.mpr fun q hq => ?_
      obtain ⟨hm,hn⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂⟩ := mem_product.mp hm
      unfold diff
      rw [map_sub, he _ h₁, he _ h₂]
      exact sub_ne_zero.mpr hn
  have ex : ∃ t ∈ zeroLocus Alg I, aeval t bad ≠ 0 := by
    by_contra! h
    have H := mem_vanishingIdeal_iff.mpr h
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at H
    exact good H
  obtain ⟨t,ht,hg⟩ := ex
  let f := fun x => aeval t (P x)
  unfold bad at hg
  rw [map_mul, map_prod, map_prod, mul_ne_zero_iff] at hg
  have hf : Set.InjOn f ↑A := by
    intro x hx y hy h
    by_contra hne
    have hn := prod_ne_zero_iff.mp hg.2 (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hne⟩)
    exact hn (by simpa only [diff, map_sub, sub_eq_zero] using h)
  obtain ⟨b,hb,hi⟩ := clear_model A f
  have hb' : (b : Alg) ≠ 0 := by exact_mod_cast hb
  refine ⟨fun x => (b : Alg) * f x, fun _ hx _ hy e => hf hx hy (mul_left_cancel₀ hb' e),
    fun x hx => ⟨mul_ne_zero hb' (prod_ne_zero_iff.mp hg.1 x hx), hi x hx⟩, ?_⟩
  intro p u hu v hv huv
  have hmem : (∏ i, P (u i)) - ∏ i, P (v i) ∈ I := by
    rw [RingHom.mem_ker, map_sub, map_prod, map_prod, sub_eq_zero]
    simpa only [show (fun i => aeval θ (P (u i))) = u from funext fun i =>
      he _ (Fintype.mem_piFinset.mp hu i), show (fun i => aeval θ (P (v i))) = v from
        funext fun i => he _ (Fintype.mem_piFinset.mp hv i)] using huv
  have eq := mem_zeroLocus_iff.mp ht _ hmem
  rw [map_sub, map_prod, map_prod, sub_eq_zero] at eq
  rw [prod_mul_distrib, prod_mul_distrib]
  exact congrArg _ eq

def Presented (A : Finset F) (N r : ℕ) (θ : Fin r → F) (m : F → Fin r → ℤ) : Prop :=
  ∀ x ∈ A, (∀ j, (m x j).natAbs ≤ N) ∧ ∑ j, (m x j : F) * θ j = x

/-- Stronger arity quantifier than a single prescribed p, without an effective house price. -/
theorem specialize {A : Finset F} (hz : 0 ∉ A) {N : ℕ} {θ : Fin r → F}
    {m : F → Fin r → ℤ} (hp : Presented A N r θ m) :
    ∃ g : F → Alg, Model A g := by
  apply specialize_polynomial A hz θ (fun x => ∑ j, C (m x j : ℚ) * X j)
  intro x hx
  simpa [map_sum, aeval_X, aeval_C] using (hp x hx).2

omit [CharZero F] in
theorem transfer_fibres {A : Finset F} {K : Type} [CommMonoid K] {p U : ℕ}
    {g : F → K} (hi : Set.InjOn g ↑A) (hp : Preserves A p g)
    (hb : FibreBound (A.image g) p U) : FibreBound A p U := by
  intro x
  by_cases h : ∃ u ∈ tuples A p, (∏ i, u i) = x
  · obtain ⟨u,hu,rfl⟩ := h
    apply le_trans _ (hb (∏ i, g (u i)))
    apply card_le_card_of_injOn (fun v : Fin p → F => g ∘ v)
    · intro v hv
      obtain ⟨hv',he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
        mem_image_of_mem g (Fintype.mem_piFinset.mp hv' i)), hp v hv' u hu he⟩
    · intro v hv w hw e
      exact funext fun i => hi (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i)
        (Fintype.mem_piFinset.mp (mem_filter.mp hw).1 i) (congrFun e i)
  · rw [filter_false_of_mem (fun u hu e => h ⟨u,hu,e⟩), card_empty]
    exact Nat.zero_le _

/-- Divisor, dyadic and unit counting need only bound the set of possible factors. -/
theorem factor_fibres {K : Type} [CommMonoid K] {B : Finset K} {p L : ℕ}
    (h : ∀ x, ∃ S : Finset K, #S ≤ L ∧
      ∀ v ∈ tuples B p, (∏ i, v i) = x → ∀ i, v i ∈ S) :
    FibreBound B p (L^p) := by
  intro x
  obtain ⟨S,hs,hv⟩ := h x
  apply le_trans _ ((card_tuples S p).le.trans (Nat.pow_le_pow_left hs p))
  apply card_le_card
  intro v he
  obtain ⟨ht,hp⟩ := mem_filter.mp he
  exact Fintype.mem_piFinset.mpr (hv v ht hp)
end Row19
