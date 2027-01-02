import Frozen

-- The column span is principal, including when the whole matrix is zero.
private lemma outer_product {K : Type} [Field K] {m : ℕ} (M : Frozen.Tensor K m)
    (h : M.rank ≤ 1) :
    ∃ u v : Fin m × Fin m → K, M = Matrix.vecMulVec u v := by
  rw [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨u, hu⟩ := (Submodule.isPrincipal_iff _).mp
    ((Submodule.finrank_le_one_iff_isPrincipal _).mp h)
  have ha (j : Fin m × Fin m) : ∃ c : K, c • u = M.col j := by
    rw [← Submodule.mem_span_singleton, ← hu]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose v hv using ha
  refine ⟨u, v, ?_⟩
  ext i j
  exact (congrFun (hv j) i).symm.trans (mul_comm _ _)

-- Bound the dimension of W by the number of observed coordinates of a linear map.
private lemma observation_bound {K I : Type} [Field K] [Fintype I]
    (W : Submodule K (I → K)) (T : (I → K) →ₗ[K] (I → K))
    (p : I → Prop) [DecidablePred p]
    (h : ∀ x ∈ W, (∀ r, p r → T x r = 0) → x = 0) :
    Module.finrank K W ≤ Fintype.card {r // p r} := by
  let f : W →ₗ[K] ({r // p r} → K) :=
    LinearMap.pi fun r => ((LinearMap.proj r.val).comp T).comp W.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact Subtype.ext (h x.val x.property fun i hi => congrFun hx ⟨i, hi⟩)
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq (Module.finrank_pi K)

private lemma strict_count (m : ℕ) :
    Fintype.card {r : Fin m × Fin m // r.1 < r.2} = m.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

-- For a pair-indexed vector X, this is Z = Xᵀ V.
private def contract {K : Type} [Field K] {m : ℕ} (v : Fin m × Fin m → K) :
    ((Fin m × Fin m) → K) →ₗ[K] ((Fin m × Fin m) → K) where
  toFun x r := ∑ k, v (k, r.2) * x (k, r.1)
  map_add' x y := by
    funext r
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext r
    simp [Finset.mul_sum, mul_left_comm]

private lemma fixed_columns {K : Type} [Field K] {m : ℕ} (B : Frozen.Tensor K m)
    (u v x : Fin m × Fin m → K) (hB : Frozen.cut₂ B = Matrix.vecMulVec u v)
    (hx : x ∈ LinearMap.ker (1 - B).mulVecLin) (i j : Fin m) :
    x (i,j) = ∑ l, u (i,l) * contract v x (l,j) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hx
  refine (congrFun hx (i,j)).trans ?_
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  change (∑ k, B (i,j) (k,l) * x (k,l)) = u (i,l) * ∑ k, v (k,j) * x (k,l)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : B (i,j) (k,l) = u (i,l) * v (k,j) :=
    congrArg (fun N : Frozen.Tensor K m => N (i,l) (k,j)) hB
  rw [he, mul_assoc]

-- If the lower triangle of Z is zero, X = U Z vanishes one column at a time.
-- For column j, entries Z(l,j) above the diagonal use only earlier columns l of X.
private lemma fixed_zero {K : Type} [Field K] {m : ℕ} (B : Frozen.Tensor K m)
    (u v x : Fin m × Fin m → K) (hB : Frozen.cut₂ B = Matrix.vecMulVec u v)
    (hx : x ∈ LinearMap.ker (1 - B).mulVecLin)
    (hz : ∀ r : Fin m × Fin m, ¬ r.1 < r.2 → contract v x r = 0) : x = 0 := by
  have cols (j : Fin m) : ∀ i, x (i,j) = 0 := by
    induction j using Fin.strong_induction_on with
    | h j ih =>
      intro i
      rw [fixed_columns B u v x hB hx]
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : l < j
      · change u (i,l) * (∑ k, v (k,j) * x (k,l)) = 0
        simp [ih l h]
      · rw [hz (l,j) h, mul_zero]
  funext r
  exact cols r.2 r.1

private lemma lower_bound (K : Type) [Field K] (m : ℕ) (B : Frozen.Tensor K m)
    (hb : Frozen.Hyp B) : m.choose 2 ≤ (1 - B).rank := by
  obtain ⟨u, v, hB⟩ := outer_product (Frozen.cut₂ B) hb.2
  let f := (1 - B).mulVecLin
  have hk := observation_bound (LinearMap.ker f) (contract v)
    (fun r => ¬ r.1 < r.2) (fun x hx => fixed_zero B u v x hB hx)
  rw [Fintype.card_subtype_compl (fun r : Fin m × Fin m => r.1 < r.2),
    strict_count] at hk
  have hc := Fintype.card_subtype_le (fun r : Fin m × Fin m => r.1 < r.2)
  rw [strict_count] at hc
  have hn := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hn
  change m.choose 2 ≤ Module.finrank K (LinearMap.range f)
  omega

-- The difference from the swap is determined by its strict upper triangle.
private lemma swap_difference {K : Type} [Field K] {m : ℕ}
    (x : Fin m × Fin m → K) (i j : Fin m) :
    (1 - Frozen.swap K m).mulVecLin x (i,j) = x (i,j) - x (j,i) := by
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type]
  simp [Frozen.swap, ite_mul]

private lemma swap_upper (K : Type) [Field K] (m : ℕ) :
    (1 - Frozen.swap K m).rank ≤ m.choose 2 := by
  rw [Matrix.rank, ← strict_count m]
  apply observation_bound (LinearMap.range (1 - Frozen.swap K m).mulVecLin)
    LinearMap.id (fun r => r.1 < r.2)
  rintro _ ⟨x, rfl⟩ h
  funext ⟨i,j⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h (i,j) hij
  · rw [swap_difference, sub_self]
    rfl
  · have he := h (j,i) hji
    rw [LinearMap.id_apply, swap_difference, sub_eq_zero] at he
    rw [swap_difference, he, sub_self]
    rfl

private lemma plucker : ∀ i i' j j' : Bool, Frozen.delta i i' * Frozen.delta j j' =
    (Frozen.bit i - Frozen.bit j) * (Frozen.bit i' - Frozen.bit j') +
      Frozen.delta i j' * Frozen.delta i' j := by
  intro i i' j j'
  cases i <;> cases i' <;> cases j <;> cases j' <;> decide

private lemma crosses_two : Frozen.Crosses Bool Bool 1 1 := by
  let a : Bool → Bool → Fin 1 → ℤ := fun i j _ => Frozen.bit i - Frozen.bit j
  let c : Bool → Bool → Fin 1 → ℤ := fun i j _ => Frozen.delta i j
  refine ⟨a, a, c, c, ?_⟩
  intro i i' j j'
  simp only [Fintype.sum_unique, a, c, ← plucker]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [Frozen.delta, hi, hj]

private lemma no_three (K : Type) [Field K] :
    ¬ Frozen.CrossesOver K (Fin 3) (Fin 3) 2 1 := by
  rintro ⟨a,b,c,d,h⟩
  let A : Matrix (Fin 3 × Fin 3) (Fin 2) K := Matrix.of fun r k => a r.1 r.2 k
  let D : Matrix (Fin 2) (Fin 3 × Fin 3) K := Matrix.of fun k s => b s.1 s.2 k
  let u : Fin 3 × Fin 3 → K := fun r => c r.1 r.2 0
  let v : Fin 3 × Fin 3 → K := fun s => d s.1 s.2 0
  let B := Frozen.cut₂ (Matrix.vecMulVec u v)
  have hB : Frozen.Hyp B := ⟨by decide, Matrix.rank_vecMulVec_le u v⟩
  have hM : 1 - B = A * D := by
    apply sub_eq_iff_eq_add.mpr
    ext ⟨i,j⟩ ⟨i',j'⟩
    by_cases he : i = i' ∧ j = j' <;>
      simpa [A, D, B, Frozen.cut₂, u, v, Matrix.one_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, he] using h i i' j j'
  have hl := lower_bound K 3 B hB
  rw [hM] at hl
  have hu := (Matrix.rank_mul_le_left A D).trans
    (A.rank_le_card_width.trans_eq (Fintype.card_fin _))
  exact (by decide : ¬ Nat.choose 3 2 ≤ 2) (hl.trans hu)

private lemma no_three_int : ¬ Frozen.Crosses (Fin 3) (Fin 3) 2 1 := by
  rintro ⟨a,b,c,d,h⟩
  apply no_three ℚ
  refine ⟨fun i j k => a i j k, fun i j k => b i j k,
    fun i j k => c i j k, fun i j k => d i j k, ?_⟩
  intro i i' j j'
  by_cases he : i = i' ∧ j = j' <;>
    simpa [he] using congrArg (Int.cast : ℤ → ℚ) (h i i' j j')

theorem frozenCore : Frozen.Statement := by
  refine ⟨lower_bound, plucker, crosses_two, ?_, no_three_int⟩
  intro K _
  let d : Fin 3 × Fin 3 → K := fun r => if r.1 = r.2 then 1 else 0
  have hs : Frozen.Hyp (Frozen.swap K 3) := ⟨by decide, Matrix.rank_vecMulVec_le d d⟩
  refine ⟨no_three K, hs, ?_⟩
  exact le_antisymm (swap_upper K 3) (lower_bound K 3 (Frozen.swap K 3) hs)
