import Frozen

-- GLN stocks, tensor classes and the common spectral point
private theorem repUniv_eq {A : Type} {a b : Fintype A} :
    @Finset.univ A a = @Finset.univ A b :=
  congrArg (@Finset.univ A) (Subsingleton.elim a b)

open OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open RamanujanBound.HardFields
open Filter
open scoped Classical
open Far SiteTensor
open Catalyst CatalystSubstitution CorrectionBatch

private theorem repCommon_order {K I A B : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype A] [Fintype B] {f : (I → A) → K} {g : (I → B) → K} (hg : g ≠ 0) :
    ofRaw (Frozen.common f) ≤ ofRaw (Frozen.common g) ↔ st f ≤ st g := by
  rw [ofRaw_le_iff]
  constructor
  · rintro ⟨M, hM⟩
    apply Far.Res.le
    exact ⟨M, fun x => (hM x).trans (Finset.sum_congr repUniv_eq fun _ _ => mul_comm _ _)⟩
  · intro h
    obtain ⟨M, hM⟩ := res_of_le h hg
    exact ⟨M, fun x => (hM x).trans (Finset.sum_congr repUniv_eq fun _ _ => mul_comm _ _)⟩

private theorem repStock_exists {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] (s : Stock K I) :
    ∃ X : TensorClass.{0} I K, ∀ {A : Type} [Fintype A] {f : (I → A) → K},
      f ≠ 0 → st f = s → X = ofRaw (Frozen.common f) := by
  obtain ⟨B, instB, g, hg, rfl⟩ := st_surj s
  refine ⟨ofRaw (Frozen.common g), ?_⟩
  intro A instA f hf he
  exact le_antisymm ((repCommon_order hf).mpr he.ge) ((repCommon_order hg).mpr he.le)

private noncomputable def repStock {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] (s : Stock K I) : TensorClass.{0} I K :=
  (repStock_exists s).choose

private theorem repStock_st {K I A : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype A] {f : (I → A) → K} (hf : f ≠ 0) :
    repStock (st f) = ofRaw (Frozen.common f) :=
  (repStock_exists (st f)).choose_spec hf rfl

private theorem repStock_order {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] {s t : Stock K I} : repStock s ≤ repStock t ↔ s ≤ t := by
  obtain ⟨A, instA, f, hf, rfl⟩ := st_surj s
  obtain ⟨B, instB, g, hg, rfl⟩ := st_surj t
  rw [repStock_st hf, repStock_st hg]
  exact repCommon_order hg

private theorem repStock_mul {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] (s t : Stock K I) : repStock (s * t) = repStock s * repStock t := by
  obtain ⟨A, instA, f, hf, rfl⟩ := st_surj s
  obtain ⟨B, instB, g, hg, rfl⟩ := st_surj t
  rw [← st_tens hf hg, repStock_st (tens_ne hf hg), repStock_st hf, repStock_st hg]
  rfl

private theorem repStock_one {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] : repStock (1 : Stock K I) = 1 := by
  rw [← st_unit, repStock_st one_ne_zero]
  rfl

private theorem repStock_pow {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] (s : Stock K I) (n : ℕ) : repStock (s ^ n) = repStock s ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, repStock_one]
  | succ n ih => rw [pow_succ, repStock_mul, ih, pow_succ]

private theorem repStock_ne {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] (s : Stock K I) : repStock s ≠ 0 := by
  obtain ⟨A, instA, f, hf, rfl⟩ := st_surj s
  rw [repStock_st hf, ne_eq, ofRaw_eq_zero_iff]
  exact hf

private theorem repExtend_eq_push {A B K : Type} [Fintype A] [Field K]
    {f : A → B} (hf : Function.Injective f) (g : A → K) :
    Function.extend f g 0 = pushCoeff f g := by
  funext b
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h
    rw [hf.extend_apply]
    simp [pushCoeff, hf.eq_iff]
  · rw [Function.extend_apply' _ _ _ h]
    simp [pushCoeff, not_exists.mp h]

private theorem repPad_eq {K I : Type} [Field K] [Fintype I]
    (T : Raw.{0} I K) : ofRaw (Frozen.common (Frozen.pad T)) = ofRaw T := by
  let e : ∀ i, T.Leg i ↪ Σ j, T.Leg j :=
    fun i => ⟨Sigma.mk i, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have hi : Function.Injective (fun (x : ∀ i, T.Leg i) i => e i (x i)) :=
    fun _ _ h => funext fun i => (e i).injective (congrFun h i)
  have he : Frozen.pad T = pushCoeff (fun x i => e i (x i)) T.coeff :=
    repExtend_eq_push hi T.coeff
  rw [he, ofRaw_eq_iff]
  exact (equivalent_pushCoeff (B := fun _ => Σ j, T.Leg j) e T.coeff).symm

private theorem repStock_pad {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] {T : Raw.{0} I K} (hT : T.coeff ≠ 0) :
    repStock (st (Frozen.pad T)) = ofRaw T := by
  have hn : Frozen.pad T ≠ 0 := by
    intro h
    apply hT
    rw [← ofRaw_eq_zero_iff, ← repPad_eq T, ofRaw_eq_zero_iff]
    exact h
  exact (repStock_st hn).trans (repPad_eq T)

private theorem repStock_surj {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    [Nonempty I] {X : TensorClass.{0} I K} (hX : X ≠ 0) :
    ∃ s : Stock K I, repStock s = X := by
  induction X using Quotient.inductionOn with
  | h T =>
    exact ⟨st (Frozen.pad T), repStock_pad (fun h => hX ((ofRaw_eq_zero_iff T).mpr h))⟩

private theorem repSplits {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] {t : Stock K I} {r : J → Stock K I} :
    Splits t r ↔ repStock t ≤ ∑ j, repStock (r j) := by
  obtain ⟨A, _, f, hf, rfl⟩ := st_surj t
  have compare (g : (I → A) → K) (s : Stock K I) :
      st g ≤ s ↔ ofRaw (Frozen.common g) ≤ repStock s := by
    by_cases hg : g = 0
    · rw [hg, st_zero, (ofRaw_eq_zero_iff (Frozen.common (0 : (I → A) → K))).mpr rfl]
      exact iff_of_true (Stock.one_le _) (zero_le_tensor _)
    rw [← repStock_st hg, repStock_order]
  rw [repStock_st hf]
  constructor
  · intro h
    obtain ⟨g, hg, e⟩ := h A f le_rfl
    have he : f = ∑ j, g j := by
      funext x
      rw [Finset.sum_apply, e]
    rw [he]
    exact (ordinary_sum_le (A := fun _ : I => A) g).trans
      (Finset.sum_le_sum fun j _ => (compare _ _).mp (hg j))
  · intro h
    obtain ⟨g, e, hg⟩ := images_of_le_sum (Frozen.common f) (fun j => repStock (r j)) h
    refine splits_of_sum hf g (fun j => (compare _ _).mpr (hg j)) ?_
    intro x
    exact (congrFun e x).trans (Finset.sum_apply _ _ _)

private theorem diagRep (K I A : Type) [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [Nonempty A] :
    repStock (st (fun x : I → A => (ind (∀ i j, x i = x j) : K))) =
      (Fintype.card A : TensorClass.{0} I K) := by
  have hf : (fun x : I → A => (ind (∀ i j, x i = x j) : K)) ≠ 0 := by
    intro h
    have he := congrFun h (fun _ => Classical.arbitrary A)
    simp [ind] at he
  have he : (fun x : I → A => (ind (∀ i j, x i = x j) : K)) =
      (Raw.diagonal I K A).coeff := by
    funext x
    let i₀ : I := Classical.arbitrary I
    have h : (∀ i j, x i = x j) ↔ ∀ i, x i = x i₀ :=
      ⟨fun e i => e i i₀, fun e i j => (e i).trans (e j).symm⟩
    simp only [Raw.diagonal_coeff_at i₀, ind, h]
  rw [repStock_st hf, he]
  exact ofRaw_diagonal_eq_natCast I K A

private noncomputable def diagStock (K I : Type) [Field K] [Fintype I] [DecidableEq I]
    (n : ℕ) : Stock K I :=
  st (fun x : I → Fin n => ind (∀ i j, x i = x j))

private theorem diagStockRep (K I : Type) [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    {n : ℕ} (hn : 0 < n) :
    repStock (diagStock K I n) = (n : TensorClass.{0} I K) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin, diagStock] using diagRep K I (Fin n)

private theorem diagPrice {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    {u : Stock K I → ℝ} (hu : IsMonotoneAdditiveOnTensorsPrice u) {s : Stock K I} {n : ℕ}
    (hs : repStock s = (n : TensorClass.{0} I K)) :
    u s = Real.logb 2 n * Frozen.binaryScale u := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => repStock_ne s (by rw [hs, h, Nat.cast_zero])
  have hinj : Function.Injective (repStock (K := K) (I := I)) :=
    fun _ _ e => le_antisymm (repStock_order.mp e.le) (repStock_order.mp e.ge)
  have hs' : s = diagStock K I n := hinj (hs.trans (diagStockRep K I hn).symm)
  have hb : Frozen.binaryScale u = u (diagStock K I 2) := by
    unfold Frozen.binaryScale
    apply congrArg u
    apply hinj
    rw [diagStockRep K I (by decide : 0 < 2), diagRep K I Bool, Fintype.card_bool]
  rw [hs', hb, mul_comm]
  refine dimension_price_eq_logb (p := fun i => u (diagStock K I i)) ?_ ?_ ?_ hn
  · intro i j hi hij
    apply hu.mono
    apply repStock_order.mp
    rw [diagStockRep K I hi, diagStockRep K I (hi.trans_le hij),
      ← ofRaw_diagonal_fin_eq_natCast I K i, ← ofRaw_diagonal_fin_eq_natCast I K j]
    exact Raw.diagonal_restricts_of_embedding I K (Fin.castLEEmb hij)
  · have h : diagStock K I 1 = 1 := by
      apply hinj
      rw [diagStockRep K I Nat.one_pos, Nat.cast_one, repStock_one]
    rw [h, hu.one]
  · intro i j hi hj
    rw [← hu.mul]
    apply congrArg u
    apply hinj
    rw [diagStockRep K I (mul_pos hi hj), repStock_mul, diagStockRep K I hi,
      diagStockRep K I hj, Nat.cast_mul]

private theorem diagZero {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    {u : Stock K I → ℝ} (hu : IsMonotoneAdditiveOnTensorsPrice u)
    (hz : Frozen.binaryScale u = 0) (t : Stock K I) : u t = 0 := by
  obtain ⟨n, hn⟩ := SiteTensor.exists_le_natCast (repStock t)
  have hpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.cast_zero] at hn
    exact repStock_ne t (le_antisymm hn (zero_le_tensor _))
  have hr := diagStockRep K I hpos
  have bound := hu.mono (repStock_order.mp (hn.trans_eq hr.symm))
  rw [diagPrice hu hr, hz, mul_zero] at bound
  exact le_antisymm bound (hu.nonneg t)

private theorem diagNat {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    {u : Stock K I → ℝ} (hu : IsMonotoneAdditiveOnTensorsPrice u)
    (hz : Frozen.binaryScale u ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ s : Stock K I, repStock s = (n : TensorClass.{0} I K) ∧
      (2 : ℝ) ^ (u s / Frozen.binaryScale u) = (n : ℝ) := by
  have hr := diagStockRep K I (Nat.pos_of_ne_zero hn)
  refine ⟨_, hr, ?_⟩
  rw [diagPrice hu hr, mul_div_cancel_right₀ _ hz]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

private theorem bucketNumbers (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (n : ℕ) (_hn : 0 < n) :
    ∃ m : Fin n → ℕ, (∀ j, 0 < m j) ∧
      (∀ j, (m j : ℝ) * A^(j.val+1) * B^(n-j.val) ≤ 2*A*B*(A+B)^n) ∧
      ∀ (k : ℕ) (j : Fin n) (s : Finset ℕ),
        (∀ i ∈ s, j.val*k ≤ i ∧ i ≤ (j.val+1)*k ∧ i ≤ n*k) →
        ∑ i ∈ s, (n*k).choose i ≤ (m j)^k := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let d : Fin n → ℝ := fun j => A^j.val * B^(n-(j.val+1))
  have hd (j : Fin n) : 0 < d j := by unfold d; positivity
  let m : Fin n → ℕ := fun j => ⌈(A+B)^n / d j⌉₊
  have hq (j : Fin n) : 0 < (A+B)^n / d j := div_pos (by positivity) (hd j)
  refine ⟨m, fun j => Nat.ceil_pos.mpr (hq j), ?_, ?_⟩
  · intro j
    have hsmall : d j ≤ (A+B)^n := by
      calc
        _ ≤ (A+B)^j.val * (A+B)^(n-(j.val+1)) :=
          mul_le_mul (pow_le_pow_left₀ hA0.le (le_add_of_nonneg_right hB0.le) _)
            (pow_le_pow_left₀ hB0.le (le_add_of_nonneg_left hA0.le) _)
            (by positivity) (by positivity)
        _ ≤ (A+B)^n := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (hA.trans (le_add_of_nonneg_right hB0.le)) (by omega)
    have hm : (m j : ℝ) * d j ≤ 2 * (A+B)^n := by
      calc
        _ ≤ ((A+B)^n / d j + 1) * d j :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (hq j).le).le (hd j).le
        _ = (A+B)^n + d j := by rw [add_mul, div_mul_cancel₀ _ (hd j).ne', one_mul]
        _ ≤ 2 * (A+B)^n := by linarith only [hsmall]
    calc
      _ = (m j : ℝ) * d j * (A*B) := by
        have hb : B^(n-j.val) = B^(n-(j.val+1)) * B := by
          rw [← pow_succ, show n-(j.val+1)+1 = n-j.val by omega]
        rw [hb, pow_succ]
        unfold d
        ring
      _ ≤ 2 * (A+B)^n * (A*B) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  · intro k j s hs
    have hsub : s ⊆ Finset.range (n*k+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i hi).2.2)
    have hceil : (A+B)^n ≤ d j * (m j : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ (hd j)).mp (Nat.le_ceil _)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum, Nat.cast_pow]
    apply (mul_le_mul_iff_right₀ (pow_pos (hd j) k)).mp
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ s, A^i * B^(n*k-i) * ((n*k).choose i : ℝ) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold d
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.sub_mul]
        exact mul_le_mul (pow_le_pow_right₀ hA (hs i hi).1)
          (pow_le_pow_right₀ hB (Nat.sub_le_sub_left (hs i hi).2.1 _))
          (by positivity) (by positivity)
      _ ≤ (A+B)^(n*k) := by
        rw [add_pow]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (d j)^k * (m j : ℝ)^k := by
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hceil k

private theorem bucketBound {I K : Type} [Fintype I] [Nonempty I] [Field K]
    (X Y : TensorClass.{0} I K) (hX : X ≠ 0) (hY : Y ≠ 0)
    (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (n : ℕ) (hn : 0 < n) :
    ∃ m : Fin n → ℕ, (∀ j, 0 < m j) ∧
      (∀ j, (m j : ℝ) * A^(j.val+1) * B^(n-j.val) ≤ 2*A*B*(A+B)^n) ∧
      ∀ k : ℕ, ((X+Y)^n)^k ≤
        ∑ j : Fin n, ((m j : TensorClass.{0} I K)*X^(j.val+1)*Y^(n-j.val))^k := by
  obtain ⟨m, hm, hcost, hcount⟩ := bucketNumbers A B hA hB n hn
  refine ⟨m, hm, hcost, ?_⟩
  intro k
  let inst : AddLeftMono (TensorClass.{0} I K) :=
    ⟨fun _ _ _ h => SiteTensor.add_mono le_rfl h⟩
  have hcast : Monotone (fun i : ℕ => (i : TensorClass.{0} I K)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Nat.cast_succ]
    exact (add_zero _).symm.le.trans (SiteTensor.add_mono le_rfl (zero_le_tensor _))
  have hpow (Z : TensorClass.{0} I K) (hZ : Z ≠ 0) :
      Monotone (fun i : ℕ => Z^i) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [pow_succ]
    exact (mul_one _).symm.le.trans (SiteTensor.mul_mono le_rfl (one_le_of_ne_zero hZ))
  let slot (i : ℕ) : Fin n :=
    ⟨min (n-1) (i/k), lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn (by decide))⟩
  have hslot (i : ℕ) (hi : i ≤ n*k) :
      (slot i).val*k ≤ i ∧ i ≤ ((slot i).val+1)*k := by
    change min (n-1) (i/k)*k ≤ i ∧ i ≤ (min (n-1) (i/k)+1)*k
    refine ⟨(Nat.mul_le_mul_right k (min_le_right _ _)).trans (Nat.div_mul_le_self i k), ?_⟩
    rcases min_choice (n-1) (i/k) with e | e
    · rw [e, Nat.sub_add_cancel hn]
      exact hi
    · rw [e]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk, Nat.mul_zero] at hi ⊢
        exact hi
      · exact ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)).le
  rw [← pow_mul, add_pow, ← Finset.sum_fiberwise _ slot]
  apply Finset.sum_le_sum
  intro j _
  let s := (Finset.range (n*k+1)).filter (fun i => slot i = j)
  have hs (i : ℕ) (hi : i ∈ s) : j.val*k ≤ i ∧ i ≤ (j.val+1)*k ∧ i ≤ n*k := by
    obtain ⟨hi', e⟩ := Finset.mem_filter.mp hi
    have hi'' := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
    have h := hslot i hi''
    rw [e] at h
    exact ⟨h.1, h.2, hi''⟩
  calc
    _ ≤ ∑ i ∈ s, X^((j.val+1)*k) * Y^((n-j.val)*k) *
        ((n*k).choose i : TensorClass.{0} I K) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hlo, hhi, _⟩ := hs i hi
      apply SiteTensor.mul_mono _ le_rfl
      apply SiteTensor.mul_mono (hpow X hX hhi)
      rw [Nat.sub_mul]
      exact hpow Y hY (Nat.sub_le_sub_left hlo _)
    _ ≤ X^((j.val+1)*k) * Y^((n-j.val)*k) * ((m j ^ k : ℕ) : TensorClass.{0} I K) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      exact SiteTensor.mul_mono le_rfl (hcast (hcount k j s hs))
    _ = _ := by
      rw [Nat.cast_pow, pow_mul, pow_mul, mul_pow, mul_pow]
      ac_rfl

private theorem r1ValuePower {I K : Type} [Fintype I] [Nonempty I] [Field K]
    (V : TensorClass.{0} I K → ℝ) (v1 : V 1 = 1)
    (vm : ∀ X Y, V (X * Y) = V X * V Y)
    (X : TensorClass.{0} I K) (n : ℕ) : V (X ^ n) = V X ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, v1]
  | succ n ih => rw [pow_succ, vm, ih, pow_succ]

private theorem lowerSum :
    ∀ {I K : Type} [Fintype I] [Nonempty I] [Field K] (V : TensorClass.{0} I K → ℝ),
      V 0 = 0 → V 1 = 1 → Monotone V → (∀ n : ℕ, V n = n) →
      (∀ X Y, V (X*Y) = V X * V Y) → ∀ X Y, V X + V Y ≤ V (X+Y) := by
  intro I K _ _ _ V v0 v1 vmono vn vm X Y
  have vp := r1ValuePower V v1 vm
  have h0 : 0 ≤ V (X + Y) := v0 ▸ vmono (zero_le_tensor (X + Y))
  apply le_of_pow_le_polynomial_mul_pow h0 1
  intro n _
  rw [add_pow, pow_one]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      V X ^ i * V Y ^ (n-i) * ↑(n.choose i) ≤ V (X+Y) ^ n := by
    let f (a : ℕ) := X ^ a * Y ^ (n-a) * ↑(n.choose a)
    have hle : f i ≤ (X+Y)^n := by
      rw [add_pow, ← Finset.sum_erase_add _ f hi]
      simpa only [zero_add] using SiteTensor.add_mono
        (zero_le_tensor (∑ a ∈ (Finset.range (n+1)).erase i, f a)) (le_refl (f i))
    simpa only [f, vm, vp, vn] using vmono hle
  simpa only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    Finset.sum_le_card_nsmul _ _ _ hterm

private theorem upperSum :
    ∀ {I K : Type} [Fintype I] [Nonempty I] [Field K] (V : TensorClass.{0} I K → ℝ),
      V 0 = 0 → V 1 = 1 → Monotone V → (∀ n : ℕ, V n = n) →
      (∀ X Y, V (X*Y) = V X * V Y) →
      (∀ (n : ℕ) (T : TensorClass.{0} I K) (R : Fin n → TensorClass.{0} I K) (m : ℝ),
        1 ≤ m → (∀ j, R j ≠ 0) → (∀ j, V (R j) ≤ m) →
        (∀ k : ℕ, T^k ≤ ∑ j, (R j)^k) → V T ≤ m) →
      ∀ X Y, V (X+Y) ≤ V X + V Y := by
  intro I K _ _ _ V v0 v1 vmono vn vm menu X Y
  by_cases hx : X = 0
  · simp only [hx, v0, zero_add, le_refl]
  by_cases hy : Y = 0
  · simp only [hy, v0, add_zero, le_refl]
  have hX : 1 ≤ V X := v1 ▸ vmono (SiteTensor.one_le_of_ne_zero hx)
  have hY : 1 ≤ V Y := v1 ▸ vmono (SiteTensor.one_le_of_ne_zero hy)
  have hZ : 1 ≤ V X + V Y := by linarith
  have hZ0 : 0 ≤ V X + V Y := zero_le_one.trans hZ
  have hC : 1 ≤ 2 * V X * V Y :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hX) hY
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (2 * V X * V Y) (show (1 : ℝ) < 2 by norm_num)
  apply le_of_pow_le_polynomial_mul_pow hZ0 L
  intro n hn
  obtain ⟨m, hm, hb, hs⟩ := bucketBound X Y hx hy (V X) (V Y) hX hY n hn
  let R (j : Fin n) := (m j : TensorClass.{0} I K) * X^(j.val+1) * Y^(n-j.val)
  have vp := r1ValuePower V v1 vm
  have hr (j : Fin n) :
      V (R j) = (m j : ℝ) * V X^(j.val+1) * V Y^(n-j.val) := by
    simp only [R, vm, vn, vp]
  have hrne (j : Fin n) : R j ≠ 0 := by
    have hv : 0 < V (R j) := by
      rw [hr]
      have hmj : 0 < (m j : ℝ) := Nat.cast_pos.mpr (hm j)
      have hxp := zero_lt_one.trans_le hX
      have hyp := zero_lt_one.trans_le hY
      positivity
    intro he
    rw [he, v0] at hv
    exact lt_irrefl _ hv
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [← vp]
  calc
    V ((X+Y)^n) ≤ 2 * V X * V Y * (V X + V Y)^n :=
      menu n _ R _ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hZ)) hrne
        (fun j => (hr j).trans_le (hb j)) hs
    _ ≤ ((n : ℝ) + 1)^L * (V X + V Y)^n :=
      mul_le_mul_of_nonneg_right
        (hL.le.trans (pow_le_pow_left₀ (by norm_num) h2 L)) (pow_nonneg hZ0 n)

private theorem forwardPrice {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    (_hi : 2 ≤ Fintype.card I) (u : Stock K I → ℝ) (hu : IsMonotoneAdditiveOnTensorsPrice u) :
    (Frozen.binaryScale u = 0 → ∀ T, u T = 0) ∧
    (Frozen.binaryScale u ≠ 0 →
      ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
        ∀ T : Raw.{0} I K, (φ.val (ofRaw T) : ℝ) = Frozen.rawValue u T) := by
  refine ⟨diagZero hu, ?_⟩
  intro hc
  have hpos : 0 < Frozen.binaryScale u :=
    lt_of_le_of_ne (by unfold Frozen.binaryScale; exact hu.nonneg _) hc.symm
  let V (X : TensorClass.{0} I K) : ℝ :=
    if h : X ≠ 0 then (2 : ℝ) ^ (u (repStock_surj h).choose / Frozen.binaryScale u) else 0
  have value (s : Stock K I) :
      V (repStock s) = (2 : ℝ) ^ (u s / Frozen.binaryScale u) := by
    have e := (repStock_surj (repStock_ne s)).choose_spec
    have eq : (repStock_surj (repStock_ne s)).choose = s :=
      le_antisymm (repStock_order.mp e.le) (repStock_order.mp e.ge)
    unfold V
    rw [dite_eq_left (repStock_ne s), eq]
  have zero : V 0 = 0 := by simp [V]
  have one : V 1 = 1 := by
    rw [← repStock_one, value, hu.one, zero_div, Real.rpow_zero]
  have nonneg (X : TensorClass.{0} I K) : 0 ≤ V X := by
    by_cases h : X = 0
    · rw [h, zero]
    obtain ⟨s, rfl⟩ := repStock_surj h
    rw [value]
    exact Real.rpow_nonneg (by norm_num) _
  have mono : Monotone V := by
    intro X Y h
    by_cases hx : X = 0
    · rw [hx, zero]
      exact nonneg _
    have hy : Y ≠ 0 := fun e => hx (le_antisymm (h.trans_eq e) (zero_le_tensor X))
    obtain ⟨s, rfl⟩ := repStock_surj hx
    obtain ⟨t, rfl⟩ := repStock_surj hy
    rw [value, value]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((hu.div hpos).mono (repStock_order.mp h))
  have mul (X Y : TensorClass.{0} I K) : V (X * Y) = V X * V Y := by
    by_cases hx : X = 0
    · rw [hx, zero_mul, zero, zero_mul]
    by_cases hy : Y = 0
    · rw [hy, mul_zero, zero, mul_zero]
    obtain ⟨s, rfl⟩ := repStock_surj hx
    obtain ⟨t, rfl⟩ := repStock_surj hy
    rw [← repStock_mul, value, value, value, hu.mul, add_div, Real.rpow_add (by norm_num)]
  have nat (n : ℕ) : V n = n := by
    by_cases hn : n = 0
    · rw [hn, Nat.cast_zero, Nat.cast_zero, zero]
    obtain ⟨s, e, p⟩ := diagNat hu hc n hn
    rw [← e, value, p]
  have menu (n : ℕ) (T : TensorClass.{0} I K) (R : Fin n → TensorClass.{0} I K)
      (m : ℝ) (hm : 1 ≤ m) (hr : ∀ j, R j ≠ 0) (hv : ∀ j, V (R j) ≤ m)
      (hs : ∀ k : ℕ, T ^ k ≤ ∑ j, (R j) ^ k) : V T ≤ m := by
    by_cases ht : T = 0
    · rw [ht, zero]
      exact zero_le_one.trans hm
    obtain ⟨t, rfl⟩ := repStock_surj ht
    choose r e using fun j => repStock_surj (hr j)
    have build : Builds t (Set.range r) := by
      refine ⟨Fin n, inferInstance, r, Set.mem_range_self, fun k => repSplits.mpr ?_⟩
      simpa only [repStock_pow, e] using hs k
    have logbound (s : Stock K I) :
        u s / Frozen.binaryScale u ≤ Real.logb 2 m ↔ V (repStock s) ≤ m := by
      rw [value]
      exact Real.le_logb_iff_rpow_le (by norm_num) (zero_lt_one.trans_le hm)
    apply (logbound t).mp
    refine (hu.div hpos).le (Real.logb_nonneg (by norm_num) hm) build ?_
    rintro _ ⟨j, rfl⟩
    apply (logbound (r j)).mpr
    rw [e]
    exact hv j
  have add (X Y : TensorClass.{0} I K) : V (X + Y) = V X + V Y :=
    le_antisymm (upperSum V zero one mono nat mul menu X Y) (lowerSum V zero one mono nat mul X Y)
  let f : TensorClass.{0} I K → NNReal := fun X => ⟨V X, nonneg X⟩
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop) :=
    ⟨Subtype.ext zero, Subtype.ext one, fun X Y => Subtype.ext (add X Y),
      fun X Y => Subtype.ext (mul X Y), fun _ _ h => mono h⟩
  refine ⟨⟨f, point⟩, fun T => ?_⟩
  change V (ofRaw T) = _
  unfold Frozen.rawValue
  split_ifs with h
  · rw [(ofRaw_eq_zero_iff T).mpr h, zero]
  · rw [← repStock_pad h, value]

private theorem reversePrice {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ u : Stock K I → ℝ, IsMonotoneAdditiveOnTensorsPrice u ∧
      ∀ (A : Type) [Fintype A] (f : (I → A) → K), u (st f) = rawLogPrice φ c (Frozen.common f) := by
  let v (s : Stock K I) : ℝ := φ.val (repStock s)
  have hv (s : Stock K I) : 1 ≤ v s := by
    dsimp only [v]
    exact_mod_cast one_le_spectral_value φ (SiteTensor.one_le_of_ne_zero (repStock_ne s))
  have pos (s : Stock K I) : 0 < v s := zero_lt_one.trans_le (hv s)
  let u (s : Stock K I) := c * Real.logb 2 (v s)
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun s => mul_nonneg hc (Real.logb_nonneg one_lt_two (hv s))
  · intro s t
    have vmul : v (s * t) = v s * v t := by
      simp only [v, repStock_mul, φ.property.2.2.2.1, NNReal.coe_mul]
    simp only [u, vmul, Real.logb_mul (pos s).ne' (pos t).ne', mul_add]
  · rintro t H x _ ⟨J, inst, r, hr, hs⟩ hx
    have bound (n : ℕ) : v t ^ n ≤ ∑ j, v (r j) ^ n := by
      have h := repSplits.mp (hs n)
      simp only [repStock_pow] at h
      have hφ := φ.property.2.2.2.2 _ _ h
      change normalizedSpectrum.toRingHom φ _ ≤ normalizedSpectrum.toRingHom φ _ at hφ
      simp only [map_pow, map_sum] at hφ
      have hcoe := NNReal.coe_le_coe.mpr hφ
      simp only [NNReal.coe_pow, NNReal.coe_sum] at hcoe
      exact hcoe
    have : Nonempty J := by
      by_contra! hempty
      have h := bound 0
      simp at h
      exact zero_lt_one.not_ge h
    obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => v (r j)) Finset.univ_nonempty
    refine le_trans ?_ (hx _ (hr i))
    apply mul_le_mul_of_nonneg_left _ hc
    apply Real.logb_le_logb_of_le one_lt_two (pos t)
    by_contra! hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Fintype.card J : ℝ)
      ((one_lt_div (pos (r i))).mpr hgt)
    rw [div_pow, lt_div_iff₀ (pow_pos (pos (r i)) n)] at hn
    exact hn.not_ge ((bound n).trans (calc
      (∑ j, v (r j) ^ n) ≤ ∑ _ : J, v (r i) ^ n := Finset.sum_le_sum fun j hj =>
        pow_le_pow_left₀ (pos (r j)).le (hmax j hj) n
      _ = Fintype.card J * v (r i) ^ n := by simp))
  · intro A _ f
    by_cases hf : f = 0
    · rw [rawLogPrice_zero φ c _ hf, hf, st_zero]
      simp [u, v, repStock_one, φ.property.2.1]
    · simp only [u, v, repStock_st hf, rawLogPrice]

-- Binary wires at the same point, with the prime-field crossing orientation
private theorem planePadPull {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    (T : Raw.{0} I K) (g : (I → Bool) → K)
    (read : ∀ i, T.Leg i → Bool) (write : ∀ i, Bool → T.Leg i)
    (hread : ∀ x, T.coeff x = g (fun i => read i (x i)))
    (hwrite : ∀ x, g x = T.coeff (fun i => write i (x i))) :
    st (Frozen.pad T) = st g := by
  let incl (i : I) (a : T.Leg i) : Σ j, T.Leg j := ⟨i, a⟩
  let pack (x : ∀ i, T.Leg i) := fun i => incl i (x i)
  have hinj (i : I) : Function.Injective (incl i) := by
    intro a b h
    simpa [incl] using h
  have pinj : Function.Injective pack :=
    fun _ _ h => funext fun i => hinj i (congrFun h i)
  have onImage (x) : Frozen.pad T (pack x) = T.coeff x :=
    pinj.extend_apply _ _ _
  let look (i : I) := Function.extend (incl i) (read i) (fun _ => false)
  have look_eq (i : I) (a : T.Leg i) : look i (incl i a) = read i a :=
    (hinj i).extend_apply _ _ _
  apply le_antisymm
  · apply Res.le
    refine res_contr (γ := Unit) (fun i z _ => ind (∃ a, incl i a = z))
      (fun i z _ => look i z) ?_
    intro x
    simp only [contr, Fintype.sum_unique, ← ind_forall]
    by_cases h : ∀ i, ∃ a, incl i a = x i
    · simp [ind, h]
      choose y hy using h
      have ex : pack y = x := funext hy
      rw [← ex, onImage, hread]
      simp only [pack, look_eq]
    · have hn : ¬ ∃ y, pack y = x := by
        rintro ⟨y, rfl⟩
        exact h fun i => ⟨y i, rfl⟩
      simp only [ind_eq, h, ite_false, zero_mul]
      exact Function.extend_apply' _ _ _ hn
  · refine st_pull (fun i z => incl i (write i z)) fun x => ?_
    exact (hwrite x).trans (onImage _).symm

private theorem planeDiagonalBit {K : Type} [Field K] (y : Fin 2 → Fin 2) :
    (Raw.diagonal (Fin 2) K (Fin 2)).coeff y =
      ind (finTwoEquiv (y 0) = finTwoEquiv (y 1)) := by
  have eqLabel (d : Fin 2) : y = (fun _ => d) ↔ y 0 = d ∧ y 1 = d := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0,h1⟩
      funext i
      fin_cases i <;> assumption
  by_cases h : y 0 = y 1
  · simp [Raw.diagonal, eqLabel, h, ind]
  · have hn (t) : ¬ (y 0 = t ∧ y 1 = t) := fun ⟨hs, ht⟩ => h (hs.trans ht.symm)
    simp [Raw.diagonal, eqLabel, h, hn, ind]

private theorem planeWireStock {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    (a b : I) (hab : a ≠ b) :
    let T := (Raw.diagonal (Fin 2) K (Fin 2)).group ![a,b]
    T.coeff ≠ 0 ∧ st (Frozen.pad T) = oneBitWire K a b := by
  let s : Fin 2 → I := ![a,b]
  let T := (Raw.diagonal (Fin 2) K (Fin 2)).group s
  let read (i : I) (x : T.Leg i) : Bool :=
    if h : s 0 = i then finTwoEquiv (x ⟨0,h⟩)
    else if h : s 1 = i then finTwoEquiv (x ⟨1,h⟩)
    else false
  let write (_i : I) (z : Bool) : T.Leg _i := fun _ => finTwoEquiv.symm z
  have coeff (x : ∀ i, T.Leg i) : T.coeff x =
      ind (finTwoEquiv (x a ⟨0,rfl⟩) = finTwoEquiv (x b ⟨1,rfl⟩)) :=
    planeDiagonalBit (fun i => x (s i) ⟨i,rfl⟩)
  constructor
  · intro zero
    have he : T.coeff (fun i => write i false) = (0 : K) := congrFun zero _
    rw [coeff] at he
    simp [write, ind] at he
  · refine planePadPull T (fun x => ind (x a = x b)) read write ?_ ?_
    · intro x
      rw [coeff]
      simp [read, s, hab]
    · intro x
      rw [coeff]
      simp [write]

private theorem planeOfNormalization (norm : Frozen.Normalization) :
    ∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p →
      HasNonTreeWireMetric (ZMod p) ∧ HasSpectralFlat (ZMod p) 2 := by
  intro p _ h
  obtain ⟨u, hu, hs, ht, hc⟩ := Far.exists_square (K := ZMod p) (p := p) h
  obtain ⟨hzero, hnorm⟩ :=
    (norm (ZMod p) (Fin 4) (by simp)).1 u hu
  have pos : 0 < Frozen.binaryScale u := by
    refine lt_of_le_of_ne (hu.nonneg _) ?_
    intro he
    rw [hzero he.symm, hzero he.symm] at hc
    norm_num at hc
  obtain ⟨φ, eval⟩ := hnorm pos.ne'
  have dist (a b : Fin 4) (hab : a ≠ b) :
      rawWireDistance φ 1 a b = u (oneBitWire (ZMod p) a b) / Frozen.binaryScale u := by
    obtain ⟨hne, hw⟩ := planeWireStock (K := ZMod p) a b hab
    unfold rawWireDistance rawLogPrice
    rw [one_mul, eval, Frozen.rawValue]
    simp only [hne, ite_false, hw, Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have defect : HasNonTreeWireMetric (ZMod p) := by
    refine ⟨Fin 4, inferInstance, inferInstance, φ, 0, 2, 1, 3, ?_⟩
    dsimp only
    rw [rawWireDistance_symm φ 1 2 3, rawWireDistance_symm φ 1 2 1,
      dist 0 1 (by decide), dist 3 2 (by decide), dist 0 3 (by decide),
      dist 1 2 (by decide), dist 0 2 (by decide), dist 1 3 (by decide),
      ← add_div, ← add_div, ← add_div]
    exact max_lt (div_lt_div_of_pos_right (ht.trans_lt hc) pos)
      (div_lt_div_of_pos_right (hs.trans_lt hc) pos)
  obtain ⟨P, _⟩ := exists_jointly_convex_spectral_plane defect
  exact ⟨defect, ⟨P⟩⟩

-- On the tail h ≥ max C 1, the stronger replication bound gives d ≤ (2h)^3.
-- Pass the polynomial bound to the collapse oracle and increase dimension
private theorem descendOfPoly (F : Type) [Field F] (H : Frozen.PolynomialDescent F) :
    CollapseOracle.Descent F := by
  obtain ⟨a, C, ha, ha', hC, run⟩ := H
  have hC' : 0 < max C 3 := hC.trans_le (le_max_left _ _)
  refine ⟨a, max C 3, ha, ha', hC', ?_⟩
  unfold CollapseOracle.OpenNetworks
  filter_upwards [run, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    eventually_ge_atTop 1] with h data big age
  obtain ⟨d, hd, bound, compile⟩ := data
  have hh : 1 ≤ (h : ℝ) := by exact_mod_cast age
  have cube : (d : ℝ) ≤ (2 * (h : ℝ))^3 := by
    calc
      _ ≤ C * (h : ℝ)^2 := bound
      _ ≤ (h : ℝ) * (h : ℝ)^2 := mul_le_mul_of_nonneg_right big (sq_nonneg _)
      _ = (h : ℝ)^3 := by ring
      _ ≤ _ := by gcongr; linarith
  have base : (1 : ℝ) < 2 := by norm_num
  have one : 1 ≤ Real.logb 2 (2 * (h : ℝ)) := by
    have m := Real.logb_le_logb_of_le base (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ 2 * (h : ℝ))
    rwa [Real.logb_self_eq_one base] at m
  have lg : Real.logb 2 d ≤ max C 3 * (Real.logb 2 (2 * (h : ℝ)))^2 := by
    have m := Real.logb_le_logb_of_le base (by exact_mod_cast hd) cube
    rw [Real.logb_pow, Nat.cast_ofNat] at m
    exact m.trans (mul_le_mul (le_max_right C 3) (by nlinarith) (by linarith) hC'.le)
  intro M lo hi k p X size
  obtain ⟨t, hosts⟩ := compile M lo hi X size
  refine ⟨d, t, hd, lg, ?_⟩
  intro Y os
  obtain ⟨H', same, price⟩ := hosts Y
  refine ⟨H', same, price.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 3) (Nat.cast_nonneg d)) (by positivity)

-- Use the very same graphs for the pullback to the line and for all complete targets.
private theorem axisFamily {F : Type} [Field F] {k : ℕ} (hk : 0 < k)
    (P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin k)))
    (missing : ¬HasSpectralFlat F (k+1)) : NonlinearExpanders.SpectralFamily F := by
  obtain ⟨ε, pos, gap⟩ := CubeExclusion.uniform_gap missing
  let targets (X : Type) [MetricSpace X] :=
    { _Q : SpectralPlacementPrices F X // CompleteSpace X ∧ OAI.HyperbolicObstruction.CATZero X }
  let I := Σ X : Type, Σ m : MetricSpace X, @targets X m
  let carrier : I → Type := fun i => i.1
  let metric : ∀ i, MetricSpace (carrier i) := fun i => i.2.1
  let complete : ∀ i, @CompleteSpace (carrier i) (metric i).toUniformSpace :=
    fun i => i.2.2.property.1
  obtain ⟨h, γ, hh, hγ, graphs⟩ := @NonlinearExpanders.excluded_cube (k+1)
    (by omega) ε pos I carrier metric complete (fun i => i.2.2.property.2)
    (fun i => @gap (carrier i) (metric i) i.2.2.val i.2.2.property.2)
  let j : Fin k := ⟨0, hk⟩
  let e : ℝ → EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j
  have he : Isometry e := Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ : Fin k => ℝ) j)
  let line : I := ⟨ℝ, inferInstance, P.pullback e he, inferInstance, innerProductSpace_catZero ℝ⟩
  refine ⟨h, γ, hh, hγ, fun n₀ => ?_⟩
  obtain ⟨n, hn, G, bounds⟩ := graphs n₀
  refine ⟨n, hn, G, bounds line, ?_⟩
  intro X m c Q cat
  exact bounds ⟨X, m, Q, c, cat⟩

private theorem stepFlat (desc : ∀ (F : Type) [Field F] [Fintype F],
    NonlinearExpanders.SpectralFamily F → CollapseOracle.Descent F) :
    ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 0 < k →
      HasSpectralFlat F k → HasSpectralFlat F (k+1) := by
  intro F field finite k hk flat
  obtain ⟨P⟩ := flat
  by_contra missing
  have family := axisFamily hk P missing
  have small : HasPointwiseCollapse F k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact CollapseOracle.pointwise_collapse m (desc F family)
      (fun _ hr => Tagged.feasible_log_width hk missing hr)
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨c, run⟩ := GridChosenReceiver.native_grid k hk family
  obtain ⟨A, hA, Q, D, env, chosen⟩ := choose_tick small c
  have both := (run A hA Q D env).and_eventually
    (chosen.and (TickSelection.impossible (A := A) env hk P))
  obtain ⟨w, distribute, ⟨v⟩, forbidden⟩ := both.exists
  exact forbidden v (distribute v)

private theorem allFlat (plane : ∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p →
    HasNonTreeWireMetric (ZMod p) ∧ HasSpectralFlat (ZMod p) 2)
    (step : ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 0 < k →
      HasSpectralFlat F k → HasSpectralFlat F (k+1)) :
    ∀ (p : ℕ) [Fact p.Prime], ¬ CrossingBuilt p → ∀ D : ℕ, HasSpectralFlat (ZMod p) D := by
  intro p prime miss D
  have start := (plane p miss).2
  rcases le_total D 2 with below | above
  · exact HasSpectralFlat.of_le below start
  · induction D, above using Nat.le_induction with
    | base => exact start
    | succ k hk ih => exact step (ZMod p) k (by omega) ih

private theorem normalization : Frozen.Normalization := by
  intro K I _ _ _ _ hi
  exact ⟨fun u hu => forwardPrice hi u hu, fun φ c hc => reversePrice φ c hc⟩

private theorem fromPolynomial (poly : ∀ (F : Type) [Field F] [Fintype F],
    NonlinearExpanders.SpectralFamily F → Frozen.PolynomialDescent F) : Frozen.Original := by
  have desc : ∀ (F : Type) [Field F] [Fintype F],
      NonlinearExpanders.SpectralFamily F → CollapseOracle.Descent F := by
    intro F _ _ family
    exact descendOfPoly F (poly F family)
  have plane := planeOfNormalization normalization
  have step := stepFlat desc
  exact ⟨normalization, plane, desc, poly, step, allFlat plane step⟩

-- Use the locked circuit predicates for both directions of the criterion.
open OAI.ThreeFlat
open Frozen (r5Eval r5Circuit r5Copies r5Sparse)

-- Cut exact calls into charged, labelled sockets.
/-- One equality cell per socket. Even an unused physical tag bit has a forced value. -/
private noncomputable def r5Lift {P S : Type} [Fintype P] [Fintype S] {m z : ℕ}
    (e : Fin m ≃ P) : BitSource z m → BitSource z (Fintype.card (P ⊕ S))
  | .pin i => .pin (Fintype.equivFin _ (.inl (e i)))
  | .hidden i => .hidden i
  | .constant b => .constant b

private theorem r5LiftRead {P S : Type} [Fintype P] [Fintype S] {m z : ℕ}
    (e : Fin m ≃ P) (s : BitSource z m) (x : P → Bool) (y : S → Bool) (u : Fin z → Bool) :
    (r5Lift e s).read u (Sum.elim x y ∘ (Fintype.equivFin (P ⊕ S)).symm) =
      s.read u (x ∘ e) := by
  cases s <;> simp [r5Lift, BitSource.read]

private noncomputable def r5Cut {F P S : Type} [Field F] [Fintype P] [Fintype S] {m : ℕ}
    (e : Fin m ≃ P) (N : BitNetwork F m) (feed : S → BitSource N.internal m) :
    BitNetwork F (Fintype.card (P ⊕ S)) where
  internal := N.internal
  cells := Fintype.card (Fin N.cells ⊕ S)
  source k := Sum.elim
    (fun i j => r5Lift (S := S) e (N.source i j))
    (fun s j => if j = 0 then r5Lift (S := S) e (feed s)
      else .pin (Fintype.equivFin _ (.inr s))) ((Fintype.equivFin _).symm k)
  table k := Sum.elim N.table
    (fun _ v => if v 0 = v 1 then 1 else 0) ((Fintype.equivFin _).symm k)

private theorem r5CutValue {F P S : Type} [Field F] [Fintype P] [Fintype S] {m : ℕ}
    (e : Fin m ≃ P) (N : BitNetwork F m) (feed : S → BitSource N.internal m)
    (x : P → Bool) (y : S → Bool) :
    Routing.TypedWiring.value (r5Cut e N feed) (Sum.elim x y) =
      ∑ u, N.weight (x ∘ e) u * if (fun s => (feed s).read u (x ∘ e)) = y then 1 else 0 := by
  let a := Sum.elim x y ∘ (Fintype.equivFin (P ⊕ S)).symm
  let k := Fintype.equivFin (Fin N.cells ⊕ S)
  change (∑ u : Fin N.internal → Bool, ∏ j, (r5Cut e N feed).factor a u j) = _
  apply Finset.sum_congr rfl
  intro u _
  erw [← k.prod_comp ((r5Cut e N feed).factor a u), Fintype.prod_sum_type]
  have left (i : Fin N.cells) :
      (r5Cut e N feed).factor a u (k (.inl i)) = N.factor (x ∘ e) u i := by
    simp only [BitNetwork.factor,r5Cut,k,Equiv.symm_apply_apply,Sum.elim_inl]
    exact congrArg (N.table i) (funext fun j => r5LiftRead e (N.source i j) x y u)
  have right (s : S) :
      (r5Cut e N feed).factor a u (k (.inr s)) =
        if (feed s).read u (x ∘ e) = y s then 1 else 0 := by
    simp only [BitNetwork.factor,r5Cut,k,Equiv.symm_apply_apply,Sum.elim_inr,
      ite_true,show (1 : Fin 3) ≠ 0 by decide,ite_false]
    rw [show (r5Lift (S := S) e (feed s)).read u a = _ from r5LiftRead e (feed s) x y u]
    have other : (BitSource.pin (internal := N.internal) (Fintype.equivFin (P ⊕ S) (.inr s))).read u a = y s := by
      simp [BitSource.read,a]
    rw [other]
  simp only [left,right,Fintype.prod_boole,← funext_iff]
  rfl

private theorem r5CutExact {F P S : Type} [Field F] [Fintype P] [Fintype S] {m : ℕ}
    (e : Fin m ≃ P) (N : BitNetwork F m) (feed : S → BitSource N.internal m)
    (x : P → Bool) (W : (S → Bool) → F) :
    (∑ y, Routing.TypedWiring.value (r5Cut e N feed) (Sum.elim x y) * W y) =
      ∑ u, N.weight (x ∘ e) u * W (fun s => (feed s).read u (x ∘ e)) := by
  simp only [r5CutValue,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_ite]

private noncomputable def r5Feeds {F A : Type} [Field F] {k h : ℕ}
    (Y : Approximation F k (Tagged.pins h h)) :
    (t : ℕ) → (Fin t → Fin (Tagged.pins h h) → A) →
      Sockets (List.replicate t (CollapseOracle.tagCall h Y)) → A
  | 0, _ => Empty.elim
  | t+1, feed => Sum.elim (feed 0) (r5Feeds Y t (feed ∘ Fin.succ))

private theorem r5FeedsExact {F A : Type} [Field F] {k h : ℕ}
    (Y : Approximation F k (Tagged.pins h h)) (t : ℕ)
    (feed : Fin t → Fin (Tagged.pins h h) → A) (g : A → Bool) :
    exactWeight (List.replicate t (CollapseOracle.tagCall h Y)) (fun s => g (r5Feeds Y t feed s)) =
      ∏ i, Tagged.coeff F h h (fun j => g (feed i j)) := by
  induction t with
  | zero => simp [exactWeight]
  | succ t ih =>
    rw [Fin.prod_univ_succ]
    exact congrArg (Tagged.coeff F h h (fun j => g (feed 0 j)) * ·) (ih (feed ∘ Fin.succ))

private theorem r5Sockets {F : Type} [Field F] {k h : ℕ}
    (Y : Approximation F k (Tagged.pins h h)) (t : ℕ) :
    Fintype.card (Sockets (List.replicate t (CollapseOracle.tagCall h Y))) =
      t * Tagged.pins h h := by
  induction t with
  | zero => simp [Sockets]
  | succ t ih =>
    rw [List.replicate_succ]
    change Fintype.card (Fin (Tagged.pins h h) ⊕ Sockets (List.replicate t
      (CollapseOracle.tagCall h Y))) = _
    rw [Fintype.card_sum, Fintype.card_fin, ih, Nat.succ_mul, Nat.add_comm]

private noncomputable def r5Labels {k p : ℕ} (d : ℕ) (b : Fin k → ℕ) :
    Fin (d * Fintype.card (Port p b)) ≃ Port (d*p) (CorrectionFrame.copiesWidth d b) :=
  finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin d)).prodCongr (Fintype.equivFin (Port p b)).symm).trans
      (CorrectionFrame.copiesPortEquiv d b))

private theorem r5Labelled {F : Type} [Field F] {k p : ℕ}
    (d : ℕ) (X : Approximation F k p)
    (x : Port (d*p) (CorrectionFrame.copiesWidth d X.width) → Bool) :
    (independentCopies d X).coeff x = r5Copies d X.network (x ∘ r5Labels d X.width) := by
  unfold independentCopies
  rw [copies_coeff]
  simp only [Approximation.coeff,r5Copies,r5Labels,Function.comp_apply,Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]

private theorem r5Host {F : Type} [Field F] {k p h d : ℕ} {cost : ℝ}
    (X : Approximation F k p) (circuit : r5Circuit h cost (r5Copies d X.network)) :
    ∃ t : ℕ, ∀ Y : Approximation F k (Tagged.pins h h),
      let os := List.replicate t (CollapseOracle.tagCall h Y)
      ∃ H : Host F k (d*p) (Sockets os),
        Agrees (independentCopies d X) (tableApprox H.width (exactValue os H)) ∧
          (hostSize H : ℝ) ≤ 2*cost + d * Fintype.card (Port p X.width) := by
  obtain ⟨t,N,feed,eval,paid⟩ := circuit
  refine ⟨t,?_⟩
  intro Y os
  let labels := r5Labels (p := p) d X.width
  let H : Host F k (d*p) (Sockets os) :=
    ⟨CorrectionFrame.copiesWidth d X.width, r5Cut labels N (r5Feeds Y t feed)⟩
  refine ⟨H,⟨rfl,fun x => ?_⟩,?_⟩
  · refine (r5Labelled d X x).trans ((eval (x ∘ labels)).trans ?_)
    refine Eq.trans ?_ (tableApprox_coeff H.width (exactValue os H) x).symm
    change r5Eval h t N feed (x ∘ labels) =
      ∑ y, Routing.TypedWiring.value (r5Cut labels N (r5Feeds Y t feed)) (Sum.elim x y) *
        exactWeight os y
    refine Eq.trans ?_ (r5CutExact labels N (r5Feeds Y t feed) x (exactWeight os)).symm
    unfold r5Eval
    apply Finset.sum_congr rfl
    intro u _
    exact congrArg (N.weight (x ∘ labels) u * ·)
      (r5FeedsExact Y t feed (fun s => s.read u (x ∘ labels))).symm
  · have ports : Fintype.card (Port (d*p) H.width) = d * Fintype.card (Port p X.width) :=
      (Fintype.card_congr labels).symm.trans (Fintype.card_fin _)
    have actual : hostSize H = N.cells + N.internal + 2*(t*Tagged.pins h h) +
        d * Fintype.card (Port p X.width) := by
      change Fintype.card (Fin N.cells ⊕ Sockets os) + N.internal +
        Fintype.card (Port (d*p) H.width ⊕ Sockets os) = _
      have pair : Fintype.card (Port (d*p) H.width ⊕ Sockets os) =
          d * Fintype.card (Port p X.width) + Fintype.card (Sockets os) :=
        Fintype.card_sum.trans (congrArg (· + Fintype.card (Sockets os)) ports)
      rw [pair,Fintype.card_sum,Fintype.card_fin]
      have slots : Fintype.card (Sockets os) = t * Tagged.pins h h := r5Sockets Y t
      rw [slots]
      omega
    rw [actual]
    push_cast at paid ⊢
    linarith [Nat.cast_nonneg (α := ℝ) N.cells, Nat.cast_nonneg (α := ℝ) N.internal]

/-- Both fallback circuits use no calls and work for an arbitrary replication count. -/
private theorem r5ZeroCalls {F : Type} [Field F] {e : ℕ} (h d : ℕ)
    (X N : BitNetwork F e) (same : ∀ x, X.eval x = N.eval x) (cost : ℝ)
    (paid : ((N.cells + N.internal : ℕ) : ℝ) ≤ cost) :
    r5Circuit h (d * cost) (r5Copies d X) := by
  let wire (i : Fin d) (j : Fin e) : BitSource 0 (d*e) := .pin (finProdFinEquiv (i,j))
  let L := BitNetwork.glue (arity := fun _ : Fin d => e) (fun _ => N) wire
  refine ⟨0,L,Fin.elim0,?_,?_⟩
  · intro x
    have hw : r5Eval h 0 L Fin.elim0 x = L.eval x := by simp [r5Eval, BitNetwork.eval]
    rw [hw]
    unfold L
    rw [BitNetwork.glue_eval,Fintype.sum_unique]
    exact Finset.prod_congr rfl fun i _ => same (fun j => x (finProdFinEquiv (i,j)))
  · have q : L.cells + L.internal + 0 * Tagged.pins h h = d*(N.cells + N.internal) := by
      simp [L,Nat.mul_add]
    rw [q,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left paid (by positivity)

private theorem r5Fallback {F : Type} [Field F] {e : ℕ} (h d : ℕ)
    (X : BitNetwork F e) (cost : ℝ)
    (paid : ((X.cells + X.internal : ℕ) : ℝ) ≤ cost ∨
      ((2^e * (2*e+3) : ℕ) : ℝ) ≤ cost) :
    r5Circuit h (d * cost) (r5Copies d X) := by
  rcases paid with raw | dense
  · exact r5ZeroCalls h d X X (fun _ => rfl) cost raw
  · refine r5ZeroCalls h d X (TableCompiler.localTableNetwork X.eval)
      (fun x => (TableCompiler.localTableNetwork_eval _ x).symm) cost ?_
    rw [TableCompiler.localTableNetwork_cells, TableCompiler.localTableNetwork_internal]
    rw [← Nat.mul_add, show e + 2 + (e + 1) = 2*e+3 by omega]
    exact dense

private theorem r5Mono {F : Type} [Field F] {e h : ℕ}
    {cost larger : ℝ} {f : (Fin e → Bool) → F}
    (small : r5Circuit h cost f) (hle : cost ≤ larger) : r5Circuit h larger f := by
  obtain ⟨t,N,w,ok,paid⟩ := small
  exact ⟨t,N,w,ok,paid.trans hle⟩

-- Compose exact calls and implement batched table reads.
private noncomputable def r5GlueLift {F I : Type} [Fintype I]
    {r : I → ℕ} {P z : ℕ}
    (N : ∀ i, BitNetwork F (r i))
    (wire : ∀ i, Fin (r i) → BitSource z P)
    (i : I) (s : BitSource (N i).internal (r i)) :
    BitSource (BitNetwork.glue N wire).internal P :=
  match s with
  | .constant b => .constant b
  | .hidden j => .hidden (Fintype.equivFin (Fin z ⊕ ((i : I) × Fin (N i).internal))
      (Sum.inr ⟨i,j⟩))
  | .pin j => match wire i j with
    | .constant b => .constant b
    | .pin k => .pin k
    | .hidden k => .hidden (Fintype.equivFin (Fin z ⊕ ((i : I) × Fin (N i).internal))
        (Sum.inl k))

private noncomputable def r5GlueBits {F I : Type} [Fintype I]
    {r : I → ℕ} {P z : ℕ}
    (N : ∀ i, BitNetwork F (r i))
    (wire : ∀ i, Fin (r i) → BitSource z P) :
    ((Fin z → Bool) × (∀ i, Fin (N i).internal → Bool)) ≃
      (Fin (BitNetwork.glue N wire).internal → Bool) where
  toFun w k :=
    match (Fintype.equivFin (Fin z ⊕ ((i : I) × Fin (N i).internal))).symm k with
    | .inl j => w.1 j
    | .inr c => w.2 c.1 c.2
  invFun f := ⟨fun j => f (Fintype.equivFin (Fin z ⊕ ((i : I) × Fin (N i).internal))
      (.inl j)),
    fun i j => f (Fintype.equivFin (Fin z ⊕ ((i : I) × Fin (N i).internal))
      (.inr ⟨i,j⟩))⟩
  left_inv w := by ext <;> simp
  right_inv f := by
    funext k
    obtain ⟨c, rfl⟩ := (Fintype.equivFin (Fin z ⊕ ((i : I) × Fin (N i).internal))).surjective k
    cases c <;> simp

private theorem r5GlueRead {F I : Type} [Fintype I]
    {r : I → ℕ} {P z : ℕ}
    (N : ∀ i, BitNetwork F (r i))
    (wire : ∀ i, Fin (r i) → BitSource z P)
    (x : Fin P → Bool) (a : Fin z → Bool) (b : ∀ i, Fin (N i).internal → Bool)
    (i : I) (s : BitSource (N i).internal (r i)) :
    (r5GlueLift N wire i s).read (r5GlueBits N wire (a, b)) x =
    s.read (b i) (fun j => (wire i j).read a x) := by
  cases s with
  | constant _ => rfl
  | hidden _ => simp [r5GlueLift, BitSource.read, r5GlueBits]
  | pin j =>
    simp only [r5GlueLift, BitSource.read]
    cases wire i j <;> simp [r5GlueBits]

private theorem r5GlueWeight {F I : Type} [Field F] [Fintype I]
    {r : I → ℕ} {P z : ℕ}
    (N : ∀ i, BitNetwork F (r i))
    (wire : ∀ i, Fin (r i) → BitSource z P)
    (x : Fin P → Bool) (a : Fin z → Bool) (b : ∀ i, Fin (N i).internal → Bool) :
    (BitNetwork.glue N wire).weight x (r5GlueBits N wire (a,b)) =
    ∏ i, (N i).weight (fun j => (wire i j).read a x) (b i) := by
  unfold BitNetwork.weight
  rw [← Fintype.prod_sigma' (fun i j => (N i).factor (fun t => (wire i t).read a x) (b i) j)]
  symm
  let e := Fintype.equivFin ((i : I) × Fin (N i).cells)
  apply Fintype.prod_equiv e
  intro c
  let f (d : (i : I) × Fin (N i).cells) :=
    (N d.1).table d.2 (fun j => (r5GlueLift N wire d.1 ((N d.1).source d.2 j)).read
      (r5GlueBits N wire (a,b)) x)
  change _ = f (e.symm (e c))
  rw [e.symm_apply_apply]
  simp only [f, BitNetwork.factor, r5GlueRead]

private theorem r5Glue {F : Type} [Field F] {h : ℕ} {I : Type} [Fintype I]
    {r : I → ℕ} {C : I → ℝ} {P z : ℕ}
    (g : ∀ i, (Fin (r i) → Bool) → F)
    (wire : ∀ i, Fin (r i) → BitSource z P)
    (hg : ∀ i, r5Circuit h (C i) (g i)) :
    r5Circuit h ((z : ℝ) + ∑ i, C i)
      (fun x => ∑ y : Fin z → Bool, ∏ i, g i (fun j => (wire i j).read y x)) := by
  unfold r5Circuit at hg
  choose t N feed heq hcost using hg
  let e := Fintype.equivFin ((i : I) × Fin (t i))
  let attach (c : (i : I) × Fin (t i)) (j : Fin (Tagged.pins h h)) :=
    r5GlueLift N wire c.1 (feed c.1 c.2 j)
  refine ⟨_, BitNetwork.glue N wire, fun l => attach (e.symm l), ?_, ?_⟩
  · intro x
    simp only [heq, r5Eval, Fintype.prod_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (r5GlueBits N wire)
    rintro ⟨a,b⟩
    rw [Finset.prod_mul_distrib, r5GlueWeight]
    apply congrArg (_ * ·)
    rw [← Fintype.prod_sigma' (fun i l => Tagged.coeff F h h
      (fun j => (feed i l j).read (b i) (fun k => (wire i k).read a x)))]
    apply Fintype.prod_equiv e
    intro c
    simp only [Equiv.symm_apply_apply, attach, r5GlueRead]
  · refine le_trans ?_ (add_le_add_right (Finset.sum_le_sum (fun i _ => hcost i)) (z : ℝ))
    simp only [BitNetwork.glue_cells, BitNetwork.glue_internal, Fintype.card_sigma,
      Fintype.card_fin, Finset.sum_mul, Nat.cast_add, Nat.cast_sum, Finset.sum_add_distrib]
    exact le_of_eq (by ring)

private theorem r4Base {F : Type} [Field F] {p : ℕ} (h : ℕ) (N : BitNetwork F p) :
    r5Circuit h ((N.cells + N.internal : ℕ) : ℝ) N.eval := by
  refine ⟨0,N,Fin.elim0,?_,by simp⟩
  intro x
  simp [r5Eval, BitNetwork.eval]

private theorem r4Call {F : Type} [Field F] {h t p : ℕ}
    (feed : Fin t → Fin (Tagged.pins h h) → Fin p) :
    r5Circuit h ((t * Tagged.pins h h : ℕ) : ℝ)
      (fun x => ∏ j, Tagged.coeff F h h (fun i => x (feed j i))) := by
  let N : BitNetwork F p := ⟨0,0,Fin.elim0,Fin.elim0⟩
  refine ⟨t,N,fun j i => .pin (feed j i),?_,by simp [N]⟩
  intro x
  simp [r5Eval,N,BitNetwork.weight,BitSource.read]

private noncomputable def r4Word {h n p : ℕ}
    (a : Fin n → Fin h → OAI.ThreeFlat.BitSource 0 p) (x : Fin p → Bool) (i : Fin n) :
    Fin (2^h) :=
  OAI.ThreeFlat.Routing.addressEquiv h (fun j => (a i j).read Fin.elim0 x)

private noncomputable def r4Header {h S p : ℕ}
    (table : Fin S → Fin h → OAI.ThreeFlat.BitSource 0 p) (x : Fin p → Bool) (i : ℕ) :
    Fin (2^h) :=
  if hi : i < S then r4Word table x ⟨i,hi⟩ else 0

private noncomputable def r4FixedWord {h p : ℕ} (a : Fin (2^h)) :
    Fin h → OAI.ThreeFlat.BitSource 0 p :=
  fun j => .constant ((OAI.ThreeFlat.Routing.addressEquiv h).symm a j)

private noncomputable def r4SlotFields {h S q p : ℕ} (hw : 2 ≤ h) (hs : S ≤ 2^h) (ht : q ≤ 2^h)
    (table : Fin S → Fin h → OAI.ThreeFlat.BitSource 0 p)
    (addr value : Fin q → Fin h → OAI.ThreeFlat.BitSource 0 p) (j : ℕ) :
    Fin 7 → Fin h → OAI.ThreeFlat.BitSource 0 p :=
  let z := r4FixedWord (h := h) (p := p) 0
  let o := r4FixedWord (h := h) (p := p) (OAI.ThreeFlat.Diagonal.TraceSlots.small hw 1)
  if hi : j < S then
    let a := r4FixedWord (h := h) (p := p) ⟨j, hi.trans_le hs⟩
    ![z, a, z, a, z, z, table ⟨j,hi⟩]
  else if ht' : j-S < q then
    let t := r4FixedWord (h := h) (p := p) ⟨j-S,ht'.trans_le ht⟩
    ![z, addr ⟨j-S,ht'⟩, o, t, z, o, value ⟨j-S,ht'⟩]
  else ![o, z, z, z, z, z, z]

private theorem r4SlotFields_eval {h S q p : ℕ} (hw : 2 ≤ h) (hs : S ≤ 2^h) (ht : q ≤ 2^h)
    (table : Fin S → Fin h → OAI.ThreeFlat.BitSource 0 p)
    (addr value : Fin q → Fin h → OAI.ThreeFlat.BitSource 0 p) (x : Fin p → Bool)
    (j : ℕ) (i : Fin 7) (k : Fin h) :
    (r4SlotFields hw hs ht table addr value j i k).read Fin.elim0 x =
      (OAI.ThreeFlat.Routing.addressEquiv h).symm
        (OAI.ThreeFlat.Diagonal.TraceSlots.fields hw
          (TaggedShorterChronology.slot S hs ht (r4Header table x)
            (fun b => .read (r4Word addr x b) (r4Word value x b)) j) i) k := by
  have readWord {n : ℕ} (a : Fin n → Fin h → OAI.ThreeFlat.BitSource 0 p) (b : Fin n) :
      (a b k).read Fin.elim0 x =
        (OAI.ThreeFlat.Routing.addressEquiv h).symm (r4Word a x b) k := by
    rw [r4Word, Equiv.symm_apply_apply]
  by_cases hi : j < S
  · simp only [r4SlotFields, TaggedShorterChronology.slot, r4Header, dite_eq_left hi]
    fin_cases i <;> first | rfl | exact readWord table ⟨j,hi⟩
  · by_cases ht' : j-S < q
    · simp only [r4SlotFields, TaggedShorterChronology.slot, dite_eq_right hi, dite_eq_left ht']
      fin_cases i <;> first | rfl | exact readWord addr ⟨j-S,ht'⟩ | exact readWord value ⟨j-S,ht'⟩
    · simp only [r4SlotFields, TaggedShorterChronology.slot, dite_eq_right hi, dite_eq_right ht']
      fin_cases i <;> rfl

private noncomputable def r4PackFields {h p : ℕ}
    (wires : Fin 7 → Fin h → OAI.ThreeFlat.BitSource 0 p) :
    (l : List (Fin 7)) → Fin (TaggedShorterHistoryOrder.width h l) → OAI.ThreeFlat.BitSource 0 p
  | [], j => Fin.elim0 j
  | i::l, j => Fin.append (r4PackFields wires l) (wires i) j

private theorem r4PackFields_eval {h p : ℕ}
    (wires : Fin 7 → Fin h → OAI.ThreeFlat.BitSource 0 p)
    (v : Fin 7 → Fin (2^h)) (x : Fin p → Bool)
    (ok : ∀ i k, (wires i k).read Fin.elim0 x =
      (OAI.ThreeFlat.Routing.addressEquiv h).symm (v i) k)
    (l : List (Fin 7)) (j : Fin (TaggedShorterHistoryOrder.width h l)) :
    (r4PackFields wires l j).read Fin.elim0 x = TaggedShorterHistoryOrder.pack v l j := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons i l ih =>
    change Fin (TaggedShorterHistoryOrder.width h l + h) at j
    change (Fin.append (r4PackFields wires l) (wires i) j).read Fin.elim0 x =
      Fin.append (TaggedShorterHistoryOrder.pack v l) ((OAI.ThreeFlat.Routing.addressEquiv h).symm (v i)) j
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left,Fin.append_left,ih]
    | right j => rw [Fin.append_right,Fin.append_right,ok]

private noncomputable def r4LookupWire {h S q p : ℕ} (hw : 2 ≤ h) (hs : S ≤ 2^h) (ht : q ≤ 2^h)
    (table : Fin S → Fin h → OAI.ThreeFlat.BitSource 0 p)
    (addr value : Fin q → Fin h → OAI.ThreeFlat.BitSource 0 p) :
    TaggedShorterHistoryOrder.ArrayPins h h → OAI.ThreeFlat.BitSource 0 p :=
  fun i => r4PackFields (r4SlotFields hw hs ht table addr value i.1.val)
    OAI.ThreeFlat.Diagonal.TraceSlots.keyIndices i.2

private theorem r4LookupWire_eval {h S q p : ℕ} (hw : 2 ≤ h) (hs : S ≤ 2^h) (ht : q ≤ 2^h)
    (table : Fin S → Fin h → OAI.ThreeFlat.BitSource 0 p)
    (addr value : Fin q → Fin h → OAI.ThreeFlat.BitSource 0 p) (x : Fin p → Bool) :
    (fun i => (r4LookupWire hw hs ht table addr value i).read Fin.elim0 x) =
      Function.uncurry (TaggedShorterHistoryOrder.bits hw ∘ fun i : Fin (2^h) =>
        TaggedShorterChronology.slot S hs ht (r4Header table x)
          (fun j => .read (r4Word addr x j) (r4Word value x j)) i.val) := by
  funext ⟨j,k⟩
  exact r4PackFields_eval _ _ x (r4SlotFields_eval hw hs ht table addr value x j.val)
    OAI.ThreeFlat.Diagonal.TraceSlots.keyIndices k

private def r4ReadLift {z p : ℕ} : BitSource 0 p → BitSource z p
  | .pin i => .pin i
  | .constant b => .constant b
  | .hidden i => Fin.elim0 i

private theorem r4ReadLift_read {z p : ℕ} (w : BitSource 0 p) (x : Fin p → Bool)
    (y : Fin z → Bool) : (r4ReadLift w).read y x = w.read Fin.elim0 x := by
  cases w with
  | hidden i => exact Fin.elim0 i
  | _ => rfl

private theorem r4AuditCircuit {F P : Type} [Field F] [Fintype P] {h a p : ℕ}
    (N : BitNetwork F (Fintype.card (P ⊕ Tagged.ControlSort.Hole h a)))
    (wire : P → BitSource 0 p) :
    r5Circuit h ((4*N.cells + 1 + 2*(a * Tagged.pins h h) : ℕ) : ℝ)
      (fun x => ∑ z : Tagged.ControlSort.Hole h a → Bool,
        Routing.TypedWiring.value N (Sum.elim (fun i => (wire i).read Fin.elim0 x) z) *
          ∏ u : Fin a, Tagged.coeff F h h (fun j => z (u,j))) := by
  let n := Fintype.card (Tagged.ControlSort.Hole h a)
  let e := Fintype.equivFin (Tagged.ControlSort.Hole h a)
  let r : Bool → ℕ
    | true => Fintype.card (P ⊕ Tagged.ControlSort.Hole h a)
    | false => n
  let g : ∀ i, (Fin (r i) → Bool) → F
    | true => N.compactHidden.eval
    | false => fun y => ∏ u : Fin a, Tagged.coeff F h h (fun j => y (e (u,j)))
  let w : ∀ i, Fin (r i) → BitSource n p
    | true => fun j => Sum.elim (fun i => r4ReadLift (wire i)) (fun b => .hidden (e b))
        ((Fintype.equivFin (P ⊕ Tagged.ControlSort.Hole h a)).symm j)
    | false => BitSource.hidden
  let C : Bool → ℝ
    | true => ((N.compactHidden.cells + N.compactHidden.internal : ℕ) : ℝ)
    | false => ((a * Tagged.pins h h : ℕ) : ℝ)
  have ok : ∀ i, r5Circuit h (C i) (g i) := by
    rintro (_|_)
    · exact r4Call (h := h) (t := a) (fun u j => e (u,j))
    · exact r4Base h N.compactHidden
  obtain ⟨t,M,f,he,hs⟩ := r5Glue g w ok
  refine ⟨t,M,f,?_,hs.trans ?_⟩
  · intro x
    rw [← he]
    apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
    intro z
    let y := e.arrowCongr (Equiv.refl Bool) z
    have ry (b : Tagged.ControlSort.Hole h a) : y (e b) = z b :=
      congrArg z (e.symm_apply_apply b)
    have rd (j : Fin (r true)) :
        (w true j).read y x = Sum.elim (fun i => (wire i).read Fin.elim0 x) z
          ((Fintype.equivFin (P ⊕ Tagged.ControlSort.Hole h a)).symm j) := by
      dsimp only [w]
      cases (Fintype.equivFin (P ⊕ Tagged.ControlSort.Hole h a)).symm j
      · exact r4ReadLift_read _ _ _
      · exact ry _
    have rc (u : Fin a) (j : Fin (Tagged.pins h h)) : (w false (e (u,j))).read y x = z (u,j) := by
      exact ry _
    rw [Fintype.prod_bool]
    change _ = g true (fun j => (w true j).read y x) * g false (fun j => (w false j).read y x)
    simp only [rd,g,rc,Routing.TypedWiring.value,BitNetwork.compactHidden_eval]
    rfl
  · rw [Fintype.sum_bool]
    simp only [C,n,Tagged.ControlSort.Hole,Fintype.card_prod,Fintype.card_fin]
    have hi := N.compactHidden_size
    exact_mod_cast (show a*Tagged.pins h h +
      (N.compactHidden.cells + N.compactHidden.internal + a*Tagged.pins h h) ≤
        4*N.cells + 1 + 2*(a*Tagged.pins h h) by omega)

private theorem r4AuditCost (F : Type) [Field F] {h : ℕ} (hw : 2 ≤ h) :
    4 * (TaggedShorterHistoryOrder.audit (F := F) (m := h) (a := 7) hw).cells + 1 +
      2*(7 * Tagged.pins h h) ≤ 16384 * 2^h * h := by
  have pr : TaggedShorterHistoryOrder.rowPrice h h 7 ≤ 2500*h := by
    unfold TaggedShorterHistoryOrder.rowPrice
    omega
  have hc := (TaggedShorterHistoryOrder.audit_cells (F := F) (m := h) (a := 7) hw).trans
    (Nat.mul_le_mul_left _ pr)
  have hp : 1 ≤ 2^h*h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold Tagged.pins
  nlinarith only [hc,hp]

private theorem r4LookupFull (F : Type) [Field F] {h S q p : ℕ} (hw : 2 ≤ h)
    (fit : S + q ≤ 2^h) (table : Fin S → Fin h → BitSource 0 p)
    (addr value : Fin q → Fin h → BitSource 0 p) :
    r5Circuit h ((16384 * 2^h * h : ℕ) : ℝ)
      (fun x => if ∀ i, r4Word value x i = r4Header table x (r4Word addr x i).val
        then 1 else (0:F)) := by
  have hs : S ≤ 2^h := by omega
  have ht : q ≤ 2^h := by omega
  let N := TaggedShorterHistoryOrder.audit (F := F) (m := h) (a := 7) hw
  obtain ⟨t,M,f,he,hc⟩ := r4AuditCircuit (P := TaggedShorterHistoryOrder.ArrayPins h h)
    (h := h) (a := 7) N (r4LookupWire hw hs ht table addr value)
  refine ⟨t,M,f,?_,hc.trans (Nat.cast_le.mpr (r4AuditCost F hw))⟩
  intro x
  rw [← he]
  dsimp only
  rw [r4LookupWire_eval hw hs ht table addr value x]
  let header := r4Header table x
  let A := r4Word addr x
  let V := r4Word value x
  have len : S + (TaggedShorterObservedMemory.queries A V).length ≤ 2^h := by
    simpa only [TaggedShorterObservedMemory.queries,List.length_ofFn] using fit
  have verify := TaggedShorterHistoryOrder.checks (F := F) (a := 7) (m := h) hw
    (by decide) TaggedShorterHistoryOrder.recordWidth_eq.le S header
    (TaggedShorterObservedMemory.queries A V) len _
    (TaggedShorterChronology.slot_input S h hs ht header (fun i => .read (A i) (V i)))
  refine Eq.trans ?_ verify.symm
  have init : OAI.Computability.VPVNP.RAMMemory.initialMemory S header = header := by
    funext i
    by_cases hi : i < S <;>
      simp [OAI.Computability.VPVNP.RAMMemory.initialMemory,header,r4Header,hi]
  have ok := TaggedShorterObservedMemory.data_words header [] A V
  rw [List.nil_append,show OAI.Computability.VPVNP.BurstRAM.Correct header [] = True from rfl,
    true_and,show OAI.Computability.VPVNP.BurstRAM.after header [] = header from rfl] at ok
  rw [init]
  by_cases ha : ∀ i, V i = header (A i).val
  · rw [ite_eq_left (ok.mpr ha),ite_eq_left ha]
  · rw [ite_eq_right (fun h => ha (ok.mp h)),ite_eq_right ha]

private theorem r4Lookup (F : Type) [Field F] {h q p : ℕ} (hw : 2 ≤ h) (hq : q ≤ 2^(h-1))
    (table : Fin (2^(h-1)) → Fin h → BitSource 0 p)
    (addr : Fin q → Fin (h-1) → BitSource 0 p)
    (value : Fin q → Fin h → BitSource 0 p) :
    r5Circuit h ((16384 * 2^h * h : ℕ) : ℝ)
      (fun x => if ∀ i, r4Word value x i = r4Word table x (r4Word addr x i) then 1 else (0:F)) := by
  cases h with
  | zero => omega
  | succ d =>
    let full : Fin q → Fin (d+1) → BitSource 0 p :=
      fun i => Fin.append (addr i) (fun _ : Fin 1 => .constant false)
    have same (x : Fin p → Bool) (i : Fin q) :
        (r4Word full x i).val = (r4Word addr x i).val := by
      unfold r4Word
      rw [← Routing.wordValue_addressEquiv,← Routing.wordValue_addressEquiv,
        Routing.wordValue_sum,Fin.sum_univ_add,Routing.wordValue_sum]
      simp [full,BitSource.read]
    have room : 2^d + q ≤ 2^(d+1) := by
      change q ≤ 2^d at hq
      rw [pow_succ]
      omega
    have hc := r4LookupFull F hw room table full value
    refine Eq.mpr (congrArg (r5Circuit _ _) ?_) hc
    funext x
    have eval (i : Fin q) :
        r4Header table x (r4Word full x i).val = r4Word table x (r4Word addr x i) := by
      rw [same,r4Header,dite_eq_left (r4Word addr x i).isLt]
    simp only [eval]

private theorem r4LookupBatch (F : Type) [Field F] {h q p : ℕ} (hw : 2 ≤ h)
    (table : Fin (2^(h-1)) → Fin h → BitSource 0 p)
    (addr : Fin q → Fin (h-1) → BitSource 0 p)
    (value : Fin q → Fin h → BitSource 0 p) :
    r5Circuit h ((32768 * ((q + 2^h) * h) : ℕ) : ℝ)
      (fun x => if ∀ i, r4Word value x i = r4Word table x (r4Word addr x i) then 1 else (0:F)) := by
  let S := 2^(h-1)
  have cover : ∃ b k : ℕ, b*S ≤ q+S ∧ k ≤ S ∧
      ∃ pick : Fin b → Fin k → Fin q, ∀ i, ∃ u v, pick u v = i := by
    by_cases hq : q ≤ S
    · exact ⟨1,q,by simp,hq,fun _ i => i,fun i => ⟨0,i,rfl⟩⟩
    let b := q / S + 1
    have fit : q ≤ b*S := by
      have hS : 0 < S := by unfold S; positivity
      have hm := Nat.mod_lt q hS
      have hd := Nat.mod_add_div q S
      rw [Nat.mul_comm S] at hd
      unfold b
      rw [Nat.succ_mul]
      omega
    let pick (u : Fin b) (v : Fin S) : Fin q :=
      if hi : (finProdFinEquiv (u,v)).val < q then ⟨_,hi⟩ else v.castLE (by omega)
    refine ⟨b,S,?_,le_rfl,pick,fun i => ?_⟩
    · exact (Nat.succ_mul (q / S) S).le.trans (Nat.add_le_add_right (Nat.div_mul_le_self q S) S)
    obtain ⟨⟨u,v⟩,e⟩ := (finProdFinEquiv (m := b) (n := S)).surjective (i.castLE fit)
    refine ⟨u,v,?_⟩
    simp only [pick,e,Fin.val_castLE,dite_eq_left i.isLt]
  obtain ⟨b,k,hb,hk,pick,hpick⟩ := cover
  let good (x : Fin p → Bool) (i : Fin q) :=
    r4Word value x i = r4Word table x (r4Word addr x i)
  let g (u : Fin b) (x : Fin p → Bool) : F := if ∀ v, good x (pick u v) then 1 else 0
  have hg (u : Fin b) : r5Circuit h ((16384 * 2^h * h : ℕ) : ℝ) (g u) :=
    r4Lookup F hw hk table (addr ∘ pick u) (value ∘ pick u)
  let wire (_ : Fin b) (j : Fin p) : BitSource 0 p := .pin j
  obtain ⟨t,N,feed,he,hs⟩ := r5Glue (r := fun _ => p) g wire hg
  refine ⟨t,N,feed,fun x => ?_,hs.trans ?_⟩
  · have iff : (∀ u v, good x (pick u v)) ↔ ∀ i, good x i := by
      constructor
      · intro H i
        obtain ⟨u,v,rfl⟩ := hpick i
        exact H u v
      · exact fun H u v => H _
    rw [← he]
    simp only [Fintype.sum_unique, wire, BitSource.read, g]
    rw [Fintype.prod_boole (p := fun u => ∀ v, good x (pick u v))]
    split
    · rename_i H
      rw [ite_eq_left (iff.mpr H)]
    · rename_i H
      rw [ite_eq_right (mt iff.mp H)]
  · have twice : 2^h = S*2 := by
      exact (congrArg (fun n : ℕ => 2^n) (show h = h-1+1 by omega)).trans (pow_succ 2 (h-1))
    simp only [Nat.cast_zero,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Nat.cast_mul, Nat.cast_le]
    calc
      _ = 32768 * ((b*S) * h) := by rw [twice]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right h (hb.trans (by omega)))

private theorem r4FunctionBatch (F : Type) [Field F] {h q p : ℕ} (hw : 2 ≤ h)
    (f : (Fin (h-1) → Bool) → (Fin h → Bool))
    (addr : Fin q → Fin (h-1) → BitSource 0 p)
    (value : Fin q → Fin h → BitSource 0 p) :
    r5Circuit h ((32768 * ((q + 2^h) * h) : ℕ) : ℝ)
      (fun x => if ∀ i j, (value i j).read Fin.elim0 x =
          f (fun k => (addr i k).read Fin.elim0 x) j then 1 else (0:F)) := by
  let table (i : Fin (2^(h-1))) (j : Fin h) : BitSource 0 p :=
    .constant (f ((Routing.addressEquiv (h-1)).symm i) j)
  refine Eq.mpr (congrArg (r5Circuit h _) ?_) (r4LookupBatch F hw table addr value)
  funext x
  simp only [r4Word, table, BitSource.read, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
    funext_iff]
  split <;> rename_i H <;> simp [H]

-- Batch many copies of a small input table over the finite coefficient field
/-- A one-hot field value has exactly one admissible code, including all padding.
Each output bit contributes one unary factor. -/
private theorem r5Small {F : Type} [Field F] [Fintype F] {h e : ℕ}
    (hw : 2 ≤ h) (hF : Fintype.card F ≤ h) (he : e ≤ h-1)
    (d : ℕ) (f : (Fin e → Bool) → F) :
    r5Circuit h ((32770 * ((d + 2^h) * h) : ℕ) : ℝ)
      (fun x : Fin (d*e) → Bool => ∏ i : Fin d, f (fun j => x (finProdFinEquiv (i,j)))) := by
  let key (a : F) : Fin h := ((Fintype.equivFin F) a).castLE hF
  let val := Function.invFun key
  have hval : Function.LeftInverse val key :=
    Function.leftInverse_invFun ((Fin.castLE_injective hF).comp (Fintype.equivFin F).injective)
  let tab (b : Fin (h-1) → Bool) (j : Fin h) :=
    decide (key (f (fun m => b (m.castLE he))) = j)
  let addr (i : Fin d) (j : Fin (h-1)) : BitSource 0 (d*e+d*h) :=
    if hj : j.val < e then
      .pin (finSumFinEquiv (.inl (finProdFinEquiv (i,⟨j.val,hj⟩)))) else .constant false
  let out (j : Fin (d*h)) : BitSource 0 (d*e+d*h) := .pin (finSumFinEquiv (.inr j))
  let value (i : Fin d) (j : Fin h) := out (finProdFinEquiv (i,j))
  let test (a : Fin (d*e+d*h) → Bool) : F :=
    if ∀ i j, (value i j).read Fin.elim0 a =
      tab (fun k => (addr i k).read Fin.elim0 a) j then 1 else 0
  let L : ℝ := ((32768 * ((d + 2^h) * h) : ℕ) : ℝ)
  have ht : r5Circuit h L test := r4FunctionBatch F hw tab addr value
  let N : BitNetwork F (d*e+d*h) :=
    { internal := 0
      cells := d*h
      source := fun j _ => out j
      table := fun j b => if b 0 then val (finProdFinEquiv.symm j).2 else 1 }
  have hn : r5Circuit h ((d*h : ℕ) : ℝ) N.eval := by
    refine ⟨0,N,Fin.elim0,fun x => ?_,?_⟩
    · simp [r5Eval, BitNetwork.eval]
    · simp [N]
  let g (b : Bool) := if b then test else N.eval
  let C (b : Bool) := if b then L else ((d*h : ℕ) : ℝ)
  have hg (b : Bool) : r5Circuit h (C b) (g b) := by
    cases b
    · exact hn
    · exact ht
  let wire (_ : Bool) (j : Fin (d*e+d*h)) : BitSource (d*h) (d*e) :=
    Sum.elim BitSource.pin BitSource.hidden (finSumFinEquiv.symm j)
  obtain ⟨t,Q,feed,eval,paid⟩ := r5Glue (r := fun _ => d*e+d*h) g wire hg
  refine ⟨t,Q,feed,fun x => ?_,paid.trans ?_⟩
  · let a (y : Fin (d*h) → Bool) (j : Fin (d*e+d*h)) := (wire true j).read y x
    let z (i : Fin d) := f (fun j => x (finProdFinEquiv (i,j)))
    let code (k : Fin (d*h)) := decide (key (z (finProdFinEquiv.symm k).1) =
      (finProdFinEquiv.symm k).2)
    have eq (y : Fin (d*h) → Bool) : test (a y) = if y = code then 1 else 0 := by
      have ha (i : Fin d) (m : Fin e) :
          (addr i (m.castLE he)).read Fin.elim0 (a y) = x (finProdFinEquiv (i,m)) := by
        simp [addr,m.isLt,BitSource.read,a,wire]
      have iff : (∀ i j, (value i j).read Fin.elim0 (a y) =
          tab (fun k => (addr i k).read Fin.elim0 (a y)) j) ↔ y = code := by
        have hv (i : Fin d) (j : Fin h) : (value i j).read Fin.elim0 (a y) =
            y (finProdFinEquiv (i,j)) := by simp [value,out,BitSource.read,a,wire]
        simp only [hv,tab,ha]
        constructor
        · intro hy
          funext k
          obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
          simpa only [code,z,Equiv.symm_apply_apply] using hy i j
        · rintro rfl i j
          simp only [code,z,Equiv.symm_apply_apply]
      exact if_congr iff rfl rfl
    rw [← eval]
    simp only [Fintype.prod_bool,g,ite_true,Bool.false_eq_true,ite_false]
    change _ = ∑ y, test (a y) * N.eval (a y)
    simp only [eq,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']
    unfold BitNetwork.eval
    rw [Fintype.sum_unique]
    unfold BitNetwork.weight
    erw [← (finProdFinEquiv (m := d) (n := h)).prod_comp (N.factor (a code) default), Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    simp only [BitNetwork.factor,N,out,BitSource.read,a,wire,Equiv.symm_apply_apply,
      Sum.elim_inr,code,decide_eq_true_eq,Fintype.prod_ite_eq]
    exact (hval (z i)).symm
  · simp only [Fintype.sum_bool,C,ite_true,Bool.false_eq_true,ite_false,L,
      ← Nat.cast_add,Nat.cast_le]
    rw [Nat.add_mul]
    omega

/-- Enforce one high-word selector with one initial check, one transition per bit,
and one terminal check. All prefix flags are determined before the terminal check. -/
private theorem r5SmallMask (F : Type) [Field F] (h : ℕ) {r : ℕ} (v : Fin r → Bool) :
    r5Circuit h ((2*r+3 : ℕ) : ℝ)
      (fun x : Fin (r+1) → Bool =>
        if x (Fin.last r) = decide (v = fun j => x j.castSucc) then 1 else (0 : F)) := by
  let src : Fin (r+2) → Fin 3 → BitSource (r+1) (r+1) :=
    Fin.cases ![.hidden (Fin.last r), .pin (Fin.last r), .constant false]
      (Fin.cases (fun _ => .hidden 0) (fun i => ![.hidden i.castSucc, .pin i.castSucc,
        .hidden i.succ]))
  let tab : Fin (r+2) → (Fin 3 → Bool) → F :=
    Fin.cases (fun b => if b 1 = b 0 then 1 else 0)
      (Fin.cases (fun b => if b 0 then 1 else 0)
        (fun i b => if b 2 = (b 0 && (b 1 == v i)) then 1 else 0))
  let N : BitNetwork F (r+1) := ⟨r+1,r+2,src,tab⟩
  refine ⟨0,N,Fin.elim0,fun x => ?_,?_⟩
  · let pin := fun j : Fin r => x j.castSucc
    let y := TableCompiler.prefixMatch v pin
    have start (a : Fin (r+1) → Bool) :
        N.factor x a (Fin.succ 0) = if a 0 then 1 else 0 := by rfl
    have step (a : Fin (r+1) → Bool) (i : Fin r) :
        N.factor x a i.succ.succ =
          if a i.succ = (a i.castSucc && (pin i == v i)) then 1 else 0 := by rfl
    have last (a : Fin (r+1) → Bool) :
        N.factor x a 0 = if x (Fin.last r) = a (Fin.last r) then 1 else 0 := by rfl
    have other (a : Fin (r+1) → Bool) (ha : a ≠ y) : N.weight x a = 0 := by
      by_contra hn
      have nz (i : Fin (r+2)) : N.factor x a i ≠ 0 :=
        fun hz => hn (Finset.prod_eq_zero (Finset.mem_univ _) hz)
      apply ha
      apply TableCompiler.eq_prefixMatch
      · by_contra hx
        exact nz (Fin.succ 0) (by rw [start, ite_eq_right hx])
      · intro i
        by_contra hx
        exact nz i.succ.succ (by rw [step, ite_eq_right hx])
    simp only [r5Eval,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    rw [Fintype.sum_eq_single y other]
    unfold BitNetwork.weight
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [last,start,step,y,TableCompiler.prefixMatch_succ]
    simp [pin]
  · simp only [N,zero_mul,add_zero,Nat.cast_le]
    omega

/-- One static high word is shared by all copies of a single batched lookup. -/
private theorem r5SmallSlice {F : Type} [Field F] [Fintype F] {h e k r : ℕ}
    (hw : 2 ≤ h) (hF : Fintype.card F ≤ h) (hk : k+1 ≤ h-1)
    (d : ℕ) (s : Fin k ⊕ Fin r ≃ Fin e) (v : Fin r → Bool) (f : (Fin e → Bool) → F) :
    r5Circuit h ((32770 * ((d + 2^h) * h) + d * (2*r+4) : ℕ) : ℝ)
      (fun x : Fin (d*e) → Bool => ∏ i : Fin d,
        if v = (fun j => x (finProdFinEquiv (i,s (.inr j))))
        then f (fun j => x (finProdFinEquiv (i,j))) else 1) := by
  let tab (a : Fin (k+1) → Bool) :=
    if a (Fin.last k) then f (Sum.elim (fun j => a j.castSucc) v ∘ s.symm) else 1
  let look (a : Fin (d*(k+1)) → Bool) := ∏ i : Fin d, tab (fun j => a (finProdFinEquiv (i,j)))
  let mask (a : Fin (r+1) → Bool) : F :=
    if a (Fin.last r) = decide (v = fun j => a j.castSucc) then 1 else 0
  let low (i : Fin d) : Fin (k+1) → BitSource d (d*e) :=
    Fin.lastCases (.hidden i) (fun j => .pin (finProdFinEquiv (i,s (.inl j))))
  let high (i : Fin d) : Fin (r+1) → BitSource d (d*e) :=
    Fin.lastCases (.hidden i) (fun j => .pin (finProdFinEquiv (i,s (.inr j))))
  let ar : Option (Fin d) → ℕ
    | none => d*(k+1)
    | some _ => r+1
  let C : Option (Fin d) → ℝ
    | none => ((32770 * ((d + 2^h) * h) : ℕ) : ℝ)
    | some _ => ((2*r+3 : ℕ) : ℝ)
  let g : ∀ o, (Fin (ar o) → Bool) → F
    | none => look
    | some _ => mask
  let wire : ∀ o, Fin (ar o) → BitSource d (d*e)
    | none => fun j => low (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    | some i => high i
  have hg (o) : r5Circuit h (C o) (g o) := by
    cases o with
    | none => exact r5Small hw hF hk d tab
    | some _ => exact r5SmallMask F h v
  obtain ⟨t,N,feed,eval,paid⟩ := r5Glue g wire hg
  refine ⟨t,N,feed,fun x => ?_,paid.trans ?_⟩
  · let input (i : Fin d) (j : Fin e) := x (finProdFinEquiv (i,j))
    let hi (i : Fin d) (j : Fin r) := input i (s (.inr j))
    let y (i : Fin d) := decide (v = hi i)
    have hm (a : Fin d → Bool) (i : Fin d) :
        g (some i) (fun j => (wire (some i) j).read a x) = if a i = y i then 1 else 0 := by
      simp only [g,wire,mask,high,Fin.lastCases_last,Fin.lastCases_castSucc,BitSource.read]
      rfl
    have hl (i : Fin d) :
        tab (fun j => (low i j).read y x) = if v = hi i then f (input i) else 1 := by
      simp only [tab,low,Fin.lastCases_last,Fin.lastCases_castSucc,BitSource.read,y,
        decide_eq_true_eq]
      split
      · rename_i eq
        congr 1
        funext j
        obtain ⟨a,rfl⟩ := s.surjective j
        cases a <;> simp [eq,hi,input]
      · rfl
    rw [← eval]
    simp only [Fintype.prod_option,hm,Fintype.prod_boole,← funext_iff,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq']
    simp only [g,wire,look,Equiv.symm_apply_apply,hl]
    rfl
  · simp only [Fintype.sum_option,C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact le_of_eq (by ring)

/-- Multiplying the static slices activates exactly one at each copy.
There are exactly d coefficients per slice, independent of query batch rounding. -/
private theorem r5SmallWide {F : Type} [Field F] [Fintype F] {h e d M U : ℕ}
    (hw : 2 ≤ h) (hF : Fintype.card F ≤ h) (he : e ≤ 3*h) (hd : d ≤ 2^h)
    (hM : 2^h ≤ M) (hU : 1 ≤ U) (htable : 2^e ≤ M*U) (f : (Fin e → Bool) → F) :
    r5Circuit h ((262208 * (M*U*h) : ℕ) : ℝ)
      (fun x : Fin (d*e) → Bool => ∏ i : Fin d, f (fun j => x (finProdFinEquiv (i,j)))) := by
  have hsum : (d+2^h)*h ≤ 2*(2^h*h) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases small : e ≤ h-1
  · obtain ⟨t,N,feed,ev,paid⟩ := r5Small hw hF small d f
    refine ⟨t,N,feed,ev,paid.trans ?_⟩
    rw [Nat.cast_le]
    have hm := Nat.mul_le_mul_right h (hM.trans (Nat.le_mul_of_pos_right M hU))
    omega
  let k := h-2
  let r := e-k
  have split : k+r = e := by unfold r k; omega
  have hk : k+1 ≤ h-1 := by unfold k; omega
  let s : Fin k ⊕ Fin r ≃ Fin e := finSumFinEquiv.trans (finCongr split)
  let g (v : Fin r → Bool) (x : Fin (d*e) → Bool) :=
    ∏ i : Fin d, if v = (fun j => x (finProdFinEquiv (i,s (.inr j))))
      then f (fun j => x (finProdFinEquiv (i,j))) else 1
  let wire (_ : Fin r → Bool) (j : Fin (d*e)) : BitSource 0 (d*e) := .pin j
  have hg (v : Fin r → Bool) :
      r5Circuit h ((32770 * ((d + 2^h) * h) + d * (2*r+4) : ℕ) : ℝ) (g v) :=
    r5SmallSlice hw hF hk d s v f
  obtain ⟨t,N,feed,ev,paid⟩ := r5Glue (r := fun _ => d*e) g wire hg
  refine ⟨t,N,feed,fun x => ?_,paid.trans ?_⟩
  · rw [← ev]
    simp only [Fintype.sum_unique,g,wire,BitSource.read]
    rw [Finset.prod_comm]
    simp
  · simp only [Nat.cast_zero,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_mul,Nat.cast_le]
    have hextra : d*(2*r+4) ≤ 8*(2^h*h) := by
      calc
        _ ≤ 2^h * (8*h) := Nat.mul_le_mul hd (by omega)
        _ = _ := by ring
    have hscale : 2^r * 2^h = 4*2^e := by
      rw [← pow_add,show r+h = 2+e by unfold k at split; omega,pow_add]
      rfl
    calc
      _ ≤ 2^r * (65552*(2^h*h)) := Nat.mul_le_mul_left _ (by omega)
      _ = 65552*((2^r * 2^h)*h) := by ring
      _ = 262208*(2^e*h) := by rw [hscale]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htable)

-- Uniform polynomial descent on the directly compilable input classes
/-- The table bound needs no rounding. The auxiliary natural budget is the larger
of the tag capacity and the table size, so the lookup multiplier can be one. -/
private theorem r5RestrictedTable {F : Type} [Field F] [Fintype F] {h M e : ℕ}
    (hh : 4 ≤ h) (hF : Fintype.card F ≤ h) (hM : 2^h ≤ M) (hMM : M ≤ (2^h)^2)
    (X : BitNetwork F e) (table : (2:ℝ)^e ≤ (M:ℝ) * Real.sqrt h) :
    r5Circuit h (262208 * ((h^2 : ℕ) : ℝ) * ((M:ℝ)/(h:ℝ)^(1/2:ℝ)))
      (r5Copies (h^2) X) := by
  have hd : h^2 ≤ 2^h := by
    clear hF hM hMM table
    induction h, hh using Nat.le_induction with
    | base => decide
    | succ h hh ih =>
      rw [pow_succ 2 h]
      nlinarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have h0 : (0:ℝ) < h := by linarith
  have hs : 1 ≤ Real.sqrt h := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow h1 (by norm_num)
  have hu : Real.sqrt h ≤ (2:ℝ)^h := by
    have lt : h ≤ 2^h := (Nat.le_self_pow (by decide : 2 ≠ 0) h).trans hd
    have hw : (h:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast lt
    exact le_trans (by nlinarith [Real.sq_sqrt h0.le] : Real.sqrt h ≤ h) hw
  have he : e ≤ 3*h := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    calc
      _ ≤ (M:ℝ) * Real.sqrt h := table
      _ ≤ ((2:ℝ)^h)^2 * 2^h := by
        exact mul_le_mul (by exact_mod_cast hMM) hu (by positivity) (by positivity)
      _ = (2:ℝ)^(3*h) := by rw [← pow_mul, ← pow_add, show h*2+h = 3*h by omega]
  let L := max (2^h) (2^e)
  have fit : (L:ℝ) ≤ (M:ℝ) * Real.sqrt h := by
    rw [show L = max (2^h) (2^e) from rfl, Nat.cast_max]
    apply max_le
    · exact (Nat.cast_le.mpr hM).trans (le_mul_of_one_le_right (by positivity) hs)
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using table
  refine r5Mono (r5SmallWide (by omega : 2 ≤ h) hF he hd
    (le_max_left _ _ : 2^h ≤ L) (le_refl 1) (by rw [mul_one]; exact le_max_right _ _) X.eval) ?_
  rw [← Real.sqrt_eq_rpow]
  push_cast
  calc
    _ ≤ 262208 * ((M:ℝ) * Real.sqrt h * 1 * h) := by
      gcongr
      simpa [L] using fit
    _ = _ := by
      rw [← mul_div_assoc]
      apply (eq_div_iff (by positivity : Real.sqrt (h:ℝ) ≠ 0)).mpr
      rw [show 262208 * ((M:ℝ) * Real.sqrt h * 1 * h) * Real.sqrt h =
        262208 * (Real.sqrt h)^2 * h * M by ring, Real.sq_sqrt h0.le]
      ring

/-- The raw circuit may consume the same leading constant as the lookup.
The public charge stays separate from that constant. -/
private theorem r5RestrictedHost {F : Type} [Field F] [Fintype F] {h M k p : ℕ}
    (hh : 4 ≤ h) (hF : Fintype.card F ≤ h) (hM : 2^h ≤ M) (hMM : M ≤ (2^h)^2)
    (X : Approximation F k p) :
    let e := Fintype.card (Port p X.width)
    let d := h^2
    let s := (M:ℝ)/(h:ℝ)^(1/2:ℝ)
    ((2:ℝ)^e ≤ (M:ℝ) * Real.sqrt h ∨
      ((X.network.cells + X.network.internal : ℕ) : ℝ) ≤ 262208*s + e) →
    ∃ t : ℕ, ∀ Y : Approximation F k (Tagged.pins h h),
      let os := List.replicate t (CollapseOracle.tagCall h Y)
      ∃ H : Host F k (d*p) (Sockets os),
        Agrees (independentCopies d X) (tableApprox H.width (exactValue os H)) ∧
          (hostSize H : ℝ) ≤ 524416*d*s + 3*d*e := by
  intro e d s guard
  have circ : r5Circuit h ((d:ℝ) * (262208*s + e)) (r5Copies d X.network) := by
    rcases guard with table | raw
    · refine r5Mono (r5RestrictedTable hh hF hM hMM X.network table) ?_
      change 262208 * (d:ℝ) * s ≤ _
      linarith [show (0:ℝ) ≤ d * (e:ℝ) by positivity]
    · exact r5Fallback h d X.network _ (.inl raw)
  obtain ⟨t,ret⟩ := r5Host X circ
  refine ⟨t,?_⟩
  intro Y os
  obtain ⟨H,agree,paid⟩ := ret Y
  exact ⟨H,agree,paid.trans (by unfold e; exact le_of_eq (by ring))⟩

/-- The guarded descent has a uniform square replication count at each height.
Both t and the efficiency constants are chosen before the replacement. -/
private theorem r5Restricted (F : Type) [Field F] [Fintype F] :
    let a : ℝ := 1/2
    let C : ℝ := 524416
    0 < a ∧ a < 1 ∧ 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      let d := h^2
      0 < d ∧ (d : ℝ) ≤ C * (h : ℝ)^2 ∧
      ∀ M : ℕ, 2^h ≤ M → M ≤ (2^h)^2 → ∀ {k p : ℕ} (X : Approximation F k p),
      10 * (X.size + 1) ≤ M →
      let e := Fintype.card (Port p X.width)
      ((2:ℝ)^e ≤ (M:ℝ) * Real.sqrt h ∨
        (M:ℝ)/10 ≤ (M:ℝ)/(h:ℝ)^a + e ∨
        ((X.network.cells + X.network.internal : ℕ) : ℝ) ≤ (M:ℝ)/(h:ℝ)^a + e) →
      ∃ t : ℕ, ∀ Y : Approximation F k (Tagged.pins h h),
      let os := List.replicate t (CollapseOracle.tagCall h Y)
      ∃ H : Host F k (d*p) (Sockets os),
        Agrees (independentCopies d X) (tableApprox H.width (exactValue os H)) ∧
          (hostSize H : ℝ) ≤ C*d*((M : ℝ)/(h : ℝ)^a + e) := by
  intro a C
  refine ⟨by norm_num [a],by norm_num [a],by norm_num [C],?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (Fintype.card F)] with h hh hF
  intro d
  have hp : 0 < h := by omega
  refine ⟨by dsimp [d]; positivity,?_,?_⟩
  · rw [show d = h^2 from rfl,Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num [C])
  intro M hM hMM k p X fit e guard
  let s := (M:ℝ)/(h:ℝ)^a
  have hn : 0 ≤ s := by unfold s; positivity
  have hb : (2:ℝ)^e ≤ (M:ℝ) * Real.sqrt h ∨
      ((X.network.cells + X.network.internal : ℕ) : ℝ) ≤ 262208*s + e := by
    rcases guard with table | other
    · exact .inl table
    right
    apply le_trans (b := s+e) _ (by linarith)
    rcases other with dense | raw
    · apply le_trans _ dense
      have full : 10 * (X.network.cells + X.network.internal + e + 1) ≤ M := fit
      have le : 10 * (X.network.cells + X.network.internal) ≤ M := by omega
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<10),mul_comm]
      exact_mod_cast le
    · exact raw
  obtain ⟨t,ret⟩ := r5RestrictedHost hh hF hM hMM X hb
  refine ⟨t,?_⟩
  intro Y os
  obtain ⟨H,agree,paid⟩ := ret Y
  refine ⟨H,agree,paid.trans ?_⟩
  change 524416*(d:ℝ)*s + 3*d*e ≤ 524416*d*(s + e)
  linarith [show (0:ℝ) ≤ d * (e:ℝ) by positivity]

/-- Amplification uses disjoint public pins and no new hidden bits. -/
private theorem r5Amplify {F : Type} [Field F] {e h d : ℕ} {c : ℝ} {X : BitNetwork F e}
    (t : ℕ) (small : r5Circuit h c (r5Copies d X)) :
    r5Circuit h (t*c) (r5Copies (t*d) X) := by
  let wire (i : Fin t) (k : Fin (d*e)) : BitSource 0 (t*d*e) :=
    let u := finProdFinEquiv.symm k
    .pin (finProdFinEquiv (finProdFinEquiv (i,u.1),u.2))
  have glued := r5Glue (r := fun _ : Fin t => d*e) (C := fun _ => c)
    (fun _ => r5Copies d X) wire (fun _ => small)
  have agrees : (fun x => ∑ y : Fin 0 → Bool, ∏ i : Fin t,
      r5Copies d X (fun k => (wire i k).read y x)) = r5Copies (t*d) X := by
    funext x
    rw [Fintype.sum_unique]
    unfold r5Copies
    rw [← (finProdFinEquiv (m := t) (n := d)).prod_comp
      (fun i => X.eval (fun j => x (finProdFinEquiv (i,j)))), Fintype.prod_prod_type]
    simp only [wire, BitSource.read, Equiv.symm_apply_apply]
  rw [agrees] at glued
  simpa only [Nat.cast_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using glued

/-- The first multiple strictly past the square overshoots by at most one batch. -/
private theorem r5ChooseT {h d : ℕ} {C : ℝ}
    (hd : 0 < d) (ub : (d:ℝ) ≤ C*(h:ℝ)^2) :
    ∃ t : ℕ, 0 < t ∧ h^2 ≤ t*d ∧ ((t*d:ℕ):ℝ) ≤ (1+C)*(h:ℝ)^2 := by
  refine ⟨(h^2 / d).succ, Nat.succ_pos _, ?_, ?_⟩
  · exact ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
  · rw [Nat.succ_mul, Nat.cast_add, add_mul, one_mul]
    exact add_le_add (by exact_mod_cast Nat.div_mul_le_self (h^2) d) ub

/-- Opening a raw network on data only preserves both physical counts. -/
private theorem r5Public {F : Type} [Field F] {e : ℕ} (X : BitNetwork F e) :
    ∃ A : Approximation F 0 e, A.network.cells = X.cells ∧
      A.network.internal = X.internal ∧ Fintype.card (Port e A.width) = e ∧
      ∀ x, A.coeff x = X.eval (fun j => x (.inl j)) := by
  let b : Fin 0 → ℕ := Fin.elim0
  let pin (_ : Unit) (j : Fin e) : BitSource 0 (Fintype.card (Port e b)) :=
    .pin (Fintype.equivFin (Port e b) (.inl j))
  let A : Approximation F 0 e :=
    ⟨b, BitNetwork.glue (arity := fun _ : Unit => e) (fun _ => X) pin⟩
  refine ⟨A,?_,?_,?_,?_⟩
  · simp [A]
  · simp [A]
  · simp [Port, Wire]
  · intro x
    unfold Approximation.coeff
    dsimp only [A]
    rw [BitNetwork.glue_eval, Fintype.sum_unique, Fintype.prod_unique]
    simp [pin, BitSource.read]

/-- Read the tagged calls directly from the exposed socket pins. -/
private theorem r5ReadSockets {F : Type} [Field F] {k h : ℕ}
    (Y : Approximation F k (Tagged.pins h h)) (t : ℕ) :
    let os := List.replicate t (CollapseOracle.tagCall h Y)
    ∃ addr : Fin t → Fin (Tagged.pins h h) → Sockets os,
      ∀ y, exactWeight os y = ∏ i, Tagged.coeff F h h (y ∘ addr i) := by
  induction t with
  | zero => exact ⟨Fin.elim0, fun y => by simp [exactWeight]⟩
  | succ t ih =>
    obtain ⟨addr,ha⟩ := ih
    refine ⟨Fin.cases Sum.inl (fun i => Sum.inr ∘ addr i),?_⟩
    intro y
    rw [Fin.prod_univ_succ]
    exact congrArg (Tagged.coeff F h h (y ∘ Sum.inl) * ·) (ha (y ∘ Sum.inr))

/-- Charge one hidden bit for each socket in the contraction and one tagged
input for each socket in the open network. -/
private theorem r5CloseHost {F : Type} [Field F] {k h p : ℕ}
    (Y : Approximation F k (Tagged.pins h h)) (t : ℕ)
    (H : Host F k p (Sockets (List.replicate t (CollapseOracle.tagCall h Y))))
    (read : (Fin p → Bool) → Port p H.width → Bool)
    (src : Port p H.width → Fin p)
    (same : ∀ x i, read x i = x (src i)) :
    r5Circuit h (2*(hostSize H : ℝ))
      (fun x => exactValue (List.replicate t (CollapseOracle.tagCall h Y)) H (read x)) := by
  let os := List.replicate t (CollapseOracle.tagCall h Y)
  let S := Sockets os
  let P := Port p H.width
  let m := Fintype.card (P ⊕ S)
  let z := Fintype.card S
  let a := Fintype.equivFin (P ⊕ S)
  let b := Fintype.equivFin S
  let g (_ : Unit) (x : Fin m → Bool) :=
    H.network.eval x * exactWeight os (fun s => x (a (.inr s)))
  let C (_ : Unit) : ℝ := ((H.network.cells + H.network.internal + z : ℕ) : ℝ)
  have hz : z = t * Tagged.pins h h := r5Sockets Y t
  have hg (i : Unit) : r5Circuit h (C i) (g i) := by
    obtain ⟨addr,ha⟩ := r5ReadSockets Y t
    refine ⟨t,H.network,fun i j => .pin (a (.inr (addr i j))),?_,?_⟩
    · intro x
      unfold g r5Eval BitNetwork.eval
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg (H.network.weight x u * ·) (ha (fun s => x (a (.inr s))))
    · simp only [C,hz,le_refl]
  let wire (_ : Unit) (j : Fin m) : BitSource z p :=
    Sum.elim (fun i => BitSource.pin (src i)) (fun s => BitSource.hidden (b s)) (a.symm j)
  obtain ⟨n,N,feed,eval,paid⟩ := r5Glue (r := fun _ : Unit => m) g wire hg
  refine ⟨n,N,feed,fun x => ?_,paid.trans ?_⟩
  · rw [← eval]
    unfold exactValue
    apply Fintype.sum_equiv (Equiv.arrowCongr b (Equiv.refl Bool))
    intro y
    rw [Fintype.prod_unique]
    let v (i : Fin m) := Sum.elim (read x) y (a.symm i)
    have eq : (fun j => (wire () j).read ((Equiv.arrowCongr b (Equiv.refl Bool)) y) x) = v := by
      funext j
      dsimp only [wire,v]
      cases a.symm j <;> simp [BitSource.read, same, Equiv.arrowCongr]
    change H.network.eval v * exactWeight os y = g () _
    unfold g
    rw [eq]
    simp [v]
  · rw [Fintype.sum_unique]
    have hs : hostSize H = H.network.cells + H.network.internal + (Fintype.card P + z) :=
      congrArg (H.network.cells + H.network.internal + ·) Fintype.card_sum
    rw [hs]
    unfold C
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) H.network.cells, Nat.cast_nonneg (α := ℝ) H.network.internal,
      Nat.cast_nonneg (α := ℝ) (Fintype.card P)]

private theorem r5Unhost {F : Type} [Field F] {e : ℕ} (X : BitNetwork F e) :
    ∃ A : Approximation F 0 e, A.size = X.cells + X.internal + e ∧
      Fintype.card (Port e A.width) = e ∧
      ∀ (h d t : ℕ) (Y : Approximation F 0 (Tagged.pins h h)),
        let os := List.replicate t (CollapseOracle.tagCall h Y)
        ∀ H : Host F 0 (d*e) (Sockets os),
          Agrees (independentCopies d A) (tableApprox H.width (exactValue os H)) →
            r5Circuit h (2*(hostSize H : ℝ)) (r5Copies d X) := by
  obtain ⟨A,hc,hi,hp,ha⟩ := r5Public X
  refine ⟨A,by rw [Approximation.size,hc,hi,hp],hp,?_⟩
  intro h d t Y os H agree
  obtain ⟨b,N⟩ := H
  obtain ⟨hw,agree⟩ := agree
  change CorrectionFrame.copiesWidth d A.width = b at hw
  subst b
  let H : Host F 0 (d*e) (Sockets os) := ⟨CorrectionFrame.copiesWidth d A.width,N⟩
  let src : Port (d*e) H.width → Fin (d*e) := Sum.elim id (fun w => Fin.elim0 w.1.1)
  let read (x : Fin (d*e) → Bool) := x ∘ src
  have eval : r5Copies d X = fun x => exactValue os H (read x) := by
    funext x
    refine Eq.trans ?_ ((agree (read x)).trans (tableApprox_coeff H.width (exactValue os H) (read x)))
    change r5Copies d X x = (copies d A).coeff (read x)
    rw [copies_coeff]
    exact Finset.prod_congr rfl fun i _ =>
      (ha (fun j => read x (CorrectionFrame.copiesPortEquiv d A.width (i,j)))).symm
  rw [eval]
  exact r5CloseHost Y t H read src (fun _ _ => rfl)

/-- Forget labels by taking zero catalyst directions. Repeating the resulting
circuit raises the replication count to at least the square of the height. -/
private theorem r5SparseNecessary {F : Type} [Field F]
    (descent : Frozen.PolynomialDescent F) : r5Sparse F := by
  obtain ⟨a,C,ha,_,hC,run⟩ := descent
  refine ⟨min a (1/2),1+2*C,lt_min ha (by norm_num),min_le_right _ _,by linarith,?_⟩
  filter_upwards [run,eventually_ge_atTop 1] with h runH hh
  obtain ⟨d,hd,hD,build⟩ := runH
  obtain ⟨n,_,hlo,hhi⟩ := r5ChooseT hd hD
  refine ⟨n*d,hlo,hhi.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro M hM hMM e X fit _ _
  obtain ⟨A,size,card,ret⟩ := r5Unhost X
  obtain ⟨t,runT⟩ := build M hM hMM A (by rwa [size])
  let Y : Approximation F 0 (Tagged.pins h h) := tableApprox (fun _ => 0) (fun _ => 0)
  obtain ⟨H,agree,paid⟩ := runT Y
  refine r5Mono (r5Amplify n (ret h d t Y H agree)) ?_
  rw [card] at paid
  rw [Nat.cast_mul]
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0:ℝ) < h := by linarith
  have decr : (M:ℝ)/(h:ℝ)^a ≤ (M:ℝ)/(h:ℝ)^(min a (1/2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 (min_le_left _ _))
  calc
    _ ≤ n * (2 * (C*d*((M:ℝ)/(h:ℝ)^a + e))) := by gcongr
    _ = (2*C)*((n:ℝ)*d)*((M:ℝ)/(h:ℝ)^a + e) := by ring
    _ ≤ _ := by gcongr; linarith

/-- The lookup cost is uniform up to the tag capacity. A larger replication
count can therefore use the same table bound as the square replication case. -/
private theorem r5SparseTable {F : Type} [Field F] [Fintype F] {h M e d : ℕ}
    (hh : 2 ≤ h) (hF : Fintype.card F ≤ h) (hM : 2^h ≤ M) (hMM : M ≤ (2^h)^2)
    (hd : d ≤ 2^h) (X : BitNetwork F e) (table : (2:ℝ)^e ≤ (M:ℝ) * Real.sqrt h) :
    r5Circuit h (262208 * (h:ℝ)^2 * ((M:ℝ)/(h:ℝ)^(1/2:ℝ))) (r5Copies d X) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have h0 : (0:ℝ) < h := by linarith
  have hs : 1 ≤ Real.sqrt h := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow h1 (by norm_num)
  have hu : Real.sqrt h ≤ (2:ℝ)^h := by
    have hw : (h:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast (show h ≤ 2^h from Nat.lt_two_pow_self.le)
    exact le_trans (by nlinarith [Real.sq_sqrt h0.le] : Real.sqrt h ≤ h) hw
  have he : e ≤ 3*h := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    calc
      _ ≤ (M:ℝ) * Real.sqrt h := table
      _ ≤ ((2:ℝ)^h)^2 * 2^h :=
        mul_le_mul (by exact_mod_cast hMM) hu (by positivity) (by positivity)
      _ = (2:ℝ)^(3*h) := by rw [← pow_mul, ← pow_add, show h*2+h = 3*h by omega]
  let L := max (2^h) (2^e)
  have fit : (L:ℝ) ≤ (M:ℝ) * Real.sqrt h := by
    rw [show L = max (2^h) (2^e) from rfl, Nat.cast_max]
    apply max_le
    · exact (Nat.cast_le.mpr hM).trans (le_mul_of_one_le_right (by positivity) hs)
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using table
  refine r5Mono (r5SmallWide hh hF he hd (le_max_left _ _ : 2^h ≤ L)
    (le_refl 1) (by rw [mul_one]; exact le_max_right _ _) X.eval) ?_
  rw [← Real.sqrt_eq_rpow]
  push_cast
  calc
    _ ≤ 262208 * ((M:ℝ) * Real.sqrt h * 1 * h) := by
      gcongr
      simpa [L] using fit
    _ = _ := by
      rw [← mul_div_assoc]
      apply (eq_div_iff (by positivity : Real.sqrt (h:ℝ) ≠ 0)).mpr
      rw [show 262208 * ((M:ℝ) * Real.sqrt h * 1 * h) * Real.sqrt h =
        262208 * (Real.sqrt h)^2 * h * M by ring, Real.sq_sqrt h0.le]
      ring

/-- The two complement cases work at the same replication count as the
sparse compiler. Reinstating the labels charges all the public ports. -/
private theorem r5SparseSufficient {F : Type} [Field F] [Fintype F]
    (sparse : r5Sparse F) : Frozen.PolynomialDescent F := by
  obtain ⟨a,C,ha,ha',hC,run⟩ := sparse
  have hC0 : 0 < C := by linarith
  let B := 262208 + C
  have hB : 262208 ≤ B := by unfold B; linarith
  have hBC : C ≤ B := by unfold B; linarith
  have hB0 : 0 < B := by linarith
  have room : ∀ᶠ h : ℕ in atTop, C*(h:ℝ)^2 ≤ (2:ℝ)^h := by
    filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2
      one_lt_two).const_mul_left C).eventuallyLE] with h bound
    change ‖C*(h:ℝ)^2‖ ≤ ‖(2:ℝ)^h‖ at bound
    rwa [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at bound
  refine ⟨a,2*B+1,ha,by linarith,by linarith,?_⟩
  filter_upwards [run,room,eventually_ge_atTop 2,eventually_ge_atTop (Fintype.card F)]
    with h runH bound hh hF
  obtain ⟨d,hlo,hhi,build⟩ := runH
  have hd : d ≤ 2^h := by exact_mod_cast hhi.trans bound
  have hr : (h:ℝ)^2 ≤ d := by exact_mod_cast hlo
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have h0 : (0:ℝ) < h := by linarith
  refine ⟨d,lt_of_lt_of_le (pow_pos (by omega : 0 < h) 2) hlo,hhi.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro M hM hMM k p X fit
  let e := Fintype.card (Port p X.width)
  let s := (M:ℝ)/(h:ℝ)^a + e
  have hs : 0 ≤ s := by unfold s; positivity
  have circ : r5Circuit h (B*d*s) (r5Copies d X.network) := by
    rcases le_or_gt ((X.network.cells + X.network.internal : ℕ) : ℝ) s with raw | costly
    · refine r5Mono (r5Fallback h d X.network s (.inl raw)) ?_
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by linarith)) hs
    rcases le_or_gt ((2:ℝ)^e) ((M:ℝ)*Real.sqrt h) with table | wide
    · refine r5Mono (r5SparseTable hh hF hM hMM hd X.network table) ?_
      have div : (M:ℝ)/(h:ℝ)^(1/2:ℝ) ≤ s :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le h1 ha')).trans
            (le_add_of_nonneg_right (Nat.cast_nonneg e))
      gcongr
    · refine r5Mono (build M hM hMM X.network fit wide costly) ?_
      change C*d*s ≤ _
      gcongr
  obtain ⟨t,ret⟩ := r5Host X circ
  refine ⟨t,?_⟩
  intro Y os
  obtain ⟨H,agree,paid⟩ := ret Y
  refine ⟨H,agree,paid.trans ?_⟩
  change 2*(B*d*s) + (d:ℝ)*e ≤ (2*B+1)*d*s
  have pub : (e:ℝ) ≤ s := le_add_of_nonneg_left (by positivity)
  linarith [mul_le_mul_of_nonneg_left pub (Nat.cast_nonneg (α := ℝ) d)]

private theorem r5Equivalence (F : Type) [Field F] [Fintype F] :
    Frozen.PolynomialDescent F ↔ r5Sparse F :=
  ⟨r5SparseNecessary,r5SparseSufficient⟩

-- Even without the higher-dimensional input, the crossing gives the first
-- three natural dimensions in every field universe.
private theorem fromCrossingUpToTwo (F : Type*) [Field F] {D : ℕ} (le : D ≤ 2) :
    HasSpectralFlat F D := by
  apply HasSpectralFlat.of_le le
  apply HasSpectralFlat.of_prime_fields _ F
  intro p hp
  exact (planeOfNormalization normalization p (not_crossingBuilt p)).2

-- The implication from a family to a sparse compiler remains inside the equivalence.
private theorem sparseCriterion : Frozen.Original ↔ Frozen.SparseObligation := by
  constructor
  · intro claim F field finite family
    exact (r5Equivalence F).mp (claim.2.2.2.1 F family)
  · intro sparse
    exact fromPolynomial fun F _ _ family => (r5Equivalence F).mpr (sparse F family)

theorem frozenCore : Frozen.Statement := by
  exact ⟨normalization, planeOfNormalization normalization,
    fun F _ _ le => fromCrossingUpToTwo F le, r5Restricted, sparseCriterion⟩
