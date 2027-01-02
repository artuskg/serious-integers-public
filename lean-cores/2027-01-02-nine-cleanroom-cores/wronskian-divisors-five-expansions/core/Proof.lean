import Frozen

-- Expand along a difference of coordinate rows. The column sum kills the determinant.
private lemma cofactors {R : Type} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 4) (Fin 5) R) (hA : ∀ k, ∑ j, A k j = 0) (i : Fin 5) :
    (-1 : R) ^ i.val * (A.submatrix id i.succAbove).det =
      (A.submatrix id (4 : Fin 5).succAbove).det := by
  let u : Fin 5 → R := fun j => (if j = i then 1 else 0) - (if j = 4 then 1 else 0)
  let B : Matrix (Fin 5) (Fin 5) R := Matrix.of (Fin.cons u fun k => A k)
  have hb : B.mulVec 1 = 0 := by
    funext k
    change (∑ j, B k j * (1 : R)) = 0
    simp only [mul_one]
    cases k using Fin.cases with
    | zero => simp [B, u, Finset.sum_sub_distrib]
    | succ k => simpa [B] using hA k
  have hz : B.det = 0 := by
    by_contra h
    exact one_ne_zero (Matrix.eq_zero_of_mulVec_eq_zero h hb)
  have minor (j : Fin 5) : B.submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
    ext k l
    simp [B]
  rw [Matrix.det_succ_row_zero] at hz
  simp only [minor, B, Matrix.of_apply, Fin.cons_zero, u, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
  norm_num at hz
  exact sub_eq_zero.mp hz

private lemma allOrdinary {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) (p : P) (i : Fin 5) :
    Frozen.HasOrder (Frozen.W (x.f p) i) (x.w p) := by
  let A : Matrix (Fin 4) (Fin 5) (PowerSeries K) :=
    Matrix.of fun k j => (PowerSeries.derivative (R := K))^[k.val] (x.f p j)
  have hz (n : ℕ) : (∑ j, (PowerSeries.derivative (R := K))^[n] (x.f p j)) = 0 := by
    induction n with
    | zero => exact h.relation p
    | succ n ih => simp only [Function.iterate_succ_apply', ← map_sum, ih, map_zero]
  have he : (-1 : PowerSeries K) ^ i.val * Frozen.W (x.f p) i = Frozen.W (x.f p) 4 :=
    cofactors A (fun k => hz k.val) i
  have ho := h.ordinary p
  rw [← he] at ho
  rcases neg_one_pow_eq_or (PowerSeries K) i.val with e | e <;>
    simpa [e, Frozen.HasOrder] using ho

private lemma castOrder {K : Type} [Field K] {f : PowerSeries K} {m : ℕ}
    (h : Frozen.HasOrder f m) :
    (f : LaurentSeries K) ≠ 0 ∧ (f : LaurentSeries K).order = (m : ℤ) := by
  have hn : (f : LaurentSeries K).coeff (↑m) ≠ 0 := by
    rw [LaurentSeries.coeff_coe_powerSeries]
    exact h.2
  have hf := HahnSeries.ne_zero_of_coeff_ne_zero hn
  refine ⟨hf, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn)
    ((HahnSeries.le_order_iff_forall hf).mpr ?_)⟩
  intro j hj
  rw [PowerSeries.coeff_coe]
  split
  · rfl
  · exact h.1 _ (by omega)

private lemma orderProduct {K : Type} [Field K] (f : Fin 4 → PowerSeries K)
    (m : Fin 4 → ℕ) (h : ∀ i, Frozen.HasOrder (f i) (m i)) (s : Finset (Fin 4)) :
    (∏ i ∈ s, (f i : LaurentSeries K)) ≠ 0 ∧
    (∏ i ∈ s, (f i : LaurentSeries K)).order = ∑ i ∈ s, (m i : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hn, ho⟩ := castOrder (h a)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, HahnSeries.order_mul hn ih.1, ho, ih.2]
    exact ⟨mul_ne_zero hn ih.1, rfl⟩

private lemma quotientOrder {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) (p : P) (i : Fin 5) :
    Frozen.D (x.f p) i ≠ 0 ∧
    (Frozen.D (x.f p) i).order =
      (x.w p : ℤ) - (∑ j, (x.m p j : ℤ)) + (x.m p i : ℤ) := by
  obtain ⟨hw, hw'⟩ := castOrder (allOrdinary h p i)
  obtain ⟨hf, hf'⟩ := orderProduct (fun j => x.f p (i.succAbove j))
    (fun j => x.m p (i.succAbove j)) (fun j => h.sections p (i.succAbove j)) Finset.univ
  have hd : Frozen.D (x.f p) i ≠ 0 := div_ne_zero hw hf
  have he := HahnSeries.order_mul hd hf
  rw [show Frozen.D (x.f p) i * (∏ j, (x.f p (i.succAbove j) : LaurentSeries K)) =
        (Frozen.W (x.f p) i : LaurentSeries K) from div_mul_cancel₀ _ hf, hw', hf'] at he
  refine ⟨hd, ?_⟩
  rw [Fin.sum_univ_succAbove (fun j => (x.m p j : ℤ)) i]
  omega

-- The kth derivative after multiplying by z^k and removing z^m.
private noncomputable def shiftedJet {K : Type} [Field K] (f : PowerSeries K)
    (m k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun r => ((r + m).descFactorial k : K) * PowerSeries.coeff (r + m) f

private lemma scaledCoeff {K : Type} [Field K] (f : PowerSeries K) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * (PowerSeries.derivative (R := K))^[k] f) =
      (n.descFactorial k : K) * PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_X_pow_mul']
  split
  next h =>
    rw [PowerSeries.coeff_iterate_derivative, ← Nat.add_descFactorial_eq_ascFactorial,
      Nat.sub_add_cancel h]
  next h => rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]

private lemma shiftedFactor {K : Type} [Field K] {f : PowerSeries K}
    {m : ℕ} (h : Frozen.HasOrder f m) (k : ℕ) :
    PowerSeries.X ^ k * (PowerSeries.derivative (R := K))^[k] f =
      PowerSeries.X ^ m * shiftedJet f m k := by
  apply PowerSeries.ext
  intro n
  rw [scaledCoeff, PowerSeries.coeff_X_pow_mul']
  split
  next hmn => rw [shiftedJet, PowerSeries.coeff_mk, Nat.sub_add_cancel hmn]
  next hmn => rw [h.1 n (by omega), mul_zero]

private noncomputable def logJet {K : Type} [Field K] (f : PowerSeries K)
    (m k : ℕ) : PowerSeries K :=
  shiftedJet f m k * (shiftedJet f m 0)⁻¹

private lemma logJetSpec {K : Type} [Field K] {f : PowerSeries K} {m : ℕ}
    (h : Frozen.HasOrder f m) (k : ℕ) :
    PowerSeries.X ^ k * (PowerSeries.derivative (R := K))^[k] f = f * logJet f m k ∧
    PowerSeries.constantCoeff (logJet f m k) = (m.descFactorial k : K) := by
  have hc (r : ℕ) : PowerSeries.constantCoeff (shiftedJet f m r) =
      (m.descFactorial r : K) * PowerSeries.coeff m f := by
    simp [shiftedJet]
  have hu : PowerSeries.constantCoeff (shiftedJet f m 0) ≠ 0 := by simpa [hc] using h.2
  constructor
  · have hf : f = PowerSeries.X ^ m * shiftedJet f m 0 := by simpa using shiftedFactor h 0
    calc
      _ = PowerSeries.X ^ m * shiftedJet f m k := shiftedFactor h k
      _ = PowerSeries.X ^ m * shiftedJet f m k *
          (shiftedJet f m 0 * (shiftedJet f m 0)⁻¹) := by rw [PowerSeries.mul_inv_cancel _ hu, mul_one]
      _ = (PowerSeries.X ^ m * shiftedJet f m 0) * logJet f m k := by unfold logJet; ring
      _ = _ := by rw [← hf]
  · rw [logJet, map_mul, PowerSeries.constantCoeff_inv, hc, hc]
    simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, mul_assoc, mul_inv_cancel₀ h.2, mul_one]

private noncomputable def logMatrix {K : Type} [Field K] (f : Fin 5 → PowerSeries K)
    (m : Fin 5 → ℕ) (i : Fin 5) : Matrix (Fin 4) (Fin 4) (PowerSeries K) :=
  Matrix.of fun k j => logJet (f (i.succAbove j)) (m (i.succAbove j)) k.val

private lemma scaledDet {K : Type} [Field K] {f : Fin 5 → PowerSeries K}
    {m : Fin 5 → ℕ} (h : ∀ i, Frozen.HasOrder (f i) (m i)) (i : Fin 5) :
    PowerSeries.X ^ 6 * Frozen.W f i =
      (∏ j, f (i.succAbove j)) * (logMatrix f m i).det := by
  have hp : (PowerSeries.X : PowerSeries K) ^ 6 =
      ∏ k : Fin 4, (PowerSeries.X : PowerSeries K) ^ k.val := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
  rw [hp, Frozen.W, ← Matrix.det_mul_column, ← Matrix.det_mul_row]
  congr 1
  ext k j : 1
  exact (logJetSpec (h (i.succAbove j)) k.val).1

private lemma constantDet {K : Type} [Field K] {f : Fin 5 → PowerSeries K}
    {m : Fin 5 → ℕ} (h : ∀ i, Frozen.HasOrder (f i) (m i)) (i : Fin 5) :
    PowerSeries.constantCoeff (logMatrix f m i).det = Frozen.signedV K m i := by
  let v : Fin 4 → K := fun j => m (i.succAbove j)
  have hv : (Matrix.vandermonde v).det = Frozen.signedV K m i := Matrix.det_vandermonde v
  rw [RingHom.map_det, ← hv, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun k => descPochhammer K k.val) (fun k => descPochhammer_natDegree K _)
      (fun k => monic_descPochhammer K _), ← Matrix.det_transpose]
  congr 1
  ext j k
  rw [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, logMatrix,
    Matrix.of_apply, (logJetSpec (h (i.succAbove j)) k.val).2, Matrix.of_apply]
  exact (descPochhammer_eval_eq_descFactorial K _ _).symm

private lemma localExpansion {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) (p : P) (i : Fin 5) :
    Frozen.D (x.f p) i * HahnSeries.single (6 : ℤ) 1 =
      ((logMatrix (x.f p) (x.m p) i).det : LaurentSeries K) := by
  have hf := (orderProduct (fun j => x.f p (i.succAbove j))
    (fun j => x.m p (i.succAbove j)) (fun j => h.sections p (i.succAbove j)) Finset.univ).1
  have he := congrArg (HahnSeries.ofPowerSeries ℤ K) (scaledDet (h.sections p) i)
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, map_mul, map_prod] at he
  rw [Frozen.D, div_mul_eq_mul_div, div_eq_iff hf, mul_comm, mul_comm _ (∏ j,
    (x.f p (i.succAbove j) : LaurentSeries K))]
  exact he

private lemma localTerms {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) (p : P) (i : Fin 5) :
    -6 ≤ (Frozen.D (x.f p) i).order ∧
    (Frozen.D (x.f p) i).coeff (-6) = Frozen.signedV K (x.m p) i := by
  have he := localExpansion h p i
  constructor
  · refine (HahnSeries.le_order_iff_forall (quotientOrder h p i).1).mpr ?_
    intro j hj
    have hz := congrArg (fun y : LaurentSeries K => y.coeff (j + 6)) he
    rw [HahnSeries.coeff_mul_single, add_sub_cancel_right, mul_one, PowerSeries.coeff_coe,
      ite_eq_left (by omega)] at hz
    exact hz
  · have hc := congrArg (fun y : LaurentSeries K => y.coeff (↑(0 : ℕ))) he
    rw [HahnSeries.coeff_mul_single, mul_one, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantDet (h.sections p)] at hc
    simpa using hc

-- Splitting off i preserves all multiplicities, including its possible second zero.
private lemma splitRow (m : Fin 5 → ℕ) (i : Fin 5) :
    (List.ofFn m).Perm (m i :: List.ofFn (fun j => m (i.succAbove j))) := by
  have nd : (i :: List.ofFn i.succAbove).Nodup := by
    rw [List.nodup_cons, List.mem_ofFn, Fin.exists_succAbove_eq_iff]
    exact ⟨not_not.mpr rfl, List.nodup_ofFn.mpr Fin.succAbove_right_injective⟩
  have hp : (List.ofFn (id : Fin 5 → Fin 5)).Perm (i :: List.ofFn i.succAbove) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr Function.injective_id) nd).mpr ?_
    intro j
    simp only [List.mem_ofFn, List.mem_cons, Fin.exists_succAbove_eq_iff]
    exact ⟨fun _ => eq_or_ne j i, fun _ => ⟨j, rfl⟩⟩
  simpa only [List.map_ofFn, List.map_cons, Function.comp_id] using! hp.map m

private lemma sortedRemainder {v : Fin 4 → ℕ} (hinj : Function.Injective v)
    (hz : ∃ j, v j = 0) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ (List.ofFn v).Perm [0, a, b, c] := by
  let s := Finset.univ.image v
  have card : s.card = 4 := by simp [s, Finset.card_image_of_injective _ hinj]
  let e := s.orderEmbOfFin card
  have hr : ∀ a, (∃ j, e j = a) ↔ ∃ j, v j = a := by
    intro a
    change a ∈ Set.range e ↔ _
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  have hperm : (List.ofFn v).Perm (List.ofFn e) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hinj)
      (List.nodup_ofFn.mpr e.injective)).mpr ?_
    intro a
    rw [List.mem_ofFn, List.mem_ofFn, hr]
  obtain ⟨j, hj⟩ := (hr 0).mpr hz
  have he : e 0 = 0 := Nat.eq_zero_of_le_zero (hj ▸ e.monotone (Fin.zero_le j))
  refine ⟨e 1, e 2, e 3, ?_, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
  · exact he ▸ e.strictMono (show (0 : Fin 4) < 1 by decide)
  · rw [List.ofFn_succ (f := ⇑e), he] at hperm
    exact hperm

private lemma strictFromLead {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) (p : P) (i : Fin 5) (hu : x.m p i = 0)
    (hn : Frozen.signedV K (x.m p) i ≠ 0) : Frozen.Strict (x.m p) := by
  let v : Fin 4 → ℕ := fun j => x.m p (i.succAbove j)
  have hv : (Matrix.vandermonde (fun j => (v j : K))).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    exact hn
  have hinj : Function.Injective v := by
    intro a b hab
    exact Matrix.det_vandermonde_ne_zero_iff.mp hv (congrArg Nat.cast hab)
  have hz : ∃ j, v j = 0 := by
    by_contra hnone
    have hzero (j : Fin 4) : PowerSeries.coeff 0 (x.f p (i.succAbove j)) = 0 :=
      (h.sections p _).1 0 (Nat.pos_of_ne_zero (fun e => hnone ⟨j, e⟩))
    have hs := h.relation p
    rw [Fin.sum_univ_succAbove _ i] at hs
    have he := congrArg (PowerSeries.coeff 0) hs
    simp only [map_add, map_sum, hzero, Finset.sum_const_zero, add_zero, map_zero] at he
    exact (h.sections p i).2 (hu.symm ▸ he)
  obtain ⟨a, b, c, ha, hb, hc, perm⟩ := sortedRemainder hinj hz
  have hs := splitRow (x.m p) i
  rw [hu] at hs
  exact ⟨a, b, c, ha, hb, hc, hs.trans (perm.cons 0)⟩

private lemma outside {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) {p : P} (hp : p ∉ x.S) (i : Fin 5) : x.m p i = 0 :=
  Nat.eq_zero_of_not_pos fun hi => hp ((h.support p).mpr ⟨i, hi⟩)

-- The same excess over the claimed divisor occurs for every omitted label.
private noncomputable def excess {K P : Type} [Field K] (x : Frozen.Expansions K P)
    (p : P) : ℤ := by
  classical
  exact (x.w p : ℤ) - (∑ j, (x.m p j : ℤ)) + if p ∈ x.S then 6 else 0

private lemma orderExcess {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) (p : P) (i : Fin 5) :
    (Frozen.D (x.f p) i).order = Frozen.divisorBound x p i + excess x p := by
  rw [(quotientOrder h p i).2]
  by_cases hp : p ∈ x.S
  · simp only [Frozen.divisorBound, excess, hp, ite_true]
    omega
  · simp [Frozen.divisorBound, excess, hp, outside h hp]

private lemma excessNonneg {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) (p : P) : 0 ≤ excess x p := by
  by_cases hp : p ∈ x.S
  · obtain ⟨i, hi⟩ := h.generates p
    have hl := (localTerms h p i).1
    rw [orderExcess h] at hl
    simp only [Frozen.divisorBound, hp, ite_true, hi, Nat.cast_zero] at hl
    omega
  · simp [excess, hp, outside h hp]

private lemma noExcess {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) {p : P} (hp : p ∈ x.S) (hz : excess x p = 0) :
    Frozen.Strict (x.m p) ∧
    ∀ i, x.m p i = 0 → (Frozen.D (x.f p) i).coeff (-6) ≠ 0 := by
  have hn (i : Fin 5) (hi : x.m p i = 0) : (Frozen.D (x.f p) i).coeff (-6) ≠ 0 := by
    have ho : (Frozen.D (x.f p) i).order = -6 := by
      simp [orderExcess h, hz, Frozen.divisorBound, hp, hi]
    rw [← ho]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (quotientOrder h p i).1
  obtain ⟨i, hi⟩ := h.generates p
  exact ⟨strictFromLead h p i hi ((localTerms h p i).2 ▸ hn i hi), hn⟩

private lemma totalExcess {K P : Type} [Field K] {x : Frozen.Expansions K P}
    (h : Frozen.Hyp x) :
    (∑ p ∈ x.T, excess x p) = 6 * Frozen.chi x - (x.d : ℤ) := by
  classical
  have hd (i : Fin 5) : ∑ p ∈ x.T, (x.m p i : ℤ) = (x.d : ℤ) := by
    rw [← Finset.sum_subset h.covers (fun p _ hp => by simp [outside h hp i]),
      ← Nat.cast_sum, h.degree]
  have ht : x.T.filter (fun p => p ∈ x.S) = x.S := by
    ext p
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hp => h.covers hp)
  unfold excess
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h.weight,
    Finset.sum_comm (s := x.T) (t := Finset.univ), ← Finset.sum_filter, ht]
  simp [hd, Frozen.chi]
  ring

theorem frozenCore : Frozen.Statement := by
  intro K P _ _ x h
  have hsum := totalExcess h
  have hd : (x.d : ℤ) ≤ 6 * Frozen.chi x := by
    have hpos : 0 ≤ ∑ p ∈ x.T, excess x p :=
      Finset.sum_nonneg (fun p _ => excessNonneg h p)
    omega
  have bound (p : P) : excess x p ≤ 6 * Frozen.chi x - (x.d : ℤ) := by
    by_cases hp : p ∈ x.T
    · rw [← hsum]
      exact Finset.single_le_sum (fun q _ => excessNonneg h q) hp
    · have hs : p ∉ x.S := fun hm => hp (h.covers hm)
      have he : excess x p = 0 := by simp [excess, hs, outside h hs, h.finite p hp]
      omega
  refine ⟨?_, hd, ?_, ?_, ?_⟩
  · intro p i
    exact ⟨(quotientOrder h p i).1, by rw [orderExcess h]; exact le_add_of_nonneg_right (excessNonneg h p)⟩
  · intro p hp hns
    have hn : excess x p ≠ 0 := fun he => hns (noExcess h hp he).1
    have hpos := excessNonneg h p
    have hu := bound p
    refine ⟨by omega, fun i => ?_⟩
    rw [orderExcess h]
    omega
  · exact fun p _ i _ => (localTerms h p i).2
  · intro sat
    have hz (p : P) : excess x p = 0 := by
      have hl := excessNonneg h p
      have hu := bound p
      omega
    exact ⟨fun p i => by rw [orderExcess h, hz, add_zero],
      fun p hp => (noExcess h hp (hz p)).1, fun p hp => (noExcess h hp (hz p)).2⟩
