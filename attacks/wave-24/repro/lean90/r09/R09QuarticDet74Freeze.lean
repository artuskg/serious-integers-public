import Mathlib
open Matrix Finset
namespace R09
noncomputable section
abbrev Col (l : ℕ) := Fin (l+1) ⊕ Fin (l-1)
def q (l : ℕ) := l*(2*l-1)
def e (l : ℕ) := l^2-l+1
structure Point where
  a : ℤ
  b : ℤ
  z : ℤ

def Prim (x : Point) := IsCoprime x.a x.b
def Box (A B Z : ℝ) (x : Point) :=
  |(x.a : ℝ)| ≤ A ∧ |(x.b : ℝ)| ≤ B ∧ |(x.z : ℝ)| ≤ Z

def mon (l : ℕ) (x : Point) : Col l → ℤ
  | .inl j => x.a ^ j.val * x.b ^ (l-j.val)
  | .inr j => x.a ^ j.val * x.b ^ (l-2-j.val) * x.z

def mat (l : ℕ) (X : Col l → Point) : Matrix (Col l) (Col l) ℤ :=
  Matrix.of fun i j => mon l (X i) j

def bound (l : ℕ) (A B Z : ℝ) :=
  ((2*l).factorial : ℝ) * (A*B)^e l * Z^(l-1)

abbrev R (p l : ℕ) := ZMod (p ^ q l)

/-- A scale is applied with the weight of the row. The polynomials are shared
    across the class, with no row-dependent coefficients. -/
def Series {I : Type} (p l : ℕ) (X : I → Point) (u t : I → R p l)
    (C : Col l → Polynomial (R p l)) :=
  ∀ i j, u i ^ l * (mon l (X i) j : R p l) = (C j).eval (t i)

def Chart {I : Type} (p l : ℕ) (X : I → Point) :=
  ∃ (u t : I → R p l) (C : Col l → Polynomial (R p l)),
    (∀ i, IsUnit (u i)) ∧ (∀ i, (p : R p l) ∣ t i) ∧ Series p l X u t C

def Target : Prop :=
  ∀ (l p : ℕ), 2 ≤ l → p.Prime → ∀ X : Col l → Point,
    (Chart p l X → (p : ℤ)^q l ∣ (mat l X).det) ∧
    ∀ A B Z : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ Z → (∀ i, Box A B Z (X i)) →
      |((mat l X).det : ℝ)| ≤ bound l A B Z ∧
      (Chart p l X → bound l A B Z < (p : ℝ)^q l → (mat l X).det = 0)

def Common {I : Type} (l : ℕ) (X : I → Point) :=
  ∃ (U : Fin (l+1) → ℤ) (V : Fin (l-1) → ℤ), (U ≠ 0 ∨ V ≠ 0) ∧
    ∀ i, (∑ j, (X i).a ^ j.val * (X i).b ^ (l-j.val) * U j) +
      (X i).z * (∑ j, (X i).a ^ j.val * (X i).b ^ (l-2-j.val) * V j) = 0

theorem cardCol {l : ℕ} (hl : 2 ≤ l) : Fintype.card (Col l) = 2*l := by
  simp only [Col, Fintype.card_sum, Fintype.card_fin]
  omega

theorem commonKernel {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (h : ∀ f : J → I, (M.submatrix f id).det = 0) :
    ∃ c : J → ℤ, c ≠ 0 ∧ M *ᵥ c = 0 := by
  classical
  let N := M.map (Int.castRingHom ℚ)
  have hd : ¬ LinearIndependent ℚ N.col := by
    intro hi
    obtain ⟨K, a, _, hs, hb⟩ := exists_linearIndependent' ℚ N.row
    let := hb.finite
    let := Fintype.ofFinite K
    have he : Fintype.card J = Fintype.card K := by
      rw [← finrank_span_eq_card hi, ← N.rank_eq_finrank_span_cols,
          N.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hb]
    let b := Fintype.equivOfCardEq he
    have hu : IsUnit (N.submatrix (a ∘ b) id) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hb.comp b b.injective)
    have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    apply hn
    change ((Int.castRingHom ℚ).mapMatrix (M.submatrix (a ∘ b) id)).det = 0
    rw [← RingHom.map_det, h, map_zero]
  obtain ⟨v, hv, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors ℤ) univ v
  choose c hc using fun a => hd a (mem_univ _)
  have hc' (a : J) : (c a : ℚ) = (d.val : ℚ) * v a := by
    simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom] using hc a
  have dn : (d.val : ℚ) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  refine ⟨c, fun hz => ?_, ?_⟩
  · exact (mul_ne_zero dn hj) (by rw [← hc', hz]; simp)
  ext i
  have hh : ∑ k, v k * (M i k : ℚ) = 0 := by
    simpa [N, Finset.sum_apply] using congrFun hv i
  apply Int.cast_injective (α := ℚ)
  simp only [mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul, Int.cast_zero, hc']
  rw [← mul_zero (d.val : ℚ), ← hh, Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem minorsToForm {I : Type} [Fintype I] (l : ℕ) (X : I → Point)
    (h : ∀ f : Col l → I, (mat l (X ∘ f)).det = 0) : Common l X := by
  classical
  let M : Matrix I (Col l) ℤ := Matrix.of fun i j => mon l (X i) j
  obtain ⟨c, hn, hc⟩ := commonKernel M h
  refine ⟨fun j => c (.inl j), fun j => c (.inr j), ?_, fun i => ?_⟩
  · by_contra! h0
    apply hn
    funext j
    cases j with
    | inl j => exact congrFun h0.1 j
    | inr j => exact congrFun h0.2 j
  have hz := congrFun hc i
  simp only [M, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, mon, Pi.zero_apply] at hz
  rw [Finset.mul_sum, ← hz]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem consume (T : Target) {I : Type} [Fintype I] (l p : ℕ) (hl : 2 ≤ l)
    (hp : p.Prime) (X : I → Point) (prim : ∀ i, Prim (X i)) (hc : Chart p l X)
    (A B Z : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (box : ∀ i, Box A B Z (X i)) (small : bound l A B Z < (p : ℝ)^q l) :
    (∀ i, Prim (X i)) ∧ Common l X := by
  refine ⟨prim, minorsToForm l X fun f => ?_⟩
  obtain ⟨u,t,C,hu,ht,hs⟩ := hc
  exact ((T l p hl hp (X ∘ f)).2 A B Z ha hb hz (fun i => box (f i))).2
    ⟨u ∘ f, t ∘ f, C, fun i => hu (f i), fun i => ht (f i), fun i => hs (f i)⟩ small

section Controls

def idx : Col 2 ≃ Fin 4 := finSumFinEquiv
def par (s : ℤ) (i : Col 2) := s * (idx i).val
def sample (s : ℤ) (i : Col 2) : Point := ⟨par s i, 1, par s i ^ 3⟩

theorem sampleEntry (s : ℤ) (i j : Col 2) :
    mon 2 (sample s i) j = par s i ^ (idx j).val := by
  cases j with
  | inl j => fin_cases j <;> norm_num [sample, mon, idx, finSumFinEquiv]
  | inr j => fin_cases j; norm_num [sample, mon, idx, finSumFinEquiv]

theorem sampleDet (s : ℤ) : (mat 2 (sample s)).det = 12*s^6 := by
  have h : mat 2 (sample s) =
      (vandermonde (fun j : Fin 4 => s * j.val)).submatrix idx idx := by
    ext i j
    rw [mat, of_apply, sampleEntry, submatrix_apply, vandermonde_apply]
    rfl
  rw [h, det_submatrix_equiv_self, det_vandermonde]
  norm_num [show ∀ i : Fin 4, Ioi i = univ.filter (fun j => i < j) from fun i => by ext; simp, Finset.prod_filter, Fin.prod_univ_succ]
  ring

def powers (j : Col 2) : Polynomial (R 5 2) := Polynomial.X ^ (idx j).val

theorem sampleSeries (s : ℤ) :
    Series 5 2 (sample s) (fun _ => 1) (fun i => ↑(par s i)) powers := by
  intro i j
  simp [sampleEntry, powers]

theorem attainable :
    (∀ i, Prim (sample 5 i)) ∧ Chart 5 2 (sample 5) ∧
    Fintype.card (Col 2) = 4 ∧ q 2 = 6 ∧ e 2 = 3 ∧
    (mat 2 (sample 5)).det = 187500 ∧
    (5 : ℤ)^q 2 ∣ (mat 2 (sample 5)).det ∧
    ¬ (5 : ℤ)^(q 2+1) ∣ (mat 2 (sample 5)).det := by
  refine ⟨fun _ => isCoprime_one_right,
    ⟨_, _, _, fun _ => isUnit_one, ?_, sampleSeries 5⟩, cardCol (by decide), rfl, rfl, ?_⟩
  · intro i
    simp only [par, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat]
    exact dvd_mul_right _ _
  · rw [sampleDet]
    norm_num [q]

theorem droppedParameter :
    (∀ i, Prim (sample 1 i)) ∧ (∀ i : Col 2, IsUnit ((fun _ : Col 2 => (1 : R 5 2)) i)) ∧
    Series 5 2 (sample 1) (fun _ => 1) (fun i => ↑(par 1 i)) powers ∧
    (∃ i, ¬ (5 : R 5 2) ∣ (par 1 i : R 5 2)) ∧
    ¬ (5 : ℤ)^q 2 ∣ (mat 2 (sample 1)).det := by
  refine ⟨fun _ => isCoprime_one_right, fun _ => isUnit_one, sampleSeries 1, ?_, ?_⟩
  · refine ⟨idx.symm 1, ?_⟩
    simp only [par, idx.apply_symm_apply, one_mul, Fin.val_one, Nat.cast_one, Int.cast_one]
    intro hd
    have hn := pow_dvd_pow_of_dvd hd 6
    have h0 : (5 : R 5 2)^6 = 0 := by exact_mod_cast ZMod.natCast_self (5^6)
    rw [h0, one_pow, zero_dvd_iff] at hn
    change (1 : ZMod 15625) = 0 at hn
    exact (show (1 : ZMod 15625) ≠ 0 by decide) hn
  · norm_num [sampleDet, q]

theorem badScale :
    ¬ IsUnit (5 : R 5 2) ∧
    (5 : ℤ)^q 2 ∣ ((5^2 : ℤ) • mat 2 (sample 1)).det ∧
    ¬ (5 : ℤ)^q 2 ∣ (mat 2 (sample 1)).det := by
  refine ⟨fun h => droppedParameter.2.2.2.1.elim fun i hi => hi h.dvd,
    ?_, droppedParameter.2.2.2.2⟩
  rw [det_smul_of_tower, cardCol (by decide), sampleDet]
  norm_num [q, smul_eq_mul]

theorem repeatedDegree (t : Fin 4 → ℤ) :
    (Matrix.of fun i j : Fin 4 => t i ^ (![0,1,2,2] : Fin 4 → ℕ) j).det = 0 := by
  rw [← det_transpose]
  apply det_zero_of_row_eq (show (2 : Fin 4) ≠ 3 by decide)
  funext i
  rfl

theorem strictBoundary :
    |(((5 : ℤ)^q 2 : ℤ) : ℝ)| ≤ (5 : ℝ)^q 2 ∧
    (5 : ℤ)^q 2 ∣ (5 : ℤ)^q 2 ∧ (5 : ℤ)^q 2 ≠ 0 := by
  norm_num [q]

def tiny (i : Fin 2) : Point := ⟨5 * i.val, 1, 1⟩

theorem shortClass {I : Type} [Fintype I] (l : ℕ) (X : I → Point)
    (hs : Fintype.card I < Fintype.card (Col l)) : Common l X := by
  apply minorsToForm
  intro f
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp
    (show ¬Function.Injective f from fun hi => hs.not_ge (Fintype.card_le_of_injective f hi))
  apply det_zero_of_row_eq hij
  funext k
  simp [mat, he]

theorem legal :
    tiny 0 ≠ tiny 1 ∧ (∀ i, Prim (tiny i)) ∧
    (∀ i, Box 5 1 3 (tiny i)) ∧ Chart 5 2 tiny ∧
    bound 2 5 1 3 < (5 : ℝ)^q 2 ∧
    Fintype.card (Fin 2) < Fintype.card (Col 2) ∧ Common 2 tiny := by
  have hs : Fintype.card (Fin 2) < Fintype.card (Col 2) := by
    rw [cardCol (by decide), Fintype.card_fin]; decide
  refine ⟨by simp [tiny], fun _ => isCoprime_one_right, ?_, ?_, ?_, hs, shortClass 2 tiny hs⟩
  · intro i
    fin_cases i <;> norm_num [Box, tiny]
  · refine ⟨fun _ => 1, fun i => 5 * (i.val : R 5 2),
      Sum.elim (fun i => Polynomial.X ^ i.val) (fun _ => 1),
      fun _ => isUnit_one, fun _ => dvd_mul_right _ _, ?_⟩
    intro i j
    cases j with
    | inl j => simp [mon, tiny]
    | inr j => fin_cases j; simp [mon, tiny]
  · norm_num [bound, e, q, Nat.factorial]

def full (i : Col 2) : Point := ⟨par 17 i, 1, 1⟩

theorem fullLegal :
    2 ≤ (2 : ℕ) ∧ Nat.Prime 17 ∧ Function.Injective full ∧
    (∀ i, Prim (full i)) ∧ (∀ i, Box 51 1 3 (full i)) ∧
    Chart 17 2 full ∧ bound 2 51 1 3 < (17 : ℝ)^q 2 ∧
    (mat 2 full).det = 0 ∧ Common 2 full := by
  refine ⟨le_rfl, by decide, ?_, fun _ => isCoprime_one_right, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    apply idx.injective
    apply Fin.ext
    have he := congrArg Point.a h
    change 17 * ((idx i).val : ℤ) = 17 * (idx j).val at he
    omega
  · intro i
    have hi : ((idx i).val : ℝ) ≤ 3 := by exact_mod_cast (show (idx i).val ≤ 3 by omega)
    norm_num [Box, full, par, abs_mul]
    linarith
  · refine ⟨fun _ => 1, fun i => 17 * ((idx i).val : R 17 2),
      Sum.elim (fun i => Polynomial.X ^ i.val) (fun _ => 1),
      fun _ => isUnit_one, fun _ => dvd_mul_right _ _, ?_⟩
    intro i j
    cases j with
    | inl j => simp [mon, full, par]
    | inr j => fin_cases j; simp [mon, full, par]
  · norm_num [bound, e, q, Nat.factorial]
  · rw [← det_transpose]
    apply det_zero_of_row_eq (show (Sum.inl 0 : Col 2) ≠ Sum.inr 0 by decide)
    funext i
    simp [mat, mon, full]
  · refine ⟨![1,0,0], ![-1], Or.inl ?_, fun i => ?_⟩
    · intro h
      have h0 := congrFun h 0
      norm_num at h0
    · norm_num [Fin.sum_univ_succ, full]

end Controls
end
end R09
