import CubicTableCount
import CyclicCubicCount
noncomputable section
namespace CubicReduction
open NumberField Module CubicTables
open scoped nonZeroDivisors Classical ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

def Spans (x y : K) : Prop := IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
  ∀ z : K, IsIntegral ℤ z → ∃ a b c : ℤ, z = a + b*x + c*y

theorem exists_spans (hd : finrank ℚ K = 3) : ∃ x y : K, Spans x y := by
  let S := Submodule.span ℤ ({1} : Set (𝓞 K))
  let f := algebraMap (𝓞 K) K
  have hz (x : 𝓞 K) : S.mkQ x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
  have tf : IsTorsionFree ℤ ((𝓞 K) ⧸ S) := by
    apply isTorsionFree_iff_smul_eq_zero.mpr
    intro r q h
    by_cases hr : r = 0
    · exact .inl hr
    right
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    rw [← map_smul, hz] at h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    have ha' : (a : K) = r*f x := by
      simpa [zsmul_eq_mul] using congrArg f ha
    let z : ℚ := (a : ℚ) / r
    have he : (algebraMap ℚ K) z = f x := by
      simp only [z, map_div₀, map_intCast]
      rw [ha', mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hr)]
    have hi : IsIntegral ℤ z := isIntegral_algebraMap_iff.mp
      (show IsIntegral ℤ (algebraMap ℚ K z) by rw [he]; exact RingOfIntegers.isIntegral_coe _)
    obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    apply (hz _).mpr
    refine Submodule.mem_span_singleton.mpr ⟨b, ?_⟩
    apply IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K
    rw [← hb] at he
    simpa [zsmul_eq_mul,f] using he
  have h1 : finrank ℤ S = 1 := by
    have hl : LinearIndependent ℤ (fun _ : Unit => (1 : 𝓞 K)) :=
      LinearIndependent.of_subsingleton () one_ne_zero
    have he : Set.range (fun _ : Unit => (1 : 𝓞 K)) = {1} := Set.range_const
    unfold S
    rw [← he, finrank_span_eq_card hl]
    rfl
  have h2 : finrank ℤ ((𝓞 K) ⧸ S) = 2 := by
    have h := S.finrank_quotient_add_finrank
    rw [h1, RingOfIntegers.rank, hd] at h
    omega
  let B := finBasisOfFinrankEq ℤ _ h2
  obtain ⟨x,hx⟩ := S.mkQ_surjective (B 0)
  obtain ⟨y,hy⟩ := S.mkQ_surjective (B 1)
  refine ⟨f x, f y, RingOfIntegers.isIntegral_coe _, RingOfIntegers.isIntegral_coe _, ?_⟩
  intro z hi
  obtain ⟨u, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp hi
  let b := B.repr (S.mkQ u) 0
  let c := B.repr (S.mkQ u) 1
  have hu : u - b • x - c • y ∈ S := by
    apply (hz _).mp
    rw [map_sub, map_sub, map_smul, map_smul, hx, hy, sub_eq_zero, sub_eq_iff_eq_add, add_comm]
    simpa only [Fin.sum_univ_two] using (B.sum_repr (S.mkQ u)).symm
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hu
  refine ⟨a,b,c, ?_⟩
  have h := congrArg f ha
  simp only [zsmul_eq_mul, mul_one, map_intCast, map_sub, map_mul, f] at h
  unfold f
  linear_combination -h

theorem Spans.discr_eq {x y : K} (h : Spans x y) (hd : finrank ℚ K = 3) :
    Algebra.discr ℚ ![1, x, y] = (discr K : ℚ) := by
  let f := algebraMap (𝓞 K) K
  obtain ⟨u, hu⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp h.1
  obtain ⟨v, hv⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp h.2.1
  let w : Fin 3 → 𝓞 K := ![1, u, v]
  have span : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro z _
    obtain ⟨a, b, c, he⟩ := h.2.2 (f z) (IsIntegralClosure.isIntegral_iff.mpr ⟨z, rfl⟩)
    have hz : z = a • w 0 + b • w 1 + c • w 2 := by
      apply IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K
      change f z = f (a • (1 : 𝓞 K) + b • u + c • v)
      simp only [zsmul_eq_mul, mul_one, map_add, map_mul, map_intCast, f, hu, hv]
      exact he
    rw [hz]
    have mem (i : Fin 3) : w i ∈ Submodule.span ℤ (Set.range w) :=
      Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem 0))
      (Submodule.smul_mem _ _ (mem 1))) (Submodule.smul_mem _ _ (mem 2))
  have hc : Fintype.card (Fin 3) = finrank ℤ (𝓞 K) := by
    rw [Fintype.card_fin, RingOfIntegers.rank, hd]
  let B := Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank span hc) span
  have hb : ⇑(Basis.localizationLocalization ℚ ℤ⁰ K B) = ![1, x, y] := by
    funext i
    rw [Basis.localizationLocalization_apply]
    unfold B
    rw [Basis.mk_apply]
    fin_cases i
    · exact map_one f
    · exact hu
    · exact hv
  rw [← hb, Algebra.discr_localizationLocalization, NumberField.discr_eq_discr]
  simp

abbrev V := Fin 3 → ℂ
abbrev Emb (K : Type) [Field K] [NumberField K] := Fin 3 ≃ (K →ₐ[ℚ] ℂ)

def Q (x : V) : ℝ := ∑ i, ‖x i‖^2
def P (x y : V) : ℂ := ∑ i, x i * conj (y i)

theorem Qnn (x : V) : 0 ≤ Q x := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem QP (x : V) : (Q x : ℂ) = P x x := by
  simp only [Q, P, Complex.ofReal_sum, Complex.sq_norm, Complex.mul_conj]

theorem P_sym (x y : V) : P y x = conj (P x y) := by
  simp only [P, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

theorem Qlin (x y : V) (a b d : ℝ) (hd : P x y = d) :
    Q (fun i => a*x i + b*y i) = a^2*Q x + 2*a*b*d + b^2*Q y := by
  have hy : P y x = d := by rw [P_sym, hd, Complex.conj_ofReal]
  apply Complex.ofReal_injective
  push_cast
  rw [← hd]
  have he : P x y = P y x := hd.trans hy.symm
  simp only [show ∀ t : V, (↑(Q t) : ℂ) = P t t from QP, P, Fin.sum_univ_three,
    map_mul, map_add, Complex.conj_ofReal] at he ⊢
  linear_combination -(a : ℂ)*b*he

theorem Qconst (x : V) (h : ∑ i, x i = 0) (a : ℂ) :
    Q (fun i => x i + a) = Q x + 3*‖a‖^2 := by
  simp only [Q, Complex.sq_norm, Complex.normSq_add, Finset.sum_add_distrib,
    ← Complex.re_sum, ← Finset.sum_mul, ← Finset.mul_sum, h]
  simp

theorem Qproduct (x y : V) : Q (fun i => x i*y i) ≤ Q x * Q y := by
  unfold Q
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖y j‖) hi) (sq_nonneg _)

def wedge (x y : V) : ℂ :=
  x 0*y 1 + x 1*y 2 + x 2*y 0 - x 0*y 2 - x 1*y 0 - x 2*y 1

theorem gram (x y : V) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (d : ℝ) (hd : P x y = d) : ‖wedge x y‖^2 = 3*(Q x*Q y - d^2) := by
  have hyx : P y x = d := by rw [P_sym, hd, Complex.conj_ofReal]
  rw [Fin.sum_univ_three] at hx hy
  have hx' : x 2 = -x 0 - x 1 := by linear_combination hx
  have hy' : y 2 = -y 0 - y 1 := by linear_combination hy
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj]
  push_cast
  rw [QP, QP, sq (d : ℂ), ← hd]
  conv => rhs; arg 2; arg 2; arg 2; rw [hd, ← hyx]
  simp only [wedge, P, Fin.sum_univ_three, hx', hy', map_add, map_mul, map_sub, map_neg]
  ring

variable (e : Emb K)
def mean (x : K) : ℝ := (∑ i, e i x).re / 3
def proj (x : K) : V := fun i => e i x - mean e x
def len (x : K) := Q (proj e x)
def dot (x y : K) := (P (proj e x) (proj e y)).re

private theorem conj_perm : ∃ f : Equiv.Perm (Fin 3), ∀ i x, e (f i) x = conj (e i x) := by
  let g := AlgEquiv.arrowCongr (AlgEquiv.refl : K ≃ₐ[ℚ] K)
    (Complex.conjAe.restrictScalars ℚ)
  refine ⟨(e.trans g).trans e.symm, ?_⟩
  intro i x
  change e (e.symm (g (e i))) x = _
  rw [e.apply_symm_apply]
  rfl

theorem mean_eq (x : K) : (mean e x : ℂ) * 3 = ∑ i, e i x := by
  obtain ⟨f,hf⟩ := conj_perm e
  have h : conj (∑ i, e i x) = ∑ i, e i x := by
    simp only [map_sum, ← hf]
    exact Equiv.sum_comp f (fun i => e i x)
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp h
  rw [mean, hr, Complex.ofReal_re]
  push_cast
  ring

theorem centered (x : K) : ∑ i, proj e x i = 0 := by
  simp [proj, Finset.sum_sub_distrib, ← mean_eq e, mul_comm]

theorem dot_eq (x y : K) : P (proj e x) (proj e y) = (dot e x y : ℂ) := by
  obtain ⟨f,hf⟩ := conj_perm e
  have h : conj (P (proj e x) (proj e y)) = P (proj e x) (proj e y) := by
    unfold P
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp f (fun i => proj e x i * conj (proj e y i)))
    apply Finset.sum_congr rfl
    intro i _
    simp only [proj, hf, map_mul, map_sub, Complex.conj_ofReal, starRingEnd_self_apply]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp h
  rw [dot, hr, Complex.ofReal_re]

theorem disc (hd : finrank ℚ K = 3) {x y : K} (h : Spans x y) :
    ((discr K).natAbs : ℝ) = 3*(len e x*len e y - dot e x y ^ 2) := by
  have ha := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ ![1,x,y] e
  rw [h.discr_eq hd, map_intCast, Matrix.det_fin_three] at ha
  have hb (j i : Fin 3) : Algebra.embeddingsMatrixReindex ℚ ℂ ![1,x,y] e j i =
      e i (![1,x,y] j) := rfl
  have hy : (![1,x,y] : Fin 3 → K) 2 = y := rfl
  simp only [hb, hy, Matrix.cons_val_zero, Matrix.cons_val_one, map_one] at ha
  have hw : (discr K : ℂ) = wedge (proj e x) (proj e y) ^ 2 := by
    rw [ha]
    unfold wedge proj
    ring
  unfold len
  rw [← gram _ _ (centered e x) (centered e y) _ (dot_eq e x y), ← norm_pow, ← hw,
    Complex.norm_intCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem mean_shift (x y : K) (b c : ℤ) :
    mean e (x + b + c*y) = mean e x + b + c * mean e y := by
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show (3 : ℂ) ≠ 0 by norm_num)
  push_cast
  rw [mean_eq, add_mul, add_mul, mul_assoc (c : ℂ), mean_eq, mean_eq]
  simp only [Fin.sum_univ_three, map_add, map_mul, map_intCast]
  ring

theorem proj_shift (x y : K) (b c : ℤ) :
    proj e (x + b + c*y) = fun i => proj e x i + c*proj e y i := by
  funext i
  simp only [proj, mean_shift, map_add, map_mul, map_intCast]
  push_cast
  ring

theorem proj_int (x : K) (n : ℤ) : proj e (x + n) = proj e x := by
  simpa using proj_shift e x x n 0

theorem shear_len (x y : K) (n : ℤ) :
    len e (y + n*x) = len e y + 2*n*dot e x y + (n : ℝ)^2 * len e x := by
  have h : proj e (y + n*x) = fun i => (n : ℂ)*proj e x i + proj e y i := by
    simpa [add_comm] using proj_shift e y x 0 n
  unfold len
  rw [h]
  simpa [add_comm,add_assoc,add_left_comm] using Qlin _ _ n 1 _ (dot_eq e x y)

theorem energy (x : K) : Q (fun i => e i x) = len e x + 3*(mean e x)^2 := by
  have h := Qconst _ (centered e x) (mean e x)
  simpa [proj, len, sq_abs] using h

private theorem norm_int (x : K) (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    1 ≤ ∏ i, ‖e i x‖ := by
  have he : algebraMap ℚ ℂ (Algebra.norm ℚ x) = ∏ i, e i x := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
    exact (e.prod_comp fun σ => σ x).symm
  have h : IsIntegral ℤ (Algebra.norm ℚ x) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [he]
    exact IsIntegral.prod _ fun i _ => hi.map (e i)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  have hn : z ≠ 0 := fun h => (Algebra.norm_ne_zero_iff.mpr hx)
    (by rw [← hz, h, map_zero])
  have hz' : (z : ℂ) = ∏ i, e i x := by rw [← he, ← hz]; simp
  rw [← norm_prod, ← hz', Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

private theorem lower_three (a b c : ℝ) (hc : 0 ≤ c)
    (h : 1 ≤ a*b*c) : 2 ≤ a^2+b^2+c^2 := by
  have hh : 0 ≤ (c-1)^2*(c+2) := by positivity
  by_contra! hlt
  have h1 : a*b*2 ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 := mul_le_mul_of_nonneg_right h1 hc
  have h3 := mul_le_mul_of_nonneg_right hlt.le hc
  nlinarith

theorem lower_len (x : K) (hi : IsIntegral ℤ x) (hn : ∀ n : ℤ, x ≠ n) :
    1 ≤ len e x := by
  let n := round (mean e x)
  have hz : IsIntegral ℤ (n : K) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K n))
  have hp := norm_int e _ (hi.sub hz) (sub_ne_zero.mpr (hn n))
  rw [Fin.prod_univ_three] at hp
  have h3 := lower_three _ _ _ (norm_nonneg _) hp
  have he := energy e (x-n)
  rw [Q, Fin.sum_univ_three] at he
  have hs : mean e (x-n) = mean e x - n := by
    simpa [sub_eq_add_neg] using mean_shift e x x (-n) 0
  have hs' : len e (x-n) = len e x := by
    unfold len
    rw [sub_eq_add_neg, ← Int.cast_neg, proj_int]
  rw [hs', hs] at he
  have hq : |mean e x - n| ≤ 1/2 := abs_sub_round _
  nlinarith [sq_abs (mean e x-n), abs_nonneg (mean e x-n)]

omit [NumberField K] in
private theorem cast_int (a : ℤ) : IsIntegral ℤ (a : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K a))

omit [NumberField K] in
theorem Spans.swap {x y : K} (h : Spans x y) : Spans y x := by
  refine ⟨h.2.1,h.1,fun z hz => ?_⟩
  obtain ⟨a,b,c,he⟩ := h.2.2 z hz
  exact ⟨a,c,b,by rw [he]; ring⟩

omit [NumberField K] in
theorem Spans.shift {x y : K} (h : Spans x y) (a : ℤ) : Spans (x+a) y := by
  refine ⟨h.1.add (cast_int _),h.2.1,fun z hz => ?_⟩
  obtain ⟨i,b,c,he⟩ := h.2.2 z hz
  refine ⟨i-b*a,b,c,?_⟩
  rw [he]
  push_cast
  ring

omit [NumberField K] in
theorem Spans.shear {x y : K} (h : Spans x y) (n : ℤ) : Spans x (y+n*x) := by
  refine ⟨h.1,h.2.1.add ((cast_int _).mul h.1),fun z hz => ?_⟩
  obtain ⟨i,b,c,he⟩ := h.2.2 z hz
  refine ⟨i,b-c*n,c,?_⟩
  rw [he]
  push_cast
  ring

theorem det_pos (hd : finrank ℚ K = 3) {x y : K} (h : Spans x y) :
    0 < len e x*len e y - dot e x y ^ 2 := by
  have ho : (0 : ℝ) < (discr K).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  linarith [disc e hd h]

theorem len_pos (hd : finrank ℚ K = 3) {x y : K} (h : Spans x y) : 0 < len e x := by
  by_contra! hf
  have hh : 0 ≤ len e y := Qnn _
  nlinarith [det_pos e hd h, sq_nonneg (dot e x y)]

include e in
theorem nonrational (hd : finrank ℚ K = 3) {x y : K} (h : Spans x y) :
    ∀ q : ℚ, x ≠ (q : K) := by
  intro q he
  have hp : proj e x = 0 := by
    funext i
    simp [proj, mean, he]
  have hh := len_pos e hd h
  simp [len, hp, Q] at hh

theorem minimum (P : K → Prop) (hi : ∀ x, P x → IsIntegral ℤ x)
    (hsh : ∀ x, P x → ∀ n : ℤ, P (x+n)) (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ z, P z → len e x ≤ len e z := by
  obtain ⟨x,hx⟩ := hex
  let B := Real.sqrt (len e x + 1)
  let S := (Embeddings.finite_of_norm_le K ℂ B).toFinset.filter P
  have exists_rep (z : K) (hz : P z) (hl : len e z ≤ len e x) :
      ∃ w ∈ S, len e w = len e z := by
    let n := -round (mean e z)
    let w := z + (n : K)
    have hw := hsh z hz n
    have he : len e w = len e z := by rw [len, show w = _ from rfl, proj_int]; rfl
    have hm : mean e w = mean e z - round (mean e z) := by
      simpa [w, n, sub_eq_add_neg] using mean_shift e z z n 0
    have hb := abs_sub_round (mean e z)
    have hq : Q (fun i => e i w) ≤ len e x + 1 := by
      rw [energy, he, hm]
      nlinarith [sq_abs (mean e z - round (mean e z)), abs_nonneg (mean e z - round (mean e z))]
    refine ⟨w, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hi w hw,?_⟩,hw⟩, he⟩
    intro σ
    obtain ⟨i,hf⟩ := e.surjective σ.toRatAlgHom
    apply Real.le_sqrt_of_sq_le
    change ‖σ.toRatAlgHom w‖^2 ≤ _
    rw [← hf]
    exact (Finset.single_le_sum (f := fun j => ‖e j w‖^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hq
  obtain ⟨w,hw,he⟩ := exists_rep x hx le_rfl
  obtain ⟨v,hv,hm⟩ := S.exists_min_image (len e) ⟨w,hw⟩
  refine ⟨v,(Finset.mem_filter.mp hv).2,fun z hz => ?_⟩
  rcases le_total (len e z) (len e x) with h|h
  · obtain ⟨u,hu,hu'⟩ := exists_rep z hz h
    exact (hm u hu).trans hu'.le
  · exact ((hm w hw).trans he.le).trans h

theorem reduced_pair (hd : finrank ℚ K = 3) :
    ∃ x y : K, Spans x y ∧ 1 ≤ len e x ∧ len e x ≤ len e y ∧
      |2*dot e x y| ≤ len e x := by
  obtain ⟨x,hx,hmin⟩ := minimum e (fun x => ∃ y, Spans x y)
    (fun _ h => h.choose_spec.1) (fun _ h n => ⟨_,h.choose_spec.shift n⟩) (exists_spans hd)
  obtain ⟨y,hy,hmin'⟩ := minimum e (fun y => Spans x y)
    (fun _ h => h.2.1) (fun _ h n => (h.swap.shift n).swap) hx
  refine ⟨x,y,hy,lower_len e _ hy.1 (fun n => ?_),hmin y ⟨x,hy.swap⟩,?_⟩
  · simpa using nonrational e hd hy (n : ℚ)
  · have h1 := hmin' _ (hy.shear 1)
    have h2 := hmin' _ (hy.shear (-1))
    rw [shear_len] at h1 h2
    norm_num at h1 h2
    rw [abs_le]
    constructor <;> linarith

def Balanced (x y : K) : Prop :=
  0 < len e x ∧ 0 < len e y ∧ 4*(dot e x y)^2 ≤ len e x*len e y

theorem component {x y : K} (h : Balanced e x y) (a b : ℝ) (t : ℂ) (v : V)
    (he : ∀ i, v i = a*proj e x i + b*proj e y i + t) :
    3*a^2*len e x ≤ 4*Q v ∧ 3*b^2*len e y ≤ 4*Q v := by
  obtain ⟨hx,hy,hb⟩ := h
  have hs : ∑ i, ((a : ℂ)*proj e x i + b*proj e y i) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, centered, centered]
    ring
  have hq : Q v = a^2*len e x + 2*a*b*dot e x y + b^2*len e y + 3*‖t‖^2 := by
    rw [funext he, Qconst _ hs t, Qlin _ _ a b _ (dot_eq e x y)]
    rfl
  have hh : a^2*len e x + 2*a*b*dot e x y + b^2*len e y ≤ Q v := by
    nlinarith [sq_nonneg ‖t‖]
  constructor
  · apply le_of_mul_le_mul_right _ hy
    nlinarith only [mul_le_mul_of_nonneg_right hh hy.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg a), sq_nonneg (2*a*dot e x y + 2*b*len e y)]
  · apply le_of_mul_le_mul_right _ hx
    nlinarith only [mul_le_mul_of_nonneg_right hh hx.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg b), sq_nonneg (2*b*dot e x y + 2*a*len e x)]

theorem independent {x y : K} (h : Balanced e x y) {a b c : ℤ}
    (he : (a : K) + b*x + c*y = 0) : b = 0 ∧ c = 0 := by
  have hh := component e h b c (a+b*mean e x+c*mean e y) (fun _ => 0) (by
    intro i
    have hh := congrArg (e i) he
    simp only [map_zero, map_intCast, map_add, map_mul] at hh
    simp only [proj]
    push_cast
    -- The constant uses real means embedded into the closure.
    linear_combination -hh)
  simp only [Q, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero] at hh
  have hz (n : ℤ) (t : ℝ) (ht : 0 < t) (h : 3*(n : ℝ)^2*t ≤ 0) : n = 0 := by
    by_contra hn
    have h' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    exact (not_lt_of_ge h) (by positivity)
  exact ⟨hz b _ h.1 hh.1, hz c _ h.2.1 hh.2⟩

theorem cross_bounds {x y : K} (h : Balanced e x y) (l : ℤ) (hl : x*y = l) :
    3*(mean e x)^2 ≤ 4*len e x ∧ 3*(mean e y)^2 ≤ 4*len e y := by
  have hp := component e h (-(mean e y)) (-(mean e x)) ((l : ℂ)-mean e x*mean e y)
    (fun i => proj e x i * proj e y i) (by
      intro i
      have he := congrArg (e i) hl
      rw [map_mul, map_intCast] at he
      simp only [proj, Complex.ofReal_neg]
      linear_combination he)
  simp only [neg_sq] at hp
  have hh : Q (fun i => proj e x i*proj e y i) ≤ len e x * len e y := Qproduct _ _
  constructor
  · apply le_of_mul_le_mul_right _ h.2.1
    linarith [hp.2]
  · apply le_of_mul_le_mul_right _ h.1
    nlinarith [hp.1]

theorem square_bounds {x y : K} (h : Balanced e x y) (A B C : ℤ)
    (he : x^2 = (A : K)+B*x+C*y) :
    3*((B : ℝ)-2*mean e x)^2*len e x ≤ 4*len e x^2 ∧
    3*(C : ℝ)^2*len e y ≤ 4*len e x^2 := by
  have hp := component e h ((B : ℝ)-2*mean e x) C
    ((A : ℂ)+B*mean e x+C*mean e y-(mean e x : ℂ)^2)
    (fun i => proj e x i * proj e x i) (by
      intro i
      have hh := congrArg (e i) he
      simp only [map_pow, map_add, map_mul, map_intCast] at hh
      unfold proj
      push_cast
      linear_combination hh)
  have hh : Q (fun i => proj e x i*proj e x i) ≤ len e x * len e x := Qproduct _ _
  constructor <;> nlinarith [hp.1,hp.2]

theorem Balanced.swap {x y : K} (h : Balanced e x y) : Balanced e y x := by
  refine ⟨h.2.1,h.1,?_⟩
  have he : dot e y x = dot e x y := by
    unfold dot
    rw [P_sym]
    simp
  rw [he,mul_comm (len e y)]
  exact h.2.2

private theorem bound_self (b m r : ℝ) (hr : 0 < r) (hm : 3*m^2 ≤ 4*r)
    (hb : 3*(b-2*m)^2*r ≤ 4*r^2) : b^2 ≤ 12*r := by
  have hh : 3*(b-2*m)^2 ≤ 4*r := le_of_mul_le_mul_right (by nlinarith only [hb]) hr
  nlinarith [sq_nonneg (b-3*m)]

theorem normalized (hd : finrank ℚ K = 3) {x y : K} (h : Spans x y)
    (hb : Balanced e x y) (A a b l : ℤ)
    (hs : x^2 = (A : K) + b*x - a*y) (hp : x*y = l) :
    ∃ c d : ℤ, a ≠ 0 ∧ d ≠ 0 ∧
      x^2 = -(a : K)*c + b*x - a*y ∧ x*y = -(a : K)*d ∧
      3*(a : ℝ)^2*len e y ≤ 4*len e x^2 ∧ (b : ℝ)^2 ≤ 12*len e x ∧
      (c : ℝ)^2 ≤ 12*len e y ∧ 3*(d : ℝ)^2*len e x ≤ 4*len e y^2 := by
  obtain ⟨i,d,j,hy⟩ := h.2.2 (y^2) (h.2.1.pow 2)
  have he : ((b*l-a*i : ℤ) : K) + ((-l-a*d : ℤ) : K)*x + ((A-a*j : ℤ) : K)*y = 0 := by
    push_cast
    linear_combination -y*hs + (x-b)*hp + (a : K)*hy
  obtain ⟨hl,hA⟩ := independent e hb he
  have hxy : x*y = -(a : K)*d := by
    rw [hp]
    exact_mod_cast (show l = -a*d by linarith)
  have hx0 : x ≠ 0 := by simpa using nonrational e hd h 0
  have hy0 : y ≠ 0 := by simpa using nonrational e hd h.swap 0
  have had : -(a : K)*d ≠ 0 := hxy ▸ mul_ne_zero hx0 hy0
  have hq := square_bounds e hb A b (-a) (by rw [Int.cast_neg, hs]; ring)
  have hr := square_bounds e (Balanced.swap e hb) i j d (by rw [hy]; ring)
  obtain ⟨hm,hn⟩ := cross_bounds e hb l hp
  refine ⟨-j,d,fun ha => had (by rw [ha]; simp),fun hd' => had (by rw [hd']; simp),
    ?_,hxy,?_,bound_self _ _ _ hb.1 hm hq.1,?_,hr.2⟩
  · rw [hs, show A = a*j by linarith]
    push_cast
    ring
  · simpa using hq.2
  · simpa using bound_self _ _ _ hb.2.1 hn hr.1

omit [NumberField K] in
private theorem shear_table {x y : K} (h : Spans x y) :
    ∃ a b : ℤ, ∀ n : ℤ, ∃ (u v : K) (D L : ℤ),
      Spans u v ∧ u^2 = (D : K) + ((b+3*a*n : ℤ) : K)*u - a*v ∧ u*v = L ∧
      (∃ f : ℤ, u = x + f) ∧ (∃ g : ℤ, v = y+n*x+g) := by
  obtain ⟨A,B,C,hs⟩ := h.2.2 (x^2) (h.1.pow 2)
  obtain ⟨l,g,f,hp⟩ := h.2.2 (x*y) (h.1.mul h.2.1)
  refine ⟨-C, B-2*f, fun n => ?_⟩
  let F := f+n*C
  let G := g+n*B-n*F
  let u := x + ((-F : ℤ) : K)
  let v := y + (n : K)*x + ((-G : ℤ) : K)
  have hu : Spans u v := (((h.shear n).shift (-F)).swap.shift (-G)).swap
  refine ⟨u,v,A+(B-n*C)*F+C*G-F^2,l+n*A+F*G,hu,?_,?_,⟨-F,rfl⟩,⟨-G,rfl⟩⟩
  · unfold u v G F
    push_cast
    linear_combination hs
  · unfold u v G F
    push_cast
    linear_combination hp + (n : K)*hs

theorem tables (hd : finrank ℚ K = 3) {x y : K} (h : Spans x y) :
    ∃ a b : ℤ, ∀ n : ℤ, Balanced e x (y+n*x) →
      ∃ (c d : ℤ) (u v : K), a ≠ 0 ∧ d ≠ 0 ∧ (∀ q : ℚ, u ≠ q) ∧
        u^2 = -(a : K)*c + ((b+3*a*n : ℤ) : K)*u - a*v ∧ u*v = -(a : K)*d ∧
        3*(a : ℝ)^2*len e (y+n*x) ≤ 4*len e x^2 ∧
        ((b+3*a*n : ℤ) : ℝ)^2 ≤ 12*len e x ∧ (c : ℝ)^2 ≤ 12*len e (y+n*x) ∧
        3*(d : ℝ)^2*len e x ≤ 4*len e (y+n*x)^2 := by
  obtain ⟨a,b,h'⟩ := shear_table h
  refine ⟨a,b,fun n hn => ?_⟩
  obtain ⟨u,v,D,L,hu,hs,hp,⟨f,hf⟩,⟨g,hg⟩⟩ := h' n
  have hbal : Balanced e u v := by
    rw [hf,hg]
    simpa only [Balanced,len,dot,proj_int] using hn
  obtain ⟨c,d,ha,hd',he,hxy,h1,h2,h3,h4⟩ := normalized e hd hu hbal D a _ L hs hp
  refine ⟨c,d,u,v,ha,hd',nonrational e hd hu,he,hxy,?_⟩
  simpa only [hf,hg,len,proj_int] using And.intro h1 (And.intro h2 (And.intro h3 h4))

private theorem price {R T A C : ℝ} (hr : 0 < R) (ht : 0 < T)
    (ha : R^2 ≤ A) (ha' : A ≤ 4*R^2) (hc : T^2 ≤ C) (hc' : 3*C ≤ 16*T^2)
    (a b c d : ℝ) (h1 : 3*a^2*C ≤ 4*A^2) (h2 : b^2 ≤ 12*A) (h3 : c^2 ≤ 12*C)
    (h4 : 3*d^2*A ≤ 4*C^2) :
    |a| ≤ 5*R^2/T ∧ |b| ≤ 7*R ∧ |c| ≤ 8*T ∧ |d| ≤ 7*T^2/R := by
  have ha0 : 0 ≤ A := (sq_nonneg R).trans ha
  have hc0 : 0 ≤ C := (sq_nonneg T).trans hc
  refine ⟨?_,?_,?_,?_⟩
  · rw [le_div_iff₀ ht]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    nlinarith only [h1, mul_le_mul_of_nonneg_left hc (sq_nonneg a),
      pow_le_pow_left₀ ha0 ha' 2, sq_nonneg (R^2)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [h2,ha',sq_nonneg R]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [h3,hc']
  · rw [le_div_iff₀ hr]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    nlinarith only [h4, mul_le_mul_of_nonneg_left ha (sq_nonneg d),
      pow_le_pow_left₀ (by positivity) hc' 2, sq_nonneg (T^2)]

private theorem dyadic {A B : ℝ} (ha : 1 ≤ A) (hb : A ≤ B) :
    ∃ i k : ℕ, let R := (2 : ℝ)^i
               let T := R*2^k
               R^2 ≤ A ∧ A ≤ 4*R^2 ∧ T^2 ≤ B ∧ B ≤ 4*T^2 ∧ mass i k = R^2*T^2 := by
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ha (by norm_num : (1 : ℝ) < 4)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (ha.trans hb) (by norm_num : (1 : ℝ) < 4)
  have hij : i ≤ j := by
    by_contra! h
    exact hj'.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h).trans (hi.trans hb))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  refine ⟨i,k,?_⟩
  have hpow (n : ℕ) : (4 : ℝ)^n = (2^n : ℝ)^2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, pow_right_comm]
  rw [pow_succ] at hi' hj'
  rw [hpow] at hi hi'
  rw [hpow, pow_add] at hj hj'
  refine ⟨hi,by linarith,hj,by linarith,?_⟩
  rw [mass, show (16 : ℝ) = 2^4 by norm_num, pow_right_comm (2 : ℝ) 4 i, hpow]
  ring

private theorem shear_window {A B D R L : ℝ} (ha : 1 ≤ A) (hb : A ≤ B)
    (hd : |2*D| ≤ A) (hr : A ≤ 4*R^2) (ht : (R*L)^2 ≤ B) :
    ∃ z H : ℝ, |z| ≤ H ∧ L/4 ≤ H ∧ 3*A*B ≤ 4*(A*B-D^2) ∧
      ∀ n : ℤ, |z+n| ≤ H →
        let C := B + 2*n*D + (n : ℝ)^2*A
        B ≤ C ∧ 3*C ≤ 4*B ∧ 3*A*C ≤ 4*(A*B-D^2) := by
  have ha0 : 0 < A := by linarith
  have hdd : 4*D^2 ≤ A^2 := by nlinarith [sq_abs (2*D),abs_nonneg (2*D)]
  have hAB : A^2 ≤ A*B := by nlinarith
  let H := Real.sqrt ((A*B-D^2)/3)/A
  have hG : 0 ≤ (A*B-D^2)/3 := by nlinarith
  have hG' := Real.sq_sqrt hG
  refine ⟨D/A,H,?_,?_,by linarith,?_⟩
  · rw [abs_div, abs_of_pos ha0]
    apply div_le_div_of_nonneg_right _ ha0.le
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  · unfold H
    rw [le_div_iff₀ ha0]
    apply Real.le_sqrt_of_sq_le
    have hq : A*L^2 ≤ 4*B := by
      nlinarith only [ht, mul_le_mul_of_nonneg_right hr (sq_nonneg L)]
    nlinarith only [hdd,hAB,mul_le_mul_of_nonneg_left hq ha0.le]
  · intro n hn
    have hn' : |D+n*A| ≤ Real.sqrt ((A*B-D^2)/3) := by
      rw [show D+n*A = (D/A+n)*A by field_simp, abs_mul, abs_of_pos ha0]
      exact (le_div_iff₀ ha0).mp hn
    have hq : (D + n*A)^2 ≤ (A*B-D^2)/3 := by
      simpa only [sq_abs, hG'] using pow_le_pow_left₀ (abs_nonneg _) hn' 2
    have hmin : B ≤ B+2*n*D+(n : ℝ)^2*A := by
      have hpos : |(n : ℝ)| ≤ (n : ℝ)^2 := by
        have hi : |n| ≤ n^2 := by
          rw [← sq_abs]
          by_cases hz : |n| = 0
          · rw [hz]; decide
          have h1 : 1 ≤ |n| := by have := abs_nonneg n; omega
          nlinarith
        exact_mod_cast hi
      have hh := mul_le_mul hpos hd (abs_nonneg _) (sq_nonneg _)
      rw [← abs_mul] at hh
      nlinarith [neg_le_abs ((n : ℝ)*(2*D))]
    have hb' : 3*A*(B+2*n*D+(n : ℝ)^2*A) ≤ 4*(A*B-D^2) := by
      nlinarith only [hq]
    refine ⟨hmin,?_,hb'⟩
    apply le_of_mul_le_mul_left _ ha0
    nlinarith only [hb',sq_nonneg D]

open ClassGroupsAndFields.CountingFields

theorem reduced (F : Subfields) (hd : finrank ℚ F.1 = 3) : Reduced F := by
  let j := F.1.val
  let e : Emb F.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, hd])
  obtain ⟨x,y,h,ha,hb,hc⟩ := reduced_pair e hd
  obtain ⟨i,k,hr,hr',ht,ht',hm⟩ := dyadic ha hb
  obtain ⟨z,H,hz,hh,harea,hw⟩ := shear_window ha hb hc hr' ht
  have hd' := disc e hd h
  have hmass : mass i k ≤ 4*((discr F.1).natAbs : ℝ)/9 := by
    rw [hm]
    have hh' := mul_le_mul hr ht (sq_nonneg _) (Qnn _)
    linarith
  obtain ⟨a,b,tab⟩ := tables e hd h
  let R := (2 : ℝ)^i
  let T := R*2^k
  have hh' (n : ℤ) (hn : |z+n| ≤ H) :
      a ≠ 0 ∧ |(a : ℝ)| ≤ 5*R^2/T ∧
        ∃ (c d : ℤ) (u v : Ω), |((b+3*a*n : ℤ) : ℝ)| ≤ 7*R ∧ |(c : ℝ)| ≤ 8*T ∧
        d ≠ 0 ∧ |(d : ℝ)| ≤ 7*T^2/R ∧ u ∈ F.1 ∧ u ∉ (⊥ : IntermediateField ℚ Ω) ∧
        u^2 = -(a : Ω)*c + ((b+3*a*n : ℤ) : Ω)*u - a*v ∧ u*v = -(a : Ω)*d := by
    obtain ⟨h1,h2,h3⟩ := hw n hn
    rw [← shear_len] at h1 h2 h3
    have harea' := disc e hd (h.shear n)
    have hbal : Balanced e x (y+n*x) := by
      refine ⟨len_pos e hd h, len_pos e hd (h.shear n).swap, ?_⟩
      linarith only [hd',harea',h3]
    obtain ⟨c,d,u,v,han,hdn,hu,hs,hp,ha1,hb1,hc1,hd1⟩ := tab n hbal
    obtain ⟨hap,hbp,hcp,hdp⟩ := price (R := R) (T := T) (by unfold R; positivity)
      (by unfold T R; positivity) hr hr' (ht.trans h1) (by linarith only [h2,ht'])
      a (↑(b+3*a*n : ℤ)) c d ha1 hb1 hc1 hd1
    refine ⟨han,hap,c,d,j u,j v,hbp,hcp,hdn,hdp,u.property,?_,?_,?_⟩
    · intro hbot
      obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hbot
      have he : algebraMap ℚ F.1 q = u := j.injective ((j.commutes q).trans hq)
      exact hu q (by simpa using he.symm)
    · simpa only [map_pow,map_neg,map_intCast,map_mul,map_add,map_sub] using congrArg j hs
    · simpa only [map_neg,map_intCast,map_mul] using congrArg j hp
  obtain ⟨han,hap,_⟩ := hh' 0 (by simpa using hz)
  exact ⟨i,k,z,H,a,b,hmass,hz,hh,han,hap,fun n hn => (hh' n hn).2.2⟩

theorem all_cubics (X : ℝ) (hX : 1 ≤ X) :
    ((Frozen.cubic X).ncard : ℝ) ≤ 2^19*X :=
  linear_of_reduced X hX fun F h => reduced F h.1

theorem field_estimates : Frozen.FieldEstimates := by
  intro X hX
  exact ⟨CubicFields.finite_cubic X, all_cubics X hX, CubicFields.indexed_two X hX,
    EmbeddingIndex.cubic_tail X⟩

end CubicReduction
