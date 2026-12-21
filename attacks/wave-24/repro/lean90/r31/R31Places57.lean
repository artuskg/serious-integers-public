import R31Relations57

set_option maxHeartbeats 800000
set_option maxRecDepth 5000
noncomputable section
namespace R31Places57
open NumberField Polynomial R31Effective R31Expand56 R31Producer57 R31Relations57
open Row31 Row31.Machine
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : FieldCode}
  {l : List Fr} {z : ℂ}

/- The finite places here have Mathlib's absolute-norm normalization. -/
abbrev Label (K : Type) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K
def value (w : Label K) : AbsoluteValue K ℝ := Sum.elim Subtype.val Subtype.val w

theorem finite_le (w : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K w.maximalIdeal (⟨x,hx⟩ : 𝓞 K)

theorem all_finite (x : K) (h : ∀ w : FinitePlace K, w x = 1) : IsIntegral ℤ x := by
  have hv (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      IsDedekindDomain.HeightOneSpectrum.valuation K v x ≤ 1 := by
    have he := (h (FinitePlace.mk v)).le
    rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',← NNReal.coe_one,NNReal.coe_le_coe] at he
    apply (WithZeroMulInt.toNNReal_le_one_iff _).mp he
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨a,ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hv
  rw [← ha]
  exact a.property

def wordsGroup (g : Fin r → Kˣ) : Subgroup Kˣ where
  carrier := Set.range (word g)
  mul_mem' := by
    rintro _ _ ⟨e,rfl⟩ ⟨f,rfl⟩
    exact ⟨e+f,by simp only [word,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]⟩
  one_mem' := ⟨0,by simp [word]⟩
  inv_mem' := by
    rintro _ ⟨e,rfl⟩
    exact ⟨-e,by simp only [word,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]⟩

def places (K : Type) [Field K] [NumberField K] (N : ℕ) : Finset (Label K) :=
  Finset.univ.disjSum (if h : 0 < N then
    (FinitePlace.hasFiniteMulSupport (K := K) (Nat.cast_ne_zero.mpr h.ne')).toFinset else ∅)

theorem finite_mem (N : ℕ) (hN : 0 < N) (w : FinitePlace K) :
    Sum.inr w ∈ places K N ↔ w (N : K) ≠ 1 := by
  rw [places,Finset.inr_mem_disjSum,dite_eq_left hN]
  exact Set.Finite.mem_toFinset (s := Function.mulSupport (fun t : FinitePlace K => t (N : K)))
    (FinitePlace.hasFiniteMulSupport (K := K) (Nat.cast_ne_zero.mpr hN.ne'))

theorem outside (w : FinitePlace K) (y : Kˣ) {N : ℕ}
    (hw : w (N : K) = 1)
    (ha : IsIntegral ℤ ((N : K) * (y : K))) (hb : IsIntegral ℤ ((N : K) * (y : K)⁻¹)) :
    w (y : K) = 1 := by
  have h := finite_le w ha
  have h' := finite_le w hb
  rw [map_mul,hw,one_mul] at h
  rw [map_mul,hw,one_mul,map_inv₀] at h'
  exact h.antisymm ((inv_le_one₀ (FinitePlace.pos_iff.mpr y.ne_zero)).mp h')

theorem detect (g : Fin r → Kˣ) (hf : FreeWords g) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i, IsIntegral ℤ ((N : K) * (g i : K)))
    (hb : ∀ i, IsIntegral ℤ ((N : K) * (g i : K)⁻¹)) :
    Detect value (places K N) (wordsGroup g) := by
  rintro _ ⟨e,rfl⟩ hw
  have hi : IsIntegral ℤ (word g e : K) := by
    apply all_finite
    intro w
    by_cases hm : Sum.inr w ∈ places K N
    · exact hw _ hm
    have he := not_not.mp (mt (finite_mem N hN w).mpr hm)
    change w (Units.coeHom K (∏ i, g i ^ e i)) = 1
    rw [map_prod,map_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [Units.coeHom_apply,Units.val_zpow_eq_zpow_val,map_zpow₀,
      outside w _ he (ha i) (hb i),one_zpow]
  have hh (σ : K →+* ℂ) : ‖σ (word g e : K)‖ ≤ 1 :=
    (hw (Sum.inl (InfinitePlace.mk σ)) (by simp [places])).le
  obtain ⟨q,hq,he⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ (word g e).ne_zero hi hh
  have ht := no_torsion g hf (fun _ : Fin 1 => e) (fun _ => 1)
  have eq : word (fun _ : Fin 1 => word g e) (fun _ => 1) = word g e := by
    rw [word,Fin.prod_univ_one,zpow_one]
  rw [eq,pow_one] at ht
  exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨q,hq,Units.ext (by rw [Units.val_pow_eq_pow_val,he]; rfl)⟩)

def factor (c : FieldCode) (p : Fr) := den c (invF c p) * den c p
def separator (c : FieldCode) (l : List Fr) := l.foldr (fun p a => factor c p * a) 1

theorem separator_prog : Prog separator := by
  have : Prog den := cap_prog.1
  have : Prog invF := arithmetic_prog.2.2.2.2.1
  have : Prog factor := by unfold factor; code_proof
  have hs : Prog separator := by unfold separator; code_proof
  exact hs

theorem separator_prod (c : FieldCode) (l : List Fr) :
    separator c l = ∏ i : Fin l.length, factor c (l.get i) := by
  rw [← List.prod_ofFn,← Function.comp_def (f := factor c) (g := l.get),
    ← List.map_ofFn,List.ofFn_get]
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (factor c a * ·) ih

omit [NumberField K] in
theorem clear_dvd {m n : ℕ} (h : m ∣ n) (x : K) (hx : IsIntegral ℤ ((m : K) * x)) :
    IsIntegral ℤ ((n : K) * x) := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.cast_mul,mul_comm (m : K),mul_assoc]
  exact (isIntegral_natCast _).mul hx

theorem separated (σ : K →+* ℂ) (g : Fin r → Kˣ) (hf : FreeWords g)
    (hc : Isolates c z) (h : Based z l σ g) :
    0 < separator c l ∧ Detect value (places K (separator c l)) (wordsGroup g) := by
  obtain ⟨rfl,hg⟩ := h
  have h1 := fun i => Based.at_get σ g (z := z) ⟨rfl,hg⟩ i
  have h2 (i) : Reads z (invF c (l.get i)) (σ ((g i)⁻¹ : Kˣ)) := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact readInv hc (h1 i)
  have ha := fun i => cap_one σ _ hc (h2 i)
  have hb := fun i => cap_one σ _ hc (h1 i)
  rw [separator_prod]
  have hp : 0 < ∏ i, factor c (l.get i) :=
    Finset.prod_pos fun i _ => Nat.mul_pos (ha i).1 (hb i).1
  have hd (i) := Finset.dvd_prod_of_mem (fun j => factor c (l.get j)) (Finset.mem_univ i)
  refine ⟨hp,detect g hf _ hp (fun i => ?_) (fun i => ?_)⟩
  · have hi := (ha i).2.2.1
    rw [Units.val_inv_eq_inv_val,inv_inv] at hi
    exact clear_dvd ((dvd_mul_right _ _).trans (hd i)) _ hi
  · exact clear_dvd ((dvd_mul_left _ _).trans (hd i)) _ (hb i).2.2.1

/- A target may be an embedding or a finite absolute value whose
restriction to integral elements lies between the raw finite value and 1.
This also permits taking positive integral roots of the latter. -/
def Supported (v : AbsoluteValue K ℝ) :=
  (∃ σ : K →+* ℂ, ∀ x, v x = ‖σ x‖) ∨
  (∃ w : FinitePlace K, ∀ x, IsIntegral ℤ x → w x ≤ v x ∧ v x ≤ 1)

theorem supported_value (w : Label K) : Supported (value w) := by
  cases w with
  | inl v => exact .inl ⟨v.embedding,fun x => (v.norm_embedding_eq x).symm⟩
  | inr v => exact .inr ⟨v,fun _ hx => ⟨le_rfl,finite_le _ hx⟩⟩

theorem finite_part {x : K} (hx : IsIntegral ℤ x) (hne : x ≠ 0) :
    (∏ᶠ w : FinitePlace K, w x) ≤ 1 ∧
    ∀ w : FinitePlace K, (∏ᶠ v : FinitePlace K, v x) ≤ w x := by
  classical
  let S : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hne).toFinset
  have hs : Function.mulSupport (fun w : FinitePlace K => w x) ⊆ ↑S := by
    intro w hw
    exact (Set.Finite.mem_toFinset (s := Function.mulSupport (fun t : FinitePlace K => t x))
      (FinitePlace.hasFiniteMulSupport hne)).mpr hw
  have h (T : Finset (FinitePlace K)) : ∏ w ∈ T, w x ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => (FinitePlace.pos_iff.mpr hne).le)
      (fun _ _ => finite_le _ hx)
  refine ⟨by rw [finprod_eq_prod_of_mulSupport_subset _ hs]; exact h S,?_⟩
  intro w
  have hw := Finset.mem_insert_self w S
  rw [finprod_eq_prod_of_mulSupport_subset _ (hs.trans (Finset.coe_subset.mpr
      (Finset.subset_insert w S))),← Finset.mul_prod_erase _ _ hw]
  exact mul_le_of_le_one_right (FinitePlace.pos_iff.mpr hne).le (h _)

theorem arch_part {x : K} (hne : x ≠ 0) {B : ℝ} (hB : 1 ≤ B)
    (hh : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    (∏ w : InfinitePlace K, w x ^ w.mult) ≤ B ^ Module.finrank ℚ K ∧
    ∀ σ : K →+* ℂ, (∏ w : InfinitePlace K, w x ^ w.mult) ≤ ‖σ x‖ * B ^ Module.finrank ℚ K := by
  classical
  have h0 : 0 ≤ B := zero_le_one.trans hB
  have hb (w : InfinitePlace K) : w x ≤ B := by rw [← w.norm_embedding_eq]; exact hh _
  have ht (S : Finset (InfinitePlace K)) :
      ∏ w ∈ S, w x ^ w.mult ≤ ∏ w ∈ S, B ^ w.mult :=
    Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (InfinitePlace.pos_iff.mpr hne).le _)
      (fun w _ => pow_le_pow_left₀ (InfinitePlace.pos_iff.mpr hne).le (hb w) _)
  rw [← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  refine ⟨ht _,?_⟩
  intro σ
  let v := InfinitePlace.mk σ
  have hm := Finset.mem_univ v
  rw [← Finset.mul_prod_erase _ _ hm,← Finset.mul_prod_erase Finset.univ (fun w => B ^ w.mult) hm,
    ← mul_assoc]
  apply mul_le_mul _ (ht _) (Finset.prod_nonneg fun w _ =>
    pow_nonneg (InfinitePlace.pos_iff.mpr hne).le _) (mul_nonneg (norm_nonneg _) (pow_nonneg h0 _))
  have hp : 0 < v.mult := InfinitePlace.mult_pos
  have hv : 0 ≤ v x := (InfinitePlace.pos_iff.mpr hne).le
  change v x ^ v.mult ≤ v x * B ^ v.mult
  calc
    _ = v x * v x ^ (v.mult-1) := by rw [← pow_succ',Nat.sub_add_cancel hp]
    _ ≤ v x * B ^ v.mult := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hv (hb v) _).trans (pow_le_pow_right₀ hB (Nat.sub_le _ _))) hv

theorem integral_lower (v : AbsoluteValue K ℝ) (hv : Supported v)
    {x : K} (hx : IsIntegral ℤ x) (hne : x ≠ 0) {B : ℝ} (hB : 1 ≤ B)
    (hh : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    1 ≤ v x * B ^ Module.finrank ℚ K := by
  have ha := arch_part hne hB hh
  have hf := finite_part hx hne
  have hprod := prod_abs_eq_one hne
  have h0 : 0 ≤ ∏ w : InfinitePlace K, w x ^ w.mult :=
    Finset.prod_nonneg fun _ _ => pow_nonneg (InfinitePlace.pos_iff.mpr hne).le _
  rcases hv with ⟨σ,he⟩|⟨w,hw⟩
  · rw [he]
    exact hprod.ge.trans ((mul_le_of_le_one_right h0 hf.1).trans (ha.2 σ))
  · rw [mul_comm]
    have hf' := (hf.2 w).trans (hw x hx).1
    exact hprod.ge.trans ((mul_le_mul_of_nonneg_left hf' h0).trans
      (mul_le_mul_of_nonneg_right ha.1 (v.nonneg _)))

variable {p : Fr}

/- A polynomial is given by its ascending readable coefficient list.
Trailing zeros are allowed. -/
def Describes (σ : K →+* ℂ) (z : ℂ) (l : List Fr) (P : K[X]) :=
  P.natDegree < l.length ∧ ∀ i : Fin l.length, Reads z (l.get i) (σ (P.coeff i.val))

theorem den_positive (hc : Isolates c z) {x : ℂ} (h : Reads z p x) : 0 < den c p :=
  Int.natAbs_pos.mpr ((check_iff hc h _).mp (Nat.find_spec (check_total (c,p)))).1

theorem coordinate (σ : K →+* ℂ) (v : AbsoluteValue K ℝ) (hv : Supported v)
    (hc : Isolates c z) {x : K} (h : Reads z p (σ x)) :
    v x ≤ (cap c p : ℝ) ^ (Module.finrank ℚ K + 1) := by
  by_cases hx : x = 0
  · rw [hx,map_zero]; positivity
  let y := Units.mk0 x hx
  obtain ⟨hd,hu,hi,hh⟩ := cap_one σ y hc h
  have h1 : 1 ≤ (cap c p : ℝ) := by exact_mod_cast hd.trans_le hu
  have hn : (den c p : K) * (y : K)⁻¹ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (inv_ne_zero hx)
  have hl := integral_lower v hv hi hn h1 hh
  have he : (y : K) = x := rfl
  rw [he,map_mul,map_inv₀,mul_comm (v _),mul_assoc,← div_eq_inv_mul] at hl
  rw [one_le_div (v.pos hx)] at hl
  rw [pow_succ']
  exact hl.trans (mul_le_mul_of_nonneg_right ((natBound v _).trans (by exact_mod_cast hu))
    (by positivity))

def budget (c : FieldCode) (D : ℕ) (p : Fr) :=
  cap c p ^ (D+1) + cap c (invF c p) ^ (D+1)
def total (c : FieldCode) (D : ℕ) (l : List Fr) := l.foldr (fun p n => budget c D p + n) 1
def coeffBound (c : FieldCode) (D : ℕ) (l : List Fr) := l.length * total c D l
def rootBound (c : FieldCode) (D : ℕ) (l : List Fr) := total c D l ^ 2 + 1
def envelope (c : FieldCode) (D : ℕ) (l : List Fr) :=
  separator c l * (separator c l * coeffBound c D l) ^ D
def leafPrice (c : FieldCode) (D : ℕ) (l : List Fr) (k : ℕ) :=
  max (rootBound c D l) (tailPrice (l.length * D) (envelope c D l,k))

theorem prices_prog : Prog coeffBound ∧ Prog rootBound ∧ Prog envelope ∧ Prog leafPrice := by
  have : Prog ((· ^ ·) : ℕ → ℕ → ℕ) := fromComp₂ Row31List.primrec_nat_pow.to_comp
  have : Prog cap := cap_prog.2
  have : Prog invF := arithmetic_prog.2.2.2.2.1
  have : Prog budget := by unfold budget; code_proof
  have : Prog total := by unfold total; code_proof
  have : Prog separator := separator_prog
  have : Prog tailPrice := fromComp₂ price_comp
  have hb : Prog coeffBound := by unfold coeffBound; code_proof
  have hr : Prog rootBound := by unfold rootBound; code_proof
  have he : Prog envelope := by unfold envelope; code_proof
  exact ⟨hb,hr,he,by unfold leafPrice; code_proof⟩

theorem total_pos (c : FieldCode) (D : ℕ) (l : List Fr) : 0 < total c D l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons a l ih => exact Nat.add_pos_right _ ih

theorem budget_le (c : FieldCode) (D : ℕ) (hp : p ∈ l) : budget c D p ≤ total c D l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp hp with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

variable {P : K[X]} {σ : K →+* ℂ} {D : ℕ}

theorem uniform_bound (v : AbsoluteValue K ℝ) (hv : Supported v)
    (hc : Isolates c z) (h : Describes σ z l P) (hD : D = Module.finrank ℚ K)
    (i : ℕ) (hi : i < l.length) :
    v (P.coeff i) ≤ total c D l ∧ v (P.coeff i)⁻¹ ≤ total c D l := by
  subst D
  have hb := h.2 ⟨i,hi⟩
  have hh := budget_le c (Module.finrank ℚ K) (List.get_mem l ⟨i,hi⟩)
  constructor
  · apply (coordinate σ v hv hc hb).trans
    exact_mod_cast (Nat.le_add_right _ _).trans hh
  · have he := readInv hc hb
    rw [← map_inv₀] at he
    apply (coordinate σ v hv hc he).trans
    exact_mod_cast (Nat.le_add_left _ _).trans hh

theorem mass_bound (v : AbsoluteValue K ℝ) (hv : Supported v)
    (hc : Isolates c z) (h : Describes σ z l P) (hD : D = Module.finrank ℚ K) :
    mass v P ≤ coeffBound c D l := by
  unfold mass
  apply le_trans (Finset.sum_le_sum (fun i hi => (uniform_bound v hv hc h hD i
    ((Finset.mem_range.mp hi).trans_le h.1)).1))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,coeffBound,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) (Nat.cast_nonneg _)

theorem int_coeff (hc : Isolates c z) (h : Describes σ z l P) :
    0 < separator c l ∧ ∀ i < l.length, IsIntegral ℤ ((separator c l : K) * P.coeff i) := by
  rw [separator_prod]
  refine ⟨Finset.prod_pos fun i _ => Nat.mul_pos (den_positive hc (readInv hc (h.2 i)))
    (den_positive hc (h.2 i)),?_⟩
  intro i hi
  by_cases he : P.coeff i = 0
  · rw [he,mul_zero]; exact isIntegral_zero
  let y := Units.mk0 (P.coeff i) he
  have hh : Reads z (invF c (l.get ⟨i,hi⟩)) (σ (((y⁻¹ : Kˣ) : K))) := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact readInv hc (h.2 ⟨i,hi⟩)
  have ha := (cap_one σ _ hc hh).2.2.1
  rw [Units.val_inv_eq_inv_val,inv_inv] at ha
  have hd := Finset.dvd_prod_of_mem (fun j => factor c (l.get j)) (Finset.mem_univ ⟨i,hi⟩)
  exact clear_dvd ((dvd_mul_right _ _).trans hd) _ ha

theorem root_price (hc : Isolates c z) (h : Describes σ z l P)
    (hD : D = Module.finrank ℚ K) (hp : P ≠ 0) (m : ℕ) (hm : rootBound c D l ≤ m) :
    P.eval (m : K) ≠ 0 := by
  let v := NumberField.place σ
  have hv : Supported v := .inl ⟨σ,fun _ => rfl⟩
  let g := P.map σ
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hp
  have he : g.natDegree = P.natDegree := natDegree_map_eq_of_injective σ.injective P
  intro hz
  have hr : g.IsRoot (m : ℂ) := by
    rw [IsRoot.def,← map_natCast σ,show g = _ from rfl,eval_map_apply,hz,map_zero]
  have hs : (Finset.range g.natDegree).sup (fun i => ‖g.coeff i‖₊) ≤ (total c D l : NNReal) := by
    apply Finset.sup_le
    intro i hi
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm,NNReal.coe_natCast,show g = _ from rfl,coeff_map]
    rw [he] at hi
    exact (uniform_bound v hv hc h hD i ((Finset.mem_range.mp hi).trans h.1)).1
  have hl : ‖g.leadingCoeff‖₊⁻¹ ≤ (total c D l : NNReal) := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_inv,coe_nnnorm,NNReal.coe_natCast,show g = _ from rfl,
      leadingCoeff_map_of_injective σ.injective,← norm_inv,← map_inv₀]
    exact (uniform_bound v hv hc h hD P.natDegree h.1).2
  have hb : g.cauchyBound ≤ (rootBound c D l : NNReal) := by
    rw [Polynomial.cauchyBound,div_eq_mul_inv,rootBound,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
      pow_two]
    exact add_le_add_left (mul_le_mul' hs hl) _
  have hlt := (hr.norm_lt_cauchyBound hg).trans_le hb
  have hh := NNReal.coe_lt_coe.mpr hlt
  rw [coe_nnnorm,Complex.norm_natCast,NNReal.coe_natCast] at hh
  exact (not_lt.mpr hm) (by exact_mod_cast hh)

theorem eval_scaled (hc : Isolates c z) (h : Describes σ z l P) (hD : D = Module.finrank ℚ K)
    (m : ℕ) (hm : 1 ≤ m) :
    let x := (separator c l : K) * P.eval (m : K)
    IsIntegral ℤ x ∧ ∀ ρ : K →+* ℂ,
      ‖ρ x‖ ≤ (separator c l : ℝ) * coeffBound c D l * (m : ℝ) ^ l.length := by
  intro x
  constructor
  · unfold x
    rw [eval_eq_sum_range,Finset.mul_sum]
    apply IsIntegral.sum
    intro i hi
    rw [← mul_assoc]
    exact ((int_coeff hc h).2 i ((Finset.mem_range.mp hi).trans_le h.1)).mul
      ((isIntegral_natCast _).pow _)
  intro ρ
  let v := NumberField.place ρ
  have hv : Supported v := .inl ⟨ρ,fun _ => rfl⟩
  change v ((separator c l : K) * P.eval (m : K)) ≤ _
  rw [map_mul,mul_assoc (separator c l : ℝ)]
  exact mul_le_mul (natBound v _) ((polyBound v h.1.le hm).trans
    (mul_le_mul_of_nonneg_right (mass_bound v hv hc h hD) (by positivity)))
      (v.nonneg _) (Nat.cast_nonneg _)

theorem lower_price (v : AbsoluteValue K ℝ) (hv : Supported v)
    (hc : Isolates c z) (h : Describes σ z l P) (hD : D = Module.finrank ℚ K)
    (hp : P ≠ 0) (m : ℕ) (hm : rootBound c D l ≤ m) :
    1 ≤ v (P.eval (m : K)) * ((envelope c D l : ℝ) * (m : ℝ)^(l.length * D)) := by
  have hm' : 1 ≤ m := (Nat.le_add_left _ _).trans hm
  have hn := (int_coeff hc h).1
  have hx := mul_ne_zero (Nat.cast_ne_zero (R := K) |>.mpr hn.ne') (root_price hc h hD hp m hm)
  obtain ⟨hi,hh⟩ := eval_scaled hc h hD m hm'
  have h1 : (1 : ℝ) ≤ (separator c l : ℝ) * coeffBound c D l * (m : ℝ) ^ l.length := by
    have hb : 0 < coeffBound c D l := Nat.mul_pos (Nat.zero_le _ |>.trans_lt h.1) (total_pos _ _ _)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hn) (by exact_mod_cast hb)) (one_le_pow₀ (by exact_mod_cast hm'))
  have ht := integral_lower v hv hi hx h1 hh
  rw [map_mul,← hD,mul_pow (a := (separator c l : ℝ) * coeffBound c D l),← pow_mul] at ht
  rw [envelope,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,mul_assoc (separator c l : ℝ),
    ← mul_assoc (v _),mul_comm (v _)]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (natBound v _) (v.nonneg _)) (by positivity))

theorem leaf_excluded (v : AbsoluteValue K ℝ) (hv : Supported v)
    (hc : Isolates c z) (h : Describes σ z l P) (hD : D = Module.finrank ℚ K)
    (hp : P ≠ 0) (u : K) (hu : v u = 1) (k m : ℕ) (hm : leafPrice c D l k ≤ m) :
    1 < v (P.eval (m : K) * u ^ m) * sep k ^ m :=
  terminal v hu (lower_price v hv hc h hD hp m (max_le_iff.mp hm).1) (max_le_iff.mp hm).2

theorem supported_root (v : AbsoluteValue K ℝ) (w : FinitePlace K) (d : ℕ)
    (hd : 0 < d) (h : ∀ x, v x ^ d = w x) : Supported v := by
  refine .inr ⟨w,?_⟩
  intro x hx
  have hv : v x ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (v.nonneg _) zero_le_one hd.ne').mp
    rw [h,one_pow]
    exact finite_le w hx
  exact ⟨by rw [← h]; simpa using pow_le_pow_of_le_one (v.nonneg x) hv hd,hv⟩

theorem terminal_plan (v : AbsoluteValue K ℝ) (hv : Supported v)
    (hc : Isolates c z) (hD : D = Module.finrank ℚ K)
    (x : Ready.Node) (p : ℕ → K[X]) (a : ℕ → K) (i : ℕ) (hs : x.2.1.toFinset = {i})
    (hu : v (a i) = 1) (hp : p i ≠ 0) (h : Describes σ z l (p i))
    (m : ℕ) (hm : leafPrice c D l x.2.2.1 ≤ m) : ¬ Ready.small v x p a m :=
  Ready.terminalStep v x p a i hs hu (envelope c D l) (l.length * D) (rootBound c D l)
    (lower_price v hv hc h hD hp) m hm

end R31Places57
