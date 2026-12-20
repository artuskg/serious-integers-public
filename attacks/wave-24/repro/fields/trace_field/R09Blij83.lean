import R09Blij83Freeze

open scoped NumberField Matrix BigOperators nonZeroDivisors
open NumberField R09Trace80 Module
namespace R09Blij83
noncomputable section

variable {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ]

theorem nonzero {γ : F} {L : FI F} (h : SelfDual γ L) : L ≠ 0 := by
  intro hz
  have hh : (1 : F) ∈ L := by
    apply (h 1).mpr
    intro y hy
    rw [hz,FractionalIdeal.mem_zero_iff] at hy
    exact ⟨0,by simp [hy]⟩
  rw [hz,FractionalIdeal.mem_zero_iff] at hh
  exact one_ne_zero hh

def combine (b : Basis ι ℚ F) (x : ι → ℤ) : F := ∑ i, x i • b i

def Full (b : Basis ι ℚ F) (L : FI F) : Prop :=
  ∀ y : F, y ∈ L ↔ ∃ x, combine b x = y

theorem fullBasis (U : (FI F)ˣ) : Full (basisOfFractionalIdeal F U) U.val := by
  intro y
  exact (mem_span_basisOfFractionalIdeal F (I := U) (x := y)).symm.trans
    (Submodule.mem_span_range_iff_exists_fun ℤ)

theorem combine_injective (b : Basis ι ℚ F) : Function.Injective (combine b) := by
  have e (x : ι → ℤ) : combine b x = b.equivFun.symm (fun i => (x i : ℚ)) := by
    simp [combine,Basis.equivFun_symm_apply,Algebra.smul_def]
  intro x y h
  rw [e,e] at h
  have h' := b.equivFun.symm.injective h
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun h' i)

variable {γ : F} {L : FI F} {b : Basis ι ℚ F} {G : Matrix ι ι ℤ}

theorem basisMem (hb : Full b L) (i : ι) : b i ∈ L := by
  classical
  exact (hb _).mpr ⟨Pi.single i 1,by simp [combine,Pi.single_apply]⟩

def Gram (γ : F) (b : Basis ι ℚ F) (G : Matrix ι ι ℤ) : Prop :=
  ∀ i j, Algebra.trace ℚ F (γ*b i*b j) = (G i j : ℚ)

theorem integralGram (h : SelfDual γ L) (hb : Full b L) :
    ∃ G, Gram γ b G ∧ G.IsSymm := by
  choose g hg using fun i j => (h _).mp (basisMem hb i) _ (basisMem hb j)
  refine ⟨Matrix.of g,hg,?_⟩
  ext i j
  apply Int.cast_injective (α := ℚ)
  change (g j i : ℚ) = (g i j : ℚ)
  rw [← hg,← hg]
  congr 1
  ring

theorem sumTrace (b : Basis ι ℚ F) (a : F) (x : ι → ℤ) :
    Algebra.trace ℚ F (a * combine b x) =
      ∑ i, (x i : ℚ) * Algebra.trace ℚ F (a * b i) := by
  unfold combine
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show a * (x i • b i) = x i • (a * b i) by simp [mul_left_comm],map_zsmul,zsmul_eq_mul]

theorem traceForm (hG : Gram γ b G) (x y : ι → ℤ) :
    Algebra.trace ℚ F (γ * combine b x * combine b y) = (form G x y : ℚ) := by
  rw [mul_right_comm, sumTrace]
  unfold form
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm γ, sumTrace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hG]
  ring

/-- Use the rational trace-dual basis to represent arbitrary integral values. The pointwise duality hypothesis then puts the representative in the original ideal. -/
theorem represent [DecidableEq ι] (hg : γ ≠ 0) (h : SelfDual γ L) (hb : Full b L)
    (v : ι → ℤ) :
    ∃ a ∈ L, ∀ i, Algebra.trace ℚ F (γ*b i*a) = (v i : ℚ) := by
  let a := γ⁻¹ * combine b.traceDual v
  have H (i) : Algebra.trace ℚ F (γ*b i*a) = (v i : ℚ) := by
    rw [show γ*b i*a = b i*combine b.traceDual v by unfold a; field_simp, sumTrace]
    simp [Basis.trace_mul_traceDual]
  refine ⟨a,(h a).mpr ?_,H⟩
  intro y hy
  obtain ⟨x,rfl⟩ := (hb _).mp hy
  refine ⟨∑ i, x i * v i,?_⟩
  rw [sumTrace]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm γ,H]

theorem unimodular [DecidableEq ι] (hg : γ ≠ 0) (h : SelfDual γ L) (hb : Full b L)
    (hG : Gram γ b G) : IsUnit G.det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨a,ha,H⟩ := represent hg h hb v
  obtain ⟨x,rfl⟩ := (hb _).mp ha
  refine ⟨x,funext fun i => ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [← H,sumTrace]
  unfold Gram at hG
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,hG]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem translate (hb : Full b L) (hG : Gram γ b G) (w : ι → ℤ) :
    CharVec G w ↔ ∀ y ∈ L, ∃ z : ℤ, Algebra.trace ℚ F (γ*y*y) -
      Algebra.trace ℚ F (γ*y*combine b w) = 2*(z : ℚ) := by
  constructor
  · intro hw y hy
    obtain ⟨x,rfl⟩ := (hb _).mp hy
    obtain ⟨z,hz⟩ := hw x
    refine ⟨z,?_⟩
    rw [traceForm hG,traceForm hG]
    exact_mod_cast hz
  · intro hw x
    obtain ⟨z,hz⟩ := hw (combine b x) ((hb _).mpr ⟨x,rfl⟩)
    rw [traceForm hG,traceForm hG] at hz
    exact ⟨z,by exact_mod_cast hz⟩

open NumberField.InfinitePlace
open scoped Classical

abbrev RP (K : Type) [Field K] := {w : InfinitePlace K // w.IsReal}
abbrev CP (K : Type) [Field K] := {w : InfinitePlace K // w.IsComplex}

def realEquiv (K : Type) [Field K] [NumberField K] : RP K ≃ (K →ₐ[ℚ] ℝ) where
  toFun w := (embedding_of_isReal w.property).toRatAlgHom
  invFun τ := ⟨InfinitePlace.mk (Complex.ofRealHom.comp τ.toRingHom),
    isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (by
      ext x
      rw [ComplexEmbedding.conjugate_coe_eq]
      simp))⟩
  left_inv w := by
    apply Subtype.ext
    change InfinitePlace.mk (Complex.ofRealHom.comp (embedding_of_isReal w.property)) = w.val
    have e : Complex.ofRealHom.comp (embedding_of_isReal w.property) = w.val.embedding := by
      ext x
      exact embedding_of_isReal_apply w.property x
    rw [e,mk_embedding]
  right_inv τ := by
    ext x
    apply Complex.ofReal_injective
    rw [RingHom.toRatAlgHom_apply,embedding_of_isReal_apply]
    have H : ComplexEmbedding.IsReal (Complex.ofRealHom.comp τ.toRingHom) := by
      apply ComplexEmbedding.isReal_iff.mpr
      ext y
      rw [ComplexEmbedding.conjugate_coe_eq]
      simp
    exact DFunLike.congr_fun (embedding_mk_eq_of_isReal H) x

theorem allPlaces (x : F) :
    (Algebra.trace ℚ F x : ℝ) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have he := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ)
  rw [Complex.re_sum,← Equiv.sum_comp (RingHom.equivRatAlgHom F ℂ)] at he
  have he' : (Algebra.trace ℚ F x : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    simpa using he
  rw [he',← Finset.sum_fiberwise Finset.univ (InfinitePlace.mk (K := F))]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ _φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = w),
        (w.embedding x).re := by
      apply Finset.sum_congr rfl
      intro φ hφ
      rw [← (Finset.mem_filter.mp hφ).2]
      rcases embedding_mk_eq φ with h | h
      · rw [h]
      · rw [h,ComplexEmbedding.conjugate_coe_eq,Complex.conj_re]
    _ = _ := by rw [Finset.sum_const,card_filter_mk_eq,nsmul_eq_mul]

/-- Count a real embedding once and each conjugate pair twice, with the real part of its value. -/
theorem splitTrace (x : F) :
    (Algebra.trace ℚ F x : ℝ) = (∑ τ : F →ₐ[ℚ] ℝ, τ x) +
      ∑ w : CP F, 2*(w.val.embedding x).re := by
  rw [allPlaces, sum_eq_sum_add_sum]
  congr 1
  · apply Fintype.sum_equiv (realEquiv F)
    intro w
    rw [mult_isReal,Nat.cast_one,one_mul,← embedding_of_isReal_apply w.property,Complex.ofReal_re]
    rfl
  · apply Finset.sum_congr rfl
    intro w _
    rw [mult_isComplex,Nat.cast_ofNat]

theorem sig_eq (s : κ → Bool) : inertia s = sig s := by
  unfold inertia sig
  rw [← Finset.sum_boole, ← Finset.sum_boole,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> decide

/-- Each complex block before diagonalization, in the real and imaginary basis. -/
theorem planeMatrix (z x y : ℂ) :
    2*(z*x*y).re =
    x.re * (2*z.re*y.re + (-2*z.im)*y.im) +
    x.im * ((-2*z.im)*y.re + (-2*z.re)*y.im) := by
  simp only [Complex.mul_re,Complex.mul_im]
  ring

theorem twoLines (z r x y : ℂ) (h : r^2 = 2*z) :
    2*(z*x*y).re = (r*x).re*(r*y).re - (r*x).im*(r*y).im := by
  rw [← Complex.mul_re,show r*x*(r*y) = 2*(z*x*y) by rw [show r*x*(r*y) = r^2*(x*y) by ring,h]; ring]
  simp

abbrev Lines (K : Type) [Field K] [NumberField K] :=
  (K →ₐ[ℚ] ℝ) ⊕ (CP K × Fin 2)

def signs (γ : F) : Lines F → Bool :=
  Sum.elim (negatives γ) (fun p => ![false,true] p.2)

theorem inertia_signs (γ : F) : inertia (signs γ) = sig (negatives γ) := by
  rw [sig_eq]
  simp [sig,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two,signs,line]
  rfl

theorem linesCard (b : Basis ι ℚ F) : Fintype.card ι = Fintype.card (Lines F) := by
  rw [← finrank_eq_card_basis b,← card_add_two_mul_card_eq_rank,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,← Fintype.card_congr (realEquiv F),mul_comm]

theorem congruenceOfRows [DecidableEq ι] (hunit : IsUnit G.det)
    (hd : Fintype.card ι = Fintype.card κ)
    (s : κ → Bool) (C : Matrix κ ι ℝ)
    (e : ∀ i j, (G i j : ℝ) = ∑ k, (line (s k) : ℝ) * C k i * C k j) :
    Congruent G s := by
  let D : Matrix ι κ ℝ := Matrix.of fun i k => (line (s k) : ℝ) * C k i
  let f := Int.castRingHom ℝ
  have fact : f.mapMatrix G = D * C := by
    ext i j
    exact e i j
  have gu : IsUnit (f.mapMatrix G) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [← RingHom.map_det]; exact hunit.map f)
  have hi : Function.Injective C.mulVec := by
    intro x y hh
    apply Matrix.mulVec_injective_of_isUnit gu
    rw [fact,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hh]
  have hs : Function.Surjective C.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_pi,finrank_pi,hd]) (f := C.mulVecLin)).mp hi
  exact ⟨C,⟨hi,hs⟩,e⟩

theorem oneLine (a x y : ℝ) :
    a*x*y = (line (decide (a < 0)) : ℝ) *
      (Real.sqrt |a| * x) * (Real.sqrt |a| * y) := by
  have h := Real.sq_sqrt (abs_nonneg a)
  by_cases ha : a < 0
  · rw [abs_of_neg ha] at h ⊢
    simp [line,ha]
    linear_combination x*y*h
  · rw [abs_of_nonneg (le_of_not_gt ha)] at h ⊢
    simp [line,ha]
    linear_combination -x*y*h

/-- Use a square root of twice each complex weight. The two rows are its real and imaginary coordinates after multiplication. Unimodularity certifies invertibility. -/
theorem realComparison [DecidableEq ι] (hG : Gram γ b G) (hu : IsUnit G.det) :
    Congruent G (signs γ) := by
  choose r hr using fun w : CP F =>
    IsAlgClosed.exists_pow_nat_eq (2 * w.val.embedding γ) (by decide : 0 < 2)
  let C : Matrix (Lines F) ι ℝ := Matrix.of (Sum.elim
    (fun (τ : F →ₐ[ℚ] ℝ) i => Real.sqrt |τ γ| * τ (b i))
    (fun p i => ![(r p.1 * p.1.val.embedding (b i)).re,
                  (r p.1 * p.1.val.embedding (b i)).im] p.2))
  apply congruenceOfRows hu (linesCard b) _ C
  intro i j
  have he := splitTrace (γ*b i*b j)
  rw [hG] at he
  push_cast at he
  rw [he,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro τ _
    rw [map_mul,map_mul]
    exact oneLine _ _ _
  · apply Finset.sum_congr rfl
    intro w _
    rw [map_mul,map_mul,Fin.sum_univ_two,twoLines _ _ _ _ (hr w)]
    simp [signs,line,C,sub_eq_add_neg]
    ring

theorem comparison : MatrixLaw → VanDerBlij := by
  intro law F _ _ γ L hg h w hw hc m hm
  let U : (FI F)ˣ := Units.mk0 L (nonzero h)
  let B := basisOfFractionalIdeal F U
  have hb : Full B L := fullBasis U
  obtain ⟨A,hA,hs⟩ := integralGram h hb
  have hu := unimodular hg h hb hA
  obtain ⟨x,rfl⟩ := (hb _).mp hw
  have hx := (translate hb hA x).mpr hc
  have hm' := Int.cast_injective (α := ℚ) ((traceForm hA x x).symm.trans hm)
  rw [← hm', ← inertia_signs]
  exact law _ A hs hu x hx _ (signs γ) (realComparison hA hu)

theorem formSymm (h : G.IsSymm) (x y : ι → ℤ) : form G x y = form G y x := by
  unfold form
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h.apply i j]
  ring

theorem shiftFormula (h : G.IsSymm) (w z : ι → ℤ) :
    form G (w + (2 : ℤ) • z) (w + (2 : ℤ) • z) =
    form G w w + 4 * (form G z z + form G z w) := by
  have e : form G (w + (2 : ℤ) • z) (w + (2 : ℤ) • z) =
      form G w w + 2*form G z w + 2*form G w z + 4*form G z z := by
    simp only [form,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e,formSymm h w z]
  ring

theorem shift (h : G.IsSymm) (w z : ι → ℤ) (hw : CharVec G w) :
    (form G (w + (2 : ℤ) • z) (w + (2 : ℤ) • z) : Oct) = (form G w w : Oct) := by
  obtain ⟨t,ht⟩ := hw z
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr
  rw [shiftFormula h]
  exact ⟨-t-form G z w,by push_cast; omega⟩

namespace Gaussian
open MeasureTheory Set UnitAddTorus Filter Topology
open scoped Real

def iz (n : ι → ℤ) : ι → ℝ := fun i => n i
def tor (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)
def box (ι : Type) := {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

/-- Tile real coordinate space by disjoint translates of the half-open unit box. -/
theorem unfoldBox (g : (ι → ℝ) → ℂ) (hg : Integrable g) :
    (∫ x in box ι, ∑' n : ι → ℤ, g (x + iz n)) = ∫ x, g x := by
  let B := fun n : ι → ℤ => (fun x => x + iz n) '' box ι
  have emb (n : ι → ℤ) : MeasurableEmbedding (fun x => x + iz n) :=
    (MeasurableEquiv.addRight (iz n)).measurableEmbedding
  have ms (n) : MeasurableSet (B n) := by
    apply (emb n).measurableSet_image'
    rw [show box ι = ⋂ i, (fun x : ι → ℝ => x i) ⁻¹' Ioc (0:ℝ) 1 by
      ext; simp [box]]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioc
  have mem (n : ι → ℤ) (x : ι → ℝ) : x ∈ B n ↔ ∀ i, ⌈x i⌉ = n i + 1 := by
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      have h := hy i
      rw [Int.ceil_eq_iff]
      simp only [Pi.add_apply,iz,Int.cast_add,Int.cast_one]
      constructor <;> linarith [h.1,h.2]
    · intro h
      refine ⟨x-iz n,?_,sub_add_cancel _ _⟩
      intro i
      have hh := Int.ceil_eq_iff.mp (h i)
      push_cast at hh
      simp only [Pi.sub_apply,iz,mem_Ioc]
      constructor <;> linarith [hh.1,hh.2]
  have cov : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨fun i => ⌈x i⌉-1,(mem _ _).mpr fun i => by simp⟩
  have dj : Pairwise (Function.onFun Disjoint B) := by
    intro m n hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn (funext fun i => add_right_cancel (((mem _ _).mp hx i).symm.trans ((mem _ _).mp hy i)))
  have trans (f : (ι → ℝ) → ℂ) (h : Integrable f) (n) :
      Integrable (fun x => f (x+iz n)) (volume.restrict (box ι)) :=
    ((measurePreserving_add_right volume (iz n)).integrable_comp_emb (emb n)).mpr h |>.integrableOn
  have int (n) := trans g hg n
  have sm := (hasSum_integral_iUnion ms dj hg.norm.integrableOn).summable
  simp_rw [show ∀ n, (∫ x in B n, ‖g x‖) = ∫ x in box ι, ‖g (x+iz n)‖ from
    fun n => (measurePreserving_add_right volume (iz n)).setIntegral_image_emb
      (emb n) (fun x => ‖g x‖) _] at sm
  rw [← integral_tsum_of_summable_integral_norm int sm]
  have H := (hasSum_integral_iUnion ms dj hg.integrableOn).tsum_eq
  rw [cov,setIntegral_univ] at H
  rw [← H]
  exact tsum_congr fun n =>
    ((measurePreserving_add_right volume (iz n)).setIntegral_image_emb (emb n) g _).symm

omit [Fintype ι] in
theorem tor_zero (n : ι → ℤ) : tor (iz n) = 0 := by
  ext i
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n i,by simp [iz]⟩

omit [Fintype ι] in
theorem tor_add (x y : ι → ℝ) : tor (x+y) = tor x + tor y :=
  funext fun _ => AddCircle.coe_add _ _ _

omit [Fintype ι] in
theorem periodize (f : (ι → ℝ) → ℂ)
    (hf : Continuous fun x => ∑' n, f (x + iz n)) :
    ∃ P : C(UnitAddTorus ι, ℂ), ∀ x, P (tor x) = ∑' n, f (x + iz n) := by
  have s : Function.Surjective (tor (ι := ι)) := by
    intro y
    choose x hx using fun i => (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1:ℝ)) (y i))
    exact ⟨x,funext hx⟩
  have op : IsOpenMap (tor (ι := ι)) := by
    exact IsOpenMap.piMap (f := fun _ : ι => fun r : ℝ => (r : UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenMap_coe) (Eventually.of_forall fun _ =>
        QuotientAddGroup.mk_surjective)
  have co : Continuous (tor (ι := ι)) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  let p := fun y => ∑' n, f (Function.surjInv s y + iz n)
  have H (x) : p (tor x) = ∑' n, f (x + iz n) := by
    let y := Function.surjInv s (tor x)
    have he : tor y = tor x := Function.rightInverse_surjInv s _
    have he' (i) : ((y i-x i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun he i)
    choose a ha using fun i => (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (he' i)
    change (∑' n, f (y + iz n)) = _
    rw [← (Equiv.addLeft a).tsum_eq (fun n => f (x + iz n))]
    apply tsum_congr
    intro n
    congr 1
    ext i
    have h := ha i
    simp at h
    simp [iz,h]
    ring
  refine ⟨⟨p,(op.isQuotientMap co s).continuous_iff.mpr ?_⟩, H⟩
  rw [show p ∘ tor = fun x => ∑' n, f (x + iz n) from funext H]
  exact hf

def transform (f : (ι → ℝ) → ℂ) (m : ι → ℤ) :=
  ∫ x, mFourier (-m) (tor x) * f x

/-- Poisson summation at any shift. Nonvanishing of each computed transform integral certifies integrability in the totalized integral convention. -/
theorem poisson (f : (ι → ℝ) → ℂ)
    (hc : Continuous fun x => ∑' n, f (x + iz n))
    (hne : ∀ m, transform f m ≠ 0) (hs : Summable (transform f)) (x : ι → ℝ) :
    (∑' n, f (x + iz n)) = ∑' m, transform f m * mFourier m (tor x) := by
  obtain ⟨p,hp⟩ := periodize f hc
  have eq : mFourierCoeff (⇑p) = transform f := by
    ext1 m
    let g := fun z => mFourier (-m) (tor z) * f z
    have hg : Integrable g := Classical.byContradiction fun h => hne m (integral_undef h)
    rw [mFourierCoeff_eq_integral _ _ 0]
    change (∫ z in {z : ι → ℝ | ∀ i, z i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)},
      mFourier (-m) (tor z) * p (tor z)) = ∫ z, g z
    simp only [Pi.zero_apply,zero_add]
    rw [← unfoldBox g hg]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    dsimp only
    rw [hp,← tsum_mul_left]
    apply tsum_congr
    intro n
    simp [g,tor_add,tor_zero]
  have sm : Summable (mFourierCoeff (⇑p)) := eq.symm ▸ hs
  have he := (hasSum_mFourier_series_apply_of_summable sm (tor x)).tsum_eq
  rw [hp,eq] at he
  exact he.symm

/-- Encode each integer vector by its finite graph and dominate by the sum over all finite subsets. -/
theorem summableGrid :
    Summable fun n : ι → ℤ => Real.exp (-(∑ i, ‖iz n i‖)) := by
  let f : ι × ℤ → ℝ := fun p => Real.exp (-‖(p.2 : ℝ)‖)
  have h : Summable f := by
    rw [summable_prod_of_nonneg (by intro p; exact (Real.exp_pos _).le)]
    refine ⟨?_,Summable.of_finite⟩
    intro i
    rw [summable_int_iff_summable_nat_and_neg]
    simp [f,Real.summable_exp_neg_nat]
  let graph := fun n : ι → ℤ => Finset.univ.image (fun i => (i,n i))
  have inj : Function.Injective graph := by
    intro n m eq
    ext i
    have hm : (i,n i) ∈ graph m := eq ▸ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩ :
      (i,n i) ∈ graph n)
    simpa [graph,eq_comm] using hm
  have sm := (summable_finsetProd_of_summable_nonneg (fun p => (Real.exp_pos _).le) h).comp_injective inj
  apply sm.congr
  intro n
  change (∏ p ∈ graph n, f p) = _
  unfold graph
  rw [Finset.prod_image,← Finset.sum_neg_distrib,Real.exp_sum]
  · rfl
  · intro i _ j _ e
    exact congrArg Prod.fst e

def energy (y : κ → ℝ) := ∑ k, y k ^ 2

theorem en (y : κ → ℝ) : ‖y‖^2 ≤ energy y := by
  have h : 0 ≤ energy y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) h).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) h).mpr
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => y j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

/-- A uniform summable bound on bounded sets of shifts, valid also for the dual Gaussian. -/
theorem major (E : (ι → ℝ) ≃L[ℝ] (κ → ℝ)) (R : ℝ) :
    ∃ u : (ι → ℤ) → ℝ, Summable u ∧
    ∀ n x, ‖x‖ ≤ R → ∀ a : ℝ, 1 ≤ a →
      Real.exp (-a * energy (E (x + iz n))) ≤ u n := by
  let d := (Fintype.card ι : ℝ)
  let K := ‖E.symm.toContinuousLinearMap‖
  refine ⟨_,(summableGrid (ι := ι)).mul_left (Real.exp ((d*K)^2 + d*R)),?_⟩
  intro n x hx a ha
  rw [← Real.exp_add, Real.exp_le_exp]
  let t := ‖E (x+iz n)‖
  have h₁ : ‖x+iz n‖ ≤ K*t := by
    have he := E.symm.toContinuousLinearMap.le_opNorm (E (x+iz n))
    simpa [K,t] using he
  have h₂ : ‖iz n‖ ≤ K*t + R := by
    calc
      _ = ‖x + iz n - x‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h₁ hx)
  have h₃ : (∑ i, ‖iz n i‖) ≤ d * (K*t + R) := by
    have H := Pi.sum_norm_apply_le_norm (iz n)
    rw [nsmul_eq_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have ht : t^2 ≤ energy (E (x+iz n)) := en _
  have h₄ := mul_le_mul_of_nonneg_right ha ((sq_nonneg t).trans ht)
  nlinarith [sq_nonneg (d*K-t),sq_nonneg t,sq_nonneg (d*K)]

theorem decay (E : (ι → ℝ) ≃L[ℝ] (κ → ℝ))
    (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ = Real.exp (-(π/2) * energy (E x))) :
    Continuous fun x => ∑' n, f (x + iz n) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨u,hu,hub⟩ := major E (‖x‖+1)
  have hc : ContinuousOn (fun y => ∑' n, f (y + iz n))
      (Metric.closedBall (0 : ι → ℝ) (‖x‖+1)) := by
    apply continuousOn_tsum (f := fun n y => f (y + iz n))
      (fun n => (hf.comp (continuous_id.add continuous_const)).continuousOn) hu
    intro n y hy
    rw [hn]
    exact hub n y (by simpa using hy) _ (by linarith [Real.pi_gt_three])
  exact hc.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by simp : x ∈ Metric.ball (0 : ι → ℝ) (‖x‖+1)))

theorem gridSummable (E : (ι → ℝ) ≃L[ℝ] (κ → ℝ)) :
    Summable fun n => Real.exp (-π * energy (E (iz n))) := by
  obtain ⟨u,hu,hub⟩ := major E 0
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ hu
  intro n
  simpa using hub n 0 (by simp) π (by linarith [Real.pi_gt_three])

def osc (t : ℝ) : ℂ := Complex.exp (↑(π*t) * Complex.I)
theorem oscAdd (t u : ℝ) : osc (t+u) = osc t * osc u := by
  simp [osc,mul_add,add_mul,Complex.exp_add]

theorem oscNorm (t : ℝ) : ‖osc t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem oscNe (t : ℝ) : osc t ≠ 0 := Complex.exp_ne_zero _

theorem oscEven (m : ℤ) : osc (2*m) = 1 := by
  unfold osc
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

theorem oscSum (f : κ → ℝ) : osc (∑ k, f k) = ∏ k, osc (f k) := by
  simp [osc,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum]

theorem oscFourier (m : ι → ℤ) (x : ι → ℝ) :
    mFourier m (tor x) = osc (2 * ∑ i, x i * iz m i) := by
  rw [Finset.mul_sum,oscSum]
  change (∏ i, fourier (m i) (x i : UnitAddCircle)) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_coe_apply]
  unfold osc iz
  push_cast
  congr 1
  ring

def diag (s : κ → Bool) (x y : κ → ℝ) : ℝ :=
  ∑ k, (line (s k) : ℝ) * x k * y k

def input (s : κ → Bool) (x : κ → ℝ) : ℂ :=
  (Real.exp (-(π/2) * energy x) : ℂ) * osc (-(diag s x x)/2)

def output (s : κ → Bool) (y : κ → ℝ) : ℂ :=
  (Real.exp (-π * energy y) : ℂ) * osc (diag s y y)

def bval (a : Bool) : ℂ := (π : ℂ)/2 * (1 + Complex.I * (line a : ℂ))
def freq (a : Bool) (y : ℝ) : ℂ := -2 * π * (line a : ℂ) * y
def factor (a : Bool) : ℂ := ((π : ℂ) / bval a) ^ ((1 : ℂ) / 2)

theorem bpos (a : Bool) : 0 < (bval a).re := by
  simp [bval,div_eq_mul_inv]
  positivity

theorem bne (a : Bool) : bval a ≠ 0 := by
  intro h
  have H := bpos a
  simp [h] at H

theorem fp (a : Bool) :
    (π : ℂ) / bval a = 1 - Complex.I * (line a : ℂ) := by
  apply (div_eq_iff (bne a)).mpr
  cases a <;> norm_num [bval,line] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The square keeps the full eighth-root phase without any square-root branch convention. -/
theorem factorSq (a : Bool) :
    factor a ^ 2 = (Real.sqrt 2 : ℂ) * osc (-(line a : ℝ)/4) := by
  unfold factor
  rw [← Complex.cpow_mul_nat]
  norm_num only [Nat.cast_ofNat,one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_one]
  rw [fp]
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold osc
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have co : Real.cos (π * (-(line a : ℝ)/4)) = Real.sqrt 2/2 := by
    cases a
    · rw [show π * (-(line false : ℝ)/4) = -(π/4) by norm_num [line]; ring,
        Real.cos_neg,Real.cos_pi_div_four]
    · rw [show π * (-(line true : ℝ)/4) = π/4 by norm_num [line]; ring,
        Real.cos_pi_div_four]
  have si : Real.sin (π * (-(line a : ℝ)/4)) = -(line a : ℝ)*(Real.sqrt 2/2) := by
    cases a
    · rw [show π * (-(line false : ℝ)/4) = -(π/4) by norm_num [line]; ring,
        Real.sin_neg,Real.sin_pi_div_four]
      norm_num [line]
    · rw [show π * (-(line true : ℝ)/4) = π/4 by norm_num [line]; ring,
        Real.sin_pi_div_four]
      norm_num [line]
  rw [co,si]
  push_cast
  linear_combination (Complex.I * (line a : ℂ) / 2 - 1/2) * h

theorem integrateLine (a : Bool) (y : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * freq a y * x) *
      Complex.exp (-bval a * x^2)) =
      factor a * ((Real.exp (-π * y^2) : ℂ) * osc ((line a : ℝ)*y*y)) := by
  rw [fourierIntegral_gaussian (bpos a)]
  unfold factor osc
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 2
  push_cast
  have h : (line a : ℂ)^2 = 1 := by cases a <;> norm_num [line]
  calc
    _ = -(π : ℂ) * (line a : ℂ)^2 * y^2 * (π / bval a) := by
      unfold freq
      field_simp
      ring
    _ = _ := by rw [h,fp]; ring

theorem inputProd (s : κ → Bool) (x : κ → ℝ) :
    input s x = ∏ k, Complex.exp (-bval (s k) * x k ^ 2) := by
  unfold input osc energy diag
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_intCast,
    ← Finset.sum_neg_distrib,Finset.sum_div,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold bval
  ring

theorem outputProd (s : κ → Bool) (y : κ → ℝ) :
    output s y = ∏ k, (Real.exp (-π * y k^2) : ℂ) *
      osc ((line (s k) : ℝ)*y k*y k) := by
  unfold output energy diag
  rw [Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod,oscSum,Finset.prod_mul_distrib]

def root (s : κ → Bool) := ∏ k, factor (s k)

theorem rootSq (s : κ → Bool) :
    root s ^ 2 = ↑((Real.sqrt 2) ^ Fintype.card κ) * osc (-(inertia s : ℝ)/4) := by
  unfold root
  rw [← Finset.prod_pow]
  simp_rw [factorSq]
  rw [Finset.prod_mul_distrib,← oscSum,Finset.prod_const,Finset.card_univ,
    ← Finset.sum_div,Finset.sum_neg_distrib,sig_eq]
  simp [sig]

theorem rootNe (s : κ → Bool) : root s ≠ 0 := by
  intro h
  have hh := rootSq s
  rw [h,zero_pow (by decide : 2 ≠ 0)] at hh
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (oscNe _)) hh.symm

theorem integralDiag (s : κ → Bool) (y : κ → ℝ) :
    (∫ x : κ → ℝ, osc (-2 * diag s x y) * input s x) = root s * output s y := by
  let g := fun k (t : ℝ) => Complex.exp (Complex.I * freq (s k) (y k) * t) *
    Complex.exp (-bval (s k) * t^2)
  have e (x : κ → ℝ) : osc (-2 * diag s x y) * input s x = ∏ k, g k (x k) := by
    rw [inputProd]
    unfold g diag
    rw [Finset.prod_mul_distrib,Finset.mul_sum,oscSum]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    unfold osc freq
    push_cast
    congr 1
    ring
  simp_rw [e]
  rw [integral_fintype_prod_volume_eq_prod g,outputProd]
  unfold g root
  simp_rw [integrateLine,Finset.prod_mul_distrib]

/-- Only positivity and finiteness of the Haar scalar are needed. -/
theorem haar (E : (ι → ℝ) ≃L[ℝ] (κ → ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : (κ → ℝ) → ℂ, (∫ x, g (E x)) = c * ∫ x, g x := by
  obtain ⟨c,hc,he⟩ := LinearMap.exists_map_addHaar_eq_smul_addHaar
    E.toLinearEquiv.toLinearMap volume volume E.surjective
  have hn : c ≠ ⊤ := by
    intro ht
    let _ := E.isAddHaarMeasure_map volume
    have hf : Measure.map E volume (Metric.ball 0 1) < ⊤ := measure_ball_lt_top
    change Measure.map E volume = _ at he
    rw [he,Measure.smul_apply,smul_eq_mul,ht,ENNReal.top_mul
      (Metric.measure_ball_pos volume 0 (by norm_num : (0:ℝ) < 1)).ne'] at hf
    exact lt_irrefl _ hf
  refine ⟨c.toReal,ENNReal.toReal_pos hc.ne' hn,?_⟩
  intro g
  change Measure.map E.toHomeomorph.toMeasurableEquiv volume = _ at he
  have h := integral_map_equiv (μ := volume) E.toHomeomorph.toMeasurableEquiv g
  rw [he,integral_smul_measure] at h
  exact h.symm.trans (Complex.real_smul)

def Realizes (G : Matrix ι ι ℤ) (s : κ → Bool) (E : (ι → ℝ) ≃L[ℝ] (κ → ℝ)) : Prop :=
  ∀ (x : ι → ℝ) (n : ι → ℤ), (∑ i, x i * iz (G *ᵥ n) i) = diag s (E x) (E (iz n))

variable {s : κ → Bool} {E : (ι → ℝ) ≃L[ℝ] (κ → ℝ)}

theorem realize (h : Congruent G s) : ∃ E, Realizes G s E := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨(LinearEquiv.ofBijective C.mulVecLin hC).toContinuousLinearEquiv,?_⟩
  intro x n
  change (∑ i, x i * iz (G *ᵥ n) i) = diag s (C *ᵥ x) (C *ᵥ iz n)
  unfold diag
  simp only [iz,Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,he,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem realizeInt (h : Realizes G s E) (x n : ι → ℤ) :
    diag s (E (iz x)) (E (iz n)) = form G x n := by
  rw [← h]
  simp only [iz,Matrix.mulVec,dotProduct,form,Int.cast_sum,Int.cast_mul,Finset.mul_sum,mul_assoc]

def half (w : ι → ℤ) : ι → ℝ := (1/2 : ℝ) • iz w

theorem oscInt (m : ℤ) : osc m = ↑((-1 : ℝ) ^ m) := by
  unfold osc
  push_cast
  rw [show (π : ℂ) * m * Complex.I = (m : ℂ) * (π * Complex.I) by ring,
    Complex.exp_int_mul,Complex.exp_pi_mul_I]

/-- At a half-characteristic shift each primal summand has a common phase times a signed real number. -/
theorem shiftInput (h : Realizes G s E) (hG : G.IsSymm) (w : ι → ℤ)
    (hw : CharVec G w) (n : ι → ℤ) :
    ∃ r : ℝ, input s (E (half w + iz n)) = (r : ℂ) * osc (-(form G w w : ℝ)/8) := by
  obtain ⟨t,ht⟩ := hw n
  have ht' : (form G n n : ℝ) - form G n w = 2*(t : ℝ) := by exact_mod_cast ht
  have hh : iz (w + (2 : ℤ) • n) = (2 : ℝ) • (half w + iz n) := by
    ext i
    simp [iz,half]
    ring
  have H := realizeInt h (w + (2 : ℤ) • n) (w + (2 : ℤ) • n)
  rw [hh,map_smul,shiftFormula hG] at H
  have dbl (y : κ → ℝ) : diag s ((2:ℝ) • y) ((2:ℝ) • y) = 4 * diag s y y := by
    unfold diag
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [dbl] at H
  push_cast at H
  have he : -(diag s (E (half w + iz n)) (E (half w + iz n)))/2 =
      -(form G w w : ℝ)/8 + ((-(t+form G n w) : ℤ) : ℝ) := by
    push_cast
    linarith
  refine ⟨Real.exp (-(π/2) * energy (E (half w + iz n))) * (-1)^(-(t+form G n w)),?_⟩
  unfold input
  rw [he,oscAdd,oscInt,Complex.ofReal_mul]
  ring

theorem transformFormula (h : Realizes G s E) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, transform (input s ∘ E) (G *ᵥ n) =
      c * root s * output s (E (iz n)) := by
  obtain ⟨c,hc,hg⟩ := haar E
  refine ⟨c,hc,?_⟩
  intro n
  rw [mul_assoc,← integralDiag,← hg (fun z => osc (-2 * diag s z (E (iz n))) * input s z)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [Function.comp_apply]
  rw [oscFourier,← h]
  simp [iz,Finset.sum_neg_distrib]

/-- Reindexing the Fourier series by the integral Gram map gives exact cancellation with the translation character. -/
theorem cancel (h : Realizes G s E) (hG : G.IsSymm) (w : ι → ℤ)
    (hw : CharVec G w) (n : ι → ℤ) :
    output s (E (iz n)) * mFourier (G *ᵥ n) (tor (half w)) =
      (Real.exp (-π * energy (E (iz n))) : ℂ) := by
  obtain ⟨t,ht⟩ := hw n
  have he : 2 * ∑ i, half w i * iz (G *ᵥ n) i = (form G n w : ℝ) := by
    rw [formSymm hG n w,← realizeInt h,← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [half,Pi.smul_apply,smul_eq_mul]
    ring
  have hp : (form G n n : ℝ) + form G n w = 2 * ((t + form G n w : ℤ) : ℝ) := by
    have e : (form G n n : ℝ) - form G n w = 2*(t : ℝ) := by exact_mod_cast ht
    push_cast
    linarith
  unfold output
  rw [oscFourier,he,mul_assoc,← oscAdd,realizeInt h,hp,oscEven,mul_one]

/-- At the fixed Gaussian parameter, both series converge. The dual side is a strictly positive real multiple of the product of Gaussian factors. -/
theorem reciprocity [DecidableEq ι] (h : Realizes G s E) (hG : G.IsSymm)
    (hu : IsUnit G.det) (w : ι → ℤ) (hw : CharVec G w) :
    ∃ r d : ℝ, 0 < d ∧ (r : ℂ) * osc (-(form G w w : ℝ)/8) = d * root s := by
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  let e := Equiv.ofBijective G.mulVec
    ⟨Matrix.mulVec_injective_of_isUnit hu',Matrix.mulVec_surjective_iff_isUnit.mpr hu'⟩
  let f := input s ∘ E
  have hcont : Continuous f := by
    unfold f input osc energy diag
    fun_prop
  have hd := decay E f hcont (by
    intro x
    simp only [f,Function.comp_apply,input,norm_mul,oscNorm,mul_one,
      Complex.norm_of_nonneg (Real.exp_pos _).le])
  obtain ⟨c,hc,hf⟩ := transformFormula h
  have ne (m) : transform f m ≠ 0 := by
    obtain ⟨n,rfl⟩ := e.surjective m
    change transform (input s ∘ E) (G *ᵥ n) ≠ 0
    rw [hf]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (rootNe s))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (oscNe _))
  have summ : Summable (transform f) := by
    apply e.summable_iff.mp
    apply Summable.of_norm_bounded ((gridSummable E).mul_left ‖(c : ℂ) * root s‖)
    intro n
    change ‖transform (input s ∘ E) (G *ᵥ n)‖ ≤ _
    rw [hf,norm_mul]
    simp only [output,norm_mul,oscNorm,mul_one,Complex.norm_of_nonneg (Real.exp_pos _).le,le_refl]
  have pos := (gridSummable E).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  choose a ha using shiftInput h hG w hw
  let D := ∑' n, Real.exp (-π * energy (E (iz n)))
  refine ⟨∑' n, a n, c*D, mul_pos hc pos,?_⟩
  have H := poisson f hd ne summ (half w)
  rw [← e.tsum_eq (fun m => transform f m * mFourier m (tor (half w)))] at H
  calc
    _ = ∑' n, f (half w + iz n) := by
      rw [Complex.ofReal_tsum,← tsum_mul_right]
      exact tsum_congr fun n => (ha n).symm
    _ = _ := H
    _ = (c : ℂ) * root s * (D : ℂ) := by
      unfold D
      rw [Complex.ofReal_tsum,← tsum_mul_left]
      apply tsum_congr
      intro n
      change transform (input s ∘ E) (G *ᵥ n) * mFourier (G *ᵥ n) (tor (half w)) = _
      rw [hf,mul_assoc,cancel h hG w hw]
    _ = _ := by rw [Complex.ofReal_mul]; ring

/-- Square and normalize by the positive modulus. Equality of the resulting eighth roots is equality in ZMod 8. -/
theorem phase (s : κ → Bool) (m : ℤ) (r d : ℝ) (hd : 0 < d)
    (he : (r : ℂ) * osc (-(m : ℝ)/8) = d * root s) :
    (inertia s : Oct) = (m : Oct) := by
  have sq (x : ℝ) : osc (-x/8)^2 = osc (-x/4) := by
    rw [pow_two,← oscAdd]
    congr 1
    ring
  have hh := congrArg (fun x : ℂ => x^2) he
  rw [mul_pow,mul_pow,sq,rootSq,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_mul] at hh
  let A := d^2 * Real.sqrt 2 ^ Fintype.card κ
  have hp : 0 < A := by unfold A; positivity
  have hn := congrArg norm hh
  rw [norm_mul,norm_mul,oscNorm,oscNorm,mul_one,mul_one,
    Complex.norm_of_nonneg (sq_nonneg r),Complex.norm_of_nonneg hp.le] at hn
  rw [hn] at hh
  have hosc := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') hh
  have hone : osc (-(m : ℝ)/4 + (inertia s : ℝ)/4) = 1 := by
    rw [oscAdd,hosc,← oscAdd]
    ring_nf
    simp [osc]
  obtain ⟨n,hn'⟩ := Complex.exp_eq_one_iff.mp hone
  have hi := congrArg Complex.im hn'
  simp at hi
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr
  refine ⟨-n,?_⟩
  apply Int.cast_injective (α := ℝ)
  push_cast
  apply mul_left_cancel₀ Real.pi_pos.ne'
  linarith

end Gaussian

theorem matrixLaw : MatrixLaw := by
  intro ι _ _ G hs hu w hw κ _ s hc
  obtain ⟨E,hE⟩ := Gaussian.realize hc
  obtain ⟨r,d,hd,he⟩ := Gaussian.reciprocity hE hs hu w hw
  exact Gaussian.phase s _ r d hd he

theorem vanDerBlij : R09Trace80.VanDerBlij := comparison matrixLaw

end
end R09Blij83
#check R09Blij83.nonzero
#print R09Blij83.nonzero
#print axioms R09Blij83.nonzero
#check R09Blij83.fullBasis
#print R09Blij83.fullBasis
#print axioms R09Blij83.fullBasis
#check R09Blij83.combine_injective
#print R09Blij83.combine_injective
#print axioms R09Blij83.combine_injective
#check R09Blij83.basisMem
#print R09Blij83.basisMem
#print axioms R09Blij83.basisMem
#check R09Blij83.integralGram
#print R09Blij83.integralGram
#print axioms R09Blij83.integralGram
#check R09Blij83.sumTrace
#print R09Blij83.sumTrace
#print axioms R09Blij83.sumTrace
#check R09Blij83.traceForm
#print R09Blij83.traceForm
#print axioms R09Blij83.traceForm
#check R09Blij83.represent
#print R09Blij83.represent
#print axioms R09Blij83.represent
#check R09Blij83.unimodular
#print R09Blij83.unimodular
#print axioms R09Blij83.unimodular
#check R09Blij83.translate
#print R09Blij83.translate
#print axioms R09Blij83.translate
#check R09Blij83.allPlaces
#print R09Blij83.allPlaces
#print axioms R09Blij83.allPlaces
#check R09Blij83.splitTrace
#print R09Blij83.splitTrace
#print axioms R09Blij83.splitTrace
#check R09Blij83.sig_eq
#print R09Blij83.sig_eq
#print axioms R09Blij83.sig_eq
#check R09Blij83.planeMatrix
#print R09Blij83.planeMatrix
#print axioms R09Blij83.planeMatrix
#check R09Blij83.twoLines
#print R09Blij83.twoLines
#print axioms R09Blij83.twoLines
#check R09Blij83.inertia_signs
#print R09Blij83.inertia_signs
#print axioms R09Blij83.inertia_signs
#check R09Blij83.linesCard
#print R09Blij83.linesCard
#print axioms R09Blij83.linesCard
#check R09Blij83.congruenceOfRows
#print R09Blij83.congruenceOfRows
#print axioms R09Blij83.congruenceOfRows
#check R09Blij83.oneLine
#print R09Blij83.oneLine
#print axioms R09Blij83.oneLine
#check R09Blij83.realComparison
#print R09Blij83.realComparison
#print axioms R09Blij83.realComparison
#check R09Blij83.comparison
#print R09Blij83.comparison
#print axioms R09Blij83.comparison
#check R09Blij83.formSymm
#print R09Blij83.formSymm
#print axioms R09Blij83.formSymm
#check R09Blij83.shiftFormula
#print R09Blij83.shiftFormula
#print axioms R09Blij83.shiftFormula
#check R09Blij83.shift
#print R09Blij83.shift
#print axioms R09Blij83.shift
#check R09Blij83.Gaussian.unfoldBox
#print R09Blij83.Gaussian.unfoldBox
#print axioms R09Blij83.Gaussian.unfoldBox
#check R09Blij83.Gaussian.tor_zero
#print R09Blij83.Gaussian.tor_zero
#print axioms R09Blij83.Gaussian.tor_zero
#check R09Blij83.Gaussian.tor_add
#print R09Blij83.Gaussian.tor_add
#print axioms R09Blij83.Gaussian.tor_add
#check R09Blij83.Gaussian.periodize
#print R09Blij83.Gaussian.periodize
#print axioms R09Blij83.Gaussian.periodize
#check R09Blij83.Gaussian.poisson
#print R09Blij83.Gaussian.poisson
#print axioms R09Blij83.Gaussian.poisson
#check R09Blij83.Gaussian.summableGrid
#print R09Blij83.Gaussian.summableGrid
#print axioms R09Blij83.Gaussian.summableGrid
#check R09Blij83.Gaussian.en
#print R09Blij83.Gaussian.en
#print axioms R09Blij83.Gaussian.en
#check R09Blij83.Gaussian.major
#print R09Blij83.Gaussian.major
#print axioms R09Blij83.Gaussian.major
#check R09Blij83.Gaussian.decay
#print R09Blij83.Gaussian.decay
#print axioms R09Blij83.Gaussian.decay
#check R09Blij83.Gaussian.gridSummable
#print R09Blij83.Gaussian.gridSummable
#print axioms R09Blij83.Gaussian.gridSummable
#check R09Blij83.Gaussian.oscAdd
#print R09Blij83.Gaussian.oscAdd
#print axioms R09Blij83.Gaussian.oscAdd
#check R09Blij83.Gaussian.oscNorm
#print R09Blij83.Gaussian.oscNorm
#print axioms R09Blij83.Gaussian.oscNorm
#check R09Blij83.Gaussian.oscNe
#print R09Blij83.Gaussian.oscNe
#print axioms R09Blij83.Gaussian.oscNe
#check R09Blij83.Gaussian.oscEven
#print R09Blij83.Gaussian.oscEven
#print axioms R09Blij83.Gaussian.oscEven
#check R09Blij83.Gaussian.oscSum
#print R09Blij83.Gaussian.oscSum
#print axioms R09Blij83.Gaussian.oscSum
#check R09Blij83.Gaussian.oscFourier
#print R09Blij83.Gaussian.oscFourier
#print axioms R09Blij83.Gaussian.oscFourier
#check R09Blij83.Gaussian.bpos
#print R09Blij83.Gaussian.bpos
#print axioms R09Blij83.Gaussian.bpos
#check R09Blij83.Gaussian.bne
#print R09Blij83.Gaussian.bne
#print axioms R09Blij83.Gaussian.bne
#check R09Blij83.Gaussian.fp
#print R09Blij83.Gaussian.fp
#print axioms R09Blij83.Gaussian.fp
#check R09Blij83.Gaussian.factorSq
#print R09Blij83.Gaussian.factorSq
#print axioms R09Blij83.Gaussian.factorSq
#check R09Blij83.Gaussian.integrateLine
#print R09Blij83.Gaussian.integrateLine
#print axioms R09Blij83.Gaussian.integrateLine
#check R09Blij83.Gaussian.inputProd
#print R09Blij83.Gaussian.inputProd
#print axioms R09Blij83.Gaussian.inputProd
#check R09Blij83.Gaussian.outputProd
#print R09Blij83.Gaussian.outputProd
#print axioms R09Blij83.Gaussian.outputProd
#check R09Blij83.Gaussian.rootSq
#print R09Blij83.Gaussian.rootSq
#print axioms R09Blij83.Gaussian.rootSq
#check R09Blij83.Gaussian.rootNe
#print R09Blij83.Gaussian.rootNe
#print axioms R09Blij83.Gaussian.rootNe
#check R09Blij83.Gaussian.integralDiag
#print R09Blij83.Gaussian.integralDiag
#print axioms R09Blij83.Gaussian.integralDiag
#check R09Blij83.Gaussian.haar
#print R09Blij83.Gaussian.haar
#print axioms R09Blij83.Gaussian.haar
#check R09Blij83.Gaussian.realize
#print R09Blij83.Gaussian.realize
#print axioms R09Blij83.Gaussian.realize
#check R09Blij83.Gaussian.realizeInt
#print R09Blij83.Gaussian.realizeInt
#print axioms R09Blij83.Gaussian.realizeInt
#check R09Blij83.Gaussian.oscInt
#print R09Blij83.Gaussian.oscInt
#print axioms R09Blij83.Gaussian.oscInt
#check R09Blij83.Gaussian.shiftInput
#print R09Blij83.Gaussian.shiftInput
#print axioms R09Blij83.Gaussian.shiftInput
#check R09Blij83.Gaussian.transformFormula
#print R09Blij83.Gaussian.transformFormula
#print axioms R09Blij83.Gaussian.transformFormula
#check R09Blij83.Gaussian.cancel
#print R09Blij83.Gaussian.cancel
#print axioms R09Blij83.Gaussian.cancel
#check R09Blij83.Gaussian.reciprocity
#print R09Blij83.Gaussian.reciprocity
#print axioms R09Blij83.Gaussian.reciprocity
#check R09Blij83.Gaussian.phase
#print R09Blij83.Gaussian.phase
#print axioms R09Blij83.Gaussian.phase
#check R09Blij83.matrixLaw
#print R09Blij83.matrixLaw
#print axioms R09Blij83.matrixLaw
#check R09Blij83.vanDerBlij
#print R09Blij83.vanDerBlij
#print axioms R09Blij83.vanDerBlij
