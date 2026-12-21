import R27Connected71Freeze

/-! Relative algebraic closure on the actual ratio chart and its generic curve. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 Polynomial IntermediateField
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Extension.op Extension.sep
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 2400

namespace R27Connected71
local notation "F" => R27Pencil59.K
variable {f : R} {Y : Seat59.Fixed f}

section Field
local instance : Algebra ℚ T := RatFunc.instAlgebraOfPolynomial ℚ ℚ
variable (p : R27Transverse67.Pair Y)

/-- A genuine affine line with two distinct finite readings. -/
theorem line :
    ∃ l : R →ₐ[ℚ] ℚ[X], l p.V ≠ 0 ∧
      Transcendental ℚ (rationalInc (l (Comparison.U p)) / rationalInc (l p.V)) := by
  let U := Comparison.U p
  have point {A : R} (h : A ≠ 0) : ∃ a, MvPolynomial.eval a A ≠ 0 := by
    by_contra! no
    exact h (MvPolynomial.funext fun a => (no a).trans (map_zero _).symm)
  obtain ⟨a,ha⟩ := point p.vn
  let c := MvPolynomial.eval a U / MvPolynomial.eval a p.V
  have ne : U - MvPolynomial.C c * p.V ≠ 0 := by
    intro e
    apply p.trans
    have val : p.q = algebraMap ℚ F c := by
      change inc U / inc p.V = _
      rw [sub_eq_zero.mp e,map_mul,mul_div_cancel_right₀ _ p.denomNe,
        IsScalarTower.algebraMap_apply ℚ R F]
      rfl
    rw [val]
    exact isAlgebraic_algebraMap _
  obtain ⟨b,hb⟩ := point (mul_ne_zero p.vn ne)
  rw [map_mul,map_sub,map_mul,MvPolynomial.eval_C] at hb
  let l : R →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval (fun i => C (a i) + X * C (b i - a i))
  have ev (r : ℚ) (A : R) :
      (l A).eval r = MvPolynomial.eval (fun i => a i + r * (b i - a i)) A := by
    induction A using MvPolynomial.induction_on with
    | C d => simp [l]
    | add x y hx hy => rw [map_add,eval_add,hx,hy,map_add]
    | mul_X x i hx => rw [map_mul,eval_mul,hx,map_mul]; simp [l]
  have e0 (A : R) : (l A).eval 0 = MvPolynomial.eval a A := by simpa using ev 0 A
  have e1 (A : R) : (l A).eval 1 = MvPolynomial.eval b A := by simpa using ev 1 A
  have nz : l p.V ≠ 0 := fun h => ha (by rw [← e0,h,eval_zero])
  refine ⟨l,nz,RatFunc.transcendental_of_ne_C _ ?_⟩
  rintro ⟨d,hd⟩
  have k : l U = C d * l p.V := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul,RatFunc.algebraMap_C]
    exact (div_eq_iff (RatFunc.algebraMap_ne_zero nz)).mp hd
  have dc : c = d := (div_eq_iff ha).mpr (by rw [← e0,← e0,k,eval_mul,eval_C])
  apply hb
  rw [dc,← e1,← e1,k,eval_mul,eval_C,sub_self,mul_zero]

/-- Clear the actual patch denominators before restricting. -/
theorem specialize : Nonempty (p.patch →+* T) := by
  obtain ⟨l,nv,tr⟩ := line p
  let s := rationalInc.comp l.toRingHom
  have sv : s p.V ≠ 0 := RatFunc.algebraMap_ne_zero nv
  have good (d : p.denom) : IsUnit (s d.val) := by
    obtain ⟨k,H,nh,e⟩ := d.property
    let A := Localization.Away p.V
    let j := algebraMap R A
    let h : IsUnit (inc p.V) := isUnit_iff_ne_zero.mpr p.denomNe
    let g : A →+* F := IsLocalization.Away.lift p.V h
    let r : A →+* T := IsLocalization.Away.lift p.V (isUnit_iff_ne_zero.mpr sv)
    have gi : Function.Injective g := by
      apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers p.V) A g
      intro a ha
      have eq : g (j a) = inc a := IsLocalization.Away.lift_eq _ _ _
      rw [inc_injective (eq.symm.trans (ha.trans (map_zero inc).symm)),map_zero]
    let u := IsLocalization.Away.invSelf (S := A) p.V
    have vu : j p.V * u = 1 := IsLocalization.Away.mul_invSelf _
    let a := j (Comparison.U p) * u
    let φ := eval₂RingHom (j.comp MvPolynomial.C) a
    have formula {L : Type} [Field L] [Algebra ℚ L] (w : A →+* L) (v : R →+* L)
        (onR : ∀ x, w (j x) = v x) (n : v p.V ≠ 0) :
        w.comp φ = (aeval (R := ℚ) (v (Comparison.U p) / v p.V)).toRingHom := by
      apply R27Smooth62.polyEq
      change w (φ X) = aeval _ X
      rw [aeval_X,show φ X = a from eval₂_X _ _,show a = _ from rfl,map_mul,onR]
      apply (eq_div_iff n).mpr
      have m := congrArg w vu
      rw [map_mul,onR,map_one] at m
      rw [mul_assoc,mul_comm (w _),m,mul_one]
    have im (x : R) : g (j x) = inc x := IsLocalization.Away.lift_eq _ _ _
    have res (x : R) : r (j x) = s x := IsLocalization.Away.lift_eq _ _ _
    have eq : j d.val = j p.V ^ k * φ H := by
      apply gi
      rw [im,map_mul,map_pow,im,e]
      exact congrArg (inc p.V ^ k * ·) (DFunLike.congr_fun (formula g inc im p.denomNe) H).symm
    have sn : r (φ H) ≠ 0 := by
      change (r.comp φ) H ≠ 0
      rw [formula r s res sv]
      exact (map_ne_zero_iff _ (transcendental_iff_injective.mp tr)).mpr nh
    rw [← res,eq,map_mul,map_pow,res]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ sv) sn)
  exact ⟨IsLocalization.lift good⟩

theorem through {A B L : Type} [CommRing A] [CommRing B] [CommRing L]
    (i : A →+* L) (hi : Function.Injective i) (g : B →+* L)
    (cover : ∀ b, ∃ a, i a = g b) : ∃ u : B →+* A, i.comp u = g := by
  let e := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  let k := g.codRestrict i.range cover
  exact ⟨e.symm.toRingHom.comp k,RingHom.ext fun b =>
    congrArg Subtype.val (e.apply_symm_apply (k b))⟩

theorem rangeEmbed (t : F) (tr : Transcendental ℚ t) (z : F) :
    z ∈ ℚ⟮t⟯ ↔ ∃ w, Connected.embed t tr w = z := by
  constructor
  · intro hz
    obtain ⟨a,b,e⟩ := (mem_adjoin_simple_iff ℚ _).mp hz
    exact ⟨rationalInc a / rationalInc b,by rw [map_div₀,Connected.embedEq,Connected.embedEq,e]⟩
  rintro ⟨w,rfl⟩
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective ℚ[X] w
  exact (mem_adjoin_simple_iff ℚ _).mpr ⟨a,b,by rw [← e,map_div₀,Connected.embedEq,Connected.embedEq]⟩

abbrev base := ℚ⟮p.q⟯
abbrev constants := (algebraicClosure (base p) F).restrictScalars ℚ

/-- The full algebraic constant field sits inside the localization. Hence
even though the plane field cannot specialize, this entire field can. -/
theorem restrictConstants : Nonempty (constants p →ₐ[ℚ] T) := by
  have unit (d : p.denom) : IsUnit (inc d.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inc_injective).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (p.denomRegular d.property)))
  let i : p.patch →+* F := IsLocalization.lift unit
  have res (a : R) : i (p.restrict a) = inc a := IsLocalization.lift_eq unit _
  have hi : Function.Injective i := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := p.denom) _ i
    intro x hx
    change i (p.restrict x) = 0 at hx
    rw [res] at hx
    rw [inc_injective (hx.trans (map_zero inc).symm),map_zero]
  have ev : i.comp (Comparison.poly p) = (aeval (R := ℚ) p.q).toRingHom := by
    rw [← Comparison.rawPoly,Comparison.formula]
    apply R27Smooth62.polyEq
    change eval₂ _ _ X = aeval p.q X
    rw [eval₂_X,aeval_X]
    exact congrArg₂ (· / ·) (res _) (res _)
  let j : T →+* p.patch := IsLocalization.lift (M := ℚ[X]⁰) (g := Comparison.poly p)
    (fun d => Comparison.regular p _ (mem_nonZeroDivisors_iff_ne_zero.mp d.property))
  have ij : i.comp j = Connected.embed p.q p.trans := by
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    apply RingHom.ext
    intro a
    have eq : j (rationalInc a) = Comparison.poly p a :=
      IsLocalization.lift_eq (M := ℚ[X]⁰) (g := Comparison.poly p)
        (fun d => Comparison.regular p _ (mem_nonZeroDivisors_iff_ne_zero.mp d.property)) a
    change i (j (rationalInc a)) = Connected.embed p.q p.trans (rationalInc a)
    rw [eq,Connected.embedEq]
    exact DFunLike.congr_fun ev a
  obtain ⟨k,hk⟩ := through i hi (base p).toSubfield.subtype (by
    intro a
    obtain ⟨w,hw⟩ := (rangeEmbed p.q p.trans a.val).mp a.property
    exact ⟨j w,(DFunLike.congr_fun ij w).trans hw⟩)
  let _ := i.toAlgebra
  let _ := k.toAlgebra
  have : IsScalarTower R p.patch F := IsScalarTower.of_algebraMap_eq fun a => (res a).symm
  have : IsScalarTower (base p) p.patch F := IsScalarTower.of_algebraMap_eq' hk.symm
  have := IsFractionRing.isFractionRing_of_isLocalization p.denom p.patch F p.denomRegular
  have := IsLocalization.isDomain_of_le_nonZeroDivisors p.patch p.denomRegular
  have := isIntegrallyClosed_of_isLocalization p.patch p.denom p.denomRegular
  obtain ⟨e,_⟩ := through i hi (constants p).toSubfield.subtype (by
    intro a
    have ha : IsAlgebraic (base p) a.val := mem_algebraicClosure_iff.mp a.property
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (ha.isIntegral.tower_top (A := p.patch)))
  obtain ⟨l⟩ := specialize p
  exact ⟨(l.comp e).toRatAlgHom⟩

theorem generator :
    ∃ t : F, Transcendental ℚ t ∧ constants p = ℚ⟮t⟯ := by
  obtain ⟨g⟩ := restrictConstants p
  have mq : p.q ∈ constants p := mem_algebraicClosure_iff.mpr
    (isAlgebraic_algebraMap (R := base p) (A := F) (⟨p.q,mem_adjoin_simple_self _ _⟩ : base p))
  let w := RatFunc.Luroth.generator g.fieldRange
  have eq : g.fieldRange = ℚ⟮w⟯ := RatFunc.Luroth.eq_adjoin_generator
  obtain ⟨b,hb⟩ := AlgHom.mem_fieldRange.mp
    (show w ∈ g.fieldRange from eq.symm ▸ mem_adjoin_simple_self _ _)
  have same : constants p = ℚ⟮b.val⟯ := by
    refine le_antisymm (fun x hx => ?_) (adjoin_simple_le_iff.mpr b.property)
    let a : constants p := ⟨x,hx⟩
    have m : g a ∈ ℚ⟮w⟯ := eq ▸ (AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩)
    obtain ⟨l,r,e⟩ := (mem_adjoin_simple_iff ℚ _).mp m
    have k : a = aeval b l / aeval b r := g.injective (by
      change g a = g (aeval b l / aeval b r)
      rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,hb,e])
    refine (mem_adjoin_simple_iff ℚ _).mpr ⟨l,r,?_⟩
    change (constants p).val a = aeval ((constants p).val b) l / aeval ((constants p).val b) r
    rw [k,map_div₀,aeval_algHom_apply,aeval_algHom_apply]
  refine ⟨b.val,fun alg => p.trans ?_,same⟩
  rw [same] at mq
  obtain ⟨a,c,e⟩ := (mem_adjoin_simple_iff ℚ _).mp mq
  rw [e]
  have algAt (H : ℚ[X]) : IsAlgebraic ℚ (aeval b.val H) := by
    apply mem_algebraicClosure_iff.mp
    apply algebra_adjoin_le_adjoin ℚ {b.val} |>.trans (adjoin_simple_le_iff.mpr
      (mem_algebraicClosure_iff.mpr alg))
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨H,rfl⟩
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ F).div_mem
    (mem_algebraicClosure_iff.mpr (algAt a)) (mem_algebraicClosure_iff.mpr (algAt c)))

/-- Every endomorphism of the rational function field is finite, with its
actual scalar action. -/
theorem finiteEnd (σ : T →+* T) : σ.Finite := by
  let w := σ (rationalInc X)
  have nc : ¬ ∃ c, w = RatFunc.C c := by
    rintro ⟨c,hc⟩
    have e : rationalInc X = rationalInc (C c) := σ.injective (by
      rw [RatFunc.algebraMap_C]
      exact hc.trans (DFunLike.congr_fun (RingHom.ext_rat (σ.comp RatFunc.C) RatFunc.C) c).symm)
    have := congrArg natDegree (RatFunc.algebraMap_injective ℚ e)
    simp at this
  have : Algebra.EssFiniteType ℚ T := by
    rw [← RingHom.essFiniteType_algebraMap,IsScalarTower.algebraMap_eq ℚ ℚ[X] T]
    exact (RingHom.essFiniteType_algebraMap.mpr (inferInstance : Algebra.EssFiniteType ℚ ℚ[X])).comp
      (RingHom.essFiniteType_algebraMap.mpr (Algebra.EssFiniteType.of_isLocalization T ℚ[X]⁰))
  have : IsScalarTower ℚ ℚ⟮w⟯ T := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.EssFiniteType.of_comp ℚ ℚ⟮w⟯ T
  have := RatFunc.isAlgebraic_adjoin_simple_X' w nc
  have fin : (algebraMap ℚ⟮w⟯ T).Finite :=
    RingHom.finite_algebraMap.mpr Algebra.finite_of_essFiniteType_of_isAlgebraic
  have le : ℚ⟮w⟯ ≤ σ.toRatAlgHom.fieldRange :=
    adjoin_simple_le_iff.mpr (AlgHom.mem_fieldRange.mpr ⟨rationalInc X,rfl⟩)
  obtain ⟨_,eq⟩ := through σ σ.injective (algebraMap ℚ⟮w⟯ T)
    (fun b => AlgHom.mem_fieldRange.mp (le b.property))
  exact RingHom.Finite.of_comp_finite (eq.symm ▸ fin)

theorem fieldComparison : Lock.Generic := by
  intro f Y a
  obtain ⟨t,tr,h⟩ := generator a
  obtain ⟨σ,eq⟩ := through (Connected.embed t tr) (RingHom.injective _) (Connected.embed a.q a.trans)
    (by
      intro w
      apply (rangeEmbed t tr _).mp
      rw [← h]
      have hb := (rangeEmbed a.q a.trans _).mpr ⟨w,rfl⟩
      exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (R := base a) (A := F) (⟨_,hb⟩ : base a)))
  refine ⟨t,tr,σ,finiteEnd σ,?_,fun x => ?_,eq⟩
  · exact (DFunLike.congr_fun eq (rationalInc X)).trans
      ((Connected.embedEq a.q a.trans X).trans (aeval_X _))
  rw [← h]
  exact mem_algebraicClosure_iff.symm

end Field

section Curve
variable (P : Extension Y) (u : Y.G.X ⟶ P.T)
local notation "L" => genericLeaf P u
local notation "l" => pullback.fst u (eta P)
local notation "r" => pullback.snd u (eta P)

theorem proper : IsProper u := by
  have : IsProper (u ≫ P.π) := (R27Smooth62.ratUnique (u ≫ P.π) Y.G.π).symm ▸ Y.G.proper
  exact IsProper.of_comp u P.π

theorem projected : IsPreimmersion l ∧ Flat l := by
  have : IsPreimmersion (spMap rationalInc) := IsPreimmersion.of_isLocalization ℚ[X]⁰
  have : IsPreimmersion (eta P) := IsPreimmersion.comp _ _
  have : Flat (spMap rationalInc) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T ℚ[X]⁰))
  have : Flat (eta P) := Flat.comp _ _
  exact ⟨inferInstance,inferInstance⟩

theorem atGeneric {t : F} (tr : Transcendental ℚ t)
    (gen : spMap inc ≫ Y.G.base.ι ≫ u = spMap (aeval (R := ℚ) t).toRingHom ≫ P.chart) :
    ∃ w : sp F ⟶ L, w ≫ l = spMap inc ≫ Y.G.base.ι ∧
      w ≫ r = spMap (Connected.embed t tr) ∧
      ∀ x : L, w (⊥ : PrimeSpectrum F) ⤳ x := by
  have e : (spMap inc ≫ Y.G.base.ι) ≫ u = spMap (Connected.embed t tr) ≫ eta P := by
    erw [Category.assoc,gen,R27Transverse67.eta,← Category.assoc,Chart.specComp,
      show (Connected.embed t tr).comp rationalInc = (aeval (R := ℚ) t).toRingHom from
        RingHom.ext (Connected.embedEq t tr)]
  let w := pullback.lift _ _ e
  have left : w ≫ l = spMap inc ≫ Y.G.base.ι := pullback.lift_fst _ _ _
  let j : sp R ⟶ Y.G.X := Y.G.base.ι
  have op : IsOpenImmersion j := Y.G.base.openPlane
  have dom : IsDominant j :=
    ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := Chart.dominant inc inc_injective
  have dl : IsDominant (w ≫ l) := by rw [left]; exact inferInstanceAs (IsDominant (spMap inc ≫ j))
  have := (projected P u).1
  refine ⟨w,left,pullback.lift_snd _ _ _,fun x => ?_⟩
  apply (l).isEmbedding.isInducing.specializes_iff.mp
  apply specializes_iff_mem_closure.mpr
  refine closure_mono ?_ (dl.denseRange (l x))
  rintro y ⟨z,rfl⟩
  rw [show z = (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]
  exact Set.mem_singleton _

theorem aboveGeneric (x : L) : ¬ IsClosed ({l x} : Set Y.G.X) := by
  intro h
  have := proper P u
  have c := u.isClosedMap _ h
  have bot (z : PrimeSpectrum T) : PrimeSpectrum.comap rationalInc z = ⊥ := by
    rw [show z = ⊥ from Subsingleton.elim _ _]
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
    exact Ideal.comap_bot_of_injective _ (RatFunc.algebraMap_injective ℚ)
  have eq : u (l x) = P.chart (⊥ : PrimeSpectrum ℚ[X]) := by
    rw [← Scheme.Hom.comp_apply,pullback.condition]
    exact congrArg P.chart (bot (r x))
  rw [Set.image_singleton,eq] at c
  have e := c.preimage P.chart.continuous
  have pre : P.chart ⁻¹' {P.chart (⊥ : PrimeSpectrum ℚ[X])} = {(⊥ : PrimeSpectrum ℚ[X])} := by
    ext y
    exact P.chart.isOpenEmbedding.injective.eq_iff
  rw [pre] at e
  change IsClosed ({⊥} : Set (PrimeSpectrum ℚ[X])) at e
  have all := e.closure_eq
  rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot] at all
  obtain ⟨J,n,m⟩ := Ring.not_isField_iff_exists_prime.mp (Polynomial.not_isField ℚ)
  have mem : (⟨J,m⟩ : PrimeSpectrum ℚ[X]) ∈ ({⊥} : Set (PrimeSpectrum ℚ[X])) :=
    by rw [← all]; trivial
  exact n (congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp mem))

/-- Use the actual local action, excluding the generic point by density
of the smooth locus. No smoothness hypothesis on the second map. -/
theorem smoothAt {t : F} (tr : Transcendental ℚ t)
    (gen : spMap inc ≫ Y.G.base.ι ≫ u = spMap (aeval (R := ℚ) t).toRingHom ≫ P.chart) :
    Smooth r := by
  have := proper P u
  have : IsProper r := inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace r
  obtain ⟨emb,flat⟩ := projected P u
  obtain ⟨w,_,_,spec⟩ := atGeneric P u tr gen
  have gp : IsGenericPoint (w (⊥ : PrimeSpectrum F)) Set.univ :=
    isGenericPoint_def.mpr (Set.eq_univ_of_forall fun x => (spec x).mem_closure)
  have red := Plane.reduced l
  have integ : AlgebraicGeometry.IsIntegral L :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨(irreducibleSpace_def _).mpr gp.isIrreducible,red⟩
  have dense := Scheme.Hom.dense_smoothLocus_of_perfectField r
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro z
  by_contra hz
  obtain ⟨x,hx,cl⟩ := (r).smoothLocus.isOpen.isClosed_compl.exists_closed_singleton ⟨z,hz⟩
  apply hx
  apply Scheme.Hom.mem_smoothLocus.mpr
  have ne : ¬closure ({l x} : Set Y.G.X) ⊆ {l x} := fun le =>
    aboveGeneric P u x ((le.antisymm subset_closure) ▸ isClosed_closure)
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp ne
  have sp := specializes_iff_mem_closure.mpr hy
  have lt : y < l x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun le =>
    ny ((Scheme.le_iff_specializes.mp le).antisymm sp).eq
  have up : Order.coheight (l x) ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) y))
  have lo : Order.coheight (l x) ≠ 0 := by
    intro zero
    obtain ⟨a,ha⟩ := dense.nonempty
    have e := (Order.coheight_eq_zero.mp zero) (Scheme.le_iff_specializes.mpr
      ((spec x).map (l).continuous))
    have sx := (l).isEmbedding.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp e)
    exact hx ((sx.trans (spec a)).mem_open (r).smoothLocus.isOpen ha)
  have dim : ringKrullDim (O (l x)) = 1 := (ringKrullDim_stalk_eq_coheight _).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (up.antisymm (Order.one_le_iff_ne_zero.mpr lo)))
  let h := ((l).stalkMap x).hom
  let _ := h.toAlgebra
  have : Module.Flat (O (l x)) (O x) := Flat.stalkMap l x
  have : IsLocalHom (algebraMap (O (l x)) (O x)) :=
    inferInstanceAs (IsLocalHom ((l).stalkMap x).hom)
  have : Module.FaithfullyFlat (O (l x)) (O x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let iso : O (l x) ≃+* O x := RingEquiv.ofBijective h
    ⟨RingHom.FaithfullyFlat.injective (f := h) this,SurjectiveOnStalks.stalkMap_surjective l x⟩
  have := Extension.regularSurface Y (l x)
  have := IsRegularLocalRing.of_ringEquiv iso
  have dm : ringKrullDim (O x) = 1 := (ringKrullDim_eq_of_ringEquiv iso).symm.trans dim
  let e := R27Smooth62.baseIso T (r x)
  let k := (e.hom ≫ (r).stalkMap x).hom
  let _ := k.toAlgebra
  have eft : Algebra.EssFiniteType T (O x) :=
    (RingHom.FiniteType.of_surjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).surjective).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap r x)
  have := LocallyOfFiniteType.jacobsonSpace r
  have := isClosed_singleton_iff_locallyOfFiniteType.mp cl
  have fin : Module.Finite T (IsLocalRing.ResidueField (O x)) := by
    have g : IsFinite ((L).fromSpecResidueField x ≫ r) :=
      isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
    have act : e.hom ≫ (r).stalkMap x ≫ (L).residue x =
        Spec.preimage ((L).fromSpecResidueField x ≫ r) := by
      apply Spec.map_injective
      rw [Spec.map_preimage,Spec.map_comp,Spec.map_comp,R27Smooth62.baseSpec,Category.assoc,
        Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.fromSpecResidueField,Category.assoc]
    have hf : (Spec.preimage ((L).fromSpecResidueField x ≫ r)).hom.Finite := by
      apply (IsFinite.SpecMap_iff _).mp
      rwa [Spec.map_preimage]
    rw [← act] at hf
    exact hf
  have sm : k.FormallySmooth := R27Local62.regular T (O x) dm
  have back : e.inv.hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
  have eq : k.comp e.inv.hom = ((r).stalkMap x).hom :=
    congrArg CommRingCat.Hom.hom (e.inv_hom_id_assoc ((r).stalkMap x))
  rw [← eq]
  exact back.comp sm

theorem smooth : Lock.SmoothGoal := by
  intro f Y Q v t tr h
  exact smoothAt Q v tr h

/-- The algebraic closure condition passes through the chosen embedding
of T. Every algebraic element over its image is already in that image. -/
theorem fieldClosed (p : R27Transverse67.Pair Y) (t : F) (tr : Transcendental ℚ t)
    (eq : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮t⟯) :
    letI := (Connected.embed t tr).toAlgebra
    ∀ z : F, IsAlgebraic T z → ∃ c, Connected.embed t tr c = z := by
  let i := Connected.embed t tr
  let _ := i.toAlgebra
  obtain ⟨k,hk⟩ := through i i.injective (algebraMap (base p) F) (by
    intro a
    apply (rangeEmbed t tr _).mp
    exact (eq _).mp (isAlgebraic_algebraMap a))
  let _ := k.toAlgebra
  have : IsScalarTower (base p) T F := IsScalarTower.of_algebraMap_eq' hk.symm
  have alg : Algebra.IsAlgebraic (base p) T := by
    apply Algebra.isAlgebraic_def.mpr
    intro z
    apply (isAlgebraic_algebraMap_iff i.injective).mp
    exact (eq _).mpr ((rangeEmbed t tr _).mpr ⟨z,rfl⟩)
  have int := Algebra.IsAlgebraic.isIntegral (K := base p) (A := T)
  have cl (z : F) (hz : IsAlgebraic T z) : ∃ c : T, algebraMap T F c = z := by
    apply (rangeEmbed t tr z).mp
    apply (eq _).mp
    exact (isIntegral_trans (R := base p) z hz.isIntegral).isAlgebraic
  exact cl

/-- The same closure test on each nonempty affine chart, so it survives
arbitrary field change on all stalks, including the complement of the plane. -/
theorem affineIntegral {A : Type} [CommRing A] [IsDomain A] (j : sp A ⟶ L)
    [IsOpenImmersion j] (w : sp F ⟶ L) (spec : ∀ x : L, w (⊥ : PrimeSpectrum F) ⤳ x)
    (i : T →+* F) (hw : w ≫ r = spMap i)
    (cl : letI := i.toAlgebra
          ∀ z : F, IsAlgebraic T z → ∃ c : T, i c = z) :
    GeometricallyIntegral (j ≫ r) := by
  have le : Set.range w ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (⊥ : PrimeSpectrum F)]
    exact (spec (j (⊥ : PrimeSpectrum A))).mem_open j.isOpenEmbedding.isOpen_range
      (Set.mem_range_self _)
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift j w le)
  have gw : spMap g.hom ≫ j = w := by
    change Spec.map g ≫ j = _
    rw [hg,IsOpenImmersion.lift_fac]
  have special : spMap g.hom (⊥ : PrimeSpectrum F) ⤳ (⊥ : PrimeSpectrum A) := by
    apply j.isOpenEmbedding.isInducing.specializes_iff.mp
    change (spMap g.hom ≫ j) (⊥ : PrimeSpectrum F) ⤳ j (⊥ : PrimeSpectrum A)
    rw [gw]
    exact spec _
  have le' : PrimeSpectrum.comap g.hom (⊥ : PrimeSpectrum F) ≤ (⊥ : PrimeSpectrum A) :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr special
  have inj : Function.Injective g.hom :=
    (injective_iff_map_eq_zero _).mpr fun _ hz => le' hz
  let a := (Spec.preimage (j ≫ r)).hom
  have ha : spMap a = j ≫ r := Spec.map_preimage _
  have eq : g.hom.comp a = i := by
    have e : spMap (g.hom.comp a) = spMap i := by
      rw [← Chart.specComp,ha,← Category.assoc,gw,hw]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  let _ := i.toAlgebra
  let _ := a.toAlgebra
  let ψ : A →ₐ[T] F := { g.hom with commutes' := fun c => DFunLike.congr_fun eq c }
  rw [← ha]
  exact R27Fibre60.specGeometric (E := T) (A := A) (R27Fibre60.subringTensor cl ψ inj)



/-- After each extension of T the generic field point stays dense by flat
generalization. Reducedness follows chart by chart from linear disjointness. -/
theorem geometricAt {t : F} (tr : Transcendental ℚ t)
    (gen : spMap inc ≫ Y.G.base.ι ≫ u = spMap (aeval (R := ℚ) t).toRingHom ≫ P.chart)
    (cl : letI := (Connected.embed t tr).toAlgebra
          ∀ z : F, IsAlgebraic T z → ∃ c, Connected.embed t tr c = z) :
    GeometricallyIntegral r := by
  obtain ⟨w,_,hw,spec⟩ := atGeneric P u tr gen
  have gi : GeometricallyIntegral (spMap (Connected.embed t tr)) := by
    let _ := (Connected.embed t tr).toAlgebra
    exact R27Fibre60.specGeometric (E := T) (A := F)
      (R27Fibre60.subringTensor cl (AlgHom.id T F) Function.injective_id)
  rw [geometricallyIntegral_iff]
  intro k _ y Z a b sq
  have fl : Flat y := by
    have eq := Spec.map_preimage y
    rw [← eq]
    apply Flat.SpecMap_iff.mpr
    let _ := (Spec.preimage y).hom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have fa : Flat a := MorphismProperty.of_isPullback sq.flip fl
  have gp : IsGenericPoint (w (⊥ : PrimeSpectrum F)) Set.univ :=
    isGenericPoint_def.mpr (Set.eq_univ_of_forall fun x => (spec x).mem_closure)
  obtain ⟨emb,flat⟩ := projected P u
  have integ : AlgebraicGeometry.IsIntegral L :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨(irreducibleSpace_def _).mpr gp.isIrreducible,Plane.reduced l⟩
  have red : AlgebraicGeometry.IsReduced Z := by
    have reduced (z : Z) : _root_.IsReduced (O z) := by
      obtain ⟨U,hU,hu,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp (L).isBasis_affineOpens
        (show a z ∈ (⊤ : (L).Opens) from trivial)
      have hu' : IsAffineOpen U := hU
      have ne : Nonempty U := ⟨a z,hu⟩
      let j := hu'.fromSpec
      have mem : a z ∈ j.opensRange := by rw [hu'.opensRange_fromSpec]; exact hu
      obtain ⟨x,hx⟩ := Scheme.Hom.mem_opensRange.mp mem
      have gj := affineIntegral P u j w spec (Connected.embed t tr) hw cl
      let q := pullback.snd j a
      have pb : IsPullback (pullback.fst j a) (q ≫ b) (j ≫ r) y :=
        (IsPullback.of_hasPullback j a).paste_vert sq
      have int : AlgebraicGeometry.IsIntegral (pullback j a) :=
        (geometricallyIntegral_iff _).mp gj y _ _ pb
      obtain ⟨v,_,hv⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := a) x z hx
      rw [← hv]
      exact isReduced_of_injective (q.stalkMap v).hom (ConcreteCategory.bijective_of_isIso _).1
    exact isReduced_of_isReduced_stalk _
  let W := pullback w a
  let β : W ⟶ Z := pullback.snd w a
  have s : IsPullback (pullback.fst w a) (β ≫ b) (spMap (Connected.embed t tr)) y := by
    rw [← hw]
    exact (IsPullback.of_hasPullback w a).paste_vert sq
  have integral : AlgebraicGeometry.IsIntegral W :=
    ((geometricallyIntegral_iff _).mp gi) y _ _ s
  have den : DenseRange β := by
    intro z
    obtain ⟨x,hx,h⟩ := Flat.generalizingMap a (spec (a z))
    obtain ⟨v,_,hv⟩ := Scheme.Pullback.exists_preimage_pullback (f := w) (g := a)
      (⊥ : PrimeSpectrum F) x h.symm
    exact closure_mono (Set.singleton_subset_iff.mpr (show x ∈ Set.range β from ⟨v,hv⟩)) hx.mem_closure
  have irr := (irreducibleSpace_def W).mp inferInstance |>.image β β.continuous.continuousOn |>.closure
  rw [Set.top_eq_univ,Set.image_univ] at irr
  rw [den.closure_range] at irr
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨(irreducibleSpace_def _).mpr irr,red⟩

end Curve

section Local
open IsLocalRing
variable {A H : Type} [CommRing A] [IsLocalRing A] [Field H]

omit [IsLocalRing A] in
/-- Read a Laurent relation at its kth coefficient. The other two blocks
are divisible by t and 1/t respectively. -/
theorem separate (i : A →+* H) (t : H) (nt : t ≠ 0) (k : ℕ) (g : A[X]) :
    ∃ a b : A[X], eval₂ i t g / t^k =
      eval₂ i t a * t + i (g.coeff k) + eval₂ i t⁻¹ b * t⁻¹ := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh =>
    obtain ⟨a,b,ea⟩ := hg
    obtain ⟨c,d,ec⟩ := hh
    refine ⟨a+c,b+d,?_⟩
    rw [eval₂_add,eval₂_add,eval₂_add,coeff_add,map_add,add_div,ea,ec]
    ring
  | monomial n a =>
    rcases lt_trichotomy n k with h|h|h
    · refine ⟨0,monomial (k-n-1) a,?_⟩
      rw [eval₂_monomial,eval₂_monomial,coeff_monomial,ite_eq_right h.ne,map_zero,eval₂_zero,
        zero_mul,zero_add,zero_add,mul_assoc,← pow_succ]
      rw [show k-n-1+1 = k-n by omega,inv_pow,← div_eq_mul_inv]
      rw [show t^k = t^n * t^(k-n) by rw [← pow_add,Nat.add_sub_of_le h.le]]
      field_simp
    · subst n
      exact ⟨0,0,by simp [eval₂_monomial,mul_div_cancel_right₀ _ (pow_ne_zero k nt)]⟩
    refine ⟨monomial (n-k-1) a,0,?_⟩
    rw [eval₂_monomial,eval₂_monomial,coeff_monomial,ite_eq_right h.ne',map_zero,eval₂_zero,
      zero_mul,add_zero,add_zero,mul_assoc,← pow_succ,show n-k-1+1 = n-k by omega]
    rw [show t^n = t^(n-k) * t^k by rw [← pow_add,Nat.sub_add_cancel h.le],
      ← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero k nt)]

def Normal (i : A →+* H) : Prop :=
  ∀ z : H, (∀ V : ValuationSubring H, (∀ a, i a ∈ V) → z ∈ V) → ∃ a, i a = z

def EitherChart (i : A →+* H) (t : H) : Prop :=
  (∃ a, i a = t) ∨ (∃ b, i b = t⁻¹)

omit [IsLocalRing A] in
theorem evaluated (i : A →+* H) (V : ValuationSubring H) (hi : ∀ a, i a ∈ V)
    (t : H) (ht : t ∈ V) (g : A[X]) : eval₂ i t g ∈ V := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [eval₂_add]; exact V.toSubring.add_mem ha hb
  | monomial n a => rw [eval₂_monomial]; exact V.toSubring.mul_mem (hi _) (V.toSubring.pow_mem ht n)

/-- Over a normal local ring a primitive relation prevents simultaneous
indeterminacy. Both pieces are integral by the valuative test. -/
theorem eitherOfPrimitive (i : A →+* H) (hi : Function.Injective i) (norm : Normal i)
    (t : H) (nt : t ≠ 0) (g : A[X]) (root : eval₂ i t g = 0)
    (k : ℕ) (hk : IsUnit (g.coeff k)) : EitherChart i t := by
  obtain ⟨a,b,e⟩ := separate i t nt k g
  rw [root,zero_div] at e
  let m := eval₂ i t a * t
  let n := eval₂ i t⁻¹ b * t⁻¹
  have h : 0 = m + i (g.coeff k) + n := e
  have both (V : ValuationSubring H) (hv : ∀ x, i x ∈ V) :
      m ∈ V ∧ n ∈ V ∧ m * t⁻¹ ∈ V ∧ n * t ∈ V := by
    rcases V.mem_or_inv_mem t with ht|ht
    · have u := evaluated i V hv t ht a
      have hm : m ∈ V := V.toSubring.mul_mem u ht
      have hn : n ∈ V := by
        rw [show n = -(m + i (g.coeff k)) by linear_combination -h]
        exact V.toSubring.neg_mem (V.toSubring.add_mem hm (hv _))
      exact ⟨hm,hn,by unfold m; rw [mul_assoc,mul_inv_cancel₀ nt,mul_one]; exact u,
        V.toSubring.mul_mem hn ht⟩
    have u := evaluated i V hv t⁻¹ ht b
    have hn : n ∈ V := V.toSubring.mul_mem u ht
    have hm : m ∈ V := by
      rw [show m = -(i (g.coeff k) + n) by linear_combination -h]
      exact V.toSubring.neg_mem (V.toSubring.add_mem (hv _) hn)
    exact ⟨hm,hn,V.toSubring.mul_mem hm ht,by
      unfold n
      rw [mul_assoc,inv_mul_cancel₀ nt,mul_one]
      exact u⟩
  obtain ⟨c,hc⟩ := norm m fun V hv => (both V hv).1
  obtain ⟨d,hd⟩ := norm n fun V hv => (both V hv).2.1
  have eq : c + d = -g.coeff k := hi (by rw [map_add,hc,hd,map_neg]; linear_combination -h)
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (show IsUnit (c+d) by rw [eq]; exact hk.neg) with uc|ud
  · obtain ⟨z,hz⟩ := norm (m*t⁻¹) fun V hv => (both V hv).2.2.1
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp uc
    exact .inr ⟨z*v,by rw [map_mul,hz,← hc,mul_right_comm,← map_mul,hv,map_one,one_mul]⟩
  obtain ⟨z,hz⟩ := norm (n*t) fun V hv => (both V hv).2.2.2
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp ud
  exact .inl ⟨z*v,by rw [map_mul,hz,← hd,mul_right_comm,← map_mul,hv,map_one,one_mul]⟩

variable [Algebra ℚ H]

theorem overValue (i : A →+* H) (hi : Function.Injective i) (norm : Normal i)
    (c : ℚ →+* A) {t w : H} (nt : t ≠ 0) (tw : Transcendental ℚ w)
    (hw : w ∈ ℚ⟮t⟯) (u : A) (hu : i u = w) : EitherChart i t := by
  obtain ⟨a,b,eq⟩ := (mem_adjoin_simple_iff ℚ _).mp hw
  have nw : w ≠ 0 := fun h => tw (h.symm ▸ isAlgebraic_zero)
  have nb : aeval t b ≠ 0 := fun h => nw (by rw [eq,h,div_zero])
  let g := a.map c - C u * b.map c
  have root : eval₂ i t g = 0 := by
    have act : i.comp c = algebraMap ℚ H := RingHom.ext_rat _ _
    unfold g
    rw [eval₂_sub,eval₂_mul,eval₂_C,eval₂_map,eval₂_map,act,hu]
    exact sub_eq_zero.mpr ((eq_div_iff nb).mp eq).symm
  have ex : ∃ k, IsUnit (g.coeff k) := by
    by_contra! no
    let j := (residue A).comp c
    have h (k : ℕ) : j (a.coeff k) = residue A u * j (b.coeff k) := by
      have z := (residue_eq_zero_iff _).mpr (show g.coeff k ∈ maximalIdeal A from no k)
      unfold g at z
      rw [coeff_sub,coeff_C_mul,coeff_map,coeff_map,map_sub,map_mul] at z
      exact sub_eq_zero.mp z
    have bn : b ≠ 0 := fun z => nb (by rw [z,map_zero])
    let d := a.coeff b.natDegree / b.coeff b.natDegree
    have jd : j d = residue A u := by
      unfold d
      rw [map_div₀,h,mul_div_cancel_right₀ _ ((map_ne_zero j).mpr (show b.coeff b.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr bn))]
    have ab : a = C d * b := by
      ext k
      rw [coeff_C_mul]
      apply j.injective
      rw [h,map_mul,jd]
    exact tw (by rw [eq,ab,map_mul,aeval_C,mul_div_cancel_right₀ _ nb]; exact isAlgebraic_algebraMap _)
  obtain ⟨k,hk⟩ := ex
  exact eitherOfPrimitive i hi norm t nt g root k hk

end Local

section Extension
open R27Smooth62 (Line polyEq ratUnique)
attribute [local instance] R27Smooth62.Line.sep R27Smooth62.Line.op
variable {H : Type} [Field H] [Algebra ℚ H] {S : Scheme.{0}} [AlgebraicGeometry.IsReduced S]
  (D : Line) (w : sp H ⟶ S) (t : H)

abbrev reading := spMap (aeval (R := ℚ) t).toRingHom ≫ D.chart false

omit [AlgebraicGeometry.IsReduced S] in
theorem spreadChart (widen : S ⟶ sp ℚ) (x : S) (i : O x →+* H)
    (base : spMap i ≫ S.fromSpecStalk x = w)
    (nt : t ≠ 0) (ch : EitherChart i t) :
    ∃ U : S.Opens, x ∈ U ∧ ∃ (a : sp H ⟶ (U : Scheme)) (g : (U : Scheme) ⟶ D.T),
      a ≫ U.ι = w ∧ a ≫ g = reading D t := by
  have test : ∃ (j : Bool) (v : O x), i v = (if j then t⁻¹ else t) := by
    rcases ch with ⟨a,h⟩|⟨a,h⟩
    · exact ⟨false,a,h⟩
    exact ⟨true,a,h⟩
  obtain ⟨j,v,hv⟩ := test
  obtain ⟨U₀,hx,b,rfl⟩ := S.presheaf.exists_germ_eq (x := x) v
  let U : S.Opens := U₀
  let c : ℚ →+* Γ(S,U) := ((S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp
    ((widen.appTop.hom).comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom))
  let q : ℚ[X] →+* Γ(S,U) := eval₂RingHom c b
  let r : ℚ[X] →+* O x := (S.presheaf.germ U x hx).hom.comp q
  refine ⟨U,hx,spMap i ≫ U.fromSpecStalkOfMem x hx,
    U.toSpecΓ ≫ spMap q ≫ D.chart j,?_,?_⟩
  · rw [Category.assoc,U.fromSpecStalkOfMem_ι,base]
  have hq : U.fromSpecStalkOfMem x hx ≫ U.toSpecΓ ≫ spMap q ≫ D.chart j =
      spMap r ≫ D.chart j := by
    rw [← Category.assoc]
    have z : U.fromSpecStalkOfMem x hx ≫ U.toSpecΓ =
        spMap (S.presheaf.germ U x hx).hom := Scheme.Opens.fromSpecStalkOfMem_toSpecΓ U x hx
    rw [z,← Category.assoc,Chart.specComp]
  rw [Category.assoc,hq,← Category.assoc,Chart.specComp]
  have eq : (i.comp r) X = if j then t⁻¹ else t := by
    unfold r
    rw [RingHom.comp_apply,RingHom.comp_apply,show q X = b from eval₂_X _ _]
    exact hv
  cases j
  · rw [polyEq (show (i.comp r) X = (aeval (R := ℚ) t).toRingHom X from
      eq.trans (aeval_X _).symm)]
  exact (D.overlap _ _ _ (by
    change aeval t X * (i.comp r) X = 1
    rw [aeval_X,eq]
    exact mul_inv_cancel₀ nt)).symm

/-- Patch using separatedness only after checking agreement on the
specified dominant generic point of each overlap. -/
theorem extendCharts (widen : S ⟶ sp ℚ) [IsDominant w] (nt : t ≠ 0)
    (loc : ∀ x : S, ∃ i : O x →+* H,
      spMap i ≫ S.fromSpecStalk x = w ∧ EitherChart i t) :
    ∃ u : S ⟶ D.T, w ≫ u = reading D t := by
  choose i hi hj using loc
  choose U hu a g left right using fun x => spreadChart D w t widen x (i x) (hi x) nt (hj x)
  have cover : TopologicalSpace.IsOpenCover U := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hu x⟩
  let c := S.openCoverOfIsOpenCover U cover
  let G : ∀ x : c.I₀, c.X x ⟶ D.T := g
  let A : ∀ x : c.I₀, sp H ⟶ c.X x := a
  have Left (x : c.I₀) : A x ≫ c.f x = w := left x
  have Right (x : c.I₀) : A x ≫ G x = reading D t := right x
  have compat : ∀ x y : c.I₀, pullback.fst (c.f x) (c.f y) ≫ G x =
      pullback.snd (c.f x) (c.f y) ≫ G y := by
    intro x y
    have := isReduced_of_isOpenImmersion (c.f x)
    have := isReduced_of_isOpenImmersion (pullback.fst (c.f x) (c.f y))
    let b := pullback.lift (A x) (A y) (show A x ≫ c.f x = A y ≫ c.f y from
      (Left x).trans (Left y).symm)
    have h : b ≫ pullback.fst (c.f x) (c.f y) = A x := pullback.lift_fst _ _ _
    have k : b ≫ pullback.snd (c.f x) (c.f y) = A y := pullback.lift_snd _ _ _
    have dom : IsDominant b := by
      constructor
      intro z
      let l := pullback.fst (c.f x) (c.f y) ≫ c.f x
      have e : b ≫ l = w := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c.f x) h).trans (Left x))
      rw [(l).isEmbedding.isInducing.closure_eq_preimage_closure_image,← Set.range_comp]
      change l z ∈ closure (Set.range ⇑(b ≫ l))
      rw [e]
      exact (show IsDominant w from inferInstance).denseRange _
    apply ext_of_isDominant_of_isSeparated D.π (ratUnique _ _) b
    rw [← Category.assoc,h,← Category.assoc,k,Right,Right]
  let u := c.glueMorphisms G compat
  let x : c.I₀ := w (⊥ : PrimeSpectrum H)
  have eq : c.f x ≫ u = G x := c.ι_glueMorphisms G compat x
  exact ⟨u,by rw [← Left x,Category.assoc]; exact (congrArg (A x ≫ ·) eq).trans (Right x)⟩

end Extension

section Actual
open R27Smooth62 (pencil Reached Line)
open R27Terminal63 (target)
open EndCharts64 (atField atField_inj rho)
variable {U : Blowup60.Tower f} (z : Reached U) (p : R27Transverse67.Pair z.fixed)

theorem normalAt (x : z.y.G.X) : Normal (atField z.y x) := by
  intro q h
  suffices r : regularAt (Y := z.fixed) x ((rho z.y).symm q) by
    obtain ⟨v,hv⟩ := r
    exact ⟨v,(congrArg (rho z.y) hv).trans ((rho z.y).apply_symm_apply q)⟩
  apply extendAt (Y := z.fixed) x
  intro C hc
  have := Extension.regularSurface z.fixed C.val
  have := dvr C.property
  let i : O C.val →+* F := atField z.y C.val
  let _ := i.toAlgebra
  have : FaithfulSMul (O C.val) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (atField_inj z.y C.val)
  have : IsFractionRing (O C.val) F := by
    apply IsFractionRing.of_field
    intro a
    obtain ⟨u,v,_,e⟩ := IsFractionRing.div_surjective (O C.val) (show FF z.fixed from (rho z.y).symm a)
    have eq := congrArg (rho z.y) e
    erw [map_div₀,RingEquiv.apply_symm_apply] at eq
    exact ⟨u,v,eq.symm⟩
  have int : _root_.IsIntegral (O C.val) q := by
    apply (R27Trace70.valuativeIntegral q).mpr
    intro V hv
    apply h V
    intro a
    have sp := Scheme.le_iff_specializes.mp hc
    have eq : i ((z.y.G.X.presheaf.stalkSpecializes sp).hom a) = atField z.y x a :=
      congrArg (rho z.y) (fieldSpec (Y := z.fixed) x sp a)
    rw [← eq]
    exact hv _
  obtain ⟨c,ec⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  exact ⟨c,(rho z.y).injective (ec.trans ((rho z.y).apply_symm_apply q).symm)⟩

/-- Extract the two possible stalk readings from the glued raw map. -/
theorem rawLocal (b : R27Transverse67.Frame p) (free : ∀ x, PrincipalPair p b x)
    (x : z.y.G.X) : EitherChart (atField z.y x) p.q := by
  obtain ⟨g,hg⟩ := Ratio.glue p b target free
  have val := Ratio.onPlane p b target free hg inc p.denomNe
  obtain ⟨a,ha⟩ := (Ratio.cover p b free).exists_mem x
  let i : O x →+* F := atField z.y x
  let j := Ratio.pointPoly p a x ha
  let k := eval₂RingHom (inc.comp MvPolynomial.C) p.q
  have loc : z.y.G.X.fromSpecStalk x ≫ g = spMap j ≫ target.chart a.i :=
    (congrArg (· ≫ g) (a.U.fromSpecStalkOfMem_ι x ha)).symm.trans
      (by erw [Category.assoc,hg,Ratio.localEq])
  have eq : spMap (i.comp j) ≫ target.chart a.i = spMap k ≫ target.chart false := by
    unfold i
    erw [← Chart.specComp,Category.assoc,← loc,← Category.assoc,R27Marks69.genericMap,
      Category.assoc]
    exact val
  have mono (d : Bool) : IsOpenImmersion (target.chart d) := target.op d
  have nq : p.q ≠ 0 := fun h => p.trans (h.symm ▸ isAlgebraic_zero)
  cases e : a.i
  · rw [e] at eq
    have same : i.comp j = k := congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono (target.chart false)).mp eq))
    exact .inl ⟨j X,(DFunLike.congr_fun same X).trans (eval₂_X _ _)⟩
  rw [e] at eq
  let inv := (aeval (R := ℚ) p.q⁻¹).toRingHom
  have both : k X * inv X = 1 := by
    rw [show k X = p.q from eval₂_X _ _,show inv X = p.q⁻¹ from aeval_X _,mul_inv_cancel₀ nq]
  have same : i.comp j = inv := congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono (target.chart true)).mp (eq.trans (target.overlap _ _ _ both))))
  exact .inr ⟨j X,(DFunLike.congr_fun same X).trans (aeval_X _)⟩

theorem pencilMap (b : R27Transverse67.Frame p) (free : ∀ x, PrincipalPair p b x)
    (t : F) (tr : Transcendental ℚ t) (mq : p.q ∈ ℚ⟮t⟯) :
    ∃ u : z.fixed.G.X ⟶ (pencil target z).T,
      spMap inc ≫ z.fixed.G.base.ι ≫ u =
        spMap (aeval (R := ℚ) t).toRingHom ≫ (pencil target z).chart := by
  let j : sp R ⟶ z.y.G.X := z.y.G.base.ι
  have op : IsOpenImmersion j := z.y.G.base.openPlane
  have dom : IsDominant j :=
    ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := Chart.dominant inc inc_injective
  have nt : t ≠ 0 := fun e => tr (e.symm ▸ isAlgebraic_zero)
  have loc (x : z.y.G.X) : ∃ i : O x →+* F,
      spMap i ≫ z.y.G.X.fromSpecStalk x = spMap inc ≫ z.y.G.base.ι ∧ EitherChart i t := by
    let i : O x →+* F := atField z.y x
    let c := R27Terminal63.Components.constantAt z.y x
    refine ⟨i,R27Marks69.genericMap z.y x,?_⟩
    rcases rawLocal z p b free x with ⟨a,h⟩|⟨a,h⟩
    · exact overValue i (atField_inj _ _) (normalAt z x) c nt p.trans mq a h
    exact overValue i (atField_inj _ _) (normalAt z x) c nt (show Transcendental ℚ p.q⁻¹ from fun h => p.trans (by simpa using h.inv))
      (inv_mem mq) a h
  obtain ⟨u,e⟩ := extendCharts target (spMap inc ≫ j) t z.y.G.π nt loc
  exact ⟨u,(Category.assoc _ _ _).symm.trans e⟩

end Actual

section BaseMap
open R27Terminal63 (target)
open R27Line62 (G V deg chart dehom bijective)
attribute [local instance] MvPolynomial.gradedAlgebra R27Smooth62.Line.op
local instance : Algebra ℚ T := RatFunc.instAlgebraOfPolynomial ℚ ℚ

theorem standard (x : target.T) : ∃ (j : Bool) (y : sp ℚ[X]), target.chart j y = x := by
  by_contra! hh
  apply x.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn p hp
  have h : p.IsHomogeneous n := hp
  change p ∈ x.asHomogeneousIdeal.toIdeal
  apply (show Ideal.span (MvPolynomial.X '' Set.univ : Set R27Line62.S) ≤
    x.asHomogeneousIdeal.toIdeal from ?_)
  · apply MvPolynomial.mem_ideal_span_X_image.mpr
    intro d hd
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((h.degree_eq_sum_deg_support hd) ▸ hn.ne' : ∑ i ∈ d.support, d i ≠ 0)
    exact ⟨i,trivial,hi⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  by_contra hx
  let e := (RingEquiv.ofBijective _ (bijective i)).toCommRingCatIso
  have : IsIso (CommRingCat.ofHom (dehom i)) := inferInstanceAs (IsIso e.hom)
  have range : (target.chart i).opensRange = Proj.basicOpen G (V i) := by
    change (spMap (dehom i) ≫ Proj.awayι G (V i) (deg i) Nat.one_pos).opensRange = _
    erw [Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι]
  have mem : x ∈ (target.chart i).opensRange := by
    rw [range]
    exact (Proj.mem_basicOpen _ _ _).mpr hx
  obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp mem
  exact hh i y hy

theorem genericStalk {S : Scheme.{0}} {k : Type} [Field k] (v : sp k ⟶ S)
    [IsDominant v] (x : S) : ∃ i : O x →+* k, spMap i ≫ S.fromSpecStalk x = v := by
  have sp : v (IsLocalRing.closedPoint k) ⤳ x := by
    apply specializes_iff_mem_closure.mpr
    refine closure_mono ?_ ((show IsDominant v from inferInstance).denseRange x)
    rintro _ ⟨a,rfl⟩
    rw [show a = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
    exact Set.mem_singleton _
  let i := (Scheme.stalkClosedPointTo v).hom.comp (S.presheaf.stalkSpecializes sp).hom
  refine ⟨i,?_⟩
  unfold i
  rw [← Chart.specComp,Category.assoc]
  erw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk sp,Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

theorem coordinates (j : Bool) :
    ∃ e : T →+* T, Function.Surjective e ∧
      spMap (e.comp rationalInc) ≫ target.chart j = spMap rationalInc ≫ target.chart false := by
  cases j
  · exact ⟨RingHom.id _,Function.surjective_id,rfl⟩
  let x := rationalInc X
  have nx : x ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have tr : Transcendental ℚ x := RatFunc.transcendental_X
  have inj : Function.Injective (aeval (R := ℚ) x⁻¹).toRingHom :=
    transcendental_iff_injective.mp (show Transcendental ℚ x⁻¹ from fun h => tr (by simpa using h.inv))
  let e : T →+* T := IsFractionRing.lift inj
  have ex : e x = x⁻¹ := (IsFractionRing.lift_algebraMap (K := T) inj X).trans (aeval_X _)
  have invol : e.comp e = RingHom.id T := by
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    apply R27Smooth62.polyEq
    change e (e x) = x
    rw [ex,map_inv₀,ex,inv_inv]
  exact ⟨e,fun y => ⟨e y,DFunLike.congr_fun invol y⟩,
    (target.overlap _ _ _ (show x * e x = 1 by rw [ex,mul_inv_cancel₀ nx])).symm⟩

theorem readEither {A : Type} [CommRing A] [IsLocalRing A]
    (i : A →+* T) (e : T →+* T) (sur : Function.Surjective e) (u : ℚ[X] →+* A)
    (eq : i.comp u = e.comp rationalInc) (t : T) : EitherChart i t := by
  obtain ⟨w,rfl⟩ := sur t
  have eval (p : ℚ[X]) : i (u p) = e (rationalInc p) := DFunLike.congr_fun eq p
  have cp := (RatFunc.isCoprime_num_denom w).map u
  have unit : IsUnit (u w.num) ∨ IsUnit (u w.denom) := by
    obtain ⟨a,b,h⟩ := cp
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (h.symm ▸ isUnit_one :
      IsUnit (a * u w.num + b * u w.denom))).imp
        isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right
  have frac : e w = i (u w.num) / i (u w.denom) := by
    rw [eval,eval,← map_div₀,RatFunc.num_div_denom]
  rcases unit with hn|hd
  · obtain ⟨v,h⟩ := isUnit_iff_exists_inv.mp hn
    have eq : i v = (i (u w.num))⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul,mul_comm,h,map_one])
    exact .inr ⟨u w.denom * v,by rw [map_mul,eq,frac,inv_div,div_eq_mul_inv]⟩
  obtain ⟨v,h⟩ := isUnit_iff_exists_inv.mp hd
  have eq : i v = (i (u w.denom))⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul,mul_comm,h,map_one])
  exact .inl ⟨u w.num * v,by rw [map_mul,eq,frac,div_eq_mul_inv]⟩

theorem baseMap (σ : T →+* T) :
    ∃ B : target.T ⟶ target.T, (spMap rationalInc ≫ target.chart false) ≫ B =
      spMap σ ≫ spMap rationalInc ≫ target.chart false := by
  let w := spMap rationalInc ≫ target.chart false
  have red : AlgebraicGeometry.IsReduced target.T := by
    let c : target.T.OpenCover.{0} :=
      Scheme.Cover.mkOfCovers Bool (fun _ => sp ℚ[X]) target.chart (standard)
    have : ∀ i : c.I₀, AlgebraicGeometry.IsReduced (c.X i) := fun _ => inferInstanceAs
      (AlgebraicGeometry.IsReduced (sp ℚ[X]))
    exact AlgebraicGeometry.IsReduced.of_openCover _ c
  have : IrreducibleSpace target.T := Base.irreducible
  have dom : IsDominant (spMap rationalInc) := by
    constructor
    intro x
    apply closure_mono (Set.singleton_subset_iff.mpr
      (show (⊥ : PrimeSpectrum ℚ[X]) ∈ Set.range (spMap rationalInc) from ⟨(⊥ : PrimeSpectrum T),?_⟩))
    · change x ∈ closure ({⊥} : Set (PrimeSpectrum ℚ[X]))
      rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot]
      trivial
    change PrimeSpectrum.comap rationalInc ⊥ = ⊥
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
    exact Ideal.comap_bot_of_injective _ (RatFunc.algebraMap_injective ℚ)
  have : IsDominant (target.chart false) :=
    ⟨(target.chart false).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let t := σ (rationalInc X)
  have nt : t ≠ 0 := (map_ne_zero σ).mpr (RatFunc.algebraMap_ne_zero X_ne_zero)
  have localReadings (x : target.T) : ∃ i : O x →+* T,
      spMap i ≫ target.T.fromSpecStalk x = w ∧ EitherChart i t := by
    obtain ⟨j,y,rfl⟩ := standard x
    obtain ⟨e,sur,eq⟩ := coordinates j
    have ed : IsDominant (spMap e) := by
      have : IsIso (CommRingCat.ofHom e) := inferInstanceAs
        (IsIso (RingEquiv.ofBijective e ⟨e.injective,sur⟩).toCommRingCatIso.hom)
      unfold spMap
      infer_instance
    have dom' : IsDominant (spMap (e.comp rationalInc)) := by rw [← Chart.specComp]; infer_instance
    obtain ⟨k,hk⟩ := genericStalk (spMap (e.comp rationalInc)) y
    let j₀ : O (target.chart j y) →+* O y := ((target.chart j).stalkMap y).hom
    let i := k.comp j₀
    refine ⟨i,?_,?_⟩
    · unfold i
      rw [← Chart.specComp,Category.assoc]
      have act : spMap j₀ ≫ target.T.fromSpecStalk (target.chart j y) =
          (sp ℚ[X]).fromSpecStalk y ≫ target.chart j :=
        Scheme.SpecMap_stalkMap_fromSpecStalk (target.chart j)
      rw [act,← Category.assoc,hk,eq]
    have re : k.comp (Spec.preimage ((sp ℚ[X]).fromSpecStalk y)).hom = e.comp rationalInc := by
      apply_fun spMap using fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h)
      rw [← Chart.specComp]
      change spMap k ≫ Spec.map (Spec.preimage _) = _
      rw [Spec.map_preimage,hk]
    have s := SurjectiveOnStalks.stalkMap_surjective (target.chart j) y
    obtain ⟨u,hu⟩ := through j₀ (ConcreteCategory.bijective_of_isIso
      ((target.chart j).stalkMap y)).injective (Spec.preimage ((sp ℚ[X]).fromSpecStalk y)).hom
      (fun a => s ((Spec.preimage ((sp ℚ[X]).fromSpecStalk y)).hom a))
    refine readEither i e sur u ?_ t
    unfold i
    rw [RingHom.comp_assoc,hu,re]
  obtain ⟨B,e⟩ := extendCharts target w t target.π nt localReadings
  have h : σ.comp rationalInc = (aeval (R := ℚ) t).toRingHom :=
    R27Smooth62.polyEq (aeval_X _).symm
  exact ⟨B,by rw [← Category.assoc,Chart.specComp,h]; exact e⟩

end BaseMap

section Assembly
open R27Smooth62 (pencil Reached)
open R27Terminal63 (target)
variable {p : R27Transverse67.Pair Y} {P : Extension Y}

theorem compositeMatches (d : Connected.Data p P) : R27Maps70.Matches p P (d.map ≫ d.B) := by
  have e : spMap inc ≫ Y.G.base.ι ≫ d.map = spMap (Connected.embed d.t d.tr) ≫ eta P := by
    erw [d.generic,R27Transverse67.eta,← Category.assoc,Chart.specComp,
      show (Connected.embed d.t d.tr).comp rationalInc = (aeval (R := ℚ) d.t).toRingHom from
        RingHom.ext (Connected.embedEq d.t d.tr)]
  unfold R27Maps70.Matches
  erw [← Category.assoc Y.G.base.ι,← Category.assoc,e,Category.assoc,d.comm,
    ← Category.assoc,Chart.specComp,R27Transverse67.eta,← Category.assoc,Chart.specComp,
    Connected.genericRatio]

theorem matchIff (d : Connected.Data p P) :
    R27Maps70.Matches p P d.map ↔ d.t = p.q := by
  let l := (aeval (R := ℚ) d.t).toRingHom
  let r := eval₂RingHom (inc.comp MvPolynomial.C) p.q
  have a : l X = d.t := aeval_X _
  have b : r X = p.q := eval₂_X _ _
  unfold R27Maps70.Matches
  rw [d.generic]
  constructor
  · intro h
    have e : l = r := congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono P.chart).mp h))
    exact a.symm.trans ((DFunLike.congr_fun e X).trans b)
  intro eq
  exact congrArg (fun k : ℚ[X] →+* F => spMap k ≫ P.chart)
    (R27Smooth62.polyEq (a.trans (eq.trans b.symm)))

/-- All Data fields constructed simultaneously, independently of the rank and mark problems. -/
theorem construct {U : Blowup60.Tower f} (z : Reached U) (a : R27Transverse67.Pair z.fixed)
    (b : R27Transverse67.Frame a) (free : ∀ x, PrincipalPair a b x) :
    ∃ d : Connected.Data a (pencil target z),
      (∀ x : F, IsAlgebraic ℚ⟮a.q⟯ x ↔ x ∈ ℚ⟮d.t⟯) ∧
      (Connected.embed d.t d.tr).comp d.σ = Connected.embed a.q a.trans ∧
      R27Maps70.Matches a (pencil target z) (d.map ≫ d.B) := by
  obtain ⟨t,tr,σ,fin,val,eq,comp⟩ := fieldComparison a
  have mq : a.q ∈ ℚ⟮t⟯ := (rangeEmbed t tr _).mpr ⟨_,val⟩
  obtain ⟨u,gen⟩ := pencilMap z a b free t tr mq
  obtain ⟨B,comm⟩ := baseMap σ
  let Q := pencil target z
  let d : Connected.Data a Q :=
    ⟨u,R27Smooth62.ratUnique _ _,t,tr,gen,smoothAt Q u tr gen,
      geometricAt Q u tr gen (fieldClosed a t tr eq),B,σ,fin,comm,val⟩
  exact ⟨d,eq,comp,compositeMatches d⟩
end Assembly


section Weighted
variable {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P)
local notation "L" => genericLeaf P d.map
local notation "l" => pullback.fst d.map (eta P)
local notation "r" => pullback.snd d.map (eta P)
local notation "Ω" => AlgebraicClosure T
attribute [local instance] Seat58.Base.openPlane

abbrev cut : Set L := l ⁻¹' ((delta Y).support : Set Y.G.X)
abbrev outside (x : L) := l x ∉ Set.range Y.G.base.ι
abbrev boundary : Set L := {x | x ∈ cut d ∧ outside d x}
abbrev level : Set L := {x | x ∈ cut d ∧ ¬ outside d x}

theorem outsideCut {x : L} (h : outside d x) : x ∈ cut d := by
  change l x ∈ ((Seat59.divisor Y.G.base f Y.r).support : Set Y.G.base.X)
  rw [Seat59.support]
  rintro ⟨y,_,hy⟩
  exact h ⟨y,hy⟩

theorem cutCurve (x : L) (hx : x ∈ cut d) : ringKrullDim (O (l x)) = 1 := by
  have ne : ¬closure ({l x} : Set Y.G.X) ⊆ {l x} := fun le =>
    aboveGeneric P d.map x ((le.antisymm subset_closure) ▸ isClosed_closure)
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp ne
  have sp := specializes_iff_mem_closure.mpr hz
  have lt : z < l x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun le =>
    nz ((Scheme.le_iff_specializes.mp le).antisymm sp).eq
  have up : Order.coheight (l x) ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) z))
  have lo : Order.coheight (l x) ≠ 0 := by
    intro zero
    have e : l x = genericPoint Y.G.X :=
      ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp zero)
        (Scheme.le_iff_specializes.mpr (genericPoint_specializes (l x))))).antisymm
          (genericPoint_specializes _)).eq
    exact Marks.avoidsGeneric Y (e ▸ (show l x ∈ (delta Y).support from hx))
  exact (ringKrullDim_stalk_eq_coheight _).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (up.antisymm (Order.one_le_iff_ne_zero.mpr lo)))

theorem cutFinite : Finite ↥(cut d) := by
  let D := {x : Divisor Y | x.val ∈ (delta Y).support}
  have : Finite ↥D := Set.finite_coe_iff.mpr
    (finiteCurves _ (delta Y).support.isClosed (Marks.avoidsGeneric Y))
  have := (projected P d.map).1
  exact Finite.of_injective (fun x : ↥(cut d) =>
    (⟨⟨l x.val,cutCurve d x.val x.property⟩,x.property⟩ : ↥D))
    (fun _ _ e => Subtype.ext ((l).isEmbedding.injective (congrArg (fun a : ↥D => a.val.val) e)))

theorem cutClosed (x : L) (hx : x ∈ cut d) : IsClosed ({x} : Set L) := by
  have := (projected P d.map).1
  apply isClosed_of_closure_subset
  intro z hz
  have mem : z ∈ cut d := closure_minimal (Set.singleton_subset_iff.mpr hx)
    ((delta Y).support.isClosed.preimage (l).continuous) hz
  have e : (⟨l z,cutCurve d z mem⟩ : Divisor Y) = ⟨l x,cutCurve d x hx⟩ :=
    sameCurve _ _ (Scheme.le_iff_specializes.mpr ((specializes_iff_mem_closure.mpr hz).map (l).continuous))
  exact (l).isEmbedding.injective (congrArg Subtype.val e)

abbrev res (x : L) : T →+* (L).residueField x :=
  (Spec.preimage ((L).fromSpecResidueField x ≫ r)).hom

theorem finiteResidue (x : L) (hx : x ∈ cut d) : (res d x).Finite := by
  have := proper P d.map
  have := LocallyOfFiniteType.jacobsonSpace r
  have := isClosed_singleton_iff_locallyOfFiniteType.mp (cutClosed d x hx)
  have g : IsFinite ((L).fromSpecResidueField x ≫ r) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  apply (IsFinite.SpecMap_iff (Spec.preimage ((L).fromSpecResidueField x ≫ r))).mp
  rwa [Spec.map_preimage]

abbrev embs (x : L) :=
  letI := (res d x).toAlgebra
  (((L).residueField x : Type) →ₐ[T] Ω)

def closedDegree (x : L) : ℕ :=
  letI := (res d x).toAlgebra
  Module.finrank T ((L).residueField x)

theorem weight (x : L) (hx : x ∈ cut d) :
    Finite (embs d x) ∧ Nat.card (embs d x) = closedDegree d x ∧ 0 < closedDegree d x := by
  let _ := (res d x).toAlgebra
  have : Module.Finite T ((L).residueField x) := finiteResidue d x hx
  exact ⟨inferInstanceAs (Finite (((L).residueField x : Type) →ₐ[T] Ω)),
    Nat.card_eq_fintype_card.trans (AlgHom.card T ((L).residueField x) Ω),Module.finrank_pos⟩

def liftPoint (x : L) (e : embs d x) : LeafPoint P d.map := by
  let _ := (res d x).toAlgebra
  refine ⟨spMap e.toRingHom ≫ (L).fromSpecResidueField x,?_⟩
  have h : e.toRingHom.comp (res d x) = algebraMap T Ω := e.comp_algebraMap
  rw [Category.assoc,← h,← Chart.specComp]
  exact congrArg (spMap e.toRingHom ≫ ·) (Spec.map_preimage _).symm

abbrev supp (v : LeafPoint P d.map) : L := v.val (⊥ : PrimeSpectrum Ω)

theorem liftSupp (x : L) (e : embs d x) : supp d (liftPoint d x e) = x :=
  letI := (res d x).toAlgebra
  Scheme.fromSpecResidueField_apply x (spMap e.toRingHom (⊥ : PrimeSpectrum Ω))

theorem liftAll (v : LeafPoint P d.map) : ∃ x e, liftPoint d x e = v := by
  obtain ⟨⟨x,s⟩,e⟩ := (Scheme.SpecToEquivOfField Ω L).symm.surjective v.val
  rw [Scheme.SpecToEquivOfField_symm_apply] at e
  change Spec.map s ≫ (L).fromSpecResidueField x = v.val at e
  let _ := (res d x).toAlgebra
  have b : Spec.preimage ((L).fromSpecResidueField x ≫ r) ≫ s =
      CommRingCat.ofHom (algebraMap T Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,e]
    exact v.property
  have act : s.hom.comp (res d x) = algebraMap T Ω := congrArg CommRingCat.Hom.hom b
  exact ⟨x,{ s.hom with commutes' := fun c => DFunLike.congr_fun act c },Subtype.ext e⟩

theorem planeIff (v : LeafPoint P d.map) :
    (∃ q : R →+* Ω, v.val ≫ l = spMap q ≫ Y.G.base.ι) ↔ ¬ outside d (supp d v) := by
  rw [outside,not_not]
  constructor
  · rintro ⟨q,h⟩
    unfold supp
    exact ⟨spMap q (⊥ : PrimeSpectrum Ω),
      congrArg (fun k : sp Ω ⟶ Y.G.X => k (⊥ : PrimeSpectrum Ω)) h.symm⟩
  intro h
  have le : Set.range (v.val ≫ l) ⊆ Set.range Y.G.base.ι := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (⊥ : PrimeSpectrum Ω)]
    exact h
  obtain ⟨q,hq⟩ := Spec.map_surjective (IsOpenImmersion.lift Y.G.base.ι (v.val ≫ l) le)
  exact ⟨q.hom,((congrArg (· ≫ Y.G.base.ι) hq).trans (IsOpenImmersion.lift_fac _ _ _)).symm⟩

theorem boundaryIff (v : LeafPoint P d.map) :
    BoundaryPoint P d.map v ↔ supp d v ∈ boundary d := by
  rw [BoundaryPoint,planeIff,not_not]
  exact ⟨fun h => ⟨outsideCut d h,h⟩,And.right⟩

theorem levelIff (v : LeafPoint P d.map) :
    LevelPoint P d.map v ↔ supp d v ∈ level d := by
  have atPlane (q : R →+* Ω) (h : v.val ≫ l = spMap q ≫ Y.G.base.ι) :
      supp d v ∈ cut d ↔ q (f - (Y.r:R)) = 0 := by
    change l (v.val (⊥ : PrimeSpectrum Ω)) ∈ (delta Y).support ↔ _
    have e : l (v.val (⊥ : PrimeSpectrum Ω)) = Y.G.base.ι (PrimeSpectrum.comap q ⊥) :=
      congrArg (fun k : sp Ω ⟶ Y.G.X => k (⊥ : PrimeSpectrum Ω)) h
    rw [e]
    exact Seat59.traceIff _ _ _ (PrimeSpectrum.comap q ⊥)
  constructor
  · rintro ⟨q,h,w⟩
    exact ⟨(atPlane q h).mpr w,(planeIff d v).mp ⟨q,h⟩⟩
  intro h
  obtain ⟨q,e⟩ := (planeIff d v).mpr h.2
  exact ⟨q,e,(atPlane q e).mp h.1⟩

def total (D : Set L) : ℕ := ∑ᶠ x : D, closedDegree d x.val

theorem count (D : Set L) (sub : D ⊆ cut d) (Q : LeafPoint P d.map → Prop)
    (ok : ∀ v, Q v ↔ supp d v ∈ D) :
    Finite {v // Q v} ∧ Nat.card {v // Q v} = total d D := by
  let U := Σ x : D, embs d x.val
  let fwd : U → {v // Q v} := fun a => ⟨liftPoint d a.1.val a.2,
    (ok _).mpr (by rw [liftSupp]; exact a.1.property)⟩
  have inj : Function.Injective fwd := by
    rintro ⟨x,e⟩ ⟨y,g⟩ h
    have t : x = y := Subtype.ext ((liftSupp d x.val e).symm.trans
      ((congrArg (fun v => supp d v.val) h).trans (liftSupp d y.val g)))
    subst y
    let _ := (res d x.val).toAlgebra
    have same : spMap e.toRingHom ≫ (L).fromSpecResidueField x.val =
        spMap g.toRingHom ≫ (L).fromSpecResidueField x.val :=
      congrArg (fun v => v.val.val) h
    have m := (cancel_mono ((L).fromSpecResidueField x.val)).mp same
    have eq : e = g := AlgHom.ext fun c => DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective m)) c
    rw [eq]
  have sur : Function.Surjective fwd := by
    rintro ⟨v,h⟩
    obtain ⟨x,e,rfl⟩ := liftAll d v
    have mem := (ok _).mp h
    rw [liftSupp] at mem
    exact ⟨⟨⟨x,mem⟩,e⟩,rfl⟩
  have := cutFinite d
  have : Finite D := Set.finite_coe_iff.mpr (Set.finite_coe_iff.mp this |>.subset sub)
  let _ := Fintype.ofFinite D
  have : ∀ x : D, Finite (embs d x.val) := fun x => (weight d _ (sub x.property)).1
  let _ : ∀ x : D, Fintype (embs d x.val) := fun x => Fintype.ofFinite _
  refine ⟨Finite.of_surjective fwd sur,(Nat.card_congr (Equiv.ofBijective fwd ⟨inj,sur⟩)).symm.trans ?_⟩
  change Nat.card (Σ x : D, embs d x.val) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,total,finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl (fun x _ => (Nat.card_eq_fintype_card.symm.trans
    (weight d _ (sub x.property)).2.1))

theorem weighted :
    (Finite {v // LevelPoint P d.map v} ∧ Connected.hits d = total d (level d)) ∧
    (Finite {v // BoundaryPoint P d.map v} ∧ Connected.infinity d = total d (boundary d)) :=
  ⟨count d _ (fun _ h => h.1) _ (levelIff d),count d _ (fun _ h => h.1) _ (boundaryIff d)⟩

end Weighted

section Positive
variable {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P)
local notation "L" => genericLeaf P d.map
local notation "l" => pullback.fst d.map (eta P)
local notation "r" => pullback.snd d.map (eta P)
local notation "Ω" => AlgebraicClosure T
attribute [local instance] Seat58.Base.openPlane

/-- A valuation with a pole on f has a centre outside the plane, on this leaf. -/
theorem centre (V : ValuationSubring F) (inV : ∀ c, Connected.embed d.t d.tr c ∈ V)
    (miss : inc f ∉ V) : ∃ x : L, outside d x := by
  obtain ⟨w,left,right,_⟩ := atGeneric P d.map d.tr d.generic
  let u := (Connected.embed d.t d.tr).codRestrict V.toSubring inV
  have eq : w ≫ r = spMap V.subtype ≫ spMap u := by rw [right,Chart.specComp]; rfl
  let sq : ValuativeCommSq r := ⟨V,F,w,spMap u,⟨eq⟩⟩
  have := proper P d.map
  have hc := (show IsProper r from inferInstance).toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  let y : sp V ⟶ L := sq.commSq.lift
  let h := y ≫ l
  have he : spMap V.subtype ≫ h = spMap inc ≫ Y.G.base.ι := by
    rw [← Category.assoc,show spMap V.subtype ≫ y = w from sq.commSq.fac_left,left]
  let a := IsLocalRing.closedPoint V
  refine ⟨y a,fun mem => miss ?_⟩
  have le : Set.range h ⊆ Set.range Y.G.base.ι := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map h.continuous).mem_open
      Y.G.base.ι.isOpenEmbedding.isOpen_range mem
  obtain ⟨q,hq⟩ := Spec.map_surjective (IsOpenImmersion.lift Y.G.base.ι h le)
  have val : spMap (V.subtype.comp q.hom) = spMap inc := by
    apply (cancel_mono Y.G.base.ι).mp
    rw [← Chart.specComp,Category.assoc]
    change spMap V.subtype ≫ Spec.map q ≫ _ = _
    have fact : Spec.map q ≫ Y.G.base.ι = h :=
      (congrArg (· ≫ Y.G.base.ι) hq).trans (IsOpenImmersion.lift_fac _ _ _)
    exact (congrArg (spMap V.subtype ≫ ·) fact).trans he
  have e : V.subtype.comp q.hom = inc := congrArg CommRingCat.Hom.hom (Spec.map_injective val)
  rw [← e]
  exact (q.hom f).property

theorem puncture (reg : R27Classification58.Regular f) : 0 < Connected.infinity d := by
  have out : d.t ∉ ℚ⟮inc f⟯ :=
    fun h => p.outside (adjoin_simple_le_iff.mpr h (Connected.factor d))
  have hi := R27Pencil59.transverse reg out
  have ht := hi.transcendental_adjoin (i := 0) (s := {(1 : Fin 2)}) (by decide)
  rw [Set.image_singleton] at ht
  have ne : ¬ _root_.IsIntegral ℚ⟮d.t⟯ (inc f) :=
    fun e => ht (IntermediateField.isAlgebraic_adjoin_iff.mp e.isAlgebraic)
  rw [R27Trace70.valuativeIntegral] at ne
  push Not at ne
  obtain ⟨V,hv,miss⟩ := ne
  obtain ⟨x,h⟩ := centre d V (fun c => hv
    (⟨_,(rangeEmbed d.t d.tr _).mpr ⟨c,rfl⟩⟩ : ℚ⟮d.t⟯)) miss
  have mem := outsideCut d h
  obtain ⟨_,e,pos⟩ := weight d x mem
  rw [← e] at pos
  obtain ⟨b⟩ := Nat.card_pos_iff.mp pos |>.1
  have := (weighted d).2.1
  have : Nonempty {v // BoundaryPoint P d.map v} :=
    ⟨liftPoint d x b,(boundaryIff d _).mpr (by rw [liftSupp]; exact ⟨mem,h⟩)⟩
  exact Nat.card_pos

/-- Follow an actual closed point of the raw ratio patch through the
finite base change. No chosen genus or marks are needed. -/
theorem hit [IrreducibleSpace P.T] (hd : 0 < f.totalDegree) (rigid : RigidPole Y)
    (g : Y.G.X ⟶ P.T) (h : Ratio.Presents p P g) : 0 < Connected.hits d := by
  obtain ⟨J,hJ,mem⟩ := p.closedPoint hd rigid
  let _ := Ideal.Quotient.field J
  let k := p.patch ⧸ J
  let b := Ideal.Quotient.mk J
  let w := Comparison.point p b
  let cart := Base.generic P d.B d.σ d.fin d.comm
  let z := (spMap w ≫ Y.G.base.ι) ≫ d.map
  have hz : z ≫ d.B = spMap (Comparison.raw p b) ≫ eta P := by
    unfold z
    erw [Category.assoc,Connected.every d g h]
    exact Comparison.overRaw p b g h
  let t := cart.lift z (spMap (Comparison.raw p b)) hz
  let e := (Spec.preimage t).hom
  have et : spMap e = t := Spec.map_preimage t
  have triangle : z = spMap e ≫ eta P := by rw [et]; exact (cart.lift_fst _ _ _).symm
  have ex : spMap (e.comp d.σ) = spMap (Comparison.raw p b) := by
    rw [← Chart.specComp,et]
    exact cart.lift_snd _ _ _
  let _ := e.toAlgebra
  have : Module.Finite T k := Comparison.finiteResidue p b Ideal.Quotient.mk_surjective e
    (fun c => ⟨d.σ c,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ex)) c⟩)
  have : Algebra.IsAlgebraic T k := Algebra.IsAlgebraic.of_finite _ _
  let j : k →ₐ[T] Ω := IsAlgClosed.lift
  let q := j.toRingHom.comp w
  let c := spMap (algebraMap T Ω)
  let a := spMap q ≫ Y.G.base.ι
  have eq : a ≫ d.map = c ≫ eta P := by
    have ew : a = spMap j.toRingHom ≫ spMap w ≫ Y.G.base.ι := by
      unfold a q
      rw [← Chart.specComp,Category.assoc]
    have act : spMap j.toRingHom ≫ spMap e = c := by
      rw [Chart.specComp,show j.toRingHom.comp e = algebraMap T Ω from j.comp_algebraMap]
    unfold z at triangle
    erw [ew,Category.assoc,triangle,← Category.assoc,act]
  have := (weighted d).1.1
  have : Nonempty {v // LevelPoint P d.map v} :=
    ⟨⟨pullback.lift a c eq,pullback.lift_snd _ _ _⟩,q,pullback.lift_fst _ _ _,
      (map_eq_zero_iff j.toRingHom j.injective).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr mem)⟩
  exact Nat.card_pos

end Positive

section Moving
variable (p : R27Transverse67.Pair Y) (h : Numerical p)
local notation "I" => realized p h

/-- On the moving row the realized diagonal agrees with the unique global
integral balance. Nothing on untouched columns is assumed about h. -/
theorem movingRow (e : Divisor Y → ℤ) (bal : R27Trace70.Balanced e) (A : Effective Y) :
    (I).dot (I).M A = dot e (I).M A := by
  change dot (diagonal (I).a (I).b h.2.choose) (I).M A = _
  simp only [dot,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  apply Finsupp.sum_congr
  intro c hc
  have nz : diff (I).a (I).b c ≠ 0 := by
    have ne := Finsupp.mem_support_iff.mp hc
    change ((I).a - ((I).a ⊓ (I).b)) c ≠ 0 at ne
    rw [Finsupp.tsub_apply,Finsupp.inf_apply] at ne
    unfold diff
    omega
  have eq : diagonal (I).a (I).b h.2.choose c = e c := by
    rw [diagonal,ite_eq_right nz,← bal (I).a (I).b (pairShift p),Int.mul_ediv_cancel_left _ nz]
  apply Finsupp.sum_congr
  intro b _
  simp only [entry,eq]

theorem movingTotal (low : Small Y) (e : Divisor Y → ℤ) (bal : R27Trace70.Balanced e) :
    dot e (I).M (I).M = 0 ∧ dot e (I).M (I).a = 0 := by
  obtain ⟨mm,mz⟩ := (I).isotropic low
  rw [← movingRow p h e bal,← movingRow p h e bal]
  exact ⟨mm,by rw [(I).strip.1,map_add,mm,mz,zero_add]⟩

variable {p} {P : Extension Y} (d : Connected.Data p P)

/-- Remaining log adjunction formula on the balanced moving row.
The integral multiplier is the actual raw degree times the section power. -/
def Formula (n : ℕ) (e : Divisor Y → ℤ) : Prop :=
  dot e (realized p h).M (realized p h).a =
    (p.m : ℤ) * Connected.degree d.σ *
    (2 * (n : ℤ) - 2 + total d (level d) + total d (boundary d))

theorem marks (low : Small Y) (reg : R27Classification58.Regular f)
    (n : ℕ) (e : Divisor Y → ℤ) (bal : R27Trace70.Balanced e) (eq : Formula h d n e) :
    ∃ a : Connected.MarksData d, a.genus = n := by
  unfold Formula at eq
  rw [(movingTotal p h low e bal).2] at eq
  have pos : (p.m : ℤ) * Connected.degree d.σ ≠ 0 := mul_ne_zero
    (by exact_mod_cast p.pos.ne') (by exact_mod_cast (Connected.degreePos d.σ d.fin).ne')
  have deg := (mul_eq_zero.mp eq.symm).resolve_left pos
  refine ⟨⟨n,puncture d reg,?_⟩,rfl⟩
  rw [(weighted d).1.2,(weighted d).2.2]
  omega

include h in
theorem split (low : Small Y) (a : Connected.MarksData d)
    (v : R) (eq : ℚ⟮inc v⟯ = ℚ⟮d.t⟯) (H : FibreRing v ≃ₐ[E v] Polynomial (E v)) :
    Plane.SplitOpen P d.map d.t := by
  let S := Connected.stein d a (realized p h) low
  change Plane.SplitOpen P S.map S.parameter
  obtain ⟨b,i,hb,sq,hi,_⟩ := Plane.planeSquare S v eq
  let e := H.toRingEquiv.toCommRingCatIso
  let j₀ := Spec.map e.hom
  have iso : IsIso j₀ := by unfold j₀; infer_instance
  refine ⟨v,eq,b,j₀ ≫ spMap (j v),j₀ ≫ i,hb,?_,?_⟩
  · exact sq.of_iso (asIso j₀).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
  rw [Category.assoc,hi]
  change spMap H.toRingEquiv.toRingHom ≫ spMap _ = _
  rw [Chart.specComp]
  exact congrArg spMap (RingHom.ext fun x => H.commutes (b x))
end Moving

section Polynomial
variable {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P)

theorem reverseAlg {z x : F} (tr : Transcendental ℚ z) (mem : z ∈ ℚ⟮x⟯) :
    IsAlgebraic ℚ⟮z⟯ x := by
  by_contra h
  have ai := R27Trace70.independentPair tr (show Transcendental ℚ⟮z⟯ x from h)
  have t := ai.transcendental_adjoin (i := 0) (s := {(1 : Fin 2)}) (by decide)
  rw [Set.image_singleton] at t
  exact t (IntermediateField.isAlgebraic_adjoin_iff.mp
    (isAlgebraic_algebraMap (R := ℚ⟮x⟯) (A := F) (⟨z,mem⟩ : ℚ⟮x⟯)))

/-- One nonconstant plane polynomial in the connected field suffices.
Normalizing may enlarge its own field. We prove equality with the connected
field by both inclusions in K. -/
theorem polynomialBase (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯)
    (w : R) (nc : ∀ c : ℚ, w ≠ MvPolynomial.C c) (mem : inc w ∈ ℚ⟮d.t⟯) :
    ∃ v : R, Transcendental ℚ v ∧ ℚ⟮inc v⟯ = ℚ⟮d.t⟯ := by
  have tw : Transcendental ℚ (inc w) := by
    apply transcendental_iff_injective.mpr
    intro a b e
    rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at e
    exact transcendental_iff_injective.mp (R27Pencil59.nonconstant nc) (inc_injective e)
  obtain ⟨v,tr,normal⟩ := R27Pencil59.normalization w nc
  have sub : ℚ⟮d.t⟯ ≤ ℚ⟮inc v⟯ := by
    apply adjoin_simple_le_iff.mpr
    obtain ⟨b,hb,hi⟩ := (restrictBase (reverseAlg tw mem)).exists_integral_multiple
    rw [Algebra.smul_def] at hi
    obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.tower_top (A := R))
    rw [← hx] at hi
    obtain ⟨l,hl⟩ := normal x (_root_.IsIntegral.tower_bot inc_injective hi)
    obtain ⟨m,hm⟩ := normal b.val (isIntegral_algebraMap (R := Algebra.adjoin ℚ {w}) (A := R) (x := b))
    have inside {a : R} {q : ℚ[X]} (e : aeval v q = a) : inc a ∈ ℚ⟮inc v⟯ := by
      apply memField
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨q,e⟩
    have n : inc b.val ≠ 0 := fun e => hb (Subtype.ext (inc_injective (e.trans (map_zero inc).symm)))
    have h := ℚ⟮inc v⟯.div_mem (inside hl) (inside hm)
    change inc x = inc b.val * d.t at hx
    rwa [hx,mul_div_cancel_left₀ _ n] at h
  exact ⟨v,tr,le_antisymm (adjoin_simple_le_iff.mpr
    ((full _).mp (reverseAlg p.trans (sub (Connected.factor d))))) sub⟩

/-- On a polynomial parametrization the denominator must be a scalar. -/
theorem omitted {a b : R} (bez : IsCoprime a b) (φ : R →+* T[X])
    (coord : φ a = C (rationalInc X) * φ b) :
    ∃ c : T, c ≠ 0 ∧ φ b = C c ∧ φ a = C (rationalInc X * c) := by
  have u : IsUnit (φ b) := (bez.symm.map φ).isUnit_of_dvd ⟨_,by rw [coord,mul_comm]⟩
  obtain ⟨c,hc,e⟩ := Polynomial.isUnit_iff.mp u
  exact ⟨c,hc.ne_zero,e.symm,by rw [coord,← e,map_mul]⟩

end Polynomial

section Param
variable {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P)
local instance : Algebra T (RatFunc T) := RatFunc.instAlgebraOfPolynomial T T

/-- Only a dominant polynomial parametrization is required. There is
no inverse map or generating condition on its image. -/
structure Cover where
  a : R
  b : R
  cop : IsCoprime a b
  den : b ≠ 0
  ratio : inc a = d.t * inc b
  φ : R →+* T[X]
  inj : Function.Injective φ
  coord : φ a = C (rationalInc X) * φ b

variable (c : Cover d)

abbrev ratIn := algebraMap T[X] (RatFunc T)
def liftField : F →+* RatFunc T :=
  IsFractionRing.lift (show Function.Injective (ratIn.comp c.φ) from
    (RatFunc.algebraMap_injective T).comp c.inj)

theorem onPlane (y : R) : liftField d c (inc y) = ratIn (c.φ y) :=
  IsFractionRing.lift_algebraMap _ y

theorem onBase : (liftField d c).comp (Connected.embed d.t d.tr) = RatFunc.C := by
  apply IsLocalization.ringHom_ext ℚ[X]⁰
  apply R27Smooth62.polyEq
  simp only [RingHom.comp_apply,Connected.embedEq,aeval_X]
  have ne : liftField d c (inc c.b) ≠ 0 :=
    (_root_.map_ne_zero (liftField d c)).mpr ((map_ne_zero_iff _ inc_injective).mpr c.den)
  apply mul_right_cancel₀ ne
  rw [← map_mul,← c.ratio,onPlane,onPlane,c.coord,map_mul,RatFunc.algebraMap_C]

theorem asScalar {y : R} {x : T} (eq : c.φ y = C x) : inc y ∈ ℚ⟮d.t⟯ := by
  apply (rangeEmbed d.t d.tr _).mpr
  refine ⟨x,(liftField d c).injective ?_⟩
  rw [onPlane,eq,RatFunc.algebraMap_C]
  exact DFunLike.congr_fun (onBase d c) x

include c in
theorem baseFromCover (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯) :
    ∃ v : R, Transcendental ℚ v ∧ ℚ⟮inc v⟯ = ℚ⟮d.t⟯ := by
  obtain ⟨u,nu,b,a⟩ := omitted c.cop c.φ c.coord
  by_cases ha : ∀ x : ℚ, c.a ≠ MvPolynomial.C x
  · exact polynomialBase d full _ ha (asScalar d c a)
  refine polynomialBase d full c.b ?_ (asScalar d c b)
  push Not at ha
  obtain ⟨x,hx⟩ := ha
  intro y hy
  have ne : inc c.b ≠ 0 := (map_ne_zero_iff _ inc_injective).mpr c.den
  have eq := (eq_div_iff ne).mpr c.ratio.symm
  rw [hx,hy] at eq
  apply d.tr
  rw [eq]
  have e (a : ℚ) : inc (MvPolynomial.C a) = algebraMap ℚ F a := by
    rw [IsScalarTower.algebraMap_apply ℚ R F]; rfl
  rw [e,e,← map_div₀]
  exact isAlgebraic_algebraMap _

include c in
theorem affineFromCover (reg : R27Classification58.Regular f) {v : R} (b : T ≃+* E v)
    (hb : ∀ H : ℚ[X], (b (rationalInc H)).val = aeval d.t H) :
    Nonempty (FibreRing v ≃ₐ[E v] Polynomial (E v)) := by
  let U := FibreRing v
  let τ := (scalar v).comp b.toRingHom
  let _ := τ.toAlgebra
  let g := (liftField d c).comp (toField v).toRingHom
  have h : (toField v).toRingHom.comp τ = Connected.embed d.t d.tr := by
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    apply RingHom.ext
    intro H
    exact ((toField v).commutes _).trans ((hb H).trans (Connected.embedEq d.t d.tr H).symm)
  have base (x : T) : g (τ x) = RatFunc.C x :=
    (congrArg (liftField d c) (DFunLike.congr_fun h x)).trans (DFunLike.congr_fun (onBase d c) x)
  have plane (x : R) : g (j v x) = ratIn (c.φ x) :=
    (congrArg (liftField d c) (toField_j v x)).trans (onPlane d c x)
  have poly (y : U) : ∃ q : T[X], g y = ratIn q := by
    obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj (R27Fibre60.S v) y
    change y * j v s.val = j v a at e
    let z : E v := ⟨_,memField (memS.mp s.property).1⟩
    let x := b.symm z
    have eq : j v s.val = τ x := by
      apply toField_injective v
      rw [toField_j]
      exact (congrArg Subtype.val (b.apply_symm_apply z)).symm.trans ((toField v).commutes _).symm
    rw [eq] at e
    have ne : g (τ x) ≠ 0 := by
      rw [← eq,plane]
      exact RatFunc.algebraMap_ne_zero ((map_ne_zero_iff _ c.inj).mpr (memS.mp s.property).2)
    refine ⟨c.φ a * C x⁻¹,?_⟩
    rw [map_mul,RatFunc.algebraMap_C,map_inv₀,← base,← plane,← e,map_mul,mul_assoc,
      mul_inv_cancel₀ ne,mul_one]
  have inj : Function.Injective g := (liftField d c).injective.comp (toField_injective v)
  have : IsDomain U := Function.Injective.isDomain g inj
  have : IsIntegrallyClosed U := isIntegrallyClosed_of_isLocalization U (R27Fibre60.S v)
    (fun _ h => mem_nonZeroDivisors_of_ne_zero (memS.mp h).2)
  let j₀ : U →ₐ[T] RatFunc T := { g with commutes' := base }
  have out : inc f ∉ ℚ⟮d.t⟯ := by
    intro mem
    have nf : d.t ∉ ℚ⟮inc f⟯ := fun e => p.outside (adjoin_simple_le_iff.mpr e (Connected.factor d))
    have t := (R27Pencil59.transverse reg nf).transcendental_adjoin
      (i := 0) (s := {(1 : Fin 2)}) (by decide)
    rw [Set.image_singleton] at t
    exact t (IntermediateField.isAlgebraic_adjoin_iff.mp
      (isAlgebraic_algebraMap (R := ℚ⟮d.t⟯) (A := F) (⟨_,mem⟩ : ℚ⟮d.t⟯)))
  have pos : 0 < (c.φ f).natDegree := by
    by_contra! h0
    exact out (asScalar d c (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)))
  obtain ⟨w,_,_,_,_,iw,hit⟩ := R27Adjoint69Marks.joint j₀ inj (j v f) _ pos (plane f)
  have sur : Function.Surjective (aeval (R := T) w) := by
    intro y
    obtain ⟨q,hq⟩ := poly y
    obtain ⟨l,hl,_⟩ := hit y q hq
    exact ⟨l,hl⟩
  let D := (AlgEquiv.ofBijective (aeval w) ⟨iw,sur⟩).symm
  let A := D.toRingEquiv.trans (Polynomial.mapEquiv b)
  refine ⟨AlgEquiv.ofRingEquiv (f := A) ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := b.surjective x
  change (D (algebraMap T U y)).map b.toRingHom = C (b y)
  rw [D.commutes]
  exact map_C _

end Param

section Bezout
open R27Terminal63 (target)
attribute [local instance] R27Smooth62.Line.op

/-- A rational expression defining a genuine map on the plane is basepoint
free in reduced form. Check the two charts over every local spectrum. -/
theorem bezout (t : F) (tr : Transcendental ℚ t) (u : sp R ⟶ target.T)
    (eq : spMap inc ≫ u = reading target t)
    (a b : R) (ab : IsRelPrime a b) (ratio : inc a = t * inc b) : IsCoprime a b := by
  apply Ideal.mem_span_pair.mp
  by_contra bad
  obtain ⟨M,hm,h⟩ := Ideal.exists_le_maximal (Ideal.span {a,b})
    (fun e => bad (by rw [e]; trivial))
  have ha : a ∈ M := h (Ideal.subset_span (by simp))
  have hb : b ∈ M := h (Ideal.subset_span (by simp))
  let A := Localization.AtPrime M
  let j := algebraMap R A
  have units (x : M.primeCompl) : IsUnit (inc x.val) := by
    apply isUnit_iff_ne_zero.mpr
    exact (map_ne_zero_iff _ inc_injective).mpr (fun e => x.property (by rw [e]; exact M.zero_mem))
  let i : A →+* F := IsLocalization.lift units
  have act (x : R) : i (j x) = inc x := IsLocalization.lift_eq units _
  let v := spMap j ≫ u
  obtain ⟨k,y,hy⟩ := standard (v (IsLocalRing.closedPoint A))
  have le : Set.range v ⊆ Set.range (target.chart k) := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map v.continuous).mem_open
      (target.chart k).isOpenEmbedding.isOpen_range ⟨y,hy⟩
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift (target.chart k) v le)
  have hv : spMap g.hom ≫ target.chart k = v :=
    (congrArg (· ≫ target.chart k) hg).trans (IsOpenImmersion.lift_fac _ _ _)
  have read : spMap (i.comp g.hom) ≫ target.chart k = reading target t := by
    rw [← Chart.specComp,Category.assoc,hv]
    unfold v
    rw [← Category.assoc,Chart.specComp,show i.comp j = inc from RingHom.ext act,eq]
  have nt : t ≠ 0 := fun e => tr (e.symm ▸ isAlgebraic_zero)
  have regular : EitherChart i t := by
    unfold reading at read
    cases k
    · have same : i.comp g.hom = (aeval (R := ℚ) t).toRingHom := congrArg CommRingCat.Hom.hom
        (Spec.map_injective ((cancel_mono (target.chart false)).mp read))
      exact .inl ⟨g.hom X,(DFunLike.congr_fun same X).trans (aeval_X _)⟩
    have mul : (aeval (R := ℚ) t).toRingHom X * (aeval (R := ℚ) t⁻¹).toRingHom X = 1 :=
      by simp [nt]
    have same : i.comp g.hom = (aeval (R := ℚ) t⁻¹).toRingHom := congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono (target.chart true)).mp (read.trans (target.overlap _ _ _ mul))))
    exact .inr ⟨g.hom X,(DFunLike.congr_fun same X).trans (aeval_X _)⟩
  have avoid (r s : R) (rs : IsRelPrime r s) (m : s ∈ M)
      (z : A) (e : inc r = i z * inc s) : False := by
    obtain ⟨⟨l,w⟩,h⟩ := IsLocalization.surj M.primeCompl z
    have q : i z * inc w.val = inc l := by rw [← act,← map_mul]; exact (congrArg i h).trans (act _)
    have dv : s ∣ r * w.val := by
      refine ⟨l,inc_injective ?_⟩
      rw [map_mul,map_mul,e,mul_right_comm,q,mul_comm]
    exact w.property (M.mem_of_dvd (rs.symm.dvd_of_dvd_mul_left dv) m)
  rcases regular with ⟨z,hz⟩|⟨z,hz⟩
  · exact avoid a b ab hb z (by rw [hz,ratio])
  exact avoid b a ab.symm ha z (by rw [hz,ratio,inv_mul_cancel_left₀ nt])

abbrev numerator (t : F) := IsFractionRing.num R t
abbrev denominator (t : F) := (IsFractionRing.den R t).val

def Parametrized {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P) : Prop :=
  ∃ φ : R →+* T[X], Function.Injective φ ∧
    φ (numerator d.t) = C (rationalInc X) * φ (denominator d.t)

open R27Smooth62 (pencil Reached)
variable {U : Blowup60.Tower f} (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))

theorem coverOf (pmap : Parametrized d) : Nonempty (Cover d) := by
  obtain ⟨φ,inj,e⟩ := pmap
  have den : denominator d.t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den R d.t).property
  have eq : inc (numerator d.t) = d.t * inc (denominator d.t) :=
    (div_eq_iff ((map_ne_zero_iff _ inc_injective).mpr den)).mp (IsFractionRing.mk'_num_den' R d.t)
  have co := bezout d.t d.tr (z.fixed.G.base.ι ≫ d.map) d.generic _ _
    (IsFractionRing.num_den_reduced R d.t) eq
  exact ⟨_,_,co,den,eq,φ,inj,e⟩

theorem descent (h : Numerical p) (low : Small z.fixed) (reg : R27Classification58.Regular f)
    (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯)
    (a : Connected.MarksData d)
    (param : Connected.hits d = 1 → Connected.infinity d = 1 → Parametrized d) :
    Connected.Descent d := by
  intro one last
  obtain ⟨c⟩ := coverOf z d (param one last)
  obtain ⟨v,_,eq⟩ := baseFromCover d c full
  let S := Connected.stein d a (realized p h) low
  obtain ⟨b,hb⟩ := Chart.changeBase S eq
  obtain ⟨H⟩ := affineFromCover d c reg b hb
  exact split h d low a v eq H
end Bezout

section Finite
open R27Terminal63 (target)
open R27Smooth62 (pencil Reached)
attribute [local instance] R27Smooth62.Line.op R27Smooth62.Line.sep

theorem finiteClosed (D : Set (PrimeSpectrum ℚ[X])) (h : IsClosed D)
    (miss : (⊥ : PrimeSpectrum ℚ[X]) ∉ D) : D.Finite := by
  obtain ⟨J,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal D).mp h
  have ne : J ≠ ⊥ := by
    intro e
    apply miss
    rw [e,PrimeSpectrum.zeroLocus_bot]
    trivial
  have inj : Function.Injective (PrimeSpectrum.asIdeal (R := ℚ[X])) := fun _ _ e => PrimeSpectrum.ext e
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).preimage (inj.injOn)).subset ?_
  intro x hx
  have le : J ≤ x.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).mp hx
  obtain ⟨Q,hq,sub⟩ := Ideal.exists_minimalPrimes_le le
  have n : Q ≠ ⊥ := fun e => ne (bot_unique (e ▸ hq.1.2))
  have e := (hq.1.1.isMaximal n).eq_of_le x.isPrime.ne_top sub
  change x.asIdeal ∈ J.minimalPrimes
  rwa [← e]

theorem lineClosed (D : Set target.T) (h : IsClosed D) (ne : D ≠ Set.univ) : D.Finite := by
  have : IrreducibleSpace target.T := Base.irreducible
  have fin (j : Bool) : ((target.chart j) ⁻¹' D).Finite := by
    apply finiteClosed _ (h.preimage (target.chart j).continuous)
    intro hb
    have sub : Set.range (target.chart j) ⊆ D := by
      rintro _ ⟨x,rfl⟩
      exact ((PrimeSpectrum.le_iff_specializes _ _ |>.mp
        (show (⊥ : PrimeSpectrum ℚ[X]) ≤ x from bot_le)).map
          (target.chart j).continuous).mem_closed h hb
    exact ne (Set.eq_univ_of_forall fun x => closure_minimal sub h
      ((target.chart j).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _) x))
  refine (Set.finite_iUnion (fun j => (fin j).image (target.chart j))).subset ?_
  intro x hx
  obtain ⟨j,y,rfl⟩ := standard x
  exact Set.mem_iUnion.mpr ⟨j,y,hx,rfl⟩

theorem lineType : LocallyOfFiniteType target.π := by
  let c : target.T.OpenCover.{0} :=
    Scheme.Cover.mkOfCovers Bool (fun _ => sp ℚ[X]) target.chart standard
  have loc := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
  apply IsZariskiLocalAtSource.of_openCover c
  suffices h : ∀ j : Bool, LocallyOfFiniteType (target.chart j ≫ target.π) from h
  intro j
  rw [R27Smooth62.ratUnique (target.chart j ≫ target.π) (spMap (algebraMap ℚ ℚ[X]))]
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℚ ℚ[X]))

variable {U : Blowup60.Tower f} (z : Reached U) {p : R27Transverse67.Pair z.fixed}
  (d : Connected.Data p (pencil target z))
local notation "Q" => pencil target z

/-- Actual finite morphism on the projective base, beyond field finiteness. -/
theorem finiteMap : IsFinite d.B := by
  have irr : IrreducibleSpace (Q).T := Base.irreducible
  let x := eta (Q) (⊥ : PrimeSpectrum T)
  have gen : IsGenericPoint x Set.univ := by
    apply isGenericPoint_def.mpr
    apply Set.eq_univ_of_forall
    intro y
    refine closure_mono ?_ ((Base.etaDominant (Q)).denseRange y)
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a (⊥ : PrimeSpectrum T)]
    exact Set.mem_singleton _
  have := proper (Q) d.map
  have sur : Surjective d.map := by
    obtain ⟨w,_,_,_⟩ := atGeneric (Q) d.map d.tr d.generic
    have mem : x ∈ Set.range d.map := by
      let a := pullback.fst d.map (eta (Q))
      let b := pullback.snd d.map (eta (Q))
      let v := w (⊥ : PrimeSpectrum F)
      refine ⟨a v,?_⟩
      have e : a ≫ d.map = b ≫ eta (Q) := pullback.condition
      exact (congrArg (fun g : genericLeaf (Q) d.map ⟶ (Q).T => g v) e).trans
        (congrArg (eta (Q)) (Subsingleton.elim _ _))
    exact ⟨fun y => (gen.specializes (Set.mem_univ y)).mem_closed d.map.isClosedMap.isClosed_range mem⟩
  have : IsProper (d.map ≫ (Q).π) := d.triangle.symm ▸ z.fixed.G.proper
  have := UniversallyClosed.of_comp_surjective d.map (Q).π
  have ty : LocallyOfFiniteType (Q).π := lineType
  have pr : IsProper (Q).π := IsProper.mk
  have : IsProper (d.B ≫ (Q).π) := (R27Smooth62.ratUnique (d.B ≫ (Q).π) (Q).π).symm ▸ pr
  have := IsProper.of_comp d.B (Q).π
  refine @IsFinite.of_isProper_of_locallyQuasiFinite _ _ d.B this ?_
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases e : y = x
  · subst y
    apply (Set.finite_singleton x).subset
    intro a ha
    obtain ⟨b,hb,_⟩ := Scheme.exists_preimage_of_isPullback (Base.generic (Q) d.B d.σ d.fin d.comm)
      a (⊥ : PrimeSpectrum T) ha
    exact hb.symm.trans (congrArg (eta (Q)) (Subsingleton.elim _ _))
  have fix : d.B x = x := (congrArg (fun g : sp T ⟶ (Q).T => g (⊥ : PrimeSpectrum T))
    d.comm).trans (congrArg (eta (Q)) (Subsingleton.elim _ _))
  refine (lineClosed (d.B ⁻¹' closure {y}) (isClosed_closure.preimage d.B.continuous) ?_).subset
    (Set.preimage_mono subset_closure)
  intro h
  have mem : d.B x ∈ closure {y} := (Set.eq_univ_iff_forall.mp h) x
  rw [fix] at mem
  exact e ((specializes_iff_mem_closure.mpr mem).antisymm (gen.specializes (Set.mem_univ y))).eq
end Finite

section Result
variable {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P)
local notation "L" => genericLeaf P d.map

theorem rationalMark (D : Set L) (sub : D ⊆ cut d) (Q : LeafPoint P d.map → Prop)
    (ok : ∀ v, Q v ↔ supp d v ∈ D) (one : Nat.card {v // Q v} = 1) :
    (∃! x : L, x ∈ D) ∧ ∀ x ∈ D, closedDegree d x = 1 := by
  obtain ⟨u,h⟩ := Nat.card_eq_one_iff_exists.mp one
  have unique (x : L) (hx : x ∈ D) (e : embs d x) : liftPoint d x e = u.val :=
    congrArg Subtype.val (h ⟨liftPoint d x e,(ok _).mpr (by rw [liftSupp]; exact hx)⟩)
  have nonempty (x : L) (hx : x ∈ D) : Nonempty (embs d x) := by
    obtain ⟨_,eq,pos⟩ := weight d x (sub hx)
    exact (Nat.card_pos_iff.mp (eq.symm ▸ pos)).1
  refine ⟨⟨supp d u.val,(ok _).mp u.property,fun x hx => ?_⟩,fun x hx => ?_⟩
  · obtain ⟨e⟩ := nonempty x hx
    exact (liftSupp d x e).symm.trans (congrArg (supp d) (unique x hx e))
  rw [← (weight d x (sub hx)).2.1]
  obtain ⟨e⟩ := nonempty x hx
  refine Nat.card_eq_one_iff_exists.mpr ⟨e,fun k => ?_⟩
  let _ := (res d x).toAlgebra
  have same : spMap k.toRingHom ≫ (L).fromSpecResidueField x =
      spMap e.toRingHom ≫ (L).fromSpecResidueField x :=
    congrArg Subtype.val ((unique x hx k).trans (unique x hx e).symm)
  have m := (cancel_mono ((L).fromSpecResidueField x)).mp same
  exact AlgHom.ext fun c => DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Spec.map_injective m)) c

/-- Even a lower bound on the log degree suffices on this rigid sector. -/
def Lower (h : Numerical p) (e : Divisor Y → ℤ) : Prop :=
  (p.m : ℤ) * Connected.degree d.σ *
    ((total d (level d) : ℤ) + total d (boundary d) - 2) ≤
      dot e (realized p h).M (realized p h).a

theorem fromLower (h : Numerical p) (low : Small Y)
    (reg : R27Classification58.Regular f) (pos : 0 < Connected.hits d)
    (e : Divisor Y → ℤ) (bal : R27Trace70.Balanced e) (bound : Lower d h e) :
    Formula h d 0 e ∧ Connected.hits d = 1 ∧ Connected.infinity d = 1 ∧
    (∃! x : L, x ∈ level d) ∧ (∀ x ∈ level d, closedDegree d x = 1) ∧
    (∃! x : L, x ∈ boundary d) ∧ (∀ x ∈ boundary d, closedDegree d x = 1) := by
  have zero := (movingTotal p h low e bal).2
  unfold Lower at bound
  rw [zero] at bound
  have m : 0 < (p.m : ℤ) * Connected.degree d.σ :=
    mul_pos (by exact_mod_cast p.pos) (by exact_mod_cast Connected.degreePos d.σ d.fin)
  have le := nonpos_of_mul_nonpos_right bound m
  have inf := puncture d reg
  have lev := (weighted d).1.2
  have bdy := (weighted d).2.2
  have one : Connected.hits d = 1 := by omega
  have last : Connected.infinity d = 1 := by omega
  obtain ⟨i,j⟩ := rationalMark d (level d) (fun _ h => h.1) _ (levelIff d) one
  refine ⟨?_,one,last,i,j,rationalMark d (boundary d) (fun _ h => h.1) _ (boundaryIff d) last⟩
  unfold Formula
  rw [zero,← lev,← bdy,one,last]
  norm_num

end Result


section Selection
open R27Terminal63 (target)
open R27Smooth62 (pencil Reached)

/-- One witness before any assumption on the log degree or rationality
of the curve. The diagonal is the unique balanced one on the given X. -/
structure Stage (p : R27Transverse67.Pair Y) (P : Extension Y) (h : Numerical p) where
  d : Connected.Data p P
  full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯
  scalar : (Connected.embed d.t d.tr).comp d.σ = Connected.embed p.q p.trans
  finite : IsFinite d.B
  composite : R27Maps70.Matches p P (d.map ≫ d.B)
  shared : R27Maps70.Matches p P d.map ↔ d.t = p.q
  ep : Divisor Y → ℤ
  balanced : R27Trace70.Balanced ep
  unique : ∀ e, R27Trace70.Balanced e → e = ep
  row : ∀ A, (realized p h).dot (realized p h).M A = dot ep (realized p h).M A
  moving : dot ep (realized p h).M (realized p h).M = 0 ∧
    dot ep (realized p h).M (realized p h).a = 0
  degreeHit : Connected.hits d = total d (level d)
  degreeBoundary : Connected.infinity d = total d (boundary d)
  hits : 0 < Connected.hits d
  puncture : 0 < Connected.infinity d

theorem ready {U : Blowup60.Tower f} (z : Reached U) (p : R27Transverse67.Pair z.fixed)
    (h : Numerical p) (free : ∀ x, PrincipalPair p (realized p h).frame x)
    (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f) (low : Small z.fixed)
    (rigid : RigidPole z.fixed) : Nonempty (Stage p (pencil target z) h) := by
  let P := pencil target z
  obtain ⟨d,full,eq,gen⟩ := construct z p (realized p h).frame free
  obtain ⟨e,bal,un,_⟩ := R27Trace70.allPairs z.fixed
  obtain ⟨g,gl⟩ := Ratio.glue p (realized p h).frame target free
  have hg : Ratio.Presents p P g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ b nz => Ratio.onPlane p (realized p h).frame target free gl b nz⟩
  have : IrreducibleSpace (pencil target z).T := Base.irreducible
  exact ⟨⟨d,full,eq,finiteMap z d,gen,matchIff d,e,bal,un,movingRow p h e bal,
    movingTotal p h low e bal,(weighted d).1.2,(weighted d).2.2,
    hit d hd rigid g hg,puncture d reg⟩⟩

def Built : Prop :=
  R27Transverse67.Work R27Transverse67.tails67 fun _ _ _ Y P =>
    ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
        (∀ x, PrincipalPair p (realized p h).frame x) → Nonempty (Stage p P h)

theorem selected : Built := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p h free
  exact ready z p h free (by omega) (domainRegular f _ ns) low rigid

/-- A remaining inequality, and only at rational marks a dominant
polynomial parametrization on the fixed plane. No inverse or base
polynomial is given. -/
def Needs {p : R27Transverse67.Pair Y} {P : Extension Y} {h : Numerical p}
    (W : Stage p P h) : Prop :=
  Lower W.d h W.ep ∧
  (Connected.hits W.d = 1 → Connected.infinity W.d = 1 →
    (∃! x, x ∈ level W.d) → (∀ x ∈ level W.d, closedDegree W.d x = 1) →
    (∃! x, x ∈ boundary W.d) → (∀ x ∈ boundary W.d, closedDegree W.d x = 1) →
    Parametrized W.d)

/-- The witness is chosen from a proved nonempty type. By proof
irrelevance the choice does not depend on the proof of nonemptiness. -/
def Residual : Prop :=
  R27Transverse67.Work R27Transverse67.tails67 fun _ _ _ Y P =>
    ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
        (∀ x, PrincipalPair p (realized p h).frame x) →
          ∀ existsStage : Nonempty (Stage p P h), Needs (Classical.choice existsStage)

theorem completeAt {U : Blowup60.Tower f} (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    {h : Numerical p} (W : Stage p (pencil target z) h)
    (low : Small z.fixed) (reg : R27Classification58.Regular f) (work : Needs W) :
    Nonempty (Connected.MarksData W.d) ∧ Connected.Descent W.d := by
  obtain ⟨fm,one,last,a,b,c,e⟩ :=
    fromLower W.d h low reg W.hits W.ep W.balanced work.1
  obtain ⟨mk,_⟩ := marks h W.d low reg 0 W.ep W.balanced fm
  exact ⟨⟨mk⟩,descent z W.d h low reg W.full mk (fun _ _ => work.2 one last a b c e)⟩

theorem reduce (work : Residual) : Lock.Target := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p h free
  have a : Nonempty (Stage p P h) :=
    selected s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb p h free
  have b := work s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb p h free a
  exact ⟨(Classical.choice a).d,completeAt z (Classical.choice a) low (domainRegular f _ ns) b⟩
end Selection

end R27Connected71
end
