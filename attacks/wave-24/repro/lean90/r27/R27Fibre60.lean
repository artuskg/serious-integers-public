import R27Pencil59

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

noncomputable section
namespace R27Fibre60
open IntermediateField TensorProduct

section Constants
variable {E F Ω ι : Type} [Field E] [Field F] [Algebra E F]
  [Field Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower E F Ω] [IsGalois F Ω]

/-- Subtract a conjugate of a normalized relation. Its distinguished
coefficient disappears, so induction forces every ratio into F. -/
theorem descendRelation (closed : ∀ z : F, IsAlgebraic E z → ∃ c : E, algebraMap E F c = z)
    {b : ι → F} (lin : LinearIndependent E b) (s : Finset ι) (a : ι → Ω)
    (alg : ∀ i, IsAlgebraic E (a i))
    (rel : ∑ i ∈ s, a i * algebraMap F Ω (b i) = 0) : ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro p hp
    by_contra np
    let c (i : ι) := a i / a p
    have cp : c p = 1 := div_self np
    have ac (i : ι) : IsAlgebraic E (c i) :=
      mem_algebraicClosure_iff.mp ((algebraicClosure E Ω).div_mem
        (mem_algebraicClosure_iff.mpr (alg i)) (mem_algebraicClosure_iff.mpr (alg p)))
    have cr : ∑ i ∈ s, c i * algebraMap F Ω (b i) = 0 := by
      simp only [c,div_mul_eq_mul_div,← Finset.sum_div,rel,zero_div]
    have fixed (i : ι) (hi : i ∈ s) (σ : Ω ≃ₐ[F] Ω) : σ (c i) = c i := by
      by_cases e : i = p
      · rw [e,cp,map_one]
      let d (j : ι) := σ (c j) - c j
      have ad (j : ι) : IsAlgebraic E (d j) := by
        apply mem_algebraicClosure_iff.mp
        exact (algebraicClosure E Ω).sub_mem
          (mem_algebraicClosure_iff.mpr ((ac j).algHom (σ.toAlgHom.restrictScalars E)))
          (mem_algebraicClosure_iff.mpr (ac j))
      have dr : ∑ j ∈ s.erase p, d j * algebraMap F Ω (b j) = 0 := by
        have eq := congrArg σ cr
        simp only [map_sum,map_mul,AlgEquiv.commutes,map_zero] at eq
        rw [Finset.sum_erase_eq_sub hp]
        simp only [d,sub_mul,Finset.sum_sub_distrib,eq,cr,cp,map_one,sub_self,zero_mul]
      exact sub_eq_zero.mp (ih _ (Finset.erase_ssubset hp) d ad dr i
        (Finset.mem_erase.mpr ⟨e,hi⟩))
    have descend (i : ι) : ∃ r : E, i ∈ s → algebraMap E Ω r = c i := by
      by_cases hi : i ∈ s
      · obtain ⟨z,hz⟩ := mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k := F) _).mpr
          (fixed i hi))
        obtain ⟨r,hr⟩ := closed z ((isAlgebraic_algebraMap_iff (algebraMap F Ω).injective).mp
          (hz.symm ▸ ac i))
        exact ⟨r,fun _ => by rw [IsScalarTower.algebraMap_apply E F Ω,hr,hz]⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose r hr using descend
    have rr : ∑ i ∈ s, r i • b i = 0 := by
      apply (algebraMap F Ω).injective
      rw [map_sum,map_zero,← cr]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply,hr i hi]
    have rp := (linearIndependent_iff'.mp lin s r rr p hp)
    exact zero_ne_one (α := Ω) (by rw [← cp,← hr p hp,rp,map_zero])

end Constants

section Extend
variable {E F : Type} [Field E] [Field F] [Algebra E F] [CharZero F]

/-- No finiteness condition on F/E or on the algebraic constants. -/
theorem algebraicTensor (closed : ∀ z : F, IsAlgebraic E z → ∃ c : E, algebraMap E F c = z)
    (L : Type) [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] :
    IsDomain (L ⊗[E] F) := by
  let Ω := AlgebraicClosure F
  let u : L →ₐ[E] Ω := IsAlgClosed.lift
  let : Algebra L Ω := u.toAlgebra
  let : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  let h := Algebra.TensorProduct.lift (R := E) (Algebra.ofId L Ω)
    (IsScalarTower.toAlgHom E F Ω) (fun _ _ => Commute.all _ _)
  let b := Module.Free.chooseBasis E F
  apply Function.Injective.isDomain h
  apply LinearMap.injective_of_linearIndependent (f := h.toLinearMap) (b.baseChange L).span_eq
  have eq : h.toLinearMap ∘ (b.baseChange L) = fun i => algebraMap F Ω (b i) := by
    funext i
    simp [h,Module.Basis.baseChange_apply]
  rw [eq,linearIndependent_iff']
  intro s a hr i hi
  simp only [Algebra.smul_def] at hr
  have m := descendRelation closed b.linearIndependent s (fun j => u (a j))
    (fun j => (Algebra.IsAlgebraic.isAlgebraic (R := E) (a j)).algHom u) hr i hi
  exact u.injective (m.trans (map_zero u).symm)

end Extend

section Spread
variable {E F L : Type} [Field E] [Field F] [Algebra E F] [Field L] [Algebra E L]

/-- Choose finitely many coefficients, including the inverse of one
nonzero coordinate. Every specialization preserves nonvanishing. -/
theorem spread {x : L ⊗[E] F} (hx : x ≠ 0) :
    ∃ t : Set L, t.Finite ∧ ∀ B : Subalgebra E L, t ⊆ B →
      ∃ z : B ⊗[E] F, Algebra.TensorProduct.map B.val (AlgHom.id E F) z = x ∧
        ∀ (D : Type) [Field D] [Algebra E D] (q : B →ₐ[E] D),
          Algebra.TensorProduct.map q (AlgHom.id E F) z ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis E F
  let a := (b.baseChange L).repr x
  obtain ⟨p,hp⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    apply hx
    apply (b.baseChange L).repr.injective
    rw [map_zero]
    exact Finsupp.ext h
  refine ⟨insert (a p)⁻¹ (Set.range a),a.finite_range.insert _,?_⟩
  intro B sub
  let c (i : Module.Free.ChooseBasisIndex E F) : B := ⟨a i,sub (Set.mem_insert_of_mem _ ⟨i,rfl⟩)⟩
  let z : B ⊗[E] F := ∑ i ∈ a.support, c i ⊗ₜ[E] b i
  have eval (D : Type) [Field D] [Algebra E D] (q : B →ₐ[E] D) :
      Algebra.TensorProduct.map q (AlgHom.id E F) z =
        ∑ i ∈ a.support, q (c i) • (b.baseChange D) i := by
    simp [z,Module.Basis.baseChange_apply,TensorProduct.smul_tmul']
  refine ⟨z,?_,?_⟩
  · rw [eval]
    have hx' := (b.baseChange L).linearCombination_repr x
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hx'
    exact hx'
  intro D _ _ q h
  rw [eval] at h
  have m := linearIndependent_iff'.mp (b.baseChange D).linearIndependent a.support
    (fun i => q (c i)) h p (Finsupp.mem_support_iff.mpr hp)
  let d : B := ⟨(a p)⁻¹,sub (Set.mem_insert _ _)⟩
  have e : c p * d = 1 := Subtype.ext (mul_inv_cancel₀ hp)
  have u := congrArg q e
  rw [map_mul,m,map_one,zero_mul] at u
  exact zero_ne_one u

/-- The two elements descend together. Injection into the original
tensor is by flatness. The common closed point has finite residue field
extension by the Jacobson theorem. -/
theorem allTensor [CharZero F]
    (closed : ∀ z : F, IsAlgebraic E z → ∃ c : E, algebraMap E F c = z)
    (L : Type) [Field L] [Algebra E L] : IsDomain (L ⊗[E] F) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left E L F
      (algebraMap E F).injective⟩
  intro x y xy
  by_contra! ne
  obtain ⟨s,hs,left⟩ := spread ne.1
  obtain ⟨t,ht,right⟩ := spread ne.2
  let B := Algebra.adjoin E (s ∪ t)
  have : Algebra.FiniteType E B := Algebra.FiniteType.adjoin_of_finite (hs.union ht)
  obtain ⟨u,hu,nu⟩ := left B (Set.Subset.trans Set.subset_union_left Algebra.subset_adjoin)
  obtain ⟨v,hv,nv⟩ := right B (Set.Subset.trans Set.subset_union_right Algebra.subset_adjoin)
  have uv : u * v = 0 := by
    have inj : Function.Injective (Algebra.TensorProduct.map B.val (AlgHom.id E F)) :=
      TensorProduct.map_injective_of_flat_flat B.val.toLinearMap (AlgHom.id E F).toLinearMap
        Subtype.val_injective Function.injective_id
    exact inj (by rw [map_mul,hu,hv,xy,map_zero])
  obtain ⟨m,hm,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let D := ↥B ⧸ m
  let : Field D := Ideal.Quotient.field m
  have : Algebra.FiniteType E D := Algebra.FiniteType.quotient E m
  have : Module.Finite E D := finite_of_finite_type_of_isJacobsonRing E D
  have : IsDomain (D ⊗[E] F) := algebraicTensor closed D
  let q : B →ₐ[E] D := Ideal.Quotient.mkₐ E m
  exact mul_ne_zero (nu D q) (nv D q) (by rw [← map_mul,uv,map_zero])

/-- Pass to the actual subring by an injective tensor map. -/
theorem subringTensor [CharZero F]
    (closed : ∀ z : F, IsAlgebraic E z → ∃ c : E, algebraMap E F c = z)
    {A : Type} [CommRing A] [Algebra E A] (i : A →ₐ[E] F) (hi : Function.Injective i)
    (L : Type) [Field L] [Algebra E L] : IsDomain (A ⊗[E] L) := by
  have : IsDomain (L ⊗[E] F) := allTensor closed L
  let g := Algebra.TensorProduct.map (AlgHom.id E L) i
  have gi : Function.Injective g :=
    TensorProduct.map_injective_of_flat_flat (AlgHom.id E L).toLinearMap i.toLinearMap
      Function.injective_id hi
  have : IsDomain (L ⊗[E] A) := Function.Injective.isDomain g gi
  exact Function.Injective.isDomain (Algebra.TensorProduct.comm E A L)
    (Algebra.TensorProduct.comm E A L).injective

end Spread

section Scheme
open CategoryTheory AlgebraicGeometry

/-- This is the scheme predicate, including arbitrary field-valued points. -/
theorem specGeometric {E A : Type} [Field E] [CommRing A] [Algebra E A]
    (h : ∀ (L : Type) [Field L] [Algebra E L], IsDomain (A ⊗[E] L)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E A))) := by
  rw [geometricallyIntegral_iff]
  intro L _ y Z fst snd sq
  let : Algebra E L := (Spec.preimage y).hom.toAlgebra
  have e : y = Spec.map (CommRingCat.ofHom (algebraMap E L)) := (Spec.map_preimage y).symm
  rw [e] at sq
  have : IsDomain (A ⊗[E] L) := h L
  exact AlgebraicGeometry.IsIntegral.of_isIso (sq.isoPullback ≪≫ pullbackSpecIso E A L).inv

end Scheme

open R27Classification58 R27Pencil59 Polynomial
open OAI.NumberTheory.Vojta CategoryTheory AlgebraicGeometry
open PolynomialValues.Arithmetic.Deduction.BinaryValues Row27 Seat54
open scoped nonZeroDivisors

abbrev BaseRing (f : R) := ↥(Algebra.adjoin ℚ {f})
abbrev E (f : R) := ↥ℚ⟮inc f⟯
def S (f : R) : Submonoid R := Algebra.algebraMapSubmonoid R (BaseRing f)⁰
abbrev FibreRing (f : R) := Localization (S f)
abbrev j (f : R) := algebraMap R (FibreRing f)

theorem memS {f x : R} : x ∈ S f ↔ x ∈ Algebra.adjoin ℚ {f} ∧ x ≠ 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property,fun e => mem_nonZeroDivisors_iff_ne_zero.mp ha (Subtype.ext e)⟩
  rintro ⟨h,n⟩
  exact ⟨⟨x,h⟩,mem_nonZeroDivisors_iff_ne_zero.mpr (fun e => n (congrArg Subtype.val e)),rfl⟩

theorem j_injective (f : R) : Function.Injective (j f) :=
  IsLocalization.injective _ (M := S f) fun _ h =>
    mem_nonZeroDivisors_of_ne_zero (memS.mp h).2

def baseMap (f : R) : BaseRing f →+* E f :=
  (algebraMap (BaseRing f) K).codRestrict ℚ⟮inc f⟯ fun a => memField a.property

scoped instance baseAlg (f : R) : Algebra (BaseRing f) (E f) := (baseMap f).toAlgebra

scoped instance baseFraction (f : R) : IsFractionRing (BaseRing f) (E f) := by
  have : FaithfulSMul (BaseRing f) (E f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ e =>
      Subtype.ext (inc_injective (congrArg Subtype.val e))
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,e⟩ := (mem_adjoin_simple_iff ℚ _).mp z.property
  have m (p : ℚ[X]) : aeval f p ∈ Algebra.adjoin ℚ {f} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p,rfl⟩
  refine ⟨⟨_,m a⟩,⟨_,m b⟩,Subtype.ext ?_⟩
  rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at e
  exact e

def scalar (f : R) : E f →+* FibreRing f :=
  IsLocalization.lift (M := (BaseRing f)⁰) (g := (j f).comp (algebraMap (BaseRing f) R))
    fun a => IsLocalization.map_units (FibreRing f) (⟨a.val.val,memS.mpr ⟨a.val.property,
      fun e => mem_nonZeroDivisors_iff_ne_zero.mp a.property (Subtype.ext e)⟩⟩ : S f)

scoped instance fibreAlg (f : R) : Algebra (E f) (FibreRing f) := (scalar f).toAlgebra

theorem scalar_base (f : R) (a : BaseRing f) :
    scalar f (baseMap f a) = j f a.val := by
  unfold scalar
  exact IsLocalization.lift_eq _ a

scoped instance baseTower (f : R) : IsScalarTower (BaseRing f) (E f) (FibreRing f) :=
  IsScalarTower.of_algebraMap_eq fun x => (scalar_base f x).symm

def toField (f : R) : FibreRing f →ₐ[E f] K :=
  let h (y : S f) : IsUnit (inc y.val) := isUnit_iff_ne_zero.mpr fun e =>
    (memS.mp y.property).2 (inc_injective (e.trans (map_zero inc).symm))
  let g : FibreRing f →+* K := IsLocalization.lift h
  have eq : g.comp (scalar f) = algebraMap (E f) K := by
    apply IsLocalization.ringHom_ext (BaseRing f)⁰
    apply RingHom.ext
    intro a
    change g (scalar f (baseMap f a)) = inc a.val
    rw [scalar_base]
    exact IsLocalization.lift_eq h a.val
  { g with commutes' := fun x => DFunLike.congr_fun eq x }

theorem toField_j (f : R) (x : R) : toField f (j f x) = inc x := by
  unfold toField
  exact IsLocalization.lift_eq _ x

theorem toField_injective (f : R) : Function.Injective (toField f) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := S f) _ (toField f).toRingHom
  intro x hx
  change toField f (j f x) = 0 at hx
  rw [toField_j] at hx
  rw [inc_injective (hx.trans (map_zero inc).symm),map_zero]

/-- All extensions of the actual generic affine coordinate ring. -/
theorem geometricDomain {f : R} (reg : Regular f)
    (L : Type) [Field L] [Algebra (E f) L] : IsDomain (FibreRing f ⊗[E f] L) := by
  apply subringTensor _ (toField f) (toField_injective f)
  intro z hz
  exact ⟨⟨z,relativelyClosed reg z hz⟩,rfl⟩

theorem closureDomain {f : R} (reg : Regular f) :
    IsDomain (Localization (S f) ⊗[E f] AlgebraicClosure (E f)) :=
  geometricDomain reg _

theorem geometric {f : R} (reg : Regular f) : GeometricallyIntegral (spMap (scalar f)) :=
  specGeometric (E := E f) (A := FibreRing f) (geometricDomain reg)

theorem geometricOn {f : R} {D : Set Plane} (ns : ¬SingleParameter D (value (liftRat f))) :
    GeometricallyIntegral (spMap (scalar f)) :=
  geometric (domainRegular f D ns)

section Parameter

def param (f : R) : ℚ[X] →+* E f :=
  (inc.comp (atBase f)).codRestrict ℚ⟮inc f⟯ fun p => memField (v := f) (x := atBase f p) (by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p,rfl⟩)

theorem commute (f : R) (p : ℚ[X]) : scalar f (param f p) = j f (atBase f p) := by
  have h : atBase f p ∈ Algebra.adjoin ℚ {f} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p,rfl⟩
  exact scalar_base f ⟨_,h⟩

theorem parameterKer {f : R} (tr : Transcendental ℚ f) :
    RingHom.ker (atBase f) = ⊥ ∧ RingHom.ker (param f) = ⊥ := by
  have h : Function.Injective (atBase f) := transcendental_iff_injective.mp tr
  exact ⟨(RingHom.injective_iff_ker_eq_bot _).mp h,
    (RingHom.injective_iff_ker_eq_bot _).mp fun _ _ e =>
      h (inc_injective (congrArg Subtype.val e))⟩

scoped instance parameterAlg (f : R) : Algebra ℚ[X] (E f) := (param f).toAlgebra

theorem parameterFraction {f : R} (tr : Transcendental ℚ f) : IsFractionRing ℚ[X] (E f) := by
  have : FaithfulSMul ℚ[X] (E f) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((RingHom.injective_iff_ker_eq_bot (param f)).mpr (parameterKer tr).2)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,e⟩ := (mem_adjoin_simple_iff ℚ _).mp z.property
  refine ⟨a,b,Subtype.ext ?_⟩
  rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at e
  exact e

theorem mappedDenominators {f : R} (tr : Transcendental ℚ f) :
    Submonoid.map (atBase f) ℚ[X]⁰ = S f := by
  have h : Function.Injective (atBase f) := transcendental_iff_injective.mp tr
  ext x
  rw [memS,Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,rfl⟩,fun e => mem_nonZeroDivisors_iff_ne_zero.mp hp
      (h (e.trans (map_zero (atBase f)).symm))⟩
  rintro ⟨⟨p,rfl⟩,ne⟩
  exact ⟨p,mem_nonZeroDivisors_of_ne_zero (fun e => ne (by rw [e,map_zero])),rfl⟩

/-- The actual generic point of the polynomial parameter line, pulled
back along the plane pencil. Both projections are specified. -/
theorem genericSquare {f : R} (tr : Transcendental ℚ f) :
    IsPullback (spMap (j f)) (spMap (scalar f)) (spMap (atBase f)) (spMap (param f)) := by
  have := parameterFraction tr
  have : IsLocalization (Submonoid.map (atBase f) ℚ[X]⁰) (FibreRing f) := by
    rw [mappedDenominators tr]
    infer_instance
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (atBase f) (scalar f)
      (RingHom.ext (commute f)) ℚ[X]⁰)

/-- Comparison as algebras over the parameter field, including inverse
formulas for both generators of the pushout. -/
theorem tensorPresentation {f : R} (tr : Transcendental ℚ f) :
    letI := (atBase f).toAlgebra
    ∃ e : E f ⊗[ℚ[X]] R ≃ₐ[E f] FibreRing f,
      (∀ a x, e (a ⊗ₜ[ℚ[X]] x) = scalar f a * j f x) ∧
      (∀ x, e.symm (j f x) = 1 ⊗ₜ[ℚ[X]] x) ∧
      (∀ a, e.symm (scalar f a) = a ⊗ₜ[ℚ[X]] 1) := by
  let _ := (atBase f).toAlgebra
  have : IsScalarTower ℚ[X] R (FibreRing f) := inferInstance
  have : IsScalarTower ℚ[X] (E f) (FibreRing f) :=
    IsScalarTower.of_algebraMap_eq fun x => (commute f x).symm
  have := parameterFraction tr
  have : IsLocalization (Algebra.algebraMapSubmonoid R ℚ[X]⁰) (FibreRing f) := by
    change IsLocalization (Submonoid.map (atBase f) ℚ[X]⁰) (FibreRing f)
    rw [mappedDenominators tr]
    infer_instance
  have : Algebra.IsPushout ℚ[X] (E f) R (FibreRing f) :=
    (Algebra.isPushout_of_isLocalization ℚ[X]⁰ (E f) R (FibreRing f)).symm
  exact ⟨Algebra.IsPushout.equiv ℚ[X] (E f) R (FibreRing f),
    Algebra.IsPushout.equiv_tmul _ _ _ _,Algebra.IsPushout.equiv_symm_algebraMap_right _ _ _ _,
    Algebra.IsPushout.equiv_symm_algebraMap_left _ _ _ _⟩

end Parameter

section Equation

abbrev graph (f : R) : Ideal (PlaneL (E f)) :=
  Ideal.span {extend (E f) f - MvPolynomial.C (param f X)}

def evaluate (f : R) : PlaneL (E f) →+* FibreRing f :=
  MvPolynomial.eval₂Hom (scalar f) fun i => j f (MvPolynomial.X i)

theorem evaluate_C (f : R) (a : E f) : evaluate f (MvPolynomial.C a) = scalar f a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem evaluate_X (f : R) (i : Fin 2) : evaluate f (MvPolynomial.X i) = j f (MvPolynomial.X i) :=
  MvPolynomial.eval₂_X _ _ _

theorem evaluate_extend (f x : R) : evaluate f (extend (E f) x) = j f x := by
  suffices (evaluate f).comp (extend (E f)) = j f from DFunLike.congr_fun this x
  apply MvPolynomial.ringHom_ext
  · exact fun r => DFunLike.congr_fun (RingHom.ext_rat
      (((evaluate f).comp (extend (E f))).comp MvPolynomial.C) ((j f).comp MvPolynomial.C)) r
  intro i
  rw [RingHom.comp_apply,MvPolynomial.map_X,evaluate_X]

theorem graph_le (f : R) : graph f ≤ RingHom.ker (evaluate f) := by
  rw [graph,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_sub,evaluate_extend,evaluate_C,
    commute,baseX,sub_self]

abbrev quotientMap (f : R) := Ideal.Quotient.mk (graph f)
abbrev onPlane (f : R) := (quotientMap f).comp (extend (E f))
abbrev onBase (f : R) := (quotientMap f).comp MvPolynomial.C

theorem onPlane_base (f : R) : (onPlane f).comp (atBase f) = (onBase f).comp (param f) := by
  apply Polynomial.ringHom_ext
  · intro c
    exact DFunLike.congr_fun (RingHom.ext_rat (((onPlane f).comp (atBase f)).comp C)
      (((onBase f).comp (param f)).comp C)) c
  rw [RingHom.comp_apply,baseX,RingHom.comp_apply]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem graphUnits (f : R) (a : S f) : IsUnit (onPlane f a.val) := by
  obtain ⟨h,ne⟩ := memS.mp a.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := h
  change atBase f p = a.val at hp
  have nz : param f p ≠ 0 := fun e => ne (hp ▸ inc_injective
    ((show inc (atBase f p) = 0 from congrArg Subtype.val e).trans (map_zero inc).symm))
  rw [← hp,← RingHom.comp_apply,onPlane_base,RingHom.comp_apply]
  exact (isUnit_iff_ne_zero.mpr nz).map _

def fromFibre (f : R) : FibreRing f →+* (PlaneL (E f) ⧸ graph f) :=
  IsLocalization.lift (graphUnits f)

theorem fromFibre_j (f x : R) : fromFibre f (j f x) = onPlane f x :=
  IsLocalization.lift_eq (graphUnits f) x

theorem fromFibre_scalar (f : R) (a : E f) : fromFibre f (scalar f a) = onBase f a := by
  suffices (fromFibre f).comp (scalar f) = onBase f from DFunLike.congr_fun this a
  apply IsLocalization.ringHom_ext (BaseRing f)⁰
  apply RingHom.ext
  intro b
  have repr (x : R) (hx : x ∈ Algebra.adjoin ℚ {f}) : ∃ p : ℚ[X], aeval f p = x := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  obtain ⟨p,hp⟩ := repr b.val b.property
  have hb : b = ⟨aeval f p,by rw [hp]; exact b.property⟩ := Subtype.ext hp.symm
  rw [hb]
  change fromFibre f (scalar f (param f p)) = onBase f (param f p)
  rw [commute,fromFibre_j]
  exact DFunLike.congr_fun (onPlane_base f) p

theorem from_evaluate (f : R) : (fromFibre f).comp (evaluate f) = quotientMap f := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,evaluate_C,fromFibre_scalar]
    rfl
  intro i
  rw [RingHom.comp_apply,evaluate_X,fromFibre_j,onPlane,RingHom.comp_apply,MvPolynomial.map_X]

theorem evaluationKernel (f : R) : RingHom.ker (evaluate f) = graph f := by
  refine le_antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_) (graph_le f)
  change quotientMap f x = 0
  rw [← from_evaluate,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

def toFibre (f : R) : (PlaneL (E f) ⧸ graph f) →+* FibreRing f :=
  Ideal.Quotient.lift _ (evaluate f) (fun _ h => graph_le f h)

def presentation (f : R) : (PlaneL (E f) ⧸ graph f) ≃+* FibreRing f :=
  { toFibre f with
    invFun := fromFibre f
    left_inv := by
      have e : (fromFibre f).comp (toFibre f) = RingHom.id _ :=
        Ideal.Quotient.ringHom_ext (from_evaluate f)
      exact fun x => DFunLike.congr_fun e x
    right_inv := by
      have e : (toFibre f).comp (fromFibre f) = RingHom.id _ := by
        apply IsLocalization.ringHom_ext (S f)
        apply RingHom.ext
        intro x
        change toFibre f (fromFibre f (j f x)) = j f x
        rw [fromFibre_j]
        exact evaluate_extend f x
      exact fun x => DFunLike.congr_fun e x }

theorem evaluationSurjective (f : R) : Function.Surjective (evaluate f) := by
  intro x
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective ((presentation f).symm x)
  exact ⟨p,show presentation f (quotientMap f p) = x by
    rw [show quotientMap f p = _ from hp,RingEquiv.apply_symm_apply]⟩

end Equation

section Line

/-- A line over the actual parameter field suffices. Its coordinate
need not extend to the whole plane. -/
theorem lineCoordinate {f : R} (tr : Transcendental ℚ f)
    (e : FibreRing f ≃ₐ[E f] Polynomial (E f)) : ∃ w, Coordinate f w := by
  have := parameterFraction tr
  let ρ := IsLocalization.algEquiv ℚ[X]⁰ (E f) T
  let σ := Polynomial.mapEquiv ρ.toRingEquiv
  let φ := σ.toRingHom.comp (e.toRingEquiv.toRingHom.comp (j f))
  have base (p : ℚ[X]) : φ (atBase f p) = C (rationalInc p) := by
    change σ (e (j f (atBase f p))) = _
    rw [← commute]
    change σ (e (algebraMap (E f) (FibreRing f) (param f p))) = _
    rw [e.commutes]
    change Polynomial.map ρ.toRingEquiv.toRingHom (C (param f p)) = _
    rw [map_C]
    exact congrArg C (ρ.commutes p)
  apply clearCoordinate φ (σ.injective.comp (e.injective.comp (j_injective f))) base
  obtain ⟨⟨x,s⟩,h⟩ := IsLocalization.surj (S f) (e.symm X)
  obtain ⟨hs,ns⟩ := memS.mp s.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
  obtain ⟨p,hp⟩ := hs
  change atBase f p = s.val at hp
  refine ⟨p,x,fun z => ns (by rw [← hp,z,map_zero]),?_⟩
  change e.symm X * j f s.val = j f x at h
  change σ (e (j f x)) = _
  rw [← h,map_mul,e.apply_symm_apply,map_mul,← hp,mul_comm]
  change φ (atBase f p) * Polynomial.map ρ.toRingEquiv.toRingHom X = _
  rw [base,map_X]

end Line

section Restriction
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- A base ratio, if regular with nonzero denominator on a fibre,
specializes to a scalar there. No smoothness or primality is assumed. -/
theorem constantRestriction {f P Q : R} (tr : Transcendental ℚ f) (nq : Q ≠ 0)
    (hr : inc P / inc Q ∈ ℚ⟮inc f⟯) (r : ℚ)
    (survives : ¬ f - MvPolynomial.C r ∣ Q) :
    ∃ c : ℚ, f - MvPolynomial.C r ∣ P - MvPolynomial.C c * Q := by
  let u := inc.comp (atBase f)
  have iu : Function.Injective u := inc_injective.comp
    ((RingHom.injective_iff_ker_eq_bot _).mpr (parameterKer tr).1)
  let v : T →+* K := IsFractionRing.lift iu
  have ve (p : ℚ[X]) : v (rationalInc p) = inc (atBase f p) :=
    IsFractionRing.lift_algebraMap iu p
  obtain ⟨a,b,h⟩ := (mem_adjoin_simple_iff ℚ _).mp hr
  rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at h
  let z := rationalInc a / rationalInc b
  have vz : v z = inc P / inc Q := by
    unfold z
    rw [map_div₀,ve,ve]
    exact h.symm
  have eq : P * atBase f z.denom = Q * atBase f z.num := by
    have eq' : inc P / inc Q = inc (atBase f z.num) / inc (atBase f z.denom) := by
      rw [← vz,← ve,← ve,← map_div₀]
      exact congrArg v z.num_div_denom.symm
    have d := (map_ne_zero_iff u iu).mpr z.denom_ne_zero
    apply inc_injective
    rw [map_mul,map_mul,mul_comm (inc Q)]
    exact (div_eq_div_iff ((map_ne_zero_iff inc inc_injective).mpr nq) d).mp eq'
  let I := Ideal.span {f - MvPolynomial.C r}
  let q := Ideal.Quotient.mk I
  have nq' : q Q ≠ 0 := fun e => survives
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
  have ev : q.comp (atBase f) = (q.comp MvPolynomial.C).comp (evalRingHom r) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    simp only [RingHom.comp_apply,baseX,coe_evalRingHom,eval_X]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  let c := q.comp (MvPolynomial.C : ℚ →+* R)
  have residue (p : ℚ[X]) : q (atBase f p) = c (p.eval r) := DFunLike.congr_fun ev p
  have e := congrArg q eq
  rw [map_mul,map_mul,residue,residue] at e
  have d : z.denom.eval r ≠ 0 := by
    intro ez
    have hn : z.num.eval r ≠ 0 := by
      have cop := (RatFunc.isCoprime_num_denom z).map (evalRingHom r)
      intro en
      simp [ez,en] at cop
    rw [ez,map_zero,mul_zero] at e
    apply nq'
    calc
      q Q = q Q * c (z.num.eval r) * c (z.num.eval r)⁻¹ := by
        rw [mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,mul_one]
      _ = 0 := by rw [← e,zero_mul]
  refine ⟨z.num.eval r / z.denom.eval r,Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  change q _ = 0
  rw [map_sub,sub_eq_zero,map_mul,mul_comm]
  change q P = q Q * c _
  rw [div_eq_mul_inv,map_mul,← mul_assoc,← e,mul_assoc,← map_mul,mul_inv_cancel₀ d,
    map_one,mul_one]

/-- A section in the kernel of restriction and two with independent
restrictions suffice, in possibly different powers on the same model. -/
theorem crossOfRestriction {X₀ : Scheme.{0}} {π : X₀ ⟶ sp ℚ} {L : X₀.Modules}
    {f : R} {r : ℕ} (A : Seat58.Adjoint π L f r) (reg : Regular f)
    {a b : ℕ} {H P Q : R} (ha : 0 < a) (hH : H ≠ 0)
    (kernel : (f - (r:R)) * H ∈ A.W a)
    (p : P ∈ A.W b) (q : Q ∈ A.W b)
    (nq : ¬ f - (r:R) ∣ Q) (ind : ∀ c : ℚ, ¬ f - (r:R) ∣ P - MvPolynomial.C c * Q) :
    Cross A := by
  have ng : inc (f - (r:R)) ≠ 0 := (map_ne_zero_iff inc inc_injective).mpr
    (sub_ne_zero.mpr (by simpa using reg.1 r))
  have h : H ∈ A.W a := by
    apply (A.regular a H).mpr
    intro i
    have m := (A.regular _ _).mp kernel i
    rw [map_mul,mul_assoc] at m
    have keep := (A.R i).mul_mem (A.inverse i) m
    rw [inv_mul_cancel_left₀ ng] at keep
    exact keep
  have fh := (A.W a).add_mem kernel ((A.W a).smul_mem (r : ℚ) h)
  rw [Algebra.smul_def,map_natCast,sub_mul,sub_add_cancel] at fh
  have n : Q ≠ 0 := fun e => nq (by rw [e]; exact dvd_zero _)
  refine ⟨a,b,H,P,Q,ha,hH,n,h,fh,p,q,?_⟩
  intro member
  obtain ⟨c,hc⟩ := constantRestriction (nonconstant reg.1) n member r (by simpa using nq)
  exact ind c (by simpa using hc)

end Restriction

section Descent
variable {L : Type} [Field L] [Algebra ℚ L]

/-- No choice of scale or ordering of the two primes. -/
def doubleSupport (f : R) (b : L) (m n : ℕ) : Prop :=
  ∃ A B : PlaneL L, Prime A ∧ Prime B ∧ ¬Associated A B ∧
    Associated (A^m * B^n) (extend L f - MvPolynomial.C b)

theorem actRational (σ : L ≃ₐ[ℚ] L) (p : R) : act σ (extend L p) = extend L p := by
  unfold act extend
  rw [MvPolynomial.map_map,RingHom.ext_rat
    (σ.toRingEquiv.toRingHom.comp (algebraMap ℚ L)) (algebraMap ℚ L)]

theorem actPrime (σ : L ≃ₐ[ℚ] L) {A : PlaneL L} (p : Prime A) : Prime (act σ A) :=
  (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv)).mpr p

theorem actSeparate (σ : L ≃ₐ[ℚ] L) {A B : PlaneL L} (ne : ¬Associated A B) :
    ¬Associated (act σ A) (act σ B) := by
  intro h
  let g := MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv
  change Associated (g A) (g B) at h
  exact ne (by simpa using Associated.map g.symm h)

theorem doubleValue [IsGalois ℚ L] {f : R} {b : L} {m n : ℕ} (pair : doubleSupport f b m n)
    (unique : ∀ a : L, doubleSupport f a m n → a = b) :
    ∃ β : ℚ, algebraMap ℚ L β = b := by
  obtain ⟨A,B,p,q,ne,h⟩ := pair
  apply mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro σ
  refine unique _ ⟨act σ A,act σ B,actPrime σ p,actPrime σ q,actSeparate σ ne,?_⟩
  have e := Associated.map (act σ) h
  rw [map_mul,map_pow,map_pow,map_sub,actRational,MvPolynomial.map_C] at e
  exact e

omit [Algebra ℚ L] in
theorem normalizeAt (x : Fin 2 → L) {A : PlaneL L} (h : MvPolynomial.eval x A ≠ 0) :
    ∃ B, Associated A B ∧ MvPolynomial.eval x B = 1 := by
  let u := (isUnit_iff_ne_zero.mpr (inv_ne_zero h)).map (MvPolynomial.C (σ := Fin 2))
  refine ⟨A * MvPolynomial.C (MvPolynomial.eval x A)⁻¹,⟨u.unit,rfl⟩,?_⟩
  rw [map_mul,MvPolynomial.eval_C,mul_inv_cancel₀ h]

omit [Algebra ℚ L] in
theorem normalizedEq {x : Fin 2 → L} {A B : PlaneL L} (e : Associated A B)
    (ha : MvPolynomial.eval x A = 1) (hb : MvPolynomial.eval x B = 1) : A = B := by
  obtain ⟨u,rfl⟩ := e
  obtain ⟨a,_,hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [map_mul,ha,one_mul,hu,MvPolynomial.eval_C] at hb
  rw [hu,hb,map_one,mul_one]

/-- Normalize at a single rational point off the special fibre. The
new coefficient is the rational value difference at this same point. -/
theorem normalizeSupport {f : R} (nc : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    {β : ℚ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (pair : doubleSupport f (algebraMap ℚ L β) m n) :
    ∃ (A B : PlaneL L) (c : ℚ) (x : Fin 2 → ℚ),
      Prime A ∧ Prime B ∧ ¬Associated A B ∧ c ≠ 0 ∧
      MvPolynomial.eval (algebraMap ℚ L ∘ x) A = 1 ∧
      MvPolynomial.eval (algebraMap ℚ L ∘ x) B = 1 ∧
      extend L f = extend L (MvPolynomial.C β) + extend L (MvPolynomial.C c) * (A^m*B^n) := by
  obtain ⟨U,V,p,q,ne,h⟩ := pair
  obtain ⟨x,hx⟩ : ∃ x : Fin 2 → ℚ, MvPolynomial.eval x f ≠ β := by
    by_contra! e
    exact nc β (MvPolynomial.funext fun a => by rw [e,MvPolynomial.eval_C])
  let y := algebraMap ℚ L ∘ x
  let ev := MvPolynomial.eval y
  let c := MvPolynomial.eval x f - β
  have cn : c ≠ 0 := sub_ne_zero.mpr hx
  have ec : ev (extend L f - MvPolynomial.C (algebraMap ℚ L β)) = algebraMap ℚ L c := by
    unfold c ev y extend
    rw [map_sub,MvPolynomial.eval_C,← MvPolynomial.map_eval,map_sub]
  have nz : ev (U^m * V^n) ≠ 0 := (Associated.map ev h).ne_zero_iff.mpr
    (by rw [ec]; exact (_root_.map_ne_zero (algebraMap ℚ L)).mpr cn)
  have nu : ev U ≠ 0 := fun e => nz (by rw [map_mul,map_pow,e,zero_pow hm.ne',zero_mul])
  have nv : ev V ≠ 0 := fun e => nz (by rw [map_mul,map_pow,map_pow,e,zero_pow hn.ne',mul_zero])
  obtain ⟨A,ua,ha⟩ := normalizeAt y nu
  obtain ⟨B,vb,hb⟩ := normalizeAt y nv
  refine ⟨A,B,c,x,ua.prime p,vb.prime q,fun ab => ne (ua.trans (ab.trans vb.symm)),cn,ha,hb,?_⟩
  have both : Associated (U^m * V^n) (A^m * B^n) :=
    associated_of_dvd_dvd
      (mul_dvd_mul (pow_dvd_pow_of_dvd ua.dvd m) (pow_dvd_pow_of_dvd vb.dvd n))
      (mul_dvd_mul (pow_dvd_pow_of_dvd ua.symm.dvd m) (pow_dvd_pow_of_dvd vb.symm.dvd n))
  obtain ⟨u,hu⟩ := both.symm.trans h
  obtain ⟨a,_,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [he] at hu
  rw [← hu] at ec
  unfold ev at ec
  rw [map_mul,map_mul,map_pow,map_pow,ha,hb,one_pow,one_pow,one_mul,one_mul,
    MvPolynomial.eval_C] at ec
  rw [ec,mul_comm] at hu
  rw [MvPolynomial.map_C,MvPolynomial.map_C,hu,add_sub_cancel]

theorem permutes {f : R} {β c : ℚ} {A B : PlaneL L} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hc : c ≠ 0) (p : Prime A) (q : Prime B)
    (ne : ¬Associated A B) {x : Fin 2 → ℚ}
    (ha : MvPolynomial.eval (algebraMap ℚ L ∘ x) A = 1)
    (hb : MvPolynomial.eval (algebraMap ℚ L ∘ x) B = 1)
    (eq : extend L f = extend L (MvPolynomial.C β) + extend L (MvPolynomial.C c) * (A^m*B^n))
    (σ : L ≃ₐ[ℚ] L) :
    (act σ A = A ∧ act σ B = B) ∨ (act σ A = B ∧ act σ B = A ∧ m = n) := by
  let y := algebraMap ℚ L ∘ x
  have one (U : PlaneL L) (h : MvPolynomial.eval y U = 1) :
      MvPolynomial.eval y (act σ U) = 1 := by
    have fix : σ.toRingEquiv.toRingHom ∘ y = y := funext fun _ => σ.commutes _
    have e := MvPolynomial.map_eval σ.toRingEquiv.toRingHom y U
    rw [fix,h,map_one] at e
    exact e.symm
  have nz : extend L (MvPolynomial.C c) ≠ 0 := by
    rw [MvPolynomial.map_C]
    exact (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr ((_root_.map_ne_zero (algebraMap ℚ L)).mpr hc)
  have prod : act σ A ^ m * act σ B ^ n = A^m * B^n := by
    have e := congrArg (act σ) eq
    rw [actRational,map_add,actRational,map_mul,actRational,map_mul,map_pow,map_pow,eq] at e
    exact mul_left_cancel₀ nz (add_left_cancel e).symm
  have which (U : PlaneL L) (h : Prime U) (h1 : MvPolynomial.eval y U = 1)
      (d : U ∣ A^m*B^n) : U = A ∨ U = B := by
    rcases h.dvd_or_dvd d with d|d
    · exact Or.inl (normalizedEq (h.associated_of_dvd p (h.dvd_of_dvd_pow d)) h1 ha)
    exact Or.inr (normalizedEq (h.associated_of_dvd q (h.dvd_of_dvd_pow d)) h1 hb)
  have diff : act σ A ≠ act σ B := fun e => actSeparate σ ne (Associated.of_eq e)
  have left := which _ (actPrime σ p) (one A ha)
    (by rw [← prod]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hm.ne') _)
  have right := which _ (actPrime σ q) (one B hb)
    (by rw [← prod]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hn.ne') _)
  rcases left with a|a
  · exact Or.inl ⟨a,right.resolve_left (fun b => diff (a.trans b.symm))⟩
  have b := right.resolve_right (fun b => diff (a.trans b.symm))
  refine Or.inr ⟨a,b,?_⟩
  rw [a,b] at prod
  have no (i j : ℕ) (lt : i < j) (e : B^i * A^j = A^i * B^j) : False := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
    have eq' : A^(k+1) = B^(k+1) := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i p.ne_zero) (pow_ne_zero i q.ne_zero))
      linear_combination e
    exact ne (p.associated_of_dvd q (p.dvd_of_dvd_pow
      (show A ∣ B^(k+1) by rw [← eq']; exact dvd_pow_self _ (by omega))))
  rcases lt_trichotomy m n with l|e|l
  · exact (no m n l prod).elim
  · exact e
  exact (no n m l (by rw [mul_comm,mul_comm (A^n),prod])).elim

end Descent

/-- Either rational factors or the exact exchanged representatives
required by the norm sieve. No Laurent coordinate is chosen here. -/
theorem supportDescent {L : Type} [Field L] [Algebra ℚ L] [IsGalois ℚ L] [CharZero L]
    {f : R} (nc : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    {b : L} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (pair : doubleSupport f b m n) (unique : ∀ a : L, doubleSupport f a m n → a = b) :
    (∃ (v w : R) (β c : ℚ), c ≠ 0 ∧ f = product β c v w m n ∧
      Prime (extend L v) ∧ Prime (extend L w) ∧ ¬Associated (extend L v) (extend L w)) ∨
    (m = n ∧ Exchange f m) := by
  obtain ⟨β,rfl⟩ := doubleValue pair unique
  obtain ⟨A,B,c,x,p,q,ne,hc,ha,hb,eq⟩ := normalizeSupport nc hm hn pair
  have action := permutes hm hn hc p q ne ha hb eq
  have diff : A ≠ B := fun e => ne (Associated.of_eq e)
  by_cases swap : ∃ σ : L ≃ₐ[ℚ] L, act σ A = B
  · obtain ⟨σ,hσ⟩ := swap
    have e := ((action σ).resolve_left (fun h => diff (h.1.symm.trans hσ))).2.2
    subst n
    refine Or.inr ⟨rfl,L,inferInstance,inferInstance,inferInstance,inferInstance,β,c,A,B,hc,by rw [mul_pow,eq],diff,?_,σ,hσ⟩
    intro τ
    exact (action τ).imp_right fun h => ⟨h.1,h.2.1⟩
  have fixed (σ : L ≃ₐ[ℚ] L) := (action σ).resolve_right fun h => swap ⟨σ,h.1⟩
  obtain ⟨v,hv⟩ := fixedPolynomial A (fun σ => (fixed σ).1)
  obtain ⟨w,hw⟩ := fixedPolynomial B (fun σ => (fixed σ).2)
  refine Or.inl ⟨v,w,β,c,hc,?_,hv.symm ▸ p,hw.symm ▸ q,by rwa [hv,hw]⟩
  apply MvPolynomial.map_injective (algebraMap ℚ L) (algebraMap ℚ L).injective
  change extend L f = extend L _
  rw [eq,product,map_add,map_mul,map_mul,map_pow,map_pow,hv,hw,mul_assoc]

/-- The split tail only has to handle rational absolutely prime factors.
The exchanged case needs no extra descent input. -/
def FromLaurent (f : R) : Prop :=
  ∃ (I F B : Type) (_ : AddCommGroup B) (D : Readings I F B),
    ∀ i j, j ≠ i → D.base j = D.base i →
      (∀ k, D.base k = D.base i → k = i ∨ k = j) →
      (∀ k, D.base k ≠ D.base i → D.mult k = 1 ∧ ∀ l, D.base l = D.base k → l = k) →
      (∃ b : AlgebraicClosure ℚ, doubleSupport f b (D.mult i) (D.mult j) ∧
        ∀ a : AlgebraicClosure ℚ, doubleSupport f a (D.mult i) (D.mult j) → a = b) ∧
      (∀ (v w : R) (β c : ℚ), c ≠ 0 → f = product β c v w (D.mult i) (D.mult j) →
        Prime (extend (AlgebraicClosure ℚ) v) → Prime (extend (AlgebraicClosure ℚ) w) →
        ¬Associated (extend (AlgebraicClosure ℚ) v) (extend (AlgebraicClosure ℚ) w) →
        AxisData v w ∨ AxisData w v)

theorem laurent {f : R} (reg : Regular f) (h : FromLaurent f) : LaurentData f := by
  obtain ⟨I,F,B,inst,D,step⟩ := h
  refine ⟨I,F,B,inst,D,?_⟩
  intro i j ne eq two other
  obtain ⟨⟨b,p,u⟩,split⟩ := step i j ne eq two other
  rcases supportDescent reg.1 (D.pos i) (D.pos j) p u with ⟨v,w,β,c,hc,e,hv,hw,d⟩|ex
  · exact Or.inl ⟨v,w,β,c,hc,e,split v w β c hc e hv hw d⟩
  exact Or.inr ex

section Consumers
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

def RestrictionData {X₀ : Scheme.{0}} {π : X₀ ⟶ sp ℚ} {L : X₀.Modules}
    {f : R} {r : ℕ} (A : Seat58.Adjoint π L f r) : Prop :=
  ∃ (a b : ℕ) (H P Q : R), 0 < a ∧ H ≠ 0 ∧ (f - (r:R))*H ∈ A.W a ∧
    P ∈ A.W b ∧ Q ∈ A.W b ∧ ¬ f - (r:R) ∣ Q ∧
      ∀ c : ℚ, ¬ f - (r:R) ∣ P - MvPolynomial.C c * Q

theorem restrictCross {X₀ : Scheme.{0}} {π : X₀ ⟶ sp ℚ} {L : X₀.Modules}
    {f : R} {r : ℕ} (A : Seat58.Adjoint π L f r) (reg : Regular f)
    (h : RestrictionData A) : Cross A := by
  obtain ⟨_,_,_,_,_,ha,nh,k,p,q,nq,i⟩ := h
  exact crossOfRestriction A reg ha nh k p q nq i

def Cases {f : R} (M : Area58.Base f) : Prop :=
  (∃ A : Seat58.Adjoint M.π (logCanonicalBundle M.π M.Δ) f M.r,
    RestrictionData A ∨ IndependentRatios A) ∨
  Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f)) ∨
  (∃ v, Coordinate v f) ∨ FromLaurent f

theorem casesToPlane {f : R} (reg : Regular f) {M : Area58.Base f} (h : Cases M) :
    PlaneCases M := by
  rcases h with ⟨A,test⟩|line|ruling|units
  · exact Or.inl ⟨A,test.imp_left (restrictCross A reg)⟩
  · exact Or.inr (Or.inl (lineCoordinate (nonconstant reg.1) line.some))
  · exact Or.inr (Or.inr (Or.inl ruling))
  exact Or.inr (Or.inr (Or.inr (laurent reg units)))

def PlaneWork : Prop :=
  Capture → ∀ f : R, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (value (liftRat f)) →
    (∀ g h : R, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬Split55.BoxesOnly f → ¬Split55.Mixed f →
    GeometricallyIntegral (spMap (scalar f)) →
    ∃ M : Area58.Base f, Cases M ∧
      ∀ h : Big M.π (logCanonicalBundle M.π M.Δ),
        Area58.Coordinates (f := f) ⟨M,h⟩ ∧ Area58.LocalFaces f

theorem planeResidual (work : PlaneWork) : Area58.Residual := by
  intro cap f hf ns ng np nb nm
  have op := classify hf ns np
  obtain ⟨M,cases,data⟩ := work cap f hf ns ng np nb nm (geometric op.primitive)
  have big := planeBig op M (casesToPlane op.primitive cases)
  exact ⟨M,data,fun no => (no big).elim⟩

def SectorWork : Prop :=
  ∀ (s t : ℝ) (f : R), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (value (liftRat f)) → ArcPair s t (liftRat f) →
    GeometricallyIntegral (spMap (scalar f)) →
    ∃ (G : Seat58.Base) (r : ℕ) (Δ : G.X.IdealSheafData)
      (A : Seat58.Adjoint G.π (logCanonicalBundle G.π Δ) f r),
      ((RestrictionData A ∨ IndependentRatios A) ∨ Exchange f 1) ∧
      ((Big G.π (logCanonicalBundle G.π Δ) ∨ Seat58.Triangle A) →
        ∃ F : Seat58.Fibre G f r, F.Δ = Δ ∧ HEq F.A A)

theorem sectorConstruction (work : SectorWork) : Seat58.Construction := by
  intro s t f hst hd hi hu ns arc
  have reg := domainRegular f _ ns
  obtain ⟨G,r,Δ,A,test,finish⟩ := work s t f hst hd hi hu ns arc (geometric reg)
  obtain ⟨F,_,_⟩ := finish (sectorGrowth ns arc (G := G) (Δ := Δ) A
    (test.imp_left fun u => u.imp_left (restrictCross A reg)))
  exact ⟨G,r,⟨F⟩⟩

end Consumers
end R27Fibre60
end
