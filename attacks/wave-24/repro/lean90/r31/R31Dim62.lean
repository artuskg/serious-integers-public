import R31Differentials61

/-!
Dimension of the verified projective scheme.

Noether normalization identifies dimension and transcendence degree for
finite type domains. Every nonempty affine chart of the integral scheme
sees the same function field over the structural field. The given torus
determines that degree by localization, including the inverse slot.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Dim62
open MvPolynomial

section AffineAlgebra
variable {K R A : Type} [Field K] [CommRing R] [CommRing A]

/-- Contraction preserves strict steps by incomparability. Lying over at
the head and going up give a chain of precisely the original length. -/
theorem integral_dimension [IsDomain A] [Algebra R A] [Algebra.IsIntegral R A]
    (h : Function.Injective (algebraMap R A)) : ringKrullDim A = ringKrullDim R := by
  refine le_antisymm (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A)) ?_) ?_
  · intro p q hp
    exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      (Ideal.IsIntegral.under_lt_under (R := R) ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hp))
  · apply iSup_le
    intro l
    have hker := (RingHom.injective_iff_ker_eq_bot (algebraMap R A)).mp h
    obtain ⟨P,hP,hlo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := A) l.head.asIdeal (hker.le.trans bot_le)
    have : P.LiesOver l.head.asIdeal := ⟨hlo.symm⟩
    have : Algebra.HasGoingUp R A := Algebra.HasGoingUp.of_isIntegral
    obtain ⟨L,hL,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact le_iSup (fun c : LTSeries (PrimeSpectrum A) => (c.length : WithBot ℕ∞)) L

theorem trdeg_tower (K R A : Type) [Field K] [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
    [Algebra.IsAlgebraic R A] (h : Function.Injective (algebraMap R A)) :
    Algebra.trdeg K A = Algebra.trdeg K R := by
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr h
  rw [← trdeg_add_eq K R (A := A),trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic R A),
    add_zero]

abbrev PolyRing (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

theorem trdeg_poly (K : Type) [Field K] (n : ℕ) :
    Algebra.trdeg K (PolyRing K n) = n := by
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin,Cardinal.lift_id]

theorem poly_dimension (K : Type) [Field K] (n : ℕ) :
    ringKrullDim (PolyRing K n) = ↑n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K),zero_add,Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The finite type hypothesis is essential in passing from the
transcendence degree to the dimension of a ring. -/
theorem affine_formula (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] :
    ringKrullDim A = ↑(Algebra.trdeg K A).toNat := by
  obtain ⟨d,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg K A
  let R := PolyRing K d
  let : Algebra R A := g.toRingHom.toAlgebra
  have ht : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun k => (g.commutes k).symm)
  have hint : Algebra.IsIntegral R A := ⟨hg⟩
  have ha : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  rw [integral_dimension (R := R) (A := A) hi,poly_dimension,trdeg_tower K R A hi,trdeg_poly,
    Cardinal.toNat_natCast]
end AffineAlgebra

section Laurent
variable {K A : Type} [Field K] [CommRing A] {n : ℕ}

/-- Product of the first n coordinates, before localization. -/
def den (K : Type) [Field K] (n : ℕ) : PolyRing K n := ∏ i, X i

theorem den_ne (K : Type) [Field K] (n : ℕ) : den K n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i

abbrev firstMap (ρ : PolyRing K (n+1) →+* A) : PolyRing K n →+* A :=
  ρ.comp (rename Fin.castSucc).toRingHom

/-- Inversion, injectivity, clearing by powers of the product, and the
fraction field, for the given surjection with its actual principal kernel. -/
theorem laurent (ρ : PolyRing K (n+1) →+* A) (onto : Function.Surjective ρ)
    (ker : RingHom.ker ρ = Ideal.span {R31Graph57.rel K n}) :
    let _alg := (firstMap ρ).toAlgebra
    firstMap ρ (den K n) * ρ (X (Fin.last n)) = 1 ∧
    Function.Injective (firstMap ρ) ∧ IsLocalization.Away (den K n) A ∧
    ∃ b : A →+* FractionRing (PolyRing K n),
      let _alg := b.toAlgebra
      IsScalarTower (PolyRing K n) A (FractionRing (PolyRing K n)) ∧
      IsFractionRing A (FractionRing (PolyRing K n)) := by
  let R := PolyRing K n
  let F := FractionRing R
  let f := firstMap ρ
  let : Algebra R A := f.toAlgebra
  have hx (i : Fin n) : f (X i) = ρ (X i.castSucc) :=
    congrArg ρ (rename_X Fin.castSucc i)
  have hc (k : K) : f (C k) = ρ (C k) := congrArg ρ (rename_C Fin.castSucc k)
  have inv : f (den K n) * ρ (X (Fin.last n)) = 1 := by
    have hr : R31Graph57.rel K n ∈ RingHom.ker ρ := by
      rw [ker]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [RingHom.mem_ker,R31Graph57.rel,map_sub,map_one,sub_eq_zero,Fin.prod_univ_castSucc,
      map_mul,map_prod] at hr
    simpa only [den,map_prod,hx] using hr
  let j := algebraMap R F
  let z : Fin (n+1) → F := Fin.snoc (fun i : Fin n => j (X i)) (j (den K n))⁻¹
  let φ := eval₂Hom (j.comp C) z
  have sub : RingHom.ker ρ ≤ RingHom.ker φ := by
    rw [ker,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    have hn : j (den K n) ≠ 0 :=
      (map_ne_zero_iff j (IsFractionRing.injective R F)).mpr (den_ne K n)
    rw [R31Graph57.rel,map_sub,map_one,sub_eq_zero,map_prod]
    simp only [φ,eval₂Hom_X',
      Fin.prod_univ_castSucc,z,Fin.snoc_castSucc,Fin.snoc_last]
    rw [← map_prod]
    exact mul_inv_cancel₀ hn
  let b := ρ.liftOfSurjective onto ⟨φ,sub⟩
  have hb (p) : b (ρ p) = φ p := RingHom.liftOfSurjective_comp_apply _ _ ⟨φ,sub⟩ p
  have comp : b.comp f = j := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,hc,hb,show φ = _ from rfl,eval₂Hom_C]
      rfl
    · intro i
      rw [RingHom.comp_apply,hx,hb,show φ = _ from rfl,eval₂Hom_X']
      exact Fin.snoc_castSucc _ _ _
  have inj : Function.Injective f := by
    intro a a' h
    apply IsFractionRing.injective R F
    change j a = j a'
    rw [← comp]
    exact congrArg b h
  have loc : IsLocalization.Away (den K n) A := by
    apply IsLocalization.Away.mk
    · exact IsUnit.of_mul_eq_one _ inv
    · intro s
      obtain ⟨p,rfl⟩ := onto s
      change ∃ d a, ρ p * f (den K n) ^ (d : ℕ) = f a
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨0,C a,by rw [pow_zero,mul_one,hc]⟩
      | add p q hp hq =>
        obtain ⟨i,a,ha⟩ := hp
        obtain ⟨j',c,hc'⟩ := hq
        refine ⟨i+j',a * den K n ^ j' + c * den K n ^ i,?_⟩
        rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hc',pow_add]
        ring
      | mul_X p i hp =>
        obtain ⟨d,a,ha⟩ := hp
        cases i using Fin.lastCases with
        | last =>
          refine ⟨d+1,a,?_⟩
          rw [map_mul,pow_succ,← ha]
          calc
            _ = ρ p * f (den K n) ^ d * (f (den K n) * ρ (X (Fin.last n))) := by ring
            _ = _ := by rw [inv,mul_one]
        | cast i =>
          refine ⟨d,a * X i,?_⟩
          rw [map_mul,map_mul,hx,← ha,mul_right_comm]
    · intro a c h
      exact ⟨0,by rw [inj h]⟩
  let : Algebra A F := b.toAlgebra
  have tower : IsScalarTower R A F :=
    IsScalarTower.of_algebraMap_eq fun x => DFunLike.congr_fun comp.symm x
  exact ⟨inv,inj,loc,b,tower,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (den K n)) A F⟩

end Laurent

section Geometry
open CategoryTheory AlgebraicGeometry
open R31Graph57 (Torus scalars scalarGerm)
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens} {n : ℕ}

theorem dim_affine (a : IsAffineOpen U) :
    topologicalKrullDim ↥U = ringKrullDim Γ(Y,U) := by
  refine (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso a.isoSpec).isHomeomorph).trans ?_
  exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _

/-- No integrality of the ambient scheme is needed to compute the torus. -/
theorem torus_dimension (T : Torus π U n) : topologicalKrullDim ↥U = ↑n := by
  let A := ↥Γ(Y,U)
  let R := PolyRing K n
  let : Algebra K A := (scalars π T.aff).toAlgebra
  let : Algebra R A := (firstMap T.ρ).toAlgebra
  obtain ⟨_,hinj,hl,_⟩ := laurent T.ρ T.onto T.kernel
  have hd : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (den K n)) A
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (den_ne K n)))
  have ha : Algebra.IsAlgebraic R A := IsLocalization.isAlgebraic A (Submonoid.powers (den K n))
  have ht : IsScalarTower K R A := by
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    change scalars π T.aff k = T.ρ (rename Fin.castSucc (C k))
    rw [rename_C,T.base]
  let g : PolyRing K (n+1) →ₐ[K] A := { T.ρ with commutes' := T.base }
  have hf : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective g T.onto
  rw [dim_affine T.aff,affine_formula K A,trdeg_tower K R A hinj,trdeg_poly,Cardinal.toNat_natCast]

variable [AlgebraicGeometry.IsIntegral Y]

/-- Structural constants read at the same generic point for every chart. -/
def genericScalars (π : Y ⟶ Sp K) : K →+* Y.functionField :=
  (Pi.evalRingHom Y.Os (genericPoint Y)).comp π.spCoord

theorem common_dimension (π : Y ⟶ Sp K) [LocallyOfFiniteType π]
    (a : IsAffineOpen U) [Nonempty ↥U] :
    let _alg := (genericScalars π).toAlgebra
    topologicalKrullDim ↥U = ↑(Algebra.trdeg K Y.functionField).toNat := by
  let A := ↥Γ(Y,U)
  let F := ↥Y.functionField
  have : Nonempty U.toScheme := (inferInstance : Nonempty ↥U)
  let : Algebra K A := (scalars π a).toAlgebra
  let : Algebra K F := (genericScalars π).toAlgebra
  have hf : Algebra.FiniteType K A := by
    apply RingHom.finiteType_algebraMap.mp
    change (Spec.preimage (a.fromSpec ≫ π)).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [Spec.map_preimage]
    infer_instance
  have hfrac : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen Y U a
  have halg : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have ht : IsScalarTower K A F := by
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    have hx : genericPoint Y ∈ U := by
      obtain ⟨x,hx⟩ := Classical.choice (inferInstance : Nonempty ↥U)
      exact (genericPoint_specializes x).mem_open U.isOpen hx
    exact (scalarGerm (π := π) a _ hx k).symm
  change topologicalKrullDim ↥U = ↑(Algebra.trdeg K F).toNat
  rw [dim_affine a,affine_formula K A,trdeg_tower K A F (IsFractionRing.injective A F)]

theorem scheme_dimension [LocallyOfFiniteType π] (T : Torus π U n) :
    topologicalKrullDim Y = ↑n := by
  obtain ⟨x,_,hx,_⟩ := T.point (fun _ => (1 : K)) (by simp)
  have : Nonempty ↥U := ⟨⟨_,hx⟩⟩
  have ht := torus_dimension T
  refine le_antisymm ?_ (ht.symm.le.trans U.isOpen.isOpenEmbedding_subtypeVal.isInducing.topologicalKrullDim_le)
  apply iSup_le
  intro p
  obtain ⟨y,hy⟩ := (p.toFun 0).isIrreducible.1
  obtain ⟨V,hV,hv,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty ↥V := ⟨⟨y,hv⟩⟩
  exact (R31Plane56.restrict_length p V V.isOpen y hy hv).trans
    (((common_dimension π hV).trans (common_dimension π T.aff).symm).trans ht).le
end Geometry

section Controls
open CategoryTheory AlgebraicGeometry R31Recipes58
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- One three-slot block at r = 0. The actual torus has a rational point.
Its image in the affine plane misses the origin. -/
theorem low_rank :
    let q : R31Query57.Request := (default,[],2,([],[]),1)
    let s : R31Recipes58.Spec := (([unitP],[]),[],0)
    widthQ q s = 3 ∧ widthQ q s ≠ dimQ q ∧
    ∃ (Y : Scheme.{0}) (π : Y ⟶ Sp ℚ) (T : R31Graph57.Torus π ⊤ 2),
      (∃ x : Y.pt ℚ, x.support ∈ T.patch.U) ∧
      topologicalKrullDim ↥T.patch.U = ↑(dimQ q) ∧
      Set.range (PrimeSpectrum.comap (firstMap T.ρ)) =
        (PrimeSpectrum.basicOpen (den ℚ 2) : Set (PrimeSpectrum (PolyRing ℚ 2))) ∧
      (∃ p : PrimeSpectrum (PolyRing ℚ 2), (∀ i, X i ∈ p.asIdeal) ∧
        p ∉ PrimeSpectrum.basicOpen (den ℚ 2)) ∧
      topologicalKrullDim (PrimeSpectrum (PolyRing ℚ 2)) = 2 := by
  intro q s
  obtain ⟨Y,π,T,_,hx⟩ := R31Graph57.torusSpec ℚ 2
  refine ⟨rfl,by decide,Y,π,T,hx,torus_dimension T,?_,?_,?_⟩
  · let : Algebra (PolyRing ℚ 2) Γ(Y,⊤) := (firstMap T.ρ).toAlgebra
    have h := (laurent T.ρ T.onto T.kernel).2.2.1
    exact PrimeSpectrum.localization_away_comap_range Γ(Y,⊤) (den ℚ 2)
  · let e : PolyRing ℚ 2 →+* ℚ := eval fun _ => 0
    let p : PrimeSpectrum (PolyRing ℚ 2) := ⟨RingHom.ker e,RingHom.ker_isPrime e⟩
    refine ⟨p,fun i => RingHom.mem_ker.mpr (eval_X i),?_⟩
    intro hp
    apply (PrimeSpectrum.mem_basicOpen _ p).mp hp
    change den ℚ 2 ∈ RingHom.ker e
    rw [RingHom.mem_ker]
    simp [e,den]
  · rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,poly_dimension]
    norm_num

/-- The identity of a point is proper and smooth with integral source.
Without the torus there is no implication from these facts to dimension 2. -/
theorem no_torus :
    IsProper (𝟙 (Sp ℚ)) ∧ Smooth (𝟙 (Sp ℚ)) ∧ AlgebraicGeometry.IsIntegral (Sp ℚ) ∧
    topologicalKrullDim (Sp ℚ) = 0 ∧ topologicalKrullDim (Sp ℚ) ≠ ↑(0+2 : ℕ) ∧
    ¬ ∃ U : (Sp ℚ).Opens, Nonempty (R31Graph57.Torus (𝟙 (Sp ℚ)) U 2) := by
  have h : topologicalKrullDim (Sp ℚ) = 0 := by
    change topologicalKrullDim (PrimeSpectrum ℚ) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,ringKrullDim_eq_zero_of_isField
      (Field.toIsField ℚ)]
  have ne : topologicalKrullDim (Sp ℚ) ≠ ↑(0+2 : ℕ) := by rw [h]; norm_num
  refine ⟨inferInstance,inferInstance,inferInstance,h,ne,?_⟩
  rintro ⟨_,⟨T⟩⟩
  exact ne (scheme_dimension T)
end Controls

section Application
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open R31Expand56 R31Producer57 R31Relations57 R31Places57 R31Walk57
open R31Query57 R31Target57 R31Expand56.Ready Row31 Row31.Machine Row31.Ladder
open R31Recipes58 R31Realize58 R31Model59
open R31Graph57 (Torus)
open R31Lines60 R31Lines60.Conormal
open R31Proj60 (ordered)
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open Frames Ordered LocalCalculation R31Proj60 R31Roots57 R31Disc57
open OAI.NumberTheory.EffectiveVojta.Solvers
open R31Differentials61

/-- The numerical field on exactly the accepted projective scheme. -/
theorem dimension :
  ∀ f : Solver, ∀ (_hrec : Partrec f) (_hp : Positive f),
  ∀ t, ∀ (_ht : R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t),
  ∀ a, ∀ (_ha : a ∈ openState (install (payload t))) (_hne : alone a.1.2.1 = false),
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    ∀ (_hf : Fixed σ α z c o ambient V v) (_hx : Local σ z c o ambient V v a.1 a.2 p b G' g),
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let Y := space hu α
      let _π := baseMap hu α
      topologicalKrullDim Y = ↑(r+2 : ℕ) := by
  intro f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  obtain ⟨_,_,_,ρ,T,hπ,_,hi,_⟩ :=
    R31Proj60.application f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  exact scheme_dimension T

/-- Evaluate the final implication in the *chosen* first conjunct of D61. -/
theorem canonical :
  ∀ f : Solver, ∀ (hrec : Partrec f) (hp : Positive f),
  ∀ t, ∀ (ht : R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t),
  ∀ a, ∀ (ha : a ∈ openState (install (payload t))) (hne : alone a.1.2.1 = false),
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    ∀ (hf : Fixed σ α z c o ambient V v) (hx : Local σ z c o ambient V v a.1 a.2 p b G' g),
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let Y := space hu α
      let π := baseMap hu α
      let q := ask a
      let e := embedding hu α
      let A := R31Differentials61.application f hrec hp t ht a ha hne K _ _ σ α z c o n ambient V v p b G' r g hf hx u hu
      let L := A.choose
      let family (hn : dimQ q = r+2) (he : e.n = widthQ q u.1.1)
          (ρ : Y ⟶ PSpace (Fin (r+3)))
          (T : Torus π (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) (r+2))
          (_hi : AlgebraicGeometry.IsIntegral Y) (hc : Isolates (fieldQ q) (σ α)) :=
          let U := ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))
          let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
          ∃ S : Standard T α q u D,
          let H := LocalCalculation.covers hc hu S.sites
          let E := S.equations hc hu
          let B := Cartier.bundle (Cartier.atlas E)
          let C := Cartier.bundle (LocalLog.target H.1 H.2.1 E)
          L = (Ordered.line H.2.2).L ∧
          Incidence q u.1.1 α U (project u.1.1 e ρ hn he) ∧ RatioData T α e (embedP q u.1.1) ∧
          (∀ x, IsAffineOpen (S.V x) ∧ overK π (S.chart x)) ∧
          Nonempty (LocalLog.Sites (Q π) H.1 H.2.1 E (r+2)) ∧
          IsLocallyFreeOfRank (Q π) (r+2) ∧ IsExteriorPower (Q π) C (r+2) ∧
          LineOf D B ∧ Nonempty (tensor (tensor C B) (Ordered.line H.2.1).L ≅
            (Ordered.line H.1).L) ∧
          (topologicalKrullDim Y = ↑(r+2 : ℕ) → FixedRank.Canonical π C)
      let h0 : ∃ hn he ρ T i hc, family hn he ρ T i hc := A.choose_spec.1
      let hn := h0.choose
      let h1 : ∃ he ρ T i hc, family hn he ρ T i hc := h0.choose_spec
      let he := h1.choose
      let h2 : ∃ ρ T i hc, family hn he ρ T i hc := h1.choose_spec
      let ρ := h2.choose
      let h3 : ∃ T i hc, family hn he ρ T i hc := h2.choose_spec
      let T := h3.choose
      let h4 : ∃ i hc, family hn he ρ T i hc := h3.choose_spec
      let hi := h4.choose
      let h5 : ∃ hc, family hn he ρ T hi hc := h4.choose_spec
      let hc := h5.choose
      let h6 : family hn he ρ T hi hc := h5.choose_spec
      let S := h6.choose
      let H := LocalCalculation.covers hc hu S.sites
      let E := S.equations hc hu
      let C := Cartier.bundle (LocalLog.target H.1 H.2.1 E)
      FixedRank.Canonical π C := by
  intro f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  have d := dimension f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  intro Y π q e A L family h0 hn h1 he h2 ρ h3 T h4 hi h5 hc h6 S H E C
  exact h6.choose_spec.2.2.2.2.2.2.2.2.2 d

variable (finite :
  ∀ f : Solver, ∀ (hrec : Partrec f) (hp : Positive f),
  ∀ t, ∀ (ht : R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t),
  ∀ a, ∀ (ha : a ∈ openState (install (payload t))) (hne : alone a.1.2.1 = false),
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    ∀ (hf : Fixed σ α z c o ambient V v) (hx : Local σ z c o ambient V v a.1 a.2 p b G' g),
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let _Y := space hu α
      let π := baseMap hu α
      Growth.FiniteSections π
        (R31Differentials61.application f hrec hp t ht a ha hne K _ _ σ α z c o n ambient V v p b G' r g hf hx u hu).choose)
include finite

/-- Preserve the section field literally, including the chosen error line. -/
theorem fields :
  ∀ f : Solver, ∀ (hrec : Partrec f) (hp : Positive f),
  ∀ t, ∀ (ht : R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t),
  ∀ a, ∀ (ha : a ∈ openState (install (payload t))) (hne : alone a.1.2.1 = false),
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    ∀ (hf : Fixed σ α z c o ambient V v) (hx : Local σ z c o ambient V v a.1 a.2 p b G' g),
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let Y := space hu α
      let π := baseMap hu α
      topologicalKrullDim Y = ↑(r+2 : ℕ) ∧ Growth.FiniteSections π
        (R31Differentials61.application f hrec hp t ht a ha hne K _ _ σ α z c o n ambient V v p b G' r g hf hx u hu).choose := by
  intro f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  exact ⟨dimension f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu,
    finite f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu⟩

theorem strict (construct : R31Resolve60.Construct) (hs : solveSpec) : Frozen.Statement :=
  R31Differentials61.strict (fields finite) construct hs

theorem endpoint (construct : R31Resolve60.Construct) : solveSpec → SkolemPositivity.Statement :=
  R31Differentials61.endpoint (fields finite) construct
end Application

end R31Dim62
end
