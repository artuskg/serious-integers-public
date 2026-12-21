import R27Charts62
import R27Blowup60

noncomputable section
namespace Origin62
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open OAI.NumberTheory.Vojta Seat57 Seat58 Seat59 NumberField
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]

theorem Frame.range (F : Frame R) : F.embed.opensRange = Proj.basicOpen (gr R) F.H := by
  unfold Frame.embed; erw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

theorem Frame.asAway (F : Frame R) :
    F.embed = spMap F.read ≫ Proj.awayι (gr R) F.H F.lin Nat.one_pos := by
  erw [← Proj.basicOpenIsoSpec_inv_ι,← Category.assoc]
  rfl

def coordCover (R : Type) [CommRing R] : (plane R).OpenCover.{0} :=
  Scheme.Cover.mkOfCovers (Fin 3) (fun _ => sp (Bi R)) (fun i => (std i).embed) (by
    intro x
    by_contra! hh
    apply x.not_irrelevant_le
    apply (HomogeneousIdeal.irrelevant_le _).mpr
    intro n hn p hp
    have h : p.IsHomogeneous n := hp
    change p ∈ x.asHomogeneousIdeal.toIdeal
    apply (show Ideal.span (X '' Set.univ : Set (Tri R)) ≤ x.asHomogeneousIdeal.toIdeal from ?_)
    · apply mem_ideal_span_X_image.mpr
      intro d hd
      obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((h.degree_eq_sum_deg_support hd) ▸ hn.ne' : ∑ i ∈ d.support, d i ≠ 0)
      exact ⟨i,trivial,hi⟩
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    by_contra hX
    have hm : x ∈ (std (R := R) i).embed.opensRange := by
      rw [Frame.range]
      exact (Proj.mem_basicOpen _ _ _).mpr hX
    obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp hm
    exact hh i y hy)

def const0 (R : Type) [CommRing R] : R →+* ↥(gr R 0) where
  toFun r := ⟨C r,isHomogeneous_C _ r⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def constEquiv (R : Type) [CommRing R] : R ≃+* ↥(gr R 0) :=
  RingEquiv.ofBijective (const0 R) ⟨fun _ _ h => C_injective _ _ (congrArg Subtype.val h),by
    intro p
    have h : p.val.IsHomogeneous 0 := p.property
    exact ⟨_,Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero h.totalDegree_le)).symm⟩⟩

def groundMap (R : Type) [CommRing R] : plane R ⟶ sp R :=
  Proj.toSpecZero (gr R) ≫ (Scheme.Spec.mapIso (constEquiv R).toCommRingCatIso.op).hom

instance groundProper : IsProper (groundMap R) := by
  classical
  have : Algebra.FiniteType (↥(gr R 0)) (Tri R) := by
    refine ⟨⟨Finset.univ.image X, top_unique ?_⟩⟩
    intro p htop
    clear htop
    induction p using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ (const0 R r)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  unfold groundMap
  infer_instance

theorem Frame.ground (F : Frame R) :
    F.embed ≫ groundMap R = spMap (algebraMap R (Bi R)) := by
  erw [Frame.asAway,groundMap,Category.assoc,← Category.assoc (Proj.awayι _ _ _ _),
    Proj.awayι_toSpecZero]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map (CommRingCat.ofHom (const0 R)) = _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change F.read (fromZeroRingHom _ _ (const0 R r)) = C r
  have h : fromZeroRingHom (gr R) (Submonoid.powers F.H) (const0 R r) =
      F.frac (isHomogeneous_C _ r) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers F.H)
    unfold fromZeroRingHom Frame.frac
    erw [Away.val_mk]
    simp only [pow_zero]
    rfl
  rw [h,F.read_frac,F.hc]

instance groundSmooth : Smooth (groundMap R) := by
  have : IsZariskiLocalAtSource (@Smooth.{0}) := HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Smooth.{0}) (coordCover R)).mpr
  intro i
  change Smooth ((std i).embed ≫ groundMap R)
  rw [Frame.ground]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth) (Q := @RingHom.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (by infer_instance : Algebra.Smooth R (Bi R))

theorem integralPlane [IsDomain R] : AlgebraicGeometry.IsIntegral (plane R) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · let η : ProjectiveSpectrum (gr R) := ⟨⊥,by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,by
      intro h
      have hh := h (HomogeneousIdeal.mem_irrelevant_of_mem (gr R) Nat.one_pos
        (isHomogeneous_X R (0 : Fin 3)))
      exact X_ne_zero (0 : Fin 3) (R := R) hh⟩
    change IrreducibleSpace (ProjectiveSpectrum (gr R))
    rw [irreducibleSpace_def]
    have hh : closure {η} = Set.univ := by
      obtain ⟨s,hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus _ _).mp (isClosed_closure (s := {η}))
      have hm : η ∈ ProjectiveSpectrum.zeroLocus (gr R) s := by
        rw [← hs]
        exact subset_closure (Set.mem_singleton η)
      rw [hs]
      exact Set.eq_univ_of_forall fun x => fun p hp => (show (⊥ : HomogeneousIdeal (gr R)) ≤
        x.asHomogeneousIdeal from bot_le) (hm hp)
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (gr R)))
    exact hh ▸ (isIrreducible_iff_closure.mpr (isIrreducible_singleton (x := η)))
  · apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ (coordCover R)).mpr
    intro i
    change AlgebraicGeometry.IsReduced (sp (Bi R))
    infer_instance

def extend (φ : ℤ →+* ℚ) : gr ℤ →+*ᵍ gr ℚ :=
  ⟨MvPolynomial.map φ,fun {_ p} h => IsHomogeneous.map (φ := p) h φ⟩

theorem relevant (φ : ℤ →+* ℚ) :
    HomogeneousIdeal.irrelevant (gr ℚ) ≤ HomogeneousIdeal.map (extend φ)
      (HomogeneousIdeal.irrelevant (gr ℤ)) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn p hp
  have h : p.IsHomogeneous n := hp
  change p ∈ (HomogeneousIdeal.map _ _).toIdeal
  rw [HomogeneousIdeal.toIdeal_map]
  refine (show Ideal.span (X '' Set.univ : Set (Tri ℚ)) ≤
    Ideal.map (extend φ) (HomogeneousIdeal.irrelevant (gr ℤ)).toIdeal from ?_) ?_
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    rw [← MvPolynomial.map_X φ]
    exact Ideal.mem_map_of_mem (extend φ)
      (HomogeneousIdeal.mem_irrelevant_of_mem (gr ℤ) Nat.one_pos (isHomogeneous_X ℤ i))
  apply mem_ideal_span_X_image.mpr
  intro d hd
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((h.degree_eq_sum_deg_support hd) ▸ hn.ne' : ∑ i ∈ d.support, d i ≠ 0)
  exact ⟨i,trivial,hi⟩

def inclusion : plane ℚ ⟶ plane ℤ := Proj.map _ (relevant (algebraMap ℤ ℚ))

theorem scalarSquare (F : Frame ℤ) (G : Frame ℚ)
    (h : G.H = extend (algebraMap ℤ ℚ) F.H)
    (d : ∀ p, G.d (extend (algebraMap ℤ ℚ) p) = toQ (F.d p)) :
    G.embed ≫ inclusion = spMap toQ ≫ F.embed := by
  cases G with
  | mk H l v m g hc u w b =>
    dsimp only at h
    subst H
    let G : Frame ℚ := ⟨_,l,v,m,g,hc,u,w,b⟩
    change G.embed ≫ _ = _
    rw [Frame.asAway,Frame.asAway,Category.assoc,inclusion]
    erw [Proj.awayι_comp_map _ _ Nat.one_pos F.H F.lin,← Category.assoc,← Category.assoc (spMap toQ)]
    apply congrArg (fun k => k ≫ Proj.awayι (gr ℤ) F.H F.lin Nat.one_pos)
    unfold spMap
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (gr ℤ) F.lin z
    change G.read ((Away.map _ F.H) (Away.mk (gr ℤ) F.lin n p hp)) =
      toQ (F.read (Away.mk (gr ℤ) F.lin n p hp))
    erw [Away.map_mk]
    have hh : p.IsHomogeneous n := by simpa [smul_eq_mul] using hp
    have mm : (extend (algebraMap ℤ ℚ) p).IsHomogeneous n := hh.map _
    change G.read (G.frac mm) = toQ (F.read (F.frac hh))
    rw [G.read_frac,F.read_frac]
    exact d _

theorem chartSquare (i : Fin 3) : IsPullback (spMap toQ) (std (R := ℚ) i).embed
    (std (R := ℤ) i).embed inclusion := by
  apply IsOpenImmersion.isPullback
  · apply scalarSquare _ _ (MvPolynomial.map_X _ _).symm
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [extend,toQ]
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p k hp =>
      rw [map_mul,map_mul,map_mul,map_mul,hp]
      congr 1
      change (std i).d (MvPolynomial.map (algebraMap ℤ ℚ) (X k)) = _
      rw [MvPolynomial.map_X]
      change eval₂Hom C _ (X k) = toQ (eval₂Hom C _ (X k))
      rw [eval₂Hom_X',eval₂Hom_X']
      obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove i k
      · simp
      · simp [toQ]
  · rw [Frame.range,Frame.range,inclusion,Proj.map_preimage_basicOpen]
    exact congrArg (Proj.basicOpen (gr ℚ)) (MvPolynomial.map_X _ i)

def overIntegers : plane ℤ ⟶ sp (𝓞 ℚ) :=
  groundMap ℤ ≫ (Scheme.Spec.mapIso Rat.ringOfIntegersEquiv.toCommRingCatIso.op).hom

instance properIntegers : IsProper overIntegers := by unfold overIntegers; infer_instance

def unlocal : sp (OpenPlane 1) ≅ sp ZPlane :=
  Scheme.Spec.mapIso (IsLocalization.atUnit ZPlane (OpenPlane 1) (1 : ℕ)
    (by simp)).toRingEquiv.toCommRingCatIso.op

theorem unlocal_generic :
    spMap (genericPlane (B := 1) one_ne_zero) ≫ unlocal.hom = spMap toQ := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ZPlane (OpenPlane 1))) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change genericPlane (B := 1) one_ne_zero (algebraMap ZPlane _ z) = toQ z
  rw [genericPlane, IsLocalization.Away.lift_eq]

theorem genericSquare : IsPullback inclusion (groundMap ℚ) overIntegers
    (spMap (algebraMap (𝓞 ℚ) ℚ)) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (coordCover ℤ)
  intro i
  change Fin 3 at i
  change IsPullback (pullback.snd inclusion (std (R := ℤ) i).embed)
    (pullback.fst inclusion (std (R := ℤ) i).embed ≫ groundMap ℚ)
    ((std i).embed ≫ overIntegers) _
  let e := (chartSquare i).flip
  have h := planePullback (B := 1) one_ne_zero (algebraMap (𝓞 ℚ) ℚ)
    (IsFractionRing.injective _ _) (unlocal.hom ≫ (std i).embed ≫ overIntegers)
  refine h.of_iso e.isoPullback unlocal (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [unlocal_generic,e.isoPullback_hom_snd]
  · rw [Iso.refl_hom,Category.comp_id,← Category.assoc,e.isoPullback_hom_fst,Frame.ground]
  · simp
  · simp

def model : IntegralPlane where
  X := plane ℚ
  π := groundMap ℚ
  smooth := inferInstance
  proper := inferInstance
  integral := integralPlane
  Y := plane ℤ
  p := overIntegers
  project := properIntegers
  j := inclusion
  generic := genericSquare
  B := 1
  pos := one_ne_zero
  u := unlocal.hom ≫ (std 2).embed
  op := inferInstance

theorem actualOpen : model.base.ι = (std (R := ℚ) 2).embed := by
  apply genericSquare.hom_ext
  · refine model.base.square.symm.trans ?_
    change spMap (genericPlane (B := 1) one_ne_zero) ≫ unlocal.hom ≫ (std 2).embed = _
    rw [← Category.assoc,unlocal_generic,(chartSquare 2).w]
  · exact model.base.baseEq.trans (Frame.ground _).symm

theorem dimStalk (S : Scheme.{0}) :
    topologicalKrullDim S = ⨆ z : S, ringKrullDim (O z) := by
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
    Order.krullDim_eq_iSup_coheight]
  exact iSup_congr fun z => (ringKrullDim_stalk_eq_coheight z).symm

theorem affineDim : topologicalKrullDim (sp (Bi ℚ)) = 2 := by
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  norm_num [Nat.card_eq_fintype_card]

theorem projectiveDim : topologicalKrullDim model.X = 2 := by
  change topologicalKrullDim (plane ℚ) = _
  rw [← affineDim]
  apply le_antisymm _ (std (R := ℚ) 2).embed.isOpenEmbedding.isInducing.topologicalKrullDim_le
  rw [dimStalk,dimStalk]
  apply iSup_le
  intro z
  obtain ⟨i,w,hw⟩ := (coordCover ℚ).exists_eq z
  change Fin 3 at i
  change ↥(sp (Bi ℚ)) at w
  change (std (R := ℚ) i).embed w = z at hw
  subst z
  refine le_iSup_of_le w ?_
  exact le_of_eq (ringKrullDim_eq_of_ringEquiv
    (asIso ((std (R := ℚ) i).embed.stalkMap w)).commRingCatIsoToRingEquiv)

end Origin62


namespace Origin62
open PolynomialValues.Arithmetic.Deduction.BinaryValues Polynomial Blowup60
set_option maxHeartbeats 1000000
abbrev Exp := Fin 2 →₀ ℕ
variable (f : BinaryPolynomial)

theorem weight (d : Exp) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)]
  exact Fin.sum_univ_two _

theorem bound {d : Exp} (hd : d ∈ f.support) : d 0 + d 1 ≤ f.totalDegree := by
  rw [← weight]
  exact MvPolynomial.le_totalDegree hd

def leading : ℚ[X] := ∑ d ∈ f.support,
  if d 0 + d 1 = f.totalDegree then C (f.coeff d) * X ^ d 1 else 0

theorem leading_ne (hn : 0 < f.totalDegree) : leading f ≠ 0 := by
  have ne : f.support.Nonempty := by
    by_contra! h
    simp [MvPolynomial.totalDegree,h] at hn
  obtain ⟨d,hd,he⟩ := f.support.exists_mem_eq_sup ne (fun s => s.sum (fun _ n => n))
  change f.totalDegree = _ at he
  rw [weight] at he
  have hc : (leading f).coeff (d 1) = f.coeff d := by
    rw [leading,finsetSum_coeff,Finset.sum_eq_single_of_mem d hd]
    · simp [← he]
    intro j _ hne
    split_ifs with h
    · rw [coeff_C_mul_X_pow,ite_eq_right]
      intro e
      apply hne
      ext i
      fin_cases i <;> simp <;> omega
    · simp
  intro h
  rw [h,coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hd) hc.symm

theorem slope (hn : 0 < f.totalDegree) :
    ∃ c : ℕ, c ≤ f.totalDegree ∧ (leading f).eval (c : ℚ) ≠ 0 := by
  have hl : (leading f).natDegree ≤ f.totalDegree := by
    refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    have h := bound f hd
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · simp
  by_contra! no
  apply leading_ne f hn
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (f.totalDegree+1) => (i.val : ℚ))
  · intro i j h
    exact Fin.ext (Nat.cast_injective h)
  · exact fun i => no i.val (Nat.le_of_lt_succ i.isLt)
  · rw [Fintype.card_fin]; omega

def homogeneous : Tri ℚ :=
  ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
    ((MvPolynomial.X 0)^d 0 * (MvPolynomial.X 1)^d 1 *
      (MvPolynomial.X 2)^(f.totalDegree - (d 0+d 1)))

theorem homogeneous_degree : (homogeneous f).IsHomogeneous f.totalDegree := by
  apply MvPolynomial.IsHomogeneous.sum
  intro d hd
  have h := ((MvPolynomial.isHomogeneous_X_pow (R := ℚ) (0 : Fin 3) (d 0)).mul
    (MvPolynomial.isHomogeneous_X_pow 1 (d 1))).mul
    (MvPolynomial.isHomogeneous_X_pow 2 (f.totalDegree - (d 0+d 1)))
  rw [Nat.add_sub_of_le (bound f hd)] at h
  exact h.C_mul _

theorem atInfinity (c : ℚ) :
    MvPolynomial.eval ![1,c,0] (homogeneous f) = (leading f).eval c := by
  rw [homogeneous,map_sum,leading,eval_finsetSum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := bound f hd
  by_cases e : d 0 + d 1 = f.totalDegree
  · simp [e]
  · have hne : f.totalDegree - (d 0 + d 1) ≠ 0 := by omega
    simp [e,zero_pow hne]

theorem planeRead : (infinity ℚ).d (homogeneous f) = f := by
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [homogeneous,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h₀ : (infinity ℚ).d (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    exact (infinity ℚ).var 0
  have h₁ : (infinity ℚ).d (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    exact (infinity ℚ).var 1
  have h₂ : (infinity ℚ).d (MvPolynomial.X 2) = 1 := (infinity ℚ).unit
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp only [map_mul,Frame.hc,map_pow,h₀,h₁,h₂,one_pow,mul_one]

def uv : Bi ℚ →+* ℚ[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C X,X]

def raw (c : ℚ) : ℚ[X][X] := uv ((moving c).d (homogeneous f))

def line (c : ℚ) : ℚ[X][X] := 1 + C (C c) * X

theorem raw_eq (c : ℚ) : raw f c = ∑ d ∈ f.support,
    C (C (f.coeff d) * X ^ (f.totalDegree - (d 0+d 1))) *
    (X ^ d 0 * line c ^ d 1) := by
  rw [raw,homogeneous,map_sum,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [uv,moving,line]
  ring

theorem line_le (c : ℚ) : (line c).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans (by simp)

theorem block_le (c : ℚ) (i j : ℕ) : (X ^ i * line c ^ j).natDegree ≤ i+j := by
  refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (line_le c)).trans (by simp))

theorem raw_le (c : ℚ) : (raw f c).natDegree ≤ f.totalDegree := by
  rw [raw_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d h => ?_
  exact (natDegree_C_mul_le _ _).trans ((block_le c _ _).trans (bound f h))

theorem raw_top (c : ℚ) : (raw f c).coeff f.totalDegree = C ((leading f).eval c) := by
  rw [raw_eq,finsetSum_coeff,leading,eval_finsetSum,map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [coeff_C_mul]
  have h := bound f hd
  split_ifs with he
  · have lc : (line c ^ d 1).coeff (d 1) = C c ^ d 1 := by
      have t := coeff_pow_of_natDegree_le (m := d 1) (line_le c)
      rw [mul_one] at t
      rw [t]
      simp [line,coeff_one]
    rw [← he,add_comm (d 0),coeff_X_pow_mul,lc,add_comm (d 1)]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((block_le c _ _).trans_lt (lt_of_le_of_ne h he))]
    simp

def normalized (c : ℚ) : ℚ[X][X] := C (C ((leading f).eval c)⁻¹) * raw f c

theorem monicity {c : ℚ} (hc : (leading f).eval c ≠ 0) :
    (normalized f c).Monic ∧ (normalized f c).natDegree = f.totalDegree := by
  have h : (normalized f c).coeff f.totalDegree = 1 := by
    rw [normalized,coeff_C_mul,raw_top,← map_mul,inv_mul_cancel₀ hc,map_one]
  have he : (normalized f c).natDegree = f.totalDegree := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_C_mul_le _ _).trans (raw_le f c)) (show (normalized f c).coeff f.totalDegree ≠ 0 by
      rw [h]; exact one_ne_zero)
  exact ⟨by rw [Monic,leadingCoeff,he,h],he⟩

theorem reading {c : ℚ} (hc : (leading f).eval c ≠ 0) (u v : ℚ) (hu : u ≠ 0) :
    (leading f).eval c * eval₂ (evalRingHom u) v (normalized f c) =
      u ^ f.totalDegree * evaluation f (v/u,(1+c*v)/u) := by
  have e : (evalRingHom u) (C ((leading f).eval c)⁻¹) = ((leading f).eval c)⁻¹ := eval_C
  rw [normalized,eval₂_mul,eval₂_C,e,← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  rw [raw_eq,eval₂_finsetSum,evaluation,MvPolynomial.eval_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [eval₂_mul,eval₂_C,eval₂_mul,eval₂_pow,eval₂_pow,eval₂_X,line,
    eval₂_add,eval₂_one,eval₂_mul,eval₂_C,eval₂_X]
  have hprod (x : Fin 2 → ℚ) :
      (∏ i ∈ d.support, x i ^ d i) = x 0 ^ d 0 * x 1 ^ d 1 := by
    exact (Finsupp.prod_fintype d (fun i e => x i ^ e) (by simp)).trans (Fin.prod_univ_two _)
  rw [hprod]
  simp only [coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X,Matrix.cons_val_zero,
    Matrix.cons_val_one,div_pow]
  have he := congrArg (fun n => u^n) (Nat.sub_add_cancel (bound f hd))
  rw [pow_add,pow_add] at he
  rw [← he]
  field_simp

def inner : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] ℚ[X] :=
  MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)

def xyEquiv : Bi ℚ ≃ₐ[ℚ] ℚ[X][X] :=
  (MvPolynomial.renameEquiv ℚ (Equiv.swap 0 1)).trans
    ((MvPolynomial.finSuccEquiv ℚ 1).trans (Polynomial.mapAlgEquiv inner))

theorem xy_apply (p : Bi ℚ) : xyEquiv p = uv p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [uv,MvPolynomial.eval₂Hom_C]
    exact xyEquiv.commutes r
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp]
    congr 1
    have h : inner (MvPolynomial.X 0) = X := by
      rw [inner,MvPolynomial.X,MvPolynomial.uniqueAlgEquiv_monomial]
      simp [Polynomial.X,show (default : Fin 1) = 0 from rfl]
    rw [uv,MvPolynomial.eval₂Hom_X',xyEquiv,AlgEquiv.trans_apply,AlgEquiv.trans_apply,
      MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X]
    fin_cases i
    · change Polynomial.map inner.toRingEquiv.toRingHom
        (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = C X
      rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]
      exact congrArg C h
    · change Polynomial.map inner.toRingEquiv.toRingHom
        (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X 0)) = X
      rw [MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]

theorem second (c : ℚ) :
    xyEquiv ((moving c).d (MvPolynomial.X 2 ^ f.totalDegree)) = C (X ^ f.totalDegree) := by
  rw [xy_apply]
  simp [uv,moving]

def chartIdeal (c : ℚ) : Ideal (Bi ℚ) :=
  Ideal.span {(moving c).d (homogeneous f), (moving c).d (MvPolynomial.X 2 ^ f.totalDegree)}

theorem chartMap {c : ℚ} (hc : (leading f).eval c ≠ 0) :
    Ideal.span {normalized f c, C (X ^ f.totalDegree)} =
      Ideal.map xyEquiv.toAlgHom (chartIdeal f c) := by
  rw [chartIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  simp only [AlgEquiv.coe_toAlgHom,second]
  rw [xy_apply, ← raw,normalized,Ideal.span_insert,Ideal.span_insert (raw f c)]
  have unit : IsUnit (C (C ((leading f).eval c)⁻¹) : ℚ[X][X]) :=
    ((IsUnit.mk0 _ (inv_ne_zero hc)).map C).map C
  rw [Ideal.span_singleton_mul_left_unit unit]

def commonAlgebra {c : ℚ} (hc : (leading f).eval c ≠ 0) :
    (Bi ℚ ⧸ chartIdeal f c) ≃ₐ[ℚ] pairRing (normalized f c) (C (X ^ f.totalDegree)) :=
  Ideal.quotientEquivAlg _ _ xyEquiv (chartMap f hc)

theorem finiteChart {c : ℚ} (hc : (leading f).eval c ≠ 0) :
    Module.Finite ℚ (pairRing (normalized f c) (C (X^f.totalDegree))) ∧
    Module.finrank ℚ (pairRing (normalized f c) (C (X^f.totalDegree))) = f.totalDegree^2 := by
  obtain ⟨hm,hd⟩ := monicity f hc
  obtain ⟨hf,hr⟩ := initial hm _ hd
  exact ⟨Module.Finite.equiv (commonEquiv _ _).symm,(commonEquiv _ _).finrank_eq.trans hr⟩

theorem legal : 0 < (MvPolynomial.X (0 : Fin 2) : BinaryPolynomial).totalDegree := by simp

theorem noOrigin : ¬ Nonempty (Σ x : State 0, Origin x) := by
  rintro ⟨⟨x,o⟩⟩
  have he := o.polynomial 1 0 one_ne_zero
  have h := o.monic.natDegree_eq_zero.mp (by rw [o.degree]; simp)
  simp [h,evaluation] at he
  exact o.ne he

theorem positive (h : ¬ Row27.SingleParameter Set.univ (Row27.value (Row27.liftRat f))) :
    0 < f.totalDegree := by
  by_contra! hn
  have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  apply h
  refine ⟨X^2 + C (f.coeff 0 : ℝ),le_of_eq natDegree_X_pow_add_C.symm,?_⟩
  intro z _
  refine ⟨0,?_⟩
  rw [Row27.lifted_value,integerEvaluation,evaluation]
  conv_lhs => rw [e]
  simp

end Origin62
namespace Origin62
open PolynomialValues.Arithmetic.Deduction.BinaryValues Polynomial Blowup60
open OAI.NumberTheory.Vojta CategoryTheory AlgebraicGeometry Seat59
set_option maxHeartbeats 1400000

theorem chartTheorem (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    ∃ (c : ℕ) (a : ℚ) (p : ℚ[X][X]), c ≤ f.totalDegree ∧ a ≠ 0 ∧
      (∀ u v : ℚ, u ≠ 0 → a * eval₂ (evalRingHom u) v p =
        u ^ f.totalDegree * evaluation f (v/u,(1+c*v)/u)) ∧
      p.Monic ∧ p.natDegree = f.totalDegree ∧
      Module.Finite ℚ (pairRing p (C (X^f.totalDegree))) ∧
      Module.finrank ℚ (pairRing p (C (X^f.totalDegree))) = f.totalDegree^2 := by
  obtain ⟨c,hc,ne⟩ := slope f hn
  exact ⟨c,_,_,hc,ne,reading f ne,(monicity f ne).1,(monicity f ne).2,finiteChart f ne⟩

theorem linearCase :
    leading (MvPolynomial.X (0 : Fin 2)) = 1 ∧
    normalized (MvPolynomial.X (0 : Fin 2)) 0 = X := by
  have ht : leading (MvPolynomial.X (0 : Fin 2)) = 1 := by
    simp [leading,MvPolynomial.support_X,MvPolynomial.coeff_X]
  rw [ht,normalized,ht,raw_eq]
  simp [MvPolynomial.support_X,MvPolynomial.coeff_X]

end Origin62

namespace Origin62
open AlgebraicGeometry CategoryTheory HomogeneousLocalization OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1600000

namespace Frame
variable (F : Frame ℚ)

abbrev U := Proj.basicOpen (gr ℚ) F.H

def form : CommRingCat.of (Away (gr ℚ) F.H) ⟶ Γ(F.U.toScheme,⊤) :=
  Proj.awayToSection (gr ℚ) F.H ≫ F.U.topIso.inv

theorem pullForm :
    F.form ≫ F.iso.hom.appTop =
      CommRingCat.ofHom F.read ≫ (Scheme.ΓSpecIso (.of (Bi ℚ))).inv := by
  let e := Proj.basicOpenIsoSpec (gr ℚ) F.H F.lin Nat.one_pos
  have eq : F.form = (Scheme.ΓSpecIso (.of (Away (gr ℚ) F.H))).inv ≫ e.hom.appTop := by
    unfold e
    erw [Proj.basicOpenIsoSpec_hom]
    change _ = _ ≫ (Proj.basicOpenToSpec _ _).app ⊤
    erw [Proj.basicOpenToSpec_app_top,Iso.inv_hom_id_assoc]
    rfl
  change F.form ≫ (Spec.map (CommRingCat.ofHom F.read) ≫ e.inv).appTop = _
  rw [eq,Scheme.Hom.comp_appTop,Category.assoc,← Category.assoc e.hom.appTop,
    ← Scheme.Hom.comp_appTop,e.inv_hom_id,Scheme.Hom.id_appTop,Category.id_comp]
  exact (Scheme.ΓSpecIso_inv_naturality _).symm

def ambientGerm (y : sp (Bi ℚ)) :
    CommRingCat.of (Away (gr ℚ) F.H) ⟶ (plane ℚ).presheaf.stalk (F.embed y) :=
  F.form ≫ F.U.toScheme.presheaf.germ ⊤ (F.iso.hom y) trivial ≫
    (F.U.stalkIso (F.iso.hom y)).hom

theorem pullGerm (y : sp (Bi ℚ)) :
    F.ambientGerm y ≫ F.embed.stalkMap y =
      CommRingCat.ofHom F.read ≫ (Scheme.ΓSpecIso (.of (Bi ℚ))).inv ≫
        (sp (Bi ℚ)).presheaf.germ ⊤ y trivial := by
  unfold ambientGerm embed
  erw [Scheme.Hom.stalkMap_comp,Category.assoc F.form,Category.assoc (F.U.toScheme.presheaf.germ _ _ _),← Scheme.Opens.stalkIso_inv F.U, Iso.hom_inv_id_assoc]
  erw [Scheme.Hom.germ_stalkMap]
  change F.form ≫ F.iso.hom.appTop ≫ (sp (Bi ℚ)).presheaf.germ ⊤ y trivial = _
  rw [← Category.assoc,pullForm,Category.assoc]

theorem pullFraction (y : sp (Bi ℚ)) {n : ℕ} {p : Tri ℚ} (h : p.IsHomogeneous n) :
    (F.embed.stalkMap y).hom ((F.ambientGerm y).hom (F.frac h)) =
      ((sp (Bi ℚ)).presheaf.germ ⊤ y trivial).hom
        ((Scheme.ΓSpecIso (.of (Bi ℚ))).inv.hom (F.d p)) := by
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (F.pullGerm y)) (F.frac h)
  rw [← F.read_frac h]
  exact e
end Frame

def ordered (f : BinaryPolynomial) (y : sp (Bi ℚ)) : Fin 2 → O ((infinity ℚ).embed y) :=
  let F := infinity ℚ
  ![(F.ambientGerm y).hom (F.frac (homogeneous_degree f)),
    (F.ambientGerm y).hom (F.frac (MvPolynomial.isHomogeneous_X_pow 2 f.totalDegree))]

theorem orderedStalk (f : BinaryPolynomial) (y : sp (Bi ℚ)) :
    let r := fun i => ((infinity ℚ).embed.stalkMap y).hom (ordered f y i)
    r 1 = 1 ∧ r 0 = ((sp BinaryPolynomial).presheaf.germ ⊤ y trivial).hom
      ((Scheme.ΓSpecIso (.of BinaryPolynomial)).inv.hom f) * r 1 := by
  have h₁ : ((infinity ℚ).embed.stalkMap y).hom (ordered f y 1) = 1 := by
    have hz : (infinity ℚ).d (MvPolynomial.X 2) = 1 := (infinity ℚ).unit
    have h := (infinity ℚ).pullFraction y (MvPolynomial.isHomogeneous_X_pow 2 f.totalDegree)
    rw [map_pow,hz,one_pow,map_one,map_one] at h
    exact h
  refine ⟨h₁,?_⟩
  dsimp only
  erw [h₁,mul_one]
  have h := (infinity ℚ).pullFraction y (homogeneous_degree f)
  rw [planeRead] at h
  exact h
end Origin62


namespace Origin62
open PolynomialValues.Arithmetic.Deduction.BinaryValues Blowup60
open OAI.NumberTheory.Vojta CategoryTheory AlgebraicGeometry Seat59
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000

theorem finiteResidue (G : IntegralPlane) (P : G.X) (hp : IsClosed ({P} : Set G.X)) :
    ∃ a : Algebra ℚ (G.X.residueField P), @Module.Finite ℚ (G.X.residueField P)
      _ _ a.toModule := by
  have : IsClosedImmersion (G.X.fromSpecResidueField P) :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.range_fromSpecResidueField]; exact hp)
  have := G.proper
  have ty : LocallyOfFiniteType (G.X.fromSpecResidueField P ≫ G.π) := inferInstance
  obtain ⟨m,hm⟩ := Spec.map_surjective (G.X.fromSpecResidueField P ≫ G.π)
  rw [← hm] at ty
  have tf : m.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ty
  let a : Algebra ℚ (G.X.residueField P) := m.hom.toAlgebra
  refine ⟨a,?_⟩
  exact (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr tf)

variable {f : BinaryPolynomial} (x : State f) (P : x.G.X)

theorem inMax (hP : P ∈ x.Z.support) :
    idealAt x.Z P ≤ IsLocalRing.maximalIdeal (O P) := by
  refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
  intro r hr
  have h := (Scheme.IdealSheafData.mem_support_iff.mp hP) U
  have hn := (x.G.X.mem_zeroLocus_iff _ P).mp h r hr
  exact fun hu => hn ((x.G.X.mem_basicOpen r P hU).mpr hu)

theorem nonzeroStalk : idealAt x.Z P ≠ ⊥ := by
  have := x.G.integral
  obtain ⟨V,hV,hP,_⟩ := exists_isAffineOpen_mem_and_subset
    (show P ∈ (⊤ : x.G.X.Opens) from trivial)
  let U : x.G.X.affineOpens := ⟨V,hV⟩
  intro hz
  have eq : (x.Z.ideal U).map (x.G.X.presheaf.germ V P hP).hom = ⊥ := by
    apply bot_unique
    rw [← hz]
    exact le_iSup_of_le U (le_iSup_of_le hP le_rfl)
  have h : x.Z.ideal U = ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (f := (x.G.X.presheaf.germ V P hP).hom)
      (germ_injective_of_isIntegral _ P hP)).mp eq
  obtain ⟨y,hy⟩ := x.G.base.dense.exists_mem_open V.isOpen ⟨P,hP⟩
  apply x.infinity (x.G.base.ι y) _ ⟨y,rfl⟩
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hy).mpr
  erw [h,x.G.X.mem_zeroLocus_iff]
  intro r hr
  have er : r = 0 := hr
  erw [er,Scheme.basicOpen_zero]
  exact id

theorem sharpOrder {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (ne : I ≠ ⊥) (h : I ≤ IsLocalRing.maximalIdeal A) :
    ∃ k : ℕ, 0 < k ∧ I ≤ IsLocalRing.maximalIdeal A ^ k ∧
      ¬ I ≤ IsLocalRing.maximalIdeal A ^ (k+1) := by
  classical
  let m := IsLocalRing.maximalIdeal A
  have ex : ∃ n : ℕ, ¬ I ≤ m ^ (n+1) := by
    by_contra! hx
    apply ne
    apply bot_unique
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal A).ne_top]
    refine le_iInf fun n => ?_
    cases n with
    | zero => simp
    | succ n => exact hx n
  refine ⟨Nat.find ex,?_,?_,Nat.find_spec ex⟩
  · by_contra! h0
    have hn := Nat.find_spec ex
    rw [Nat.eq_zero_of_le_zero h0,zero_add,pow_one] at hn
    exact hn h
  · cases e : Nat.find ex with
    | zero => simp
    | succ n => exact not_not.mp (Nat.find_min ex (by omega : n < Nat.find ex))

theorem choose61 (hP : P ∈ x.Z.support) : ∃ a : Centre x, a.pt = P := by
  have := x.G.proper
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨k,hk,hord,hs⟩ := sharpOrder _ (nonzeroStalk x P) (inMax x P hP)
  obtain ⟨a,ha⟩ := finiteResidue x.G P (x.closed P hP)
  exact ⟨⟨P,hP,_,inferInstance,a,ha,RingEquiv.refl _,k,hk,hord,hs⟩,rfl⟩
end Origin62
namespace Origin62
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues Blowup60
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
variable (f : BinaryPolynomial) (c : ℚ)

abbrev B := Bi ℚ ⧸ chartIdeal f c

def immersion : sp (B f c) ⟶ plane ℚ :=
  spMap (Ideal.Quotient.mk (chartIdeal f c)) ≫ (moving c).embed

theorem finiteB (hc : (leading f).eval c ≠ 0) : Module.Finite ℚ (B f c) := by
  have := (finiteChart f hc).1
  exact Module.Finite.equiv (commonAlgebra f hc).symm.toLinearEquiv

theorem immersion_closed (hc : (leading f).eval c ≠ 0) : IsClosedImmersion (immersion f c) := by
  have : IsClosedImmersion (spMap (Ideal.Quotient.mk (chartIdeal f c))) :=
    IsClosedImmersion.spec_of_quotient_mk (R := .of (Bi ℚ)) _
  have : IsFinite (immersion f c ≫ groundMap ℚ) := by
    rw [immersion,Category.assoc,Frame.ground]
    unfold spMap
    rw [← Spec.map_comp]
    apply (IsFinite.SpecMap_iff _).mpr
    exact RingHom.finite_algebraMap.mpr (finiteB f c hc)
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp _ (groundMap ℚ),by unfold immersion; infer_instance⟩

def baseScheme := (immersion f c).ker

theorem baseRange (hc : (leading f).eval c ≠ 0) :
    ((baseScheme f c).support : Set (plane ℚ)) = Set.range (immersion f c) := by
  have := immersion_closed f c hc
  exact (Scheme.Hom.support_ker _).trans (immersion f c).isClosedEmbedding.isClosed_range.closure_eq

theorem baseClosed (hc : (leading f).eval c ≠ 0) (x : plane ℚ) (hx : x ∈ (baseScheme f c).support) :
    IsClosed ({x} : Set (plane ℚ)) := by
  have := immersion_closed f c hc
  have := finiteB f c hc
  have := IsArtinianRing.of_finite ℚ (B f c)
  obtain ⟨y,rfl⟩ := (baseRange f c hc ▸ (show x ∈ ((baseScheme f c).support : Set (plane ℚ)) from hx) :
    x ∈ Set.range (immersion f c))
  have cl : IsClosed ({y} : Set (PrimeSpectrum (B f c))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr
      ((IsArtinianRing.isPrime_iff_isMaximal y.asIdeal).mp y.isPrime)
  rw [← Set.image_singleton]
  exact (immersion f c).isClosedEmbedding.isClosedMap _ cl

def baseIso (hc : (leading f).eval c ≠ 0) :
    sp (B f c) ≅ (baseScheme f c).subscheme := by
  have := immersion_closed f c hc
  let e := @asIso _ _ _ _ (immersion f c).toImage
    (IsClosedImmersion.instIsIsoSchemeToImage (immersion f c))
  exact e

theorem baseAffine (hc : (leading f).eval c ≠ 0) : IsAffine (baseScheme f c).subscheme :=
  IsAffine.of_isIso (baseIso f c hc).inv

def coordinate (hc : (leading f).eval c ≠ 0) :
    B f c ≃+* Γ((baseScheme f c).subscheme,⊤) :=
  ((Scheme.Γ.mapIso (baseIso f c hc).op) ≪≫
    Scheme.ΓSpecIso (.of (B f c))).symm.commRingCatIsoToRingEquiv

theorem missesPlane (hc : (leading f).eval c ≠ 0) (x : plane ℚ)
    (hx : x ∈ (baseScheme f c).support) : x ∉ Set.range model.base.ι := by
  obtain ⟨y,rfl⟩ := (baseRange f c hc ▸ (show x ∈ ((baseScheme f c).support : Set (plane ℚ)) from hx) :
    x ∈ Set.range (immersion f c))
  rw [actualOpen]
  intro hi
  have mem : immersion f c y ∈ (std (R := ℚ) 2).embed.opensRange :=
    Scheme.Hom.mem_opensRange.mpr hi
  rw [Frame.range,immersion,Frame.asAway,Scheme.Hom.comp_apply] at mem
  let F := moving c
  let z := (MvPolynomial.X (2 : Fin 3) : Tri ℚ)
  have hz : z ∈ gr ℚ 1 := MvPolynomial.isHomogeneous_X ℚ 2
  let q := Ideal.Quotient.mk (chartIdeal f c)
  have hh : spMap F.read (spMap q y) ∈
      Proj.awayι (gr ℚ) F.H F.lin Nat.one_pos ⁻¹ᵁ Proj.basicOpen (gr ℚ) z := mem
  erw [Proj.awayι_preimage_basicOpen _ F.lin Nat.one_pos hz Nat.one_pos] at hh
  have hpow : (z^1).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X_pow 2 1
  have ne : q (F.read (F.frac hpow)) ∉ (show PrimeSpectrum (B f c) from y).asIdeal :=
    (PrimeSpectrum.mem_basicOpen _ _).mp hh
  rw [F.read_frac,pow_one] at ne
  apply ne
  apply (show PrimeSpectrum (B f c) from y).isPrime.mem_of_pow_mem f.totalDegree
  rw [← map_pow,← map_pow]
  have he : q (F.d (z ^ f.totalDegree)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [F,z]))
  rw [he]
  exact Ideal.zero_mem _

end Origin62
