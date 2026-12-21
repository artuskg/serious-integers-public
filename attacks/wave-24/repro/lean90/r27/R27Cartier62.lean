import R27Generic62
noncomputable section
namespace Origin62
namespace Cartier
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Seat58
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1500000
variable {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

abbrev topIdeal [IsAffine X] (I : X.IdealSheafData) : Ideal Γ(X,⊤) :=
  Scheme.IdealSheafData.equivOfIsAffine I

theorem topLe [IsAffine X] (I J : X.IdealSheafData) : topIdeal I ≤ topIdeal J ↔ I ≤ J := by
  let e := (Scheme.IdealSheafData.equivOfIsAffine (X := X)).toOrderIso
  change e I ≤ e J ↔ I ≤ J
  exact e.le_iff_le

theorem comapTop [IsAffine X] [IsAffine Y] (f : X ⟶ Y) (I : Y.IdealSheafData) :
    topIdeal (I.comap f) = (topIdeal I).map f.appTop.hom := by
  have test (K : X.IdealSheafData) :
      topIdeal (I.comap f) ≤ topIdeal K ↔ (topIdeal I).map f.appTop.hom ≤ topIdeal K := by
    rw [topLe,← Scheme.IdealSheafData.le_map_iff_comap_le,Ideal.map_le_iff_le_comap,
      ← topLe I (K.map f)]
    unfold topIdeal
    simp only [Scheme.IdealSheafData.equivOfIsAffine_apply,Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    rfl
  refine le_antisymm ?_ ((test _).mp le_rfl)
  have h := test (Scheme.IdealSheafData.equivOfIsAffine.symm ((topIdeal I).map f.appTop.hom))
  unfold topIdeal at *
  rw [Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply] at h
  exact h.mpr le_rfl

abbrev ringIso (A : Type) [CommRing A] : Γ(sp A,⊤) ≃+* A :=
  (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv

def source (I : (sp A).IdealSheafData) : Ideal A :=
  (topIdeal I).map (ringIso A).toRingHom

theorem pullSpec (f : A →+* B) (I : (sp A).IdealSheafData) :
    source (I.comap (spMap f)) = (source I).map f := by
  rw [source,comapTop,source,Ideal.map_map,Ideal.map_map]
  have e : (ringIso B).toRingHom.comp (spMap f).appTop.hom =
      f.comp (ringIso A).toRingHom := congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
  rw [e]

theorem regularMap (g : A ≃+* B) {a : A} (h : a ∈ A⁰) : g a ∈ B⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z
  obtain ⟨b,rfl⟩ := g.surjective z
  rw [← map_mul,map_eq_zero_iff _ g.injective,map_eq_zero_iff _ g.injective]
  exact (mem_nonZeroDivisors_iff_right.mp h) b

theorem getFrame (I : X.IdealSheafData) (j : sp A ⟶ X) [IsOpenImmersion j]
    (r : A) (hr : r ∈ A⁰) (h : source (I.comap j) = Ideal.span {r}) :
    ∃ a : Γ(X,j ''ᵁ ⊤), a ∈ (Γ(X,j ''ᵁ ⊤))⁰ ∧
      I.ideal ⟨j ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion j⟩ = Ideal.span {a} := by
  let e := (j.appIso ⊤).symm.commRingCatIsoToRingEquiv
  let t := (ringIso A).symm
  refine ⟨e (t r),regularMap e (regularMap t hr),?_⟩
  have eq : topIdeal (I.comap j) = Ideal.span {t r} := by
    rw [← Set.image_singleton,← Ideal.map_span t,← h,source]
    exact (Ideal.map_of_equiv (ringIso A)).symm
  let U : X.affineOpens := ⟨j ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion j⟩
  have he : topIdeal (I.comap j) = Ideal.comap e (I.ideal U) :=
    I.ideal_comap_of_isOpenImmersion j ⟨⊤,isAffineOpen_top _⟩
  exact (Ideal.map_comap_eq_self_of_equiv e (I.ideal U)).symm.trans (by
    rw [← he,eq,Ideal.map_span,Set.image_singleton])

variable {T : Subring Kxy}

theorem cartier (I : (sp T).IdealSheafData) :
    IsEffectiveCartier (I.comap (Rees.projection (source I))) := by
  intro x
  obtain ⟨a,ha,ne,hx⟩ := Rees.covers (source I) x
  let j := Rees.chart (source I) a ha ne
  refine ⟨⟨j ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion j⟩,?_,
    getFrame _ j _ (Rees.regular (source I) a ne) ?_⟩
  · change x ∈ j ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hx
  · unfold j
    rw [← Scheme.IdealSheafData.comap_comp,Rees.toBase,pullSpec,Rees.principal _ _ ha ne]

theorem chartLift (I : (sp T).IdealSheafData) (f : T →+* B) (a : T)
    (ha : a ∈ source I) (ne : a.val ≠ 0) (reg : f a ∈ B⁰)
    (gen : source (I.comap (spMap f)) = Ideal.span {f a}) :
    ∃! h : sp B ⟶ sp (Rees.C (source I) a),
      h ≫ Rees.chart (source I) a ha ne ≫ Rees.projection (source I) = spMap f := by
  rw [pullSpec] at gen
  obtain ⟨g,hg,uniq⟩ := Rees.lift _ a f ha ne reg gen
  refine ⟨spMap g,?_,?_⟩
  · dsimp only
    rw [Rees.toBase]
    unfold spMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom hg)
  · intro h eq
    obtain ⟨w,rfl⟩ := Spec.map_surjective h
    rw [Rees.toBase] at eq
    unfold spMap at eq
    rw [← Spec.map_comp] at eq
    exact congrArg Spec.map (congrArg CommRingCat.ofHom
      (uniq w.hom (congrArg CommRingCat.Hom.hom (Spec.map_injective eq))))

open Rees HomogeneousLocalization CategoryTheory.Limits

theorem overlap (I : Ideal T) (d a : T) (hd : d ∈ I) (ha : a ∈ I)
    (nd : d.val ≠ 0) (na : a.val ≠ 0) :
    chart I d hd nd ⁻¹ᵁ (chart I a ha na).opensRange =
    PrimeSpectrum.basicOpen (coeff I d a ha) := by
  have e : chart I d hd nd = spMap (chartIso I d hd nd).toRingHom ≫
      Proj.awayι (grade I) _ (linear I d hd) Nat.one_pos := by
    erw [← Proj.basicOpenIsoSpec_inv_ι,← Category.assoc]
    rfl
  erw [e,chartRange,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ _ _ (linear I a ha) Nat.one_pos,SpecMap_preimage_basicOpen]
  apply congrArg PrimeSpectrum.basicOpen
  change chartIso I d hd nd (Away.isLocalizationElem (linear I d hd) (linear I a ha)) = _
  unfold Away.isLocalizationElem
  apply Subtype.ext
  change read I d hd nd (Away.mk _ _ _ _ _) = a.val / d.val
  apply (eq_div_iff nd).mpr
  have q := readEq I d hd nd 1 (linearTerm I a ha ^ 1) (by simpa using linear I a ha)
  rw [pow_one d.val,evTerm I _ 1 a (by rw [pow_one]; rfl)] at q
  exact q

theorem onChart (I : Ideal T) (f : T →+* B) (a : T) (ha : a ∈ I) (na : a.val ≠ 0)
    (reg : f a ∈ B⁰) (gen : I.map f = Ideal.span {f a})
    (d : T) (hd : d ∈ I) (nd : d.val ≠ 0) (g : C I d →+* B)
    (hg : g.comp (base I d) = f) (x : sp B) :
    (spMap g ≫ chart I d hd nd) x ∈ (chart I a ha na).opensRange := by
  obtain ⟨h,hh,_⟩ := Rees.lift I a f ha na reg gen
  have e := two I a f ha na reg d hd nd h g hh hg
  change x ∈ (spMap g ≫ chart I d hd nd) ⁻¹ᵁ (chart I a ha na).opensRange
  erw [Scheme.Hom.comp_preimage,overlap,SpecMap_preimage_basicOpen,PrimeSpectrum.mem_basicOpen]
  intro hx
  apply (Ideal.ne_top_iff_one x.asIdeal).mp x.isPrime.ne_top
  rw [← e]
  exact x.asIdeal.mul_mem_left _ hx

theorem flatRegular (f : A →+* B) (h : f.Flat) {r : A} (hr : r ∈ A⁰) : f r ∈ B⁰ := by
  let := f.toAlgebra
  let : Module.Flat A B := h
  have inj := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) hr
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply inj
  change r • z = r • (0 : B)
  rw [smul_zero]
  exact (mul_comm (f r) z).trans hz

theorem localImage (I : Ideal T) (f : T →+* B) [IsLocalRing B] (a : T) (ha : a ∈ I)
    (na : a.val ≠ 0) (reg : f a ∈ B⁰) (gen : I.map f = Ideal.span {f a})
    (h : sp B ⟶ blow I) (he : h ≫ projection I = spMap f) (x : sp B) :
    h x ∈ (chart I a ha na).opensRange := by
  obtain ⟨d,hd,nd,hx⟩ := covers I (h (IsLocalRing.closedPoint B))
  let j := chart I d hd nd
  have inc : Set.range h ⊆ Set.range j := by
    rintro _ ⟨y,rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    change y ∈ h ⁻¹ᵁ j.opensRange
    rw [Scheme.preimage_eq_top_of_closedPoint_mem h hx]
    trivial
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift j h inc)
  have eq : spMap g.hom ≫ j = h := by
    change Spec.map g ≫ j = _
    rw [hg,IsOpenImmersion.lift_fac]
  rw [← eq] at he ⊢
  unfold j at he
  rw [Category.assoc,toBase] at he
  unfold spMap at he
  rw [← Spec.map_comp] at he
  exact onChart _ f a ha na reg gen d hd nd g.hom
    (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) x

theorem land (I : Ideal T) (f : T →+* B) (a : T) (ha : a ∈ I) (na : a.val ≠ 0)
    (reg : f a ∈ B⁰) (gen : I.map f = Ideal.span {f a})
    (h : sp B ⟶ blow I) (he : h ≫ projection I = spMap f) :
    Set.range h ⊆ Set.range (chart I a ha na) := by
  rintro _ ⟨x,rfl⟩
  let p : PrimeSpectrum B := x
  let S := Localization.AtPrime p.asIdeal
  let l := algebraMap B S
  have eq : spMap l (IsLocalRing.closedPoint S) = x :=
    PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal S p.asIdeal)
  have hr : l (f a) ∈ S⁰ := IsLocalization.nonZeroDivisors_le_comap p.asIdeal.primeCompl S reg
  apply Scheme.Hom.mem_opensRange.mp
  rw [← eq]
  change (spMap l ≫ h) (IsLocalRing.closedPoint S) ∈ (chart I a ha na).opensRange
  apply localImage I (l.comp f) a ha na hr
  · rw [← Ideal.map_map,gen,Ideal.map_span,Set.image_singleton]; rfl
  · rw [Category.assoc,he]
    unfold spMap
    rw [← Spec.map_comp]
    rfl

theorem exactLift (I : (sp T).IdealSheafData) (f : T →+* B) (a : T) (ha : a ∈ source I)
    (na : a.val ≠ 0) (reg : f a ∈ B⁰) (gen : (source I).map f = Ideal.span {f a}) :
    ∃! h : sp B ⟶ blow (source I), h ≫ projection (source I) = spMap f := by
  obtain ⟨g,hg,u⟩ := chartLift I f a ha na reg ((pullSpec f I).trans gen)
  let j := chart (source I) a ha na
  refine ⟨g ≫ j, (Category.assoc _ _ _).trans hg, ?_⟩
  intro h he
  have inc := land (source I) f a ha na reg gen h he
  have l := IsOpenImmersion.lift_fac j h inc
  exact l.symm.trans (congrArg (· ≫ j) (u _ (by dsimp only; rw [← Category.assoc,IsOpenImmersion.lift_fac,he])))

def solves {Z : Scheme.{0}} (p : Y ⟶ Z) (g : X ⟶ Z) : Prop :=
  (∃ h : X ⟶ Y, h ≫ p = g) ∧ ∀ {W : Scheme.{0}} (j : W ⟶ X) [IsOpenImmersion j]
    (u v : W ⟶ Y), u ≫ p = j ≫ g → v ≫ p = j ≫ g → u = v

theorem descent {Z : Scheme.{0}} (p : Y ⟶ Z) (g : X ⟶ Z) (V : X.OpenCover.{0})
    (localSol : ∀ i, solves p (V.f i ≫ g)) : solves p g := by
  choose s hs using fun i => (localSol i).1
  have eq (i j : V.I₀) :
      pullback.fst (V.f i) (V.f j) ≫ s i = pullback.snd (V.f i) (V.f j) ≫ s j := by
    apply (localSol i).2 (pullback.fst (V.f i) (V.f j))
    · rw [Category.assoc,hs]
    · rw [Category.assoc,hs,← Category.assoc,← pullback.condition,Category.assoc]
  constructor
  · refine ⟨V.glueMorphisms s eq,V.hom_ext _ _ fun i => ?_⟩
    rw [V.ι_glueMorphisms_assoc,hs]
  · intro W j _ u v hu hv
    apply Scheme.hom_ext_of_forall
    intro x
    obtain ⟨i,w,hw⟩ := V.exists_eq (j x)
    let U := j ⁻¹ᵁ (V.f i).opensRange
    have inc : Set.range (U.ι ≫ j) ⊆ Set.range (V.f i) := by
      rintro _ ⟨z,rfl⟩
      exact Scheme.Hom.mem_opensRange.mp (show j (U.ι z) ∈ (V.f i).opensRange from z.property)
    let k := IsOpenImmersion.lift (V.f i) (U.ι ≫ j) inc
    refine ⟨U, Scheme.Hom.mem_opensRange.mpr ⟨w,hw⟩, ?_⟩
    apply (localSol i).2 k
    · rw [Category.assoc,hu,← Category.assoc k,IsOpenImmersion.lift_fac,Category.assoc]
    · rw [Category.assoc,hv,← Category.assoc k,IsOpenImmersion.lift_fac,Category.assoc]

theorem solvesGen (I : (sp T).IdealSheafData) (f : T →+* B) (a : T) (ha : a ∈ source I)
    (na : a.val ≠ 0) (reg : f a ∈ B⁰) (gen : (source I).map f = Ideal.span {f a}) :
    solves (projection (source I)) (spMap f) := by
  refine ⟨(exactLift I f a ha na reg gen).exists,?_⟩
  intro W j _ u v hu hv
  apply W.affineCover.hom_ext
  intro i
  let t := W.affineCover.f i
  have flt : Flat (t ≫ j) := by unfold t; infer_instance
  obtain ⟨k,hk⟩ := Spec.map_surjective (t ≫ j)
  have fl : k.hom.Flat := Flat.SpecMap_iff.mp (by rw [hk]; exact flt)
  have e : spMap (k.hom.comp f) = t ≫ j ≫ spMap f := by
    erw [← Category.assoc,← hk]
    unfold spMap
    erw [← Spec.map_comp]
    rfl
  apply (exactLift I (k.hom.comp f) a ha na (flatRegular _ fl reg)
    (by rw [← Ideal.map_map,gen,Ideal.map_span,Set.image_singleton]; rfl)).unique
  · dsimp only; erw [Category.assoc,hu,e]; rfl
  · dsimp only; erw [Category.assoc,hv,e]; rfl

theorem solvesPrincipal (I : (sp T).IdealSheafData) (f : T →+* B)
    (r : B) (reg : r ∈ B⁰) (gen : (source I).map f = Ideal.span {r}) :
    solves (projection (source I)) (spMap f) := by
  let E := {z : T × B // z.1 ∈ source I ∧ z.1.val ≠ 0 ∧ f z.1 = r*z.2}
  let s (e : E) : B := e.val.2
  have hs : Ideal.span (Set.range s) = ⊤ := by
    have le : (source I).map f ≤ Ideal.span {r} * Ideal.span (Set.range s) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change f a ∈ Ideal.span {r} * Ideal.span (Set.range s)
      by_cases h : a.val = 0
      · rw [show a = 0 from Subtype.ext h,map_zero]; exact zero_mem _
      have el := Ideal.mem_map_of_mem f ha
      rw [gen,Ideal.mem_span_singleton] at el
      obtain ⟨b,hb⟩ := el
      rw [hb]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton r))
        (Ideal.subset_span ⟨⟨(a,b),ha,h,hb⟩,rfl⟩)
    rw [gen] at le
    have le' : Ideal.span {r} * (⊤ : Ideal B) ≤ Ideal.span {r} * Ideal.span (Set.range s) :=
      by rwa [Ideal.mul_top]
    obtain ⟨z,hz,eq⟩ := Ideal.span_singleton_mul_le_span_singleton_mul.mp le' 1 trivial
    exact (Ideal.eq_top_iff_one _).mpr (((mul_cancel_left_mem_nonZeroDivisors reg).mp eq).symm ▸ hz)
  let V := Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of B) s hs
  apply descent _ _ V.openCover
  intro e
  let z : E := e
  let l := algebraMap B (Localization.Away (s z))
  have unit : IsUnit (l (s z)) := IsLocalization.Away.algebraMap_isUnit _
  have hr : l r ∈ (Localization.Away (s z))⁰ :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (s z)) _ reg
  have he : l.comp f z.val.1 = l r * l (s z) := by rw [RingHom.comp_apply,z.property.2.2,map_mul]
  change solves _ (spMap l ≫ spMap f)
  rw [show spMap l ≫ spMap f = spMap (l.comp f) by unfold spMap; rw [← Spec.map_comp]; rfl]
  apply solvesGen I _ z.val.1 z.property.1 z.property.2.1 (he ▸ mul_mem hr unit.mem_nonZeroDivisors)
  rw [← Ideal.map_map,gen,Ideal.map_span,Set.image_singleton,he,mul_comm,Ideal.span_singleton_mul_left_unit unit]

theorem openTest (I : (sp T).IdealSheafData) (g : X ⟶ sp T) {R : CommRingCat.{0}} (j : Spec R ⟶ X)
    [IsOpenImmersion j] (h : ∃ r : Γ(X,j ''ᵁ ⊤), r ∈ (Γ(X,j ''ᵁ ⊤))⁰ ∧
      (I.comap g).ideal ⟨j ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion j⟩ = Ideal.span {r}) :
    solves (projection (source I)) (j ≫ g) := by
  obtain ⟨r,hr,gen⟩ := h
  let e := (j.appIso ⊤).commRingCatIsoToRingEquiv
  have he : topIdeal ((I.comap g).comap j) = Ideal.comap e.symm (Ideal.span {r}) := by
    rw [← gen]
    exact (I.comap g).ideal_comap_of_isOpenImmersion j ⟨⊤,isAffineOpen_top _⟩
  rw [Ideal.comap_symm,Ideal.map_span,Set.image_singleton] at he
  obtain ⟨k,hk⟩ := Spec.map_surjective (j ≫ g)
  rw [← hk]
  apply solvesPrincipal I k.hom _ (regularMap (ringIso R) (regularMap e hr))
  rw [← pullSpec]
  change source (I.comap (Spec.map k)) = _
  rw [hk,Scheme.IdealSheafData.comap_comp,source,he,Ideal.map_span,Set.image_singleton]
  rfl

theorem blows (I : (sp T).IdealSheafData) :
    Blowup60.Blows I (Rees.projection (source I)) := by
  refine ⟨cartier I,?_⟩
  intro X g test
  have ok : solves (projection (source I)) g := by
    rcases test with h|h
    · apply descent _ _ X.affineCover
      intro i
      have ho : IsOpenImmersion (X.affineCover.f i) := by infer_instance
      refine @openTest _ _ I g _ (X.affineCover.f i) ho ?_
      rw [h,Scheme.IdealSheafData.ideal_top]
      exact ⟨1,one_mem _,Ideal.span_singleton_one.symm⟩
    choose U hx frame using h
    have aff (x : X) : IsAffineOpen (U x).val := (U x).property
    let V : X.OpenCover.{0} := Scheme.Cover.mkOfCovers X
      (fun x => Spec Γ(X,(U x).val)) (fun x => (aff x).fromSpec) (by
        intro x
        refine ⟨x,?_⟩
        apply Scheme.Hom.mem_opensRange.mp
        rw [IsAffineOpen.opensRange_fromSpec]
        exact hx x)
    apply descent _ _ V
    intro x
    apply openTest I g (aff x).fromSpec
    let pred (W : X.affineOpens) := ∃ r : Γ(X,W.val), r ∈ (Γ(X,W.val))⁰ ∧
      (I.comap g).ideal W = Ideal.span {r}
    let j := (aff x).fromSpec
    let W : X.affineOpens := ⟨j ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion j⟩
    change pred W
    have e : W = U x := Subtype.ext ((Scheme.Hom.image_top_eq_opensRange j).trans
      (aff x).opensRange_fromSpec)
    rw [e]
    exact frame x
  obtain ⟨m,e⟩ := ok.1
  exact ⟨m,e,fun u hu => ok.2 (𝟙 X) u m (hu.trans (Category.id_comp _).symm)
    (e.trans (Category.id_comp _).symm)⟩

end Cartier
end Origin62
