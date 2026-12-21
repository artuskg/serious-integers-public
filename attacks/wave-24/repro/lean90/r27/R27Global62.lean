import R27Cartier62
noncomputable section
namespace Origin62
namespace Global
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta Seat58 Seat59 Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1200000
variable {X Y Z W : Scheme.{0}}

def frame (I : X.IdealSheafData) (U : X.affineOpens) :=
  ∃ r : Γ(X,U.val), r ∈ (Γ(X,U.val))⁰ ∧ I.ideal U = Ideal.span {r}

theorem shrink {I : X.IdealSheafData} {U V : X.affineOpens} (h : V ≤ U)
    (hf : frame I U) : frame I V := by
  obtain ⟨r,hr,he⟩ := hf
  have flat := Flat.flat_appLE (𝟙 X) (show IsAffineOpen U.val from U.property)
    (show IsAffineOpen V.val from V.property) h
  unfold Scheme.Hom.appLE at flat
  erw [Scheme.Hom.id_app,Category.id_comp] at flat
  refine ⟨_,Cartier.flatRegular _ flat hr,?_⟩
  rw [← I.map_ideal h,he,Ideal.map_span,Set.image_singleton]
  rfl

def image (j : X ⟶ Y) [IsOpenImmersion j] (U : X.affineOpens) : Y.affineOpens :=
  ⟨j ''ᵁ U.val, (show IsAffineOpen U.val from U.property).image_of_isOpenImmersion j⟩

theorem imageFrame (I : Y.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] (U : X.affineOpens) :
    frame (I.comap j) U ↔ frame I (image j U) := by
  let e : Γ(Y,(image j U).val) ≃+* Γ(X,U.val) := (j.appIso U.val).commRingCatIsoToRingEquiv
  have eq : (I.comap j).ideal U = Ideal.comap e.symm (I.ideal (image j U)) :=
    I.ideal_comap_of_isOpenImmersion j U
  have eq2 := eq
  erw [Ideal.comap_symm] at eq
  constructor
  · rintro ⟨r,hr,he⟩
    refine ⟨_,Cartier.regularMap e.symm hr,?_⟩
    exact (Ideal.map_comap_eq_self_of_equiv e.symm (I.ideal (image j U))).symm.trans (by
      erw [← eq2,he,Ideal.map_span,Set.image_singleton])
  · rintro ⟨r,hr,he⟩
    refine ⟨_,Cartier.regularMap e hr,?_⟩
    erw [eq,he,Ideal.map_span,Set.image_singleton]

theorem restrict {I : Y.IdealSheafData} (h : IsEffectiveCartier I) (j : X ⟶ Y)
    [IsOpenImmersion j] : IsEffectiveCartier (I.comap j) := by
  intro x
  obtain ⟨U,hu,hf⟩ := h (j x)
  obtain ⟨V,hv,hx,le⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ j ⁻¹ᵁ U.val from hu)
  let W : X.affineOpens := ⟨V,hv⟩
  refine ⟨W,hx,(imageFrame I j W).mpr (shrink ?_ hf)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact le hz

theorem descend (I : X.IdealSheafData) (V : X.OpenCover.{0})
    (h : ∀ i, IsEffectiveCartier (I.comap (V.f i))) : IsEffectiveCartier I := by
  intro x
  obtain ⟨i,y,rfl⟩ := V.exists_eq x
  obtain ⟨U,hy,hf⟩ := h i y
  exact ⟨image (V.f i) U,⟨y,hy,rfl⟩,(imageFrame I (V.f i) U).mp hf⟩

def test (I : X.IdealSheafData) := I = ⊤ ∨ IsEffectiveCartier I

theorem stable {I : Y.IdealSheafData} (h : test I) (j : X ⟶ Y)
    [IsOpenImmersion j] : test (I.comap j) := by
  rcases h with h|h
  · exact .inl (by rw [h,Scheme.IdealSheafData.comap_top])
  exact .inr (restrict h j)

theorem localUniversal {I : X.IdealSheafData} {p : Y ⟶ X} (j : Z ⟶ X)
    {q : W ⟶ Z} {i : W ⟶ Y} (sq : IsPullback i q p j) (b : Blows (I.comap j) q)
    {U : Scheme.{0}} (g : U ⟶ Z) (h : test ((I.comap j).comap g)) :
    ∃! m : U ⟶ Y, m ≫ p = g ≫ j := by
  obtain ⟨m,e,u⟩ := b.universal g h
  refine ⟨m ≫ i,by dsimp only; rw [Category.assoc,sq.w,← Category.assoc,e],?_⟩
  intro n hn
  have l := u (sq.lift n g hn) (sq.lift_snd _ _ _)
  exact (sq.lift_fst n g hn).symm.trans (congrArg (· ≫ i) l)

theorem glueBlows (I : X.IdealSheafData) (p : Y ⟶ X) (V : X.OpenCover.{0})
    (W : Y.OpenCover.{0}) (idx : V.I₀ ≃ W.I₀) (q : ∀ i, W.X (idx i) ⟶ V.X i)
    (sq : ∀ i, IsPullback (W.f (idx i)) (q i) p (V.f i))
    (b : ∀ i, Blows (I.comap (V.f i)) (q i)) : Blows I p := by
  constructor
  · apply descend _ W
    intro j
    obtain ⟨i,rfl⟩ := idx.surjective j
    rw [← Scheme.IdealSheafData.comap_comp,(sq i).w,Scheme.IdealSheafData.comap_comp]
    exact (b i).cartier
  intro T g testg
  have ok : Cartier.solves p g := by
    apply Cartier.descent _ _ (V.pullback₁ g)
    intro i
    let l := V.pullbackHom g i
    let e := (V.pullback₁ g).f i
    have eq : l ≫ V.f i = e ≫ g := V.pullbackHom_map g i
    have ht : test ((I.comap (V.f i)).comap l) := by
      rw [← Scheme.IdealSheafData.comap_comp,eq,Scheme.IdealSheafData.comap_comp]
      exact stable testg e
    change Cartier.solves p (e ≫ g)
    rw [← eq]
    refine ⟨(localUniversal _ (sq i) (b i) l ht).exists,?_⟩
    intro S j _ u v hu hv
    have hs : test ((I.comap (V.f i)).comap (j ≫ l)) := by
      rw [Scheme.IdealSheafData.comap_comp]; exact stable ht j
    rw [← Category.assoc] at hu hv
    exact (localUniversal _ (sq i) (b i) _ hs).unique hu hv
  obtain ⟨m,e⟩ := ok.1
  exact ⟨m,e,fun u hu => ok.2 (𝟙 T) u m (hu.trans (Category.id_comp _).symm)
    (e.trans (Category.id_comp _).symm)⟩

theorem transition {I : X.IdealSheafData} {p : Y ⟶ X} (j : Z ⟶ X) [IsOpenImmersion j]
    {q : W ⟶ Z} (b : Blows I p) (a : Blows (I.comap j) q)
    (i : W ⟶ Y) (eq : i ≫ p = q ≫ j) : IsPullback i q p j := by
  let U := pullback p j
  let t := pullback.fst p j
  let s := pullback.snd p j
  have cond : t ≫ p = s ≫ j := pullback.condition
  have ht : IsEffectiveCartier ((I.comap j).comap s) := by
    rw [← Scheme.IdealSheafData.comap_comp,← cond,Scheme.IdealSheafData.comap_comp]
    exact restrict b.cartier t
  obtain ⟨u,hu,_⟩ := a.universal s (.inr ht)
  have ut : u ≫ i = t := by
    have he : IsEffectiveCartier (I.comap (t ≫ p)) := by
      rw [Scheme.IdealSheafData.comap_comp]; exact restrict b.cartier t
    exact (b.universal _ (.inr he)).unique (by rw [Category.assoc,eq,← Category.assoc,hu,← cond]) rfl
  let l := pullback.lift i q eq
  have lu : l ≫ u = 𝟙 W :=
    (a.universal q (.inr a.cartier)).unique (by
      rw [Category.assoc,hu]; exact pullback.lift_snd _ _ _) (Category.id_comp _)
  refine ⟨⟨eq⟩,⟨PullbackCone.IsLimit.mk eq
    (fun c => pullback.lift c.fst c.snd c.condition ≫ u) ?_ ?_ ?_⟩⟩
  · intro c; rw [Category.assoc,ut]; exact pullback.lift_fst _ _ _
  · intro c; rw [Category.assoc,hu]; exact pullback.lift_snd _ _ _
  · intro c m hm hn
    have e : m ≫ l = pullback.lift c.fst c.snd c.condition := by
      apply pullback.hom_ext
      · unfold l; rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,hm]
      · unfold l; rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,hn]
    rw [← e,Category.assoc,lu,Category.comp_id]

theorem assemble (I : X.IdealSheafData) (V : X.OpenCover.{0})
    [Category.{0} V.I₀] [Quiver.IsThin V.I₀] [V.LocallyDirected]
    (H : ∀ i, ∃ (Y : Scheme.{0}) (p : Y ⟶ V.X i), IsProper p ∧ Blows (I.comap (V.f i)) p) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsProper p ∧ Blows I p := by
  choose Y p prop b using H
  have base {i j : V.I₀} (e : i ⟶ j) :
      (I.comap (V.f j)).comap (V.trans e) = I.comap (V.f i) := by
    rw [← Scheme.IdealSheafData.comap_comp,V.trans_map]
  have lifts {i j : V.I₀} (e : i ⟶ j) : ∃! t : Y i ⟶ Y j, t ≫ p j = p i ≫ V.trans e := by
    apply (b j).universal
    rw [Scheme.IdealSheafData.comap_comp,base]
    exact .inr (b i).cartier
  let t {i j : V.I₀} (e : i ⟶ j) := (lifts e).choose
  have w {i j : V.I₀} (e : i ⟶ j) : t e ≫ p j = p i ≫ V.trans e := (lifts e).choose_spec.1
  let F : V.I₀ ⥤ Scheme.{0} := {
    obj := Y
    map := fun e => t e
    map_id := by
      intro i
      exact (lifts (𝟙 i)).unique (w _) (by rw [V.trans_id,Category.comp_id,Category.id_comp])
    map_comp := by
      intro i j k e d
      exact (lifts (e ≫ d)).unique (w _)
        (by rw [Category.assoc,w,← Category.assoc,w,Category.assoc,V.trans_comp]) }
  let n : F ⟶ V.functorOfLocallyDirected := {
    app := p
    naturality := fun _ _ e => w e }
  have sq : NatTrans.Equifibered n := by
    intro i j e
    have op : IsOpenImmersion (V.trans e) := V.property_trans e
    exact transition (V.trans e) (b j) (by rw [base]; exact b i) _ (w e)
  let d : V.RelativeGluingData := ⟨F,n,sq⟩
  have pb (i : V.I₀) : IsPullback (d.cover.f i) (p i) d.toBase (V.f i) :=
    (d.isPullback_natTrans_ι_toBase i).flip
  refine ⟨d.glued,d.toBase,?_,glueBlows I d.toBase V d.cover (Equiv.refl _) p pb b⟩
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) V
  intro i
  change IsProper (pullback.snd d.toBase (V.f i))
  rw [← (pb i).isoPullback_inv_snd]
  have pr : IsProper (p i) := prop i
  exact @IsProper.instCompScheme _ _ _ (pb i).isoPullback.inv (p i) (by infer_instance) pr

abbrev Ind (X : Scheme.{0}) := {U : X.Opens // IsAffineOpen U ∧ Nonempty U}

def atlas (X : Scheme.{0}) : X.OpenCover.{0} :=
  Scheme.Cover.mkOfCovers (Ind X) (fun U => Spec Γ(X,U.val)) (fun U => U.property.1.fromSpec)
    (by
      intro x
      obtain ⟨U,hU,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show x ∈ (⊤ : X.Opens) from trivial)
      have a : IsAffineOpen U := hU
      refine ⟨⟨U,a,⟨x,hx⟩⟩,?_⟩
      exact (show x ∈ Set.range a.fromSpec from by rw [a.range_fromSpec]; exact hx))

instance ordered (X : Scheme.{0}) : Preorder (atlas X).I₀ :=
  inferInstanceAs (Preorder (Ind X))

theorem atlasRange (i : (atlas X).I₀) :
    ((atlas X).f i).opensRange = (show Ind X from i).val :=
  (show Ind X from i).property.1.opensRange_fromSpec

instance directed (X : Scheme.{0}) : (atlas X).LocallyDirected := by
  apply Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
  · intro i j
    rw [atlasRange,atlasRange]
    rfl
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨W,a,hx,le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨W,⟨(show Ind X from ⟨W,a,⟨x,hx⟩⟩),atlasRange _⟩,hx,le⟩

theorem transport (I : X.IdealSheafData) (e : Y ≅ X) (p : Z ⟶ Y) (b : Blows (I.comap e.hom) p) :
    Blows I (p ≫ e.hom) := by
  constructor
  · rw [Scheme.IdealSheafData.comap_comp]; exact b.cartier
  intro T g h
  have ht : test ((I.comap e.hom).comap (g ≫ e.inv)) := by
    rw [← Scheme.IdealSheafData.comap_comp,Category.assoc,e.inv_hom_id,Category.comp_id]
    exact h
  obtain ⟨m,hm,u⟩ := b.universal _ ht
  refine ⟨m,?_,?_⟩
  · dsimp only
    rw [← Category.assoc,hm,Category.assoc,e.inv_hom_id,Category.comp_id]
  intro n hn
  apply u
  apply (cancel_mono e.hom).mp
  rw [Category.assoc,hn,Category.assoc,e.inv_hom_id,Category.comp_id]

theorem affine {R : CommRingCat.{0}} [IsNoetherianRing R] (r : R →+* Kxy)
    (inj : Function.Injective r) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec R), IsProper p ∧ Blows I p := by
  let e := RingEquiv.ofBijective r.rangeRestrict
    ⟨fun _ _ eq => inj (congrArg Subtype.val eq), r.rangeRestrict_surjective⟩
  let i : sp r.range ≅ Spec R := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have noeth : IsNoetherianRing r.range := isNoetherianRing_of_ringEquiv R e
  let p := Rees.projection (Cartier.source (I.comap i.hom))
  have hp : IsProper p := Rees.proper _
  exact ⟨_,p ≫ i.hom,IsProper.instCompScheme p i.hom,transport _ _ _ (Cartier.blows _)⟩

theorem construct [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    (r : X.functionField →+* Kxy) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsProper p ∧ Blows I p := by
  apply assemble I (atlas X)
  intro i
  let U : Ind X := i
  have ne : Nonempty U.val := U.property.2
  have noeth : IsNoetherianRing Γ(X,U.val) :=
    IsLocallyNoetherian.component_noetherian ⟨U.val,U.property.1⟩
  let t := (X.germToFunctionField U.val).hom
  exact affine (R := Γ(X,U.val)) (r.comp t) (r.injective.comp (X.germToFunctionField_injective U.val)) _

theorem field [AlgebraicGeometry.IsIntegral X] {R : Type} [CommRing R] (j : sp R ⟶ X)
    [IsOpenImmersion j] (r : R →+* Kxy) (inj : Function.Injective r) :
    Nonempty (X.functionField →+* Kxy) := by
  let U := j ''ᵁ ⊤
  let e := (j.appIso ⊤).commRingCatIsoToRingEquiv.trans (Cartier.ringIso R)
  let f : Γ(X,U) →+* Kxy := r.comp e.toRingHom
  have hi : Function.Injective f := inj.comp e.injective
  have hh : IsAffineOpen U := (isAffineOpen_top _).image_of_isOpenImmersion j
  have nt : Nontrivial R := ⟨0,1,fun e => zero_ne_one (by simpa using congrArg r e : (0 : Kxy) = 1)⟩
  have ne : Nonempty U := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
    exact ⟨⟨j x,x,trivial,rfl⟩⟩
  have frac := functionField_isFractionRing_of_isAffineOpen X U hh
  exact ⟨IsFractionRing.lift hi⟩

theorem injectPlane {B : ℕ} (hb : B ≠ 0) : Function.Injective (genericPlane hb) := by
  have hi : Function.Injective Seat57.toQ := MvPolynomial.map_injective _ Int.cast_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨⟨a,d⟩,e⟩ := IsLocalization.surj (Submonoid.powers (B : Seat57.ZPlane)) z
  have h := congrArg (genericPlane hb) e
  rw [map_mul,hz,zero_mul,genericPlane,IsLocalization.Away.lift_eq] at h
  have ha : a = 0 := hi (h.symm.trans (map_zero _).symm)
  change z * algebraMap Seat57.ZPlane (OpenPlane B) d.val = algebraMap _ _ a at e
  rw [ha,map_zero] at e
  exact (IsLocalization.map_units (OpenPlane B) d).mul_left_eq_zero.mp e

attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral
  IntegralPlane.project IntegralPlane.op Base.openPlane
variable {f : BinaryPolynomial} {x : State f}

theorem integralBlow (a : Centre x) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ x.G.Y), IsProper p ∧
      Blows (vanishing {x.G.j a.pt}) p ∧
      ∃ v : sp (OpenPlane x.G.B) ⟶ Y, IsOpenImmersion v ∧ IsPullback (𝟙 _) v x.G.u p := by
  have integ := x.total
  have noeth := LocallyOfFiniteType.isLocallyNoetherian x.G.p
  obtain ⟨r⟩ := field x.G.u (inc.comp (genericPlane x.G.pos))
    ((IsFractionRing.injective _ _).comp (injectPlane _))
  obtain ⟨Y,p,h,b⟩ := construct r (vanishing {x.G.j a.pt})
  exact ⟨Y,p,h,b,keepPlane x.G a.pt (x.infinity a.pt a.mem) b⟩

theorem rationalBlow (a : Centre x) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ x.G.X), IsProper p ∧ Blows (vanishing {a.pt}) p ∧
      ∃ v : sp BinaryPolynomial ⟶ Y, IsOpenImmersion v ∧ IsPullback (𝟙 _) v x.G.base.ι p := by
  have noeth := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  let j : sp BinaryPolynomial ⟶ x.G.X := x.G.base.ι
  have hj : IsOpenImmersion j := x.G.base.openPlane
  obtain ⟨r⟩ := field j inc (IsFractionRing.injective _ _)
  obtain ⟨Y,p,h,b⟩ := construct r (vanishing {a.pt})
  have unit : (vanishing {a.pt}).comap j = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply bot_unique
    intro z hz
    have m : j z ∈ ((vanishing {a.pt}).support : Set x.G.X) := hz
    rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal] at m
    change j z ∈ closure ({a.pt} : Set x.G.X) at m
    rw [
      (x.closed a.pt a.mem).closure_eq] at m
    exact (x.infinity a.pt a.mem ⟨z,m⟩).elim
  exact ⟨Y,p,h,b,unchangedOpen b _ unit⟩

end Global
end Origin62
