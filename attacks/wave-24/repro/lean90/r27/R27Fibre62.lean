import R27Global62
noncomputable section
namespace Origin62
namespace Fibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta Seat58 Seat59 Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues NumberField
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
variable {X Y Z W : Scheme.{0}}

def clears {R S : CommRingCat.{0}} (f : R ⟶ S) : Prop :=
  ∀ b : S, ∃ n : ℕ, IsUnit (n : S) ∧ ∃ a : R, f.hom a = n*b

def fractions {R S : CommRingCat.{0}} (f : R ⟶ S) : Subring S where
  carrier := {b | ∃ n : ℕ, IsUnit (n : S) ∧ ∃ a : R, f.hom a = n*b}
  zero_mem' := ⟨1,by simp,0,by simp⟩
  one_mem' := ⟨1,by simp,1,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn,a,ha⟩ ⟨m,hm,b,hb⟩
    refine ⟨n*m,by rw [Nat.cast_mul]; exact hn.mul hm,m*a+n*b,?_⟩
    rw [map_add,map_mul,map_mul,map_natCast,map_natCast,ha,hb,Nat.cast_mul]
    ring
  mul_mem' := by
    rintro x y ⟨n,hn,a,ha⟩ ⟨m,hm,b,hb⟩
    refine ⟨n*m,by rw [Nat.cast_mul]; exact hn.mul hm,a*b,?_⟩
    rw [map_mul,ha,hb,Nat.cast_mul]
    ring
  neg_mem' := by
    rintro x ⟨n,hn,a,ha⟩
    exact ⟨n,hn,-a,by rw [map_neg,ha,mul_neg]⟩

theorem pushout {A R S B : CommRingCat.{0}} {u : A ⟶ R} {v : A ⟶ B} {f : R ⟶ S} {g : B ⟶ S}
    (h : IsPushout u v f g) (e : B ≃+* ℚ) : clears f := by
  let D := fractions f
  have hf (a : R) : f.hom a ∈ D := ⟨1,by simp,a,by simp⟩
  have hg (b : B) : g.hom b ∈ D := by
    let q := e b
    let l := g.hom.comp e.symm.toRingHom
    have unit := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr q.den_ne_zero : (q.den : ℚ) ≠ 0)).map l
    rw [map_natCast] at unit
    refine ⟨q.den,unit,q.num,?_⟩
    have t := congrArg l (Rat.den_mul_eq_num q)
    rw [map_mul,map_natCast,map_intCast] at t
    rw [map_intCast,← t,show l q = g.hom b from congrArg g.hom (e.symm_apply_apply b)]
  let F : R ⟶ CommRingCat.of D := CommRingCat.ofHom (f.hom.codRestrict D hf)
  let G : B ⟶ CommRingCat.of D := CommRingCat.ofHom (g.hom.codRestrict D hg)
  let i : CommRingCat.of D ⟶ S := CommRingCat.ofHom D.subtype
  have eq : u ≫ F = v ≫ G := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => Subtype.ext (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) a)
  have hi : h.desc F G eq ≫ i = 𝟙 S := by
    apply h.hom_ext
    · rw [← Category.assoc,h.inl_desc,Category.comp_id]; rfl
    · rw [← Category.assoc,h.inr_desc,Category.comp_id]; rfl
  intro b
  have hb : ((h.desc F G eq).hom b : D).val = b :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hi) b
  exact hb ▸ ((h.desc F G eq).hom b : D).property

theorem restriction (j : X ⟶ Y) (U : Y.Opens) :
    (j ∣_ U).appTop ≫ (j ⁻¹ᵁ U).topIso.hom = U.topIso.hom ≫ j.app U := by
  rw [morphismRestrict_appTop,j.app_eq U.ι_image_top,Scheme.Opens.topIso_hom,Scheme.Opens.topIso_hom]
  simp only [Category.assoc,← Functor.map_comp]
  erw [Category.assoc,Category.assoc,← Functor.map_comp]
  have k {A : X.Opensᵒᵖ} (t : A ⟶ A) : X.presheaf.map t = 𝟙 _ := by
    rw [Subsingleton.elim t (𝟙 A),X.presheaf.map_id]
  erw [k,Category.comp_id]
  rfl

theorem onAffine (G : IntegralPlane) (U : G.Y.Opens) (hu : IsAffineOpen U) :
    clears (G.j.app U) := by
  have sq := (isPullback_morphismRestrict G.j U).paste_vert G.generic
  have aff : IsAffine U.toScheme := hu
  have h := pushout (isPushout_appTop_of_isPullback sq) (Cartier.ringIso ℚ)
  intro b
  obtain ⟨n,unit,a,e⟩ := h ((G.j ⁻¹ᵁ U).topIso.inv.hom b)
  let t := (G.j ⁻¹ᵁ U).topIso.commRingCatIsoToRingEquiv
  refine ⟨n,by simpa using unit.map t, U.topIso.hom.hom a,?_⟩
  have eq := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (restriction G.j U)) a
  have he : t ((G.j ∣_ U).appTop.hom a) = (G.j.app U).hom (U.topIso.hom.hom a) := eq
  rw [← he,e,map_mul,map_natCast]
  exact congrArg ((n : Γ(G.X,G.j ⁻¹ᵁ U)) * ·) (t.apply_symm_apply b)

theorem affineGeneric (G : IntegralPlane) : IsAffineHom G.j :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) G.generic.flip (by infer_instance)

theorem flatGeneric (G : IntegralPlane) : Flat G.j := by
  apply MorphismProperty.of_isPullback (P := @Flat) G.generic.flip
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (𝓞 ℚ)⁰)

theorem recover (G : IntegralPlane) (J : G.X.IdealSheafData) : (J.map G.j).comap G.j = J := by
  have aff := affineGeneric G
  refine le_antisymm (J.comap_map_le _) ?_
  let U (V : G.Y.affineOpens) : G.X.affineOpens :=
    ⟨G.j ⁻¹ᵁ V.val,IsAffineHom.isAffine_preimage _ V.property⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U
  · unfold U
    simp only [← Scheme.Hom.preimage_iSup,iSup_affineOpens_eq_top,Scheme.Hom.preimage_top]
  intro V b hb
  let K := (J.map G.j).comap G.j
  have le : (J.map G.j).ideal V ≤ (K.map G.j).ideal V :=
    (J.map G.j).le_map_comap G.j V
  rw [J.ideal_map_of_isAffineHom,K.ideal_map_of_isAffineHom] at le
  obtain ⟨n,hn,a,e⟩ := onAffine G V.val V.property b
  have ha : (G.j.app V.val).hom a ∈ J.ideal (U V) := by
    rw [e]
    exact (J.ideal (U V)).mul_mem_left _ hb
  have hk : (G.j.app V.val).hom a ∈ K.ideal (U V) := le ha
  rw [e] at hk
  have hh := (K.ideal (U V)).mul_mem_left (↑(hn.unit⁻¹) : Γ(G.X,G.j ⁻¹ᵁ V.val)) hk
  rw [← mul_assoc,IsUnit.val_inv_mul,one_mul] at hh
  exact hh

theorem closurePoint (G : IntegralPlane) (z : G.X) (hz : IsClosed ({z} : Set G.X)) :
    (vanishing {G.j z}).comap G.j = vanishing {z} := by
  have h : (vanishing {z}).map G.j = vanishing {G.j z} := by
    rw [vanishing,Scheme.IdealSheafData.map_vanishingIdeal,TopologicalSpace.Closeds.coe_closure,
      hz.closure_eq,Set.image_singleton]
    rfl
  rw [← h,recover]

theorem cartierTop [IsAffine X] (I : X.IdealSheafData) :
    Global.frame I ⟨⊤,isAffineOpen_top _⟩ ↔
    ∃ a : Γ(X,⊤), a ∈ (Γ(X,⊤))⁰ ∧ Cartier.topIdeal I = Ideal.span {a} := by
  unfold Cartier.topIdeal
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply]
  rfl

theorem topFrame (I : X.IdealSheafData) (U : X.Opens) (h : IsAffineOpen U) :
    Global.frame (I.comap U.ι) ⟨⊤,@isAffineOpen_top U.toScheme h⟩ ↔ Global.frame I ⟨U,h⟩ := by
  have e : Global.image U.ι ⟨⊤,@isAffineOpen_top U.toScheme h⟩ = ⟨U,h⟩ := Subtype.ext U.ι_image_top
  rw [Global.imageFrame,e]

theorem flatTop [IsAffine X] [IsAffine Y] (j : X ⟶ Y) [Flat j] (I : Y.IdealSheafData)
    (h : Global.frame I ⟨⊤,isAffineOpen_top _⟩) :
    Global.frame (I.comap j) ⟨⊤,isAffineOpen_top _⟩ := by
  rw [cartierTop] at h ⊢
  obtain ⟨r,hr,e⟩ := h
  have hv : IsAffineOpen (j ⁻¹ᵁ ⊤) := by rw [Scheme.Hom.preimage_top]; exact isAffineOpen_top _
  have hf := Flat.flat_appLE j (isAffineOpen_top _) hv le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hf
  have hft : j.appTop.hom.Flat := by
    unfold Scheme.Hom.appTop
    exact hf
  refine ⟨_,Cartier.flatRegular j.appTop.hom hft hr,?_⟩
  rw [Cartier.comapTop,e,Ideal.map_span,Set.image_singleton]

theorem flatPull (j : X ⟶ Y) [Flat j] [IsAffineHom j] (I : Y.IdealSheafData)
    (h : IsEffectiveCartier I) : IsEffectiveCartier (I.comap j) := by
  intro x
  obtain ⟨U,hx,frame⟩ := h (j x)
  have hu : IsAffineOpen U.val := U.property
  have hv := hu.preimage j
  have h1 : IsAffine U.val.toScheme := hu
  have h2 : IsAffine (j ⁻¹ᵁ U.val).toScheme := hv
  have sq := isPullback_morphismRestrict j U.val
  have hf : Flat (j ∣_ U.val) := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  refine ⟨⟨j ⁻¹ᵁ U.val,hv⟩,hx,(topFrame _ _ _).mp ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp,← sq.w,Scheme.IdealSheafData.comap_comp]
  exact flatTop _ _ ((topFrame _ _ hu).mpr frame)

theorem baseChange {I : X.IdealSheafData} {p : Y ⟶ X} (b : Blows I p)
    (j : Z ⟶ X) [Flat j] [IsAffineHom j] {i : W ⟶ Y} {g : W ⟶ Z}
    (sq : IsPullback i g p j) : Blows (I.comap j) g := by
  constructor
  · have hi : Flat i := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    have ha : IsAffineHom i := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
    rw [← Scheme.IdealSheafData.comap_comp,← sq.w,Scheme.IdealSheafData.comap_comp]
    exact flatPull i _ b.cartier
  intro S t ht
  have h : Global.test (I.comap (t ≫ j)) := by rw [Scheme.IdealSheafData.comap_comp]; exact ht
  obtain ⟨m,e,u⟩ := b.universal _ h
  refine ⟨sq.lift m t e, sq.lift_snd _ _ _,?_⟩
  intro n hn
  apply sq.hom_ext
  · rw [sq.lift_fst]
    exact u _ (by dsimp only; rw [Category.assoc,sq.w,← Category.assoc,hn])
  rw [sq.lift_snd,hn]

variable {f : BinaryPolynomial} {x : State f}

theorem simultaneous (a : Centre x) :
    ∃ (Y X : Scheme.{0}) (p : Y ⟶ x.G.Y) (g : X ⟶ x.G.X) (j : X ⟶ Y),
      IsProper p ∧ Blows (vanishing {x.G.j a.pt}) p ∧
      IsProper g ∧ Blows (vanishing {a.pt}) g ∧ IsPullback j g p x.G.j ∧
      (∃ v : sp (OpenPlane x.G.B) ⟶ Y, IsOpenImmersion v ∧ IsPullback (𝟙 _) v x.G.u p) ∧
      ∃ w : sp BinaryPolynomial ⟶ X, IsOpenImmersion w ∧ IsPullback (𝟙 _) w x.G.base.ι g := by
  obtain ⟨Y,p,hp,b,plane⟩ := Global.integralBlow a
  have fj := flatGeneric x.G
  have aj := affineGeneric x.G
  let sq := IsPullback.of_hasPullback p x.G.j
  have h := baseChange b x.G.j sq
  rw [closurePoint _ _ (x.closed a.pt a.mem)] at h
  refine ⟨Y,_,p,_,_,hp,b,?_,h,sq,plane,?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsProper) sq hp
  let j : sp BinaryPolynomial ⟶ x.G.X := x.G.base.ι
  have hj : IsOpenImmersion j := x.G.base.openPlane
  apply unchangedOpen h j
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  apply bot_unique
  intro z hz
  have m : j z ∈ ((vanishing {a.pt}).support : Set x.G.X) := hz
  rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure,
    (x.closed a.pt a.mem).closure_eq] at m
  exact (x.infinity a.pt a.mem ⟨z,m⟩).elim

end Fibre
end Origin62
