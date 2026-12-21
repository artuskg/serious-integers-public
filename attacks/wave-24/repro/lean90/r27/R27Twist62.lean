import R27Boundary62
noncomputable section
namespace Origin62
namespace Twist
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta HomogeneousLocalization
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1800000

abbrev S := plane ℚ
local instance myprime (x : S) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
abbrev A (x : S) := Localization.AtPrime x.asHomogeneousIdeal.toIdeal
abbrev poly (x : S) := algebraMap (Tri ℚ) (A x)

def inc (x : S) : O x →+* A x where
  toFun a := HomogeneousLocalization.val (Proj.stalkIso' (gr ℚ) x a)
  map_one' := by erw [map_one,val_one]
  map_zero' := by erw [map_zero,val_zero]
  map_mul' := by intro a b; erw [map_mul,val_mul]
  map_add' := by intro a b; erw [map_add,val_add]

theorem inj (x : S) : Function.Injective (inc x) :=
  (HomogeneousLocalization.val_injective _).comp (Proj.stalkIso' (gr ℚ) x).injective

def value (U : S.Opens) (x : S) (h : x ∈ U) : Γ(S,U) →+* A x :=
  (inc x).comp (S.presheaf.germ U x h).hom

abbrev res {U V : S.Opens} (e : U ≤ V) := (S.presheaf.map (homOfLE e).op).hom

theorem value_res {U V : S.Opens} (e : U ≤ V) (x : S) (h : x ∈ U) (a : Γ(S,V)) :
    value U x h (res e a) = value V x (e h) a := by
  exact congrArg (inc x) (S.presheaf.germ_res_apply (homOfLE e) x h a)

theorem unit (F : Frame ℚ) (x : S) (h : x ∈ F.U) : IsUnit (poly x F.H) :=
  IsLocalization.map_units _ (⟨F.H, (Proj.mem_basicOpen _ _ _).mp h⟩ :
    x.asHomogeneousIdeal.toIdeal.primeCompl)

def ratio (F : Frame ℚ) {n : ℕ} {p : Tri ℚ} (hp : p.IsHomogeneous n) : Γ(S,F.U) :=
  (Proj.awayToSection (gr ℚ) F.H).hom (F.frac hp)

theorem ratio_val (F : Frame ℚ) {n : ℕ} {p : Tri ℚ} (hp : p.IsHomogeneous n)
    (x : S) (hx : x ∈ F.U) : value F.U x hx (ratio F hp) * poly x F.H ^ n = poly x p := by
  let le : Submonoid.powers F.H ≤ Submonoid.comap (RingHom.id (Tri ℚ)) x.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr ((Proj.mem_basicOpen _ _ _).mp hx)
  let ρ : Localization.Away F.H →+* A x :=
    IsLocalization.map _ (RingHom.id (Tri ℚ)) le
  have e : value F.U x hx (ratio F hp) = ρ (F.incl (F.frac hp)) := by
    change HomogeneousLocalization.val (Proj.stalkIso' (gr ℚ) x _) = _
    erw [Proj.stalkIso'_germ]
    exact AlgebraicGeometry.ProjectiveSpectrum.Proj.awayToSection_apply _ _ (F.frac hp) ⟨x,hx⟩
  rw [e]
  have h := congrArg ρ (F.clearFrac hp)
  have a (r : Tri ℚ) : ρ (algebraMap (Tri ℚ) _ r) = poly x r := IsLocalization.map_eq le _
  rw [map_mul,map_pow,a,a] at h
  exact h

theorem ext {U : S.Opens} {s t : Γ(S,U)}
    (h : ∀ x (hx : x ∈ U), value U x hx s = value U x hx t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext (F := S.presheaf) S.sheaf.property (U := Opposite.op U)
  intro x hx
  obtain ⟨V,hV,i,j,e⟩ := S.presheaf.germ_eq x hx hx s t (inj x (h x hx))
  exact ⟨V,i.le,hV,by rwa [Subsingleton.elim j i] at e⟩

abbrev Family (U : S.Opens) := ∀ x : ↥U, A x.val

local instance action (U : S.Opens) : Module Γ(S,U) (Family U) :=
  Module.compHom (Family U) (RingHom.pi (fun x : ↥U => value U x.val x.property))

def pieces (n : ℕ) (U : S.Opens) : Submodule Γ(S,U) (Family U) where
  carrier := {t | ∀ F : Frame ℚ, ∃ a : Γ(S,U ⊓ F.U), ∀ x (hx : x ∈ U) (hy : x ∈ F.U),
    t ⟨x,hx⟩ = value (U ⊓ F.U) x ⟨hx,hy⟩ a * poly x F.H ^ n}
  zero_mem' := by
    intro F
    refine ⟨0,fun x hx hy => ?_⟩
    rw [map_zero,zero_mul]; rfl
  add_mem' := by
    intro t u ht hu F
    obtain ⟨a,ha⟩ := ht F
    obtain ⟨b,hb⟩ := hu F
    refine ⟨a+b,fun x hx hy => ?_⟩
    rw [map_add,add_mul,← ha x hx hy,← hb x hx hy]; rfl
  smul_mem' := by
    intro r t ht F
    obtain ⟨a,ha⟩ := ht F
    refine ⟨res inf_le_left r * a,fun x hx hy => ?_⟩
    erw [map_mul,value_res,mul_assoc,← ha x hx hy]; rfl

abbrev M (n : ℕ) (U : S.Opens) := ↥(pieces n U)

def restrict {n : ℕ} {U V : S.Opens} (e : U ≤ V) (t : M n V) : M n U := by
  refine ⟨fun x => t.val ⟨x.val,e x.property⟩,?_⟩
  intro F
  obtain ⟨a,ha⟩ := t.property F
  refine ⟨res (inf_le_inf e le_rfl) a,fun x hx hy => ?_⟩
  erw [value_res]
  exact ha x (e hx) hy

def pre (n : ℕ) : PresheafOfModules.{0} (S.presheaf ⋙ forget₂ _ RingCat) where
  obj U := ModuleCat.of Γ(S,U.unop) (M n U.unop)
  map {U V} i :=
    letI := Module.compHom (M n V.unop) (res i.unop.le)
    ModuleCat.ofHom (X := M n U.unop) (Y := M n V.unop) {
    toFun := restrict i.unop.le
    map_add' := by intros; rfl
    map_smul' := by
      intro a t
      apply Subtype.ext
      funext x
      change value U.unop x.val _ a * _ = value V.unop x.val x.property (res i.unop.le a) * _
      exact congrArg (fun a => a * t.val ⟨x.val,i.unop.le x.property⟩)
        (value_res i.unop.le x.val x.property a).symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

open TopologicalSpace.Opens

theorem glue {n : ℕ} {ι : Type} (U : ι → S.Opens) (s : ∀ i, M n (U i))
    (hs : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), (s i).val ⟨x,hi⟩ = (s j).val ⟨x,hj⟩) :
    ∃! t : M n (iSup U), ∀ i, restrict (le_iSup U i) t = s i := by
  choose pick hp using (fun y : ↥(iSup U) => mem_iSup.mp y.property)
  let t : Family (iSup U) := fun y => (s (pick y)).val ⟨y.val,hp y⟩
  have agree (i : ι) (x : S) (hi : x ∈ U i) : t ⟨x,le_iSup U i hi⟩ = (s i).val ⟨x,hi⟩ :=
    hs _ _ _ _ _
  have ok : t ∈ pieces n (iSup U) := by
    intro F
    choose a ha using (fun i => (s i).property F)
    let V := fun i => U i ⊓ F.U
    have good : S.presheaf.IsCompatible V a := by
      intro i j
      change res (inf_le_left : V i ⊓ V j ≤ V i) (a i) = res inf_le_right (a j)
      apply ext
      intro x hx
      refine (value_res (inf_le_left : V i ⊓ V j ≤ V i) x hx (a i)).trans
        (Eq.trans ?_ (value_res (inf_le_right : V i ⊓ V j ≤ V j) x hx (a j)).symm)
      apply ((unit F x hx.1.2).pow n).mul_left_inj.mp
      exact (ha i x hx.1.1 hx.1.2).symm.trans
        ((hs i j x hx.1.1 hx.2.1).trans (ha j x hx.2.1 hx.2.2))
    have aux (W : S.Opens) (e : ∀ i, V i ≤ W) (eq : iSup V = W) :
        ∃ r : Γ(S,W), ∀ i, res (e i) r = a i := by
      subst W
      exact (S.sheaf.existsUnique_gluing V a good).exists
    obtain ⟨r,hr⟩ := aux (iSup U ⊓ F.U) (fun i => inf_le_inf (le_iSup U i) le_rfl)
      (iSup_inf_eq U F.U).symm
    refine ⟨r,fun x hx hy => ?_⟩
    obtain ⟨i,hi⟩ := mem_iSup.mp hx
    have eq := ha i x hi hy
    erw [← hr i,value_res] at eq
    exact (agree i x hi).trans eq
  refine ⟨⟨t,ok⟩,fun i => Subtype.ext (funext fun y => agree i y.val y.property),?_⟩
  intro u hu
  apply Subtype.ext
  funext y
  exact congrArg (fun z : M n (U (pick y)) => z.val ⟨y.val,hp y⟩) (hu (pick y))

def L (n : ℕ) : S.Modules := by
  refine ⟨pre n,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := S.toTopCat)
    (pre n).presheaf).mpr
  intro ι U s hs
  apply glue (n := n) U s
  intro i j x hi hj
  exact congrArg (fun z : M n (U i ⊓ U j) => z.val ⟨x,hi,hj⟩) (hs i j)

def times (n : ℕ) (F : Frame ℚ) (U : S.Opens) : Γ(S,U) →ₗ[Γ(S,U)] M n U where
  toFun a := ⟨fun y => value U y.val y.property a * poly y.val F.H ^ n,by
    intro G
    have d : (F.H ^ n).IsHomogeneous n := by simpa using F.lin.pow n
    refine ⟨res inf_le_left a * res inf_le_right (ratio G d),fun x hx hy => ?_⟩
    dsimp only
    erw [map_mul,mul_assoc]
    have ea := value_res (inf_le_left : U ⊓ G.U ≤ U) x ⟨hx,hy⟩ a
    have eb := value_res (inf_le_right : U ⊓ G.U ≤ G.U) x ⟨hx,hy⟩ (ratio G d)
    rw [ea,eb,ratio_val G d,map_pow]⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    change value U _ _ (a+b) * _ = _ + _
    rw [map_add,add_mul]
  map_smul' a b := by
    apply Subtype.ext
    funext y
    change value U _ _ (a*b) * _ = value U _ _ a * _
    rw [map_mul,mul_assoc]

theorem bij (n : ℕ) (F : Frame ℚ) {U : S.Opens} (h : U ≤ F.U) : Function.Bijective (times n F U) := by
  constructor
  · intro a b he
    apply ext
    intro x hx
    apply ((unit F x (h hx)).pow n).mul_left_inj.mp
    exact congrArg (fun z : M n U => z.val ⟨x,hx⟩) he
  intro t
  obtain ⟨a,ha⟩ := t.property F
  let e : U ≤ U ⊓ F.U := le_inf le_rfl h
  refine ⟨res e a,Subtype.ext (funext fun y => ?_)⟩
  exact (congrArg (fun z => z * poly y.val F.H ^ n) (value_res e y.val y.property a)).trans
    (ha y.val y.property (h y.property)).symm

theorem natural (n : ℕ) (F : Frame ℚ) {U V : S.Opens} (e : U ≤ V) (a : Γ(S,V)) :
    times n F U (res e a) = restrict e (times n F V a) := by
  apply Subtype.ext
  funext y
  exact congrArg (fun z => z * poly y.val F.H ^ n) (value_res e y.val y.property a)

def trivialize (n : ℕ) (F : Frame ℚ) :
    SheafOfModules.unit _ ≅ SheafOfModules.over (L n) F.U := by
  apply (SheafOfModules.forget _).preimageIso
  refine PresheafOfModules.isoMk (fun U =>
    (LinearEquiv.ofBijective _ (bij n F U.unop.hom.le)).toModuleIso) ?_
  intro U V i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact natural n F i.unop.left.le a

theorem lineBundle (n : ℕ) : IsLine (L n) := by
  intro x
  obtain ⟨i,y,rfl⟩ := (coordCover ℚ).exists_eq x
  let F : Frame ℚ := std i
  refine ⟨F.U,?_,⟨(trivialize n F).symm⟩⟩
  rw [show F.U = F.embed.opensRange from F.range.symm]
  exact Scheme.Hom.mem_opensRange.mpr ⟨y,rfl⟩

def global {n : ℕ} {p : Tri ℚ} (hp : p.IsHomogeneous n) : M n ⊤ := by
  refine ⟨fun y => poly y.val p,?_⟩
  intro F
  refine ⟨res inf_le_right (ratio F hp),fun x hx hy => ?_⟩
  erw [value_res]
  exact (ratio_val F hp x hy).symm

theorem eval_global {n : ℕ} {p : Tri ℚ} (hp : p.IsHomogeneous n) (F : Frame ℚ) :
    restrict (le_top : F.U ≤ ⊤) (global hp) = times n F F.U (ratio F hp) := by
  apply Subtype.ext
  funext y
  exact (ratio_val F hp y.val y.property).symm

abbrev atPt {n : ℕ} {U : S.Opens} (x : S) (hx : x ∈ U) (t : M n U) : stalk (L n) x :=
  germ (L n) (U := U) t x hx

theorem at_res {n : ℕ} {U V : S.Opens} (e : U ≤ V) (x : S) (hx : x ∈ U) (t : M n V) :
    atPt x hx (restrict e t) = atPt x (e hx) t :=
  (L n).presheaf.germ_res_apply (homOfLE e) x hx t

def toStalk (n : ℕ) (F : Frame ℚ) (x : S) : O x →ₗ[O x] stalk (L n) x :=
  LinearMap.toSpanSingleton _ _ (atPt x (U := ⊤) trivial (times n F ⊤ 1))

theorem at_times (n : ℕ) (F : Frame ℚ) {U : S.Opens} (x : S) (hx : x ∈ U) (a : Γ(S,U)) :
    atPt x hx (times n F U a) = toStalk n F x ((S.presheaf.germ U x hx).hom a) := by
  have h : times n F U a = a • restrict le_top (times n F ⊤ 1) := by
    rw [← natural,map_one,← map_smul,smul_eq_mul,mul_one]
  rw [h]
  have s : ∀ t : M n U, atPt x hx (a • t) =
      (S.presheaf.germ U x hx).hom a • atPt x hx t :=
    fun t => (pre n).germ_smul (R := S.presheaf) x U hx a t
  rw [s,at_res]
  rfl

theorem stalkBij (n : ℕ) (F : Frame ℚ) (x : S) (hx : x ∈ F.U) :
    Function.Bijective (toStalk n F x) := by
  constructor
  · intro a b eq
    obtain ⟨U,hu,r,rfl⟩ := S.presheaf.exists_germ_eq (x := x) a
    obtain ⟨V,hv,s,rfl⟩ := S.presheaf.exists_germ_eq (x := x) b
    have e : atPt x hu (times n F U r) = atPt x hv (times n F V s) :=
      (at_times _ _ _ _ _).trans (eq.trans (at_times _ _ _ _ _).symm)
    obtain ⟨W,hw,i,j,h⟩ := (L n).presheaf.germ_eq x hu hv (times n F U r) (times n F V s) e
    apply inj x
    apply ((unit F x hx).pow n).mul_left_inj.mp
    exact congrArg (fun z : M n W => z.val ⟨x,hw⟩) h
  intro t
  obtain ⟨U,hu,r,rfl⟩ := (L n).presheaf.exists_germ_eq (x := x) t
  let e := (inf_le_left : U ⊓ F.U ≤ U)
  have h : x ∈ U ⊓ F.U := ⟨hu,hx⟩
  obtain ⟨a,ha⟩ := (bij n F (inf_le_right : U ⊓ F.U ≤ F.U)).surjective (restrict e r)
  refine ⟨(S.presheaf.germ _ x h).hom a,?_⟩
  exact (at_times n F x h a).symm.trans ((congrArg (atPt (n := n) x h) ha).trans (at_res e x h r))

def readAt (n : ℕ) (F : Frame ℚ) (x : S) (hx : x ∈ F.U) : stalk (L n) x ≃ₗ[O x] O x :=
  (LinearEquiv.ofBijective _ (stalkBij n F x hx)).symm

theorem read_global (F : Frame ℚ) (x : S) (hx : x ∈ F.U)
    {n : ℕ} {p : Tri ℚ} (hp : p.IsHomogeneous n) :
    readAt n F x hx (atPt (U := ⊤) x trivial (global hp)) =
      (S.presheaf.germ F.U x hx).hom (ratio F hp) := by
  apply (readAt n F x hx).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (at_res le_top x hx (global hp)).symm.trans
    ((congrArg (atPt x hx) (eval_global hp F)).trans (at_times _ _ _ _ _))
end Twist
end Origin62
