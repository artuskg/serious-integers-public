import R27Terminal63Critical

/-!
An integral gluing calculus. Frame coordinates take values in the stalks,
with one arbitrary reference at each point. Only the changes must be regular
sections. The construction of sections adapts DivLine's pointwise gluing.
-/
noncomputable section
namespace EndCharts64
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Terminal63
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {S T : Scheme.{0}}

abbrev atO (U : S.Opens) (x : S) (h : x ∈ U) := (S.presheaf.germ U x h).hom
abbrev res {U V : S.Opens} (e : U ≤ V) := (S.presheaf.map (homOfLE e).op).hom

theorem at_res {U V : S.Opens} (e : U ≤ V) (x : S) (h : x ∈ U) (a : Γ(S,V)) :
    atO U x h (res e a) = atO V x (e h) a :=
  S.presheaf.germ_res_apply (homOfLE e) x h a

theorem sections_ext {U : S.Opens} {s t : Γ(S,U)}
    (h : ∀ x (hx : x ∈ U), atO U x hx s = atO U x hx t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext (F := S.presheaf) S.sheaf.property (U := Opposite.op U)
  intro x hx
  obtain ⟨V,hV,i,j,e⟩ := S.presheaf.germ_eq x hx hx s t (h x hx)
  exact ⟨V,i.le,hV,by rwa [Subsingleton.elim j i] at e⟩

structure Net (S : Scheme.{0}) where
  I : Type
  U : I → S.Opens
  o : I
  cover : ∀ x, ∃ i, x ∈ U i
  f : I → ∀ x : S, O x
  unit : ∀ i x, x ∈ U i → IsUnit (f i x)
  change : ∀ i j, ∃ u : Γ(S,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
    f i x = atO _ x h u * f j x

namespace Net
variable (D : Net S)

def tr (i j : D.I) := (D.change i j).choose

theorem tr_spec (i j : D.I) (x : S) (h : x ∈ D.U i ⊓ D.U j) :
    D.f i x = atO _ x h (D.tr i j) * D.f j x := (D.change i j).choose_spec x h

theorem tr_unit (i j : D.I) : IsUnit (D.tr i j) := by
  let e : D.U i ⊓ D.U j ≤ D.U j ⊓ D.U i := le_inf inf_le_right inf_le_left
  refine isUnit_iff_exists_inv.mpr ⟨res e (D.tr j i),sections_ext ?_⟩
  intro x hx
  rw [map_mul,at_res,map_one]
  apply (D.unit i x hx.1).mul_left_inj.mp
  rw [mul_assoc,← D.tr_spec j i x (e hx),← D.tr_spec i j x hx,one_mul]

/-- Normalize frames in auxiliary rings by a chosen reference at each
point. Both directions must descend to sections of the actual structure sheaf. -/
def normalize {I : Type} (U : I → S.Opens) (o : I) (cover : ∀ x, ∃ i, x ∈ U i)
    {A : S → Type} [∀ x, CommRing (A x)] (inc : ∀ x, O x →+* A x)
    (inj : ∀ x, Function.Injective (inc x)) (w : I → ∀ x, A x)
    (units : ∀ i x, x ∈ U i → IsUnit (w i x))
    (ratio : ∀ i j, ∃ u : Γ(S,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
      w i x = inc x (atO _ x h u) * w j x) :
    {C : Net S // ∃ e : I ≃ C.I, C.o = e o ∧ (∀ i, C.U (e i) = U i) ∧
      ∀ i x, x ∈ U i → inc x (C.f (e i) x) * w (cover x).choose x = w i x} := by
  classical
  choose t ht using ratio
  let k := fun x => (cover x).choose
  have hk (x) : x ∈ U (k x) := (cover x).choose_spec
  let f := fun i (x : S) => if h : x ∈ U i then
    atO (U i ⊓ U (k x)) x ⟨h,hk x⟩ (t i (k x)) else 1
  have eq (i x) (hi : x ∈ U i) : inc x (f i x) * w (k x) x = w i x := by
    dsimp only [f]
    rw [dite_eq_left hi]
    exact (ht i (k x) x ⟨hi,hk x⟩).symm
  have un (i x) (hi : x ∈ U i) : IsUnit (f i x) := by
    refine isUnit_iff_exists_inv.mpr ⟨atO (U (k x) ⊓ U i) x ⟨hk x,hi⟩ (t (k x) i),inj x ?_⟩
    rw [map_mul,map_one]
    apply (units i x hi).mul_left_inj.mp
    rw [mul_assoc,← ht (k x) i x ⟨hk x,hi⟩,eq i x hi,one_mul]
  have ch (i j) : ∃ u : Γ(S,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
      f i x = atO _ x h u * f j x := by
    refine ⟨t i j,fun x h => inj x ?_⟩
    apply (units (k x) x (hk x)).mul_left_inj.mp
    rw [map_mul,mul_assoc,eq i x h.1,eq j x h.2]
    exact ht i j x h
  exact ⟨⟨I,U,o,cover,f,un,ch⟩,Equiv.refl I,rfl,fun _ => rfl,eq⟩

def back (g : T ⟶ S) : Net T where
  I := D.I
  U i := g ⁻¹ᵁ D.U i
  o := D.o
  cover x := D.cover (g x)
  f i x := (g.stalkMap x).hom (D.f i (g x))
  unit i x h := (D.unit i (g x) h).map _
  change i j := by
    obtain ⟨a,ha⟩ := D.change i j
    refine ⟨(g.app _).hom a,fun x hx => ?_⟩
    rw [ha (g x) hx,map_mul]
    exact congrArg (· * (g.stalkMap x).hom (D.f j (g x))) (g.germ_stalkMap_apply _ x hx a)

def prod (E : Net S) : Net S where
  I := D.I × E.I
  U i := D.U i.1 ⊓ E.U i.2
  o := (D.o,E.o)
  cover x := by
    obtain ⟨i,h⟩ := D.cover x
    obtain ⟨j,k⟩ := E.cover x
    exact ⟨(i,j),h,k⟩
  f i x := D.f i.1 x * E.f i.2 x
  unit i x h := (D.unit _ _ h.1).mul (E.unit _ _ h.2)
  change i j := by
    let V := (D.U i.1 ⊓ E.U i.2) ⊓ (D.U j.1 ⊓ E.U j.2)
    let p : V ≤ D.U i.1 ⊓ D.U j.1 := inf_le_inf inf_le_left inf_le_left
    let q : V ≤ E.U i.2 ⊓ E.U j.2 := inf_le_inf inf_le_right inf_le_right
    refine ⟨res p (D.tr i.1 j.1) * res q (E.tr i.2 j.2),fun x h => ?_⟩
    rw [map_mul,at_res,at_res,D.tr_spec _ _ x (p h),E.tr_spec _ _ x (q h),mul_mul_mul_comm]

def pow (n : ℕ) : Net S where
  I := D.I
  U := D.U
  o := D.o
  cover := D.cover
  f i x := D.f i x ^ n
  unit i x h := (D.unit i x h).pow n
  change i j := by
    refine ⟨D.tr i j ^ n,fun x h => ?_⟩
    rw [map_pow,D.tr_spec i j x h,mul_pow]

def dual : Net S where
  I := D.I
  U := D.U
  o := D.o
  cover := D.cover
  f i x := Ring.inverse (D.f i x)
  unit i x h := by
    obtain ⟨u,hu⟩ := D.unit i x h
    rw [← hu,Ring.inverse_unit]
    exact (u⁻¹).isUnit
  change i j := by
    let e : D.U i ⊓ D.U j ≤ D.U j ⊓ D.U i := le_inf inf_le_right inf_le_left
    refine ⟨res e (D.tr j i),fun x h => ?_⟩
    rw [at_res]
    apply (D.unit j x h.2).mul_left_inj.mp
    rw [mul_assoc,Ring.inverse_mul_cancel _ (D.unit j x h.2),mul_one]
    rw [D.tr_spec j i x (e h),mul_left_comm,Ring.inverse_mul_cancel _ (D.unit i x h.1),mul_one]

abbrev Family (U : S.Opens) := ∀ x : ↥U, O x.val

local instance action (U : S.Opens) : Module Γ(S,U) (Family U) :=
  Module.compHom (Family U) (RingHom.pi (fun x : ↥U => atO U x.val x.property))

/-- Families of stalk values with a regular coefficient on each patch. Compatibility is checked on all frame overlaps. -/
def pieces (U : S.Opens) : Submodule Γ(S,U) (Family U) where
  carrier := {t | ∀ F : D.I, ∃ a : Γ(S,U ⊓ (D.U F)), ∀ x (hx : x ∈ U) (hy : x ∈ (D.U F)),
    t ⟨x,hx⟩ = atO (U ⊓ (D.U F)) x ⟨hx,hy⟩ a * D.f F x}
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
    erw [map_mul,at_res,mul_assoc,← ha x hx hy]; rfl

abbrev M (U : S.Opens) := ↥(pieces D U)

def restrict {D : Net S} {U V : S.Opens} (e : U ≤ V) (t : M D V) : M D U := by
  refine ⟨fun x => t.val ⟨x.val,e x.property⟩,?_⟩
  intro F
  obtain ⟨a,ha⟩ := t.property F
  refine ⟨res (inf_le_inf e le_rfl) a,fun x hx hy => ?_⟩
  erw [at_res]
  exact ha x (e hx) hy

def pre : PresheafOfModules.{0} (S.presheaf ⋙ forget₂ _ RingCat) where
  obj U := ModuleCat.of Γ(S,U.unop) (M D U.unop)
  map {U V} i :=
    letI := Module.compHom (M D V.unop) (res i.unop.le)
    ModuleCat.ofHom (X := M D U.unop) (Y := M D V.unop) {
    toFun := restrict i.unop.le
    map_add' := by intros; rfl
    map_smul' := by
      intro a t
      apply Subtype.ext
      funext x
      change atO U.unop x.val _ a * _ = atO V.unop x.val x.property (res i.unop.le a) * _
      exact congrArg (fun a => a * t.val ⟨x.val,i.unop.le x.property⟩)
        (at_res i.unop.le x.val x.property a).symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

open TopologicalSpace.Opens

theorem glue {D : Net S} {ι : Type} (U : ι → S.Opens) (s : ∀ i, M D (U i))
    (hs : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), (s i).val ⟨x,hi⟩ = (s j).val ⟨x,hj⟩) :
    ∃! t : M D (iSup U), ∀ i, restrict (le_iSup U i) t = s i := by
  choose pick hp using (fun y : ↥(iSup U) => mem_iSup.mp y.property)
  let t : Family (iSup U) := fun y => (s (pick y)).val ⟨y.val,hp y⟩
  have agree (i : ι) (x : S) (hi : x ∈ U i) : t ⟨x,le_iSup U i hi⟩ = (s i).val ⟨x,hi⟩ :=
    hs _ _ _ _ _
  have ok : t ∈ pieces D (iSup U) := by
    intro F
    choose a ha using (fun i => (s i).property F)
    let V := fun i => U i ⊓ (D.U F)
    have good : S.presheaf.IsCompatible V a := by
      intro i j
      change res (inf_le_left : V i ⊓ V j ≤ V i) (a i) = res inf_le_right (a j)
      apply sections_ext
      intro x hx
      refine (at_res (inf_le_left : V i ⊓ V j ≤ V i) x hx (a i)).trans
        (Eq.trans ?_ (at_res (inf_le_right : V i ⊓ V j ≤ V j) x hx (a j)).symm)
      apply (D.unit F x hx.1.2).mul_left_inj.mp
      exact (ha i x hx.1.1 hx.1.2).symm.trans
        ((hs i j x hx.1.1 hx.2.1).trans (ha j x hx.2.1 hx.2.2))
    have aux (W : S.Opens) (e : ∀ i, V i ≤ W) (eq : iSup V = W) :
        ∃ r : Γ(S,W), ∀ i, res (e i) r = a i := by
      subst W
      exact (S.sheaf.existsUnique_gluing V a good).exists
    obtain ⟨r,hr⟩ := aux (iSup U ⊓ (D.U F)) (fun i => inf_le_inf (le_iSup U i) le_rfl)
      (iSup_inf_eq U (D.U F)).symm
    refine ⟨r,fun x hx hy => ?_⟩
    obtain ⟨i,hi⟩ := mem_iSup.mp hx
    have eq := ha i x hi hy
    erw [← hr i,at_res] at eq
    exact (agree i x hi).trans eq
  refine ⟨⟨t,ok⟩,fun i => Subtype.ext (funext fun y => agree i y.val y.property),?_⟩
  intro u hu
  apply Subtype.ext
  funext y
  exact congrArg (fun z : M D (U (pick y)) => z.val ⟨y.val,hp y⟩) (hu (pick y))

def L : S.Modules := by
  refine ⟨pre D,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := S.toTopCat)
    (pre D).presheaf).mpr
  intro ι U s hs
  apply glue (D := D) U s
  intro i j x hi hj
  exact congrArg (fun z : M D (U i ⊓ U j) => z.val ⟨x,hi,hj⟩) (hs i j)



def times (F : D.I) {U : S.Opens} (h : U ≤ (D.U F)) : Γ(S,U) →ₗ[Γ(S,U)] M D U where
  toFun a := ⟨fun y => atO U y.val y.property a * D.f F y.val,by
    intro G
    obtain ⟨u,hu⟩ := D.change F G
    let e : U ⊓ (D.U G) ≤ (D.U F) ⊓ (D.U G) := inf_le_inf h le_rfl
    refine ⟨res inf_le_left a * res e u,fun x hx hy => ?_⟩
    dsimp only
    have ea := at_res (inf_le_left : U ⊓ (D.U G) ≤ U) x ⟨hx,hy⟩ a
    have eb := at_res e x ⟨hx,hy⟩ u
    erw [map_mul,mul_assoc,ea,eb,← hu x ⟨h hx,hy⟩]⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    change atO U y.val y.property (a+b) * D.f F y.val = atO U y.val y.property a * D.f F y.val + atO U y.val y.property b * D.f F y.val
    rw [map_add,add_mul]
  map_smul' a b := by
    apply Subtype.ext
    funext y
    change atO U y.val y.property (a*b) * D.f F y.val = atO U y.val y.property a * (atO U y.val y.property b * D.f F y.val)
    rw [map_mul,mul_assoc]

theorem bij (F : D.I) {U : S.Opens} (h : U ≤ (D.U F)) : Function.Bijective (times D F h) := by
  constructor
  · intro a b he
    apply sections_ext
    intro x hx
    apply (D.unit F x (h hx)).mul_left_inj.mp
    exact congrArg (fun z : M D U => z.val ⟨x,hx⟩) he
  intro t
  obtain ⟨a,ha⟩ := t.property F
  let e : U ≤ U ⊓ (D.U F) := le_inf le_rfl h
  refine ⟨res e a,Subtype.ext (funext fun y => ?_)⟩
  exact (congrArg (fun z => z * D.f F y.val) (at_res e y.val y.property a)).trans
    (ha y.val y.property (h y.property)).symm

theorem natural (F : D.I) {U V : S.Opens} (e : U ≤ V) (h : V ≤ (D.U F)) (a : Γ(S,V)) :
    times D F (e.trans h) (res e a) = restrict e (times D F h a) := by
  apply Subtype.ext
  funext y
  exact congrArg (fun z => z * D.f F y.val) (at_res e y.val y.property a)

def trivialize (F : D.I) :
    SheafOfModules.unit _ ≅ SheafOfModules.over (L D) (D.U F) := by
  apply (SheafOfModules.forget _).preimageIso
  refine PresheafOfModules.isoMk (fun U =>
    (LinearEquiv.ofBijective _ (bij D F U.unop.hom.le)).toModuleIso) ?_
  intro U V i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact natural D F i.unop.left.le U.unop.hom.le a

def onOpen (i : D.I) {V : S.Opens} (h : V ≤ D.U i) :
    SheafOfModules.unit _ ≅ SheafOfModules.over D.L V := by
  apply (SheafOfModules.forget _).preimageIso
  refine PresheafOfModules.isoMk (fun U =>
    (LinearEquiv.ofBijective _ (D.bij i (U.unop.hom.le.trans h))).toModuleIso) ?_
  intro U W j
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact D.natural i j.unop.left.le (U.unop.hom.le.trans h) a

theorem line : IsLine D.L := by
  intro x
  obtain ⟨i,hx⟩ := D.cover x
  exact ⟨D.U i,hx,⟨(D.trivialize i).symm⟩⟩

def basis (i : D.I) {V : S.Opens} (h : V ≤ D.U i) : Γ(D.L,V) := D.times i h 1

theorem generates (i : D.I) {V : S.Opens} (h : V ≤ D.U i) (x : S) (hx : x ∈ V) :
    Generates D.L (D.basis i h) x hx :=
  by
    apply top_unique
    intro z _
    obtain ⟨W,hw,t,rfl⟩ := D.L.presheaf.exists_germ_eq (x := x) z
    let p := (inf_le_left : W ⊓ V ≤ W)
    let q := (inf_le_right : W ⊓ V ≤ V)
    have hm : x ∈ W ⊓ V := ⟨hw,hx⟩
    obtain ⟨a,ha⟩ := (D.bij i (q.trans h)).surjective (restrict p t)
    refine Submodule.mem_span_singleton.mpr ⟨atO _ x hm a,?_⟩
    have e : a • restrict q (D.times i h 1) = restrict p t := by
      rw [← D.natural,map_one,← map_smul,smul_eq_mul,mul_one,ha]
    have s := D.L.val.germ_smul (R := S.presheaf) x (W ⊓ V) hm a
      (D.L.presheaf.map (homOfLE q).op (D.basis i h))
    refine Eq.trans (congrArg (atO _ x hm a • ·)
      (D.L.presheaf.germ_res_apply (homOfLE q) x hm (D.basis i h)).symm) ?_
    exact s.symm.trans ((congrArg (fun z : M D (W ⊓ V) => germ D.L (U := W ⊓ V) z x hm) e).trans
      (D.L.presheaf.germ_res_apply (homOfLE p) x hm t))

theorem transition (i j : D.I) {V : S.Opens} (h : V ≤ D.U i ⊓ D.U j) :
    D.basis i (h.trans inf_le_left) = res h (D.tr i j) • D.basis j (h.trans inf_le_right) := by
  apply Subtype.ext
  funext x
  change atO V x.val _ 1 * D.f i x.val = atO V x.val x.property (res h (D.tr i j)) *
    (atO V x.val _ 1 * D.f j x.val)
  rw [map_one,one_mul,one_mul,at_res]
  exact D.tr_spec i j _ (h x.property)
end Net
end EndCharts64
