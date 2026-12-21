import R27Blowup60
import R27Marked61
import R27Local62

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
namespace R27Smooth62
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 Polynomial
open PolynomialValues.Arithmetic.Deduction.BinaryValues Row27 Seat54
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {f : R} {Y : Seat59.Fixed f}

open TopologicalSpace in
theorem localDimension {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    (d : topologicalKrullDim C = 1) (x : C) (hx : IsClosed ({x} : Set C)) :
    ringKrullDim (O x) = 1 := by
  let H (a : C) : IrreducibleCloseds C :=
    ⟨closure {a},isIrreducible_singleton.closure,isClosed_closure⟩
  have st : StrictMono H := by
    intro a b h
    have le : H a ≤ H b := closure_minimal
      (Set.singleton_subset_iff.mpr (Scheme.le_iff_specializes.mp h.le).mem_closure)
      isClosed_closure
    apply lt_of_le_not_ge le
    intro rev
    exact h.not_ge (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr
      (rev (show b ∈ H b from subset_closure (Set.mem_singleton b)))))
  have up : (Order.coheight x : WithBot ℕ∞) ≤ 1 :=
    (WithBot.coe_le_coe.mpr (Order.coheight_le_coheight_apply_of_strictMono H st x)).trans
      ((Order.coheight_le_krullDim (H x)).trans d.le)
  have nx : ¬IsMax x := by
    intro mx
    have h : genericPoint C ≤ x := mx (Scheme.le_iff_specializes.mpr (genericPoint_specializes x))
    have all (z : C) : z = x := Set.mem_singleton_iff.mp <|
      (Scheme.le_iff_specializes.mp ((Scheme.le_iff_specializes.mpr
        (genericPoint_specializes z)).trans h)).mem_closed hx (Set.mem_singleton x)
    obtain ⟨a,b,lt⟩ := Order.one_le_krullDim_iff.mp (show 1 ≤ topologicalKrullDim C from d.ge)
    obtain ⟨y,hy⟩ := a.isIrreducible.nonempty
    exact lt.not_ge (fun z _ => (show z = y from (all z).trans (all y).symm) ▸ hy)
  rw [show ringKrullDim (O x) = _ from ringKrullDim_stalk_eq_coheight x]
  exact le_antisymm up (WithBot.coe_le_coe.mpr
    (Order.one_le_iff_ne_zero.mpr (mt Order.coheight_eq_zero.mp nx)))

def baseIso (K : Type) [Field K] (z : sp K) :
    CommRingCat.of K ≅ (sp K).presheaf.stalk z := by
  have e : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  subst z
  exact (stalkClosedPointIso (.of K)).symm

theorem baseSpec (K : Type) [Field K] (z : sp K) :
    Spec.map (baseIso K z).hom = (sp K).fromSpecStalk z := by
  have e : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  subst z
  exact Spec_stalkClosedPointIso (.of K)

variable (P : Extension Y)

/-- The ring structure at the point is obtained by composing the actual
scheme stalk map with the canonical field-to-stalk isomorphism. -/
def action (x : P.curve) : E f →+* O x :=
  ((baseIso (E f) (P.p x)).hom ≫ P.p.stalkMap x).hom

theorem induced (x : P.curve) :
    (IsLocalRing.residue (O x)).comp (action P x) = P.residueMap x := by
  have e : (baseIso (E f) (P.p x)).hom ≫ P.p.stalkMap x ≫ P.curve.residue x =
      Spec.preimage (P.curve.fromSpecResidueField x ≫ P.p) := by
    apply Spec.map_injective
    rw [Spec.map_preimage,Spec.map_comp,Spec.map_comp,baseSpec,Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.fromSpecResidueField,Category.assoc]
  exact congrArg CommRingCat.Hom.hom e

theorem finiteAt (x : P.curve) (hx : IsClosed ({x} : Set P.curve)) :
    (P.residueMap x).Finite := by
  have := P.proper
  have := LocallyOfFiniteType.jacobsonSpace P.p
  have := isClosed_singleton_iff_locallyOfFiniteType.mp hx
  have e : IsFinite (P.curve.fromSpecResidueField x ≫ P.p) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  apply (IsFinite.SpecMap_iff (Spec.preimage (P.curve.fromSpecResidueField x ≫ P.p))).mp
  rwa [Spec.map_preimage]

theorem closedSmooth (tr : Transcendental ℚ f) (x : P.curve)
    (hx : IsClosed ({x} : Set P.curve)) : (P.p.stalkMap x).hom.FormallySmooth := by
  have := P.proper
  have := P.integral tr
  have := P.regular tr x
  let e := baseIso (E f) (P.p x)
  let _ := (action P x).toAlgebra
  have eft : Algebra.EssFiniteType (E f) (O x) :=
    (RingHom.FiniteType.of_surjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).surjective).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap P.p x)
  have fin : Module.Finite (E f) (IsLocalRing.ResidueField (O x)) := by
    have h := finiteAt P x hx
    rw [← induced P x] at h
    exact h
  have sm : (action P x).FormallySmooth :=
    R27Local62.regular (E f) (O x) (localDimension (P.dimension tr) x hx)
  have back : e.inv.hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
  have eq : (action P x).comp e.inv.hom = (P.p.stalkMap x).hom :=
    congrArg CommRingCat.Hom.hom (e.inv_hom_id_assoc (P.p.stalkMap x))
  rw [← eq]
  exact back.comp sm

theorem smooth (tr : Transcendental ℚ f) : Smooth P.p :=
  P.smoothTest.mpr (closedSmooth P tr)


open Blowup60

/-- Select while the terminal still depends on the actual model. -/
structure Reached (T : Tower f) where
  y : Blowup60.State f
  valid : T.valid y
  free : Blowup60.free y
  path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) T.start y
  t : Terminal y

theorem reach (T : Tower f) : Nonempty (Reached T) := by
  obtain ⟨z,h,p⟩ := Seat59.terminate (fun a : T.Model => mass a.val)
    (fun a => free a.val) T.move T.advance ⟨T.start,T.begins⟩
  have path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) T.start z.val := by
    clear h
    induction p with
    | refl => exact .refl
    | tail _ last ih => exact .tail ih last
  obtain ⟨t⟩ := T.endCharts z.val z.property h path
  exact ⟨z.val,z.property,h,path,t⟩

def select (T : Tower f) := Classical.choice (reach T)
abbrev Reached.fixed {T : Tower f} (z : Reached T) := z.t.resolved.fix

theorem whole {T : Tower f} (z : Reached T) : z.fixed.G.B = 1 := z.y.full

/-- In chart false we divide by s₁. In chart true we divide by s₀. -/
def idx (i : Bool) : Fin 2 := if i then 1 else 0

variable (y : Blowup60.State f)
abbrev val (x : y.G.X) (i : Bool) := germ y.L (y.s (idx i)) x trivial
def Eqn (x : y.G.X) (i : Bool) (r : O x) : Prop := val y x i = r • val y x (!i)

theorem unitPair (hy : free y) (x : y.G.X) :
    ∃ e : stalk y.L x ≃ₗ[O x] O x,
      IsUnit (e (val y x false)) ∨ IsUnit (e (val y x true)) := by
  obtain ⟨e,he⟩ := y.ideal x
  refine ⟨e,?_⟩
  have z : y.Z = ⊤ := y.Z.support_eq_bot_iff.mp (SetLike.ext' hy)
  obtain ⟨U,hU⟩ := y.G.X.isBasis_affineOpens.isOpenCover.exists_mem x
  have top : idealAt y.Z x = ⊤ := by
    apply top_unique
    have p := le_iSup₂ (f := fun (V : y.G.X.affineOpens) (h : x ∈ V.1) =>
      (y.Z.ideal V).map (y.G.X.presheaf.germ V x h).hom) U hU
    rw [z,Scheme.IdealSheafData.ideal_top] at p
    rw [z]
    change (⊤ : Ideal Γ(y.G.X,U.1)).map (y.G.X.presheaf.germ U x hU).hom ≤ _ at p
    rw [Ideal.map_top] at p
    exact p
  by_contra! h
  apply (inferInstance : (IsLocalRing.maximalIdeal (O x)).IsMaximal).ne_top
  apply top_unique
  rw [← top,he]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h.1
  · exact h.2

theorem denominator (hy : free y) (x : y.G.X) (i : Bool) {r : O x} (h : Eqn y x i r) :
    ∃ e : stalk y.L x ≃ₗ[O x] O x, IsUnit (e (val y x (!i))) := by
  obtain ⟨e,u⟩ := unitPair y hy x
  have alt : IsUnit (e (val y x i)) ∨ IsUnit (e (val y x (!i))) := by
    cases i
    · exact u
    · exact u.symm
  refine ⟨e,alt.elim (fun a => ?_) id⟩
  rw [show val y x i = _ from h,map_smul,smul_eq_mul] at a
  exact isUnit_of_mul_isUnit_right a

theorem ratioAt (hy : free y) (x : y.G.X) : ∃ i r, Eqn y x i r := by
  obtain ⟨e,u⟩ := unitPair y hy x
  have go (i : Bool) (a : IsUnit (e (val y x (!i)))) : ∃ r, Eqn y x i r := by
    obtain ⟨v,hv⟩ := a
    refine ⟨e (val y x i) * ↑v⁻¹,e.injective ?_⟩
    rw [map_smul,smul_eq_mul,← hv,mul_assoc,Units.inv_mul,mul_one]
  exact u.elim (fun a => ⟨true,go true a⟩) (fun a => ⟨false,go false a⟩)

theorem sameRatio (hy : free y) (x : y.G.X) {i : Bool} {r s : O x}
    (hr : Eqn y x i r) (hs : Eqn y x i s) : r = s := by
  obtain ⟨e,u⟩ := denominator y hy x i hr
  apply u.mul_right_cancel
  simpa only [map_smul,smul_eq_mul] using congrArg e (Eq.trans (Eq.symm hr) hs)

theorem inverseRatio (hy : free y) (x : y.G.X) {i : Bool} {r s : O x}
    (hr : Eqn y x i r) (hs : Eqn y x (!i) s) : r * s = 1 := by
  obtain ⟨e,u⟩ := denominator y hy x i hr
  unfold Eqn at hr hs
  rw [Bool.not_not,hr,smul_smul,mul_comm] at hs
  apply u.mul_right_cancel
  simpa only [map_smul,smul_eq_mul,one_mul] using congrArg e hs.symm

structure Patch where
  U : y.G.X.Opens
  i : Bool
  r : Γ(y.G.X,U)
  eqn : ∀ x (h : x ∈ U), Eqn y x i ((y.G.X.presheaf.germ U x h).hom r)

theorem spread (x : y.G.X) (i : Bool) (c : O x) (h : Eqn y x i c) :
    ∃ a : Patch y, x ∈ a.U ∧ a.i = i := by
  obtain ⟨U,hU,r,rfl⟩ := y.G.X.presheaf.exists_germ_eq c
  let j : U ⟶ ⊤ := homOfLE le_top
  let b := y.L.presheaf.map j.op (y.s (idx (!i)))
  have sm (z : y.G.X) (hz : z ∈ U) :
      germ y.L (r • b) z hz =
      (y.G.X.presheaf.germ U z hz).hom r • val y z (!i) := by
    refine (PresheafOfModules.germ_smul (presheaf y.L) z U hz r b).trans ?_
    exact congrArg ((y.G.X.presheaf.germ U z hz).hom r • ·)
      (y.L.presheaf.germ_res_apply j z hz _)
  obtain ⟨W,hW,l,m,e⟩ := y.L.presheaf.germ_eq x (U := ⊤) trivial hU
    (y.s (idx i)) (r • b) (Eq.trans h (sm x hU).symm)
  refine ⟨⟨W,i,(y.G.X.presheaf.map m.op).hom r,?_⟩,hW,rfl⟩
  intro z hz
  have he : val y z i = germ y.L (r • b) z (leOfHom m hz) :=
    y.L.presheaf.germ_ext W hz l m e
  refine he.trans ((sm z _).trans ?_)
  exact congrArg (· • val y z (!i)) (y.G.X.presheaf.germ_res_apply m z hz r).symm

theorem cover (hy : free y) : TopologicalSpace.IsOpenCover (fun a : Patch y => a.U) := by
  apply TopologicalSpace.IsOpenCover.mk
  apply top_unique
  intro x _
  obtain ⟨i,r,h⟩ := ratioAt y hy x
  obtain ⟨a,ha,_⟩ := spread y x i r h
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,ha⟩


/-- Parameter-line atlas, independent of the source and the pencil. -/
structure Line where
  T : Scheme.{0}
  π : T ⟶ sp ℚ
  sep : IsSeparated π
  chart : Bool → (sp ℚ[X] ⟶ T)
  op : ∀ i, IsOpenImmersion (chart i)
  overlap : ∀ (A : Type) [CommRing A] (a b : ℚ[X] →+* A), a X * b X = 1 →
    spMap a ≫ chart false = spMap b ≫ chart true

attribute [local instance] Line.sep

theorem ratUnique {Z : Scheme.{0}} (a b : Z ⟶ sp ℚ) : a = b := by
  let e := ΓSpec.adjunction.homEquiv Z (Opposite.op (CommRingCat.of ℚ))
  apply e.symm.injective
  apply Quiver.Hom.unop_inj
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

theorem polyEq {A : Type} [CommRing A] {a b : ℚ[X] →+* A} (h : a X = b X) : a = b :=
  Polynomial.ringHom_ext (fun x => DFunLike.congr_fun (RingHom.ext_rat (a.comp C) (b.comp C)) x) h

variable (D : Line)

theorem compatible (hy : free y) (x : y.G.X) {i j : Bool}
    (a b : ℚ[X] →+* O x) (ha : Eqn y x i (a X)) (hb : Eqn y x j (b X)) :
    spMap a ≫ D.chart i = spMap b ≫ D.chart j := by
  cases i <;> cases j
  · rw [polyEq (sameRatio y hy x ha hb)]
  · exact D.overlap _ a b (inverseRatio y hy x ha hb)
  · exact (D.overlap _ b a (inverseRatio y hy x hb ha)).symm
  · rw [polyEq (sameRatio y hy x ha hb)]

def poly (a : Patch y) : ℚ[X] →+* Γ(y.G.X,a.U) :=
  eval₂RingHom ((y.G.X.presheaf.map (homOfLE (show a.U ≤ ⊤ from le_top)).op).hom.comp
    (y.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom)) a.r

def pointPoly (a : Patch y) (x : y.G.X) (hx : x ∈ a.U) : ℚ[X] →+* O x :=
  (y.G.X.presheaf.germ a.U x hx).hom.comp (poly y a)

theorem readX (a : Patch y) (x : y.G.X) (hx : x ∈ a.U) :
    Eqn y x a.i (pointPoly y a x hx X) := by
  simpa only [pointPoly,poly,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X] using a.eqn x hx

def localMap (a : Patch y) : (a.U : Scheme) ⟶ D.T :=
  a.U.toSpecΓ ≫ spMap (poly y a) ≫ D.chart a.i

theorem patchEquation (a : Patch y) (x : y.G.X) (hx : x ∈ a.U) :
    a.U.fromSpecStalkOfMem x hx ≫ localMap y D a =
      spMap (pointPoly y a x hx) ≫ D.chart a.i := by
  rw [localMap,← Category.assoc,Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,
    pointPoly,spMap,spMap,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  rfl

def Reads {Z : Scheme.{0}} (j : Z ⟶ y.G.X) (g : Z ⟶ D.T) : Prop :=
  ∀ x : Z, ∃ (i : Bool) (a : ℚ[X] →+* O (j x)), Eqn y (j x) i (a X) ∧
    Z.fromSpecStalk x ≫ g = Spec.map (j.stalkMap x) ≫ spMap a ≫ D.chart i

set_option maxHeartbeats 350000

theorem restrictReads {Z W : Scheme.{0}} (j : Z ⟶ y.G.X) (g : Z ⟶ D.T)
    (h : Reads y D j g) (u : W ⟶ Z) : Reads y D (u ≫ j) (u ≫ g) := by
  intro x
  obtain ⟨i,a,r,e⟩ := h (u x)
  refine ⟨i,a,r,?_⟩
  let m := spMap a ≫ D.chart i
  have c : Spec.map ((u ≫ j).stalkMap x) =
      Spec.map (u.stalkMap x) ≫ Spec.map (j.stalkMap (u x)) :=
    (congrArg Spec.map (Scheme.Hom.stalkMap_comp u j x)).trans (Spec.map_comp _ _)
  rw [← Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,e]
  exact (Category.assoc _ _ m).symm.trans (congrArg (· ≫ m) c.symm)

theorem uniqueMap (hy : free y) {Z : Scheme.{0}} [AlgebraicGeometry.IsReduced Z]
    {j : Z ⟶ y.G.X} {g k : Z ⟶ D.T} (hg : Reads y D j g) (hk : Reads y D j k) :
    g = k := by
  apply ext_of_fromSpecResidueField_eq g k D.π Set.univ dense_univ _ (ratUnique _ _)
  intro x _
  obtain ⟨i,a,ha,e⟩ := hg x
  obtain ⟨l,b,hb,d⟩ := hk x
  have t : Z.fromSpecStalk x ≫ g = Z.fromSpecStalk x ≫ k :=
    e.trans ((congrArg (Spec.map (j.stalkMap x) ≫ ·)
      (compatible y D hy _ a b ha hb)).trans d.symm)
  exact (Category.assoc _ _ _).trans
    ((congrArg (Spec.map (Z.residue x) ≫ ·) t).trans (Category.assoc _ _ _).symm)

theorem patchReads (a : Patch y) : Reads y D a.U.ι (localMap y D a) := by
  intro x
  refine ⟨a.i,pointPoly y a x.val x.property,readX y a _ _,?_⟩
  have e : (a.U : Scheme).fromSpecStalk x =
      Spec.map (a.U.ι.stalkMap x) ≫ a.U.fromSpecStalkOfMem x.val x.property := by
    apply (cancel_mono a.U.ι).mp
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk a.U.ι).symm.trans
      ((congrArg (Spec.map (a.U.ι.stalkMap x) ≫ ·)
        (a.U.fromSpecStalkOfMem_ι x.val x.property).symm).trans (Category.assoc _ _ _).symm)
  exact (congrArg (· ≫ localMap y D a) e).trans ((Category.assoc _ _ _).trans
    (congrArg (Spec.map (a.U.ι.stalkMap x) ≫ ·) (patchEquation y D a x.val x.property)))

theorem glue (hy : free y) :
    ∃ g : y.G.X ⟶ D.T, ∀ a : Patch y, a.U.ι ≫ g = localMap y D a := by
  let c := y.G.X.openCoverOfIsOpenCover _ (cover y hy)
  let l : ∀ a : c.I₀, c.X a ⟶ D.T := localMap y D
  have ok : ∀ a b : c.I₀, pullback.fst (c.f a) (c.f b) ≫ l a =
      pullback.snd (c.f a) (c.f b) ≫ l b := by
    intro a b
    have := y.G.integral
    have := isReduced_of_isOpenImmersion (c.f a)
    have := isReduced_of_isOpenImmersion (pullback.fst (c.f a) (c.f b))
    have left := restrictReads y D (c.f a) (l a) (patchReads y D a) (pullback.fst (c.f a) (c.f b))
    rw [pullback.condition] at left
    exact uniqueMap y D hy left
      (restrictReads y D (c.f b) (l b) (patchReads y D b) (pullback.snd (c.f a) (c.f b)))
  exact ⟨c.glueMorphisms l ok,c.ι_glueMorphisms l ok⟩

def Glued (g : y.G.X ⟶ D.T) : Prop :=
  ∀ a : Patch y, a.U.ι ≫ g = localMap y D a

theorem globalReads (hy : free y) {g : y.G.X ⟶ D.T} (hg : Glued y D g) :
    Reads y D (𝟙 _) g := by
  intro x
  obtain ⟨a,hx⟩ := (cover y hy).exists_mem x
  refine ⟨a.i,pointPoly y a x hx,readX y a x hx,?_⟩
  have ide : Spec.map (Scheme.Hom.stalkMap (𝟙 y.G.X) x) = 𝟙 (Spec (y.G.X.presheaf.stalk x)) :=
    (congrArg Spec.map (Scheme.Hom.stalkMap_id _ _)).trans (Spec.map_id _)
  rw [ide]
  refine Eq.trans ?_ (Category.id_comp (spMap (pointPoly y a x hx) ≫ D.chart a.i)).symm
  exact (congrArg (· ≫ g) (a.U.fromSpecStalkOfMem_ι x hx)).symm.trans
    (by rw [Category.assoc,hg a,patchEquation])


theorem planeReads :
    Reads y D y.G.base.ι (spMap (atBase f) ≫ D.chart false) := by
  let j : sp R ⟶ y.G.X := y.G.base.ι
  have : IsOpenImmersion j := y.G.base.openPlane
  intro x
  let v := (Scheme.ΓSpecIso (.of R)).inv ≫ (sp R).presheaf.germ ⊤ x trivial
  let b := v.hom.comp (atBase f)
  let a := (inv (j.stalkMap x)).hom.comp b
  have e : (j.stalkMap x).hom.comp a = b := by
    change ((inv (j.stalkMap x)) ≫ j.stalkMap x).hom.comp b = b
    rw [IsIso.inv_hom_id]
    rfl
  refine ⟨false,a,?_,?_⟩
  · obtain ⟨w,_,r⟩ := y.ratio x
    apply w.injective
    apply (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).injective
    change (j.stalkMap x).hom (w (val y (j x) false)) =
      (j.stalkMap x).hom (w (a X • val y (j x) true))
    rw [map_smul,smul_eq_mul,map_mul,show (j.stalkMap x).hom (a X) = b X from DFunLike.congr_fun e X]
    simpa only [b,atBase,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X] using! r
  · rw [Spec.fromSpecStalk_eq]
    change Spec.map v ≫ spMap (atBase f) ≫ D.chart false =
      Spec.map (j.stalkMap x) ≫ spMap a ≫ D.chart false
    have t : CommRingCat.ofHom (atBase f) ≫ v = CommRingCat.ofHom a ≫ j.stalkMap x :=
      CommRingCat.hom_ext e.symm
    have l := (Spec.map_comp _ _).symm.trans ((congrArg Spec.map t).trans (Spec.map_comp _ _))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.chart false) l).trans (Category.assoc _ _ _))

theorem agree (hy : free y) {g : y.G.X ⟶ D.T} (hg : Glued y D g) :
    y.G.base.ι ≫ g = spMap (atBase f) ≫ D.chart false := by
  have h := restrictReads y D (𝟙 _) g (globalReads y D hy hg) y.G.base.ι
  have idj : (y.G.base.ι ≫ 𝟙 y.G.X) = y.G.base.ι := Category.comp_id _
  have h2 := (congrArg (fun u : sp R ⟶ y.G.X => Reads y D u (y.G.base.ι ≫ g)) idj).mp h
  exact uniqueMap y D hy h2 (planeReads y D)

def pencil {T : Tower f} (z : Reached T) : Extension z.fixed :=
  let g := (glue z.y D z.free).choose
  ⟨D.T,D.π,D.sep,D.chart false,D.op false,g,ratUnique _ _,
    agree z.y D z.free (glue z.y D z.free).choose_spec⟩

theorem onPatches {T : Tower f} (z : Reached T) :
    Glued z.y D (pencil D z).g := (glue z.y D z.free).choose_spec

theorem reachedSmooth (T : Tower f) (tr : Transcendental ℚ f) :
    let z := select T
    let P := pencil D z
    Glued z.y D P.g ∧ Compared P tr ∧ Smooth P.p := by
  exact ⟨onPatches D _,marked _ tr,smooth _ tr⟩


set_option maxHeartbeats 1600000

/-- The union of all patches of a given orientation is exactly the prescribed
nonvanishing open. Every equation is on the surface selected by the tower. -/
theorem charts {T : Tower f} (z : Reached T) (i : Bool) (x : z.y.G.X) :
    (∃ e : stalk z.y.L x ≃ₗ[O x] O x, IsUnit (e (val z.y x (!i)))) ↔
    ∃ a : Patch z.y, x ∈ a.U ∧ a.i = i ∧
      a.U.ι ≫ (pencil D z).g = a.U.toSpecΓ ≫ spMap (poly z.y a) ≫ D.chart i := by
  constructor
  · rintro ⟨e,⟨v,hv⟩⟩
    have r : Eqn z.y x i (e (val z.y x i) * ↑v⁻¹) := by
      apply e.injective
      rw [map_smul,smul_eq_mul,← hv,mul_assoc,Units.inv_mul,mul_one]
    obtain ⟨a,ha,hi⟩ := spread z.y x i _ r
    refine ⟨a,ha,hi,?_⟩
    rw [← hi]
    exact onPatches D z a
  rintro ⟨a,hx,rfl,_⟩
  exact denominator z.y z.free x a.i (a.eqn x hx)

def SectorWork (U : Blowup60.SectorTowers) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (U s t f hst hd hi hu ns arc)
    let P := pencil D z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
      Sections z.fixed ∨ Two f

def PlaneWork (V : Blowup60.PlaneTowers) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (V cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil D z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    (∀ h : Y.big, Area58.LogFrame (Y.surface h) → ∀ G, Area58.reach G → Faces59.ChartData f G) ∧
    (¬Y.big → (Sections Y ∨ Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f)) ∨
      (∃ v, Coordinate v f) ∨ FromLaurent f) ∨ Saving f)

theorem sectorAdapter (U : Blowup60.SectorTowers) (work : SectorWork D U) : Seat58.Construction := by
  intro s t f hst hd hi hu ns arc
  let z := select (U s t f hst hd hi hu ns arc)
  let Y := z.fixed
  let P := pencil D z
  have reg := domainRegular f _ ns
  have h := work s t f hst hd hi hu ns arc (relativelyClosed reg) (geometric reg)
    (marked P (nonconstant reg.1)) (smooth P (nonconstant reg.1))
  have inputs := h.imp (fun a => Or.imp_left (restrictCross Y.adj reg) a) (exchanged reg)
  have big : Y.big :=
    (sectorGrowth ns arc (G := Y.G.base) (Δ := Y.area.Δ) Y.adj inputs).elim id Y.growth.mpr
  exact ⟨Y.G.base,Y.r,⟨Y.fibre big⟩⟩

theorem planeAdapter (V : Blowup60.PlaneTowers) (work : PlaneWork D V) : Faces59.Geometry := by
  intro cap f hf ns ng np nb nm
  let z := select (V cap f hf ns ng np nb nm)
  let Y := z.fixed
  let P := pencil D z
  have op := classify hf ns np
  have reg := domainRegular f _ ns
  obtain ⟨chart,alt⟩ := work cap f hf ns ng np nb nm (relativelyClosed op.primitive)
    (geometric reg) (marked P (nonconstant reg.1)) (smooth P (nonconstant reg.1))
  refine ⟨Y.area,fun h => ⟨Y.coordinates h,chart h (Y.strip h)⟩,fun no => ?_⟩
  apply (alt no).resolve_left
  intro a
  apply no
  apply planeBig op Y.area
  apply casesToPlane reg (M := Y.area)
  exact a.imp_left (fun sec => ⟨Y.adj,sec⟩)

theorem application (tv : TVSpec) (U : Blowup60.SectorTowers) (sector : SectorWork D U)
    (V : Blowup60.PlaneTowers) (plane : PlaneWork D V) : PolynomialValues.Statement :=
  Faces59.application tv (sectorAdapter D U sector) (planeAdapter D V plane)
    Germs60.doubleCusp Germs60.quadraticChange

end R27Smooth62
