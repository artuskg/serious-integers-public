import R27Log68Local
import R27Intersection68

/-! Divisorial tests on the selected surface, independently of the labels
of its terminal witness. The field throughout is the plane function field. -/
noncomputable section
namespace R27Marks69
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 8500

open R27Terminal63.Components EndCharts64
open R27Intersection68.Chart (dominant specComp)
open scoped nonZeroDivisors
attribute [local instance] Extension.op Extension.sep
variable {f : R} {T : Blowup60.Tower f}

section Centers
open TopologicalSpace
open Origin62 (onPatch)
variable (y : Blowup60.State f)


/-- The map of the generic point is the plane inclusion, with the
coordinates fixed. This also pins the inclusion at every specialization. -/
theorem genericMap (x : y.G.X) :
    spMap (atField y x) ≫ y.G.X.fromSpecStalk x = spMap inc ≫ y.G.base.ι := by
  let u : sp R ⟶ y.G.X := y.G.base.ι
  let g := spMap inc ≫ u
  have op : IsOpenImmersion u := y.G.base.openPlane
  have e : supp g = ξ y := by
    have b : spMap inc (IsLocalRing.closedPoint K) = (⊥ : PrimeSpectrum R) := by
      have t : IsLocalRing.closedPoint K = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
      rw [t]
      change PrimeSpectrum.comap inc ⊥ = ⊥
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
      exact Ideal.comap_bot_of_injective _ inc_injective
    obtain ⟨w,_,hw⟩ := inside y (plane_ne y)
    have hw' : u w = ξ y := hw
    have h (v : PrimeSpectrum R) : (⊥ : PrimeSpectrum R) ⤳ v := by
      rw [specializes_iff_mem_closure,PrimeSpectrum.closure_singleton,
        PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot]
      trivial
    have k : u (⊥ : PrimeSpectrum R) ⤳ ξ y := by
      rw [← hw']; exact (h w).map u.continuous
    change u (spMap inc (IsLocalRing.closedPoint K)) = _
    rw [b]; exact (k.antisymm (genericPoint_specializes _)).eq
  have gen : spMap (atField y (ξ y)) ≫ y.G.X.fromSpecStalk (ξ y) = g := by
    have q : (Scheme.stalkClosedPointTo g).hom = atField y (supp g) := by
      apply RingHom.ext
      apply R27Step66.readGeneric _ e
      intro h Q
      have a (w : sp R) : u w ∈ planeU y := ⟨w,trivial,rfl⟩
      refine (evalComp u a inc g rfl h (onPatch u Q)).trans ?_
      have r : evalRing u a = (onPatch u).symm.toRingHom :=
        congrArg CommRingCat.Hom.hom (congrArg
          (· ≫ (Scheme.ΓSpecIso (.of R)).hom) (u.appIso_hom ⊤).symm)
      rw [r]; exact congrArg inc ((onPatch u).symm_apply_apply Q)
    have eq : spMap (atField y (supp g)) ≫ y.G.X.fromSpecStalk (supp g) = g := by
      rw [← q]; exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
    rwa [e] at eq
  have c : atField y x = (atField y (ξ y)).comp
      (y.G.X.presheaf.stalkSpecializes (genericPoint_specializes x)).hom := by
    apply RingHom.ext
    intro a
    exact (R27Step66.atGeneric y _).symm
  rw [c,← specComp,Category.assoc]
  erw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)]
  exact gen

variable (z : Reached T) (P : Extension z.fixed) (tr : Transcendental ℚ f)

theorem actionMap (x : P.curve) :
    spMap (action P x) = P.curve.fromSpecStalk x ≫ P.p := by
  unfold action
  change Spec.map (_ ≫ _) = _
  rw [Spec.map_comp,baseSpec,Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem preserves (x : P.curve) (c : E f) :
    atField z.y (P.q x) ((P.localIso tr x).symm (action P x c)) = c.val := by
  let r := (atField z.y (P.q x)).comp (P.localIso tr x).symm.toRingHom
  have q : r.comp (P.q.stalkMap x).hom = atField z.y (P.q x) := by
    apply RingHom.ext
    intro a
    exact congrArg (atField z.y _) ((P.localIso tr x).symm_apply_apply a)
  have eq : spMap r ≫ P.curve.fromSpecStalk x ≫ P.q = spMap inc ≫ z.y.G.base.ι := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc]
    erw [specComp r (P.q.stalkMap x).hom,q,genericMap]
  have same : spMap ((r.comp (action P x)).comp (param f)) ≫ P.chart =
      spMap (inc.comp (atBase f)) ≫ P.chart := by
    rw [← specComp,← specComp,actionMap,Category.assoc,Category.assoc,Category.assoc]
    change spMap r ≫ P.curve.fromSpecStalk x ≫ P.p ≫ P.η = _
    have pb : P.q ≫ P.g = P.p ≫ P.η := CategoryTheory.Limits.pullback.condition
    erw [← pb,← Category.assoc (P.curve.fromSpecStalk x),← Category.assoc,eq,
      Category.assoc,P.agree,← Category.assoc,specComp]
  have frac := parameterFraction tr
  have h : r.comp (action P x) = algebraMap (E f) K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono P.chart).mp same))
  exact DFunLike.congr_fun h c

/-- Lift into the actual stalk using its injective map to the plane field. -/
theorem liftInto {A : Type} [CommRing A] (x : y.G.X) (r : A →+* K)
    (le : ∀ a, r a ∈ (atField y x).range) :
    ∃ b : A →+* O x, (atField y x).comp b = r := by
  let e := RingEquiv.ofBijective (atField y x).rangeRestrict
    ⟨fun _ _ h => atField_inj y _ (congrArg Subtype.val h),fun a => by
      obtain ⟨b,hb⟩ := a.property; exact ⟨b,Subtype.ext hb⟩⟩
  let k := r.codRestrict (atField y x).range le
  exact ⟨e.symm.toRingHom.comp k,RingHom.ext fun a =>
    congrArg Subtype.val (e.apply_symm_apply (k a))⟩

theorem outside (x : y.G.X) (hx : x ∈ infinitySet y) :
    ∃ i, inc (MvPolynomial.X i) ∉ (atField y x).range := by
  by_contra! h
  have all (Q : R) : inc Q ∈ (atField y x).range := by
    induction Q using MvPolynomial.induction_on with
    | C q =>
      exact ⟨constantAt y x q,DFunLike.congr_fun (RingHom.ext_rat
        ((atField y x).comp (constantAt y x)) (inc.comp MvPolynomial.C)) q⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha => rw [map_mul]; exact mul_mem ha (h i)
  obtain ⟨b,hb⟩ := liftInto y x inc all
  have dom := dominant (atField y x) (atField_inj y x)
  have e : y.G.X.fromSpecStalk x = spMap b ≫ y.G.base.ι := by
    apply ext_of_isDominant_of_isSeparated y.G.π (ratUnique _ _) (spMap (atField y x))
    erw [genericMap,← Category.assoc,specComp,hb]
    rfl
  exact hx ⟨spMap b (IsLocalRing.closedPoint (O x)),
    (congrArg (fun m : sp (O x) ⟶ y.G.X => m (IsLocalRing.closedPoint (O x))) e.symm).trans
      Scheme.fromSpecStalk_closedPoint⟩

include tr in
/-- A comparison of the two local subrings forces a specialization.
On closed points of the generic curve it forces equality. -/
theorem distinguish (x w : Mark P)
    (le : (atField z.y (P.q x.val)).range ≤ (atField z.y (P.q w.val)).range) :
    x = w := by
  let a : z.y.G.X := P.q x.val
  let b : z.y.G.X := P.q w.val
  obtain ⟨u,hu⟩ := liftInto z.y b (atField z.y a) (fun r => le ⟨r,rfl⟩)
  have dom := dominant (atField z.y b) (atField_inj z.y b)
  have e : z.y.G.X.fromSpecStalk b = spMap u ≫ z.y.G.X.fromSpecStalk a := by
    apply ext_of_isDominant_of_isSeparated z.y.G.π (ratUnique _ _) (spMap (atField z.y b))
    rw [← Category.assoc (spMap (atField z.y b)) (spMap u),specComp,hu,genericMap,genericMap]
  have sp : b ⤳ a := by
    change b ∈ {v | v ⤳ a}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨spMap u (IsLocalRing.closedPoint (O b)),
      (congrArg (fun g : sp (O b) ⟶ z.y.G.X => g (IsLocalRing.closedPoint (O b))) e.symm).trans
        Scheme.fromSpecStalk_closedPoint⟩
  have := P.embedding tr
  have sp' : w.val ⤳ x.val := P.q.isEmbedding.isInducing.specializes_iff.mp sp
  exact Subtype.ext (Set.mem_singleton_iff.mp
    (sp'.mem_closed (P.closed tr w.val w.property) (Set.mem_singleton _)))

include tr in
theorem above (x : z.y.G.X) (hx : x ∈ infinitySet z.y)
    (h : ∀ c : E f, c.val ∈ (atField z.y x).range) :
    ∃ a : Mark P, P.q a.val = x := by
  obtain ⟨b,hb⟩ := liftInto z.y x (algebraMap (E f) K) h
  have dom := dominant (atField z.y x) (atField_inj z.y x)
  have e : z.y.G.X.fromSpecStalk x ≫ P.g = spMap b ≫ P.η := by
    apply ext_of_isDominant_of_isSeparated P.π (ratUnique _ _) (spMap (atField z.y x))
    erw [← Category.assoc,genericMap,Category.assoc,P.agree,
      ← Category.assoc (spMap (atField z.y x)),specComp,hb]
    unfold Extension.η
    rw [← Category.assoc,← Category.assoc (spMap (algebraMap (E f) K)),specComp,specComp]
    rfl
  let s := IsLocalRing.closedPoint (O x)
  have he : P.g x = P.η (spMap b s) := by
    have H := congrArg (fun m : sp (O x) ⟶ P.T => m s) e
    exact (congrArg P.g Scheme.fromSpecStalk_closedPoint.symm).trans H
  obtain ⟨a,ha,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := P.g) (g := P.η) _ _ he
  change P.q a = x at ha
  have ha' : a ∈ (P.marks.support : Set P.curve) := by
    rw [P.support tr,P.image]
    exact fun h' => hx (ha ▸ (show P.q a ∈ Set.range z.y.G.base.ι from h'))
  exact ⟨⟨a,ha'⟩,ha⟩
end Centers


section Branches
variable (z : Reached T) (t : Trace z.y)
  (P : Extension z.fixed) (tr : Transcendental ℚ f)

include tr in
theorem component (x : Mark P) : ∃! i : Branch z.y, P.q x.val = eta z.y i := by
  have h : x.val ∈ (P.marks.support : Set P.curve) := x.property
  rw [P.support tr,P.image] at h
  obtain ⟨i,hi⟩ := (branchCover z.y _).mp (show P.q x.val ∈ infinitySet z.y from h)
  have eq : IsGenericPoint (P.q x.val) (locus z.y i) :=
    branchGeneric z.y i _ hi (P.notClosed tr x.val)
  refine ⟨i,eq.eq (R27Terminal63.Components.generic z.y i),fun j hj => ?_⟩
  by_contra ne
  apply distinct z.y ne
  have gj := R27Terminal63.Components.generic z.y j
  rw [← show closure {eta z.y j} = locus z.y j from gj,← hj]
  exact (show closure {P.q x.val} = locus z.y i from eq).le

def idx (x : Mark P) := Classical.choose (component z P tr x).exists

theorem centerEq (x : Mark P) : P.q x.val = eta z.y (idx z P tr x) :=
  Classical.choose_spec (component z P tr x).exists

def placeAt (x : Mark P) := (boundary z.y t).v (idx z P tr x)

theorem ringEq (x : Mark P) :
    (placeAt z t P tr x).R = (atField z.y (P.q x.val)).range := by
  rw [centerEq]
  exact (alignment z.y t (idx z P tr x)).1

def center (x : Mark P) : O (P.q x.val) ≃+* ↥(placeAt z t P tr x).R :=
  RingEquiv.ofBijective ((atField z.y (P.q x.val)).codRestrict (placeAt z t P tr x).R
    fun r => by rw [ringEq]; exact ⟨r,rfl⟩)
    ⟨fun _ _ h => atField_inj z.y _ (congrArg Subtype.val h),fun a => by
      have h := (ringEq z t P tr x).le a.property
      obtain ⟨b,hb⟩ := h
      exact ⟨b,Subtype.ext hb⟩⟩
end Branches

section Frames
open R27Line65 (gcut gsmul cutM)
open R27Intersection68.Ratio (region genSection)
variable (z : Reached T)

/-- An honest frame at the anchor, and a frame through every point. -/
structure Atlas where
  C : Net z.y.G.X
  s : ∀ i : C.I, Γ(z.fixed.bundle,C.U i)
  coords : ∀ i x hx, z.fixed.C.frames.basis x (germ _ (s i) x hx) = C.f i x
  plane : planeU z.y ≤ C.U C.o
  anchor : ∀ x (h : x ∈ C.U C.o) (h' : x ∈ region z.fixed),
    germ _ (s C.o) x h = germ _ (genSection z.fixed) x h'

theorem anchored : Nonempty (Atlas z) := by
  let M := z.fixed.bundle
  let F := z.fixed.C.frames
  let a := F.basis
  let S := z.fixed.G.X
  let U : Option S → S.Opens := fun i => i.elim (region z.fixed) F.U
  let s : ∀ i, Γ(M,U i) := fun i => match i with
    | none => genSection z.fixed
    | some x => F.t x
  have gen (i : Option S) (x : S) (h : x ∈ U i) :
      OAI.NumberTheory.Vojta.Generates M (s i) x h := by
    cases i with
    | none => exact z.fixed.C.whole.baseChange x h
    | some y => exact F.gen y x h
  let w (i : Option S) (x : S) := if hx : x ∈ U i then a x (germ M (s i) x hx) else 1
  have eq (i : Option S) (x : S) (h : x ∈ U i) : a x (germ M (s i) x h) = w i x := by
    simp only [w,dite_eq_left h]
  have unit (i : Option S) (x : S) (h : x ∈ U i) : IsUnit (w i x) := by
    rw [← eq i x h]; exact (coordUnit a _ _ _).mp (gen i x h)
  have change (i j : Option S) : ∃ r : Γ(S,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
      w i x = atO _ x h r * w j x := by
    let V := U i ⊓ U j
    let v (x : ↥V) := w i x.val * Ring.inverse (w j x.val)
    suffices sol : ∃ r : Γ(S,V), ∀ x (h : x ∈ V), atO V x h r = v ⟨x,h⟩ by
      obtain ⟨r,hr⟩ := sol
      refine ⟨r,fun x h => ?_⟩
      rw [hr]; dsimp only [v]
      rw [mul_assoc,Ring.inverse_mul_cancel _ (unit j x h.2),mul_one]
    apply realizeFunctions v
    rintro ⟨x,hx⟩
    obtain ⟨W,k,l,hw,r,hr⟩ := spreadScalar M (s j) (s i) x hx.2 hx.1 (gen j x hx.2)
    refine ⟨W,le_inf l k,hw,r,fun y h => ?_⟩
    have H : w i y = atO W y h r * w j y := by
      rw [← eq i y (l h),← eq j y (k h),← gcut M l y h,← gcut M k y h]
      change cutM M l (s i) = r • cutM M k (s j) at hr
      erw [hr,gsmul,map_smul,smul_eq_mul]
    dsimp only [v]
    rw [H,mul_assoc,Ring.mul_inverse_cancel _ (unit j y (k h)),mul_one]
  let D : Net S := ⟨Option S,U,none,fun x => ⟨some x,F.mem x⟩,w,unit,change⟩
  refine ⟨D,s,eq,?_,fun _ _ _ => rfl⟩
  rintro _ ⟨x,_,rfl⟩
  exact R27Intersection68.Ratio.inside z.fixed x

variable (A : Atlas z)

def powers := fromFrames z.y A.C z.fixed.bundle z.fixed.C.frames.basis A.s A.coords
  z.fixed.C.equations.tensor

/-- Compare the two readings by the very same germ at every rational
pair. Neither a choice of terminal labels nor a coordinate change survives. -/
theorem sameRead (m : ℕ) (u : Sec z.fixed m) :
    readLog z.y A.C A.plane (powers z A) m u = read z.fixed m u := by
  let Y := z.fixed
  let C : Net z.fixed.G.X := A.C
  let V : z.fixed.G.X.Opens := planeU z.y
  let s : (C.pow m).M V := Seat59.cut _ V (((powers z A) m).hom.app ⊤ u)
  let a := EndCharts64.coord z.y C A.plane m s
  have eq : (C.pow m).times C.o A.plane a = s :=
    (EndCharts64.coord z.y C A.plane m).symm_apply_apply _
  apply MvPolynomial.funext
  intro w
  let q := (algebraMap ℚ Seat56.ground).comp (MvPolynomial.eval w)
  let p : Pt Y.G.π Seat56.ground := ⟨spMap q ≫ Y.G.base.ι,ratUnique _ _⟩
  let x : z.fixed.G.X := supp p.val
  have hx : x ∈ V := ⟨_,trivial,rfl⟩
  obtain ⟨c,hc,ev⟩ := Y.C.equations.affine m u p q rfl
  let B := Classical.choice (Y.C.equations.tensor.powers Y.C.frames.basis m)
  have h := Y.C.whole.inside p q rfl
  have he : C.f C.o x = Y.C.frames.basis x (germ _ (genSection Y) x h) :=
    (A.coords _ _ (A.plane hx)).symm.trans (congrArg (Y.C.frames.basis x) (A.anchor x _ h))
  have val : atO V x hx a * (C.f C.o x)^m = B.β x (germ _ u x trivial) :=
    congrArg (fun v : (C.pow m).M V => v.val ⟨x,hx⟩) eq
  have cEq : atO V x hx a = c := by
    apply ((C.unit C.o x (A.plane hx)).pow m).mul_left_inj.mp
    exact val.trans ((congrArg (B.β x) hc).trans (by
      erw [map_smul,smul_eq_mul,B.pure,he]))
  apply (algebraMap ℚ Seat56.ground).injective
  exact (planeEval Y.G.base.ι p.val q rfl hx a).symm.trans
    ((congrArg (Scheme.stalkClosedPointTo p.val).hom cEq).trans ev)
end Frames


section Tests
variable (z : Reached T) (t : Trace z.y) (A : Atlas z)

/-- A new presentation of the very same submodules, for all m, including m=0. -/
def orders : SectionOrders z.fixed where
  I := Branch z.y
  fin := branchFinite z.y
  v := (boundary z.y t).v
  a := readings z.y A.C t
  regular := by
    intro m Q
    let W := chartSystem z.y A.C A.plane t (tests z.y t A.C A.plane (alignment z.y t)) (powers z A)
    refine Iff.trans ?_ (W.image m Q)
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s,sameRead z A m s⟩
    rintro ⟨s,rfl⟩
    exact ⟨s,(sameRead z A m s).symm⟩

variable (P : Extension z.fixed) (tr : Transcendental ℚ f)

def marks : LocalMarks P tr where
  v := placeAt z t P tr
  a x := readings z.y A.C t (idx z P tr x)
  norm x := (alignment z.y t (idx z P tr x)).2
  center := center z t P tr
  base x := preserves z P tr x.val
  nonzero x := all_ne z.y A.C A.plane t (idx z P tr x)
  outside x := by
    have h : x.val ∈ (P.marks.support : Set P.curve) := x.property
    rw [P.support tr,P.image] at h
    rw [ringEq]; exact outside z.y _ h

theorem markedFrame (x : Mark P) :
    ((marks z t A P tr).v x).R = (atField z.y (P.q x.val)).range ∧
    (marks z t A P tr).a x = b z.y A.C (indexAt z.y A.C (P.q x.val)) := by
  refine ⟨ringEq z t P tr x,?_⟩
  rw [centerEq z P tr x]; rfl

theorem regularAt (m : ℕ) (Q : R) (q : Q ∈ z.fixed.adj.W m) (x : Mark P) :
    inc Q * (marks z t A P tr).a x ^ m ∈ ((marks z t A P tr).v x).R :=
  ((orders z t A).regular m Q).mp q (idx z P tr x)

theorem allOver (i : Branch z.y) (h : ∀ c : E f, c.val ∈ ((boundary z.y t).v i).R) :
    ∃ x : Mark P, P.q x.val = eta z.y i ∧
      ((marks z t A P tr).v x).R = ((boundary z.y t).v i).R ∧
      (marks z t A P tr).a x = readings z.y A.C t i := by
  have inf := (branchCover z.y (eta z.y i)).mpr ⟨i,(R27Terminal63.Components.generic z.y i).mem⟩
  obtain ⟨x,hx⟩ := above z P tr _ inf fun c => (alignment z.y t i).1.le (h c)
  have e := (component z P tr x).unique (centerEq z P tr x) hx
  refine ⟨x,hx,?_,?_⟩
  · exact congrArg (fun k => ((boundary z.y t).v k).R) e
  exact congrArg (readings z.y A.C t) e

theorem testAt (hd : 0 < f.totalDegree) (nr : ¬RigidPole z.fixed) :
    (marks z t A P tr).LocalTest := by
  obtain ⟨m,hm,Q,q,nq⟩ := (active z.fixed hd nr).2
  refine ⟨⟨m,Q,hm,nq,q,regularAt z t A P tr m Q q⟩,orders z t A,fun i hi => ?_⟩
  have h := fixedOverBase (orders z t A) hd nr i hi
  obtain ⟨x,_,le,eq⟩ := allOver z t A P tr i (baseRegular _ _ h)
  refine ⟨x,le.le,?_⟩
  change readings z.y A.C t i / (marks z t A P tr).a x ∈ _
  rw [← eq,div_self ((marks z t A P tr).nonzero x)]
  exact one_mem _
end Tests


section Patches
open scoped TensorProduct
variable (Y : Seat59.Fixed f)

/-- The two sections arise in the same W, and differ by the actual pencil. -/
theorem motion (hd : 0 < f.totalDegree) (nr : ¬RigidPole Y) : Moving Y := by
  obtain ⟨m,Q,hm,nq,q,g⟩ := (active Y hd nr).1
  let a : Y.adj.W m := ⟨g0 Y * Q,g⟩
  let b : Y.adj.W m := ⟨Q,q⟩
  have li : LinearIndependent ℚ ![a,b] := by
    apply linearIndependent_fin2.mpr
    refine ⟨fun e => nq (congrArg Subtype.val e),fun c e => ?_⟩
    have r : c • Q = g0 Y * Q := congrArg Subtype.val e
    rw [MvPolynomial.smul_eq_C_mul] at r
    have eq := congrArg MvPolynomial.totalDegree (mul_right_cancel₀ nq r)
    rw [MvPolynomial.totalDegree_C,R27Terminal63.degreeShift] at eq
    omega
  let _ := globals Y.G.π (tensorPow Y.bundle m)
  let _ := R27Real66.fixedFinite Y m
  let _ := Module.Finite.of_injective (Y.adj.extend m).toLinearMap (Y.adj.extend m).injective
  have h := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact ⟨m,hm,h⟩

/-- One finite affine cover of this surface, shared by both complex vectors.
The independent pair lives in the kernel of the actual overlap difference. -/
theorem patch (move : Moving Y) : PatchPair Y := by
  obtain ⟨m,hm,h⟩ := move
  have := QuasiCompact.compactSpace_of_compactSpace Y.G.π
  obtain ⟨s,hs⟩ := R27Tail65.finiteCover (fun V : Y.G.X.affineOpens => V.val)
    Y.G.X.isBasis_affineOpens.isOpenCover.exists_mem
  let U : ↥s → Y.G.X.Opens := fun i => i.val.val
  have cover : iSup U = ⊤ := top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hs x)
  refine ⟨m,hm,↥s,inferInstance,U,cover,fun i => i.val.property,?_⟩
  let _ := blocksQ Y.G.π (logPower Y m) U
  let _ := doubleQ Y.G.π (logPower Y m) U
  obtain ⟨F,inj,ex,_⟩ := comparePatches Y m U cover
  let _ := globals Y.G.π (tensorPow Y.bundle m)
  let _ := R27Real66.fixedFinite Y m
  let _ := Module.Finite.of_injective (Y.adj.extend m).toLinearMap (Y.adj.extend m).injective
  let V := ℂ ⊗[ℚ] ↥(Y.adj.W m)
  have ge : 2 ≤ Module.finrank ℂ V := by rw [Module.finrank_baseChange]; exact h
  let e := Fin.castLEEmb ge
  let B := Module.finBasis ℂ V
  exact ⟨F ∘ B ∘ e,(B.linearIndependent.comp e e.injective).map' F
    (LinearMap.ker_eq_bot.mpr inj),fun i => (ex _).mpr ⟨B (e i),rfl⟩⟩

theorem patchIff (hd : 0 < f.totalDegree) (comp : Composed Y) :
    PatchPair Y ↔ ¬RigidPole Y :=
  ⟨fun h => (movingPair Y hd comp (movingOfPatches h)).1,fun h => patch Y (motion Y hd h)⟩
end Patches


section Punctures
variable {f : R}
theorem oneOpen (hd : 2 < f.totalDegree) (reg : Regular f) :
    OneMark f ↔ RationalOpen f := by
  refine ⟨fun one => ?_,rationalMark⟩
  obtain ⟨e⟩ := oneMarkLine hd reg one
  let φ := (intoRat (k := E f)).comp e.toRingEquiv.toRingHom
  refine ⟨φ,(RatFunc.algebraMap_injective _).comp e.injective,fun c => ?_,fun w => ?_⟩
  · exact congrArg (intoRat (k := E f)) (e.commutes c)
  rw [denominatorCriterion one_ne_zero]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨e z,0,by simp [φ]⟩
  rintro ⟨p,n,rfl⟩
  exact ⟨e.symm p,by simp [φ]⟩

theorem twoOpen : SplitMarks f ↔ TwoOpen f := by
  refine ⟨fun split => ?_,fun h => (twoMarks h).resolve_right (noQuadraticOpen _)⟩
  obtain ⟨u,base⟩ := splitLaurent split
  obtain ⟨e,inj,ep,range⟩ := laurentImage
  refine ⟨e.comp u.toRingHom,inj.comp u.injective,fun p => ?_,.inl fun w => ?_⟩
  · change e (u _) = _
    rw [base,← Polynomial.toLaurent_C,ep]
  rw [← range]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨u z,rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨u.symm z,congrArg e (u.apply_symm_apply z)⟩
end Punctures


namespace Poles
open Module (finrank)
open MvPolynomial (mem_restrictTotalDegree totalDegree)
open R27Plane65 (diagonal diagFinite)
variable {Y : Seat59.Fixed f} {P : Extension Y} {tr : Transcendental ℚ f} (d : LocalMarks P tr)
local notation "F" => E f
local notation "L" => R27Pencil59.K

abbrev ord (x : Mark P) := (d.v x).v
abbrev size (x : Mark P) := poleSize (d.v x)
abbrev St (x : Mark P) : StalkAt P x (d.v x) :=
  ⟨(P.localIso tr x.val).symm.trans (d.center x),d.base x⟩

/-- Zero is in every filtration step. -/
def step (x : Mark P) (k : ℤ) : Submodule F L where
  carrier := {a | a = 0 ∨ k ≤ ord d x a}
  zero_mem' := .inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ _ at ha
    change b = 0 ∨ _ at hb
    change a+b = 0 ∨ _
    by_cases z : a = 0
    · rwa [z,zero_add]
    by_cases u : b = 0
    · rwa [u,add_zero]
    exact or_iff_not_imp_left.mpr fun ne =>
      (le_min (ha.resolve_left z) (hb.resolve_left u)).trans ((d.v x).sum z u ne)
  smul_mem' := by
    intro c a ha
    change c.val * a = 0 ∨ k ≤ (d.v x).v (c.val * a)
    by_cases z : c.val = 0
    · exact .inl (by rw [z,zero_mul])
    by_cases u : a = 0
    · exact .inl (by rw [u,mul_zero])
    right
    rw [(d.v x).product z u,(St d x).trivial c z,zero_add]
    exact Or.resolve_left ha u

theorem avoid [Fintype (Mark P)] (a : L) :
    ∃ c : ℚ, ∀ x : Mark P, a + inc (MvPolynomial.C c) ≠ 0 ∧
      ord d x (a + inc (MvPolynomial.C c)) ≤ 0 := by
  let bad (x : Mark P) := {c : ℚ | a + inc (MvPolynomial.C c) ∈ step d x 1}
  have small (x) : (bad x).Finite := by
    apply Set.Subsingleton.finite
    intro c hc b hb
    by_contra ne
    have h := (step d x 1).sub_mem hc hb
    rw [add_sub_add_left_eq_sub,← map_sub,← map_sub] at h
    have k := sub_ne_zero.mpr ne
    have ge : 1 ≤ (d.v x).v (inc (MvPolynomial.C (c-b))) :=
      Or.resolve_left h (Seat59.inc_ne (MvPolynomial.C_ne_zero.mpr k))
    rw [(d.v x).constant _ k] at ge
    omega
  obtain ⟨c,hc⟩ := (Set.finite_iUnion small).exists_notMem
  refine ⟨c,fun x => ?_⟩
  have h : a + inc (MvPolynomial.C c) ∉ step d x 1 :=
    fun h => hc (Set.mem_iUnion.mpr ⟨x,h⟩)
  exact ⟨fun z => h (Or.inl z),le_of_not_gt fun g => h (Or.inr g)⟩

variable [Fintype (Mark P)]
def Separate : Prop := ∀ x y, (d.v x).R ≤ (d.v y).R → x = y

/-- A separator regular everywhere on the finite set, invertible at x
and vanishing at every other mark. Only finitely many rational translates
must be avoided, including when the residue field is not rational. -/
theorem separator (sep : Separate d) (x : Mark P) :
    ∃ w : L, w ≠ 0 ∧ ord d x w = 0 ∧ ∀ y, y ≠ x → 1 ≤ ord d y w := by
  have single (y : Mark P) (h : y ≠ x) :
      ∃ b : L, b ≠ 0 ∧ ord d x b = 0 ∧ 1 ≤ ord d y b ∧ ∀ i, 0 ≤ ord d i b := by
    have ne : ¬ (d.v x).R ≤ (d.v y).R := fun le => h (sep x y le).symm
    obtain ⟨a,ax,ay⟩ := Set.not_subset.mp (show ¬ (↑(d.v x).R : Set L) ⊆ ↑(d.v y).R from ne)
    obtain ⟨c,hc⟩ := avoid d a
    let b := a + inc (MvPolynomial.C c)
    have nb : b ≠ 0 := (hc x).1
    have cn (i) : inc (MvPolynomial.C c) ∈ (d.v i).R := by
      by_cases z : c = 0
      · simp [z]
      exact ((d.v i).regular _).mpr (.inr ((d.v i).constant c z).ge)
    have rx : b ∈ (d.v x).R := add_mem ax (cn x)
    have ry : b ∉ (d.v y).R := fun k => ay (by simpa [b] using sub_mem k (cn y))
    have inv (i) : ord d i b⁻¹ = -ord d i b := by
      have e := (d.v i).product (inv_ne_zero nb) nb
      rw [inv_mul_cancel₀ nb,(d.v i).one] at e
      exact eq_neg_of_add_eq_zero_left e.symm
    refine ⟨b⁻¹,inv_ne_zero nb,?_,?_,fun i => (inv i).symm ▸ neg_nonneg.mpr (hc i).2⟩
    · rw [inv,le_antisymm (show ord d x b ≤ 0 from (hc x).2)
        ((((d.v x).regular b).mp rx).resolve_left nb),neg_zero]
    rw [inv]
    exact neg_pos.mpr (lt_of_not_ge (fun ge => ry (((d.v y).regular _).mpr (.inr ge))))
  suffices aux : ∀ s : Finset (Mark P), ∃ w : L, w ≠ 0 ∧ ord d x w = 0 ∧
      (∀ i, 0 ≤ ord d i w) ∧ ∀ i ∈ s, i ≠ x → 1 ≤ ord d i w by
    obtain ⟨w,nw,wx,_,wh⟩ := aux Finset.univ
    exact ⟨w,nw,wx,fun i => wh i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,(d.v x).one,fun i => (d.v i).one.ge,by simp⟩
  | @insert y s _ ih =>
    obtain ⟨w,nw,wx,non,pos⟩ := ih
    by_cases eq : y = x
    · refine ⟨w,nw,wx,non,fun i hi ne => pos i ?_ ne⟩
      exact (Finset.mem_insert.mp hi).resolve_left (fun e => ne (e.trans eq))
    obtain ⟨b,nb,bx,by',bn⟩ := single y eq
    have mul (i) : ord d i (w*b) = ord d i w + ord d i b := (d.v i).product nw nb
    refine ⟨w*b,mul_ne_zero nw nb,by rw [mul,wx,bx,add_zero],
      fun i => (mul i).symm ▸ add_nonneg (non i) (bn i),fun i hi ne => ?_⟩
    rw [mul]
    rcases Finset.mem_insert.mp hi with rfl|mem
    · exact by'.trans (le_add_of_nonneg_left (non _))
    exact (pos i mem ne).trans (le_add_of_nonneg_right (bn i))


abbrev Block (x : Mark P) := Fin (weight P x) → E f

omit [Fintype (Mark P)] in
theorem liftResidue (x : Mark P) :
    ∃ s : Block x →ₗ[F] L, ∀ u, u ≠ 0 → s u ≠ 0 ∧ ord d x (s u) = 0 := by
  let _ := (P.residueMap x.val).toAlgebra
  let _ := (action P x.val).toAlgebra
  obtain ⟨fin,_,_⟩ := P.residueSplits tr x.val x.property
  let B := (P.curve.residueField x.val : Type)
  let red : O x.val →+* B := IsLocalRing.residue _
  let r : O x.val →ₗ[F] B :=
    { toFun := red
      map_add' := map_add _
      map_smul' := fun c a => by
        change red (action P x.val c * a) = P.residueMap x.val c * red a
        rw [map_mul]
        exact congrArg (· * red a) (DFunLike.congr_fun (induced P x.val) c) }
  let i := ((d.v x).R.subtype.comp (St d x).iso.toRingHom)
  let g : O x.val →ₗ[F] L :=
    { toFun := i
      map_add' := map_add _
      map_smul' := fun c a => by
        change i (action P x.val c * a) = c.val * i a
        rw [map_mul]; exact congrArg (· * i a) ((St d x).base c) }
  have sur : Function.Surjective r := IsLocalRing.residue_surjective
  obtain ⟨s,hs⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let e : B ≃ₗ[F] Block x := (Module.finBasis F B).equivFun
  refine ⟨g.comp (s.comp e.symm.toLinearMap),fun u nu => ?_⟩
  let a := s (e.symm u)
  have ra : r a ≠ 0 := by
    have eq : r a = e.symm u := DFunLike.congr_fun hs _
    rw [eq]; exact (map_ne_zero_iff _ e.symm.injective).mpr nu
  have unit : IsUnit a := by
    by_contra h
    exact ra ((IsLocalRing.residue_eq_zero_iff a).mpr h)
  have nz := (unit.map i).ne_zero
  refine ⟨nz,?_⟩
  have lo := (((d.v x).regular (i a)).mp ((St d x).iso a).property).resolve_left nz
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp unit
  have reg : 1 / i a ∈ (d.v x).R := by
    rw [show 1 / i a = i b from ((eq_div_iff nz).mpr
      (by rw [mul_comm,← map_mul,hb,map_one])).symm]
    exact ((St d x).iso b).property
  exact le_antisymm ((((d.v x).quotient one_ne_zero nz).mp reg).trans (d.v x).one.le) lo

abbrev LayerIndex := Σ x : Mark P, Fin (size d x)

/-- The multiplier is chosen once for the whole residue block and
makes it invisible at all other marks through their entire pole widths. -/
theorem blockMap (sep : Separate d) (j : LayerIndex d) :
    ∃ b : Block j.1 →ₗ[F] L,
      (∀ u, u ≠ 0 → b u ≠ 0 ∧ ord d j.1 (b u) = (j.2.val : ℤ)) ∧
      ∀ y, y ≠ j.1 → ∀ u, b u ∈ step d y (size d y) := by
  obtain ⟨s,hs⟩ := liftResidue d j.1
  obtain ⟨w,nw,wx,wy⟩ := separator d sep j.1
  obtain ⟨h,nh,oh⟩ := d.norm j.1
  let a := (LinearMap.mulLeft F (h^j.2.val)).comp s
  let B := Module.finBasis F (Block j.1)
  let need (p : Mark P × Fin (finrank F (Block j.1))) :=
    ((size d p.1 : ℤ) - ord d p.1 (a (B p.2))).toNat
  obtain ⟨N,hN⟩ := (Set.finite_range need).bddAbove
  let b := (LinearMap.mulLeft F (w^N)).comp a
  refine ⟨b,fun u nu => ?_,fun y ne u => ?_⟩
  · obtain ⟨n,v⟩ := hs u nu
    have hn := pow_ne_zero j.2.val nh
    have wn := pow_ne_zero N nw
    refine ⟨mul_ne_zero wn (mul_ne_zero hn n),?_⟩
    change (d.v j.1).v (w^N * (h^j.2.val * s u)) = _
    unfold ord at wx v
    rw [(d.v j.1).product wn (mul_ne_zero hn n),(d.v j.1).power nw,wx,
      (d.v j.1).product hn n,(d.v j.1).power nh,oh,v]
    ring
  rw [← B.sum_repr u,map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  apply Submodule.smul_mem
  by_cases z : a (B k) = 0
  · change w^N * a (B k) ∈ _
    rw [z,mul_zero]; exact zero_mem _
  apply Or.inr
  change _ ≤ (d.v y).v (w^N * a (B k))
  rw [(d.v y).product (pow_ne_zero _ nw) z,(d.v y).power nw]
  have cap : ((size d y : ℤ) - ord d y (a (B k))).toNat ≤ N :=
    hN (Set.mem_range_self (y,k))
  have g := mul_le_mul_of_nonneg_left (wy y ne) (Int.natCast_nonneg N)
  unfold ord at *
  omega


abbrev axis (i : Fin 2) := inc (MvPolynomial.X i)

omit [Fintype (Mark P)] in
theorem axes (x : Mark P) : (∀ i, -(size d x : ℤ) ≤ ord d x (axis i)) ∧
    ∃ j, ord d x (axis j) = -(size d x : ℤ) := by
  obtain ⟨i,h⟩ := d.outside x
  have neg : ord d x (axis i) < 0 :=
    lt_of_not_ge fun a => h (((d.v x).regular _).mpr (.inr a))
  unfold size poleSize ord axis at *
  constructor
  · intro j; fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega
  by_cases a : (d.v x).v (axis 0) ≤ (d.v x).v (axis 1)
  · refine ⟨0,?_⟩
    unfold axis at a
    fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at neg <;> omega
  refine ⟨1,?_⟩
  unfold axis at a
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at neg <;> omega

abbrev Index (n : ℕ) := Fin n × LayerIndex d
abbrev Input (n : ℕ) := ∀ j : Index d n, Block j.2.1

variable (b : (j : LayerIndex d) → (Block j.1 →ₗ[E f] R27Pencil59.K)) (a : Mark P → Fin 2)

def term (n : ℕ) (j : Index d n) : Block j.2.1 →ₗ[F] L :=
  (LinearMap.mulLeft F (axis (a j.2.1) ^ j.1.val)).comp (b j.2)

def expand (n : ℕ) : Input d n →ₗ[F] L :=
  LinearMap.lsum F (fun j : Index d n => Block j.2.1) F (term d b a n)

/-- The leading term at a chosen mark uses the largest power occurring
anywhere and the first nonzero residue layer at that power. -/
theorem independent
    (own : ∀ (j : LayerIndex d) (u : Block j.1), u ≠ 0 → b j u ≠ 0 ∧ ord d j.1 (b j u) = (j.2.val : ℤ))
    (away : ∀ (j : LayerIndex d) (y : Mark P), y ≠ j.1 → ∀ u : Block j.1, b j u ∈ step d y (size d y))
    (lead : ∀ x, ord d x (axis (a x)) = -(size d x : ℤ))
    (n : ℕ) : Function.Injective (expand d b a n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  simp only [expand,LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply] at hu
  by_contra fail
  let s := Finset.univ.filter fun i => u i ≠ 0
  have nz : s.Nonempty := by
    by_contra empty
    exact fail (funext fun j => Classical.byContradiction fun h => empty ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩⟩)
  obtain ⟨k,hk,mx⟩ := s.exists_max_image (fun i => i.1.val) nz
  let t := s.filter fun j => j.1.val = k.1.val
  obtain ⟨i,hi,mn⟩ := t.exists_min_image (fun i => i.2.2.val) ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨is,ie⟩ := Finset.mem_filter.mp hi
  have ui := (Finset.mem_filter.mp is).2
  let x := i.2.1
  let p := size d x
  let l : ℤ := i.2.2.val - (i.1.val : ℤ)*p
  let w (j : Index d n) := term d b a n j (u j)
  have val (j : Index d n) (h : u j ≠ 0) : w j ≠ 0 ∧
      ord d x (w j) = (j.1.val : ℤ)*ord d x (axis (a j.2.1)) + ord d x (b j.2 (u j)) := by
    have na : axis (a j.2.1) ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
    have nb := (own _ _ h).1
    change axis _ ^ _ * b _ _ ≠ 0 ∧ (d.v x).v (axis _ ^ _ * b _ _) = _
    rw [(d.v x).product (pow_ne_zero _ na) nb,(d.v x).power na]
    exact ⟨mul_ne_zero (pow_ne_zero _ na) nb,rfl⟩
  have vi : ord d x (w i) = l := by
    rw [(val i ui).2,show ord d x (axis (a i.2.1)) = _ from lead x,
      show ord d x (b i.2 (u i)) = _ from (own _ _ ui).2]
    simp only [l,p,mul_neg,sub_eq_neg_add]
  have high : ∑ j ∈ Finset.univ.erase i, w j ∈ step d x (l+1) := by
    apply Submodule.sum_mem
    intro j hj
    by_cases zj : u j = 0
    · rw [show w j = 0 from by unfold w; rw [zj,map_zero]]
      exact zero_mem _
    have js : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zj⟩
    have le : j.1.val ≤ i.1.val := (mx j js).trans ie.ge
    have bound : -(p : ℤ) ≤ ord d x (axis (a j.2.1)) := (axes d x).1 _
    have base := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg j.1.val)
    rw [mul_neg] at base
    have rho : (i.2.2.val : ℤ) < p := by exact_mod_cast i.2.2.isLt
    have lt (e : j.1.val = i.1.val) (same : x = j.2.1) : i.2.2.val < j.2.2.val := by
      refine lt_of_le_of_ne (mn j (Finset.mem_filter.mpr ⟨js,e.trans ie⟩)) (fun r => ?_)
      apply (Finset.mem_erase.mp hj).1
      apply Prod.ext (Fin.ext e)
      have he {l k : ℕ} (p : Fin l) (q : Fin k) (e : l = k) (v : p.val = q.val) : HEq p q := by
        subst k
        exact heq_of_eq (Fin.ext v)
      exact Sigma.ext same.symm (he _ _ (congrArg (size d) same.symm) r.symm)
    apply Or.inr
    rw [(val j zj).2]
    unfold l
    have mul := mul_le_mul_of_nonneg_right (show (j.1.val : ℤ) ≤ i.1.val by exact_mod_cast le)
      (Int.natCast_nonneg p)
    by_cases same : x = j.2.1
    · have ob : ord d x (b j.2 (u j)) = (j.2.2.val : ℤ) := by
        rw [same]; exact (own _ _ zj).2
      rcases le.eq_or_lt with eq|less
      · have := lt eq same
        omega
      have step' := mul_le_mul_of_nonneg_right (show (j.1.val : ℤ)+1 ≤ i.1.val by omega)
        (Int.natCast_nonneg p)
      rw [add_mul,one_mul] at step'
      omega
    have other : (p : ℤ) ≤ ord d x (b j.2 (u j)) :=
      Or.resolve_left (away j.2 x same _) (own _ _ zj).1
    omega
  have sum : w i + ∑ j ∈ Finset.univ.erase i, w j = 0 :=
    (Finset.add_sum_erase _ w (Finset.mem_univ i)).trans hu
  have mem : w i ∈ step d x (l+1) := (eq_neg_of_add_eq_zero_left sum).symm ▸
    (step d x _).neg_mem high
  have bad : l+1 ≤ ord d x (w i) := Or.resolve_left mem (val i ui).1
  omega


/-- Clear just the finitely many basis elements, before choosing n. -/
theorem commonDen :
    ∃ (Q : R) (k : ℕ), Q ≠ 0 ∧ ∀ (n : ℕ) (u : Input d n),
      inc Q * expand d b a n u ∈ genericWindow f (n+k) := by
  let B (j : LayerIndex d) := Module.finBasis F (Block j.1)
  let J := Σ j : LayerIndex d, Fin (finrank F (Block j.1))
  let g (j : J) := b j.1 (B j.1 j.2)
  obtain ⟨Q,hQ⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ g
  have den (j : J) : ∃ H : R, inc H = inc Q.val * g j := by
    obtain ⟨p,hp⟩ := hQ j (Finset.mem_univ j)
    exact ⟨p,hp.trans (Algebra.smul_def Q.val (g j))⟩
  choose H hH using den
  obtain ⟨k,hk⟩ := (Set.finite_range fun i => (H i).totalDegree).bddAbove
  refine ⟨Q.val,k,mem_nonZeroDivisors_iff_ne_zero.mp Q.property,fun n u => ?_⟩
  have basic (p : R) (hp : p.totalDegree ≤ n+k) : inc p ∈ genericWindow f (n+k) := by
    have le : (extend (E f) p).totalDegree ≤ n+k := by
      unfold extend totalDegree
      rw [MvPolynomial.support_map_of_injective p (algebraMap ℚ (E f)).injective]; exact hp
    refine ⟨⟨extend (E f) p,(mem_restrictTotalDegree _ _ _).mpr le⟩,?_⟩
    change toField f (R27Fibre60.evaluate f (extend (E f) p)) = _
    rw [evaluate_extend,toField_j]
  simp only [expand,LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  rw [← (B j.2).sum_repr (u j),map_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,mul_smul_comm]
  apply Submodule.smul_mem
  let l : J := ⟨j.2,i⟩
  change inc Q.val * (inc (MvPolynomial.X (a j.2.1)) ^ j.1.val * g l) ∈ _
  rw [mul_left_comm,← hH l,← map_pow,← map_mul]
  apply basic
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hk (Set.mem_range_self l)))
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  rw [MvPolynomial.totalDegree_X,mul_one]
  exact j.1.isLt.le

theorem lower (sep : Separate d) :
    ∃ k, ∀ n : ℕ, n * (∑ x, size d x * weight P x) ≤ finrank F (genericWindow f (n+k)) := by
  choose v hv using blockMap d sep
  choose c hc using fun x => (axes d x).2
  obtain ⟨Q,k,nq,h⟩ := commonDen d v c
  refine ⟨k,fun n => ?_⟩
  let U := expand d v c n
  let W := (LinearMap.mulLeft F (inc Q)).comp U
  let g := W.codRestrict (genericWindow f (n+k)) (h n)
  have inj := independent d v c (fun j => (hv j).1) (fun j => (hv j).2) hc n
  have gi : Function.Injective g := fun _ _ e => inj (mul_left_cancel₀ (Seat59.inc_ne nq)
    (show inc Q * U _ = inc Q * U _ from congrArg Subtype.val e))
  have bd := LinearMap.finrank_le_finrank_of_injective gi
  have eq : finrank F (Input d n) = n * ∑ x, size d x * weight P x := by
    unfold Input Index LayerIndex
    rw [Module.finrank_pi_fintype,Fintype.sum_prod_type]
    simp only [Fintype.sum_sigma,Block,Module.finrank_pi,Fintype.card_fin,Finset.sum_const,
      Finset.card_univ,smul_eq_mul]
  exact eq.symm.trans_le bd

/-- A window of degree N has dimension growth at most deg(f) per step
up to a constant. The kernel contains every multiple of f(X)-f of the
indicated degree. No rational point on the generic fibre enters. -/
theorem windowUp (k : Type) [Field k] (n : ℕ) :
    finrank k (window k (n+1)) ≤ finrank k (window k n) + (n+2) := by
  have change (m : ℕ) : finrank k (window k m) = finrank ℚ (R27Plane65.Bideg m) := by
    let _ := diagFinite m
    let _ := Fintype.ofFinite (diagonal m)
    exact (Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport k (diagonal m))).trans
      (Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℚ (diagonal m))).symm
  rw [change,change]; exact R27Plane65.rankStep n

theorem windowTop (k : Type) [Field k] (n r : ℕ) :
    finrank k (window k (n+r)) ≤ finrank k (window k n) + r*(n+r+2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc n r 1,Nat.succ_mul]
    have h := windowUp k (n+r)
    nlinarith

theorem upper (hd : 0 < f.totalDegree) (n : ℕ) :
    finrank F (genericWindow f (n+f.totalDegree)) ≤ f.totalDegree*(n+f.totalDegree+2) := by
  let r := f.totalDegree
  let g := extend (E f) f - MvPolynomial.C (param f Polynomial.X)
  have eq : (extend (E f) f).totalDegree = r := by
    unfold extend totalDegree
    rw [MvPolynomial.support_map_of_injective f (algebraMap ℚ (E f)).injective]; rfl
  have dg : g.totalDegree = r := by
    unfold g
    rw [sub_eq_add_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [eq,MvPolynomial.totalDegree_neg,MvPolynomial.totalDegree_C]; exact hd),eq]
  have ng : g ≠ 0 := by intro z; rw [z,MvPolynomial.totalDegree_zero] at dg; exact hd.ne dg
  let W := window F (n+r)
  let V := window F n
  let t := (genericLinear f).comp W.subtype
  let m := (LinearMap.mulLeft F g).comp V.subtype
  have mem (u : V) : m u ∈ W := by
    apply (mem_restrictTotalDegree _ _ _).mpr
    change (g*u.val).totalDegree ≤ n+r
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [dg,add_comm]
    exact Nat.add_le_add_right ((mem_restrictTotalDegree _ _ _).mp u.property) _
  let l := m.codRestrict W mem
  have ker (u : V) : l u ∈ LinearMap.ker t := by
    apply LinearMap.mem_ker.mpr
    change toField f (R27Fibre60.evaluate f (g*u.val)) = 0
    have zero : g*u.val ∈ RingHom.ker (R27Fibre60.evaluate f) := by
      rw [evaluationKernel,graph,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    rw [RingHom.mem_ker.mp zero,map_zero]
  let i := l.codRestrict (LinearMap.ker t) ker
  have inj : Function.Injective i := by
    intro u v e
    exact Subtype.ext (mul_left_cancel₀ ng (show g*u.val = g*v.val from
      congrArg (fun a : LinearMap.ker t => a.val.val) e))
  have bnd := LinearMap.finrank_le_finrank_of_injective inj
  have add := t.finrank_range_add_finrank_ker
  have cap := windowTop F n r
  change finrank F W ≤ finrank F V + r*(n+r+2) at cap
  change finrank F V ≤ finrank F (LinearMap.ker t) at bnd
  change finrank F (LinearMap.range t) ≤ r*(n+r+2)
  omega

theorem bound (hd : 0 < f.totalDegree) (sep : Separate d) :
    (∑ x, poleSize (d.v x) * weight P x) ≤ f.totalDegree := by
  obtain ⟨k,hk⟩ := lower d sep
  let r := f.totalDegree
  let n := r*(k+2)+1+r
  have e : n + k = (n+k-r)+f.totalDegree := by unfold n r; omega
  have cap := hk n
  rw [e] at cap
  have h := cap.trans (upper hd (n+k-r))
  rw [← e,add_assoc,mul_add] at h
  change (∑ x, size d x * weight P x) ≤ r
  by_contra! hi
  have step' := Nat.mul_le_mul_left n (show r+1 ≤ ∑ x, size d x * weight P x from hi)
  rw [mul_add,mul_one,mul_comm n r] at step'
  have big : r*(k+2) < n := by unfold n; omega
  change n * _ ≤ r*n + r*(k+2) at h
  omega
end Poles

section Proper
attribute [local instance high] ValuationRing.isLocalRing
variable (z : Reached T) (t : Trace z.y) (A : Atlas z) (P : Extension z.fixed)
  (tr : Transcendental ℚ f)

theorem separated : Poles.Separate (marks z t A P tr) := by
  intro x w le
  apply distinguish z P tr x w
  rwa [← (markedFrame z t A P tr x).1,← (markedFrame z t A P tr w).1]

include tr in
/-- A valuation of the plane field over E has a centre on the selected
generic fibre. Its ring contains the actual local subring at that centre. -/
theorem centreOver (V : ValuationSubring K) (base : ∀ c : E f, c.val ∈ V) :
    ∃ x : P.curve, ∀ r : O (P.q x), atField z.y (P.q x) r ∈ V := by
  let u := (algebraMap (E f) K).codRestrict V.toSubring base
  let g := spMap (toField f).toRingHom ≫ P.affine tr
  have eq : g ≫ P.p = spMap V.subtype ≫ spMap u := by
    rw [Category.assoc,P.affine_p,specComp,specComp]
    exact congrArg spMap (RingHom.ext (fun c => (toField f).commutes c))
  let sq : ValuativeCommSq P.p := ⟨V,K,g,spMap u,⟨eq⟩⟩
  have hc := P.proper.toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  let y : sp V ⟶ P.curve := sq.commSq.lift
  let h := y ≫ P.q
  have he : spMap V.subtype ≫ h = spMap inc ≫ z.y.G.base.ι := by
    rw [← Category.assoc,show spMap V.subtype ≫ y = g from sq.commSq.fac_left]
    unfold g
    erw [Category.assoc,P.affine_q,← Category.assoc,specComp]
    exact congrArg (fun k : R →+* K => spMap k ≫ z.y.G.base.ι)
      (RingHom.ext (toField_j f))
  let x := y (IsLocalRing.closedPoint V)
  let r := (Scheme.stalkClosedPointTo h).hom
  have comp : spMap (V.subtype.comp r) = spMap (atField z.y (P.q x)) := by
    apply (cancel_mono (z.fixed.G.X.fromSpecStalk (P.q x))).mp
    erw [genericMap,← specComp,Category.assoc]
    exact (congrArg (spMap V.subtype ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk h)).trans he
  have e : V.subtype.comp r = atField z.y (P.q x) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective comp)
  exact ⟨x,fun a => e ▸ (r a).property⟩

/-- Constancy on the generic affine plane is detected at exactly the
deleted closed points. No moving section or genus is needed. -/
theorem constantAtMarks (reg : Regular f) (w : K)
    (aff : w ∈ Set.range (toField f)) (ok : ∀ x, w ∈ ((marks z t A P tr).v x).R) :
    w ∈ IntermediateField.adjoin ℚ {inc f} := by
  let B := (IntermediateField.adjoin ℚ {inc f}).toSubfield.toSubring
  have ic : IsIntegrallyClosedIn B K := by
    constructor
    · exact B.subtype_injective
    intro a
    constructor
    · intro h
      exact ⟨⟨a,relativelyClosed reg a h.isAlgebraic⟩,rfl⟩
    rintro ⟨a,rfl⟩
    exact isIntegral_algebraMap
  by_contra bad
  obtain ⟨V,base,miss⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show w ∉ B from bad)
  obtain ⟨x,hx⟩ := centreOver z P tr V (fun c => base c.property)
  apply miss
  by_cases h : x ∈ (P.marks.support : Set P.curve)
  · have mem := ok ⟨x,h⟩
    rw [(markedFrame z t A P tr ⟨x,h⟩).1] at mem
    obtain ⟨a,rfl⟩ := mem
    exact hx a
  rw [P.support tr,P.image] at h
  have inside : P.q x ∈ planeU z.y := by
    obtain ⟨y,hy⟩ := not_not.mp h
    exact ⟨y,trivial,hy⟩
  have plane (a : R) : inc a ∈ V := by
    erw [← planeRead z.y,← atRead z.y (P.q x) _ inside]
    exact hx _
  obtain ⟨b,hb⟩ := aff
  obtain ⟨⟨p,k⟩,e⟩ := IsLocalization.surj (S f) b
  change b*j f k.val = j f p at e
  have he := congrArg (toField f) e
  rw [map_mul,hb,toField_j,toField_j] at he
  obtain ⟨mem,n⟩ := memS.mp k.property
  have inv : (inc k.val)⁻¹ ∈ V := base (show (inc k.val)⁻¹ ∈ B from
    (IntermediateField.adjoin ℚ {inc f}).inv_mem (memField mem))
  rw [← mul_inv_cancel_right₀ (Seat59.inc_ne n) w,he]
  exact V.toSubring.mul_mem (plane p) inv
end Proper

section Degree
open Module (finrank)
variable (z : Reached T) (t : Trace z.y) (A : Atlas z) (P : Extension z.fixed)
  (tr : Transcendental ℚ f)
local notation "d" => marks z t A P tr
local notation "D" => orders z t A
local notation "ι" => idx z P tr
local notation "F" => E f
theorem layerAt (x : Mark P) :
    ∃ l : Layer D (ι x) (weight P x),
      ((d).v x).v l.a = (poleSize ((d).v x) : ℤ) ∧ l.h ≠ 0 ∧ ((d).v x).v l.h = 1 := by
  obtain ⟨h,nh,o⟩ := (d).norm x
  obtain ⟨l,e,k⟩ := StalkAt.actualLayer D (ι x) (Poles.St d x) tr nh o _
    (coordinates ((d).v x) nh o)
  exact ⟨l,k,e.symm ▸ nh,e.symm ▸ o⟩

theorem polePos (x : Mark P) : 0 < poleSize ((d).v x) := by
  obtain ⟨i,hi⟩ := (d).outside x
  have u := (Poles.axes d x).1 i
  have h : ((d).v x).v (Poles.axis i) < 0 :=
    lt_of_not_ge (fun e => hi ((((d).v x).regular _).mpr (.inr e)))
  change -((poleSize ((d).v x)):ℤ) ≤ ((d).v x).v _ at u
  omega

variable [Fintype (Mark P)]

/-- A bound for an arbitrary simultaneous shift of the marked filtration.
Only one line of functions is allowed to survive at this shift. -/
theorem cost (hd : 0 < f.totalDegree) (n : ℕ) (r : Mark P → ℕ) (a : Mark P → K)
    (na : ∀ x, a x ≠ 0)
    (eq : ∀ x, ((d).v x).v (a x) + (r x:ℤ) = ((n+f.totalDegree:ℕ):ℤ)*poleSize ((d).v x))
    (u : K) (line : ∀ w ∈ Set.range (toField f), (∀ x, w * a x ∈ ((d).v x).R) →
      ∃ c : E f, w = c • u) :
    f.totalDegree*(n+2) ≤ (∑ x, r x * weight P x) + 1 := by
  choose l hl using layerAt z t A P tr
  let V := genericWindow f (n+f.totalDegree)
  let W := (x : Mark P) → Fin (r x) → Fin (weight P x) → F
  let φ : V →ₗ[F] W := LinearMap.pi fun x => LinearMap.pi fun j =>
    (l x).residue.comp ((LinearMap.mulRight F (a x * (l x).h^(j.val+1))).comp V.subtype)
  have test (w : V) (h : w ∈ LinearMap.ker φ) (x : Mark P) :
      w.val * a x ∈ ((d).v x).R := by
    obtain ⟨da,nh,oh⟩ := hl x
    apply peel (l x) _ (r x)
    · have reg := windowOrder D (ι x) (StalkAt.horizontal (Poles.St d x))
        _ (l x).reg (l x).coords _ _ w.property
      have b : a x * (l x).h^(r x) / (l x).a^(n+f.totalDegree) ∈ ((d).v x).R := by
        let v := (d).v x
        rw [v.quotient (mul_ne_zero (na x) (pow_ne_zero _ nh)) (pow_ne_zero _ (l x).na),
          v.product (na x) (pow_ne_zero _ nh),v.power nh,v.power (l x).na,oh,da,mul_one]
        exact (eq x).symm.le
      have m := mul_mem reg b
      rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (l x).na)] at m
      rwa [mul_assoc]
    intro j hj
    rw [mul_assoc]
    exact congrFun (congrFun (LinearMap.mem_ker.mp h) x) (⟨j,hj⟩ : Fin (r x))
  have bound : finrank F (LinearMap.ker φ) ≤ 1 := by
    rw [((LinearMap.ker φ).equivMapOfInjective V.subtype V.subtype_injective).finrank_eq]
    apply smallKernel _ u
    rintro _ ⟨w,h,rfl⟩
    obtain ⟨q,hq⟩ := w.property
    exact line _ ⟨R27Fibre60.evaluate f q.val,hq⟩ (test w h)
  have size : finrank F W = ∑ x, r x * weight P x := by
    unfold W
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi_fintype]
    simp
  have up := Submodule.finrank_le (LinearMap.range φ)
  rw [size] at up
  have add := φ.finrank_range_add_finrank_ker
  have low : f.totalDegree*(n+2) ≤ finrank F V := genericRank hd n
  omega

/-- A nonzero affine function cannot have net positive order at infinity.
The same count forces the pole degree to equal the full plane degree. -/
theorem balance (hd : 0 < f.totalDegree) (reg : Regular f)
    (w : K) (aff : w ∈ Set.range (toField f)) (nw : w ≠ 0) :
    (∑ x, poleSize ((d).v x) * weight P x) = f.totalDegree ∧
    (∑ x, ((d).v x).v w * (weight P x:ℤ)) ≤ 0 := by
  have le := Poles.bound d hd (separated z t A P tr)
  by_contra bad
  have fail : (∑ x, poleSize ((d).v x) * weight P x) < f.totalDegree ∨
      (∑ x, poleSize ((d).v x) * weight P x) ≤ f.totalDegree ∧
      0 < ∑ x, ((d).v x).v w * (weight P x:ℤ) := by omega
  obtain ⟨k,r,hk,eq,lo⟩ := chooseOrders (weight P) (fun x => poleSize ((d).v x))
    (fun x => ((d).v x).v w) f.totalDegree (polePos z t A P tr) fail
  let N := f.totalDegree
  let b := N*N+2
  let n := b*k-N
  have add : n+f.totalDegree = b*k := Nat.sub_add_cancel
    ((show N ≤ b by unfold b; nlinarith).trans (Nat.le_mul_of_pos_right _ hk))
  have u := pow_ne_zero b nw
  have h := cost z t A P tr hd n (fun x => b*r x) (fun _ => w^b) (fun _ => u)
    (by
      intro x
      rw [((d).v x).power nw,add]
      push_cast
      linear_combination (b:ℤ) * eq x) (w^b)⁻¹ (by
        rintro _ ⟨a,rfl⟩ ok
        obtain ⟨q,hq⟩ := aff
        have c := constantAtMarks z t A P tr reg (toField f a * w^b)
          ⟨a*q^b,by rw [map_mul,map_pow,hq]⟩ ok
        exact ⟨⟨_,c⟩,(mul_inv_cancel_right₀ u _).symm⟩)
  simp only [mul_assoc b (r _) (weight P _)] at h
  rw [← Finset.mul_sum] at h
  have cap := Nat.mul_le_mul_left b (show (∑ x, r x * weight P x)+1 ≤ k*N from lo)
  rw [mul_add,mul_one,← mul_assoc,← add] at cap
  change N*(n+2) ≤ _ at h
  change _ ≤ (n+N)*N at cap
  unfold b at *
  nlinarith

theorem poleDegree (hd : 0 < f.totalDegree) (reg : Regular f) :
    (∑ x, poleSize ((d).v x) * weight P x) = f.totalDegree :=
  (balance z t A P tr hd reg 1 ⟨1,map_one _⟩ one_ne_zero).1

def signed := ∑ x, ((d).v x).v ((d).a x) * (weight P x:ℤ)

/-- A section tests the lower bound even if the linear system is rigid. -/
theorem nonnegative (hd : 0 < f.totalDegree) (reg : Regular f) {m : ℕ} {Q : R}
    (hm : 0 < m) (nq : Q ≠ 0) (q : Q ∈ z.fixed.adj.W m) :
    0 ≤ signed z t A P tr := by
  have h := (balance z t A P tr hd reg (inc Q) ⟨j f Q,toField_j f Q⟩ (Seat59.inc_ne nq)).2
  apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < m by exact_mod_cast hm)
  unfold signed
  rw [Finset.mul_sum]
  refine (neg_nonneg.mpr h).trans ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← neg_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  have hn := (d).nonzero x
  have w := ((((d).v x).regular _).mp (regularAt z t A P tr m Q q x)).resolve_left
    (mul_ne_zero (Seat59.inc_ne nq) (pow_ne_zero _ hn))
  rw [((d).v x).product (Seat59.inc_ne nq) (pow_ne_zero _ hn),((d).v x).power hn] at w
  change 0 ≤ ((d).v x).v (inc Q) + (m:ℤ)*((d).v x).v ((d).a x) at w
  omega

/-- For a composed, nonrigid system the two inequalities meet exactly. -/
theorem frameZero (hd : 0 < f.totalDegree) (reg : Regular f)
    (comp : Composed z.fixed) (nr : ¬RigidPole z.fixed) : signed z t A P tr = 0 := by
  obtain ⟨m,hm,Q,q,nq⟩ := (active z.fixed hd nr).2
  refine le_antisymm (le_of_not_gt fun pos => ?_) (nonnegative z t A P tr hd reg hm nq q)
  let b := (d).boundary hd comp nr (testAt z t A P tr hd nr)
  apply noPositive z.fixed hd comp (motion z.fixed hd nr)
  choose l hl using b.layers
  refine ⟨b.orders,Mark P,inferInstance,Sum.inl,weight P,fun x => poleSize (b.v x),l,
    fun i hi => (b.horizontalIff i).mp (fixedOverBase b.orders hd nr i hi),
    fun x => StalkAt.horizontal (b.stalk x),?_,.inr ⟨(poleDegree z t A P tr hd reg).le,pos⟩⟩
  exact fun x => ⟨b.polePos x,(hl x).1,(hl x).2.1,(hl x).2.2,b.nonzero x⟩

theorem degreeZero (hd : 0 < f.totalDegree) (reg : Regular f)
    (comp : Composed z.fixed) (nr : ¬RigidPole z.fixed)
    (two : (∑ x, weight P x) = 2) : (d).degree 0 := by
  refine ⟨(poleDegree z t A P tr hd reg).le,?_⟩
  change signed z t A P tr = _
  rw [frameZero z t A P tr hd reg comp nr,two]
  norm_num

end Degree

section Rational
variable (z : Reached T) (t : Trace z.y) (A : Atlas z) (P : Extension z.fixed)
  (tr : Transcendental ℚ f)
local notation "d" => marks z t A P tr

/-- Cancel the leading coefficient over E itself. This step would fail
for a nonrational closed point. -/
theorem cancelAt (x : Mark P) (rat : RationalPoint P x)
    (w u : K) (nw : w ≠ 0) (nu : u ≠ 0) (eq : ((d).v x).v w = ((d).v x).v u) :
    ∃ c : E f, w - c.val*u = 0 ∨ ((d).v x).v w < ((d).v x).v (w - c.val*u) := by
  let v := (d).v x
  let s := Poles.St d x
  let β := v.R.subtype.comp s.iso.toRingHom
  have ran : v.R = β.range := by
    ext a
    constructor
    · intro ha
      exact ⟨s.iso.symm ⟨a,ha⟩,congrArg Subtype.val (s.iso.apply_symm_apply _)⟩
    rintro ⟨r,rfl⟩
    exact (s.iso r).property
  have inj := v.R.subtype_injective.comp s.iso.injective
  obtain ⟨a,ha⟩ := ran.le ((v.quotient nw nu).mpr eq.ge)
  obtain ⟨c,hc⟩ := rat.2 (IsLocalRing.residue _ a)
  let r := a - action P x.val c
  have h : ¬ IsUnit r := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    rw [map_sub,sub_eq_zero]
    exact hc.symm.trans (DFunLike.congr_fun (induced P x.val) c).symm
  have e : w - c.val*u = β r * u := by
    rw [map_sub,ha,show β (action P x.val c) = c.val from s.base c,sub_mul,div_mul_cancel₀ _ nu]
  refine ⟨c,?_⟩
  rw [e]
  by_cases n : β r = 0
  · exact .inl (by rw [n,zero_mul])
  right
  rw [v.product n nu,eq]
  exact lt_add_of_pos_left _ ((posIff v β inj ran r n).mpr h)

/-- One simple affine pole suffices at a unique rational mark. We do
not assume either plane coordinate to be polynomial in that element. -/
theorem simple (reg : Regular f) (x : Mark P) (rat : RationalPoint P x)
    (only : ∀ y : Mark P, y = x) (u : FibreRing f)
    (nu : toField f u ≠ 0) (pole : ((d).v x).v (toField f u) = -1) :
    OneMark f := by
  let v := (d).v x
  let B := Algebra.adjoin (E f) {u}
  have constant (b : FibreRing f) (h : toField f b ∈ v.R) : b ∈ B := by
    have c := constantAtMarks z t A P tr reg (toField f b) ⟨b,rfl⟩ (fun y => by rw [only y]; exact h)
    have eq : algebraMap (E f) (FibreRing f) ⟨_,c⟩ = b :=
      toField_injective f ((toField f).commutes ⟨_,c⟩)
    rw [← eq]; exact B.algebraMap_mem _
  have all (n : ℕ) (b : FibreRing f) (bound : -(n:ℤ) ≤ v.v (toField f b)) : b ∈ B := by
    induction n generalizing b with
    | zero => exact constant b ((v.regular _).mpr (.inr (by simpa using bound)))
    | succ n ih =>
      by_cases zw : toField f b = 0
      · exact constant b ((v.regular _).mpr (.inl zw))
      by_cases low : -(n:ℤ) ≤ v.v (toField f b)
      · exact ih b low
      have e : v.v (toField f b) = v.v (toField f u^(n+1)) := by
        rw [v.power nu,pole]
        omega
      obtain ⟨c,h⟩ := cancelAt z t A P tr x rat _ _ zw (pow_ne_zero _ nu) e
      let a := algebraMap (E f) (FibreRing f) c * u^(n+1)
      have ha : a ∈ B := B.mul_mem (B.algebraMap_mem _)
        (B.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
      have sub : b-a ∈ B := by
        have ea : toField f (b-a) = toField f b - c.val * toField f u^(n+1) := by
          rw [map_sub,map_mul,map_pow,(toField f).commutes]
          rfl
        rw [← ea] at h
        rcases h with zero|lt
        · exact constant _ ((v.regular _).mpr (.inl zero))
        apply ih
        change v.v (toField f b) < v.v (toField f (b-a)) at lt
        omega
      simpa using B.add_mem sub ha
  exact ⟨u,fun i => all (-(v.v (toField f (j f (MvPolynomial.X i))))).toNat _ (by omega)⟩

end Rational

namespace Two
open Polynomial

/-- One test for either a split affine coordinate or a conjugate pair.
In the second case infinity is a point of the open. -/
def Test (q : Kt[X]) (w : RatFunc Kt) : Prop :=
  FiniteOK q w ∧ (q.natDegree = 2 → w.intDegree ≤ 0)

theorem plus {q : Kt[X]} {u v : RatFunc Kt} (a : Test q u) (b : Test q v) :
    Test q (u+v) := by
  constructor
  · intro p hp h
    obtain ⟨s,r,ns,er⟩ := a.1 p hp h
    obtain ⟨t,l,nt,el⟩ := b.1 p hp h
    refine ⟨s*t,r*t+l*s,fun e => (hp.dvd_or_dvd e).elim ns nt,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,← er,← el]
    ring
  intro e
  by_cases z : u+v = 0
  · rw [z,RatFunc.intDegree_zero]
  by_cases h : v = 0
  · rw [h,add_zero]; exact a.2 e
  exact (RatFunc.intDegree_add_le h z).trans (max_le (a.2 e) (b.2 e))

theorem times {q : Kt[X]} {u v : RatFunc Kt} (a : Test q u) (b : Test q v) :
    Test q (u*v) := by
  constructor
  · intro p hp h
    obtain ⟨s,r,ns,er⟩ := a.1 p hp h
    obtain ⟨t,l,nt,el⟩ := b.1 p hp h
    refine ⟨s*t,r*l,fun e => (hp.dvd_or_dvd e).elim ns nt,?_⟩
    rw [map_mul,map_mul,← er,← el]
    ring
  intro e
  by_cases h : u = 0
  · simp [h]
  by_cases k : v = 0
  · simp [k]
  rw [RatFunc.intDegree_mul h k]
  exact add_nonpos (a.2 e) (b.2 e)

theorem constant (q : Kt[X]) (c : Kt) : Test q (intoRat (C c)) := by
  refine ⟨fun p hp _ => ⟨1,C c,hp.not_dvd_one,by simp⟩,fun _ => ?_⟩
  rw [RatFunc.intDegree_polynomial,natDegree_C]
  simp

abbrev MapFor (f : R) := R27Sector66.generic f →+* RatFunc Kt
def Base (φ : MapFor f) : Prop :=
  ∀ p : L[X], φ (embed f (pol f p)) = intoRat (C (algebraMap L[X] Kt p))

theorem fixed (φ : MapFor f) (base : Base φ) (a : Kt) : intoRat (C a) ∈ φ.range := by
  let u : denominators f := ⟨pol f a.denom,a.denom,
    mem_nonZeroDivisors_of_ne_zero a.denom_ne_zero,rfl⟩
  obtain ⟨b,hb⟩ := IsLocalization.map_units (R27Sector66.generic f) u
  change b.val = embed f (pol f a.denom) at hb
  refine ⟨embed f (pol f a.num) * ↑b⁻¹,?_⟩
  apply (b.isUnit.map φ).mul_right_cancel
  rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hb,base,base,← map_mul,← map_mul]
  exact congrArg (fun c : Kt => intoRat (C c))
    ((div_eq_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp a.num_div_denom)

theorem forward (q : Kt[X]) (φ : MapFor f) (base : Base φ)
    (axes : ∀ i : Fin 2, Test q (φ (embed f (MvPolynomial.X i))))
    (a : R27Sector66.generic f) : Test q (φ a) := by
  have h (P : R27Sector66.A) : Test q (φ (embed f P)) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [show MvPolynomial.C c = pol f (C c) by simp [pol],base]
      exact constant _ _
    | add a b ha hb => rw [map_add,map_add]; exact plus ha hb
    | mul_X a i ha => rw [map_mul,map_mul]; exact times ha (axes i)
  obtain ⟨⟨P,⟨_,b,hb,rfl⟩⟩,e⟩ := IsLocalization.surj (denominators f) a
  change a * embed f (pol f b) = embed f P at e
  have n := RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hh := times (h P) (constant q (algebraMap L[X] Kt b)⁻¹)
  rw [← e,map_mul,base,mul_assoc,← map_mul,← map_mul,mul_inv_cancel₀ n,map_one,map_one,mul_one] at hh
  exact hh

/-- The three functions of numerator degree at most two generate the
entire bounded range. A single quadratic pole has residue degree two. -/
theorem span (q : Kt[X]) (φ : MapFor f) (base : Base φ)
    (three : ∀ i : ℕ, i ≤ 2 → intoRat (X^i) / intoRat q ∈ φ.range)
    (p : Kt[X]) (n : ℕ) (le : p.natDegree ≤ 2*n) :
    intoRat p / intoRat (q^n) ∈ φ.range := by
  have term (m i : ℕ) (hi : i ≤ 2*m) :
      intoRat (X^i) / intoRat (q^m) ∈ φ.range := by
    induction m generalizing i with
    | zero =>
      rw [show i = 0 by omega,pow_zero,pow_zero,map_one,div_one]
      exact one_mem _
    | succ m ih =>
      let j := min i 2
      have hj : i-j ≤ 2*m := by unfold j; omega
      have e : intoRat (X^i) / intoRat (q^(m+1)) =
          intoRat (X^(i-j)) / intoRat (q^m) * (intoRat (X^j) / intoRat q) := by
        rw [div_mul_div_comm,← map_mul,← map_mul,← pow_add,
          Nat.sub_add_cancel (show j ≤ i from min_le_left i 2),pow_succ]
      rw [e]
      exact mul_mem (ih _ hj) (three j (min_le_right _ _))
  rw [p.as_sum_support_C_mul_X_pow,map_sum,Finset.sum_div]
  apply Subring.sum_mem
  intro i hi
  rw [map_mul,mul_div_assoc]
  exact mul_mem (fixed φ base _) (term n i ((le_natDegree_of_mem_supp i hi).trans le))

/-- This input asks for two coordinate pole tests and three lifts.
It does not assume an equality of ranges, or that the punctures split. -/
def Chart (f : R) : Prop :=
  ∃ (q : Kt[X]) (φ : MapFor f), (q = X ∨ Irreducible q ∧ q.natDegree = 2) ∧
    Function.Injective φ ∧ Base φ ∧
    (∀ i : Fin 2, Test q (φ (embed f (MvPolynomial.X i)))) ∧
    ∀ i : ℕ, i ≤ 2 → intoRat (X^i) / intoRat q ∈ φ.range

theorem ranges (h : Chart f) : TwoOpen f := by
  obtain ⟨q,φ,shape,inj,base,axes,three⟩ := h
  refine ⟨φ,inj,base,?_⟩
  rcases shape with rfl|⟨ir,deg⟩
  · left
    intro w
    constructor
    · rintro ⟨a,rfl⟩
      exact (forward X φ base axes a).1
    intro ok
    obtain ⟨p,n,rfl⟩ := (denominatorCriterion X_ne_zero w).mp ok
    have r := span X φ base three (p*X^p.natDegree) (n+p.natDegree)
      ((natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)))
    rw [pow_add,map_mul,map_mul,mul_div_mul_right _ _
      (RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero))] at r
    exact r
  right
  refine ⟨q,ir,deg,fun w => ?_⟩
  constructor
  · rintro ⟨a,rfl⟩
    have t := forward q φ base axes a
    exact ⟨t.1,t.2 deg⟩
  intro ok
  obtain ⟨p,n,l,rfl⟩ := (quadraticCriterion ir.ne_zero deg w).mp ok
  exact span q φ base three p n l

theorem noConjugate (q : Kt[X]) (ir : Irreducible q) (deg : q.natDegree = 2)
    (φ : MapFor f) (inj : Function.Injective φ) (base : Base φ)
    (axes : ∀ i : Fin 2, Test q (φ (embed f (MvPolynomial.X i))))
    (three : ∀ i : ℕ, i ≤ 2 → intoRat (X^i) / intoRat q ∈ φ.range) : False := by
  apply noQuadraticOpen f
  refine ⟨q,φ,ir,deg,inj,fun w => ?_⟩
  constructor
  · rintro ⟨a,rfl⟩
    have t := forward q φ base axes a
    exact (quadraticCriterion ir.ne_zero deg _).mp ⟨t.1,t.2 deg⟩
  rintro ⟨p,n,l,rfl⟩
  exact span q φ base three p n l

theorem forcedSplit (h : Chart f) : SplitMarks f := twoOpen.mpr (ranges h)
end Two

section Assembly
variable (z : Reached T) (t : Trace z.y) (A : Atlas z) (P : Extension z.fixed)
  (tr : Transcendental ℚ f)
local notation "d" => marks z t A P tr

def SimplePole (x : Mark P) : Prop :=
  ∃ u : FibreRing f, toField f u ≠ 0 ∧ ((d).v x).v (toField f u) = -1

/-- Only the signed identity is missing for the degree pair. -/
theorem degree [Fintype (Mark P)] (hd : 0 < f.totalDegree) (reg : Regular f) (γ : ℕ)
    (adj : signed z t A P tr = 2*(γ:ℤ) - 2 + ((∑ x, weight P x : ℕ):ℤ)) :
    (d).degree γ := ⟨(poleDegree z t A P tr hd reg).le,adj⟩

/-- Keep the same genus in the signed formula, motion and both affine problems.
The atlas is chosen once, before any mark or power is tested. -/
def RemainingAt : Prop :=
  letI := (P.finite tr).fintype
  let s := ∑ x, weight P x
  ∃ γ : ℕ,
    (2 < 2*γ+s → ¬RigidPole z.fixed) ∧
    (2 < 2*γ+s → signed z t A P tr = 2*(γ:ℤ) - 2 + (s:ℤ)) ∧
    (γ = 0 → ∀ x : Mark P, RationalPoint P x → (∀ y : Mark P, y = x) →
      SimplePole z t A P tr x) ∧
    (γ = 0 → s = 2 → Two.Chart f)

theorem realise (hd : 2 < f.totalDegree) (reg : Regular f)
    (input : RemainingAt z t A P tr) : LocalComparison P tr := by
  let _ := (P.finite tr).fintype
  have h : 0 < f.totalDegree := by omega
  obtain ⟨γ,nr,adj,one,two⟩ := input
  refine ⟨γ,fun pos => patch z.fixed (motion z.fixed h (nr pos)),
    fun pos => ⟨d,testAt z t A P tr h (nr pos),degree z t A P tr h reg γ (adj pos)⟩,
    fun e x rat only => ?_,fun e s => Two.ranges (two e s)⟩
  obtain ⟨u,nu,pole⟩ := one e x rat only
  exact (oneOpen hd reg).mp (simple z t A P tr reg x rat only u nu pole)

def Remaining (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    Composed z.fixed →
    let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
    let B := Classical.choice (anchored z)
    RemainingAt z τ B P (nonconstant (domainRegular f _ ns).1)

theorem selected (tails : Tails) (input : Remaining tails) : LocalInput tails := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp
  let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
  exact realise z τ (Classical.choice (anchored z)) P _ hd (domainRegular f _ ns)
    (input s t f hs hd hi hu ns arc cl gi cmp sm miss small res cases neg comp)

theorem geometric (input : Remaining R27Composed67.tails67) :
    GeometricInput R27Composed67.tails67 :=
  payment _ (inputOfLocal _ (selected _ input))
end Assembly

end R27Marks69
end
