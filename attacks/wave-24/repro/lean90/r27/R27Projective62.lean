import R27Twist62
noncomputable section
namespace Origin62
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta MvPolynomial
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 620000

theorem offSupport {T : Scheme.{0}} (I : T.IdealSheafData) (x : T) (hx : x ∉ I.support) :
    idealAt I x = ⊤ := by
  obtain ⟨V,hV,h,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : T.Opens) from trivial)
  let U : T.affineOpens := ⟨V,hV⟩
  have out := mt (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) h).mpr hx
  rw [T.mem_zeroLocus_iff] at out
  push Not at out
  obtain ⟨r,hr,hx'⟩ := out
  rw [idealAt_affine I x U h]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) ((T.mem_basicOpen r x h).mp hx')

theorem changeTop {Y T : Scheme.{0}} (g : Y ⟶ T) (U : T.Opens) (h : U = ⊤)
    (r : Γ(T,⊤)) :
    (g.app U).hom ((T.presheaf.map (eqToHom h).op).hom r) = 0 ↔ g.appTop.hom r = 0 := by
  subst U
  rw [eqToHom_refl,op_id,T.presheaf.map_id]
  rfl

theorem chartKer (f : BinaryPolynomial) (c : ℚ) (hc : (leading f).eval c ≠ 0) :
    (baseScheme f c).ideal (patch (moving c).embed) =
      (chartIdeal f c).map (onPatch (moving c).embed) := by
  have := immersion_closed f c hc
  let j := (moving c).embed
  let q := Ideal.Quotient.mk (chartIdeal f c)
  let g := spMap q
  rw [baseScheme,Scheme.Hom.ker_apply]
  ext s
  obtain ⟨r,rfl⟩ := (onPatch j).surjective s
  rw [RingHom.mem_ker,Ideal.mem_map_of_equiv]
  refine Iff.trans (b := r ∈ chartIdeal f c) ?_ ⟨fun h => ⟨r,h,rfl⟩,?_⟩
  swap
  · rintro ⟨s,hs,e⟩
    rwa [← (onPatch j).injective e]
  let t := (Scheme.ΓSpecIso (.of (Bi ℚ))).inv.hom r
  change ((g ≫ j).app (j ''ᵁ ⊤)).hom ((j.appIso ⊤).inv.hom t) = 0 ↔ _
  rw [Scheme.Hom.comp_app]
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (j.appIso_inv_app ⊤)) t
  change (g.app _).hom ((j.app _).hom ((j.appIso ⊤).inv.hom t)) = 0 ↔ _
  erw [e,changeTop]
  have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q))) r
  have e' : g.appTop.hom t = (Scheme.ΓSpecIso (.of (B f c))).inv.hom (q r) := h.symm
  rw [e',← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ ((Scheme.ΓSpecIso (.of (B f c))).symm.commRingCatIsoToRingEquiv.injective)

open Twist

theorem onOpen (F : Frame ℚ) (y : sp (Bi ℚ)) : F.embed y ∈ F.U := by
  rw [show F.U = F.embed.opensRange from F.range.symm]
  exact Scheme.Hom.mem_opensRange.mpr ⟨y,rfl⟩

theorem scalarRead (F : Frame ℚ) (y : sp (Bi ℚ)) {p : Tri ℚ} {n : ℕ} (hp : p.IsHomogeneous n) :
    (S.presheaf.germ F.U (F.embed y) (onOpen F y)).hom (ratio F hp) =
      (F.ambientGerm y).hom (F.frac hp) := by
  have e : F.ambientGerm y = Proj.awayToSection (gr ℚ) F.H ≫
      S.presheaf.germ F.U (F.embed y) (onOpen F y) := by
    unfold Frame.ambientGerm Frame.form
    erw [Scheme.Opens.germ_stalkIso_hom,Scheme.Opens.topIso_inv,Category.assoc,
      TopCat.Presheaf.germ_res]
    rfl
  rw [e]
  rfl

theorem patchRead (F : Frame ℚ) (y : sp (Bi ℚ)) {p : Tri ℚ} {n : ℕ} (hp : p.IsHomogeneous n)
    (hy : F.embed y ∈ (patch F.embed).val) :
    readAt n F (F.embed y) (onOpen F y) (atPt (U := ⊤) _ trivial (global hp)) =
      (S.presheaf.germ _ _ hy).hom (onPatch F.embed (F.d p)) := by
  rw [read_global,scalarRead]
  apply (localEquiv F.embed y).injective
  refine Eq.trans ?_ (compat F.embed y hy (F.d p)).symm
  change (Spec.stalkIso (.of (Bi ℚ)) y).hom.hom
    ((F.embed.stalkMap y).hom ((F.ambientGerm y).hom (F.frac hp))) = _
  rw [F.pullFraction]
  have e : (Scheme.ΓSpecIso (.of (Bi ℚ))).inv ≫ (sp (Bi ℚ)).presheaf.germ ⊤ y trivial ≫
      (Spec.stalkIso (.of (Bi ℚ)) y).hom =
      CommRingCat.ofHom (algebraMap (Bi ℚ) (Localization.AtPrime (show PrimeSpectrum (Bi ℚ) from y).asIdeal)) := by
    erw [← Category.assoc,← Spec.algebraMap_stalkIso_inv,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (F.d p)
theorem avoid (f : BinaryPolynomial) (c : ℚ) (hc : (leading f).eval c ≠ 0)
    (x : S) (h : x ∉ (moving c).U) (hz : x ∉ (infinity ℚ).U) :
    homogeneous f ∉ x.asHomogeneousIdeal.toIdeal := by
  let I := x.asHomogeneousIdeal.toIdeal
  let : I.IsPrime := x.isPrime
  let q := Ideal.Quotient.mk I
  have hm : q (X 1) = q (C c) * q (X 0) := by
    rw [← map_mul,← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp (mt (Proj.mem_basicOpen _ _ _).mpr h))
  have z : q (X 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp (mt (Proj.mem_basicOpen _ _ _).mpr hz))
  have nn : q (X 0) ≠ 0 := by
    intro e
    obtain ⟨i,w,hw⟩ := (coordCover ℚ).exists_eq x
    have mem : x ∈ (std (R := ℚ) i).embed.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨w,hw⟩
    rw [Frame.range] at mem
    apply (Proj.mem_basicOpen _ _ _).mp mem
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Fin 3 at i
    change q (X i) = 0
    fin_cases i
    · exact e
    · exact hm.trans (by rw [e,mul_zero])
    · exact z
  let b := (q.comp C).comp (MvPolynomial.eval ![1,c,0])
  have hc' (r : ℚ) : q (C r) = b (C r) := by simp [b]
  have hv (i : Fin 3) : q (X i) = b (X i) * q (X 0) := by
    fin_cases i <;> simp [b,hm,z]
  have e := rescale q b (q (X 0)) hc' hv (homogeneous_degree f)
  intro m
  have ex : q (homogeneous f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr m
  have nb : IsUnit (b (homogeneous f)) := by
    change IsUnit ((q.comp C) (MvPolynomial.eval ![1,c,0] (homogeneous f)))
    rw [atInfinity]
    exact (isUnit_iff_ne_zero.mpr hc).map _
  exact mul_ne_zero nb.ne_zero (pow_ne_zero _ nn) (e.symm.trans ex)

def sections (f : BinaryPolynomial) : Fin 2 → Γ(L f.totalDegree,⊤) :=
  ![global (homogeneous_degree f),global (isHomogeneous_X_pow (R := ℚ) (2 : Fin 3) f.totalDegree)]

def vals (f : BinaryPolynomial) (x : S) (e : stalk (L f.totalDegree) x ≃ₗ[O x] O x) :
    Fin 2 → O x := fun i => e (germ (L f.totalDegree) (sections f i) x trivial)

theorem pairOpen (f : BinaryPolynomial) (j : sp BinaryPolynomial ⟶ S)
    (hj : j = (infinity ℚ).embed) (y : sp BinaryPolynomial) :
    ∃ e : stalk (L f.totalDegree) (j y) ≃ₗ[O (j y)] O (j y),
      let r := fun i => (j.stalkMap y).hom (vals f (j y) e i)
      IsUnit (r 1) ∧ r 0 = ((sp BinaryPolynomial).presheaf.germ ⊤ y trivial).hom
        ((Scheme.ΓSpecIso (.of BinaryPolynomial)).inv.hom f) * r 1 := by
  subst j
  let F := infinity ℚ
  let e := readAt f.totalDegree F (F.embed y) (onOpen F y)
  have eq : vals f (F.embed y) e = ordered f y := by
    funext i
    fin_cases i
    · exact (read_global F _ (onOpen F y) (homogeneous_degree f)).trans (scalarRead F y _)
    · exact (read_global F _ (onOpen F y) (isHomogeneous_X_pow 2 f.totalDegree)).trans
        (scalarRead F y _)
  refine ⟨e,?_⟩
  erw [eq]
  obtain ⟨a,b⟩ := orderedStalk f y
  exact ⟨a.symm ▸ isUnit_one,b⟩

theorem inside (f : BinaryPolynomial) (c : ℚ) (hc : (leading f).eval c ≠ 0)
    (y : sp (Bi ℚ)) :
    let x := (moving c).embed y
    ∃ e : stalk (L f.totalDegree) x ≃ₗ[O x] O x,
      idealAt (baseScheme f c) x = Ideal.span (Set.range (vals f x e)) := by
  let F := moving c
  have h : F.embed y ∈ (patch F.embed).val := by
    change F.embed y ∈ F.embed ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Scheme.Hom.mem_opensRange.mpr ⟨y,rfl⟩
  let e := readAt f.totalDegree F (F.embed y) (onOpen F y)
  refine ⟨e,?_⟩
  rw [idealAt_affine _ _ (patch F.embed) h,chartKer f c hc,chartIdeal,Ideal.map_span,
    Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Set.image_insert_eq,Set.image_singleton]
  have eq : Set.range (vals f (F.embed y) e) = {vals f _ e 0,vals f _ e 1} := by
    ext z
    simp only [Set.mem_range,Fin.exists_fin_two,Set.mem_insert_iff,Set.mem_singleton_iff,eq_comm]
  have h₀ := patchRead F y (homogeneous_degree f) h
  have h₁ := patchRead F y (isHomogeneous_X_pow (R := ℚ) (2 : Fin 3) f.totalDegree) h
  erw [eq,← h₀,← h₁]
  rfl
attribute [local instance] Twist.myprime

theorem unitReading (F : Frame ℚ) (x : S) (h : x ∈ F.U) {p : Tri ℚ} {n : ℕ}
    (hp : p.IsHomogeneous n) (hne : p ∉ x.asHomogeneousIdeal.toIdeal) :
    IsUnit (readAt n F x h (atPt (U := ⊤) x trivial (global hp))) := by
  rw [read_global]
  have hu : IsUnit (poly x p) :=
    IsLocalization.map_units _ (⟨p,hne⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl)
  rw [← ratio_val F hp x h] at hu
  apply (MulEquiv.isUnit_map (Proj.stalkIso' (gr ℚ) x)).mp
  apply (HomogeneousLocalization.isUnit_iff_isUnit_val _ _ _).mp
  exact isUnit_of_mul_isUnit_left hu

theorem outside (f : BinaryPolynomial) (c : ℚ) (hc : (leading f).eval c ≠ 0)
    (x : S) (h : x ∉ (moving c).U) :
    ∃ e : stalk (L f.totalDegree) x ≃ₗ[O x] O x,
      idealAt (baseScheme f c) x = Ideal.span (Set.range (vals f x e)) := by
  have out : x ∉ (baseScheme f c).support := by
    intro hx
    obtain ⟨y,rfl⟩ := (baseRange f c hc ▸ (show x ∈ ((baseScheme f c).support : Set S) from hx) :
      x ∈ Set.range (immersion f c))
    exact h (onOpen (moving c) (spMap (Ideal.Quotient.mk (chartIdeal f c)) y))
  obtain ⟨i,w,hw⟩ := (coordCover ℚ).exists_eq x
  let F : Frame ℚ := std i
  have hm : x ∈ F.U := by rw [← hw]; exact onOpen F w
  let e := readAt f.totalDegree F x hm
  refine ⟨e,?_⟩
  rw [offSupport _ x out]
  symm
  by_cases hz : x ∈ (infinity ℚ).U
  · apply Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show vals f x e 1 ∈ Set.range (vals f x e) from ⟨1,rfl⟩))
    have nh : X (2 : Fin 3) ∉ x.asHomogeneousIdeal.toIdeal := (Proj.mem_basicOpen _ _ _).mp hz
    have np : X (2 : Fin 3) ^ f.totalDegree ∉ x.asHomogeneousIdeal.toIdeal :=
      fun m => nh (x.isPrime.mem_of_pow_mem _ m)
    exact unitReading F x hm (isHomogeneous_X_pow 2 f.totalDegree) np
  · apply Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show vals f x e 0 ∈ Set.range (vals f x e) from ⟨0,rfl⟩))
    exact unitReading F x hm (homogeneous_degree f) (avoid f c hc x h hz)

theorem commonIdeal (f : BinaryPolynomial) (c : ℚ) (hc : (leading f).eval c ≠ 0) (x : S) :
    ∃ e : stalk (L f.totalDegree) x ≃ₗ[O x] O x,
      idealAt (baseScheme f c) x = Ideal.span (Set.range (vals f x e)) := by
  by_cases h : x ∈ (moving c).U
  · rw [show (moving c).U = (moving c).embed.opensRange from (moving c).range.symm] at h
    obtain ⟨y,rfl⟩ := Scheme.Hom.mem_opensRange.mp h
    exact inside f c hc y
  · exact outside f c hc x h

open Blowup60

/-- The sheaf, pair, kernel and full coordinate algebra of one and the same plane. -/
def start (f : BinaryPolynomial) (c : ℚ) (hc : (leading f).eval c ≠ 0) : State f where
  G := model
  full := rfl
  total := integralPlane
  dim := projectiveDim
  snc := snc
  L := L f.totalDegree
  line := lineBundle _
  s := sections f
  Z := baseScheme f c
  ideal := commonIdeal f c hc
  closed := baseClosed f c hc
  infinity := missesPlane f c hc
  affine := baseAffine f c hc
  base := ⟨B f c,inferInstance,inferInstance,finiteB f c hc⟩
  coord := coordinate f c hc
  ratio := pairOpen f _ actualOpen

def origin (f : BinaryPolynomial) (c : ℚ) (hc : (leading f).eval c ≠ 0) :
    Origin (start f c hc) where
  rational := Iso.refl _
  integral := Iso.refl _
  c := c
  scale := (leading f).eval c
  ne := hc
  p := normalized f c
  polynomial := reading f hc
  monic := (monicity f hc).1
  degree := (monicity f hc).2
  common := commonAlgebra f hc

def projective61 (f : BinaryPolynomial) (hn : 0 < f.totalDegree) : Σ x : State f, Origin x :=
  let c := Nat.find (slope f hn)
  let hc := (Nat.find_spec (slope f hn)).2
  ⟨start f c hc,origin f c hc⟩

theorem projectiveChoice (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    ∃ c : ℕ, c ≤ f.totalDegree ∧ (projective61 f hn).2.c = (c : ℚ) ∧
      (projective61 f hn).2.scale = MvPolynomial.eval ![1,(c:ℚ),0] (homogeneous f) :=
  ⟨_,(Nat.find_spec (slope f hn)).1,rfl,(atInfinity f _).symm⟩

theorem projectiveMass (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    mass (projective61 f hn).1 = f.totalDegree^2 :=
  startMass (projective61 f hn).2

theorem xMass : mass (projective61 (X 0) legal).1 = 1 := by
  rw [projectiveMass]; simp

open Row27 Seat54 Seat57
open PolynomialValues.Arithmetic.Deduction.AnySector

def sectorOrigin : ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, Row27.value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (Row27.value (liftRat f)) → ArcPair s t (liftRat f) →
    Σ x : State f, Origin x :=
  fun _ _ f _ hd _ _ _ _ => projective61 f (lt_trans (by decide) hd)

def planeOrigin : Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (Row27.value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬Split55.BoxesOnly f → ¬Split55.Mixed f → Σ x : State f, Origin x :=
  fun _ f _ h _ _ _ _ => projective61 f (positive f h)
end Origin62
