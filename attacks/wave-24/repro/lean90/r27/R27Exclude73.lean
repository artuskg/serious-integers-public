import R27Exclude73Freeze

noncomputable section
namespace R27Exclude73
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 R27Marked71 R27Exclude73Freeze
open R27Refine69 R27Germs70.Normalize EndCharts64 R27Terminal63.Components
open R27Refine69.Differential (before)
open R27Adjoint69 (CostPath ordSize logSize Tracks propagate seed seedNe seedAt plain)
open R27Step66 (Data vol volPair vol_ne dataExists)
open Module (finrank)
open R27Plane65 (Bideg)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 9500
local notation "K₀" => R27Pencil59.K
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z)
local notation "Z" => initial z.fixed
local notation "X₀" => before Z
local notation "D" => orders z τ B
local notation "P" => pencil target z
local notation "g" => inc (f-(z.fixed.r:R))

open IsLocalRing

section Divisors

theorem patchGerm {S : Scheme.{0}} (j : sp R ⟶ S) [IsOpenImmersion j]
    (p : PrimeSpectrum R) (hp : j p ∈ (Origin62.patch j).val) (r : R) :
    (j.stalkMap p).hom (atO _ _ hp (Origin62.onPatch j r)) =
      ((sp R).presheaf.germ ⊤ p trivial).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) := by
  have H : (j.appIso ⊤).inv ≫ S.presheaf.germ (j ''ᵁ ⊤) (j p) hp ≫ j.stalkMap p =
      (sp R).presheaf.germ ⊤ p trivial := by
    erw [Scheme.Hom.germ_stalkMap,← Category.assoc,Scheme.Hom.appIso_inv_app]
    exact TopCat.Presheaf.germ_res _ _ _ _
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H) ((Scheme.ΓSpecIso (.of R)).inv.hom r)

/-- The plane supplies both the unit and the exact numerator in any frame. -/
theorem planeRatio (C : Data z.y) (y : z.y.G.X) (hy : y ∈ planeU z.y) :
    IsUnit (C.pen y) ∧
    C.l y (val z.y y false) = atO _ y hy (Origin62.onPatch z.y.G.base.ι f) * C.pen y := by
  obtain ⟨p,_,rfl⟩ := hy
  let j : sp R ⟶ z.y.G.X := z.y.G.base.ι
  have : IsOpenImmersion j := z.y.G.base.openPlane
  obtain ⟨e,hu,he⟩ := z.y.ratio p
  obtain ⟨w,uw,eq⟩ := Origin62.Division.frames e (C.l (j p))
  have unit : IsUnit (e (val z.y (j p) true)) :=
    (MulEquiv.isUnit_map (asIso (j.stalkMap p)).commRingCatIsoToRingEquiv).mp hu
  have hp : j p ∈ planeU z.y := ⟨p,trivial,rfl⟩
  have t : e (val z.y (j p) false) =
      atO _ (j p) hp (Origin62.onPatch j f) * e (val z.y (j p) true) := by
    apply (ConcreteCategory.bijective_of_isIso (j.stalkMap p)).injective
    change (j.stalkMap p).hom _ = (j.stalkMap p).hom (_ * _)
    rw [map_mul]
    exact he.trans (congrArg (· * (j.stalkMap p).hom (e (val z.y (j p) true)))
      (patchGerm j p hp f).symm)
  change IsUnit (C.l (j p) (val z.y (j p) true)) ∧ C.l (j p) (val z.y (j p) false) =
    _ * C.l (j p) (val z.y (j p) true)
  rw [eq,eq,t,mul_left_comm w]
  exact ⟨uw.mul unit,rfl⟩

theorem numerator (C : Data z.y) (y : z.y.G.X) :
    atField z.y y (C.l y (val z.y y false)) = inc f * atField z.y y (C.pen y) := by
  let a := ξ z.y
  have ha := inside z.y (plane_ne z.y)
  have aux (x : z.y.G.X) :
      atField z.y x (C.l x (val z.y x false)) * vol z.y C.l x =
      R27Step66.readG z.y C.l (val z.y a false) :=
    (R27Step66.value z.y C.l x (U := ⊤) trivial (z.y.s 0)).symm
  apply mul_right_cancel₀ (vol_ne z.y C.l z.y.line y)
  rw [aux y,mul_assoc,seedAt,← aux a,(planeRatio z C a ha).2,map_mul]
  erw [atRead,planeRead,mul_assoc,seedAt]

theorem unitVal {A : Type} [CommRing A] (v : Seat59.Place) (e : A →+* K₀)
    (inj : Function.Injective e) (ran : v.R = e.range) {a : A} (u : IsUnit a) :
    v.v (e a) = 0 := by
  have na := (u.map e).ne_zero
  exact le_antisymm (le_of_not_gt (fun h => (posIff v e inj ran a na).mp h u))
    (((v.regular _).mp (ran.ge ⟨a,rfl⟩)).resolve_left na)

theorem penOrder (C : Data z.y) (i : Branch z.y) :
    let y := eta z.y i
    let v := (boundary z.y τ).v i
    v.v g + v.v (atField z.y y (C.pen y)) = max 0 (v.v g) := by
  intro y v
  let e := atField z.y y
  let a := C.l y (val z.y y false)
  let b := C.pen y
  have nb : e b ≠ 0 := left_ne_zero_of_mul ((seedAt C y).symm ▸ seedNe C :
    atField z.y y (C.pen y) * vol z.y C.l y ≠ 0)
  have ng : g ≠ 0 := Seat59.inc_ne z.fixed.genuine
  have eq : e (a - z.fixed.r*b) = g * e b := by
    rw [map_sub,map_mul,map_natCast,show e a = inc f * e b from numerator z C y,
      map_sub,map_natCast,sub_mul]
  have ne : e (a-z.fixed.r*b) ≠ 0 := eq.symm ▸ mul_ne_zero ng nb
  have ran : v.R = e.range := (alignment z.y τ i).1
  have nn := ((v.regular _).mp (ran.ge ⟨_,rfl⟩ : e (a-z.fixed.r*b) ∈ v.R)).resolve_left ne
  rw [eq,v.product ng nb] at nn
  change v.v g + v.v (e b) = _
  by_cases u : IsUnit b
  · rw [unitVal v e (atField_inj _ _) ran u] at nn ⊢
    omega
  have hu : IsUnit a := by
    obtain ⟨c,h⟩ := unitPair z.y z.free y
    obtain ⟨w,hw,H⟩ := Origin62.Division.frames c (C.l y)
    unfold a
    rw [H]
    exact hw.mul (h.resolve_right fun r => u (by unfold b Data.pen; rw [H]; exact hw.mul r))
  have u' : IsUnit (a - z.fixed.r*b) := by
    by_contra bad
    have r := (maximalIdeal (O y)).add_mem
      (show a - z.fixed.r*b ∈ maximalIdeal (O y) from bad)
      ((maximalIdeal (O y)).mul_mem_left (z.fixed.r : O y) (show b ∈ maximalIdeal (O y) from u))
    rw [sub_add_cancel] at r
    exact r hu
  have zero := unitVal v e (atField_inj _ _) ran u'
  rw [eq,v.product ng nb] at zero
  have pos := (posIff v e (atField_inj _ _) ran b nb).mpr u
  omega

/-- Extend the anchored calculation in R27Marked71.anchoredMass to every
actual infinity component, including vertical ones. -/
theorem branchMass (sf : Squarefree (f-(z.fixed.r:R)))
    (A : Differential.Data X₀ (Closed.levelD Z)) (i : Branch z.y) :
    let y := eta z.y i
    ∃ (q : R) (w : O y), IsUnit q ∧ IsUnit w ∧
      inc (f-(z.fixed.r:R)) * (D).a i * atField z.y y w * Differential.vol X₀ A.c y =
        inc q * xy X₀ A.c * atField z.y y (A.cut y) := by
  intro y
  obtain ⟨e⟩ := Differential.chosen X₀ (Closed.levelD Z) z.fixed.C.crossing
  let n := pointIso z.fixed.bundle B.C z.fixed.C.frames.basis B.s B.coords
  let h := e.symm ≪≫ n
  let s := fun j => n.inv.app _ (B.C.base j)
  obtain ⟨u,hu⟩ := scaleMass B.C h A.total (ξ z.y)
  have value (j : B.C.I) (ne : Nonempty (B.C.U j)) :
      mass Z A e (s j) ne = rho z.y u * wt z.y B.C j := by
    exact (congrArg (rho z.y) (hu j (inside z.y ne))).trans (map_mul _ _ _)
  obtain ⟨q,uq,H⟩ := normalize Z A e sf (s B.C.o) B.plane (splitGen B.C n B.C.o)
  let j := indexAt z.y B.C y
  have hj : y ∈ B.C.U j := index_mem z.y B.C y
  obtain ⟨w,uw,L⟩ := localMass Z A e (s j) y hj (splitGen B.C n j y hj)
  rw [value _ ⟨⟨_,B.plane (inside z.y (plane_ne z.y))⟩⟩] at H
  rw [value j ⟨⟨_,hj⟩⟩] at L
  have link : (D).a i * (rho z.y u * wt z.y B.C j) = rho z.y u * wt z.y B.C B.C.o := by
    change wt z.y B.C B.C.o / wt z.y B.C j * _ = _
    rw [mul_left_comm,div_mul_cancel₀ _ (weight_ne z.y B.C j (inside z.y ⟨⟨_,hj⟩⟩))]
  rw [L] at link
  rw [← link,← A.sectionAt y] at H
  have nz : Differential.vol X₀ A.d y ≠ 0 := by
    intro zero
    apply A.base_ne
    rw [← A.sectionAt y,zero,mul_zero]
  refine ⟨q,w,uq,uw,mul_right_cancel₀ nz ?_⟩
  change Seat58.inc (f-(z.fixed.r:R)) * (D).a i * Differential.atField X₀ y w *
    Differential.vol X₀ A.c y * _ = Seat58.inc q * xy X₀ A.c *
    Differential.atField X₀ y (A.cut y) * _
  simp only [mul_assoc] at H ⊢
  exact H


theorem unitOnPlane (C : Data z.y) (a : ℕ) (y : z.y.G.X) (hy : y ∈ planeU z.y) :
    IsUnit (C.δ y ^ a * C.pen y) := by
  have n : y ∉ infinitySet z.y := by
    obtain ⟨p,_,rfl⟩ := hy
    exact fun h => h ⟨p,rfl⟩
  have wall : Ideal.span {C.δ y} = ⊤ :=
    (C.wallSpec y).1.symm.trans (Critical.emptyInfinity z.y y n)
  exact ((Ideal.span_singleton_eq_top.mp wall).pow a).mul (planeRatio z C y hy).1

theorem rescaleId (u v t h p x b e : K₀)
    (nx : x ≠ 0) (nb : b ≠ 0)
    (base : e * t = b) (read : u * (v * t) = p * h) :
    p * (h / (x*b)) * x * e = u * v := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero nx nb)).mpr
  rw [← read,← base]
  ring

theorem rescalePlane {A : Type} [CommRing A] (e : A →+* K₀) (u b w : A)
    (ub : IsUnit b) (uw : IsUnit w) (v x r : K₀)
    (nv : v ≠ 0) (ox : x = e w * v) (eq : r*x*e b = e u*v) :
    ∃ t : A, e t = r := by
  obtain ⟨t,ht⟩ := (uw.mul ub).exists_right_inv
  have z := congrArg e ht
  rw [map_mul,map_mul,map_one] at z
  refine ⟨u*t,mul_right_cancel₀ nv ?_⟩
  rw [ox] at eq
  rw [map_mul,mul_right_comm,← eq]
  linear_combination r*v*z

end Divisors

theorem branchCut (A : Differential.Data X₀ (Closed.levelD Z)) (j : Branch z.y) :
    let y := eta z.y j
    let i := atField z.y y
    let v := (boundary z.y τ).v j
    i (A.cut y) ≠ 0 ∧ v.v (i (A.cut y)) = 1 := by
  intro y i v
  let I := Closed.levelD Z
  have inf : y ∈ infinitySet z.y := by
    exact (branchCover z.y _).mpr ⟨j,(R27Terminal63.Components.generic z.y j).mem⟩
  have supp : y ∈ I.support := by
    change y ∈ ((Closed.levelD Z).support : Set z.fixed.G.X)
    erw [Closed.levelD,Seat59.support]
    exact fun ⟨q,_,h⟩ => inf ⟨q,h⟩
  have le : idealAt I y ≤ maximalIdeal (O y) := by
    refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
    intro r hr
    have q := (Scheme.IdealSheafData.mem_support_iff.mp supp) U
    have u := (z.fixed.G.X.mem_zeroLocus_iff _ _).mp q r hr
    exact fun hu => u ((z.fixed.G.X.mem_basicOpen r _ hU).mpr hu)
  have rad : (idealAt I y).radical = idealAt I y := by
    erw [← Successor63.radical_stalk]
    exact congrArg (fun H : z.fixed.G.X.IdealSheafData => idealAt H y) (Seat59.reduced _ _ _)
  rw [(A.spec y).1] at rad le
  exact simpleCut (A := O y) v i (atField_inj z.y y) (alignment z.y τ j).1
    (alignment z.y τ j).2 (A.cut y) (A.spec y).2 rad le

theorem multiplyMass (p a r w d v x q c u : K₀)
    (nx : x ≠ 0) (nv : v ≠ 0) (m : r * a * w * v = q * x * c)
    (h : p*x*d = u*v) : p*a*(r*w*d) = u*q*c := by
  apply mul_right_cancel₀ nx
  apply mul_right_cancel₀ nv
  linear_combination p*x*d*m + q*x*c*h

theorem account (v : Seat59.Place) (s r w d b u q c : K₀) (a : ℕ)
    (ns : s ≠ 0) (nr : r ≠ 0) (nw : w ≠ 0) (nd : d ≠ 0) (nb : b ≠ 0)
    (zu : u ∈ v.R) (ow : v.v w = 0) (od : v.v d = 1)
    (ob : v.v r + v.v b = max 0 (v.v r))
    (nq : q ≠ 0) (oq : v.v q = 0) (nc : c ≠ 0) (oc : v.v c = 1)
    (h : s*(r*w*(d^a*b)) = u*q*c) :
    1 ≤ v.v s + max 0 (v.v r) + a := by
  have nw' := mul_ne_zero nr nw
  have np := pow_ne_zero a nd
  have nu : u ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_mul] at h
    exact mul_ne_zero ns (mul_ne_zero nw' (mul_ne_zero np nb)) h
  have nn := ((v.regular _).mp zu).resolve_left nu
  have eq := congrArg v.v h
  rw [v.product ns (mul_ne_zero nw' (mul_ne_zero np nb)),
    v.product nw' (mul_ne_zero np nb),v.product nr nw,v.product np nb,
    v.power nd,od,mul_one,ow,v.product (mul_ne_zero nu nq) nc,v.product nu nq,oq,oc] at eq
  omega

def Paid (a : ℕ) (p : R) : Prop :=
  ∀ i : (D).I, p ≠ 0 →
    1 ≤ ((D).v i).v (inc p * (D).a i) + max 0 (((D).v i).v g) + a

theorem paidAt (sf : Squarefree (f-(z.fixed.r:R)))
    (A : Differential.Data X₀ (Closed.levelD Z)) (C : Data z.y) (a : ℕ)
    (p : R) (nx : xy X₀ A.c ≠ 0)
    (read : ∀ y : z.y.G.X, ∃ u : O y, inc p * xy X₀ A.c * atField z.y y (C.δ y ^ a * C.pen y) =
      atField z.y y u * vol z.y A.c y) : Paid z τ B a p := by
  intro i np
  let y := eta z.y i
  let e := atField z.y y
  let v := (boundary z.y τ).v i
  obtain ⟨u,h⟩ := read y
  obtain ⟨q,w,uq,uw,m⟩ := branchMass z τ B sf A i
  have nv := vol_ne z.y A.c (canonical z.y).1 y
  have eq := multiplyMass (inc p) ((D).a i) g (e w) (e (C.δ y ^ a * C.pen y)) _ _ (inc q)
    (e (A.cut y)) (e u) nx nv m h
  rw [map_mul,map_pow] at eq
  have nd : e (C.δ y) ≠ 0 := (map_ne_zero_iff _ (atField_inj z.y y)).mpr
    (nonZeroDivisors.ne_zero (C.wallSpec y).2)
  have nb : e (C.pen y) ≠ 0 := left_ne_zero_of_mul ((seedAt C y).symm ▸ seedNe C :
    atField z.y y (C.pen y) * vol z.y C.l y ≠ 0)
  have ran : v.R = e.range := (alignment z.y τ i).1
  obtain ⟨c,hc,ec⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp uq
  have oq : v.v (inc q) = 0 := by rw [ec]; exact v.constant c hc.ne_zero
  have od : v.v (e (C.δ y)) = 1 :=
    orderOne v e (atField_inj z.y y) ran (alignment z.y τ i).2 _ nd
      ((genericIdeal z.y i).symm.trans (C.wallSpec y).1)
  have na : (D).a i ≠ 0 := all_ne z.y B.C B.plane τ i
  exact account v _ g (e w) (e (C.δ y)) (e (C.pen y)) (e u) (inc q) (e (A.cut y)) a
    (mul_ne_zero (Seat59.inc_ne np) na) (Seat59.inc_ne z.fixed.genuine)
    (uw.map e).ne_zero nd nb (ran.ge ⟨u,rfl⟩) (unitVal v e (atField_inj _ _) ran uw)
    od (penOrder z τ C i) (uq.map inc).ne_zero oq
    (branchCut z τ A i).1 (branchCut z τ A i).2 eq

/-- One scalar for the entire jet space, fixed before the polynomial and
before any boundary place. Every multiple is polynomial on the actual plane. -/
def Family (a n fee : ℕ) : Prop :=
  ∃ W : Submodule ℚ R, W ≤ Bideg n ∧ (n+1)*(n+2) ≤ 2 * finrank ℚ W + fee ∧
    ∃ t : K₀, t ≠ 0 ∧ ∀ p ∈ W, ∃ q : R, inc q = inc p * t ∧ Paid z τ B a q

theorem rescale (sf : Squarefree (f-(z.fixed.r:R)))
    (A : Differential.Data X₀ (Closed.levelD Z)) (C : Data z.y) (a : ℕ)
    {M : z.y.G.X.Modules} (c : StalkCoordinates M) (laws : Seat59.TensorLaws M)
    (b : K₀) (nb : b ≠ 0)
    (base : ∀ y, atField z.y y (C.δ y ^ a * C.pen y) * vol z.y c y = b)
    {n fee : ℕ} (track : Tracks z.y (laws.step A.c c) n fee) :
    Family z τ B a n fee := by
  obtain ⟨W,sub,bnd,h,nh,H⟩ := track
  have nv := vol_ne z.y A.c (canonical z.y).1
  have nx : xy X₀ A.c ≠ 0 := by
    obtain ⟨w,uw,e⟩ := oriented X₀ A.c _ (inside z.y (plane_ne z.y))
    rw [e]
    exact mul_ne_zero (uw.map _).ne_zero (nv _)
  let t := h / (xy X₀ A.c * b)
  refine ⟨W,sub,bnd,t,div_ne_zero nh (mul_ne_zero nx nb),?_⟩
  intro p hp
  have read (y : z.y.G.X) : ∃ u : O y, inc p * t * xy X₀ A.c *
      atField z.y y (C.δ y ^ a * C.pen y) = atField z.y y u * vol z.y A.c y := by
    obtain ⟨u,hu⟩ := H p hp y
    erw [volPair] at hu
    exact ⟨u,rescaleId _ _ _ _ _ _ _ _ nx nb (base y) hu⟩
  have pol : ∃ q : R, inc q = inc p * t := by
    apply polynomial X₀
    intro y hy
    obtain ⟨u,hu⟩ := read y
    obtain ⟨w,uw,ox⟩ := oriented X₀ A.c y hy
    exact rescalePlane (atField z.y y) u _ w (unitOnPlane z C a y hy) uw _ _ _ (nv y) ox hu
  obtain ⟨q,hq⟩ := pol
  refine ⟨q,hq,paidAt z τ B sf A C a q nx ?_⟩
  rw [hq]
  exact read

theorem families (sf : Squarefree (f-(z.fixed.r:R))) (hd : 2 < f.totalDegree)
    {pos : 0 < f.totalDegree} {j l : ℕ} (path : CostPath pos z.y j l) :
    Family z τ B 0 (f.totalDegree-3) j ∧ Family z τ B 1 (f.totalDegree-2) l := by
  obtain ⟨A⟩ := Differential.data X₀ (Closed.levelD Z) z.fixed.C.crossing
  obtain ⟨C₀⟩ := dataExists z.y
  let C : Data z.y := {C₀ with c := A.c}
  have H := propagate pos (z.y,j,l) path C
  constructor
  · exact rescale z τ B sf A C 0 C.l C.laws (seed C) (seedNe C)
      (fun y => by rw [pow_zero,one_mul]; exact seedAt C y) (H.1 _ (by omega))
  exact rescale z τ B sf A C 1 C.lower C.laws' C.anchor C.anchor_ne
    (fun y => by rw [pow_one]; exact C.anchorAt y) (H.2 _ (by omega))

theorem ordinarySection (hd : 2 < f.totalDegree) {j : ℕ}
    (fam : Family z τ B 0 (f.totalDegree-3) j) (lt : j < ordSize f.totalDegree) :
    ∃ p : R, p ≠ 0 ∧ Paid z τ B 0 p := by
  obtain ⟨W,_,many,t,nt,stretch⟩ := fam
  rw [show f.totalDegree-3+1 = f.totalDegree-2 by omega,
    show f.totalDegree-3+2 = f.totalDegree-1 by omega,mul_comm] at many
  unfold ordSize at lt
  have ntW : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  obtain ⟨⟨p,hp⟩,ne⟩ := exists_ne (0 : W)
  obtain ⟨q,eq,paid⟩ := stretch p hp
  have np : p ≠ 0 := fun h => ne (Subtype.ext h)
  exact ⟨q,fun h => mul_ne_zero (Seat59.inc_ne np) nt (eq.symm.trans (by rw [h,map_zero])),paid⟩

theorem logPair (hd : 2 < f.totalDegree) {l : ℕ}
    (fam : Family z τ B 1 (f.totalDegree-2) l) (lt : l+2 < logSize f.totalDegree) :
    ∃ p q : R, q ≠ 0 ∧ Paid z τ B 1 p ∧ Paid z τ B 1 q ∧
      inc p / inc q ∉ IntermediateField.adjoin ℚ {inc f} := by
  obtain ⟨W,sub,many,t,nt,stretch⟩ := fam
  rw [show f.totalDegree-2+1 = f.totalDegree-1 by omega,
    show f.totalDegree-2+2 = f.totalDegree by omega,mul_comm] at many
  unfold logSize at lt
  obtain ⟨u,hu,v,hv,nv,out⟩ := R27Adjoint69.separate (by omega : f.totalDegree-2 < f.totalDegree)
    W sub (by omega)
  obtain ⟨p,ep,a⟩ := stretch u hu
  obtain ⟨q,eq,b⟩ := stretch v hv
  have nq : q ≠ 0 := fun h => mul_ne_zero (Seat59.inc_ne nv) nt (eq.symm.trans (by rw [h,map_zero]))
  refine ⟨p,q,nq,a,b,?_⟩
  rw [ep,eq,mul_div_mul_right _ _ nt]
  exact out

theorem saturatedRatio {Y : Seat59.Fixed f} (S : SectionOrders Y)
    (comp : Composed Y) (p q : R) (nq : q ≠ 0)
    (tp : ∀ i, fixedAt S i → inc p * S.a i ∈ (S.v i).R)
    (tq : ∀ i, fixedAt S i → inc q * S.a i ∈ (S.v i).R) :
    inc p / inc q ∈ IntermediateField.adjoin ℚ {inc f} := by
  obtain ⟨m,u,nu,U,pu⟩ := saturate S (b := 1) (show ∀ i, fixedAt S i → inc p * S.a i ^ 1 ∈ (S.v i).R by simpa using tp)
  obtain ⟨n,v,nv,V,qv⟩ := saturate S (b := 1) (show ∀ i, fixedAt S i → inc q * S.a i ^ 1 ∈ (S.v i).R by simpa using tq)
  have l : p*(u*v) ∈ Y.adj.W (1+m+n) := by rw [← mul_assoc]; exact Y.adj.multiply pu V
  have r : q*(u*v) ∈ Y.adj.W (1+m+n) := by
    rw [mul_comm u v,← mul_assoc,show 1+m+n=1+n+m by omega]
    exact Y.adj.multiply qv U
  have h := rationalRatios Y comp l r (mul_ne_zero nq (mul_ne_zero nu nv))
  have nuv : inc (u*v) ≠ 0 := Seat59.inc_ne (mul_ne_zero nu nv)
  rwa [map_mul inc p,map_mul inc q,mul_div_mul_right _ _ nuv] at h

/-- A nonzero ordinary jet section can be saturated as long as the
selected vertical orders are at most one. At every fixed component
the whole unit of slack must then be consumed. -/
theorem forceOne {p : R} (np : p ≠ 0) (paid : Paid z τ B 0 p)
    (bound : ∀ i, fixedAt D i → ((D).v i).v g ≤ 1) :
    (∃ m : ℕ, 0 < m ∧ ∃ w ∈ z.fixed.adj.W m, w ≠ 0) ∧
      ∀ i, fixedAt D i → ((D).v i).v g = 1 := by
  have test : ∀ i, fixedAt D i → inc p * (D).a i ^ 1 ∈ ((D).v i).R := by
    intro i fix
    rw [pow_one]
    apply (((D).v i).regular _).mpr
    have h := paid i np
    have b := bound i fix
    exact .inr (by omega)
  obtain ⟨m,w,nw,W,pw⟩ := saturate D test
  have nz := mul_ne_zero np nw
  refine ⟨⟨1+m,by omega,p*w,pw,nz⟩,?_⟩
  intro i fix
  have h := paid i np
  have b := bound i fix
  have e := (fix _ (by omega : 0 < 1+m) _ pw nz).2
  let v := (D).v i
  have na : (D).a i ≠ 0 := all_ne z.y B.C B.plane τ i
  have n : inc w * (D).a i ^ m ≠ 0 := mul_ne_zero (Seat59.inc_ne nw) (pow_ne_zero _ na)
  have nn := ((v.regular _).mp (((D).regular m w).mp W i)).resolve_left n
  rw [map_mul,pow_add,pow_one,mul_mul_mul_comm,v.product (mul_ne_zero (Seat59.inc_ne np) na) n] at e
  change ((D).v i).v (inc p * (D).a i) + ((D).v i).v (inc w * (D).a i ^ m) = 0 at e
  change 0 ≤ ((D).v i).v (inc w * (D).a i ^ m) at nn
  omega

theorem rigidDouble (hd : 0 < f.totalDegree) (rigid : RigidPole z.fixed)
    {p : R} (np : p ≠ 0) (paid : Paid z τ B 0 p) :
    ∃ i, fixedAt D i ∧ 1 < ((D).v i).v g := by
  by_contra! low
  obtain ⟨⟨m,hm,w,W,nw⟩,eq⟩ := forceOne z τ B np paid low
  have test : ∀ i, fixedAt D i → g * (D).a i ^ 0 ∈ ((D).v i).R := by
    intro i fix
    rw [pow_zero,mul_one]
    exact (((D).v i).regular _).mpr (.inr (by rw [eq i fix]; decide))
  obtain ⟨n,u,nu,_,h⟩ := saturate D test
  apply (rigidIff z.fixed).mp rigid
  apply (poleCriterion z.fixed hd).mp
  refine ⟨0+n+m,u*w,by omega,mul_ne_zero nu nw,?_⟩
  rw [← mul_assoc]
  exact z.fixed.adj.multiply h W

theorem logObstruction (comp : Composed z.fixed) {p q : R}
    (nq : q ≠ 0) (a : Paid z τ B 1 p) (b : Paid z τ B 1 q)
    (out : inc p / inc q ∉ IntermediateField.adjoin ℚ {inc f}) :
    ∃ i, fixedAt D i ∧ 0 < ((D).v i).v g := by
  by_contra! low
  have test (r : R) (h : Paid z τ B 1 r) : ∀ i, fixedAt D i → inc r * (D).a i ∈ ((D).v i).R := by
    intro i fix
    by_cases zero : r = 0
    · simp [zero]
    have e := h i zero
    have le := low i fix
    exact (((D).v i).regular _).mpr (.inr (by omega))
  exact out (saturatedRatio D comp p q nq (test p a) (test q b))

theorem fixedExists {Y : Seat59.Fixed f} (S : SectionOrders Y)
    (hd : 2 < f.totalDegree) (comp : Composed Y) : ∃ i, fixedAt S i := by
  by_contra! free
  have rank := R27Adjoint69.windowSize 1
  obtain ⟨p,_,q,_,nq,out⟩ := R27Adjoint69.separate (by omega : 1 < f.totalDegree)
    (Bideg 1) le_rfl ((show ∀ r : ℕ, (1+1)*(1+2) ≤ 2*r → 1 < r by omega) _ rank)
  exact out (saturatedRatio S comp p q nq (fun i a => (free i a).elim) (fun i a => (free i a).elim))

theorem rigidAt (hd : 0 < f.totalDegree)
    (h : ∃ i, fixedAt D i ∧ 0 < ((D).v i).v g) : RigidPole z.fixed := by
  by_contra nr
  obtain ⟨i,hi,hg⟩ := h
  have hf : f ∈ Algebra.adjoin ℚ ({f} : Set R) := Algebra.subset_adjoin (Set.mem_singleton _)
  have mem : f - (z.fixed.r:R) ∈ Algebra.adjoin ℚ ({f} : Set R) :=
    sub_mem hf (natCast_mem _ _)
  exact hg.ne' (fixedOverBase D hd nr i hi _ mem z.fixed.genuine)

/-- Strict excess forces an exceptional fixed branch of this very fibre.
For a positive stable index its multiplicity is at least two. -/
theorem exceptionalAt (tr : Transcendental ℚ f) [Fintype (Mark P)]
    {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree) (reg : R27Classification58.Regular f)
    (arc : ArcPair s t (liftRat f)) (neg : ¬ Multiplicative f) (comp : Composed z.fixed)
    {γ : ℕ} (st : R27Degree70.Stable z τ B P tr γ)
    {pos : 0 < f.totalDegree} {j l : ℕ} (path : CostPath pos z.y j l) :
    RigidPole z.fixed ∧
      ∃ i, fixedAt D i ∧ 0 < ((D).v i).v g ∧
        (1 < ((D).v i).v g ∨ (γ = 0 ∧ ordSize f.totalDegree = j)) := by
  have big := (selectedSplit z τ B P tr hs hd reg arc neg comp st).2.1
  obtain ⟨o,b⟩ := R27Reached71.deficits z τ B tr pos reg st path
  have pr : Prime (f-(z.fixed.r:R)) := by simpa using primeLevel hs arc z.fixed.r
  obtain ⟨plainF,logF⟩ := families z τ B pr.squarefree hd path
  by_cases cheapOrd : j < ordSize f.totalDegree
  · obtain ⟨p,np,paid⟩ := ordinarySection z τ B hd plainF cheapOrd
    have rigid : RigidPole z.fixed := by
      apply rigidAt z τ B pos
      by_contra! low
      obtain ⟨i,hi⟩ := fixedExists D hd comp
      have eq := (forceOne z τ B np paid (fun k hk => (low k hk).trans (by decide))).2 i hi
      have := low i hi
      omega
    obtain ⟨i,hi,m⟩ := rigidDouble z τ B pos rigid np paid
    exact ⟨rigid,i,hi,by omega,.inl m⟩
  have zγ : γ = 0 := by omega
  obtain ⟨p,q,nq,a,c,out⟩ := logPair z τ B hd logF (by omega)
  obtain ⟨i,hi,hit⟩ := logObstruction z τ B comp nq a c out
  exact ⟨rigidAt z τ B pos ⟨i,hi,hit⟩,i,hi,hit,.inr ⟨zγ,by omega⟩⟩

theorem horizontalBranch : OnHorizontal := by
  intro s t f' hs hd hi hu ns arc u L cl gi cmp sm miss small res horiz neg comp
  have pos : 0 < f'.totalDegree := by omega
  let τ' := Classical.choice (Trace.history pos u.valid)
  let A := Classical.choice (R27Marks69.anchored u)
  have reg := domainRegular f' _ ns
  let tr := nonconstant reg.1
  let _ := (L.finite tr).fintype
  obtain ⟨γ,st,_⟩ := stable u τ' A L tr pos reg
  obtain ⟨j,l,path⟩ := R27Adjoint69.paths pos u.y u.valid
  exact horiz.1 (exceptionalAt u τ' A tr hs hd reg arc neg comp st path).1

theorem reduce : Exceptional → Target := by
  intro h
  apply assembleTarget horizontalBranch
  intro s t f' hs hd hi hu ns arc u L cl gi cmp sm miss small res rigid neg comp
  apply h s t f' hs hd hi hu ns arc cl gi cmp sm miss small res rigid neg _ comp
  intro τ' A S
  have pos : 0 < f'.totalDegree := by omega
  have reg := domainRegular f' _ ns
  let tr := nonconstant reg.1
  let _ := (L.finite tr).fintype
  obtain ⟨γ,st,_⟩ := stable u τ' A L tr pos reg
  obtain ⟨j,l,path⟩ := R27Adjoint69.paths pos u.y u.valid
  obtain ⟨_,i,fix,hit,_⟩ := exceptionalAt u τ' A tr hs hd reg arc neg comp st path
  exact ⟨i,fix,hit⟩

section Weights
variable (tr : Transcendental ℚ f) [Fintype (Mark (pencil target z))]
local notation "d" => marks z τ B P tr
local notation "F" => R27Fibre60.E f
local notation "W₀" => space d

/-- Moving by an affine multiplier only gives inclusion in the higher window.
Compute its intersection before taking dimensions, retaining finite zeros. -/
theorem deficitNonneg (reg : R27Classification58.Regular f) {γ : ℕ}
    (st : R27Degree70.Stable z τ B P tr γ) (k : Mark P → ℤ)
    (nonempty : 0 < finrank F (W₀ k)) :
    0 ≤ defect z τ B P tr k := by
  have : Nontrivial (W₀ k) := Module.nontrivial_of_finrank_pos nonempty
  obtain ⟨⟨w,hw⟩,ne⟩ := exists_ne (0 : W₀ k)
  have nw : w ≠ 0 := fun h => ne (Subtype.ext h)
  obtain ⟨⟨p,hp⟩,order⟩ := (R27Degree70.mem d k w).mp hw
  let a := fun x => ((d).v x).v w
  let φ := LinearMap.mulRight F w
  have inj : Function.Injective φ := fun _ _ he => mul_right_cancel₀ nw he
  have test (b : Mark P → ℤ) (u : K₀) (aff : u ∈ Set.range (toField f)) :
      φ u ∈ W₀ b ↔ u ∈ W₀ (b+a) := by
    obtain ⟨q,hq⟩ := aff
    rw [R27Degree70.mem,R27Degree70.mem]
    have aff' : φ u ∈ Set.range (toField f) := ⟨q*p,by rw [map_mul,hq,hp]; rfl⟩
    refine and_congr (iff_of_true aff' ⟨q,hq⟩) (forall_congr' fun x => ?_)
    by_cases nu : u = 0
    · simp [nu]
    change u*w = 0 ∨ _ ≤ ((d).v x).v (u*w) ↔ _
    rw [((d).v x).product nu nw,or_iff_right (mul_ne_zero nu nw),or_iff_right nu,Pi.add_apply]
    unfold a
    omega
  obtain ⟨b,hb⟩ := st.2
  let l := fun x => max (k x) (max (b x) (b x - a x))
  have kl : k ≤ l := fun x => le_max_left _ _
  have hl := hb l (fun x => (le_max_left (b x) (b x - a x)).trans (le_max_right _ _))
  have ha := hb (l+a) (fun x => sub_le_iff_le_add.mp ((le_max_right (b x) (b x - a x)).trans (le_max_right _ _)))
  let U := W₀ k
  let V := (W₀ (l+a)).map φ
  have sub : U ⊔ V ≤ W₀ l := by
    apply sup_le (incl d kl)
    rintro _ ⟨u,h,rfl⟩
    exact (test l u ((R27Degree70.mem d _ _).mp h).1).mpr h
  have eq : U ⊓ V = (W₀ (k+a)).map φ := by
    ext x
    constructor
    · rintro ⟨uk,u,hu,rfl⟩
      exact ⟨u,(test k u ((R27Degree70.mem d _ _).mp hu).1).mp uk,rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨(test k u ((R27Degree70.mem d _ _).mp hu).1).mpr hu,
      u,incl d (add_le_add_left kl a) hu,rfl⟩
  have dim (r : Mark P → ℤ) : finrank F ((W₀ r).map φ) = finrank F (W₀ r) :=
    ((W₀ r).equivMapOfInjective φ inj).finrank_eq.symm
  have fin := finiteSpace z τ B P tr reg
  let _ := fin k
  let _ := fin l
  let _ := fin (l+a)
  have fv : Module.Finite F V := Module.Finite.equiv ((W₀ (l+a)).equivMapOfInjective φ inj)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [eq,dim,show finrank F V = _ from dim (l+a)] at e
  have le := Submodule.finrank_mono sub
  have lo : 0 ≤ k+a := by
    intro x
    have h := (order x).resolve_left nw
    change 0 ≤ k x + ((d).v x).v w
    omega
  have good := increasing z τ B P tr reg lo
  have degAdd (r : Mark P → ℤ) : deg (r+a) = deg r + deg a := by
    simp only [deg,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  rw [show defect z τ B P tr 0 = 0 by simp [defect,deg,constantRank z τ B P tr reg]] at good
  unfold defect at ha hl good ⊢
  rw [degAdd] at ha good
  change _ = finrank F (W₀ k) + _ at e
  omega

omit [Fintype (Mark (pencil target z))] in
include tr in
theorem smallRank (V : Submodule F K₀) [Module.Finite F V]
    {n : ℕ} (hn : n < f.totalDegree) (U : Submodule ℚ R) (sub : U ≤ Bideg n)
    (t : K₀) (nt : t ≠ 0) (into : ∀ p ∈ U, inc p * t ∈ V) :
    finrank ℚ U ≤ finrank F V := by
  let φ := LinearMap.mulRight F t
  let L := V.comap φ
  let ψ := LinearMap.codRestrict V (φ.comp L.subtype) (fun u => u.property)
  have inj : Function.Injective ψ := fun _ _ h => Subtype.ext (mul_right_cancel₀ nt (congrArg Subtype.val h))
  have fin := Module.Finite.of_injective ψ inj
  have finU := Submodule.finiteDimensional_of_le sub
  let q := (Ideal.Quotient.mk (Ideal.span {f})).toRatAlgHom.toLinearMap.comp U.subtype
  have iq : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro p hp
    apply Subtype.ext
    change p.val = 0
    by_contra np
    have dv : f ∣ p.val := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    obtain ⟨u,e⟩ := dv
    have b := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (sub p.property)
    have ne : f*u ≠ 0 := e ▸ np
    rw [e,MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)] at b
    omega
  have le := R27Reached71.restrictRank L tr U (fun p hp => into p hp)
  change finrank ℚ (LinearMap.range q) ≤ _ at le
  rw [LinearMap.finrank_range_of_inj iq] at le
  exact le.trans (LinearMap.finrank_le_finrank_of_injective inj)

def allowance (a : ℕ) (x : Mark P) := ((d).v x).v ((d).a x) + (a:ℤ) - 1

omit [Fintype (Mark (pencil target z))] in
theorem familyRank (reg : R27Classification58.Regular f) {a n j : ℕ}
    (hn : n < f.totalDegree) (fam : Family z τ B a n j) :
    (n+1)*(n+2) ≤ 2 * finrank F (W₀ (allowance z τ B tr a)) + j := by
  obtain ⟨U,sub,h,t,nt,all⟩ := fam
  let _ := ((P).finite tr).fintype
  let _ := finiteSpace z τ B P tr reg (allowance z τ B tr a)
  refine h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (smallRank tr _ hn U sub t nt ?_)) j)
  intro p hp
  obtain ⟨q,eq,paid⟩ := all p hp
  rw [← eq,R27Degree70.mem]
  refine ⟨⟨R27Fibre60.j f q,toField_j f q⟩,?_⟩
  intro x
  by_cases zero : q = 0
  · exact .inl (by rw [zero,map_zero])
  have hf : f ∈ Algebra.adjoin ℚ ({f} : Set R) := Algebra.subset_adjoin (Set.mem_singleton _)
  have hg : f - (z.fixed.r:R) ∈ Algebra.adjoin ℚ ({f} : Set R) := sub_mem hf (natCast_mem _ _)
  have eqg : ((d).v x).v g = 0 := (Poles.St d x).trivial ⟨g,memField hg⟩ (Seat59.inc_ne z.fixed.genuine)
  have le := paid (R27Marks69.idx z P tr x) zero
  change 1 ≤ ((d).v x).v (inc q * (d).a x) + max 0 (((d).v x).v g) + a at le
  have nq : inc q ≠ 0 := Seat59.inc_ne zero
  rw [eqg,((d).v x).product nq ((d).nonzero x)] at le
  right
  unfold allowance
  omega

/-- Two simultaneous rank inequalities and a weighted lower bound.
No composition, duality, or lift hypothesis is used. -/
theorem comparison {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree)
    (reg : R27Classification58.Regular f) (arc : ArcPair s t (liftRat f)) (neg : ¬ Multiplicative f)
    {γ : ℕ} (st : R27Degree70.Stable z τ B P tr γ)
    {pos : 0 < f.totalDegree} {j l : ℕ} (path : CostPath pos z.y j l) :
    γ ≤ finrank F (W₀ (ordinary z τ B P tr)) ∧
    γ + ∑ x, weight P x ≤ finrank F (W₀ (logOrders z τ B P tr 1)) + 1 ∧
    (γ:ℤ) - (if γ = 0 then 2 else 1) ≤ deg (ordinary z τ B P tr) ∧
    0 < signed z τ B P tr ∧
    (∑ x, ((d).v x).v (partialAt z τ B P tr x) * (weight P x:ℤ)) < -(f.totalDegree:ℤ) := by
  have fr := sectorFrame z τ B P tr hs arc
  have big := Degree70Apply.forcedPositive z τ B P tr hs hd reg arc neg st
  obtain ⟨o,b⟩ := R27Reached71.deficits z τ B tr pos reg st path
  have pr : Prime (f-(z.fixed.r:R)) := by simpa using primeLevel hs arc z.fixed.r
  obtain ⟨a,c⟩ := families z τ B pr.squarefree hd path
  have u := familyRank z τ B tr reg (by omega : f.totalDegree-3 < f.totalDegree) a
  have v := familyRank z τ B tr reg (by omega : f.totalDegree-2 < f.totalDegree) c
  have e : allowance z τ B tr 0 = ordinary z τ B P tr := by
    funext x
    rw [allowance,(compareOrder z τ B P tr fr x).2]
    omega
  have e' : allowance z τ B tr 1 = logOrders z τ B P tr 1 := by
    funext x
    simp [allowance,logOrders]
  rw [e,show f.totalDegree-3+1 = f.totalDegree-2 by omega,
    show f.totalDegree-3+2 = f.totalDegree-1 by omega,mul_comm] at u
  rw [e',show f.totalDegree-2+1 = f.totalDegree-1 by omega,
    show f.totalDegree-2+2 = f.totalDegree by omega,mul_comm] at v
  unfold ordSize at o
  unfold logSize at b
  have r : γ ≤ finrank F (W₀ (ordinary z τ B P tr)) := by omega
  have r' : γ + ∑ x, weight P x ≤ finrank F (W₀ (logOrders z τ B P tr 1)) + 1 := by omega
  have eq := signedDegree z τ B P tr fr
  have logBound := deficitNonneg z τ B tr reg st (logOrders z τ B P tr 1) (by omega)
  rw [defect,logSum,Nat.cast_one,one_mul] at logBound
  have bound : (γ:ℤ) - (if γ = 0 then 2 else 1) ≤ deg (ordinary z τ B P tr) := by
    split
    · omega
    have lower := deficitNonneg z τ B tr reg st (ordinary z τ B P tr) (by omega)
    unfold defect at lower
    omega
  obtain ⟨x,hx⟩ := (P).punctured tr
  let w : Mark P := ⟨x,hx⟩
  have n := ((counted P tr w).2.1).trans_le (Finset.single_le_sum
    (f := weight P) (fun i _ => Nat.zero_le _) (Finset.mem_univ w))
  have sign : 0 < signed z τ B P tr := by split at bound <;> omega
  have trace := traceDegree z τ B P tr pos reg fr
  exact ⟨r,r',bound,sign,by omega⟩
end Weights

section Arithmetic
variable {s t : ℝ}

/-- Neither arithmetic alternative can coexist with the chosen arc. -/
theorem sieveGuards (arc : ArcPair s t (liftRat f)) :
    ¬ ParityLevels f ∧ ¬ ResidueLevels f := by
  have no : ¬ LandauFew f := by
    intro few
    apply missing_natural ((far_iff _ _).mpr ((transfer_landau f).mp few))
    exact arc.2.2.mono (Set.subset_univ _) (Set.Subset.refl _)
  exact ⟨fun h => no (parity_few h),fun h => no (residue_few h)⟩

theorem oneString (Y : Seat59.Fixed f) (pos : 0 < f.totalDegree)
    (comp : Composed Y) (rigid : RigidPole Y) {m : ℕ} (hm : 0 < m) :
    Y.adj.W m = ⊥ ∨ ∃ q : R, StringAt Y m q 0 ∧
      ∀ p ∈ Y.adj.W m, ∃ c : ℚ, p = MvPolynomial.C c * q := by
  rcases stringAt Y pos comp m with empty|⟨q,n,H⟩
  · exact .inl empty
  have n0 : n = 0 := by
    have r := (commonLimit Y pos comp m).2 rigid hm
    rw [H.2.2.2.2.2] at r
    omega
  subst n
  refine .inr ⟨q,H,fun p hp => ?_⟩
  obtain ⟨a,le,h⟩ := (H.2.2.2.1 p).mp hp
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero le),baseC] at h
  exact ⟨_,h⟩

/-- One primitive generator works in all its multiples, chosen before k.
Its powers remain nonzero after passing to the original marked quotient. -/
theorem primitiveAt (Y : Seat59.Fixed f) (hs : s < t) (arc : ArcPair s t (liftRat f))
    (pos : 0 < f.totalDegree) (comp : Composed Y) (rigid : RigidPole Y)
    {m : ℕ} (hm : 0 < m) :
    Y.adj.W m = ⊥ ∨ ∃ q : R, StringAt Y m q 0 ∧
      ∀ k : ℕ, 0 < k → q^k ∈ Y.adj.W (m*k) ∧ closedMap Y (q^k) ≠ 0 ∧
        ∀ p ∈ Y.adj.W (m*k), ∃ c : ℚ, p = MvPolynomial.C c * q^k ∧
          closedMap Y p = closedMap Y (MvPolynomial.C c) * closedMap Y q ^ k := by
  rcases oneString Y pos comp rigid hm with empty|⟨q,H,_⟩
  · exact .inl empty
  have pr : Prime (g0 Y) := by simpa [g0] using primeLevel hs arc Y.r
  refine .inr ⟨q,H,fun k hk => ?_⟩
  have fit := Y.adj.raise H.1 k
  have surv : ¬ g0 Y ∣ q^k := fun e => H.2.1 (pr.dvd_of_dvd_pow e)
  have nq : q^k ≠ 0 := fun e => surv (e.symm ▸ dvd_zero _)
  refine ⟨fit,fun h => surv (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h)),?_⟩
  rcases oneString Y pos comp rigid (Nat.mul_pos hm hk) with zero|⟨v,_,basis⟩
  · rw [zero] at fit
    exact (nq fit).elim
  obtain ⟨b,eb⟩ := basis _ fit
  have nb : b ≠ 0 := fun z' => nq (by rw [eb,z',map_zero,zero_mul])
  intro p hp
  obtain ⟨a,ea⟩ := basis _ hp
  have e : p = MvPolynomial.C (a/b) * q^k := by
    rw [ea,eb,← mul_assoc,← map_mul,div_mul_cancel₀ _ nb]
  exact ⟨_,e,by rw [e,map_mul,map_pow]⟩

/-- On this same selection the strict comparison already fails separately
from the ordinary degree equation, even when the latter is unavailable. -/
theorem obstructLift (tr : Transcendental ℚ f) [Fintype (Mark P)]
    (hs : s < t) (hd : 2 < f.totalDegree) (reg : R27Classification58.Regular f)
    (arc : ArcPair s t (liftRat f)) (neg : ¬ Multiplicative f) (comp : Composed z.fixed)
    {γ : ℕ} (st : R27Degree70.Stable z τ B P tr γ)
    {pos : 0 < f.totalDegree} {j l : ℕ} (path : CostPath pos z.y j l) :
    (¬ ParityLevels f ∧ ¬ ResidueLevels f) ∧
    (∀ (m : ℕ), 0 < m → ∀ V : Submodule ℚ R, Lift z τ B P tr m V →
      (finrank ℚ (V ⊓ z.fixed.adj.W m : Submodule ℚ R) : ℤ) ≤
        1 + ((γ:ℤ) - defect z τ B P tr (logOrders z τ B P tr m)) + overlap z τ B m V) ∧
    (deg (ordinary z τ B P tr) = 2*(γ:ℤ)-2 → ¬ Budget z τ B P tr γ) := by
  have rig := (exceptionalAt z τ B tr hs hd reg arc neg comp st path).1
  have upper (m : ℕ) (hm : 0 < m) (V : Submodule ℚ R) (_ : Lift z τ B P tr m V) :
      (finrank ℚ (V ⊓ z.fixed.adj.W m : Submodule ℚ R) : ℤ) ≤
        1 + ((γ:ℤ) - defect z τ B P tr (logOrders z τ B P tr m)) + overlap z τ B m V := by
    have fin := Submodule.finiteDimensional_of_le (R27Plane65.oldBound z.fixed m)
    have le := (Submodule.finrank_mono (inf_le_right : V ⊓ z.fixed.adj.W m ≤ z.fixed.adj.W m)).trans
      ((commonLimit z.fixed pos comp m).2 rig hm)
    have h := st.1 (logOrders z τ B P tr m)
    omega
  refine ⟨sieveGuards arc,upper,fun eq bud => ?_⟩
  have du := (dualityIff z τ B P tr reg st _).mpr eq
  have adj := adjunction z τ B P tr reg st (sectorFrame z τ B P tr hs arc) du
  obtain ⟨m,V,hm,lift,lt⟩ := (budgetIff z τ B P tr adj).mp bud
  exact lt.not_ge (upper m hm V lift)
end Arithmetic

section Geometry
/-- Actual geometric containment, stronger than membership in the auxiliary
finite list of positive values. -/
theorem verticalAt (i : Branch z.y) (hit : 0 < ((boundary z.y τ).v i).v g) :
    locus z.y i ⊆ fibre z.y z.free z.fixed.r := by
  let y := eta z.y i
  let e := atField z.y y
  let v := (boundary z.y τ).v i
  have mem : y ∈ fibre z.y z.free z.fixed.r := by
    by_contra off
    obtain ⟨C⟩ := dataExists z.y
    obtain ⟨b,ub⟩ := R27Line65.off z.y z.free z.fixed.r y off
    obtain ⟨w,uw,eq⟩ := Origin62.Division.frames b (C.l y)
    let h := germ z.y.L (R27Line65.sectionAt z.y z.fixed.r) y trivial
    have unit : IsUnit (C.l y h) := (eq h).symm ▸ uw.mul ub
    have zero := unitVal v e (atField_inj z.y y) (alignment z.y τ i).1 unit
    have t : e (C.l y h) = g * e (C.pen y) := by
      unfold h
      rw [R27Line65.secEq,map_sub,map_mul,map_natCast,
        show e (C.l y (val z.y y false)) = inc f * e (C.pen y) from numerator z C y,
        map_sub,map_natCast,sub_mul]
      rfl
    have nb : e (C.pen y) ≠ 0 := left_ne_zero_of_mul ((seedAt C y).symm ▸ seedNe C :
      atField z.y y (C.pen y) * vol z.y C.l y ≠ 0)
    have ng : g ≠ 0 := Seat59.inc_ne z.fixed.genuine
    rw [t,v.product ng nb,show v.v g + v.v (e (C.pen y)) = max 0 (v.v g) from penOrder z τ C i,
      max_eq_right hit.le] at zero
    exact hit.ne' zero
  rw [← show closure {y} = locus z.y i from R27Terminal63.Components.generic z.y i]
  exact closure_minimal (Set.singleton_subset_iff.mpr mem) (fibreClosed z.y z.free _)

/-- The fixed positive component cannot occur as any original chart ring. -/
theorem exceptionalLevel (h : PositiveFibre z) :
    z.fixed.r ∈ vertical z.y z.free ∧
    z.fixed.r ∈ positiveValues z.y τ ∧ ¬ R27Real66.General z τ z.fixed.r ∧
    ∃ i, fixedAt D i ∧ locus z.y i ⊆ fibre z.y z.free z.fixed.r ∧
      ∀ j, ((D).v i).R ≠ (z.fixed.D.v j).R := by
  obtain ⟨i,fix,hit⟩ := h τ B
  have div := verticalAt z τ i hit
  have vert : z.fixed.r ∈ vertical z.y z.free := ⟨i,fun _ hx => div hx⟩
  refine ⟨vert,Set.mem_iUnion.mpr ⟨i,Or.inr hit⟩,fun h' => h' 1 ?_,i,fix,div,?_⟩
  · exact (show z.fixed.r ∈ excluded z.y τ z.free from .inl (.inl vert))
  intro j eq
  have inv : g⁻¹ ∈ ((D).v i).R := eq.symm ▸ z.fixed.inv j
  have ng : g ≠ 0 := Seat59.inc_ne z.fixed.genuine
  rw [← one_div,((D).v i).quotient one_ne_zero ng,((D).v i).one] at inv
  exact hit.not_ge inv

theorem actualPole (pos : 0 < f.totalDegree) (rigid : RigidPole z.fixed) :
    ∃ i, fixedAt D i ∧ ((D).v i).v g < 0 := by
  by_contra! nonneg
  have test : ∀ i, fixedAt D i → g * (D).a i ^ 0 ∈ ((D).v i).R := by
    intro i fix
    rw [pow_zero,mul_one]
    exact (((D).v i).regular _).mpr (.inr (nonneg i fix))
  obtain ⟨m,p,np,_,h⟩ := saturate D test
  by_cases hm : 0 < 0+m
  · exact (rigidIff z.fixed).mp rigid ((poleCriterion z.fixed pos).mp ⟨_,p,hm,np,h⟩)
  have e := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (R27Plane65.oldBound z.fixed _ h)
  rw [MvPolynomial.totalDegree_mul_of_isDomain z.fixed.genuine np,R27Terminal63.degreeShift,
    show 0+m=0 by omega,mul_zero] at e
  omega

end Geometry
end R27Exclude73
end
