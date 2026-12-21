import R27Growth68
import R27Intersection68

noncomputable section
namespace R27Adjoint69
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting Surface Leaves)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 5000

/-- Twice the number of scalar conditions. Costs include every residue conjugate. -/
def bill (r n : ℕ) := r * (n * (n+1))

/-- Both totals follow one and the same sequence of actual modifications. -/
def stepCosts {f : R} (p q : State f × ℕ × ℕ) : Prop :=
  ∃ (a : Centre p.1) (m : Modification a q.1) (_ : Nonempty (Presentation a m))
    (b : ℕ), EndCharts64.Incident a b ∧
      q.2.1 = p.2.1 + bill (Module.finrank ℚ a.K) (a.k-1) ∧
      q.2.2 = p.2.2 + bill (Module.finrank ℚ a.K) (b+a.k-2)

def CostPath {f : R} (hd : 0 < f.totalDegree) (y : State f) (j l : ℕ) : Prop :=
  Relation.ReflTransGen stepCosts ((Origin62.projective61 f hd).1,0,0) (y,j,l)

def ordSize (d : ℕ) := (d-1)*(d-2)
def logSize (d : ℕ) := d*(d-1)

/-- Regularity of one normalized rational reading in every stalk. -/
def Fits {f : R} (y : State f) (M : y.G.X.Modules) (n cost : ℕ) : Prop :=
  ∃ W : Submodule ℚ R, W ≤ Bideg n ∧ (n+1)*(n+2) ≤ 2 * Module.finrank ℚ W + cost ∧
    ∃ (c : StalkCoordinates M) (h : Seat58.Kxy), h ≠ 0 ∧
      ∀ P ∈ W, ∀ z : y.G.X, ∃ u : O z,
        EndCharts64.atField y z u * R27Step66.vol y c z = Seat58.inc P * h

def NextPowers {B A : Type} [CommRing B] [CommRing A] (φ : B →+* A) (t : A) : Prop :=
  ∃ n : ℕ, t^n ∈ Set.range φ ∧ t^(n+1) ∈ Set.range φ

def AffinePowers (f : R) : Prop :=
  ∃ φ : FibreRing f →ₐ[E f] Polynomial (E f),
    Function.Injective φ ∧ NextPowers φ.toRingHom Polynomial.X

def UnitPowers (f : R) : Prop :=
  ∃ φ : R27Sector66.generic f →+* LP, Function.Injective φ ∧
    (∀ p : Polynomial L, φ (R27Sector66.embed f (pol f p)) =
      LaurentPolynomial.C (algebraMap (Polynomial L) Kt p)) ∧
    NextPowers φ (LaurentPolynomial.T 1) ∧ NextPowers φ (LaurentPolynomial.T (-1))

/-- The connected map and affine chart remain geometric inputs. -/
def Link69 {f : R} {Y : Seat59.Fixed f} (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, ∃ h : R27Intersection68.Numerical p,
    (∀ x, R27Transverse67.PrincipalPair p (R27Intersection68.realized p h).frame x) →
    ∀ g : Y.G.X ⟶ P.T, R27Intersection68.Ratio.Presents p P g →
      ∃ S : R27Transverse67.Stein P (R27Intersection68.realized p h),
        R27Intersection68.Comparison.GenericSquare p S g ∧ S.LineChart

def Remainder69 (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      ¬AdjSection z.y →
      (∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j) →
      (let A := Meeting.A z t m
       (Composed A → (∀ j l, CostPath hd z.y j l → logSize f.totalDegree ≤ l + 2) →
          AffinePowers f ∨ UnitPowers f ∨ R27Composed67.Alternatives A) ∧
       (GenericPair A → RigidPole A → Link69 (onMeeting z t m P)))


open Module (finrank)
open EndCharts64 R27Line65 R27Step66

section Jets
variable {B F : Type} [CommRing B] [Algebra ℚ B]
  [Field F] [Algebra ℚ F] [Module.Finite ℚ F]

/-- Representatives of the jets mod (u,v^n), one residue coefficient per layer. -/
theorem stripJet (u v : B) (ρ : B →+* F) (onto : Function.Surjective ρ)
    (ker : RingHom.ker ρ = Ideal.span {u,v}) (n : ℕ) :
    ∃ W : Submodule ℚ B, Module.Finite ℚ W ∧ finrank ℚ W ≤ n * finrank ℚ F ∧
      ∀ a : B, ∃ b ∈ W, ∃ x y : B, a - b = u*x + v^n*y := by
  let p := ρ.toRatAlgHom.toLinearMap
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  induction n with
  | zero =>
    refine ⟨⊥,inferInstance,by simp,fun a => ⟨0,Submodule.zero_mem _,0,a,?_⟩⟩
    simp
  | succ n ih =>
    obtain ⟨W,fin,bnd,H⟩ := ih
    let g := LinearMap.mul ℚ B v
    refine ⟨LinearMap.range s ⊔ W.map g,inferInstance,?_,fun a => ?_⟩
    · rw [Nat.succ_mul,add_comm (n * _)]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add
        (LinearMap.finrank_range_le s) ((Submodule.finrank_map_le _ _).trans bnd))
    have h : a - s (ρ a) ∈ Ideal.span {u,v} := by
      rw [← ker,RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hs (ρ a)).symm
    obtain ⟨x,y,e⟩ := Ideal.mem_span_pair.mp h
    obtain ⟨b,hb,k,l,ek⟩ := H y
    refine ⟨s (ρ a) + v*b,Submodule.add_mem_sup ⟨_,rfl⟩ ⟨b,hb,rfl⟩,x+v*k,l,?_⟩
    rw [pow_succ]
    linear_combination -e + v*ek

/-- The triangle is an upper bound. The lifting map need only be rational-linear. -/
theorem planeJet (u v : B) (ρ : B →+* F) (onto : Function.Surjective ρ)
    (ker : RingHom.ker ρ = Ideal.span {u,v}) (n : ℕ) :
    ∃ W : Submodule ℚ B, Module.Finite ℚ W ∧ 2 * finrank ℚ W ≤ bill (finrank ℚ F) n ∧
      ∀ a : B, ∃ b ∈ W, a - b ∈ RingHom.ker ρ ^ n := by
  induction n with
  | zero => exact ⟨⊥,inferInstance,by simp,fun _ => ⟨0,Submodule.zero_mem _,by simp⟩⟩
  | succ n ih =>
    obtain ⟨W,fin,bnd,H⟩ := ih
    obtain ⟨U,fU,bU,H'⟩ := stripJet u v ρ onto ker (n+1)
    let g := LinearMap.mul ℚ B u
    refine ⟨U ⊔ W.map g,inferInstance,?_,fun a => ?_⟩
    · refine (Nat.mul_le_mul_left 2 ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add bU (Submodule.finrank_map_le _ _)))).trans ?_
      unfold bill at *
      nlinarith
    obtain ⟨d,hd,x,y,e⟩ := H' a
    obtain ⟨b,hb,eb⟩ := H x
    refine ⟨d+u*b,Submodule.add_mem_sup hd ⟨b,hb,rfl⟩,?_⟩
    rw [show a-(d+u*b) = u*(x-b)+v^(n+1)*y by linear_combination e]
    have hu : u ∈ RingHom.ker ρ := ker.symm ▸ Ideal.subset_span (by simp)
    have hv : v ∈ RingHom.ker ρ := ker.symm ▸ Ideal.subset_span (by simp)
    apply Ideal.add_mem
    · rw [pow_succ']
      exact Ideal.mul_mem_mul hu eb
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hv _)

theorem jetBound (u v : B) (ρ : B →+* F) (onto : Function.Surjective ρ)
    (ker : RingHom.ker ρ = Ideal.span {u,v}) (n : ℕ) :
    Module.Finite ℚ (B ⧸ RingHom.ker ρ ^ n) ∧
    2 * finrank ℚ (B ⧸ RingHom.ker ρ ^ n) ≤ bill (finrank ℚ F) n := by
  obtain ⟨W,fin,bnd,H⟩ := planeJet u v ρ onto ker n
  let q := (Ideal.Quotient.mk (RingHom.ker ρ ^ n)).toRatAlgHom.toLinearMap.comp W.subtype
  have sur : Function.Surjective q := by
    intro a
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,hb,h⟩ := H t
    exact ⟨⟨b,hb⟩,(Ideal.Quotient.eq.mpr h).symm⟩
  exact ⟨Module.Finite.of_surjective q sur,(Nat.mul_le_mul_left _ (LinearMap.finrank_le_finrank_of_surjective sur)).trans bnd⟩

end Jets

section Step
open IsLocalRing
variable {f : R} {x y : State f} {a : Centre x}

def Tracks (x : State f) {M : x.G.X.Modules} (c : StalkCoordinates M) (n cost : ℕ) : Prop :=
  ∃ W : Submodule ℚ R, W ≤ Bideg n ∧ (n+1)*(n+2) ≤ 2 * finrank ℚ W + cost ∧
    ∃ h : Seat58.Kxy, h ≠ 0 ∧ ∀ P ∈ W, ∀ z : x.G.X, ∃ u : O z,
      atField x z u * vol x c z = Seat58.inc P * h

theorem Tracks.fits {M : x.G.X.Modules} {c : StalkCoordinates M} {n j : ℕ}
    (w : Tracks x c n j) : Fits x M n j := by
  obtain ⟨W,sub,bnd,rest⟩ := w
  exact ⟨W,sub,bnd,c,rest⟩

theorem impose (a : Centre x) {M : x.G.X.Modules} (line : IsLine M)
    (c : StalkCoordinates M) {W : Submodule ℚ R} [Module.Finite ℚ W]
    {h : Seat58.Kxy} (test : ∀ P ∈ W, ∃ u : O a.pt, atField x a.pt u * vol x c a.pt =
      Seat58.inc P * h) (n : ℕ) :
    ∃ V : Submodule ℚ R, V ≤ W ∧ 2*finrank ℚ W ≤ 2*finrank ℚ V + bill (finrank ℚ a.K) n ∧
      ∀ P ∈ V, ∃ u ∈ maximalIdeal (O a.pt) ^ n,
        atField x a.pt u * vol x c a.pt = Seat58.inc P * h := by
  obtain ⟨s,_⟩ := Origin62.Residue.smooth a
  let _ := s.toAlgebra
  let ρ := a.residue.symm.toRingHom.comp (residue (O a.pt))
  have ker : RingHom.ker ρ = maximalIdeal (O a.pt) := by
    rw [← ker_residue]
    ext r
    exact (map_eq_zero_iff _ a.residue.symm.injective)
  obtain ⟨_,u,v,gen,_⟩ := incident a
  obtain ⟨fin,bnd⟩ := jetBound u v ρ (a.residue.symm.surjective.comp residue_surjective)
    (ker.trans gen) n
  choose k hk using fun p : W => test p.val p.property
  let e : W →+ O a.pt :=
    { toFun := k
      map_zero' := by
        apply atField_inj x _
        apply mul_right_cancel₀ (vol_ne x c line a.pt)
        rw [hk,Submodule.coe_zero,map_zero,map_zero,zero_mul,zero_mul]
      map_add' := by
        intro p q
        apply atField_inj x _
        apply mul_right_cancel₀ (vol_ne x c line a.pt)
        rw [hk,Submodule.coe_add,map_add,map_add,add_mul,add_mul,hk,hk] }
  let φ := (Ideal.Quotient.mk (RingHom.ker ρ ^ n)).toRatAlgHom.toLinearMap.comp e.toRatLinearMap
  refine ⟨(LinearMap.ker φ).map W.subtype,?_,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · rw [Submodule.finrank_map_subtype_eq]
    have := LinearMap.finrank_range_add_finrank_ker φ
    have := (Nat.mul_le_mul_left 2 (Submodule.finrank_le (LinearMap.range φ))).trans bnd
    omega
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨k p,?_,hk p⟩
  rw [← ker]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hp)

theorem carry (m : Modification a y) {M : x.G.X.Modules} {N : y.G.X.Modules}
    (line : IsLine M) (c : StalkCoordinates M) (d : StalkCoordinates N)
    {n cost j : ℕ} (old : Tracks x c n cost)
    (law : ∃ t : Seat58.Kxy, t ≠ 0 ∧ ∀ (z : y.G.X) (e : O z), e ∈ (O z)⁰ →
      idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} →
      ∃ v : O z, IsUnit v ∧ atField y z v * vol y d z =
        atField y z e ^ j * t * vol x c (m.g z)) :
    Tracks y d n (cost + bill (finrank ℚ a.K) j) := by
  obtain ⟨W,sub,bnd,h,nh,test⟩ := old
  let _ := Submodule.finiteDimensional_of_le sub
  obtain ⟨V,le,lost,van⟩ := impose a line c (fun P p => test P p a.pt) j
  obtain ⟨t,nt,eq⟩ := law
  refine ⟨V,le.trans sub,by omega,h*t,mul_ne_zero nh nt,fun P p z => ?_⟩
  obtain ⟨e,re,he⟩ := Origin62.Division.generator _ m.generic.cartier z
  obtain ⟨w,_,ew⟩ := eq z e re (by rw [sameExceptional]; exact he)
  let I := vanishing ({a.pt} : Set x.G.X)
  have atX (q : x.G.X) : ∃ u ∈ idealAt I q ^ j,
      atField x q u * vol x c q = Seat58.inc P * h := by
    by_cases hz : q = a.pt
    · subst q
      rw [show idealAt I a.pt = _ from Origin62.Division.atClosed a.pt (x.closed _ a.mem)]
      exact van P p
    obtain ⟨u,r⟩ := test P (le p) q
    refine ⟨u,?_,r⟩
    rw [Origin62.offSupport I q (by
      change q ∉ (I.support : Set x.G.X)
      rw [Origin62.Successor.centreSupport a]
      exact hz),Ideal.top_pow]
    trivial
  obtain ⟨u,hu,eu⟩ := atX (m.g z)
  have mem := Ideal.mem_map_of_mem (m.g.stalkMap z).hom hu
  rw [Ideal.map_pow,← Successor63.pull_eq,he,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mem
  obtain ⟨q,hq⟩ := mem
  rw [← readPull m,hq,map_mul,map_pow] at eu
  refine ⟨q*w,?_⟩
  rw [map_mul,mul_assoc,ew,← mul_assoc (Seat58.inc P),← eu]
  ring

abbrev plain (C : Data x) := C.laws.step C.c C.l
abbrev seed (C : Data x) := readG x C.l (germ x.L (x.s 1) (ξ x) trivial)

theorem seedNe (C : Data x) : seed C ≠ 0 := by
  obtain ⟨e,he⟩ := planeDen x
  obtain ⟨u,hu,eq⟩ := Origin62.Division.frames e (C.l (ξ x))
  have unit : IsUnit (C.pen (ξ x)) := by unfold Data.pen; rw [eq]; exact hu.mul he
  exact (map_ne_zero_iff _ (rho x).injective).mpr unit.ne_zero

theorem seedAt (C : Data x) (z : x.G.X) :
    atField x z (C.pen z) * vol x C.l z = seed C :=
  (R27Step66.value x C.l z (U := ⊤) trivial (x.s 1)).symm

/-- Removing the wall changes the exponent from b+k-2 to k-1. -/
theorem adjStep (m : Modification a y) (C : Data x) (D : Data y) {b : ℕ}
    (hb : Incident a b) :
    ∃ t : Seat58.Kxy, t ≠ 0 ∧ ∀ (z : y.G.X) (e : O z), e ∈ (O z)⁰ →
    idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} →
    ∃ v : O z, IsUnit v ∧ atField y z v * vol y (plain D) z =
      atField y z e ^ (a.k-1) * t * vol x (plain C) (m.g z) := by
  obtain ⟨t,nt,_,det⟩ := determinantStep m hb C.c D.c
  refine ⟨seed D / (seed C*t),div_ne_zero (seedNe D) (mul_ne_zero (seedNe C) nt),?_⟩
  intro z e re he
  obtain ⟨w,hw,hk⟩ := det z e re he
  obtain ⟨u,hu,ep⟩ := orderedUnit m z e re he (C.l _) (D.l _)
  have pen : (m.g.stalkMap z).hom (C.pen (m.g z)) = e^a.k * (u * D.pen z) := ep 1
  have eq := seedAt C (m.g z)
  rw [← readPull m,pen,map_mul,map_pow,map_mul] at eq
  unfold plain
  rw [volPair y D.c D.l D.laws,volPair x C.c C.l C.laws]
  apply balance (atField y z) _ e u w hu hw _ _ _ _ _ _ _ _ (seedNe C) (seedNe D) nt _
    (seedAt D z) hk
  rwa [Nat.sub_add_cancel a.pos]

end Step

section Start
open Origin62 R27Initial66 TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra Origin62.integralPlane Seat58.Base.openPlane

theorem windowSize (n : ℕ) : (n+1)*(n+2) ≤ 2 * finrank ℚ (Bideg n) := by
  induction n with
  | zero => rw [rankZero]
  | succ n ih =>
    have e : finrank ℚ (Bideg n) + (n+2) ≤ finrank ℚ (Bideg (n+1)) :=
      R27Composed67.windowStep ℚ n
    nlinarith

abbrev η := genericPoint R27Initial66.Q
abbrev scaleAt (i : Fin 3) := atO _ η (genericChart i) (den i)

theorem scaleUnit (i : Fin 3) : IsUnit (scaleAt i) := by
  have e := congrArg (atO (V ⊓ patchOf i) η ⟨genericChart 2,genericChart i⟩) (ratioOn i i)
  let h : η ∈ V ⊓ patchOf i := ⟨genericChart 2,genericChart i⟩
  rw [map_mul] at e
  erw [EndCharts64.at_res (inf_le_right : V ⊓ patchOf i ≤ patchOf i) η h (den i),
    EndCharts64.at_res (inf_le_left : V ⊓ patchOf i ≤ V) η h (coordOf 2 i),
    EndCharts64.at_res (inf_le_right : V ⊓ patchOf i ≤ patchOf i) η h (coordOf i i)] at e
  have h : coordOf i i = 1 := by
    unfold coordOf
    rw [show (std (R := ℚ) i).d (MvPolynomial.X i) = 1 from (std i).unit,map_one]
  erw [h,map_one] at e
  exact isUnit_of_dvd_one ⟨_,e.symm⟩

/-- The coefficient in the i-th chart is the homogeneous polynomial of
degree n, including the missing power of the third coordinate. -/
theorem homogeneousRead (P : R) {n : ℕ} (bd : P.totalDegree ≤ n) (i : Fin 3) :
    ∃ u : Γ(R27Initial66.Q,patchOf i),
      atO _ η (genericChart i) u =
      atO _ η (genericChart 2) (onPatch (std (R := ℚ) 2).embed P) * scaleAt i ^ n := by
  let p := homogeneous P * (MvPolynomial.X 2)^(n-P.totalDegree)
  have hp : p.IsHomogeneous n := by
    have h := (homogeneous_degree P).mul (MvPolynomial.isHomogeneous_X_pow 2 (n-P.totalDegree))
    rwa [Nat.add_sub_of_le bd] at h
  have hp2 : (std (R := ℚ) 2).d p = P := by
    change (infinity ℚ).d p = _
    rw [show p = _ from rfl,map_mul,Origin62.planeRead,map_pow,
      show (infinity ℚ).d (MvPolynomial.X 2) = 1 from (infinity ℚ).unit,one_pow,mul_one]
  refine ⟨onPatch (std i).embed ((std i).d p),?_⟩
  have a := patchPoly (std i) η (genericChart i) hp
  have b := patchPoly (std 2) η (genericChart 2) hp
  rw [hp2] at b
  have d : Twist.inc η (scaleAt i) * Twist.poly η (std i).H = Twist.poly η (std 2).H :=
    coordinateValue i 2 η (genericChart i)
  apply Twist.inj
  apply ((Twist.unit (std i) η (inChart i (genericChart i))).pow n).mul_left_inj.mp
  rw [a,map_mul (Twist.inc η),map_pow (Twist.inc η)]
  erw [mul_assoc,← mul_pow,d,b]

variable {f : R} (hd : 0 < f.totalDegree)
abbrev originState := (projective61 f hd).1

theorem initialRead (P : R) :
    rho (originState hd) (atO _ η (genericChart 2) (onPatch (std (R := ℚ) 2).embed P)) =
      Seat58.inc P := by
  have h := EndCharts64.planeRead (originState hd) P
  let g : sp R ⟶ R27Initial66.Q := model.base.ι
  have aux (j : sp R ⟶ R27Initial66.Q) [IsOpenImmersion j] (hj : j = g)
      (z : η ∈ (patch j).val) :
      rho (originState hd) (atO _ η z (onPatch j P)) = Seat58.inc P := by
    subst j
    exact h
  exact aux _ actualOpen.symm (genericChart 2)

theorem startTrack {M : R27Initial66.Q.Modules} (c : StalkCoordinates M)
    (s : Γ(M,V)) (n : ℕ)
    (e : ∀ i : Fin 3, ∀ x : R27Initial66.Q, x ∈ patchOf i →
      Piece η M x s (genericChart 2) (scaleAt i ^ 3) (scaleAt i ^ (3+n))) :
    Tracks (originState hd) c n 0 := by
  let y := originState hd
  let H := readG y c (germ M s η (genericChart 2))
  have loc (i : Fin 3) (x : R27Initial66.Q) (hx : x ∈ patchOf i) :
      ∃ W : R27Initial66.Q.Opens, ∃ h : x ∈ W, ∃ t : Γ(M,W),
        OAI.NumberTheory.Vojta.Generates M t x h ∧ ∀ k : η ∈ W,
        H = rho y (scaleAt i) ^ n * readG y c (germ M t η k) := by
    obtain ⟨W,h,t,gen,eq⟩ := e i x hx
    refine ⟨W,h,t,gen,fun k => ?_⟩
    have a := congrArg (c η) (eq k)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,pow_add,mul_assoc] at a
    have b := ((scaleUnit i).pow 3).mul_right_inj.mp a
    exact (congrArg (rho y) b).trans (by erw [map_mul,map_pow]; rfl)
  have nz : H ≠ 0 := by
    obtain ⟨W,h,t,gen,eq⟩ := loc 2 η (genericChart 2)
    rw [eq h]
    exact mul_ne_zero (pow_ne_zero _ ((scaleUnit 2).map (rho y)).ne_zero)
      (((coordUnit c t η h).mp gen).map (rho y)).ne_zero
  refine ⟨Bideg n,le_rfl,windowSize n,H,nz,fun P hP x => ?_⟩
  change R27Initial66.Q at x
  obtain ⟨i,w,hw⟩ := (coordCover ℚ).exists_eq x
  change Fin 3 at i
  have hx : x ∈ patchOf i := ⟨w,trivial,hw⟩
  obtain ⟨W,h,t,_,eq⟩ := loc i x hx
  obtain ⟨r,hr⟩ := homogeneousRead P ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP) i
  refine ⟨atO (patchOf i) x hx r * c x (germ M t x h),?_⟩
  erw [map_mul,mul_assoc,← R27Step66.value y c x h t,atRead,eq (inside y ⟨⟨x,h⟩⟩)]
  unfold readRing
  erw [RingHom.comp_apply,hr]
  change rho y (_ * _) * _ = _
  erw [map_mul,map_pow,initialRead hd,mul_assoc]
  rfl

theorem startPlain (C : Data (originState hd)) (n : ℕ) (hn : f.totalDegree = n+3) :
    Tracks (originState hd) (plain C) n 0 := by
  let L := Twist.L f.totalDegree
  apply startTrack hd (plain C) (Seat58.pairSec K0 L volume
    (cutM L (le_top : V ≤ ⊤) (Origin62.sections f 1))) n
  intro i x h
  have dense (W : R27Initial66.Q.Opens) (hx : x ∈ W) : η ∈ W :=
    (genericPoint_specializes x).mem_open W.isOpen hx
  have hp : Piece η L x (Origin62.sections f 1) trivial 1 (scaleAt i ^ f.totalDegree) := by
    have h' := equationPiece η L x dense (Origin62.sections f 1) (den i ^ f.totalDegree) h
      (Twist.readAt f.totalDegree (std i) x (inChart i h)) 1 isUnit_one
      ((orderedSecond f i x h).trans (mul_one _).symm)
    erw [map_pow (atO _ η (genericChart i)) (den i)] at h'
    exact h'
  have T := tensorPiece η K0 x L (canonical (originState hd)).1 (Twist.lineBundle _)
    le_top volume _ (genericChart 2) (oriented η (genericChart 2) i (genericChart i) x h) hp
  rw [mul_one,one_mul,show 3+n = f.totalDegree by omega] at *
  exact T

theorem startLog (C : Data (originState hd)) (n : ℕ) (hn : f.totalDegree = n+2) :
    Tracks (originState hd) C.whole n 0 := by
  let B := wallLine (originState hd)
  have hw : WallSection B C.s := fun z => ⟨C.w z,C.wallSpec z⟩
  apply startTrack hd C.whole (sigma f B C.s) n
  intro i x h
  have dense (W : R27Initial66.Q.Opens) (hx : x ∈ W) : η ∈ W :=
    (genericPoint_specializes x).mem_open W.isOpen hx
  have s := localProduct f B C.s hw (wallIsLine (originState hd)).1
    (canonical (originState hd)).1 η (genericChart 2) i (genericChart i) x h dense
  rw [show 3+n = f.totalDegree+1 by omega,pow_succ' _ f.totalDegree]
  exact s
end Start

section Propagation
variable {f : R} (hd : 0 < f.totalDegree)

theorem paths (y : State f) (path : Origin62.Successor.valid f hd y) :
    ∃ j l, CostPath hd y j l := by
  unfold Origin62.Successor.valid at path
  induction path with
  | refl => exact ⟨0,0,.refl⟩
  | tail _ last ih =>
    obtain ⟨_,_,a,m,p,_⟩ := last
    obtain ⟨j,l,path⟩ := ih
    obtain ⟨b,hb⟩ := incident a
    exact ⟨j + bill (finrank ℚ a.K) (a.k-1),l + bill (finrank ℚ a.K) (b+a.k-2),
      .tail path ⟨a,m,p,b,hb,rfl,rfl⟩⟩

def Account (q : State f × ℕ × ℕ) : Prop :=
  ∀ C : Data q.1,
    (∀ n : ℕ, f.totalDegree = n+3 → Tracks q.1 (plain C) n q.2.1) ∧
    (∀ n : ℕ, f.totalDegree = n+2 → Tracks q.1 C.whole n q.2.2)

theorem propagate (q : State f × ℕ × ℕ)
    (p : Relation.ReflTransGen stepCosts (originState hd,0,0) q) : Account q := by
  induction p with
  | refl => exact fun c => ⟨startPlain hd c,startLog hd c⟩
  | @tail w q _ h ih =>
    obtain ⟨a,m,_,b,hb,e,k⟩ := h
    obtain ⟨c⟩ := dataExists w.1
    intro d
    rw [e,k]
    exact ⟨fun n hn => carry m (tensorLine (canonical w.1).1 w.1.line) _ _ ((ih c).1 n hn)
        (adjStep m c d hb),
      fun n hn => carry m (fixedLine w.1) _ _ ((ih c).2 n hn) (fixedStep m c d hb)⟩

theorem counted (y : State f) (p : Origin62.Successor.valid f hd y) :
    (∃ j l, CostPath hd y j l) ∧ ∀ j l, CostPath hd y j l →
      (∀ n : ℕ, f.totalDegree = n+3 → Fits y (tensor (R27Canonical64.K y) y.L) n j) ∧
      (∀ n : ℕ, f.totalDegree = n+2 → Fits y (R27Line65.fixed y) n l) := by
  refine ⟨paths hd y p,fun j l a => ?_⟩
  obtain ⟨c⟩ := dataExists y
  have h := propagate hd (y,j,l) a c
  exact ⟨fun n hn => (h.1 n hn).fits,fun n hn => (h.2 n hn).fits⟩

theorem glue (y : State f) {M : y.G.X.Modules} (line : IsLine M)
    (c : StalkCoordinates M) (H : Seat58.Kxy)
    (test : ∀ z : y.G.X, ∃ u : O z, atField y z u * vol y c z = H) :
    ∃ s : Γ(M,⊤), readG y c (germ M s (ξ y) trivial) = H := by
  choose u hu using test
  let a := fun z : y.G.X => (c z).symm (u z)
  have eq (z : y.G.X) : image y c z (a z) = H := by
    unfold a
    rw [price,LinearEquiv.apply_symm_apply,hu]
  have rep (x : ↥(⊤ : y.G.X.Opens)) : ∃ U : y.G.X.Opens, ∃ _i : U ≤ ⊤,
      x.val ∈ U ∧ ∃ t : Γ(M,U), ∀ w (h : w ∈ U), germ M t w h = a w := by
    obtain ⟨U,i,k,t,e⟩ := near M x.val x.property (a x.val)
    refine ⟨U,i,k,t,fun w h => imageInj y c line w ?_⟩
    have v := eq x.val
    rw [← e,onGerm] at v
    rw [onGerm,eq]
    exact v
  obtain ⟨s,hs⟩ := realizeByGerms M (U := ⊤) (fun z => a z.val) rep
  refine ⟨s,?_⟩
  exact (onGerm y c (ξ y) (U := ⊤) trivial s).symm.trans
    ((congrArg (image y c _) (hs (ξ y) trivial)).trans (eq _))

theorem adjoint (y : State f) (j l : ℕ) (path : CostPath hd y j l)
    (surplus : j < ordSize f.totalDegree) : AdjSection y := by
  have high : 3 ≤ f.totalDegree := by
    by_contra! e
    simp [ordSize,Nat.sub_eq_zero_of_le (show f.totalDegree ≤ 2 by omega)] at surplus
  obtain ⟨n,hn⟩ : ∃ n : ℕ, f.totalDegree = n+3 := ⟨_,(Nat.sub_add_cancel high).symm⟩
  obtain ⟨C⟩ := dataExists y
  obtain ⟨W,_,bnd,h,nh,test⟩ := (propagate hd (y,j,l) path C).1 n hn
  have size : ordSize f.totalDegree = (n+1)*(n+2) := by
    unfold ordSize
    rw [show f.totalDegree-1 = n+2 by omega,show f.totalDegree-2 = n+1 by omega,mul_comm]
  rw [size] at surplus
  change _ ≤ 2*finrank ℚ W + j at bnd
  have nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  obtain ⟨P,np⟩ := exists_ne (0 : W)
  obtain ⟨s,e⟩ := glue y (tensorLine (canonical y).1 y.line) (plain C) _
    (test P.val P.property)
  refine ⟨s,fun z => mul_ne_zero (Seat59.inc_ne (show P.val ≠ 0 from
    fun k => np (Subtype.ext k))) nh ?_⟩
  rw [← e,z]
  unfold readG germ
  rw [map_zero,map_zero,map_zero]

theorem exclude {T : Tower f} (z : Reached T) (t : Trace z.y) (hd : 0 < f.totalDegree)
    (path : Origin62.Successor.valid f hd z.y) (m : Meeting z t) (j l : ℕ)
    (p : CostPath hd z.y j l) (surplus : j < ordSize f.totalDegree) :
    ¬ ∃ i, FixedOrder (Meeting.A z t m) i := by
  intro order
  let A := Meeting.A z t m
  obtain ⟨c,hc,box⟩ := R27Growth68.sectionBound z t hd path m (adjoint hd z.y j l p surplus)
  let n := 2*A.adj.D*c+1
  have upper := ceiling A ((fixedIffSmall A hd).mp order) (c*(2*n))
  have bound := (box n).2.2.trans upper
  have lt : 2*A.adj.D*c < n := Nat.lt_succ_self _
  have pos : 0 < n := Nat.succ_pos _
  nlinarith [Nat.mul_lt_mul_of_pos_right lt pos]
end Propagation

section Pair
attribute [local instance] Seat58.Base.openPlane
variable {f : R}

theorem separate {n : ℕ} (small : n < f.totalDegree) (W : Submodule ℚ R)
    (sub : W ≤ Bideg n) (many : 1 < finrank ℚ W) :
    ∃ P ∈ W, ∃ Q ∈ W, Q ≠ 0 ∧ inc P / inc Q ∉ IntermediateField.adjoin ℚ {inc f} := by
  have nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  obtain ⟨⟨Q,hQ⟩,nq⟩ := exists_ne (0 : W)
  have nz : Q ≠ 0 := fun e => nq (Subtype.ext e)
  have out : ¬ W ≤ Submodule.span ℚ {Q} := by
    intro le
    have h := Submodule.finrank_mono le
    rw [finrank_span_singleton nz] at h
    omega
  obtain ⟨P,hP,non⟩ := Set.not_subset.mp out
  refine ⟨P,hP,Q,hQ,nz,fun eq => ?_⟩
  have nc (c : ℚ) : f ≠ MvPolynomial.C c := by
    intro e
    simp [e] at small
  have no (A : R) (ha : A ∈ W) (dvd : f - MvPolynomial.C 0 ∣ A) : A = 0 := by
    simp only [map_zero,sub_zero] at dvd
    by_contra ne
    obtain ⟨u,e⟩ := dvd
    have hu : u ≠ 0 := fun r => ne (by rw [e,r,mul_zero])
    have bound := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (sub ha)
    rw [e,MvPolynomial.totalDegree_mul_of_isDomain (by simpa using nc 0) hu] at bound
    omega
  obtain ⟨c,hc⟩ := constantRestriction (nonconstant nc) nz eq 0 (fun t => nz (no _ hQ t))
  have diff : P - MvPolynomial.C c * Q ∈ W := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact W.sub_mem hP (W.smul_mem _ hQ)
  apply non
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  rw [MvPolynomial.smul_eq_C_mul]
  exact (sub_eq_zero.mp (no _ diff hc)).symm

theorem readCross (Y : Seat59.Fixed f) (s t : Γ(Y.bundle,⊤)) (P Q : R)
    (H : ∀ x : Y.G.X, ∀ h : x ∈ (Origin62.patch Y.G.base.ι).val,
      atO _ x h (Origin62.onPatch Y.G.base.ι Q) • germ _ s x trivial =
        atO _ x h (Origin62.onPatch Y.G.base.ι P) • germ _ t x trivial) :
    Q * R27Sector65.read Y 1 (Seat58.powerSec Y.bundle s 1) =
      P * R27Sector65.read Y 1 (Seat58.powerSec Y.bundle t 1) := by
  obtain ⟨B⟩ := Y.C.equations.tensor.powers Y.C.frames.basis 1
  apply MvPolynomial.funext
  intro z
  let q := (algebraMap ℚ Seat56.ground).comp (MvPolynomial.eval z)
  let p : Pt Y.G.π Seat56.ground := ⟨spMap q ≫ Y.G.base.ι,R27Smooth62.ratUnique _ _⟩
  let x := supp p.val
  have h : x ∈ (Origin62.patch Y.G.base.ι).val := ⟨_,trivial,rfl⟩
  let a (A : R) := atO _ x h (Origin62.onPatch Y.G.base.ι A)
  let k := (Scheme.stalkClosedPointTo p.val).hom
  have ev (A : R) : k (a A) = q A := (planeEval Y.G.base.ι p.val q rfl h
    (Origin62.onPatch Y.G.base.ι A)).trans (congrArg q (RingEquiv.symm_apply_apply _ _))
  let W := Y.C.whole
  let v := restrictSection Y.model W.t
  let hW := W.inside p q rfl
  let u := Y.C.frames.basis x (germ Y.bundle v x hW)
  have nu : IsUnit u := R27Intersection68.ofGenerator Y.C.frames.basis v x hW (W.baseChange x hW)
  have coeff (w : Γ(Y.bundle,⊤)) :
      ∃ c : O x, Y.C.frames.basis x (germ Y.bundle w x trivial) = c * u ∧
        k c = q (R27Sector65.read Y 1 (Seat58.powerSec Y.bundle w 1)) := by
    obtain ⟨c,e,r⟩ := Y.C.equations.affine 1 (Seat58.powerSec Y.bundle w 1) p q rfl
    have b := congrArg (B.β x) e
    erw [B.pure ⊤ w x trivial,map_smul,smul_eq_mul,B.pure _ v x hW,pow_one,pow_one] at b
    exact ⟨c,b,r⟩
  obtain ⟨b,hb,eb⟩ := coeff s
  obtain ⟨d,hd,ed⟩ := coeff t
  have rel := congrArg (Y.C.frames.basis x) (H x h)
  rw [map_smul,map_smul,hb,hd,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_assoc] at rel
  have eq : a Q * b = a P * d := nu.mul_left_inj.mp rel
  apply (algebraMap ℚ Seat56.ground).injective
  change q _ = q _
  rw [map_mul,map_mul,← eb,← ed,← ev Q,← ev P,← map_mul,← map_mul,eq]

theorem pairOfFit (y : State f) (Y : Seat59.Fixed f) (same : Y.G = y.G)
    (M : y.G.X.Modules) (line : IsLine M)
    (e : Nonempty (Y.bundle ≅ (same.symm ▸ M : Y.G.X.Modules)))
    {n cost : ℕ} (small : n < f.totalDegree) (large : cost+2 < (n+1)*(n+2))
    (fit : Fits y M n cost) : GenericPair Y := by
  obtain ⟨W,sub,bnd,c,h,nh,test⟩ := fit
  obtain ⟨P,hP,Q,hQ,nq,out⟩ := separate small W sub (by omega)
  obtain ⟨s,es⟩ := glue y line c _ (test P hP)
  obtain ⟨t,et⟩ := glue y line c _ (test Q hQ)
  have nt : t ≠ 0 := by
    intro z
    apply mul_ne_zero (Seat59.inc_ne nq) nh
    rw [← et,z]
    unfold readG germ
    rw [map_zero,map_zero,map_zero]
  have cross (x : y.G.X) (hx : x ∈ planeU y) :
      atO _ x hx (Origin62.onPatch y.G.base.ι Q) • germ M s x trivial =
        atO _ x hx (Origin62.onPatch y.G.base.ι P) • germ M t x trivial := by
    apply imageInj y c line x
    have calcAt (A B : R) (w : Γ(M,⊤)) (b : readG y c (germ M w (ξ y) trivial) = Seat58.inc B * h) :
        image y c x (atO _ x hx (Origin62.onPatch y.G.base.ι A) • germ M w x trivial) =
        Seat58.inc A * (Seat58.inc B * h) :=
      (imageMul y c x _ _).trans (congrArg₂ (· * ·)
        ((atRead y x (planeU y) hx _).trans (planeRead y A))
        ((onGerm y c x (U := ⊤) trivial w).trans b))
    exact (calcAt Q P s es).trans ((mul_left_comm _ _ _).trans (calcAt P Q t et).symm)
  have via (G : Seat59.IntegralPlane) (hg : G = y.G) (N : G.X.Modules)
      (iso : Nonempty (N ≅ (hg.symm ▸ M : G.X.Modules))) :
      ∃ u v : Γ(N,⊤), v ≠ 0 ∧ ∀ x : G.X, ∀ hx : x ∈ (Origin62.patch G.base.ι).val,
        atO _ x hx (Origin62.onPatch G.base.ι Q) • germ N u x trivial =
        atO _ x hx (Origin62.onPatch G.base.ι P) • germ N v x trivial := by
    subst G
    obtain ⟨i⟩ := iso
    refine ⟨i.inv.app ⊤ s,i.inv.app ⊤ t,fun k => nt ((iso_bij i.symm ⊤).injective
      (k.trans (map_zero (i.inv.app ⊤).hom).symm)),fun x hx => ?_⟩
    obtain ⟨g,eg⟩ := liftMap i.inv x
    have r := congrArg g (cross x hx)
    refine ((congrArg (_ • ·) (eg ⊤ trivial s).symm).trans (map_smul g _ _).symm).trans ?_
    exact r.trans ((map_smul g _ _).trans (congrArg (_ • ·) (eg ⊤ trivial t)))
  obtain ⟨u,v,nv,rel⟩ := via Y.G same Y.bundle e
  let U := Seat58.powerSec Y.bundle u 1
  let V := Seat58.powerSec Y.bundle v 1
  have nV : R27Sector65.read Y 1 V ≠ 0 := by
    intro z
    have zero : V = 0 := Y.C.E.inject 1 (z.trans (map_zero (Y.C.E.read 1)).symm)
    obtain ⟨B⟩ := Y.C.equations.tensor.powers Y.C.frames.basis 1
    apply nv
    apply EndCharts64.germ_ext
    intro x hx
    apply (Y.C.frames.basis x).injective
    have b := B.pure ⊤ v x hx
    rw [pow_one,show Seat58.powerSec Y.bundle v 1 = 0 from zero] at b
    unfold germ at *
    rw [map_zero,map_zero] at b
    rw [map_zero,map_zero,b]
  refine ⟨1,U,V,nV,fun a eq => out ?_⟩
  have r := genericConstant nV ⟨a,eq⟩
  have w : Q * R27Sector65.read Y 1 U = P * R27Sector65.read Y 1 V := readCross Y u v P Q rel
  rw [show inc P / inc Q = inc (R27Sector65.read Y 1 U) / inc (R27Sector65.read Y 1 V) from
    (div_eq_div_iff (Seat59.inc_ne nq) (Seat59.inc_ne nV)).mpr (by rw [← map_mul,← w,map_mul,mul_comm])]
  exact r

theorem pairTest {T : Tower f} (z : Reached T) (t : Trace z.y) (hd : 0 < f.totalDegree)
    (m : Meeting z t) (j l : ℕ) (path : CostPath hd z.y j l)
    (large : l + 2 < logSize f.totalDegree) : GenericPair (Meeting.A z t m) := by
  have high : 2 ≤ f.totalDegree := by
    by_contra! e
    simp [logSize,Nat.sub_eq_zero_of_le (show f.totalDegree ≤ 1 by omega)] at large
  obtain ⟨n,hn⟩ : ∃ n : ℕ, f.totalDegree = n+2 := ⟨_,(Nat.sub_add_cancel high).symm⟩
  obtain ⟨C⟩ := dataExists z.y
  apply pairOfFit z.y (Meeting.A z t m) rfl _ (fixedLine z.y)
    (levelIso z.y z.free t m.r m.regular m.h) (by omega : n < f.totalDegree) _
    ((propagate hd (z.y,j,l) path C).2 n hn).fits
  rwa [show (n+1)*(n+2) = logSize f.totalDegree by
    unfold logSize; rw [hn,show n+2-1 = n+1 by omega,mul_comm]]
end Pair

section Marks
open Polynomial
theorem consecutive {B D : Type} [CommRing B] [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid B] (φ : B →+* D) (inj : Function.Injective φ)
    (t : D) (nt : t ≠ 0) (e : NextPowers φ t) : t ∈ Set.range φ := by
  let _ : IsDomain B := Function.Injective.isDomain φ inj
  obtain ⟨n,⟨a,ha⟩,⟨b,hb⟩⟩ := e
  by_cases zero : n = 0
  · exact ⟨b,by simpa [zero] using hb⟩
  have eq : a^(n+1) = b^n := inj (by
    rw [map_pow,map_pow,ha,hb,← pow_mul,← pow_mul,mul_comm])
  have dv : a^n ∣ b^n := ⟨a,eq.symm.trans (pow_succ a _)⟩
  obtain ⟨u,hu⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff zero).mp dv
  refine ⟨u,mul_left_cancel₀ (pow_ne_zero n nt) ?_⟩
  rw [← pow_succ,← hb,hu,map_mul,ha]

theorem marks (f : R) : (AffinePowers f → R27Composed67.OneMark f) ∧
    (UnitPowers f → R27Composed67.SplitMarks f) := by
  constructor
  · rintro ⟨φ,inj,e⟩
    obtain ⟨x,hx⟩ := consecutive φ.toRingHom inj X X_ne_zero e
    change φ x = X at hx
    refine ⟨x,fun i => ?_⟩
    let q := φ (j f (MvPolynomial.X i))
    have h : aeval x q = j f (MvPolynomial.X i) := by
      apply inj
      rw [← aeval_algHom_apply,hx,aeval_X_left_apply]
    rw [← h]
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q,rfl⟩
  rintro ⟨φ,inj,base,h,k⟩
  exact ⟨φ,inj,base,consecutive φ inj _ (LaurentPolynomial.isUnit_T _).ne_zero h,
    consecutive φ inj _ (LaurentPolynomial.isUnit_T _).ne_zero k⟩

open Polynomial.Bivariate
theorem alongLine (P : R) (a : ℚ) :
    ∃ q : Polynomial ℚ, ∀ u : ℚ, q.eval u = evaluation P (a,u) := by
  let H := (equivMvPolynomial ℚ).symm P
  exact ⟨(swap H).eval (C a),fun u => (Split55.evSwap u a H).trans (Split55.evBinary P a u)⟩

/-- Denominators have been removed before specialization. The parameter is
over the rational plane and the slope is allowed to depend on the leaf. -/
theorem leaves (v f : R) (coord : Coordinate v f) : Leaves f := by
  obtain ⟨u,a,b,ha,hf,gen⟩ := clearLine (lineOfCoordinate coord)
  obtain ⟨P,Q,H⟩ := coordinates gen
  have ne : atBase v a ≠ 0 := by
    have tr := nonconstant (R27Pencil59.generate coord).1
    exact (map_ne_zero_iff _ ((RingHom.injective_iff_ker_eq_bot _).mpr (parameterKer tr).1)).mpr ha
  refine ⟨atBase v a,ne,fun z nz => ?_⟩
  let s := evaluation v z
  obtain ⟨p,hp⟩ := alongLine P s
  obtain ⟨q,hq⟩ := alongLine Q s
  refine ⟨p,q,evaluation u z,a.eval s,b.eval s,(hp _).trans (congrArg Prod.fst (H z).1),
    (hq _).trans (congrArg Prod.snd (H z).1),by rwa [baseEval] at nz,fun r => ?_⟩
  rw [hp,hq,hf]
  let w := (evaluation P (s,r),evaluation Q (s,r))
  have hv : evaluation v w = s := congrArg Prod.fst (H (s,r)).2
  have hu : evaluation u w = r := congrArg Prod.snd (H (s,r)).2
  unfold PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation
  rw [map_add,map_mul]
  change evaluation (atBase v a) w * evaluation u w + evaluation (atBase v b) w = _
  rw [baseEval,baseEval,hv,hu]

end Marks

section Assembly
open R27Intersection68
variable {f : R} {T : Tower f}

theorem bridge (z : Reached T) (t : Trace z.y) (m : Meeting z t) :
    let P := onMeeting z t m (pencil target z)
    Link69 P → Surface P := by
  intro P work p
  obtain ⟨h,go⟩ := work p
  let I := R27Intersection68.realized p h
  refine ⟨I,fun free => ?_⟩
  obtain ⟨g,gl⟩ := Ratio.glue p I.frame target free
  have agrees : Ratio.Presents p P g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ a nz => Ratio.onPlane p I.frame target free gl a nz⟩
  obtain ⟨S,sq,chart⟩ := go free g agrees
  refine ⟨S,Marks.comparison S g agrees sq,fun a b c d e => ?_⟩
  obtain ⟨v,D,_,rec⟩ := chart a b c d e
  exact leaves v f (D.companion rec).1

theorem reduce (tails : Tails) (work : Remainder69 tails) : R27Growth68.Inputs tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,use⟩ := work cap f hf ns ng np nb nm cl gi cmp sm neg low
  refine ⟨m,fun order => ?_⟩
  by_cases sec : AdjSection z.y
  · exact Or.inl sec
  have few (j l : ℕ) (path : CostPath hd z.y j l) : ordSize f.totalDegree ≤ j :=
    le_of_not_gt fun gt => sec (adjoint hd z.y j l path gt)
  let A := Meeting.A z t m
  obtain ⟨one,many⟩ := use order sec few
  by_cases comp : Composed A
  · have bound (j l : ℕ) (p : CostPath hd z.y j l) : logSize f.totalDegree ≤ l + 2 :=
      le_of_not_gt fun gt => rankOneOfComposed A comp (pairTest z t hd m j l p gt)
    rcases one comp bound with h|h|alt
    · exact .inr (.inr (.inl ((marks f).1 h)))
    · exact .inr (.inr (.inr (.inl ((marks f).2 h))))
    exact .inr (.inl ⟨alt,comp⟩)
  have gp : GenericPair A := by_contra fun bad => comp (composedOfRankOne A hd bad)
  have rigid := ((lowTest A (domainRegular f _ ns) hd).mp
    ((lowIff A).mpr ((fixedIffSmall A hd).mp order))).resolve_right comp
  exact .inr (.inr (.inr (.inr (.inr ⟨gp,bridge z t m (many gp rigid)⟩))))

theorem application (w : Remainder69 R27Tails67.tails67) (tv : TVSpec)
    (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Growth68.application (reduce R27Tails67.tails67 w) tv h l

end Assembly
end R27Adjoint69
end
