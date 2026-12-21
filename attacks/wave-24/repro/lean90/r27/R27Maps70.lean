import R27Adjoint69Marks
import R27Marks69
import R27Balance69

noncomputable section
namespace R27Maps70
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting)
open R27Adjoint69 R27Adjoint69Marks
open R27Composed67 (intoRat)
open R27Intersection68 (Numerical realized)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500
open Polynomial
local instance ratAlg70 (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

/-- Coordinates live over L(t), with a second, independent rational variable.
The base equation fixes t. No field inverse, ring map, or lifted unit is supplied. -/
abbrev ci70 := algebraMap L[X] Kt
abbrev coeff70 : L →+* RatFunc Kt := (intoRat.comp C).comp (ci70.comp C)
abbrev at70 (x : Fin 2 → RatFunc Kt) := MvPolynomial.eval₂Hom coeff70 x

def Equation (f : R) (x : Fin 2 → RatFunc Kt) : Prop :=
  at70 x (extend L f) = intoRat (C (ci70 X))

def Param (f : R) : Prop :=
  ∃ x : Fin 2 → RatFunc Kt, Equation f x ∧ (∃ i, 0 < (x i).intDegree) ∧
    ∀ i, R27Log68.FiniteOK X (x i)

/-- A field cover alone on the one-mark branch. Its parameter need not
be regular, have a pole at infinity, or generate the image field. -/
def Single {f : R} {Y : Seat59.Fixed f} (P : Extension Y) (tr : Transcendental ℚ f) : Prop :=
  letI := (P.finite tr).fintype
  (∑ x : R27Log68.Mark P, R27Log68.weight P x) = 1 ∧
    Nonempty (R27Pencil59.K →ₐ[E f] RatFunc (E f))

/-- One connected map before testing presentations. No prime-level assumption. -/
def Geometry {f : R} {Y : Seat59.Fixed f} (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, ∃ h : Numerical p,
    (∀ x, R27Transverse67.PrincipalPair p (realized p h).frame x) →
      ∃ d : R27Balance69.Connected.Data p P,
        Nonempty (R27Balance69.Connected.MarksData d) ∧ R27Balance69.Connected.Descent d

def Work (tails : Tails) : Prop :=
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
          Single P (nonconstant (domainRegular f _ ns).1) ∨ Param f) ∧
       (GenericPair A → RigidPole A → Geometry (onMeeting z t m P)))

section One
open IntermediateField R27Log68
abbrev Fld := R27Pencil59.K
variable {f : R}

/-- Pull Lüroth's generator back through an arbitrary field cover. -/
theorem pullGenerator (g : Fld →ₐ[E f] RatFunc (E f)) :
    ∃ w : Fld, ∀ a : Fld, a ∈ (E f)⟮w⟯ := by
  let v := RatFunc.Luroth.generator g.fieldRange
  have rangeEq : g.fieldRange = (E f)⟮v⟯ := RatFunc.Luroth.eq_adjoin_generator
  obtain ⟨w,hw⟩ := AlgHom.mem_fieldRange.mp
    (show v ∈ g.fieldRange from rangeEq.symm ▸ mem_adjoin_simple_self _ _)
  refine ⟨w,fun a => (mem_adjoin_simple_iff _ _).mpr ?_⟩
  have mem : g a ∈ (E f)⟮v⟯ := rangeEq ▸ (AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩)
  obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff _ _).mp mem
  exact ⟨p,q,g.injective (by
    change g a = g (aeval w p / aeval w q)
    rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,hw,e])⟩

theorem smaller (V : Seat59.Place) {a b : Fld} (na : a ≠ 0) (nb : b ≠ 0)
    (lt : V.v a < V.v b) : a+b ≠ 0 ∧ V.v (a+b) = V.v a := by
  have neg : V.v (-b) = V.v b := by
    have h := V.product (neg_ne_zero.mpr nb) (neg_ne_zero.mpr nb)
    rw [neg_mul_neg,V.product nb nb] at h
    omega
  have n : a+b ≠ 0 := fun e => lt.ne
    ((congrArg V.v (eq_neg_of_add_eq_zero_left e)).trans neg)
  have s := V.sum na nb n
  have t := V.sum n (neg_ne_zero.mpr nb) (by rwa [add_neg_cancel_right])
  rw [add_neg_cancel_right,neg] at t
  exact ⟨n,by omega⟩

theorem atPole (V : Seat59.Place)
    (base : ∀ c : E f, c.val ≠ 0 → V.v c.val = 0)
    {w : Fld} (nw : w ≠ 0) (neg : V.v w < 0) (p : (E f)[X]) (hp : p ≠ 0) :
    aeval w p ≠ 0 ∧ V.v (aeval w p) = p.natDegree * V.v w := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact (hp rfl).elim
  | MC p a h0 ha ih =>
    have na : a.val ≠ 0 := fun e => ha (Subtype.ext e)
    rw [map_add,aeval_C,natDegree_add_C]
    change aeval w p + a.val ≠ 0 ∧ V.v (aeval w p + a.val) = _
    by_cases h : p = 0
    · rw [h,map_zero,zero_add,natDegree_zero,Nat.cast_zero,zero_mul]
      exact ⟨na,base a na⟩
    have hd : 0 < p.natDegree := Nat.pos_of_ne_zero (fun he =>
      h (by rw [eq_C_of_natDegree_eq_zero he,h0,map_zero]))
    obtain ⟨nz,e⟩ := ih h
    obtain ⟨n,s⟩ := smaller V nz na (by rw [e,base a na]
                                        exact mul_neg_of_pos_of_neg (by exact_mod_cast hd) neg)
    exact ⟨n,s.trans e⟩
  | MX p h ih =>
    obtain ⟨nz,e⟩ := ih h
    rw [map_mul,aeval_X,natDegree_mul_X h,V.product nz nw,e]
    exact ⟨mul_ne_zero nz nw,by push_cast; ring⟩

theorem poleQuot (V : Seat59.Place) (base : ∀ c : E f, c.val ≠ 0 → V.v c.val = 0)
    {w : Fld} (nw : w ≠ 0) (neg : V.v w < 0) {a : Fld} (na : a ≠ 0)
    (mem : a ∈ (E f)⟮w⟯) :
    ∃ p q : (E f)[X], p ≠ 0 ∧ q ≠ 0 ∧ aeval w p = a * aeval w q ∧
      V.v a = ((p.natDegree : ℤ) - q.natDegree) * V.v w := by
  obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff _ _).mp mem
  have pn : p ≠ 0 := fun h => na (by rw [e,h,map_zero,zero_div])
  have qn : q ≠ 0 := fun h => na (by rw [e,h,map_zero,div_zero])
  obtain ⟨_,hp⟩ := atPole V base nw neg p pn
  obtain ⟨nq,hq⟩ := atPole V base nw neg q qn
  have eq := ((eq_div_iff nq).mp e).symm
  rw [eq,V.product na nq,hq] at hp
  exact ⟨p,q,pn,qn,eq,by rw [sub_mul]; omega⟩

variable {T : Tower f} (z : Reached T) (t : Trace z.y) (A0 : R27Marks69.Atlas z)
  (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "D" => R27Marks69.marks z t A0 P tr

/-- Normalize at the actual deleted rational point. The pole belongs to the
source function field even for covers of degree greater than one. -/
theorem orient (x : Mark P) (rat : RationalPoint P x)
    (g : Fld →ₐ[E f] RatFunc (E f)) :
    ∃ w : Fld, w ≠ 0 ∧ ((D).v x).v w < 0 ∧ ∀ a : Fld, a ∈ (E f)⟮w⟯ := by
  let V := (D).v x
  obtain ⟨u,all⟩ := pullGenerator g
  have nc (c : E f) : u ≠ c.val := by
    intro e
    obtain ⟨i,hi⟩ := (D).outside x
    have le : (E f)⟮u⟯ ≤ ⊥ := adjoin_simple_le_iff.mpr (mem_bot.mpr ⟨c,e.symm⟩)
    obtain ⟨a,ha⟩ := mem_bot.mp (le (all (inc (MvPolynomial.X i))))
    apply hi
    rw [← ha]
    change a.val ∈ ((D).v x).R
    exact ((R27Marks69.Poles.St D x).base a) ▸
      ((R27Marks69.Poles.St D x).iso (action P x.val a)).property
  have nu : u ≠ 0 := nc 0
  by_cases h : V.v u < 0
  · exact ⟨u,nu,h,all⟩
  have lift : ∃ c : E f, 0 < V.v (u - c.val) := by
    rcases (not_lt.mp h).eq_or_lt with he|lt
    · obtain ⟨c,hc⟩ := R27Marks69.cancelAt z t A0 P tr x rat u 1 nu one_ne_zero
        (he.symm.trans V.one.symm)
      rw [mul_one] at hc
      exact ⟨c,he ▸ hc.resolve_left (sub_ne_zero.mpr (nc _))⟩
    exact ⟨0,by simpa using lt⟩
  obtain ⟨c,hc⟩ := lift
  let w := (u-c.val)⁻¹
  have n := sub_ne_zero.mpr (nc c)
  have nw : w ≠ 0 := inv_ne_zero n
  have e := V.product n nw
  rw [show (u-c.val)*w = 1 from mul_inv_cancel₀ n,V.one] at e
  refine ⟨w,nw,show V.v w < 0 by omega,fun a => ?_⟩
  apply (show (E f)⟮u⟯ ≤ (E f)⟮w⟯ from adjoin_simple_le_iff.mpr ?_) (all a)
  have mem := (E f)⟮w⟯.add_mem ((E f)⟮w⟯.inv_mem (mem_adjoin_simple_self _ w))
    ((E f)⟮w⟯.algebraMap_mem c)
  change (u-c.val)⁻¹⁻¹ + c.val ∈ _ at mem
  simpa using mem

/-- The normalized order is primitive by the order-one element of the
chosen stalk. One escaping plane axis then gives a monic equation. -/
theorem liftGenerator (x : Mark P) (w : Fld) (nw : w ≠ 0) (neg : ((D).v x).v w < 0)
    (all : ∀ a : Fld, a ∈ (E f)⟮w⟯) :
    ∃ u : FibreRing f, toField f u = w ∧ ((D).v x).v w = -1 := by
  let V := (D).v x
  change V.v w < 0 at neg
  have test := @poleQuot f V (R27Marks69.Poles.St D x).trivial w nw neg
  obtain ⟨h,nh,eh⟩ := (D).norm x
  obtain ⟨p,q,_,_,_,de⟩ := test nh (all h)
  change V.v h = 1 at eh
  have one : V.v w = -1 := by
    have dv : V.v w ∣ 1 := ⟨_,eh.symm.trans (de.trans (mul_comm _ _))⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one dv) with u|u <;> omega
  obtain ⟨i,hi⟩ := (D).outside x
  have l : V.v (inc (MvPolynomial.X i)) < 0 :=
    lt_of_not_ge (fun e => hi ((V.regular _).mpr (.inr e)))
  obtain ⟨a,b,_,_,eq,ord⟩ := test (Seat59.inc_ne (MvPolynomial.X_ne_zero i)) (all _)
  have deg : b.natDegree < a.natDegree := by
    rw [one,mul_neg_one,neg_sub] at ord
    rw [ord] at l
    exact_mod_cast sub_neg.mp l
  let _ : IsDomain (FibreRing f) := Function.Injective.isDomain (toField f) (toField_injective f)
  let _ : Algebra (FibreRing f) Fld := (toField f).toRingHom.toAlgebra
  have : IsScalarTower (E f) (FibreRing f) Fld :=
    IsScalarTower.of_algebraMap_eq fun c => ((toField f).commutes c).symm
  have : FaithfulSMul (FibreRing f) Fld :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (toField_injective f)
  have : IsFractionRing (FibreRing f) Fld := by
    apply IsFractionRing.of_field
    intro y
    obtain ⟨r,s,_,rs⟩ := IsFractionRing.div_surjective R y
    exact ⟨j f r,j f s,show y = toField f (j f r) / toField f (j f s) by
      rw [toField_j,toField_j,rs]⟩
  obtain ⟨u,hu⟩ := liftPole w (j f (MvPolynomial.X i)) a b deg (by
    change _ = toField f (j f (MvPolynomial.X i)) * _
    rw [toField_j,eq])
  change toField f u = w at hu
  exact ⟨u,hu,one⟩

theorem poleWithField (x : Mark P) (rat : RationalPoint P x)
    (g : Fld →ₐ[E f] RatFunc (E f)) :
    ∃ u : FibreRing f, toField f u ≠ 0 ∧ ((D).v x).v (toField f u) = -1 ∧
      ∀ a : Fld, a ∈ (E f)⟮toField f u⟯ := by
  obtain ⟨w,nw,neg,all⟩ := orient z t A0 P tr x rat g
  obtain ⟨u,hu,one⟩ := liftGenerator z t A0 P tr x w nw neg all
  exact ⟨u,hu ▸ nw,by rw [hu]; exact one,by rw [hu]; exact all⟩

theorem simplePole (x : Mark P) (rat : RationalPoint P x)
    (g : Fld →ₐ[E f] RatFunc (E f)) : R27Marks69.SimplePole z t A0 P tr x := by
  obtain ⟨u,h,k,_⟩ := poleWithField z t A0 P tr x rat g
  exact ⟨u,h,k⟩

include t in
theorem one (reg : R27Classification58.Regular f) (cmp : Compared P tr)
    (input : Single P tr) : AffineMap f := by
  let _ := (P.finite tr).fintype
  obtain ⟨s,⟨g⟩⟩ := input
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨y,hy⟩⟩ := cmp
  let x : Mark P := ⟨y,hy⟩
  obtain ⟨rat,only⟩ := singlePoint P tr s x
  obtain ⟨A⟩ := R27Marks69.anchored z
  obtain ⟨u,n,p⟩ := simplePole z t A P tr x rat g
  obtain ⟨e⟩ := R27Growth68.oneMark f reg (R27Marks69.simple z t A P tr reg x rat only u n p)
  exact ⟨e.toAlgHom,e.injective⟩
end One


section Two
open Polynomial.Bivariate
variable {f : R} {x : Fin 2 → RatFunc Kt}

theorem baseEq (eq : Equation f x) : (at70 x).comp (pol f) = (intoRat.comp C).comp ci70 := by
  apply Polynomial.ringHom_ext
  · intro c
    change at70 x (eval₂ MvPolynomial.C (extend L f) (C c)) = _
    rw [eval₂_C]
    exact MvPolynomial.eval₂Hom_C _ _ _
  change at70 x (eval₂ MvPolynomial.C (extend L f) X) = _
  rw [eval₂_X]
  exact eq

theorem poleInj {k : Type} [Field k] (z : RatFunc k) (pos : 0 < z.intDegree) :
    Function.Injective (aeval (R := k) z) := by
  intro p q e
  by_contra h
  exact (degreeAtPole z pos (p-q) (sub_ne_zero.mpr h)).1 (by rw [map_sub,e,sub_self])

set_option maxHeartbeats 600000 in
/-- A single pole gives independence from the base variable, which
has not been specialized. Test on the bivariate polynomial basis. -/
theorem independent (eq : Equation f x) (i : Fin 2) (pos : 0 < (x i).intDegree) :
    Function.Injective ((at70 x).comp
      (MvPolynomial.aeval (R := L) ![extend L f, MvPolynomial.X i]).toRingHom) := by
  let a := MvPolynomial.aeval (R := L) ![extend L f, MvPolynomial.X i]
  let j := ((at70 x).comp a.toRingHom).comp (equivMvPolynomial L).toRingEquiv.toRingHom
  let e := (aeval (R := Kt) (x i)).toRingHom.comp (mapRingHom ci70)
  have b : j = e := by
    apply Polynomial.ringHom_ext
    · apply funext_iff.mp
      change (fun p => (j.comp C) p) = (fun p => (e.comp C) p)
      suffices j.comp C = e.comp C by rw [this]
      apply Polynomial.ringHom_ext
      · intro c
        simp [j,a,e,at70,coeff70,ci70]
      change at70 x (a (equivMvPolynomial L (C X))) = aeval (x i) ((C X).map ci70)
      rw [equivMvPolynomial_C_X,MvPolynomial.aeval_X,map_C,aeval_C]
      exact eq
    simp [j,a,e,at70]
  have inj := poleInj (k := Kt) (x i) pos
  have ij : Function.Injective j := by
    rw [b]; exact inj.comp (Polynomial.map_injective _ (RatFunc.algebraMap_injective L))
  intro p q he
  obtain ⟨p,rfl⟩ := (equivMvPolynomial L).surjective p
  obtain ⟨q,rfl⟩ := (equivMvPolynomial L).surjective q
  exact congrArg (equivMvPolynomial L) (ij he)

/-- The two independent images force injectivity on the entire plane.
A nonzero kernel element would divide a nonzero element of the subalgebra. -/
theorem dominant (eq : Equation f x) (i : Fin 2) (pos : 0 < (x i).intDegree) :
    Function.Injective (at70 x) := by
  let u : Fin 2 → A := ![extend L f, MvPolynomial.X i]
  let e := MvPolynomial.aeval (R := L) u
  have test : Function.Injective ((at70 x).comp e.toRingHom) := independent eq i pos
  have ai : AlgebraicIndependent L u := fun _ _ h => test (congrArg (at70 x) h)
  have axes : IsTranscendenceBasis L (MvPolynomial.X : Fin 2 → A) := by
    apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    refine ⟨MvPolynomial.algebraicIndependent_X _ _,?_⟩
    rw [MvPolynomial.adjoin_range_X]
    exact ⟨fun a => by
      let b : (⊤ : Subalgebra L A) := ⟨a,trivial⟩
      exact isAlgebraic_algebraMap b⟩
  have basis := ai.isTranscendenceBasis_of_trdeg_le_of_finite axes.cardinalMk_eq_trdeg.ge
  let B := Algebra.adjoin L (Set.range u)
  have : Algebra.IsAlgebraic B A := basis.isAlgebraic
  apply (injective_iff_map_eq_zero (G := A) (H := RatFunc Kt) (at70 x)).mpr
  intro a ha
  by_contra ne
  obtain ⟨r,nr,c,hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ↥B) a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  have mem := (Algebra.adjoin_range_eq_range_aeval L u).le r.property
  obtain ⟨Q,hQ⟩ := mem
  change e Q = r.val at hQ
  change r.val = a*c at hc
  have zero : Q = 0 := test (show at70 x (e Q) = at70 x (e 0) by
    rw [hQ,hc,map_mul,ha,zero_mul,map_zero,map_zero])
  exact nr (Subtype.ext (by rw [← hQ,zero,map_zero]; rfl))

theorem intoFunctionField (eq : Equation f x) (i : Fin 2) (pos : 0 < (x i).intDegree) :
    ∃ φ : R27Marks69.Two.MapFor f, Function.Injective φ ∧ R27Marks69.Two.Base φ ∧
      ∀ j, φ (embed f (MvPolynomial.X j)) = x j := by
  have b (p : L[X]) : at70 x (pol f p) = intoRat (C (ci70 p)) := DFunLike.congr_fun (baseEq eq) p
  have units : ∀ d : denominators f, IsUnit (at70 x d.val) := by
    rintro ⟨_,p,hp,rfl⟩
    change IsUnit (at70 x (pol f p))
    rw [b]
    exact ((isUnit_iff_ne_zero.mpr
      (RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hp))).map C).map _
  let φ : R27Marks69.Two.MapFor f := IsLocalization.lift units
  have onA (a : A) : φ (embed f a) = at70 x a := IsLocalization.lift_eq units a
  refine ⟨φ,?_,fun p => (onA _).trans (b p),fun j =>
    (onA _).trans (MvPolynomial.eval₂Hom_X' _ _ _)⟩
  apply IsLocalization.injective_of_map_algebraMap_zero (M := denominators f) _ φ
  intro a h
  have zero : a = 0 := dominant eq i pos ((onA _).symm.trans (h.trans (map_zero _).symm))
  rw [zero,map_zero]
end Two


section Normal
open IntermediateField
variable {k B : Type} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [IsIntegrallyClosed B]

/-- A normal subring of a rational function field with no extra units
is a polynomial ring as soon as one element has a pole at infinity.
No regularity at the finite primes of the covering line is assumed. -/
theorem noUnits (g : B →ₐ[k] RatFunc k) (hg : Function.Injective g)
    (a : B) (pos : 0 < (g a).intDegree)
    (hu : ∀ b : B, IsUnit b → ∃ c : k, b = algebraMap k B c) :
    Nonempty (B ≃ₐ[k] k[X]) := by
  let U := FractionRing B
  let ι := algebraMap B U
  let l : U →+* RatFunc k := IsFractionRing.lift hg
  have agrees (x : B) : l (ι x) = g x := IsFractionRing.lift_algebraMap hg x
  let j : U →ₐ[k] RatFunc k :=
    { l with
      commutes' := fun x => by
        rw [IsScalarTower.algebraMap_apply k B U]
        exact (agrees _).trans (g.commutes x) }
  have eq (x : B) : j (ι x) = g x := agrees x
  obtain ⟨u,up,hE⟩ := poleGenerator j.fieldRange (g a) (AlgHom.mem_fieldRange.mpr ⟨_,eq a⟩) pos
  obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp (show u ∈ j.fieldRange from
    hE.symm ▸ mem_adjoin_simple_self k u)
  have belongs (x : B) : g x ∈ k⟮u⟯ := by
    rw [← hE]; exact AlgHom.mem_fieldRange.mpr ⟨_,eq x⟩
  obtain ⟨p,q,r⟩ := (mem_adjoin_simple_iff k _).mp (belongs a)
  have hn : g a ≠ 0 := fun e => by simp [e] at pos
  have hp : p ≠ 0 := fun e => hn (by rw [r,e,map_zero,zero_div])
  have hq : q ≠ 0 := fun e => hn (by rw [r,e,map_zero,div_zero])
  obtain ⟨np,dp⟩ := degreeAtPole u up p hp
  obtain ⟨nq,dq⟩ := degreeAtPole u up q hq
  have gt : q.natDegree < p.natDegree := by
    rw [r,RatFunc.intDegree_div np nq,dp,dq,sub_pos] at pos
    exact_mod_cast (lt_of_mul_lt_mul_right pos up.le)
  obtain ⟨v,hv⟩ := liftPole t a p q gt (j.injective (by
    change j (aeval t p) = j (ι a * aeval t q)
    rw [map_mul,← aeval_algHom_apply,← aeval_algHom_apply,ht,eq]
    exact ((eq_div_iff nq).mp r).symm))
  have gv : g v = u := (eq v).symm.trans ((congrArg j hv).trans ht)
  have ev (p : k[X]) : g (aeval v p) = aeval u p := by
    rw [← aeval_algHom_apply,gv]
  have inj := poleInj u up
  have iv : Function.Injective (aeval (R := k) v) := by
    intro a b e
    exact inj (by rw [← ev,← ev,e])
  refine ⟨(AlgEquiv.ofBijective (aeval v) ⟨iv,?_⟩).symm⟩
  intro x
  let m : RatFunc k →+* RatFunc k := IsFractionRing.lift
    (g := (aeval u : k[X] →ₐ[k] RatFunc k).toRingHom) inj
  have im (p : k[X]) : m (intoRat p) = aeval u p := IsFractionRing.lift_algebraMap inj p
  obtain ⟨s,b,hs⟩ := (mem_adjoin_simple_iff k _).mp (belongs x)
  let z : RatFunc k := intoRat s / intoRat b
  have mz : m z = g x := by unfold z; rw [map_div₀,im,im,hs]
  have e : aeval v z.num = x * aeval v z.denom := by
    apply hg
    rw [map_mul,ev,ev,← im,← im,← mz,← map_mul]
    exact congrArg m ((div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).mp z.num_div_denom)
  have unit : IsUnit (aeval v z.denom) :=
    ((RatFunc.isCoprime_num_denom z).symm.map (aeval v).toRingHom).isUnit_of_dvd
      (by change aeval v z.denom ∣ aeval v z.num; rw [e]; exact dvd_mul_left _ _)
  obtain ⟨c,hc⟩ := hu _ unit
  have nc : c ≠ 0 := fun h => unit.ne_zero (by rw [hc,h,map_zero])
  exact ⟨z.num * C c⁻¹,by rw [map_mul,aeval_C,e,hc,mul_assoc,← map_mul,
    mul_inv_cancel₀ nc,map_one,mul_one]⟩
end Normal


section Split
variable {f : R}
open R27Marks69.Two
open R27Transverse67 (AffineChart)

/-- Clear a single base denominator before using descent. The generator
of the localized line does not have to be an original plane coordinate. -/
theorem descendLine (ψ : R27Sector66.generic f ≃+* Kt[X])
    (base : ∀ p : L[X], ψ (embed f (pol f p)) = C (ci70 p)) :
    Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f)) := by
  have regular : denominators f ≤ nonZeroDivisors A := by
    rintro _ ⟨q,hq,rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    change pol f q ≠ 0
    intro h
    have ne := C_ne_zero.mpr (RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hq))
    exact ne (by rw [← base q,h,map_zero,map_zero])
  let D : AffineChart f := ⟨ψ.toRingHom.comp (embed f),
    ψ.injective.comp (IsLocalization.injective (R27Sector66.generic f) regular),base⟩
  obtain ⟨⟨P,⟨_,q,hq,rfl⟩⟩,e⟩ := IsLocalization.surj (denominators f) (ψ.symm X)
  change ψ.symm X * embed f (pol f q) = embed f P at e
  have deg : (D.φ P).natDegree = 1 := by
    change (ψ (embed f P)).natDegree = 1
    rw [← e,map_mul,ψ.apply_symm_apply,base,mul_comm,natDegree_C_mul
      (RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hq)),natDegree_X]
  obtain ⟨H,h⟩ := D.replace P deg
  obtain ⟨u,du⟩ := H.rationalLinear h
  obtain ⟨J,hJ⟩ := H.replace _ du
  exact R27Transverse67.lineFibre (J.descend hJ)

/-- Only the two coordinate pole tests are used. Extra units are tested
in the actual source, after normalization of the field image. -/
theorem split (φ : MapFor f) (inj : Function.Injective φ) (base : Base φ)
    (axes : ∀ i : Fin 2, R27Log68.FiniteOK X (φ (embed f (MvPolynomial.X i))))
    (a : R27Sector66.generic f) (pos : 0 < (φ a).intDegree) : AffineMap f ∨ LaurentMap f := by
  obtain ⟨e,ie,ep,range⟩ := R27Log68.laurentImage
  have he : Function.Bijective e.rangeRestrict :=
    ⟨fun _ _ h => ie (congrArg Subtype.val h),e.rangeRestrict_surjective⟩
  let u := RingEquiv.ofBijective e.rangeRestrict he
  let r := φ.codRestrict e.range fun z => (range _).mpr
    (forward X φ base (fun i => ⟨axes i,by simp⟩) z).1
  let ψ := u.symm.toRingHom.comp r
  have comm (z : R27Sector66.generic f) : e (ψ z) = φ z := congrArg Subtype.val (u.apply_symm_apply (r z))
  have ip : Function.Injective ψ := fun x y eq =>
    inj ((comm x).symm.trans ((congrArg e eq).trans (comm y)))
  have b (p : L[X]) : ψ (embed f (pol f p)) = lc (ci70 p) := by
    apply ie
    rw [comm,base,lc,← toLaurent_C,ep]
  by_cases extra : ∃ v : R27Sector66.generic f, IsUnit v ∧ ∀ c : Kt, ψ v ≠ lc c
  · exact .inr ⟨ψ,ip,b,extra⟩
  left
  obtain ⟨l,hl⟩ := liftConstants ψ ip b
  let B := R27Sector66.generic f
  let _ : IsDomain B := Function.Injective.isDomain ψ ip
  let _ : Algebra Kt B := l.toAlgebra
  let g : B →ₐ[Kt] RatFunc Kt :=
    { φ with
      commutes' := fun c => by
        change φ (l c) = _
        rw [← comm,hl,lc,← toLaurent_C,ep,intoRat,RatFunc.algebraMap_C]; rfl }
  push Not at extra
  obtain ⟨j⟩ := noUnits g inj a pos (fun v hv => by
    obtain ⟨c,hc⟩ := extra v hv
    exact ⟨c,ip (hc.trans (hl c).symm)⟩)
  obtain ⟨e⟩ := descendLine j.toRingEquiv (by
    intro p
    have k : embed f (pol f p) = l (ci70 p) := ip ((b p).trans (hl _).symm)
    rw [k]
    exact j.commutes _)
  exact ⟨e.toAlgHom,e.injective⟩

theorem two (data : Param f) : AffineMap f ∨ LaurentMap f := by
  obtain ⟨x,eq,⟨i,pos⟩,axes⟩ := data
  obtain ⟨φ,inj,base,agree⟩ := intoFunctionField eq i pos
  exact split φ inj base (fun k => by rw [agree]; exact axes k)
    (embed f (MvPolynomial.X i)) (by rw [agree]; exact pos)
end Split


section Rigid
open R27Transverse67 (Stein)
variable {f : R} {Y : Seat59.Fixed f} {P : Extension Y}
  {p : R27Transverse67.Pair Y} {I : R27Transverse67.Intersection p}
  (S : Stein P I) {v : R}
  (H : FibreRing v ≃ₐ[E v] Polynomial (E v))

/-- Both localization denominators are retained in the divisibility
argument. A reduced level suffices, even if it is reducible. -/
theorem squarefreeImage {a : R} (sf : Squarefree a) : Squarefree (H (j v a)) := by
  let e := H.toRingEquiv.toRingHom.comp (j v)
  have ie : Function.Injective e := H.injective.comp (j_injective v)
  have sur (z : (E v)[X]) : ∃ b : R, ∃ s : R27Fibre60.S v, z * e s.val = e b := by
    obtain ⟨⟨b,s⟩,h⟩ := IsLocalization.surj (R27Fibre60.S v) (H.symm z)
    change H.symm z * j v s.val = j v b at h
    exact ⟨b,s,show z * H (j v s.val) = H (j v b) by rw [← h,map_mul,H.apply_symm_apply]⟩
  have unit (s : R27Fibre60.S v) : IsUnit (e s.val) :=
    (IsLocalization.map_units (FibreRing v) s).map H
  change Squarefree (e a)
  apply (isRadical_iff_squarefree_of_ne_zero ((map_ne_zero_iff _ ie).mpr sf.ne_zero)).mp
  intro n z hz
  by_cases zero : n = 0
  · rw [zero,pow_zero] at hz
    exact dvd_trans hz (one_dvd z)
  obtain ⟨b,s,hs⟩ := sur z
  have h : e a ∣ e b ^ n := by rw [← hs,mul_pow]; exact dvd_mul_of_dvd_left hz _
  obtain ⟨w,hw⟩ := h
  obtain ⟨c,r,hr⟩ := sur w
  have dv : a ∣ b^n * r.val := ⟨c,ie (by rw [map_mul,map_pow,hw,mul_assoc,hr,map_mul])⟩
  have dr : a ∣ (b*r.val)^n := by
    rw [mul_pow]
    exact dv.trans (mul_dvd_mul_left _ (dvd_pow_self _ zero))
  have last := map_dvd e ((sf.dvd_pow_iff_dvd zero).mp dr)
  rw [map_mul,← hs,mul_assoc] at last
  exact ((unit s).mul (unit r)).dvd_mul_right.mp last

local notation "Ω" => AlgebraicClosure R27Pencil59.T

/-- Count all geometric roots of the very same meeting level. -/
theorem reducedDegree (reg : R27Classification58.Regular f) (sf : Squarefree (f - (Y.r : R)))
    (eq : IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter})
    (one : S.hits = 1) : (H (j v f)).natDegree = 1 := by
  obtain ⟨b,hb⟩ := R27Intersection68.Chart.changeBase S eq
  let Q := H (j v (f - (Y.r : R)))
  let e := (algebraMap R27Pencil59.T Ω).comp b.symm.toRingHom
  have sep0 : Q.Separable := PerfectField.separable_iff_squarefree.mpr (squarefreeImage H sf)
  have sep : (Q.map e).Separable := sep0.map
  have d0 : Q.degree ≠ 0 := by
    intro zero
    have tr := S.transverseLevel reg
    rw [← eq] at tr
    let c := Q.coeff 0
    have h : j v (f - (Y.r : R)) = scalar v c :=
      H.injective ((eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by simp [natDegree,zero])).trans
        (H.commutes c).symm)
    have r : inc (f - (Y.r : R)) = algebraMap (E v) Fld c :=
      (toField_j v _).symm.trans ((congrArg (toField v) h).trans ((toField v).commutes c))
    exact tr (r.symm ▸ isAlgebraic_algebraMap c)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (Q.map e) (by rw [degree_map]; exact d0)
  have roots : (Q.map e).roots = {x} := by
    apply ((nodup_roots sep).ext (Multiset.nodup_singleton _)).mpr
    intro y
    rw [mem_roots sep.ne_zero,Multiset.mem_singleton]
    exact ⟨fun hy => R27Intersection68.Chart.oneRoot S H one b hb y x hy hx,fun h => h.symm ▸ hx⟩
  have d := (IsAlgClosed.splits (Q.map e)).natDegree_eq_card_roots
  rw [roots,Multiset.card_singleton,natDegree_map] at d
  unfold Q at d
  rw [map_sub,map_sub,map_natCast,map_natCast,← map_natCast (C : E v →+* Polynomial (E v)),
    natDegree_sub_C] at d
  exact d

theorem reducedChart (reg : R27Classification58.Regular f) (sf : Squarefree (f - (Y.r : R)))
    (aff : R27Intersection68.Chart.AffineLeaf S) : S.LineChart := by
  intro a b c one d
  obtain ⟨v,eq,⟨H⟩⟩ := aff a b c one d
  have co := R27Intersection68.Chart.rational H (R27Balance69.Plane.parameterTrans S eq)
    (reducedDegree S H reg sf eq one)
  obtain ⟨D,h⟩ := R27Intersection68.Chart.overConstants co
  refine ⟨v,D,eq,X,1,by simp,?_⟩
  simp [h]

/-- Fix h and the Stein datum once, before g. The diagonal inside
realized is the chosen one. Only isotropy on that realization is used. -/
theorem uniform [IrreducibleSpace P.T] (reg : R27Classification58.Regular f)
    (sf : Squarefree (f - (Y.r : R))) (small : Small Y)
    (geo : Geometry P) (q : R27Transverse67.Pair Y) :
    ∃ h : Numerical q,
      (∀ x, R27Transverse67.PrincipalPair q (realized q h).frame x) →
      ∃ U : Stein P (realized q h), U.LineChart ∧
       ∀ g : Y.G.X ⟶ P.T, R27Intersection68.Ratio.Presents q P g →
         R27Intersection68.Comparison.GenericSquare q U g := by
  obtain ⟨h,go⟩ := geo q
  refine ⟨h,fun free => ?_⟩
  obtain ⟨d,⟨a⟩,desc⟩ := go free
  let U := R27Balance69.Connected.stein d a (realized q h) small
  refine ⟨U,reducedChart U reg sf ?_,fun g hg =>
    (R27Balance69.Connected.fixed (I := realized q h) d a desc small g hg).1⟩
  exact fun _ _ _ i j => R27Balance69.Plane.identify U (desc i j)

theorem present {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t) :
    let P := onMeeting z t m (pencil target z)
    R27Classification58.Regular f → (∃ i, FixedOrder (Meeting.A z t m) i) →
    Geometry P → Link69 P := by
  intro P reg order geo q
  have hd : 0 < f.totalDegree := Nat.pos_of_ne_zero fun h =>
    reg.1 _ (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h)
  let Y := Meeting.A z t m
  have small : Small Y := fun j _ => ceiling Y ((fixedIffSmall Y hd).mp order) j
  have : IrreducibleSpace P.T := R27Balance69.Base.irreducible
  obtain ⟨h,go⟩ := uniform reg m.reduced small geo q
  refine ⟨h,fun free g hg => ?_⟩
  obtain ⟨U,chart,square⟩ := go free
  exact ⟨U,square g hg,chart⟩
end Rigid


section EquationTest
open LaurentPolynomial (invert invert_C invert_T T_add T_zero isUnit_T)
variable {f : R}

/-- An equation in two Laurent polynomials, no chosen orientation. -/
def Solve (f : R) : Prop :=
  ∃ x : Fin 2 → LP,
    MvPolynomial.eval₂Hom (lc.comp (ci70.comp C)) x (extend L f) = lc (ci70 X) ∧
    ∃ i, ∀ c : Kt, x i ≠ lc c

theorem reverseSide (w : LP) (n : ℕ) (p : Kt[X])
    (eq : toLaurent p = w * mon n) (le : p.natDegree ≤ n) :
    invert w ∈ toLaurent.range := by
  have e : w = toLaurent p * mon (-n) := by
    rw [eq,mul_assoc,mon,← T_add,add_neg_cancel,T_zero,mul_one]
  rw [e,p.as_sum_support_C_mul_X_pow,map_sum,Finset.sum_mul,map_sum]
  apply Subring.sum_mem
  intro i hi
  have h := (le_natDegree_of_mem_supp i hi).trans le
  exact ⟨C (p.coeff i)*X^(n-i),by
    rw [map_mul,toLaurent_C,toLaurent_X_pow,map_mul toLaurent,toLaurent_C,toLaurent_X_pow,
      mul_assoc,mon,← T_add,map_mul,invert_C,invert_T,show -(↑i + -(n:ℤ)) = ↑(n-i) by omega]⟩

theorem chooseSide (e : LP →+* RatFunc Kt) (ie : Function.Injective e)
    (ep : ∀ p, e (toLaurent p) = intoRat p) (w : LP) (nc : ∀ c : Kt, w ≠ lc c) :
    0 < (e w).intDegree ∨ 0 < (e (invert w)).intDegree := by
  by_cases pos : 0 < (e w).intDegree
  · exact .inl pos
  have nz : w ≠ 0 := fun h => nc 0 (by rw [h,map_zero])
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow w
  have d := congrArg (fun a => (e a).intDegree) hp
  change (e (toLaurent p)).intDegree = (e (w*mon n)).intDegree at d
  rw [ep,map_mul,mon,← toLaurent_X_pow,ep,RatFunc.intDegree_mul
    ((map_ne_zero_iff _ ie).mpr nz) (RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)),
    RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,natDegree_X_pow] at d
  obtain ⟨q,hq⟩ := reverseSide w n p hp (by omega)
  right
  rw [← hq,ep,RatFunc.intDegree_polynomial]
  by_contra bad
  have eq := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  apply nc (q.coeff 0)
  apply invert.injective
  rw [lc,invert_C,← hq,eq,toLaurent_C,coeff_C_zero]

theorem orientPair (h : Solve f) : Param f := by
  obtain ⟨x,hx,i,nc⟩ := h
  obtain ⟨e,ie,ep,range⟩ := R27Log68.laurentImage
  have val (c : Kt) : e (lc c) = intoRat (C c) := by rw [lc,← toLaurent_C,ep]
  have go (s : LP →+* LP) (fix : ∀ c, s (lc c) = lc c) (pos : 0 < (e (s (x i))).intDegree) :
      Param f := by
    let u := MvPolynomial.eval₂Hom (lc.comp (ci70.comp C)) x
    let y (j : Fin 2) := e (s (x j))
    have agree : at70 y = (e.comp s).comp u := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change at70 y (MvPolynomial.C c) = e (s (u (MvPolynomial.C c)))
        rw [at70,MvPolynomial.eval₂Hom_C,show u (MvPolynomial.C c) = lc (ci70 (C c))
          from MvPolynomial.eval₂Hom_C _ _ _,fix,val]
        rfl
      intro j
      simp only [at70,u,RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
      rfl
    refine ⟨y,?_,⟨i,pos⟩,fun j => (range _).mp ⟨_,rfl⟩⟩
    unfold Equation
    rw [agree]
    change e (s (u (extend L f))) = _
    rw [show u (extend L f) = _ from hx,fix,val]
  rcases chooseSide e ie ep _ nc with pos|pos
  · exact go (RingHom.id _) (fun _ => rfl) pos
  exact go invert.toRingEquiv.toRingHom invert_C pos

theorem solveFromPlane (φ : A →+* LP)
    (base : ∀ p : L[X], φ (pol f p) = lc (ci70 p))
    (w : A) (nc : ∀ c, φ w ≠ lc c) : Solve f := by
  let x (i : Fin 2) := φ (MvPolynomial.X i)
  have coeff (c : L) : φ (MvPolynomial.C c) = lc (ci70 (C c)) := by
    rw [show MvPolynomial.C c = pol f (C c) from (eval₂_C _ _).symm,base]
  have eq : MvPolynomial.eval₂Hom (lc.comp (ci70.comp C)) x = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval₂Hom_C,coeff]; rfl
    exact fun i => MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨x,?_,?_⟩
  · rw [eq,show extend L f = pol f X from (eval₂_X _ _).symm,base]
  by_contra! bad
  have all (u : A) : φ u ∈ lc.range := by
    induction u using MvPolynomial.induction_on with
    | C c => exact ⟨_,(coeff c).symm⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      obtain ⟨c,hc⟩ := bad i
      rw [map_mul]; exact mul_mem ha (show φ (MvPolynomial.X i) ∈ lc.range from ⟨c,hc.symm⟩)
  obtain ⟨c,hc⟩ := all w
  exact nc c hc.symm

/-- The raw equation is necessary as well as sufficient at the original
regularity guard. No conclusion about the existence of a solution is assumed. -/
theorem criterion (reg : R27Classification58.Regular f) :
    Solve f ↔ AffineMap f ∨ LaurentMap f := by
  refine ⟨fun s => two (orientPair s),?_⟩
  rintro (a|b)
  · obtain ⟨e⟩ := R27Growth68.oneMark f reg (oneParam a)
    obtain ⟨w,co⟩ := lineCoordinate (nonconstant reg.1) e
    obtain ⟨D,hw⟩ := R27Intersection68.Chart.overConstants co
    apply solveFromPlane (toLaurent.comp D.φ) _ (extend L w)
    · intro c h
      change toLaurent (D.φ (extend L w)) = LaurentPolynomial.C c at h
      rw [hw,← toLaurent_C] at h
      have d := congrArg natDegree (toLaurent_injective h)
      rw [natDegree_X,natDegree_C] at d
      contradiction
    intro p
    rw [RingHom.comp_apply,D.base,toLaurent_C]
  obtain ⟨D⟩ := chartOfGeneric (R27Composed67.splitLaurent (twoParam b))
  obtain ⟨w,q,nq,h⟩ := D.clear (mon 1)
  apply solveFromPlane D.φ D.base w
  intro c hc
  rw [D.base,hc] at h
  have e : toLaurent (C c) = toLaurent (X^1*C (ci70 q)) := by
    rw [map_mul,toLaurent_C,toLaurent_X_pow,toLaurent_C]
    exact h
  have d := congrArg natDegree (toLaurent_injective e)
  rw [natDegree_C,mul_comm,natDegree_C_mul (RatFunc.algebraMap_ne_zero nq),natDegree_X_pow] at d
  contradiction
end EquationTest


section TwoPoints
open R27Log68 IntermediateField
variable {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (A0 : R27Marks69.Atlas z)
    (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "D" => R27Marks69.marks z t A0 P tr

/-- A generator with a pole at x is regular at every other deleted point.
Otherwise degree comparison puts the two local rings in inclusion. -/
theorem other (x y : Mark P) (ne : x ≠ y) {w : Fld} (nw : w ≠ 0)
    (vx : ((D).v x).v w = -1) (gen : ∀ a : Fld, a ∈ (E f)⟮w⟯) : 0 ≤ ((D).v y).v w := by
  by_contra! vy
  apply ne
  apply R27Marks69.separated z t A0 P tr x y
  intro a ha
  by_cases n : a = 0
  · rw [n]; exact zero_mem _
  have lo := ((((D).v x).regular a).mp ha).resolve_left n
  obtain ⟨p,q,pn,qn,e,de⟩ := poleQuot _ (R27Marks69.Poles.St D x).trivial nw
    (show ((D).v x).v w < 0 by rw [vx]; decide) n (gen a)
  have eval := @atPole f ((D).v y) (R27Marks69.Poles.St D y).trivial w nw vy
  obtain ⟨_,hp⟩ := eval p pn
  obtain ⟨nq,hq⟩ := eval q qn
  rw [vx,mul_neg_one,neg_sub] at de
  have le : (p.natDegree:ℤ) ≤ q.natDegree := by omega
  rw [e,((D).v y).product n nq,hq] at hp
  exact (((D).v y).regular a).mpr (.inr (by
    have l := mul_le_mul_of_nonpos_right le vy.le
    omega))

/-- Simultaneously place x at infinity and y at zero. -/
theorem coordinate (x y : Mark P) (ne : x ≠ y)
    (rx : RationalPoint P x) (ry : RationalPoint P y)
    (g : Fld →ₐ[E f] RatFunc (E f)) :
    ∃ u : FibreRing f, toField f u ≠ 0 ∧ ((D).v x).v (toField f u) = -1 ∧
      0 < ((D).v y).v (toField f u) ∧ ∀ a : Fld, a ∈ (E f)⟮toField f u⟯ := by
  obtain ⟨u,nu,vx,gen⟩ := poleWithField z t A0 P tr x rx g
  rcases (other z t A0 P tr x y ne nu vx gen).eq_or_lt with h|h
  · obtain ⟨c,hc⟩ := R27Marks69.cancelAt z t A0 P tr y ry _ 1 nu one_ne_zero
      (h.symm.trans ((D).v y).one.symm)
    rw [mul_one] at hc
    have nc : c.val ≠ 0 := by
      intro bad
      rw [bad,sub_zero] at hc
      exact lt_irrefl _ (hc.resolve_left nu)
    have hz := (R27Marks69.Poles.St D x).trivial (-c) (neg_ne_zero.mpr nc)
    change ((D).v x).v (-c.val) = 0 at hz
    obtain ⟨n,e⟩ := smaller _ nu (neg_ne_zero.mpr nc) (show ((D).v x).v (toField f u) <
      ((D).v x).v (-c.val) by rw [hz,vx]; decide)
    rw [← sub_eq_add_neg] at n e
    refine ⟨u - algebraMap (E f) _ c,?_⟩
    rw [map_sub,(toField f).commutes]
    change toField f u - c.val ≠ 0 ∧ _
    refine ⟨n,e.trans vx,h ▸ hc.resolve_left n,fun a => ?_⟩
    apply (show (E f)⟮toField f u⟯ ≤ (E f)⟮toField f u - c.val⟯ from
      adjoin_simple_le_iff.mpr ?_) (gen a)
    let B := (E f)⟮toField f u - c.val⟯
    have m := B.add_mem (mem_adjoin_simple_self _ _) (B.algebraMap_mem c)
    change toField f u - c.val + c.val ∈ B at m
    simpa using m
  exact ⟨u,nu,vx,h,gen⟩

/-- Clear the second pole with a power of the same u. At the first pole
cancel leading residues over E. The degree is controlled by the order. -/
theorem clearOther (reg : R27Classification58.Regular f)
    (x y : Mark P) (rx : RationalPoint P x) (only : ∀ a : Mark P, a = x ∨ a = y)
    (u : FibreRing f) (nu : toField f u ≠ 0) (vx : ((D).v x).v (toField f u) = -1)
    (vy : 0 < ((D).v y).v (toField f u)) (a : FibreRing f) :
    ∃ (n : ℕ) (p : (E f)[X]), aeval u p = a * u^n := by
  let V := (D).v x
  let W := (D).v y
  let B := Algebra.adjoin (E f) {u}
  have constant (b : FibreRing f) (hx : toField f b ∈ V.R) (hy : toField f b ∈ W.R) : b ∈ B := by
    have c := R27Marks69.constantAtMarks z t A0 P tr reg (toField f b) ⟨b,rfl⟩ fun k => by
      rcases only k with rfl|rfl
      · exact hx
      exact hy
    have eq : algebraMap (E f) (FibreRing f) ⟨_,c⟩ = b :=
      toField_injective f ((toField f).commutes ⟨_,c⟩)
    rw [← eq]; exact B.algebraMap_mem _
  have all (n : ℕ) (b : FibreRing f) (bound : -(n:ℤ) ≤ V.v (toField f b))
      (hy : toField f b ∈ W.R) : b ∈ B := by
    induction n generalizing b with
    | zero => exact constant b ((V.regular _).mpr (.inr (by simpa using bound))) hy
    | succ n ih =>
      by_cases zw : toField f b = 0
      · exact constant b ((V.regular _).mpr (.inl zw)) hy
      by_cases low : -(n:ℤ) ≤ V.v (toField f b)
      · exact ih b low hy
      have e : V.v (toField f b) = V.v (toField f u^(n+1)) := by
        change V.v (toField f u) = -1 at vx
        rw [V.power nu,vx]
        omega
      obtain ⟨c,h⟩ := R27Marks69.cancelAt z t A0 P tr x rx _ _ zw (pow_ne_zero _ nu) e
      let k := algebraMap (E f) (FibreRing f) c * u^(n+1)
      have hk : k ∈ B := B.mul_mem (B.algebraMap_mem _)
        (B.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
      have eq : toField f (b-k) = toField f b - c.val * toField f u^(n+1) := by
        rw [map_sub,map_mul,map_pow,(toField f).commutes]; rfl
      have hy' : toField f (b-k) ∈ W.R := by
        have base : c.val ∈ W.R := by
          rw [← (R27Marks69.Poles.St D y).base c]
          exact Subtype.property _
        rw [eq]; exact W.R.sub_mem hy (W.R.mul_mem base (W.R.pow_mem
          ((W.regular _).mpr (.inr vy.le)) _))
      rw [← eq] at h
      have sub : b-k ∈ B := by
        rcases h with zero|lt
        · exact constant _ ((V.regular _).mpr (.inl zero)) hy'
        change V.v (toField f b) < V.v (toField f (b-k)) at lt
        exact ih _ (by omega) hy'
      simpa using B.add_mem sub hk
  let n := (-W.v (toField f a)).toNat
  have hy : toField f (a*u^n) ∈ W.R := by
    rw [map_mul,map_pow]
    by_cases na : toField f a = 0
    · rw [na,zero_mul]; exact zero_mem _
    refine (W.regular _).mpr (.inr ?_)
    rw [W.product na (pow_ne_zero _ nu),W.power nu]
    have b := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ W.v (toField f u) from vy)
      (Int.natCast_nonneg n)
    unfold n at *
    omega
  have m := all (-V.v (toField f (a*u^n))).toNat _ (by omega) hy
  rw [show B = _ from Algebra.adjoin_singleton_eq_range_aeval (E f) u] at m
  exact ⟨n,m⟩
end TwoPoints


section RationalPair
open R27Log68 IntermediateField
variable {f : R}

/-- Send the chosen generator to the outer variable. Coefficients go
through the actual parameter fraction field, not a specialization. -/
theorem reparameterize (tr : Transcendental ℚ f) (w : Fld)
    (iw : Function.Injective (aeval (R := E f) w))
    (gen : ∀ a : Fld, a ∈ (E f)⟮w⟯) :
    ∃ (b : E f →+* Kt) (j : Fld →+* RatFunc Kt),
      (∀ p : (E f)[X], j (aeval w p) = intoRat (p.map b)) ∧ j (inc f) = intoRat (C (ci70 X)) := by
  have := parameterFraction tr
  let b : E f →+* Kt := IsFractionRing.lift (g := R27Transverse67.embedQ)
      R27Transverse67.embedQinj
  have bx : b (param f X) = ci70 X := by
    have h : b (param f X) = ci70 (X.map R27Transverse67.extQ) :=
      IsFractionRing.lift_algebraMap (g := R27Transverse67.embedQ) R27Transverse67.embedQinj X
    rwa [map_X] at h
  let s : RatFunc (E f) →+* Fld := IsFractionRing.lift
    (g := (aeval (R := E f) w).toRingHom) iw
  have es (p : (E f)[X]) : s (intoRat p) = aeval w p :=
    IsFractionRing.lift_algebraMap (g := (aeval (R := E f) w).toRingHom) iw p
  have onto : Function.Surjective s := by
    intro a
    obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff _ _).mp (gen a)
    exact ⟨intoRat p / intoRat q,by rw [map_div₀,es,es,e]⟩
  let d := RingEquiv.ofBijective s ⟨s.injective,onto⟩
  let h := intoRat.comp (mapRingHom b)
  have ih : Function.Injective h := (RatFunc.algebraMap_injective Kt).comp
    (Polynomial.map_injective _ b.injective)
  let j := (IsFractionRing.lift (K := RatFunc (E f)) ih).comp d.symm.toRingHom
  have ej (p : (E f)[X]) : j (aeval w p) = intoRat (p.map b) := by
    rw [← es]
    change IsFractionRing.lift ih (d.symm (d (intoRat p))) = _
    rw [d.symm_apply_apply]
    exact IsFractionRing.lift_algebraMap ih p
  have e : inc f = aeval w (C (param f X)) := by
    rw [aeval_C]
    change inc f = inc (atBase f X)
    rw [baseX]
  exact ⟨b,j,ej,by rw [e,ej,map_C,bx]⟩

variable {T : Tower f} (z : Reached T) (t : Trace z.y) (A0 : R27Marks69.Atlas z)
    (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "D" => R27Marks69.marks z t A0 P tr

include t A0 tr in
theorem twoPoints (reg : R27Classification58.Regular f)
    (x y : Mark P) (ne : x ≠ y) (rx : RationalPoint P x) (ry : RationalPoint P y)
    (only : ∀ a : Mark P, a = x ∨ a = y)
    (g : Fld →ₐ[E f] RatFunc (E f)) : Param f ∧ LaurentMap f := by
  obtain ⟨u,nu,vx,vy,gen⟩ := coordinate z t A0 P tr x y ne rx ry g
  let w := toField f u
  let V := (D).v x
  let W := (D).v y
  change V.v w = -1 at vx
  change 0 < W.v w at vy
  change w ≠ 0 at nu
  have neg : V.v w < 0 := by omega
  have iw : Function.Injective (aeval (R := E f) w) := by
    intro p q h
    by_contra n
    exact (atPole V (R27Marks69.Poles.St D x).trivial nu neg (p-q)
      (sub_ne_zero.mpr n)).1 (by rw [map_sub,h,sub_self])
  obtain ⟨b,J,eJ,Jf⟩ := reparameterize tr w iw gen
  have jX : J w = intoRat X := by simpa only [aeval_X,map_X] using eJ X
  let a (i : Fin 2) := J (inc (MvPolynomial.X i))
  have eq : Equation f a := by
    have agree : (at70 a).comp (extend L) = J.comp inc := by
      apply MvPolynomial.ringHom_ext
      · exact fun r => DFunLike.congr_fun (RingHom.ext_rat
          (((at70 a).comp (extend L)).comp MvPolynomial.C) ((J.comp inc).comp MvPolynomial.C)) r
      intro i
      rw [RingHom.comp_apply,MvPolynomial.map_X,at70,MvPolynomial.eval₂Hom_X']
      rfl
    exact (DFunLike.congr_fun agree f).trans Jf
  have axis (i : Fin 2) :
      R27Log68.FiniteOK X (a i) ∧ (a i).intDegree = -V.v (inc (MvPolynomial.X i)) := by
    obtain ⟨n,p,e⟩ := clearOther z t A0 P tr reg x y rx only u nu vx vy (j f (MvPolynomial.X i))
    have hp := congrArg (toField f) e
    rw [← aeval_algHom_apply,map_mul,toField_j,map_pow] at hp
    change aeval w p = inc (MvPolynomial.X i) * w ^ n at hp
    have ni := Seat59.inc_ne (MvPolynomial.X_ne_zero (R := ℚ) i)
    have pn : p ≠ 0 := by
      intro zero
      exact mul_ne_zero ni (pow_ne_zero n nu) (hp.symm.trans (by rw [zero,map_zero]))
    have d := (atPole V (R27Marks69.Poles.St D x).trivial nu neg p pn).2
    rw [hp,V.product ni (pow_ne_zero n nu),V.power nu,vx] at d
    have denom : (intoRat (X^n : Kt[X]) : RatFunc Kt) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero n X_ne_zero)
    have r : a i = intoRat (p.map b) / intoRat (X^n) := by
      apply (eq_div_iff denom).mpr
      rw [← eJ,hp,map_mul,map_pow,map_pow,jX]
    refine ⟨(R27Log68.denominatorCriterion X_ne_zero _).mpr ⟨_,_,r⟩,?_⟩
    rw [r,RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero pn)) denom,
      RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,natDegree_map,natDegree_X_pow]
    change V.v (inc (MvPolynomial.X i)) + (n : ℤ) * -1 = (p.natDegree : ℤ) * -1 at d
    simp only [mul_neg_one] at d
    omega
  obtain ⟨i,hi⟩ := (D).outside x
  have negi : V.v (inc (MvPolynomial.X i)) < 0 :=
    lt_of_not_ge (fun e => hi ((V.regular _).mpr (.inr e)))
  have sol : Param f := ⟨a,eq,⟨i,by rw [(axis i).2]; exact neg_pos.mpr negi⟩,fun j => (axis j).1⟩
  refine ⟨sol,(two sol).resolve_left ?_⟩
  rintro ⟨φ,inj⟩
  have inv : W.v w⁻¹ < 0 := by
    have h := W.product nu (inv_ne_zero nu)
    rw [mul_inv_cancel₀ nu,W.one] at h
    omega
  have gen' (a : Fld) : a ∈ (E f)⟮w⁻¹⟯ := by
    apply (show (E f)⟮w⟯ ≤ (E f)⟮w⁻¹⟯ from adjoin_simple_le_iff.mpr ?_) (gen a)
    simpa only [inv_inv] using (E f)⟮w⁻¹⟯.inv_mem (mem_adjoin_simple_self _ _)
  obtain ⟨v,hv,_⟩ := liftGenerator z t A0 P tr y _ (inv_ne_zero nu) inv gen'
  have unit : IsUnit u := isUnit_of_dvd_one ⟨v, (toField_injective f (show
      toField f (u*v) = toField f 1 by rw [map_mul,map_one,hv]; exact mul_inv_cancel₀ nu)).symm⟩
  obtain ⟨c,_,h⟩ := Polynomial.isUnit_iff.mp (unit.map φ)
  have hc : algebraMap (E f) (FibreRing f) c = u := inj ((φ.commutes c).trans h)
  have eqc : w = c.val := (congrArg (toField f) hc.symm).trans ((toField f).commutes c)
  rw [eqc] at vx
  have vc : V.v c.val = 0 := (R27Marks69.Poles.St D x).trivial c (eqc ▸ nu)
  omega
end RationalPair


section PolynomialCase
open R27Marks69.Two R27Log68
variable {v : R}

/-- In this chart the only
allowed pole is infinity. No regularity hypothesis on the new v. -/
def LineSolve (v : R) : Prop :=
  ∃ x : Fin 2 → RatFunc Kt, Equation v x ∧ (∃ i, 0 < (x i).intDegree) ∧
    ∀ i, FiniteOK 1 (x i)

theorem recoverLine (s : LineSolve v) :
    Nonempty (FibreRing v ≃ₐ[E v] Polynomial (E v)) := by
  obtain ⟨x,eq,⟨i,pos⟩,axes⟩ := s
  obtain ⟨φ,inj,base,agree⟩ := intoFunctionField eq i pos
  have poly (a : R27Sector66.generic v) : ∃ p : Kt[X], φ a = intoRat p := by
    obtain ⟨p,n,h⟩ := (denominatorCriterion (one_ne_zero : (1:Kt[X]) ≠ 0) _).mp
      (forward 1 φ base (fun i => by rw [agree]; exact ⟨axes i,by simp⟩) a).1
    exact ⟨p,by simpa only [one_pow,map_one,div_one] using h⟩
  let e := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h),φ.rangeRestrict_surjective⟩
  let l := e.symm.toRingHom.comp ((intoRat.comp C).codRestrict φ.range (fixed φ base))
  have hl (c : Kt) : φ (l c) = intoRat (C c) := congrArg Subtype.val
    (e.apply_symm_apply (((intoRat.comp C).codRestrict φ.range (fixed φ base)) c))
  let B := R27Sector66.generic v
  let _ : IsDomain B := Function.Injective.isDomain φ inj
  let _ : Algebra Kt B := l.toAlgebra
  let g : B →ₐ[Kt] RatFunc Kt :=
    { φ with
      commutes' := fun c => by
        change φ (l c) = _
        rw [hl,intoRat,RatFunc.algebraMap_C]; rfl }
  let a := embed v (MvPolynomial.X i)
  obtain ⟨p,hp⟩ := poly a
  have pd : 0 < p.natDegree := by
    have h : 0 < (φ a).intDegree := by unfold a; rw [agree]; exact pos
    rw [hp,RatFunc.intDegree_polynomial] at h
    exact_mod_cast h
  obtain ⟨w,_,_,_,_,iw,hit⟩ := joint g inj a p pd hp
  have sur : Function.Surjective (aeval (R := Kt) w) := by
    intro y
    obtain ⟨q,hq⟩ := poly y
    obtain ⟨r,hr,_⟩ := hit y q hq
    exact ⟨r,hr⟩
  let d := (AlgEquiv.ofBijective (aeval w) ⟨iw,sur⟩).symm
  apply descendLine d.toRingEquiv
  intro p
  have k : embed v (pol v p) = l (ci70 p) := inj ((base p).trans (hl _).symm)
  rw [k]
  exact d.commutes _

theorem solveLine {u : R} (co : Coordinate v u) : LineSolve v := by
  obtain ⟨D,h⟩ := R27Intersection68.Chart.overConstants co
  let x (i : Fin 2) := intoRat (D.φ (MvPolynomial.X i))
  have e : at70 x = intoRat.comp D.φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [at70,MvPolynomial.eval₂Hom_C,RingHom.comp_apply intoRat D.φ,D.coeff]
      rfl
    exact fun i => MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨x,?_,?_,fun i => (denominatorCriterion one_ne_zero _).mpr
    ⟨D.φ (MvPolynomial.X i),0,by simp [x]⟩⟩
  · rw [Equation,e,RingHom.comp_apply,show extend L v = pol v X from (eval₂_X _ _).symm,D.base]
  by_contra! bad
  have all (a : A) : D.φ a ∈ C.range := by
    induction a using MvPolynomial.induction_on with
    | C c => exact ⟨_,(D.coeff c).symm⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      have z := bad i
      unfold x at z
      rw [RatFunc.intDegree_polynomial] at z
      rw [map_mul]
      exact mul_mem ha (show D.φ (MvPolynomial.X i) ∈ C.range from
        ⟨_,(eq_C_of_natDegree_eq_zero (by omega)).symm⟩)
  obtain ⟨c,hc⟩ := all (extend L u)
  rw [h] at hc
  have de := congrArg natDegree hc
  rw [natDegree_C,natDegree_X] at de
  contradiction
end PolynomialCase


section SamePencil
open R27Transverse67 (Stein eta)
open CategoryTheory.Limits
attribute [local instance] Extension.op Extension.sep
variable {f : R} {Y : Seat59.Fixed f} {P : Extension Y}

/-- It suffices to match the rational quotient at the generic point.
The condition refers to the given plane inclusion. -/
def Matches (p : R27Transverse67.Pair Y) (P : Extension Y) (g : Y.G.X ⟶ P.T) : Prop :=
  spMap inc ≫ Y.G.base.ι ≫ g =
    spMap (eval₂RingHom (inc.comp MvPolynomial.C) (R27Transverse67.ratio Y p.m p.u p.v)) ≫ P.chart

theorem uniqueMap (p : R27Transverse67.Pair Y) {g k : Y.G.X ⟶ P.T}
    (h : Matches p P k) (agrees : R27Intersection68.Ratio.Presents p P g) : k = g := by
  let i : sp R ⟶ Y.G.X := Y.G.base.ι
  have : IsOpenImmersion i := Y.G.base.openPlane
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := R27Intersection68.Chart.dominant inc inc_injective
  apply ext_of_isDominant_of_isSeparated P.π (R27Smooth62.ratUnique _ _) i
  apply ext_of_isDominant_of_isSeparated P.π (R27Smooth62.ratUnique _ _) (spMap inc)
  exact h.trans (agrees.2 _ inc ((map_ne_zero_iff _ inc_injective).mpr p.vn)).symm

def Factor (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, ∃ h : Numerical p, ∃ S : Stein P (realized p h),
    (∃ v : R, IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter} ∧
      LineSolve v) ∧
    ∃ (B : P.T ⟶ P.T) (σ : R27Pencil59.T →+* R27Pencil59.T),
      Matches p P (S.map ≫ B) ∧ IsPullback (eta P) (spMap σ) B (eta P)

/-- Neither g nor a proof of freeness appears in the input. -/
theorem allPresentations (reg : R27Classification58.Regular f)
    (sf : Squarefree (f - (Y.r : R))) (d : Factor P) : Link69 P := by
  intro p
  obtain ⟨h,S,⟨v,eq,sol⟩,B,σ,k,cart⟩ := d p
  exact ⟨h,fun _ g hg => ⟨S,⟨B,σ,uniqueMap p k hg,cart⟩,
    reducedChart S reg sf (fun _ _ _ _ _ => ⟨v,eq,recoverLine sol⟩)⟩⟩

/-- On the rigid branch, freeness, presentation and the one-hit guards
all follow at this meeting. Thus the residual is also necessary. -/
theorem factorIff {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t) :
    let A := Meeting.A z t m
    let P := onMeeting z t m (pencil target z)
    0 < f.totalDegree → R27Classification58.Regular f → (∃ i, FixedOrder A i) →
    RigidPole A → (Factor P ↔ Link69 P) := by
  intro A P hd reg order rigid
  refine ⟨allPresentations reg m.reduced,?_⟩
  intro link p
  have small : Small A := fun j _ => ceiling A ((fixedIffSmall A hd).mp order) j
  obtain ⟨h,go⟩ := link p
  let I := realized p h
  have free := I.free small
  obtain ⟨g,gl⟩ := R27Intersection68.Ratio.glue p I.frame target free
  have hg : R27Intersection68.Ratio.Presents p P g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ a nz => R27Intersection68.Ratio.onPlane p I.frame target free gl a nz⟩
  obtain ⟨S,sq,chart⟩ := go free g hg
  have hp := S.hit hd rigid (R27Intersection68.Marks.comparison S g hg sq)
  obtain ⟨a,b,c,alt⟩ := S.numbers reg small
  obtain ⟨i,j⟩ := alt.resolve_right fun no => hp.ne' no.1
  obtain ⟨v,D,eq,rec⟩ := chart a b c i j
  obtain ⟨B,σ,k,cart⟩ := sq
  refine ⟨h,S,⟨v,eq,solveLine (D.companion rec).1⟩,B,σ,?_,cart⟩
  rw [k]
  exact hg.2 _ inc ((map_ne_zero_iff _ inc_injective).mpr p.vn)

theorem fromIndices {H : R27Balance69.CurveIndex Y} (F : R27Balance69.SurfaceIndex H)
    (d : ∀ p : R27Transverse67.Pair Y,
      ∃ a : R27Balance69.Connected.Data p P,
        Nonempty (R27Balance69.Connected.MarksData a) ∧ R27Balance69.Connected.Descent a) :
    Geometry P := fun p => ⟨R27Balance69.numerical F p,fun _ => d p⟩
end SamePencil


/-- Same ordering as Maps. The equations contain no lifted units, isomorphisms
or chart. The generic base square is retained on the actual pencil. -/
def Residual (tails : Tails) : Prop :=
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
          Solve f) ∧
       (GenericPair A → RigidPole A → Factor (onMeeting z t m P)))

theorem equivalent (τ : Tails) : Residual τ ↔ Maps τ := by
  constructor
  · intro work cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
    obtain ⟨m,go⟩ := work cap f hf ns ng np nb nm cl gi cmp sm neg low
    refine ⟨m,fun order sec ord => ?_⟩
    obtain ⟨small,large⟩ := go order sec ord
    have reg := domainRegular f _ ns
    refine ⟨fun comp cost => ?_,fun pair rigid =>
      allPresentations reg m.reduced (large pair rigid)⟩
    rcases two (orientPair (small comp cost)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  intro work cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,go⟩ := work cap f hf ns ng np nb nm cl gi cmp sm neg low
  refine ⟨m,fun order sec ord => ?_⟩
  obtain ⟨small,large⟩ := go order sec ord
  have reg := domainRegular f _ ns
  refine ⟨fun comp cost => (criterion reg).mpr ?_,fun pair rigid =>
    (factorIff z t m hd reg order rigid).mpr (large pair rigid)⟩
  rcases small comp cost with a|b|q|⟨mv,d⟩
  · exact .inl a
  · exact .inr b
  · exact (R27Composed67.noQuadraticOpen f q).elim
  exact (R27Composed67.noPositive (Meeting.A z t m) hd comp mv d).elim

theorem residualApplication (r : Residual R27Tails67.tails67) (tv : TVSpec)
    (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Adjoint69Marks.application ((equivalent _).mp r) tv h l


/-- Select exactly one meeting, then open the fixed-order and cost guards. -/
theorem maps (work : Work R27Tails67.tails67) : Maps R27Tails67.tails67 := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,go⟩ := work cap f hf ns ng np nb nm cl gi cmp sm neg low
  refine ⟨m,fun order sec ord => ?_⟩
  obtain ⟨small,large⟩ := go order sec ord
  have reg := domainRegular f _ ns
  refine ⟨fun comp cost => ?_,fun pair rigid =>
    present z t m reg order (large pair rigid)⟩
  rcases small comp cost with h|h
  · exact .inl (one z t P _ reg cmp h)
  rcases two h with a|b
  · exact .inl a
  exact .inr (.inl b)

theorem supply (w : Work R27Tails67.tails67) : R27Growth68.Inputs R27Tails67.tails67 :=
  R27Adjoint69.reduce R27Tails67.tails67 (R27Adjoint69Marks.lower R27Tails67.tails67 (maps w))

theorem application (w : Work R27Tails67.tails67) (tv : TVSpec)
    (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Growth68.application (supply w) tv h l

end R27Maps70
end
