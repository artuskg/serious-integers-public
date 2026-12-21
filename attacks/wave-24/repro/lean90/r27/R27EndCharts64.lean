import R27Charts64Gluing
import R27Successor63

/- clean/R27Charts64History.lean -/

/-! Integral frame construction. No level is selected in this file. -/
noncomputable section
namespace EndCharts64
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 Blowup60
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra IntegralPlane.op IntegralPlane.integral
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

namespace IntegerPlane
open HomogeneousLocalization
/- The degree-one change is computed in the homogeneous local ring over ℤ,
using the localization identity of Origin62.Twist, here before base change. -/
abbrev S := plane ℤ
local instance myprime (x : S) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
abbrev A (x : S) := Localization.AtPrime x.asHomogeneousIdeal.toIdeal
abbrev poly (x : S) := algebraMap (Tri ℤ) (A x)

def inc (x : S) : O x →+* A x where
  toFun a := HomogeneousLocalization.val (Proj.stalkIso' (gr ℤ) x a)
  map_one' := by erw [map_one,val_one]
  map_zero' := by erw [map_zero,val_zero]
  map_mul' := by intro a b; erw [map_mul,val_mul]
  map_add' := by intro a b; erw [map_add,val_add]

theorem inj (x : S) : Function.Injective (inc x) :=
  (HomogeneousLocalization.val_injective _).comp (Proj.stalkIso' (gr ℤ) x).injective

def value (U : S.Opens) (x : S) (h : x ∈ U) : Γ(S,U) →+* A x :=
  (inc x).comp (S.presheaf.germ U x h).hom

abbrev chart (F : Origin62.Frame ℤ) := Proj.basicOpen (gr ℤ) F.H

theorem unit (F : Origin62.Frame ℤ) (x : S) (h : x ∈ (chart F)) : IsUnit (poly x F.H) :=
  IsLocalization.map_units _ (⟨F.H, (Proj.mem_basicOpen _ _ _).mp h⟩ :
    x.asHomogeneousIdeal.toIdeal.primeCompl)

def ratio (F : Origin62.Frame ℤ) {n : ℕ} {p : Tri ℤ} (hp : p.IsHomogeneous n) : Γ(S,(chart F)) :=
  (Proj.awayToSection (gr ℤ) F.H).hom (F.frac hp)

theorem ratio_val (F : Origin62.Frame ℤ) {n : ℕ} {p : Tri ℤ} (hp : p.IsHomogeneous n)
    (x : S) (hx : x ∈ (chart F)) : value (chart F) x hx (ratio F hp) * poly x F.H ^ n = poly x p := by
  let le : Submonoid.powers F.H ≤ Submonoid.comap (RingHom.id (Tri ℤ)) x.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr ((Proj.mem_basicOpen _ _ _).mp hx)
  let ρ : Localization.Away F.H →+* A x :=
    IsLocalization.map _ (RingHom.id (Tri ℤ)) le
  have e : value (chart F) x hx (ratio F hp) = ρ (F.incl (F.frac hp)) := by
    change HomogeneousLocalization.val (Proj.stalkIso' (gr ℤ) x _) = _
    erw [Proj.stalkIso'_germ]
    exact AlgebraicGeometry.ProjectiveSpectrum.Proj.awayToSection_apply _ _ (F.frac hp) ⟨x,hx⟩
  rw [e]
  have h := congrArg ρ (F.clearFrac hp)
  have a (r : Tri ℤ) : ρ (algebraMap (Tri ℤ) _ r) = poly x r := IsLocalization.map_eq le _
  rw [map_mul,map_pow,a,a] at h
  exact h

abbrev F (i : Fin 3) := std (R := ℤ) i
abbrev U (i : Fin 3) := chart (F i)
theorem cover (x : S) : ∃ i, x ∈ U i := by
  obtain ⟨i,y,rfl⟩ := (coordCover ℤ).exists_eq x
  refine ⟨i,?_⟩
  rw [show U i = (F i).embed.opensRange from (F i).range.symm]
  exact Scheme.Hom.mem_opensRange.mpr ⟨y,rfl⟩

theorem ratios (i j : Fin 3) : ∃ u : Γ(S,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
    poly x (F i).H = inc x (atO _ x h u) * poly x (F j).H := by
  refine ⟨res inf_le_right (ratio (F j) (F i).lin),fun x hx => ?_⟩
  rw [at_res]
  have q := ratio_val (F j) (F i).lin x hx.2
  rw [pow_one] at q
  exact q.symm

def seed := Net.normalize U 2 cover inc inj (fun i x => poly x (F i).H)
  (fun i => unit (F i)) ratios

def twist (n : ℕ) : Net S := (seed.val.pow n).prod (seed.val.dual.pow 2)

theorem full (n : ℕ) : model.u.opensRange ≤ (twist n).U (twist n).o := by
  have h : model.u.opensRange ≤ seed.val.U seed.val.o := by
    obtain ⟨e,he,hu,_⟩ := seed.property
    rw [he,hu]
    change (unlocal.hom ≫ (std (R := ℤ) 2).embed).opensRange ≤ U 2
    rw [Scheme.Hom.opensRange_comp_of_isIso,Origin62.Frame.range]
  exact le_inf h h
end IntegerPlane

variable {S : Scheme.{0}}
section Exceptional
open R27Terminal63.DivLine
variable [AlgebraicGeometry.IsIntegral S] (I : S.IdealSheafData)

theorem affineFrame (V : S.affineOpens) (h : Global.frame I V) :
    ∃ F : DivLine.Frame I, F.U = V.val := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨⟨V,r,he,fun x hx => ?_⟩,rfl⟩
  have : Nonempty V.val := ⟨⟨x,hx⟩⟩
  exact (map_ne_zero_iff _ (germ_injective_of_isIntegral _ x hx)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hr)

theorem covered (eff : IsEffectiveCartier I) (x : S) : ∃ F : DivLine.Frame I, x ∈ F.U := by
  obtain ⟨V,hx,h⟩ := eff x
  obtain ⟨F,he⟩ := affineFrame I V h
  exact ⟨F,he.symm ▸ hx⟩

variable [IsAffineHom (pullback.diagonal (terminal.from S))]

def excPlus (eff : IsEffectiveCartier I) (o : DivLine.Frame I) :=
  Net.normalize (fun i : DivLine.Frame I => i.U) o (covered I eff)
    DivLine.inc DivLine.inj (DivLine.factor I) (DivLine.unit I) (DivLine.ratio I)

/-- Check the sign on *every* overlap. The transition of O(E) times the
local equation on i equals the equation on j. Neither equation is inverted
in the structure ring, even at points over bad primes. -/
theorem exceptionalChange (eff : IsEffectiveCartier I) (o : DivLine.Frame I) :
    let D := (excPlus I eff o).val
    ∃ e : DivLine.Frame I ≃ D.I, D.o = e o ∧ (∀ i, D.U (e i) = i.U) ∧
      ∀ i j x (hi : x ∈ i.U) (hj : x ∈ j.U) (h : x ∈ D.U (e i) ⊓ D.U (e j)),
        atO _ x h (D.tr (e i) (e j)) * atO i.U x hi i.r = atO j.U x hj j.r := by
  let D := (excPlus I eff o).val
  obtain ⟨e,ho,hu,hf⟩ := (excPlus I eff o).property
  refine ⟨e,ho,hu,fun i j x hi hj h => DivLine.inj x ?_⟩
  have w := hf i x hi
  rw [D.tr_spec _ _ x h,map_mul,mul_assoc,hf j x hj] at w
  apply (DivLine.unit I j x hj).mul_left_inj.mp
  rw [map_mul,mul_right_comm,w]
  exact (mul_comm _ _).trans ((DivLine.cancel I i x hi).trans (DivLine.cancel I j x hj).symm)

end Exceptional

variable {f : BinaryPolynomial} {x y : State f} {a : Centre x} (m : Modification a y)
abbrev exceptional := (vanishing {x.G.j a.pt}).comap m.p

theorem sameExceptional :
    (exceptional m).comap y.G.j = (vanishing {a.pt}).comap m.g := by
  rw [exceptional,← Scheme.IdealSheafData.comap_comp,m.fibre.w,
    Scheme.IdealSheafData.comap_comp,Fibre.closurePoint _ _ (x.closed a.pt a.mem)]

theorem orderedUnit (z : y.G.X) (e : O z) (reg : e ∈ (O z)⁰)
    (he : idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e})
    (b : stalk x.L (m.g z) ≃ₗ[O (m.g z)] O (m.g z)) (c : stalk y.L z ≃ₗ[O z] O z) :
    ∃ u : O z, IsUnit u ∧ ∀ i, Division.values m.g z b i =
      e^a.k * (u * c (germ y.L (y.s i) z trivial)) := by
  rw [sameExceptional] at he
  obtain ⟨t,b₀,c₀,ht,h⟩ := m.dividePair z
  obtain ⟨u,hu,eu⟩ := Division.generators reg (he.symm.trans ht)
  obtain ⟨v,hv,ev⟩ := Division.frames b₀ b
  obtain ⟨w,hw,ew⟩ := Division.frames c c₀
  refine ⟨(m.g.stalkMap z).hom v * u^a.k * w,((hv.map _).mul (hu.pow _)).mul hw,fun i => ?_⟩
  unfold Division.values
  rw [ev,map_mul,h i,ew,eu,mul_pow]
  ring

theorem planeRange : y.G.u.opensRange ≤ m.p ⁻¹ᵁ x.G.u.opensRange := by
  obtain ⟨v,hv,h⟩ := m.whole
  have aux {n k : ℕ} (e : n = k) (u : sp (OpenPlane n) ⟶ y.G.Y)
      (w : sp (OpenPlane k) ⟶ y.G.Y) (a' : HEq u w) :
      Set.range u = Set.range w := by
    subst k
    cases eq_of_heq a'
    rfl
  intro z hz
  have mem : z ∈ Set.range v :=
    aux (y.full.trans x.full.symm) _ _ hv ▸ (Scheme.Hom.mem_opensRange.mp hz)
  obtain ⟨q,rfl⟩ := mem
  exact Scheme.Hom.mem_opensRange.mpr ⟨q,(congrArg (fun g : sp (OpenPlane x.G.B) ⟶ x.G.Y =>
    g q) h).symm⟩

theorem away : (exceptional m).comap y.G.u = ⊤ := by
  have eq : (vanishing {x.G.j a.pt}).comap x.G.u = ⊤ :=
    closureAway _ _ (x.infinity a.pt a.mem)
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap,exceptional,Scheme.IdealSheafData.support_comap]
  apply bot_unique
  intro z hz
  have mem := planeRange m (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩)
  obtain ⟨q,hq⟩ := Scheme.Hom.mem_opensRange.mp (show m.p (y.G.u z) ∈ x.G.u.opensRange from mem)
  have bad : q ∈ ((vanishing {x.G.j a.pt}).comap x.G.u).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change x.G.u q ∈ ((vanishing {x.G.j a.pt}).support : Set x.G.Y)
    rw [hq]
    exact hz
  rw [(Scheme.IdealSheafData.support_eq_bot_iff _).mpr eq] at bad
  exact bad.elim

attribute [local instance] State.total IntegralPlane.project

def Represents (E : Net y.G.Y) : Prop :=
  ∃ e : DivLine.Frame (exceptional m) ≃ E.I, (∀ i, E.U (e i) = i.U) ∧
    ∀ (i j : DivLine.Frame (exceptional m)) x (hi : x ∈ i.U) (hj : x ∈ j.U)
      (h : x ∈ E.U (e i) ⊓ E.U (e j)),
      atO _ x h (E.tr (e i) (e j)) * atO i.U x hi i.r = atO j.U x hj j.r

theorem plusExists : ∃ E : Net y.G.Y, Represents m E ∧ y.G.u.opensRange ≤ E.U E.o := by
  let I := exceptional m
  let U := (⟨⊤,isAffineOpen_top _⟩ : (sp (OpenPlane y.G.B)).affineOpens)
  have hf : Global.frame I (Global.image y.G.u U) := by
    rw [← Global.imageFrame,show I.comap y.G.u = ⊤ from away m]
    exact ⟨1,one_mem _,Ideal.span_singleton_one.symm⟩
  obtain ⟨o,ho⟩ := affineFrame I _ hf
  have sep : IsSeparated (y.G.p ≫ terminal.from _) := inferInstance
  rw [show y.G.p ≫ terminal.from _ = terminal.from y.G.Y from Subsingleton.elim _ _] at sep
  obtain ⟨e,he,hu,hr⟩ := exceptionalChange I m.blow.cartier o
  refine ⟨(excPlus I m.blow.cartier o).val,⟨e,hu,hr⟩,?_⟩
  rw [he,hu,ho]
  change y.G.u.opensRange ≤ y.G.u ''ᵁ ⊤
  rw [Scheme.Hom.image_top_eq_opensRange]

/-- b counts precisely the factors in an adapted equation at the centre. -/
def Incident (c : Centre x) (b : ℕ) : Prop :=
  ∃ u v : O c.pt, IsLocalRing.maximalIdeal (O c.pt) = Ideal.span {u,v} ∧
    let J := idealAt (vanishing (infinitySet x)) c.pt
    (b = 1 ∧ (J = Ideal.span {u} ∨ J = Ideal.span {v})) ∨ (b = 2 ∧ J = Ideal.span {u*v})

theorem incident (c : Centre x) : ∃ b, Incident c b := by
  obtain ⟨u,v,gen,h⟩ := Successor63.adapted c
  rcases h with hu|hv|huv
  · exact ⟨1,u,v,gen,.inl ⟨rfl,.inl hu⟩⟩
  · exact ⟨1,u,v,gen,.inl ⟨rfl,.inr hv⟩⟩
  exact ⟨2,u,v,gen,.inr ⟨rfl,huv⟩⟩

theorem exponent {c : Centre x} {b : ℕ} (h : Incident c b) :
    -((b+c.k-2 : ℕ) : ℤ) = 2 - (b : ℤ) - (c.k : ℤ) := by
  obtain ⟨_,_,_,t⟩ := h
  have pos := c.pos
  rcases t with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

def advance (D : Net x.G.Y) (E : Net y.G.Y) (b : ℕ) : Net y.G.Y :=
  (D.back m.p).prod (E.dual.pow (b + a.k - 2))

/-- Provenance by actual steps. The exceptional net ranges over equations
of the integral closure ideal, including all its frame overlaps. -/
inductive Built (hn : 0 < f.totalDegree) : (z : State f) → Net z.G.Y → Prop where
  | start : Built hn (projective61 f hn).1 (IntegerPlane.twist f.totalDegree)
  | next {x y : State f} {a : Centre x} (m : Modification a y) (pres : Nonempty (Presentation a m))
      {D : Net x.G.Y} {E : Net y.G.Y} {b : ℕ} (prior : Built hn x D) (hb : Incident a b)
      (he : Represents m E) (plane : y.G.u.opensRange ≤ E.U E.o) :
      Built hn y (advance m D E b)

theorem build (hn : 0 < f.totalDegree) (path : Successor.valid f hn y) :
    ∃ D : Net y.G.Y, Built hn y D ∧ y.G.u.opensRange ≤ D.U D.o := by
  unfold Successor.valid at path
  induction path with
  | refl => exact ⟨_,.start,IntegerPlane.full f.totalDegree⟩
  | tail _ last ih =>
    obtain ⟨_,_,c,m,pres,_⟩ := last
    obtain ⟨D,hD,full⟩ := ih
    obtain ⟨b,hb⟩ := incident c
    obtain ⟨E,hE,inside⟩ := plusExists m
    exact ⟨_,.next m pres hD hb hE inside,le_inf
      (fun _ h => full (planeRange m h)) inside⟩

theorem integralModel (hn : 0 < f.totalDegree) (path : Successor.valid f hn y) :
    ∃ D : Net y.G.Y, Built hn y D ∧ IsLine D.L ∧ y.G.u.opensRange ≤ D.U D.o ∧
      (∃ s : Γ(D.L,y.G.u.opensRange), ∀ z hz, Generates D.L s z hz) ∧
      ∀ i j, IsUnit (D.tr i j) := by
  obtain ⟨D,b,h⟩ := build hn path
  exact ⟨D,b,D.line,h,⟨D.basis D.o h,D.generates D.o h⟩,D.tr_unit⟩
end EndCharts64
end

/- clean/R27Charts64Readings.lean -/

/-! Rational readings of the same integral frame system. The plane frame
is fixed before choosing a power or a local or global section. -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components Blowup60
open TopologicalSpace
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper IntegralPlane.op Seat58.Base.openPlane
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {f : BinaryPolynomial} (y : State f)

abbrev ξ := genericPoint y.G.X
abbrev planeU := (patch y.G.base.ι).val
theorem plane_ne : Nonempty (planeU y) :=
  ⟨⟨_,(⊥ : PrimeSpectrum BinaryPolynomial),trivial,rfl⟩⟩

theorem inside {U : y.G.X.Opens} (h : Nonempty U) : ξ y ∈ U := by
  obtain ⟨⟨x,hx⟩⟩ := h
  exact (genericPoint_specializes x).mem_open U.isOpen hx

theorem onPlane (D : Net y.G.Y) (h : y.G.u.opensRange ≤ D.U D.o) :
    planeU y ≤ (D.back y.G.j).U (D.back y.G.j).o := by
  rintro _ ⟨z,_,rfl⟩
  apply h
  exact Scheme.Hom.mem_opensRange.mpr ⟨spMap (genericPlane y.G.pos) z,(congrArg
    (fun g : sp BinaryPolynomial ⟶ y.G.Y => g z) y.G.base.square)⟩

abbrev rho := (fieldMap y).symm
def readRing (V : y.G.X.Opens) (h : Nonempty V) : Γ(y.G.X,V) →+* Kxy :=
  (rho y).toRingHom.comp (atO V (ξ y) (inside y h))

theorem readRing_inj (V : y.G.X.Opens) (h : Nonempty V) :
    Function.Injective (readRing y V h) :=
  (rho y).injective.comp (germ_injective_of_isIntegral _ _ _)

theorem planeRead (P : BinaryPolynomial) :
    readRing y (planeU y) (plane_ne y) (onPatch y.G.base.ι P) = inc P := by
  let j : sp BinaryPolynomial ⟶ y.G.X := y.G.base.ι
  have hj : IsOpenImmersion j := y.G.base.openPlane
  let U := j ''ᵁ ⊤
  have ne : Nonempty U := plane_ne y
  have := functionField_isFractionRing_of_isAffineOpen y.G.X U
    ((isAffineOpen_top _).image_of_isOpenImmersion j)
  let e : BinaryPolynomial ≃+* Γ(y.G.X,U) := onPatch j
  apply (RingEquiv.symm_apply_eq (fieldMap y)).mpr
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := Kxy) (L := y.G.X.functionField) e P).symm

variable (C : Net y.G.X) (hc : planeU y ≤ C.U C.o)

abbrev wt (i : C.I) : Kxy := rho y (C.f i (ξ y))
def b (i : C.I) := wt y C C.o / wt y C i

theorem weight_ne (i : C.I) (h : ξ y ∈ C.U i) : wt y C i ≠ 0 :=
  ((C.unit i (ξ y) h).map (rho y)).ne_zero

include hc in
theorem base_ne : wt y C C.o ≠ 0 := weight_ne y C _ (hc (inside y (plane_ne y)))

include hc in
theorem b_ne (i : C.I) (h : ξ y ∈ C.U i) : b y C i ≠ 0 :=
  div_ne_zero (base_ne y C hc) (weight_ne y C _ h)

theorem ratioRead (i j : C.I) {V : y.G.X.Opens} (h : Nonempty V)
    (p : V ≤ C.U i ⊓ C.U j) :
    wt y C i = readRing y V h (res p (C.tr i j)) * wt y C j := by
  change rho y (C.f i (ξ y)) = rho y (atO _ _ (inside y h) _) * _
  rw [at_res,C.tr_spec i j _ (p (inside y h)),map_mul]

def coeff (j : ℕ) {V : y.G.X.Opens} (h : Nonempty V) (s : (C.pow j).M V) : Kxy :=
  rho y (s.val ⟨ξ y,inside y h⟩) / wt y C C.o ^ j

theorem coeff_times (j : ℕ) (i : C.I) {V : y.G.X.Opens} (h : Nonempty V)
    (p : V ≤ C.U i) (a : Γ(y.G.X,V)) :
    coeff y C j h ((C.pow j).times i p a) =
      readRing y V h a * wt y C i ^ j / wt y C C.o ^ j := by
  change rho y (atO _ _ _ a * C.f i (ξ y) ^ j) / _ = _
  rw [map_mul,map_pow]
  rfl

include hc in
theorem faithful (j : ℕ) (i : C.I) {V : y.G.X.Opens} (h : Nonempty V)
    (p : V ≤ C.U i) : Function.Injective (coeff y C j h) := by
  intro s t eq
  obtain ⟨a,rfl⟩ := ((C.pow j).bij i p).surjective s
  obtain ⟨b,rfl⟩ := ((C.pow j).bij i p).surjective t
  rw [coeff_times,coeff_times] at eq
  exact congrArg _ (readRing_inj y V h (mul_right_cancel₀
    (pow_ne_zero j (weight_ne y C i (p (inside y h))))
    ((div_left_inj' (pow_ne_zero j (base_ne y C hc))).mp eq)))

include hc in
theorem localImage (j : ℕ) (i : C.I) {V : y.G.X.Opens} (h : Nonempty V)
    (p : V ≤ C.U i) (z : Kxy) :
    z ∈ Set.range (coeff y C j h) ↔ z * b y C i ^ j ∈ (readRing y V h).range := by
  have ho := pow_ne_zero j (base_ne y C hc)
  have hi := pow_ne_zero j (weight_ne y C i (p (inside y h)))
  have eq (a : Γ(y.G.X,V)) : coeff y C j h ((C.pow j).times i p a) = z ↔
      readRing y V h a = z * b y C i ^ j := by
    rw [coeff_times,b,div_pow,← mul_div_assoc,div_eq_iff ho,eq_div_iff hi]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨a,rfl⟩ := ((C.pow j).bij i p).surjective s
    exact ⟨a,(eq a).mp hs⟩
  rintro ⟨a,ha⟩
  exact ⟨_,(eq a).mpr ha⟩

include hc in
theorem overlap (j : ℕ) {J : Type} (V : J → y.G.X.Opens) (h : ∀ k, Nonempty (V k))
    (p : ∀ k, ∃ i, V k ≤ C.U i) (s : ∀ k, (C.pow j).M (V k))
    (eq : ∀ k l, coeff y C j (h k) (s k) = coeff y C j (h l) (s l)) :
    TopCat.Presheaf.IsCompatible (C.pow j).L.presheaf V s := by
  intro k l
  obtain ⟨i,hi⟩ := p k
  let a : V k ⊓ V l ≤ V k := inf_le_left
  let w : Nonempty ↥(V k ⊓ V l) := ⟨⟨ξ y,inside y (h k),inside y (h l)⟩⟩
  exact faithful y C hc j i w (a.trans hi) (eq k l : coeff y C j w
    (Net.restrict a (s k)) = coeff y C j w (Net.restrict inf_le_right (s l)))

def indexAt (x : y.G.X) := (C.cover x).choose
theorem index_mem (x : y.G.X) : x ∈ C.U (indexAt y C x) := (C.cover x).choose_spec

def readings (t : Trace y) : (boundary y t).I → Kxy :=
  fun i => b y C (indexAt y C (eta y i))

include hc in
theorem all_ne (t : Trace y) (i : (boundary y t).I) : readings y C t i ≠ 0 :=
  b_ne y C hc _ (inside y ⟨⟨_,index_mem y C (eta y i)⟩⟩)

/-- The global reading is restriction to the actual plane in the anchor frame. -/
def coord (j : ℕ) : (C.pow j).M (planeU y) ≃ₗ[Γ(y.G.X,planeU y)] Γ(y.G.X,planeU y) :=
  (LinearEquiv.ofBijective _ ((C.pow j).bij C.o hc)).symm

def read (j : ℕ) : letI := globals y.G.π (C.pow j).L
    Γ((C.pow j).L,⊤) →ₗ[ℚ] BinaryPolynomial := by
  letI := globals y.G.π (C.pow j).L
  let d : Γ(y.G.X,planeU y) ≃+* BinaryPolynomial := (onPatch y.G.base.ι).symm
  let cut : Γ((C.pow j).L,⊤) →+ (C.pow j).M (planeU y) :=
    ((C.pow j).L.presheaf.map (homOfLE (le_top : planeU y ≤ ⊤)).op).hom
  exact (d.toAddMonoidHom.comp ((coord y C hc j).toAddMonoidHom.comp cut)).toRatLinearMap

theorem restriction (j : ℕ) (s : Γ((C.pow j).L,⊤)) {V : y.G.X.Opens} (h : Nonempty V) :
    coeff y C j h (Seat59.cut (C.pow j).L V s) = inc (read y C hc j s) := by
  let t : (C.pow j).M (planeU y) := Seat59.cut (C.pow j).L (planeU y) s
  change coeff y C j (plane_ne y) t = inc ((onPatch y.G.base.ι).symm (coord y C hc j t))
  obtain ⟨a,ha⟩ := ((C.pow j).bij C.o hc).surjective t
  rw [← ha]
  have e : coord y C hc j ((C.pow j).times C.o hc a) = a :=
    (coord y C hc j).apply_symm_apply a
  erw [coeff_times y C j C.o (plane_ne y) hc a,mul_div_cancel_right₀ _ (pow_ne_zero _ (base_ne y C hc)),e,
    ← planeRead y, RingEquiv.apply_symm_apply]

/-- Data specific to the divisorial tests, with the subring and frame fixed.
The sheaf computations below do not use an assumed global image statement. -/
structure Tests (t : Trace y) where
  J : Type
  V : J → y.G.X.Opens
  ne : ∀ k, Nonempty (V k)
  chart : J → C.I
  sub : ∀ k, V k ≤ C.U (chart k)
  cover : iSup V = ⊤
  T : J → AffineTest (boundary y t) (readings y C t)
  all : ∀ i, ∃ k, i ∈ (T k).branch
  ringEq : ∀ k, (T k).A = (readRing y (V k) (ne k)).range
  frameEq : ∀ k, (T k).frame = b y C (chart k)

variable {L : y.G.X.Modules}
abbrev Powers (L : y.G.X.Modules) := ∀ j, tensorPow L j ≅ (C.pow j).L

def readLog (e : Powers y C L) (j : ℕ) : letI := globals y.G.π (tensorPow L j)
    Γ(tensorPow L j,⊤) →ₗ[ℚ] BinaryPolynomial := by
  letI := globals y.G.π (tensorPow L j)
  letI := globals y.G.π (C.pow j).L
  let a : Γ(tensorPow L j,⊤) →ₗ[ℚ] Γ((C.pow j).L,⊤) :=
    ((e j).hom.app ⊤).hom.toRatLinearMap
  exact (read y C hc j).comp a

theorem iso_res {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    {V W : X.Opens} (p : V ≤ W) (s : Γ(M,W)) :
    e.hom.app V (M.presheaf.map (homOfLE p).op s) =
      N.presheaf.map (homOfLE p).op (e.hom.app W s) :=
  ConcreteCategory.congr_hom (e.hom.val.naturality (homOfLE p).op) s

theorem iso_bij {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (V : X.Opens) :
    Function.Bijective (e.hom.app V) :=
  ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation _ (Opposite.op V)).mapIso e).hom

def chartSystem (t : Trace y) (A : Tests y C t) (e : Powers y C L) :
    ChartSystem y.G.π L (boundary y t) (readings y C t) where
  C := A.J
  T := A.T
  all := A.all
  U := A.V
  cover := A.cover
  read := readLog y C hc e
  coeff j k s := coeff y C j (A.ne k) ((e j).hom.app (A.V k) s)
  faithful j k := (faithful y C hc j _ (A.ne k) (A.sub k)).comp (iso_bij (e j) _).injective
  localImage j k z := by
    rw [A.ringEq,A.frameEq,← localImage y C hc j _ (A.ne k) (A.sub k)]
    constructor
    · rintro ⟨s,rfl⟩; exact ⟨_,rfl⟩
    rintro ⟨s,rfl⟩
    obtain ⟨t,ht⟩ := (iso_bij (e j) (A.V k)).surjective s
    exact ⟨t,congrArg (coeff y C j (A.ne k)) ht⟩
  restriction j s k := by
    unfold Seat59.cut
    rw [iso_res]
    exact restriction y C hc j ((e j).hom.app ⊤ s) (A.ne k)
  overlap j s hs := by
    have h := overlap y C hc j A.V A.ne (fun k => ⟨_,A.sub k⟩)
      (fun k => (e j).hom.app _ (s k)) hs
    intro k l
    apply (iso_bij (e j) (A.V k ⊓ A.V l)).injective
    exact (iso_res (e j) (inf_le_left : A.V k ⊓ A.V l ≤ A.V k) (s k)).trans
      ((h k l).trans (iso_res (e j) inf_le_right (s l)).symm)

end EndCharts64
end

/- clean/R27Charts64Tests.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components Blowup60
open TopologicalSpace
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {f : BinaryPolynomial} (y : State f) (t : Trace y)
def atField (x : y.G.X) : O x →+* Kxy :=
  (rho y).toRingHom.comp (algebraMap (O x) y.G.X.functionField)

theorem atField_inj (x : y.G.X) : Function.Injective (atField y x) :=
  (rho y).injective.comp (IsFractionRing.injective _ _)

theorem atRead (x : y.G.X) (V : y.G.X.Opens) (hx : x ∈ V) (s : Γ(y.G.X,V)) :
    atField y x (atO V x hx s) = readRing y V ⟨⟨x,hx⟩⟩ s := by
  apply congrArg (rho y)
  exact y.G.X.presheaf.germ_stalkSpecializes_apply hx (genericPoint_specializes x) s

def Aligned : Prop :=
  ∀ i : Branch y, ((boundary y t).v i).R = (atField y (eta y i)).range ∧
    ∃ z : Kxy, z ≠ 0 ∧ ((boundary y t).v i).v z = 1

section Algebra
variable {R : Type} [CommRing R] [IsLocalRing R] (p : Place) (e : R →+* Kxy)
    (inj : Function.Injective e) (he : p.R = e.range)

omit [IsLocalRing R] in
include inj he in
theorem posIff (r : R) (nr : e r ≠ 0) : 0 < p.v (e r) ↔ ¬ IsUnit r := by
  have h : 1 / e r ∈ p.R ↔ IsUnit r := by
    rw [he]
    constructor
    · rintro ⟨b,hb⟩
      exact isUnit_iff_exists_inv.mpr ⟨b,inj (by rw [map_mul,hb,map_one,one_div,mul_inv_cancel₀ nr])⟩
    rintro ⟨u,rfl⟩
    exact ⟨↑u⁻¹,(eq_div_iff nr).mpr (by rw [← map_mul,Units.inv_mul,map_one])⟩
  rw [p.quotient one_ne_zero nr,p.one] at h
  exact (not_le.symm.trans (not_congr h))

include inj he in
theorem orderOne (sur : ∃ z : Kxy, z ≠ 0 ∧ p.v z = 1)
    (r : R) (nr : e r ≠ 0) (eq : IsLocalRing.maximalIdeal R = Ideal.span {r}) :
    p.v (e r) = 1 := by
  have pos := (posIff p e inj he r nr).mpr (show r ∈ IsLocalRing.maximalIdeal R by
    rw [eq]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨z,nz,hz⟩ := sur
  have mem : z ∈ p.R := (p.regular z).mpr (.inr (by omega))
  rw [he] at mem
  obtain ⟨w,rfl⟩ := mem
  have hw : w ∈ IsLocalRing.maximalIdeal R := (posIff p e inj he _ nz).mp (by omega)
  rw [eq] at hw
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hw
  rw [map_mul] at nz hz
  have hd : e d ∈ p.R := by rw [he]; exact ⟨_,rfl⟩
  have nd := right_ne_zero_of_mul nz
  have nn := ((p.regular _).mp hd).resolve_left nd
  rw [p.product nr nd] at hz
  omega
end Algebra

variable (C : Net y.G.X) (hc : planeU y ≤ C.U C.o)
structure Patch where
  F : DivLine.Frame (vanishing (infinitySet y))
  ne : Nonempty F.U
  i : C.I
  sub : F.U ≤ C.U i

variable (V : Patch y C)

theorem patchCover (x : y.G.X) : ∃ V : Patch y C, x ∈ V.F.U := by
  have := LocallyOfFiniteType.isLocallyNoetherian y.G.π
  obtain ⟨i,hx⟩ := C.cover x
  obtain ⟨U,hm,h⟩ := DivLine.cartier (vanishing (infinitySet y)) y.snc x
  obtain ⟨W,hw,hxw,le⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.val ⊓ C.U i from ⟨hm,hx⟩)
  let A : y.G.X.affineOpens := ⟨W,hw⟩
  obtain ⟨F,he⟩ := affineFrame _ A (Global.shrink (show A ≤ U from le.trans inf_le_left) h)
  have hF : x ∈ F.U := he.symm ▸ hxw
  exact ⟨⟨F,⟨⟨x,hF⟩⟩,i,he.symm ▸ le.trans inf_le_right⟩,hF⟩

abbrev ringMap := readRing y V.F.U V.ne
abbrev h := ringMap y C V V.F.r
theorem hnz : h y C V ≠ 0 := by
  apply (map_ne_zero_iff _ (readRing_inj y _ V.ne)).mpr
  exact fun he => V.F.nz _ (inside y V.ne) (by rw [he,map_zero])

theorem basicIn : y.G.X.basicOpen V.F.r ≤ planeU y := by
  intro x hx
  by_contra out
  have hmem : x ∈ infinitySet y := by
    intro hx'
    obtain ⟨z,rfl⟩ := hx'
    exact out ⟨z,trivial,rfl⟩
  let I := vanishing (infinitySet y)
  have hit : x ∈ I.support := by
    change x ∈ ((vanishing (infinitySet y)).support : Set y.G.X)
    rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,Closeds.coe_closure,
      (closedInfinity y).closure_eq]
    exact hmem
  have hm := (Scheme.IdealSheafData.mem_support_iff.mp hit) V.F.V
  have z : V.F.r ∈ I.ideal V.F.V := V.F.eqn.ge (Ideal.subset_span (Set.mem_singleton _))
  exact (y.G.X.mem_zeroLocus_iff _ _).mp hm _ z hx

theorem clear {W : y.G.X.Opens} (le : y.G.X.basicOpen V.F.r ≤ W) (s : Γ(y.G.X,W))
    (hs : Nonempty W) : ∃ n : ℕ, readRing y W hs s * h y C V ^ n ∈ (ringMap y C V).range := by
  let B := y.G.X.basicOpen V.F.r
  let i : B ≤ V.F.U := y.G.X.basicOpen_le _
  let alg : Algebra Γ(y.G.X,V.F.U) Γ(y.G.X,B) := (res i).toAlgebra
  have loc : IsLocalization.Away V.F.r Γ(y.G.X,B) := V.F.V.property.isLocalization_basicOpen V.F.r
  obtain ⟨n,a,eq⟩ := IsLocalization.Away.surj V.F.r (res le s)
  change res le s * res i V.F.r ^ n = res i a at eq
  have gen : ξ y ∈ B := (y.G.X.mem_basicOpen V.F.r _ (inside y V.ne)).mpr
    (isUnit_iff_ne_zero.mpr (V.F.nz _ _))
  refine ⟨n,a,?_⟩
  have E := congrArg (readRing y B ⟨⟨_,gen⟩⟩) eq
  rw [map_mul,map_pow] at E
  have rr {U : y.G.X.Opens} (p : B ≤ U) (z : Γ(y.G.X,U)) :
      readRing y B ⟨⟨_,gen⟩⟩ (res p z) = readRing y U ⟨⟨_,p gen⟩⟩ z :=
    congrArg (rho y) (at_res p _ gen z)
  rw [rr,rr,rr] at E
  exact E.symm

theorem radical (s : Γ(y.G.X,V.F.U)) (test : ∀ i (hi : eta y i ∈ V.F.U),
    ¬ IsUnit (atO V.F.U (eta y i) hi s)) : V.F.r ∣ s := by
  rw [← Ideal.mem_span_singleton,← V.F.eqn]
  have vid : (vanishing (infinitySet y)).ideal V.F.V =
      PrimeSpectrum.vanishingIdeal (V.F.V.property.fromSpec ⁻¹' infinitySet y) := by
    refine (Scheme.IdealSheafData.vanishingIdeal_ideal (Closeds.closure (infinitySet y)) V.F.V).trans ?_
    rw [Closeds.coe_closure,(closedInfinity y).closure_eq]
  apply (show s ∈ PrimeSpectrum.vanishingIdeal (V.F.V.property.fromSpec ⁻¹' infinitySet y) →
      s ∈ (vanishing (infinitySet y)).ideal V.F.V from fun hs => (congrArg (fun I => s ∈ I) vid).mpr hs)
  apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
  intro q hq
  have hx : V.F.V.property.fromSpec q ∈ infinitySet y := hq
  rw [branchCover] at hx
  obtain ⟨i,hi⟩ := hx
  have hxV : V.F.V.property.fromSpec q ∈ V.F.U := by
    change V.F.V.property.fromSpec q ∈ (V.F.V.val : Set y.G.X)
    rw [← V.F.V.property.range_fromSpec]
    exact ⟨_,rfl⟩
  have sp : eta y i ⤳ V.F.V.property.fromSpec q := by
    rw [specializes_iff_mem_closure,(generic y i).def]
    exact hi
  by_contra out
  have hb : V.F.V.property.fromSpec q ∈ y.G.X.basicOpen s := by
    change q ∈ V.F.V.property.fromSpec ⁻¹ᵁ y.G.X.basicOpen s
    rw [V.F.V.property.fromSpec_preimage_basicOpen]
    exact out
  exact test i (sp.mem_open V.F.U.isOpen hxV) ((y.G.X.mem_basicOpen _ _ _).mp
    (sp.mem_open (y.G.X.basicOpen s).isOpen hb))

def test (a : Aligned y t) : AffineTest (boundary y t) (readings y C t) where
  A := (ringMap y C V).range
  h := h y C V
  ne := hnz y C V
  eqn := ⟨_,rfl⟩
  branch := {i | eta y i ∈ V.F.U}
  order i hi := by
    have eq := genericIdeal y i
    rw [idealAt_affine _ _ V.F.V hi,V.F.eqn,Ideal.map_span,Set.image_singleton] at eq
    rw [show h y C V = atField y (eta y i) (atO _ _ hi V.F.r) from (atRead y _ _ hi _).symm]
    exact orderOne _ _ (atField_inj y _) (a i).1 (a i).2 _
      (by rw [atRead]; exact hnz y C V) eq.symm
  includeRing i hi := by
    rintro _ ⟨s,rfl⟩
    rw [(a i).1]
    exact ⟨_,atRead y _ _ hi s⟩
  reduced := by
    rintro _ ⟨s,rfl⟩ pos
    by_cases z : ringMap y C V s = 0
    · rw [z,zero_div]; exact Subring.zero_mem _
    obtain ⟨q,hq⟩ := radical y C V s (fun i hi => by
      apply (posIff _ _ (atField_inj y _) (a i).1 _ (by rw [atRead]; exact z)).mp
      rw [atRead]; exact pos i hi)
    refine ⟨q,?_⟩
    rw [hq,map_mul,mul_div_cancel_left₀ _ (hnz y C V)]
  rat q := by
    let d := (res (le_top : V.F.U ≤ ⊤)).comp
      (y.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom)
    exact ⟨d q,DFunLike.congr_fun (RingHom.ext_rat ((ringMap y C V).comp d)
      (inc.comp MvPolynomial.C)) q⟩
  vars i := by
    rw [← planeRead y]
    exact clear y C V (basicIn y C V) _ _
  frame := b y C V.i
  away := by
    let k : y.G.X.basicOpen V.F.r ≤ C.U C.o ⊓ C.U V.i :=
      le_inf ((basicIn y C V).trans hc) ((y.G.X.basicOpen_le _).trans V.sub)
    have gen : ξ y ∈ y.G.X.basicOpen V.F.r := (y.G.X.mem_basicOpen V.F.r _ (inside y V.ne)).mpr
      (isUnit_iff_ne_zero.mpr (V.F.nz _ _))
    let ne : Nonempty ↥(C.U C.o ⊓ C.U V.i) := ⟨⟨_,k gen⟩⟩
    have eq : b y C V.i = readRing y _ ne (C.tr C.o V.i) := by
      apply (div_eq_iff (weight_ne y C V.i (k gen).2)).mpr
      exact (congrArg (rho y) (C.tr_spec C.o V.i _ (k gen))).trans (map_mul _ _ _)
    rw [eq]; exact clear y C V k _ ne
  change i hi := by
    let j := indexAt y C (eta y i)
    let W := C.U j ⊓ C.U V.i
    have hx : eta y i ∈ W := ⟨index_mem y C _,V.sub hi⟩
    let ne : Nonempty W := ⟨⟨_,hx⟩⟩
    let z := atO W (eta y i) hx (C.tr j V.i)
    have zu : IsUnit z := (C.tr_unit j V.i).map _
    let u := atField y (eta y i) z
    have hu : IsUnit u := zu.map _
    refine ⟨u,?_,?_,hu.ne_zero,?_⟩
    · rw [(a i).1]; exact ⟨_,rfl⟩
    · rw [(a i).1]
      obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp zu
      exact ⟨v,eq_inv_of_mul_eq_one_right (by rw [show u = atField y (eta y i) z from rfl,
        ← map_mul,hv,map_one])⟩
    have eq : wt y C j = u * wt y C V.i := by
      have e : u = readRing y W ne (C.tr j V.i) := atRead y _ _ hx _
      rw [e]
      exact (congrArg (rho y) (C.tr_spec j V.i _ (inside y ne))).trans (map_mul _ _ _)
    change wt y C C.o / wt y C V.i = (wt y C C.o / wt y C j) * u
    rw [eq,div_mul_eq_div_div_swap,div_mul_cancel₀ _ hu.ne_zero]

def tests (a : Aligned y t) : Tests y C t where
  J := Patch y C
  V V := V.F.U
  ne V := V.ne
  chart V := V.i
  sub V := V.sub
  cover := top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (patchCover y C x)
  T V := test y t C hc V a
  all i := patchCover y C (eta y i)
  ringEq _ := rfl
  frameEq _ := rfl
end EndCharts64
end

/- clean/R27Charts64Old.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components Blowup60
open TopologicalSpace MvPolynomial
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper Seat58.Base.openPlane
  MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

/-- A comparison over the actual plane (including the chosen rational coordinates). -/
theorem underPlane {X Y : Scheme.{0}} (j : sp (Bi ℚ) ⟶ X) (k : sp (Bi ℚ) ⟶ Y)
    [IsOpenImmersion j] [IsOpenImmersion k] (g : X ⟶ Y) (hg : j ≫ g = k)
    (q : sp (Bi ℚ)) (hj : j q ∈ (patch j).val) (hk : g (j q) ∈ (patch k).val)
    (P : BinaryPolynomial) :
    (g.stalkMap (j q)).hom (atO _ _ hk (onPatch k P)) = atO _ _ hj (onPatch j P) := by
  subst k
  apply (localEquiv j q).injective
  rw [show localEquiv j q (atO _ _ hj (onPatch j P)) = _ from compat j q hj P]
  have e := compat (j ≫ g) q hk P
  change (Spec.stalkIso (.of (Bi ℚ)) q).hom.hom
    (((j ≫ g).stalkMap q).hom _) = _ at e
  rw [Scheme.Hom.stalkMap_comp] at e
  exact e

variable {f : BinaryPolynomial} (y : State f) (t : Trace y)

def pullAt (x : y.G.X) : O (t.map x) →+* Kxy :=
  (atField y x).comp (t.map.stalkMap x).hom

theorem planePull (x : y.G.X) (hx : x ∈ planeU y)
    (hz : t.map x ∈ (patch (infinity ℚ).embed).val) (P : BinaryPolynomial) :
    pullAt y t x (atO _ _ hz (onPatch (infinity ℚ).embed P)) = inc P := by
  have hh := hx
  obtain ⟨q,_,rfl⟩ := hh
  refine (congrArg (atField y (y.G.base.ι q)) (underPlane y.G.base.ι (infinity ℚ).embed t.map
    (t.plane.trans actualOpen) q hx hz P)).trans ?_
  exact (atRead y _ _ _ _).trans (planeRead y P)

theorem patchPoly (F : Origin62.Frame ℚ) (x : plane ℚ) (hx : x ∈ (patch F.embed).val)
    {p : Tri ℚ} {n : ℕ} (h : p.IsHomogeneous n) :
    Twist.inc x (atO _ _ hx (onPatch F.embed (F.d p))) * Twist.poly x F.H ^ n =
      Twist.poly x p := by
  have hm := hx
  obtain ⟨w,_,rfl⟩ := hm
  have r := patchRead F w h hx
  rw [Twist.read_global] at r
  exact (congrArg (fun z : O (F.embed w) => Twist.inc (F.embed w) z * Twist.poly (F.embed w) F.H ^ n) r.symm).trans
    (Twist.ratio_val F h _ _)

theorem ratioPoly (x : plane ℚ) (h : x ∈ (patch Degree.F.embed).val)
    (k : x ∈ (patch (infinity ℚ).embed).val) (i : Fin 3) :
    atO _ _ k (onPatch (infinity ℚ).embed ((infinity ℚ).d (X i))) =
      atO _ _ h (onPatch Degree.F.embed (Degree.F.d (X i))) *
        atO _ _ k (onPatch (infinity ℚ).embed Degree.u) := by
  have z : x ∈ (infinity ℚ).U := by
    have hm := k
    obtain ⟨q,_,rfl⟩ := hm
    exact onOpen _ _
  have p := patchPoly Degree.F x h (isHomogeneous_X (R := ℚ) i)
  have q := patchPoly (infinity ℚ) x k (isHomogeneous_X (R := ℚ) i)
  rw [pow_one] at p q
  have c := patchPoly (infinity ℚ) x k (isHomogeneous_X (R := ℚ) (1 : Fin 3))
  rw [Degree.ey,pow_one] at c
  apply Twist.inj x
  apply (Twist.unit (infinity ℚ) x z).mul_left_inj.mp
  rw [map_mul,mul_assoc,c,q]
  exact p.symm

theorem Yread (h : t.map (ξ y) ∈ (patch Degree.F.embed).val) (P : BinaryPolynomial) :
    pullAt y t (ξ y) (atO _ _ h (onPatch Degree.F.embed P)) = Degree.read P := by
  let z := ξ y
  have hx := inside y (plane_ne y)
  have k : t.map z ∈ (patch (infinity ℚ).embed).val := by
    have hz : t.map z ∈ Set.range model.base.ι := by
      obtain ⟨q,_,hq⟩ := hx
      refine ⟨q,?_⟩
      erw [← t.plane,Scheme.Hom.comp_apply,hq]
      rfl
    rw [actualOpen] at hz
    obtain ⟨q,hq⟩ := hz
    exact ⟨q,trivial,hq⟩
  let J := (pullAt y t z).comp ((atO _ _ h).comp (onPatch Degree.F.embed).toRingHom)
  have eq (i : Fin 3) : J (Degree.F.d (X i)) = Degree.read (Degree.F.d (X i)) := by
    apply mul_right_cancel₀ Degree.nz
    have e := congrArg (pullAt y t z) (ratioPoly (t.map z) h k i)
    let l : O (t.map z) := atO _ _ h (onPatch Degree.F.embed (Degree.F.d (X i)))
    let r : O (t.map z) := atO _ _ k (onPatch (infinity ℚ).embed Degree.u)
    refine (congrArg ((pullAt y t z) l * ·) (planePull y t z hx k Degree.u).symm).trans ?_
    refine (map_mul (pullAt y t z) l r).symm.trans (e.symm.trans ?_)
    exact (planePull y t z hx k _).trans (Degree.scaleA i)
  have hh : J = Degree.read := by
    apply MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _)
    intro i
    fin_cases i
    · exact (congrArg J Degree.fx.symm).trans ((eq 0).trans (congrArg Degree.read Degree.fx))
    exact (congrArg J Degree.fz.symm).trans ((eq 2).trans (congrArg Degree.read Degree.fz))
  exact DFunLike.congr_fun hh P

theorem baseExt (x : model.X) (e : x = Degree.old) (φ : O x →+* Kxy)
    (hp : ∀ (hx : x ∈ (patch Degree.F.embed).val) (P : BinaryPolynomial),
      φ (atO _ x hx (onPatch Degree.F.embed P)) = Degree.read P) :
    ∀ b, φ b = (Trace.oldLocal x e b).val := by
  subst x
  let u := localEquiv Degree.F.embed Degree.p
  have h : Degree.old ∈ (patch Degree.F.embed).val := ⟨Degree.p,trivial,rfl⟩
  have e' : φ.comp u.symm.toRingHom = Degree.evalLocal := by
    apply IsLocalization.ringHom_ext Degree.p.asIdeal.primeCompl
    apply RingHom.ext
    intro P
    change φ (u.symm (Degree.j P)) = Degree.evalLocal (Degree.j P)
    have m : u (atO _ _ h (onPatch Degree.F.embed P)) = Degree.j P := compat _ _ h P
    erw [Degree.evalJ,← m,RingEquiv.symm_apply_apply,hp]
  intro b
  have l := DFunLike.congr_fun e' (u b)
  change φ (u.symm (u b)) = _ at l
  erw [RingEquiv.symm_apply_apply] at l
  exact l

theorem oldField (s : O t.pt) : atField y t.pt s = (t.valuation s).val := by
  obtain ⟨b,rfl⟩ := t.fromBase.surjective s
  change pullAt y t t.pt b = (t.valuation ((t.map.stalkMap t.pt).hom b)).val
  rw [t.transport]
  apply baseExt _ t.onOld
  intro hx P
  rw [pullAt,RingHom.comp_apply]
  have e := t.map.germ_stalkMap_apply (patch Degree.F.embed).val t.pt hx
    (onPatch Degree.F.embed P)
  refine (congrArg (atField y t.pt) e).trans ?_
  refine (atRead y _ _ _ _).trans ?_
  have hz := inside y (show Nonempty ↥(t.map ⁻¹ᵁ (patch Degree.F.embed).val) from ⟨⟨_,hx⟩⟩)
  have g := t.map.germ_stalkMap_apply (patch Degree.F.embed).val (ξ y) hz
    (onPatch Degree.F.embed P)
  have q := Yread y t hz P
  refine (atRead y (ξ y) _ hz _).symm.trans ?_
  exact (congrArg (atField y (ξ y)) g.symm).trans q

attribute [local instance] R27Terminal63.Components.dvr

theorem alignment : Aligned y t := by
  intro i
  by_cases h : i = oldIndex y t
  · subst i
    have val : (boundary y t).v (oldIndex y t) = Old.line := by
      classical
      exact ite_eq_left rfl
    rw [val,← oldPoint]
    refine ⟨?_,Degree.read Degree.u,by rw [Degree.atU]; exact inv_ne_zero Degree.nz,Degree.uniformizer⟩
    ext z
    constructor
    · intro hz
      obtain ⟨s,hs⟩ := t.valuation.surjective ⟨z,hz⟩
      exact ⟨s,(oldField y t s).trans (congrArg Subtype.val hs)⟩
    rintro ⟨s,rfl⟩
    rw [oldField]
    exact (t.valuation s).property
  have val : (boundary y t).v i = componentPlace y i := by
    classical
    exact ite_eq_right h
  rw [val]
  constructor
  · ext z
    rw [actualRing]
    exact exists_congr fun a => (RingEquiv.symm_apply_eq (fieldMap y)).symm
  let A := O (eta y i)
  let p := IsDiscreteValuationRing.maximalIdeal A
  obtain ⟨u,hu⟩ := p.valuation_exists_uniformizer y.G.X.functionField
  obtain ⟨z,rfl⟩ := (fieldMap y).surjective u
  refine ⟨z,?_,?_⟩
  · intro e
    rw [e,map_zero,map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  change -((p.valuation y.G.X.functionField) ((fieldMap y) z)).log = 1
  rw [hu,WithZero.log_exp,neg_neg]
end EndCharts64
end

/- clean/R27Charts64Square.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Seat56 NumberField
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat56.groundNumber Seat58.completions
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

section Maps
variable {S : Scheme.{0}} {R : Type} [CommRing R] [IsLocalRing R] {K : Type} [Field K]
    (y : sp R ⟶ S) {U : S.Opens}

theorem allOver (h : supp y ∈ U) : ⊤ ≤ y ⁻¹ᵁ U :=
  le_of_eq ((IsLocalRing.closedPoint_mem_iff (y ⁻¹ᵁ U)).mp h).symm

theorem valueTop (h : supp y ∈ U) :
    S.presheaf.germ U (supp y) h ≫ Scheme.stalkClosedPointTo y =
      y.appLE U ⊤ (allOver y h) ≫ (Scheme.ΓSpecIso (.of R)).hom := by
  refine (Scheme.germ_stalkClosedPointTo y U h).trans ?_
  rw [Scheme.Hom.appLE,Category.assoc]
  rfl

theorem valueField (i : R →+* K) (h : supp y ∈ U) :
    (S.presheaf.germ U (supp y) h ≫ Scheme.stalkClosedPointTo y) ≫ CommRingCat.ofHom i =
      (spMap i ≫ y).appLE U ⊤ (fun _ _ => allOver y h trivial) ≫ (Scheme.ΓSpecIso (.of K)).hom := by
  let g := spMap i
  have a : g.appLE ⊤ ⊤ le_rfl = g.appTop := Scheme.Hom.appLE_eq_app g
  rw [valueTop,Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
  change (y.appLE U ⊤ _ ≫ g.appTop) ≫ _ = _
  rw [← a]
  exact congrArg (· ≫ (Scheme.ΓSpecIso (.of K)).hom) (Scheme.Hom.appLE_comp_appLE g y U ⊤ ⊤ (allOver y h) le_rfl)
end Maps

theorem squareValue {X : Scheme.{0}} {π : X ⟶ sp ℚ} {L : X.Modules} (m : Model π L)
    (p : Pt π ground) (w : Primes ground) (y : sp (Ov w) ⟶ m.Y) (hy : Extends m p w y)
    (U : m.Y.Opens) (h : supp y ∈ U) :
    ∃ hx : supp p.val ∈ m.j ⁻¹ᵁ U, ∀ a : Γ(m.Y,U),
      algebraMap ground (Kv w)
        ((Scheme.stalkClosedPointTo p.val).hom (atO _ _ hx ((m.j.app U).hom a))) =
        ((chartMap y h a : Ov w) : Kv w) := by
  let i := algebraMap ground (Kv w)
  let j := (Ov w).subtype
  have hx : supp (p.val ≫ m.j) ∈ U := by
    let z : sp (Kv w) := IsLocalRing.closedPoint (Kv w)
    have hz : (spMap j ≫ y) z ∈ U := allOver y h trivial
    rw [hy,Scheme.Hom.comp_apply] at hz
    have e : spMap i z = IsLocalRing.closedPoint ground :=
      Subsingleton.elim (α := PrimeSpectrum ground) _ _
    erw [e] at hz
    exact hz
  refine ⟨hx,fun a => ?_⟩
  have eq : (m.Y.presheaf.germ U (supp (p.val ≫ m.j)) hx ≫
        Scheme.stalkClosedPointTo (p.val ≫ m.j)) ≫ CommRingCat.ofHom i =
      (m.Y.presheaf.germ U (supp y) h ≫ Scheme.stalkClosedPointTo y) ≫ CommRingCat.ofHom j := by
    rw [valueField,valueField]
    have cmp (g k : sp (Kv w) ⟶ m.Y) (e : g = k) (hg : ⊤ ≤ g ⁻¹ᵁ U) (hk : ⊤ ≤ k ⁻¹ᵁ U) :
        g.appLE U ⊤ hg = k.appLE U ⊤ hk := by subst g; rfl
    exact congrArg (· ≫ _) (cmp _ _ hy.symm _ _)
  rw [Scheme.stalkClosedPointTo_comp] at eq
  refine Eq.trans ?_ (ConcreteCategory.congr_hom eq a)
  exact congrArg (fun v => i ((Scheme.stalkClosedPointTo p.val).hom v))
    (m.j.germ_stalkMap_apply U (supp p.val) hx a).symm
end EndCharts64
end

/- clean/R27Charts64Comparison.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components Blowup60
open TopologicalSpace NumberField Seat56
attribute [local instance] Seat56.groundNumber Seat58.completions
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper IntegralPlane.op
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

section Germs
variable {X : Scheme.{0}} (M : X.Modules)
theorem germ_ext {U : X.Opens} {s t : Γ(M,U)}
    (h : ∀ x hx, germ M s x hx = germ M t x hx) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext (F := M.presheaf) M.isSheaf (U := Opposite.op U)
  intro x hx
  obtain ⟨V,hV,i,j,e⟩ := M.presheaf.germ_eq x hx hx s t (h x hx)
  exact ⟨V,i.le,hV,by rwa [Subsingleton.elim j i] at e⟩

theorem realizeByGerms {U : X.Opens} (z : ∀ x : ↥U, stalk M x.val)
    (localRep : ∀ x : ↥U, ∃ (V : X.Opens) (k : V ≤ U), x.val ∈ V ∧
      ∃ s : Γ(M,V), ∀ y (h : y ∈ V), germ M s y h = z ⟨y,k h⟩) :
    ∃ t : Γ(M,U), ∀ x (h : x ∈ U), germ M t x h = z ⟨x,h⟩ := by
  choose V k mem a eq using localRep
  have cover : iSup V = U := le_antisymm (iSup_le k)
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem _⟩)
  have agree : M.presheaf.IsCompatible V a := by
    intro i j
    apply germ_ext M
    intro x hx
    refine (M.presheaf.germ_res_apply (homOfLE inf_le_left) x hx (a i)).trans ?_
    exact (eq i x hx.1).trans ((eq j x hx.2).symm.trans
      (M.presheaf.germ_res_apply (homOfLE inf_le_right) x hx (a j)).symm)
  have aux (W : X.Opens) (l : ∀ i, V i ≤ W) (h : iSup V = W) :
      ∃ t : Γ(M,W), ∀ i, M.presheaf.map (homOfLE (l i)).op t = a i := by
    subst W
    let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
    exact (F.existsUnique_gluing V a agree).exists
  obtain ⟨t,ht⟩ := aux U k cover
  refine ⟨t,fun x hx => ?_⟩
  let i : ↥U := ⟨x,hx⟩
  refine (M.presheaf.germ_res_apply (homOfLE (k i)) x (mem i) t).symm.trans ?_
  rw [ht]
  exact eq i _ _

theorem realizeFunctions {U : X.Opens} (z : ∀ x : ↥U, O x.val)
    (localRep : ∀ x : ↥U, ∃ (V : X.Opens) (k : V ≤ U), x.val ∈ V ∧
      ∃ s : Γ(X,V), ∀ y (h : y ∈ V), atO V y h s = z ⟨y,k h⟩) :
    ∃ t : Γ(X,U), ∀ x (h : x ∈ U), atO U x h t = z ⟨x,h⟩ := by
  choose V k mem a eq using localRep
  have cover : iSup V = U := le_antisymm (iSup_le k)
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem _⟩)
  have agree : X.presheaf.IsCompatible V a := by
    intro i j
    apply sections_ext
    intro x hx
    refine (X.presheaf.germ_res_apply (homOfLE inf_le_left) x hx (a i)).trans ?_
    exact (eq i x hx.1).trans ((eq j x hx.2).symm.trans
      (X.presheaf.germ_res_apply (homOfLE inf_le_right) x hx (a j)).symm)
  have aux (W : X.Opens) (l : ∀ i, V i ≤ W) (h : iSup V = W) :
      ∃ t : Γ(X,W), ∀ i, X.presheaf.map (homOfLE (l i)).op t = a i := by
    subst W
    exact (X.sheaf.existsUnique_gluing V a agree).exists
  obtain ⟨t,ht⟩ := aux U k cover
  refine ⟨t,fun x hx => ?_⟩
  let i : ↥U := ⟨x,hx⟩
  refine (X.presheaf.germ_res_apply (homOfLE (k i)) x (mem i) t).symm.trans ?_
  rw [ht]
  exact eq i _ _

variable (D : Net X) (e : StalkCoordinates M)
variable (s : ∀ i : D.I, Γ(M,D.U i))
variable (frameEq : ∀ i x hx, e x (germ M (s i) x hx) = D.f i x)

include frameEq in
theorem scaled {W : X.Opens} (i : D.I) (k : W ≤ D.U i)
    (r : Γ(X,W)) (x : X) (hx : x ∈ W) :
    e x (germ M (r • M.presheaf.map (homOfLE k).op (s i)) x hx) =
      atO W x hx r * D.f i x := by
  have h := M.val.germ_smul (R := X.presheaf) x W hx r (M.presheaf.map (homOfLE k).op (s i))
  refine (congrArg (e x) h).trans ?_
  erw [map_smul (e x),smul_eq_mul]
  exact congrArg (atO W x hx r * ·) ((congrArg (e x)
    (M.presheaf.germ_res_apply (homOfLE k) x hx (s i))).trans (frameEq i x _))

include frameEq in
theorem readLocal {U : X.Opens} (t : Γ(M,U)) :
    (fun x : ↥U => e x.val (germ M t x.val x.property)) ∈ D.pieces U := by
  intro i
  let B := U ⊓ D.U i
  let z : ∀ x : ↥B, O x.val := fun x =>
    e x.val (germ M t x.val x.property.1) * Ring.inverse (D.f i x.val)
  have localRep (x : ↥B) : ∃ (V : X.Opens) (k : V ≤ B), x.val ∈ V ∧
      ∃ r : Γ(X,V), ∀ y (h : y ∈ V), atO V y h r = z ⟨y,k h⟩ := by
    obtain ⟨V,hx,r,hr⟩ := X.presheaf.exists_germ_eq (x := x.val) (z x)
    let W := V ⊓ B
    let k : W ≤ B := inf_le_right
    let l : W ≤ V := inf_le_left
    let m : W ≤ U := k.trans inf_le_left
    let n : W ≤ D.U i := k.trans inf_le_right
    have hw : x.val ∈ W := ⟨hx,x.property⟩
    let a := res l r • M.presheaf.map (homOfLE n).op (s i)
    let b := M.presheaf.map (homOfLE m).op t
    have hit : germ M a x.val hw = germ M b x.val hw := by
      apply (e _).injective
      refine (scaled M D e s frameEq i n (res l r) x.val hw).trans ?_
      rw [at_res]
      refine Eq.trans (congrArg (· * D.f i x.val) hr) ?_
      dsimp only [z]
      rw [mul_assoc,Ring.inverse_mul_cancel _ (D.unit i _ x.property.2),mul_one]
      exact congrArg (e _) (M.presheaf.germ_res_apply (homOfLE m) x.val hw t).symm
    obtain ⟨T,ht,j,q,hj⟩ := M.presheaf.germ_eq x.val hw hw a b hit
    rw [Subsingleton.elim q j] at hj
    refine ⟨T,j.le.trans k,ht,res j.le (res l r),fun y hy => ?_⟩
    rw [at_res]
    have he : germ M a y (j.le hy) = germ M b y (j.le hy) :=
      (M.presheaf.germ_res_apply j y hy a).symm.trans
        ((congrArg (fun v => germ M (U := T) v y hy) hj).trans
          (M.presheaf.germ_res_apply j y hy b))
    have hq := (scaled M D e s frameEq i n (res l r) y (j.le hy)).symm.trans
      (congrArg (e y) (he.trans (M.presheaf.germ_res_apply (homOfLE m) y _ t)))
    apply (D.unit i y (n (j.le hy))).mul_left_inj.mp
    dsimp only [z]
    rw [mul_assoc,Ring.inverse_mul_cancel _ (D.unit i _ (n (j.le hy))),mul_one]
    exact hq
  obtain ⟨r,hr⟩ := realizeFunctions (U := B) z localRep
  refine ⟨r,fun x hx hi => ?_⟩
  have eq : atO B x ⟨hx,hi⟩ r = z ⟨x,hx,hi⟩ := hr x _
  rw [eq]
  dsimp only [z]
  rw [mul_assoc,Ring.inverse_mul_cancel _ (D.unit i _ hi),mul_one]

def pointMap (p : ∀ i x hx, e x (germ M (s i) x hx) = D.f i x)
    (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] D.M U where
  toFun t := ⟨_,readLocal M D e s p t⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    exact (congrArg (e _) (map_add (M.presheaf.germ U x.val x.property).hom a b)).trans
      (map_add (e _) _ _)
  map_smul' a b := by
    apply Subtype.ext
    funext x
    exact (congrArg (e _) (M.val.germ_smul (R := X.presheaf) x.val U x.property a b)).trans
      (map_smul (e _) _ _)

theorem pointBij (p : ∀ i x hx, e x (germ M (s i) x hx) = D.f i x)
    (U : X.Opens) : Function.Bijective (pointMap M D e s p U) := by
  constructor
  · intro a b h
    apply germ_ext
    intro x hx
    exact (e x).injective (congrArg (fun v : D.M U => v.val ⟨x,hx⟩) h)
  intro t
  let z := fun x : ↥U => (e x.val).symm (t.val x)
  have localRep (x : ↥U) : ∃ (V : X.Opens) (k : V ≤ U), x.val ∈ V ∧
      ∃ u : Γ(M,V), ∀ y (h : y ∈ V), germ M u y h = z ⟨y,k h⟩ := by
    obtain ⟨i,hi⟩ := D.cover x.val
    obtain ⟨a,ha⟩ := t.property i
    refine ⟨U ⊓ D.U i,inf_le_left,⟨x.property,hi⟩,
      a • M.presheaf.map (homOfLE inf_le_right).op (s i),fun y h => ?_⟩
    apply (e _).injective
    refine (scaled M D e s p i inf_le_right a y h).trans ?_
    exact (ha y h.1 h.2).symm.trans ((e y).apply_symm_apply _).symm
  obtain ⟨u,hu⟩ := realizeByGerms M z localRep
  exact ⟨u,Subtype.ext (funext fun x => (congrArg (e _) (hu x.val x.property)).trans
    ((e _).apply_symm_apply _))⟩

def liftSheafIso {N : X.Modules} (a : M.val ≅ N.val) : M ≅ N where
  hom := ⟨a.hom⟩
  inv := ⟨a.inv⟩
  hom_inv_id := SheafOfModules.hom_ext a.hom_inv_id
  inv_hom_id := SheafOfModules.hom_ext a.inv_hom_id

def pointIso (p : ∀ i x hx, e x (germ M (s i) x hx) = D.f i x) :
    M ≅ D.L := by
  apply liftSheafIso
  refine PresheafOfModules.isoMk (fun U =>
    (LinearEquiv.ofBijective _ (pointBij M D e s p U.unop)).toModuleIso) ?_
  intro U V i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
  apply Subtype.ext
  funext x
  exact congrArg (e _) (M.presheaf.germ_res_apply i.unop x.val x.property t)
end Germs

/-- A single stalk comparison at degree one and tensor laws suffice for
all powers, including the unit object. -/
def fromFrames {f : BinaryPolynomial} (y : State f) (C : Net y.G.X)
    (L : y.G.X.Modules) (e : StalkCoordinates L)
    (s : ∀ i : C.I, Γ(L,C.U i))
    (frameEq : ∀ i x hx, e x (germ L (s i) x hx) = C.f i x)
    (laws : TensorLaws L) : Powers y C L := fun j =>
  let B := Classical.choice (laws.powers e j)
  pointIso (tensorPow L j) (C.pow j) B.β (fun i => powerSec L (s i) j)
    (fun i x hx => (B.pure _ (s i) x hx).trans (congrArg (· ^ j) (frameEq i x hx)))

section Move
open NumberField
variable {X : Scheme.{0}} {π : X ⟶ sp ℚ} {L : X.Modules}
    (m : Model π L) (b : StalkCoordinates L) (F : LocalFrames m.ext)

/-- Only the compatibility of ordinary functions under the extension
square is needed. The transfer for *module* sections is then forced. -/
def BaseTest : Prop :=
  ∀ (p : Pt π ground) (w : Primes ground) y, Extends m p w y →
    ∀ V (h : supp y ∈ V), ∃ hx : supp p.val ∈ m.j ⁻¹ᵁ V, ∀ a : Γ(m.Y,V),
      algebraMap ground (Kv w)
        ((Scheme.stalkClosedPointTo p.val).hom (atO _ _ hx ((m.j.app V).hom a))) =
        ((chartMap y h a : Ov w) : Kv w)

variable {p : Pt π ground} {w : Primes ground} {q : sp (Ov w) ⟶ m.Y}

abbrev finiteValue {V : m.Y.Opens} (h : supp q ∈ V) (s : Γ(m.ext,V)) : Kv w :=
  (OAI.NumberTheory.Vojta.value F.basis s q h : Ov w)

abbrev genericValue {V : m.Y.Opens} (h : supp p.val ∈ m.j ⁻¹ᵁ V) (s : Γ(m.ext,V)) : Kv w :=
  algebraMap ground (Kv w) (OAI.NumberTheory.Vojta.value b (restrictSection m s) p.val h)

theorem genericRes {U V : m.Y.Opens} (i : V ≤ U)
    (hx : supp p.val ∈ m.j ⁻¹ᵁ V) (s : Γ(m.ext,U)) :
    genericValue m b (p := p) (w := w) hx (m.ext.presheaf.map (homOfLE i).op s) =
      genericValue m b (p := p) (w := w) (V := U) (i hx) s := by
  have h : restrictSection m (m.ext.presheaf.map (homOfLE i).op s) =
      L.presheaf.map (homOfLE (show m.j ⁻¹ᵁ V ≤ m.j ⁻¹ᵁ U from fun _ h => i h)).op
        (restrictSection m s) :=
    ConcreteCategory.congr_hom
      (((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom).val.naturality
        (homOfLE i).op) s
  unfold genericValue OAI.NumberTheory.Vojta.value germ
  rw [h]
  have e := L.presheaf.germ_res_apply
    (homOfLE (show m.j ⁻¹ᵁ V ≤ m.j ⁻¹ᵁ U from fun _ h => i h)) (supp p.val) hx
    (restrictSection m s)
  erw [e]

theorem finiteRes {U V : m.Y.Opens} (i : V ≤ U)
    (h : supp q ∈ V) (s : Γ(m.ext,U)) :
    finiteValue m F (q := q) h (m.ext.presheaf.map (homOfLE i).op s) =
      finiteValue m F (q := q) (V := U) (i h) s := by
  unfold finiteValue OAI.NumberTheory.Vojta.value germ
  erw [m.ext.presheaf.germ_res_apply (homOfLE i) (supp q) h s]

theorem spreadScalar {S : Scheme.{0}} (M : S.Modules) {U V : S.Opens}
    (s : Γ(M,U)) (t : Γ(M,V)) (x : S) (hu : x ∈ U) (hv : x ∈ V)
    (gen : Generates M s x hu) :
    ∃ (W : S.Opens) (i : W ≤ U) (k : W ≤ V), x ∈ W ∧ ∃ a : Γ(S,W),
      M.presheaf.map (homOfLE k).op t = a • M.presheaf.map (homOfLE i).op s := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show germ M t x hv ∈ Submodule.span (O x) {germ M s x hu} by rw [gen]; trivial)
  obtain ⟨B,hb,r,rfl⟩ := S.presheaf.exists_germ_eq (x := x) c
  let d : B ⊓ U ≤ U := inf_le_right
  let e : B ⊓ U ≤ B := inf_le_left
  have h : x ∈ B ⊓ U := ⟨hb,hu⟩
  let u := M.presheaf.map (homOfLE d).op s
  have ee : germ M (res e r • u) x h = germ M t x hv := by
    refine (M.val.germ_smul (R := S.presheaf) x _ h _ _).trans ?_
    exact (congrArg₂ (· • ·) (at_res e _ h r)
      (M.presheaf.germ_res_apply (homOfLE d) x h s)).trans hc
  obtain ⟨W,hw,i,k,eq⟩ := M.presheaf.germ_eq x h hv _ _ ee
  refine ⟨W,i.le.trans d,k.le,hw,res i.le (res e r),?_⟩
  have he := M.val.map_smul i.op (res e r) u
  have hcomp : M.presheaf.map i.op u = M.presheaf.map (homOfLE (i.le.trans d)).op s := by
    change (M.presheaf.map (homOfLE d).op ≫ M.presheaf.map i.op) s = _
    rw [← M.presheaf.map_comp]
    rfl
  exact eq.symm.trans (he.trans (congrArg (fun v : Γ(M,W) => res i.le (res e r) • v) hcomp))

theorem valueMul {S : Scheme.{0}} {M : S.Modules} (c : StalkCoordinates M)
    {R : Type} [CommRing R] [IsLocalRing R] (y : sp R ⟶ S) {U : S.Opens}
    (h : supp y ∈ U) (r : Γ(S,U)) (u : Γ(M,U)) :
    OAI.NumberTheory.Vojta.value c (r • u) y h =
      (Scheme.stalkClosedPointTo y).hom (atO _ _ h r) * OAI.NumberTheory.Vojta.value c u y h := by
  let e := c (supp y)
  let g := (Scheme.stalkClosedPointTo y).hom
  refine (congrArg (fun v => g (e v)) (M.val.germ_smul (R := S.presheaf) (supp y) U h r u)).trans ?_
  exact (congrArg g (map_smul e (atO _ _ h r) (germ M u _ h))).trans (map_mul g _ _)

def transfer
    (bc : ∀ z x hx, Generates L (restrictSection m (F.t z)) x hx) :
    Transport m b := by
  refine ⟨F,?_⟩
  have sq : BaseTest m := squareValue m
  intro p w y hy
  let z := supp y
  let s := F.t z
  have hz := F.mem z
  obtain ⟨hp,_⟩ := sq p w y hy (F.U z) hz
  let a := genericValue m b (p := p) (w := w) hp s
  let c := finiteValue m F (q := y) hz s
  have ua : IsUnit a := (unitAt b _ _ _ (bc z _ hp)).map _
  have uc : IsUnit c := (unitAt F.basis _ _ _ (F.gen z _ hz)).map (Ov w).subtype
  have un := isUnit_iff_ne_zero.mpr (div_ne_zero ua.ne_zero uc.ne_zero)
  refine ⟨LinearEquiv.smulOfUnit (M := Kv w) un.unit,?_⟩
  intro V hv t
  obtain ⟨W,i,k,hw,r,eq⟩ := spreadScalar m.ext s t z hz hv (F.gen z _ hz)
  obtain ⟨hx,hr⟩ := sq p w y hy W hw
  refine ⟨k hx,?_⟩
  change genericValue m b (p := p) (w := w) (k hx) t =
    (a / c) * finiteValue m F (q := y) hv t
  rw [← genericRes m b k hx,← finiteRes m F k hw,eq]
  have gmul (u : Γ(m.ext,W)) :
      genericValue m b (p := p) (w := w) hx (r • u) =
        ((chartMap y hw r : Ov w) : Kv w) * genericValue m b (p := p) (w := w) hx u := by
    have rs : restrictSection m (r • u) = (m.j.app W).hom r • restrictSection m u :=
      Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom) r u
    unfold genericValue
    rw [rs,valueMul,map_mul,hr]
  have fmul (u : Γ(m.ext,W)) :
      finiteValue m F (q := y) hw (r • u) =
        ((chartMap y hw r : Ov w) : Kv w) * finiteValue m F (q := y) hw u := by
    exact (congrArg (Ov w).subtype (valueMul F.basis y hw r u)).trans
      (map_mul (Ov w).subtype _ _)
  rw [gmul,fmul,genericRes,finiteRes,mul_left_comm (a/c),div_mul_cancel₀ _ uc.ne_zero]
end Move

/-- Every generic coefficient on a *fixed affine integral open* has a single
denominator. No inversion in the integral ring is asserted. -/
theorem denominator (G : IntegralPlane) (U : G.Y.Opens) (ha : IsAffineOpen U)
    (s : Γ(G.X,G.j ⁻¹ᵁ U)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a : Γ(G.Y,U), (G.j.app U).hom a = (n : Γ(G.X,G.j ⁻¹ᵁ U)) * s := by
  obtain ⟨n,hn,a,e⟩ := Fibre.onAffine G U ha s
  by_cases h : n = 0
  · subst n
    rw [Nat.cast_zero] at hn
    have zero : s = 0 := by
      have z : (0 : Γ(G.X,G.j ⁻¹ᵁ U)) ∣ s := hn.dvd
      exact zero_dvd_iff.mp z
    exact ⟨1,one_ne_zero,0,by rw [zero,mul_zero,map_zero]⟩
  exact ⟨n,h,a,e⟩

theorem clearEverywhere (G : IntegralPlane) {I : Type} [Fintype I]
    (U : I → G.Y.Opens) (ha : ∀ i, IsAffineOpen (U i))
    (s : ∀ i, Γ(G.X,G.j ⁻¹ᵁ (U i))) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, ∃ a : Γ(G.Y,U i), (G.j.app (U i)).hom a =
      (n : Γ(G.X,G.j ⁻¹ᵁ (U i))) * s i := by
  choose d hn a eq using fun i => denominator G _ (ha i) (s i)
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),fun i => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  refine ⟨(k : Γ(G.Y,U i)) * a i,?_⟩
  rw [map_mul,map_natCast,eq,hk,Nat.cast_mul]
  ring

/-- At every prime the integral numerator is in the valuation ring.
The denominator is only cancelled in the field. -/
theorem atPrime {Y : Scheme.{0}} (U : Y.Opens) (n : ℕ) (hn : n ≠ 0) (a : Γ(Y,U)) :
    ∃ z : RatChart Γ(Y,U), ∀ (w : Primes ground) (q : sp (Ov w) ⟶ Y) (h : supp q ∈ U),
      (n : Kv w) * genericMap q h z = ((chartMap q h a : Ov w) : Kv w) ∧
      (n : Kv w) * genericMap q h z ∈ Ov w := by
  have m : (n : Γ(Y,U)) ∈ positive Γ(Y,U) :=
    Submonoid.mem_map.mpr ⟨n,mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩
  let d : positive Γ(Y,U) := ⟨n,m⟩
  let z : RatChart Γ(Y,U) := IsLocalization.mk' _ a d
  have e : (n : RatChart Γ(Y,U)) * z = algebraMap Γ(Y,U) _ a := by
    rw [← map_natCast (algebraMap Γ(Y,U) (RatChart Γ(Y,U))),mul_comm]
    exact IsLocalization.mk'_spec _ a d
  refine ⟨z,fun w q h => ?_⟩
  have v := congrArg (genericMap q h) e
  rw [map_mul,map_natCast] at v
  have eq : genericMap q h (algebraMap Γ(Y,U) _ a) = ((chartMap q h a : Ov w) : Kv w) :=
    IsLocalization.lift_eq _ _
  rw [eq] at v
  exact ⟨v,v.symm ▸ (chartMap q h a).property⟩

variable {f : BinaryPolynomial} (y : State f)
structure ModelData (hn : 0 < f.totalDegree) where
  D : Net y.G.Y
  built : Built hn y D
  plane : y.G.u.opensRange ≤ D.U D.o

namespace ModelData
variable {y} {hn : 0 < f.totalDegree} (A : ModelData y hn)
abbrev C := A.D.back y.G.j
theorem inside : planeU y ≤ A.C.U A.C.o := onPlane y A.D A.plane
def a (t : Trace y) := readings y A.C t
theorem nz (t : Trace y) (i : (boundary y t).I) : A.a t i ≠ 0 :=
  all_ne y A.C A.inside t i

def charts (t : Trace y) {L : y.G.X.Modules} (e : Powers y A.C L) :
    ChartSystem y.G.π L (boundary y t) (A.a t) :=
  chartSystem y A.C A.inside t (tests y t A.C A.inside (alignment y t)) e

abbrev anchor := A.D.basis A.D.o A.plane

def whole {L : y.G.X.Modules} (e : pb y.G.j A.D.L ≅ L)
    (base : ∀ x h, Generates L
      (restrictSection (y.G.height A.D.L A.D.line e) A.anchor) x h) :
    Whole (y.G.height A.D.L A.D.line e) y.G.base.ι :=
  wholeAtOne y.G A.anchor (A.D.generates A.D.o A.plane) base y.full
end ModelData

theorem realized (hn : 0 < f.totalDegree) (path : Successor.valid f hn y) :
    let t := Classical.choice (Trace.history hn path)
    ∃ A : ModelData y hn, IsLine A.D.L ∧
      (∀ x h, Generates A.D.L A.anchor x h) ∧
      (∀ i, A.a t i ≠ 0) ∧
      (∀ i j, IsUnit (A.C.tr i j)) ∧
      ∀ L : y.G.X.Modules, Powers y A.C L → Nonempty (ChartSystem y.G.π L (boundary y t) (A.a t)) := by
  obtain ⟨D,hD,full⟩ := build hn path
  let A : ModelData y hn := ⟨D,hD,full⟩
  exact ⟨A,A.D.line,A.D.generates _ A.plane,A.nz _,A.C.tr_unit,fun _ p => ⟨A.charts _ p⟩⟩
end EndCharts64
end

/- clean/R27Charts64Pull.lean -/
noncomputable section
namespace EndCharts64.Net
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Seat59
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable {S X : Scheme.{0}} (D : Net S) {M : S.Modules}

abbrev cutTo (N : S.Modules) {U V : S.Opens} (h : U ≤ V) (s : Γ(N,V)) : Γ(N,U) :=
  N.presheaf.map (homOfLE h).op s

theorem comm {N : S.Modules} (g : M ⟶ N) {U V : S.Opens} (h : U ≤ V) (s : Γ(M,V)) :
    g.app U (cutTo M h s) = cutTo N h (g.app V s) :=
  ConcreteCategory.congr_hom (g.val.naturality (homOfLE h).op) s

abbrev base (i : D.I) := D.basis i le_rfl

theorem baseRes (i : D.I) {V : S.Opens} (h : V ≤ D.U i) :
    cutTo D.L h (D.base i) = D.basis i h := by
  change restrict h (D.times i le_rfl 1) = D.times i h 1
  rw [← D.natural,map_one]

theorem baseTimes (i : D.I) {V : S.Opens} (h : V ≤ D.U i) (a : Γ(S,V)) :
    a • D.basis i h = D.times i h a := by
  change a • D.times i h 1 = _
  rw [← map_smul,smul_eq_mul,mul_one]

def Compatible (M : S.Modules) (s : ∀ i, Γ(M,D.U i)) : Prop := ∀ i j,
  cutTo M (inf_le_left : D.U i ⊓ D.U j ≤ D.U i) (s i) =
    D.tr i j • cutTo M inf_le_right (s j)

theorem baseCompat : D.Compatible D.L D.base := by
  intro i j
  rw [D.baseRes,D.baseRes]
  have e : res (le_refl (D.U i ⊓ D.U j)) (D.tr i j) = D.tr i j :=
    sections_ext fun x hx => at_res _ x hx _
  exact (D.transition i j le_rfl).trans (congrArg (fun a : Γ(S,D.U i ⊓ D.U j) =>
    a • D.basis j inf_le_right) e)

theorem images (g : D.L ⟶ M) : D.Compatible M (fun i => g.app _ (D.base i)) := by
  intro i j
  rw [← comm,← comm,← Scheme.Modules.Hom.app_smul,D.baseCompat i j]

theorem unique (g k : D.L ⟶ M)
    (e : ∀ i, g.app _ (D.base i) = k.app _ (D.base i)) : g = k := by
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext
  intro u
  change g.app V.unop u = k.app V.unop u
  apply germ_ext
  intro x hx
  obtain ⟨i,hi⟩ := D.cover x
  let W := V.unop ⊓ D.U i
  let l : W ≤ V.unop := inf_le_left
  let r : W ≤ D.U i := inf_le_right
  have hw : x ∈ W := ⟨hx,hi⟩
  obtain ⟨a,ha⟩ := (D.bij i r).surjective (cutTo D.L l u)
  have b : cutTo M l (g.app _ u) = cutTo M l (k.app _ u) := by
    erw [← comm g l u,← comm k l u,← ha,← D.baseTimes,← D.baseRes,Scheme.Modules.Hom.app_smul,
      Scheme.Modules.Hom.app_smul,comm,comm,e]
  exact (M.presheaf.germ_res_apply (homOfLE l) x hw _).symm.trans
    ((congrArg (fun t => germ M t x hw) b).trans (M.presheaf.germ_res_apply (homOfLE l) x hw _))

variable (s : ∀ i, Γ(M,D.U i)) (h : D.Compatible M s)

include h in
theorem coherent (i j : D.I) (x : S) (hi : x ∈ D.U i) (hj : x ∈ D.U j) :
    germ M (s i) x hi = atO (D.U i ⊓ D.U j) x ⟨hi,hj⟩ (D.tr i j) • germ M (s j) x hj := by
  have hx : x ∈ D.U i ⊓ D.U j := ⟨hi,hj⟩
  refine (M.presheaf.germ_res_apply (homOfLE inf_le_left) x hx (s i)).symm.trans ?_
  refine (congrArg (fun u => germ M u x hx) (h i j)).trans ?_
  refine (M.val.germ_smul (R := S.presheaf) x _ hx _ _).trans ?_
  exact congrArg (fun v : stalk M x => atO _ x hx (D.tr i j) • v)
    (M.presheaf.germ_res_apply (homOfLE inf_le_right) x hx (s j))

def imageAt (x : S) : stalk M x :=
  let i := (D.cover x).choose
  Ring.inverse (D.f i x) • germ M (s i) x (D.cover x).choose_spec

include h in
theorem imageAt_val (i : D.I) (x : S) (hi : x ∈ D.U i) :
    D.f i x • D.imageAt s x = germ M (s i) x hi := by
  let j := (D.cover x).choose
  have hj : x ∈ D.U j := (D.cover x).choose_spec
  change D.f i x • Ring.inverse (D.f j x) • germ M (s j) x hj = _
  rw [smul_smul,D.tr_spec i j x ⟨hi,hj⟩,mul_assoc,Ring.mul_inverse_cancel _ (D.unit j x hj),mul_one]
  exact (D.coherent s h i j x hi hj).symm

include h in
theorem obtainImage (U : S.Opens) (t : D.M U) :
    ∃ u : Γ(M,U), ∀ x hx, germ M u x hx = t.val ⟨x,hx⟩ • D.imageAt s x := by
  apply realizeByGerms M (fun x : ↥U => t.val x • D.imageAt s x.val)
  intro x
  obtain ⟨i,hi⟩ := D.cover x.val
  obtain ⟨a,ha⟩ := t.property i
  refine ⟨U ⊓ D.U i,inf_le_left,⟨x.property,hi⟩,a • cutTo M inf_le_right (s i),fun y hy => ?_⟩
  refine (M.val.germ_smul (R := S.presheaf) y _ hy a _).trans ?_
  refine (congrArg (fun v : stalk M y => atO _ y hy a • v)
    (M.presheaf.germ_res_apply (homOfLE inf_le_right) y hy (s i))).trans ?_
  rw [ha y hy.1 hy.2,mul_smul,D.imageAt_val s h]

def send (h : D.Compatible M s) (U : S.Opens) : D.M U →ₗ[Γ(S,U)] Γ(M,U) where
  toFun t := (D.obtainImage s h U t).choose
  map_add' a b := by
    apply germ_ext
    intro x hx
    refine (D.obtainImage s h U (a+b)).choose_spec _ hx |>.trans ?_
    exact (add_smul (a.val ⟨x,hx⟩) (b.val ⟨x,hx⟩) (D.imageAt s x)).trans
      ((congrArg₂ (· + ·) ((D.obtainImage s h U a).choose_spec x hx).symm
        ((D.obtainImage s h U b).choose_spec x hx).symm).trans
        (map_add (M.presheaf.germ U x hx).hom _ _).symm)
  map_smul' a b := by
    apply germ_ext
    intro x hx
    refine ((D.obtainImage s h U (a • b)).choose_spec _ hx).trans ?_
    exact (mul_smul (atO _ x hx a) (b.val ⟨x,hx⟩) (D.imageAt s x)).trans
      ((congrArg (fun v : stalk M x => atO _ x hx a • v)
        ((D.obtainImage s h U b).choose_spec x hx).symm).trans
        (M.val.germ_smul (R := S.presheaf) x _ hx a _).symm)

def sendHom (h : D.Compatible M s) : D.L ⟶ M := by
  refine ⟨⟨fun U => ModuleCat.ofHom (X := D.M U.unop) (Y := Γ(M,U.unop)) (D.send s h U.unop),?_⟩⟩
  intro U V i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  change D.send s h _ (restrict i.unop.le a) = cutTo M i.unop.le (D.send s h U.unop a)
  apply germ_ext
  intro x hx
  exact ((D.obtainImage s h _ (restrict i.unop.le a)).choose_spec x hx).trans
    (((D.obtainImage s h _ a).choose_spec x (i.unop.le hx)).symm.trans
      (M.presheaf.germ_res_apply i.unop x hx _).symm)

theorem sends (h : D.Compatible M s) (i : D.I) :
    (D.sendHom s h).app _ (D.base i) = s i := by
  apply germ_ext
  intro x hx
  refine ((D.obtainImage s h (D.U i) (D.base i)).choose_spec x hx).trans ?_
  change (atO _ x hx 1 * D.f i x) • D.imageAt s x = _
  rw [map_one,one_mul,D.imageAt_val s h]

end EndCharts64.Net
end

/- clean/R27Charts64BaseChange.lean -/
noncomputable section
namespace EndCharts64.Net
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Seat59
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
variable {S X : Scheme.{0}} (D : Net S) (j : X ⟶ S)

theorem tr_back (i k : D.I) :
    (D.back j).tr i k = (j.app (D.U i ⊓ D.U k)).hom (D.tr i k) := by
  apply sections_ext
  intro x hx
  apply ((D.back j).unit k x hx.2).mul_left_inj.mp
  refine ((D.back j).tr_spec i k x hx).symm.trans ?_
  change (j.stalkMap x).hom (D.f i (j x)) = _ * (j.stalkMap x).hom (D.f k (j x))
  rw [D.tr_spec i k (j x) hx,map_mul]
  exact congrArg (· * (j.stalkMap x).hom (D.f k (j x))) (j.germ_stalkMap_apply _ x hx _)

abbrev push (N : X.Modules) := (Scheme.Modules.pushforward j).obj N

theorem compatBack (N : X.Modules) (s : ∀ i, Γ(N,j ⁻¹ᵁ D.U i)) :
    (D.back j).Compatible N s ↔ D.Compatible (push j N) s := by
  have h (i k : D.I) :
      cutTo N (inf_le_left : (D.back j).U i ⊓ (D.back j).U k ≤ _) (s i) =
        (D.back j).tr i k • cutTo N (inf_le_right : (D.back j).U i ⊓ (D.back j).U k ≤ _) (s k) ↔
      cutTo (push j N) (inf_le_left : D.U i ⊓ D.U k ≤ _) (s i) =
        D.tr i k • cutTo (push j N) (inf_le_right : D.U i ⊓ D.U k ≤ _) (s k) := by
    rw [D.tr_back]
    rfl
  exact ⟨fun e i k => (h i k).mp (e i k),fun e i k => (h i k).mpr (e i k)⟩

abbrev adj := Scheme.Modules.pullbackPushforwardAdjunction j

def up : D.L ⟶ push j (D.back j).L :=
  D.sendHom (M := push j (D.back j).L) (D.back j).base
    ((D.compatBack j _ _).mp (D.back j).baseCompat)

theorem up_app (i : D.I) :
    (D.up j).app _ (D.base i) = (D.back j).base i :=
  D.sends (M := push j (D.back j).L) _ _ i

def targetMap : pb j D.L ⟶ (D.back j).L := ((adj j).homEquiv _ _).symm (D.up j)

abbrev origin := (adj j).homEquiv D.L (pb j D.L) (𝟙 _)

def sourceMap : (D.back j).L ⟶ pb j D.L :=
  (D.back j).sendHom (fun i => (D.origin j).app _ (D.base i))
    ((D.compatBack j _ _).mpr (D.images (D.origin j)))

theorem source_app (i : D.I) :
    (D.sourceMap j).app _ ((D.back j).base i) = (D.origin j).app _ (D.base i) :=
  (D.back j).sends (M := pb j D.L) _ _ i

theorem forward : (adj j).homEquiv D.L (D.back j).L (D.targetMap j) = D.up j :=
  ((adj j).homEquiv _ _).apply_symm_apply _

def pullIso : pb j D.L ≅ (D.back j).L where
  hom := D.targetMap j
  inv := D.sourceMap j
  hom_inv_id := by
    apply ((adj j).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right,D.forward]
    apply D.unique
    intro i
    exact (congrArg (fun u => (D.sourceMap j).app _ u) (D.up_app j i)).trans (D.source_app j i)
  inv_hom_id := by
    apply (D.back j).unique
    intro i
    have e : D.origin j ≫ (Scheme.Modules.pushforward j).map (D.targetMap j) = D.up j := by
      rw [origin,← Adjunction.homEquiv_naturality_right,Category.id_comp,D.forward]
    refine (congrArg (fun u => (D.targetMap j).app _ u) (D.source_app j i)).trans ?_
    exact (congrArg (fun g : D.L ⟶ push j (D.back j).L => g.app _ (D.base i)) e).trans
      (D.up_app j i)

theorem anchorUp (i : D.I) {U : S.Opens} (h : U ≤ D.U i) :
    (D.up j).app U (D.basis i h) =
      (D.back j).basis i (show j ⁻¹ᵁ U ≤ (D.back j).U i from fun _ hx => h hx) := by
  rw [← D.baseRes, comm,D.up_app]
  exact (D.back j).baseRes i _

end EndCharts64.Net
end

/- clean/R27Charts64Realization.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Seat56 Seat58 Seat59
open R27Terminal63 Origin62 Blowup60 PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.op IntegralPlane.proper IntegralPlane.integral Seat58.Base.openPlane
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section Generator
variable {S : Scheme.{0}} {L : S.Modules} (e : StalkCoordinates L)
  {V : S.Opens} (s : Γ(L,V)) (x : S) (h : x ∈ V)
theorem coordUnit : Generates L s x h ↔ IsUnit (e x (germ L s x h)) := by
  constructor
  · intro gen
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (show (e x).symm 1 ∈
      Submodule.span (O x) {germ L s x h} by rw [gen]; trivial)
    exact isUnit_iff_exists_inv.mpr ⟨a,(mul_comm _ _).trans
      ((map_smul (e x) a _).symm.trans ((congrArg (e x) ha).trans ((e x).apply_symm_apply _)))⟩
  intro u
  apply top_unique
  intro v _
  apply Submodule.mem_span_singleton.mpr
  refine ⟨e x v * Ring.inverse (e x (germ L s x h)),(e x).injective ?_⟩
  rw [map_smul,smul_eq_mul,mul_assoc,Ring.inverse_mul_cancel _ u,mul_one]

theorem coefficient (hg : ∀ x h, Generates L s x h)
    (j : ℕ) (B : PowerBasis e j) (t : Γ(tensorPow L j,⊤)) :
    ∃ z : Γ(S,V), ∀ x h, germ _ t x trivial =
      atO _ x h z • germ _ (powerSec L s j) x h := by
  let M := tensorPow L j
  let d := powerSec L s j
  have unit (x : S) (h : x ∈ V) : IsUnit (B.β x (germ M d x h)) :=
    (B.pure _ _ _ h).symm ▸ ((coordUnit e s x h).mp (hg x h)).pow j
  let r (x : ↥V) := B.β x.val (germ M t x.val trivial) *
    Ring.inverse (B.β x.val (germ M d x.val x.property))
  have loc (x : ↥V) : ∃ (W : S.Opens) (l : W ≤ V), x.val ∈ W ∧
      ∃ a : Γ(S,W), ∀ y (h : y ∈ W), atO W y h a = r ⟨y,l h⟩ := by
    have gen := (coordUnit B.β d x.val x.property).mpr (unit x.val x.property)
    obtain ⟨W,l,k,hx,a,eq⟩ := spreadScalar M d t x.val x.property trivial gen
    refine ⟨W,l,hx,a,fun y hy => ?_⟩
    have rel : germ M t y trivial = atO _ y hy a • germ M d y (l hy) := by
      refine (M.presheaf.germ_res_apply (homOfLE k) y hy t).symm.trans ?_
      refine (congrArg (fun b => germ M b y hy) eq).trans ?_
      refine (M.val.germ_smul (R := S.presheaf) y _ hy a _).trans ?_
      exact congrArg (fun v : stalk M y => atO _ y hy a • v)
        (M.presheaf.germ_res_apply (homOfLE l) y hy d)
    dsimp only [r]
    rw [rel,map_smul,smul_eq_mul,mul_assoc,Ring.mul_inverse_cancel _ (unit y (l hy)),mul_one]
  obtain ⟨z,hz⟩ := realizeFunctions r loc
  refine ⟨z,fun y hy => (B.β y).injective ?_⟩
  change B.β y (germ M t y trivial) = B.β y (atO _ _ _ z • germ M d y hy)
  rw [map_smul,smul_eq_mul,hz]
  dsimp only [r]
  rw [mul_assoc,Ring.inverse_mul_cancel _ (unit y hy),mul_one]

structure Refinement (D : Net S) where
  U : S → S.Opens
  mem : ∀ x, x ∈ U x
  aff : ∀ x, IsAffineOpen (U x)
  i : S → D.I
  sub : ∀ x, U x ≤ D.U (i x)

def refineNet (D : Net S) : Refinement D := by
  choose i hi using D.cover
  choose U ha h k using fun x => exists_isAffineOpen_mem_and_subset (hi x)
  exact ⟨U,h,ha,i,k⟩

theorem basisFree (D : Net S) (i : D.I) {V : S.Opens} (k : V ≤ D.U i) (x : S) (hx : x ∈ V)
    (c : O x) (hc : c • germ D.L (D.basis i k) x hx = 0) : c = 0 := by
  obtain ⟨W,hw,r,rfl⟩ := S.presheaf.exists_germ_eq (x := x) c
  let U := W ⊓ V
  have hu : x ∈ U := ⟨hw,hx⟩
  let l : U ≤ W := inf_le_left
  let m : U ≤ V := inf_le_right
  let a := res l r
  have eq : germ D.L (D.times i (m.trans k) a) x hu = germ D.L (0 : Γ(D.L,U)) x hu := by
    rw [← D.baseTimes,← D.baseRes]
    refine (D.L.val.germ_smul (R := S.presheaf) x _ hu a _).trans ?_
    have q : germ D.L (D.basis i k) x hx = germ D.L (D.base i) x (k hx) := by
      rw [← D.baseRes]
      exact D.L.presheaf.germ_res_apply (homOfLE k) x hx _
    rw [q] at hc
    exact (congrArg₂ (· • ·) (at_res l x hu r)
      (D.L.presheaf.germ_res_apply (homOfLE (m.trans k)) x hu _)).trans
        (hc.trans (map_zero (D.L.presheaf.germ U x hu).hom).symm)
  obtain ⟨T,ht,g,b,hg⟩ := D.L.presheaf.germ_eq x hu hu _ _ eq
  rw [map_zero] at hg
  have ze : res g.le a = 0 := by
    apply (D.bij i (g.le.trans (m.trans k))).injective
    rw [map_zero]
    exact (D.natural i g.le (m.trans k) a).trans hg
  have m0 := (at_res g.le x ht a).trans (at_res l x hu r)
  rw [ze,map_zero] at m0
  exact m0.symm

def Refinement.frames {D : Net S} (A : Refinement D) : LocalFrames D.L where
  U := A.U
  mem := A.mem
  t z := D.basis (A.i z) (A.sub z)
  gen z := D.generates _ (A.sub z)
  free z := basisFree D _ (A.sub z) z (A.mem z)
end Generator

variable {f : BinaryPolynomial} {y : State f} {hn : 0 < f.totalDegree}
  (A : ModelData y hn) (L : y.G.X.Modules)

structure Link where
  e : StalkCoordinates L
  s : ∀ i : A.C.I, Γ(L,A.C.U i)
  matchesAt : ∀ i x hx, e x (germ L (s i) x hx) = A.C.f i x

namespace Link
variable {A L} (E : Link A L)

def iso : L ≅ A.C.L := pointIso L A.C E.e E.s E.matchesAt
def ident : pb y.G.j A.D.L ≅ L := A.D.pullIso y.G.j ≪≫ E.iso.symm
abbrev model := y.G.height A.D.L A.D.line E.ident

theorem restrictionMap :
    (Scheme.Modules.pullbackPushforwardAdjunction y.G.j).homEquiv _ _ E.ident.hom =
      A.D.up y.G.j ≫ (Scheme.Modules.pushforward y.G.j).map E.iso.inv := by
  exact (Adjunction.homEquiv_naturality_right _ (A.D.targetMap y.G.j) E.iso.inv).trans
    (congrArg (· ≫ _) (A.D.forward y.G.j))

theorem baseAt (i : A.D.I) {U : y.G.Y.Opens} (h : U ≤ A.D.U i) (x : y.G.X)
    (hx : x ∈ y.G.j ⁻¹ᵁ U) :
    E.e x (germ L (restrictSection E.model (A.D.basis i h)) x hx) = A.C.f i x := by
  let V := y.G.j ⁻¹ᵁ U
  have eq : E.iso.hom.app V (restrictSection E.model (A.D.basis i h)) =
      A.C.basis i (show V ≤ A.C.U i from fun _ p => h p) := by
    have p : restrictSection E.model (A.D.basis i h) =
        E.iso.inv.app V ((A.D.up y.G.j).app U (A.D.basis i h)) :=
      congrArg (fun g : A.D.L ⟶ Net.push y.G.j L => g.app U (A.D.basis i h)) E.restrictionMap
    rw [p,A.D.anchorUp]
    exact ConcreteCategory.congr_hom
      (((SheafOfModules.evaluation _ (Opposite.op V)).mapIso E.iso).inv_hom_id) _
  refine (congrArg (fun s : A.C.M V => s.val ⟨x,hx⟩) eq).trans ?_
  change atO V x hx 1 * A.C.f i x = _
  rw [map_one,one_mul]

theorem baseGen (i : A.D.I) {U : y.G.Y.Opens} (h : U ≤ A.D.U i) (x : y.G.X)
    (hx : x ∈ y.G.j ⁻¹ᵁ U) :
    Generates L (restrictSection E.model (A.D.basis i h)) x hx :=
  (coordUnit E.e _ _ _).mpr ((E.baseAt i h x hx).symm ▸ A.C.unit i x (h hx))

def whole : Whole E.model y.G.base.ι :=
  A.whole E.ident (E.baseGen A.D.o A.plane)

abbrev integral := refineNet A.D

def transport (b : StalkCoordinates L) : Transport E.model b :=
  transfer E.model b (integral (A := A)).frames
    (fun z => E.baseGen _ ((refineNet A.D).sub z))

def powers (laws : TensorLaws L) : Powers y A.C L :=
  fromFrames y A.C L E.e E.s E.matchesAt laws
end Link
end EndCharts64
end

/- clean/R27Charts64Iso.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Seat58 Seat59
open R27Terminal63 Origin62 Blowup60 PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {S : Scheme.{0}} (D : Net S) {M : S.Modules} (u : M ≅ D.L)
include u in
theorem isoLine : IsLine M := by
  intro x
  obtain ⟨V,h,⟨e⟩⟩ := D.line x
  exact ⟨V,h,⟨(SheafOfModules.overFunctor _ V).mapIso u ≪≫ e⟩⟩

theorem splitGen (i : D.I) (x : S) (hx : x ∈ D.U i) :
    Generates M (u.inv.app _ (D.base i)) x hx := by
  apply top_unique
  intro z _
  obtain ⟨V,hv,t,rfl⟩ := M.presheaf.exists_germ_eq (x := x) z
  obtain ⟨s,rfl⟩ := (iso_bij u.symm V).surjective t
  let h : x ∈ V ⊓ D.U i := ⟨hv,hx⟩
  let l : V ⊓ D.U i ≤ V := inf_le_left
  let k : V ⊓ D.U i ≤ D.U i := inf_le_right
  obtain ⟨a,ha⟩ := (D.bij i k).surjective (Net.cutTo D.L l s)
  have eq : Net.cutTo M l (u.inv.app V s) =
      a • Net.cutTo M k (u.inv.app _ (D.base i)) := by
    rw [← Net.comm,← ha,← D.baseTimes,← D.baseRes,Scheme.Modules.Hom.app_smul,Net.comm]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨atO _ _ h a,?_⟩
  refine (congrArg (fun v : stalk M x => atO _ x h a • v)
    (M.presheaf.germ_res_apply (homOfLE k) x h _).symm).trans ?_
  refine (M.val.germ_smul (R := S.presheaf) x _ h a _).symm.trans ?_
  exact (congrArg (fun v => germ M v x h) eq.symm).trans
    (M.presheaf.germ_res_apply (homOfLE l) x h _)

theorem matching (b : StalkCoordinates M) (x : S) :
    ∃ e : stalk M x ≃ₗ[O x] O x, ∀ i hx,
      e (germ M (u.inv.app _ (D.base i)) x hx) = D.f i x := by
  let s := fun i => u.inv.app _ (D.base i)
  obtain ⟨k,hk⟩ := D.cover x
  let c := b x (germ M (s k) x hk)
  have hc : IsUnit c := (coordUnit b (s k) _ hk).mp (splitGen D u k x hk)
  let d := D.f k x * Ring.inverse c
  have hd : IsUnit d := (D.unit k x hk).mul (by
    exact isUnit_iff_exists_inv.mpr ⟨c,Ring.inverse_mul_cancel _ hc⟩)
  let e := (b x).trans (LinearEquiv.smulOfUnit (M := O x) hd.unit)
  have eq : e (germ M (s k) x hk) = D.f k x := by
    change (D.f k x * Ring.inverse c) * c = _
    rw [mul_assoc,Ring.inverse_mul_cancel _ hc,mul_one]
  refine ⟨e,fun i hi => ?_⟩
  have t := D.coherent s (D.images u.inv) i k x hi hk
  exact (congrArg e t).trans ((map_smul e _ _).trans
    ((congrArg (fun v : O x => atO _ x (show x ∈ D.U i ⊓ D.U k from ⟨hi,hk⟩)
      (D.tr i k) * v) eq).trans (D.tr_spec i k x ⟨hi,hk⟩).symm))

variable {f : BinaryPolynomial} {y : State f} {hn : 0 < f.totalDegree}
    {A : ModelData y hn} {L : y.G.X.Modules}

def linkOfIso (a : L ≅ A.C.L) (b : StalkCoordinates L) : Link A L where
  e x := (matching A.C a b x).choose
  s i := a.inv.app _ (A.C.base i)
  matchesAt i x := (matching A.C a b x).choose_spec i

theorem linkIff : Nonempty (Link A L) ↔ Nonempty (pb y.G.j A.D.L ≅ L) := by
  refine ⟨fun ⟨E⟩ => ⟨E.ident⟩,fun ⟨e⟩ => ?_⟩
  let a := e.symm ≪≫ A.D.pullIso y.G.j
  obtain ⟨F,_⟩ := Frames.localFrames L (isoLine A.C a)
  exact ⟨linkOfIso a F.basis⟩
end EndCharts64
end

/- clean/R27Charts64Equations.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Seat56 Seat58 Seat59 NumberField
open R27Terminal63 Origin62 Blowup60 PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.op IntegralPlane.proper IntegralPlane.integral Seat58.Base.openPlane
attribute [local instance] Seat56.groundNumber Seat58.completions Seat58.Patch.ring Seat58.Patch.op
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

section Eval
variable {S : Scheme.{0}} {K F R : Type} [Field K] [Field F] [CommRing R]
  (g : sp R ⟶ S) {U : S.Opens} (hg : ∀ x, g x ∈ U)
  (q : R →+* K)

def evalRing (hg : ∀ x, g x ∈ U) : Γ(S,U) →+* R :=
  (g.appLE U ⊤ (fun _ _ => hg _) ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

include hg in
theorem evalComp (p : sp K ⟶ S) (hp : p = spMap q ≫ g) (h : supp p ∈ U) (a : Γ(S,U)) :
    (Scheme.stalkClosedPointTo p).hom (atO U _ h a) = q (evalRing g hg a) := by
  subst p
  let m := spMap q
  have htop : m.appLE ⊤ ⊤ le_rfl = m.appTop := Scheme.Hom.appLE_eq_app m
  have eq : S.presheaf.germ U _ h ≫ Scheme.stalkClosedPointTo (m ≫ g) =
      (g.appLE U ⊤ (fun _ _ => hg _) ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom q := by
    rw [valueTop,Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
    refine (congrArg (· ≫ (Scheme.ΓSpecIso (.of K)).hom)
      (Scheme.Hom.appLE_comp_appLE m g U ⊤ ⊤ (fun _ _ => hg _) le_rfl).symm).trans ?_
    rw [htop]
  exact ConcreteCategory.congr_hom eq a

variable (i : F →+* K) (p : sp F ⟶ S) (z : sp K ⟶ S) (eq : spMap i ≫ p = z)

include eq in
theorem sameSupp : supp p = supp z := by
  subst z
  exact congrArg p (Subsingleton.elim (α := PrimeSpectrum F) _ _)

include eq in
theorem sameEval (h : supp p ∈ U) (hz : supp z ∈ U) (a : Γ(S,U)) :
    i ((Scheme.stalkClosedPointTo p).hom (atO U _ h a)) =
      (Scheme.stalkClosedPointTo z).hom (atO U _ hz a) := by
  subst z
  exact ConcreteCategory.congr_hom ((valueField p i h).trans (valueTop _ hz).symm) a

include eq in
theorem sameValue {M : S.Modules} (b : StalkCoordinates M) (s : Γ(M,U))
    (h : supp p ∈ U) (hz : supp z ∈ U) :
    i (OAI.NumberTheory.Vojta.value b s p h) = OAI.NumberTheory.Vojta.value b s z hz := by
  obtain ⟨V,hm,a,ha⟩ := S.presheaf.exists_germ_eq (x := supp p) (b _ (germ M s _ h))
  have hs := sameSupp i p z eq
  have hv : supp z ∈ V := hs ▸ hm
  have hd (x : S) (hx : supp p = x) (hy : x ∈ V) (hu : x ∈ U) :
      atO V x hy a = b x (germ M s x hu) := by subst x; exact ha
  exact (congrArg (fun r => i ((Scheme.stalkClosedPointTo p).hom r)) ha.symm).trans
    ((sameEval i p z eq hm hv a).trans (congrArg (Scheme.stalkClosedPointTo z).hom
      (hd _ hs hv hz)))
end Eval

section Rational
variable {f : BinaryPolynomial} {y : State f} {hn : 0 < f.totalDegree}
  {A : ModelData y hn} {L : y.G.X.Modules}
  (E : Link A L) (laws : TensorLaws L) (b : StalkCoordinates L)

theorem finiteRing (U : y.G.Y.Opens) (ha : IsAffineOpen U) (s : Γ(y.G.X,y.G.j ⁻¹ᵁ U)) :
    ∃ z : RatChart Γ(y.G.Y,U), ∀ (p : Pt y.G.π ground) (w : Primes ground) q,
      Extends E.model p w q → ∀ h : supp q ∈ U, ∃ hx : supp p.val ∈ y.G.j ⁻¹ᵁ U,
        algebraMap ground (Kv w) ((Scheme.stalkClosedPointTo p.val).hom (atO _ _ hx s)) =
          genericMap q h z := by
  obtain ⟨n,nz,a,e⟩ := denominator y.G U ha s
  obtain ⟨z,hz⟩ := atPrime U n nz a
  refine ⟨z,fun p w q he h => ?_⟩
  obtain ⟨hx,ev⟩ := squareValue E.model p w q he U h
  refine ⟨hx,mul_left_cancel₀ (Nat.cast_ne_zero.mpr nz : (n : Kv w) ≠ 0) ?_⟩
  let evp := (algebraMap ground (Kv w)).comp
    ((Scheme.stalkClosedPointTo p.val).hom.comp (atO (y.G.j ⁻¹ᵁ U) (supp p.val) hx))
  refine Eq.trans ?_ ((ev a).trans (hz w q h).1.symm)
  change (n : Kv w) * evp s = evp ((y.G.j.app U).hom a)
  erw [e,map_mul,map_natCast]

theorem complexRing (P : Seat58.Patch y.G.π L) (c : StalkCoordinates L)
    (j : ℕ) (t : Γ(tensorPow L j,⊤)) (B : PowerBasis c j) :
    ∃ z : P.R, ∀ (p : Pt y.G.π ground) (v : InfinitePlace ground) (q : P.R →+* ℂ),
      q ∈ P.K → spMap v.embedding ≫ p.val = spMap q ≫ P.i →
      ∃ (h : supp p.val ∈ P.U) (r : O (supp p.val)),
        germ _ t (supp p.val) trivial = r • germ _ (powerSec L P.s j) (supp p.val) h ∧
        v.embedding ((Scheme.stalkClosedPointTo p.val).hom r) = q z ∧
        v.embedding (OAI.NumberTheory.Vojta.value b P.s p.val h) =
          OAI.NumberTheory.Vojta.value b P.s (spMap q ≫ P.i) (P.inside _) := by
  obtain ⟨a,ha⟩ := coefficient c P.s P.frame j B t
  refine ⟨evalRing P.i P.inside a,fun p v q _ eq => ?_⟩
  let t' := spMap q ≫ P.i
  have hz : supp t' ∈ P.U := P.inside _
  have h : supp p.val ∈ P.U := (sameSupp v.embedding p.val t' eq).symm ▸ hz
  exact ⟨h,atO _ _ h a,ha _ h,
    (sameEval _ _ _ eq h hz a).trans (evalComp P.i P.inside q t' rfl hz a),
    sameValue _ _ _ eq b P.s h hz⟩

theorem planeEval {S : Scheme.{0}} (g : sp BinaryPolynomial ⟶ S) [IsOpenImmersion g]
    (p : sp ground ⟶ S) (q : BinaryPolynomial →+* ground) (hp : p = spMap q ≫ g)
    (h : supp p ∈ (patch g).val) (a : Γ(S,(patch g).val)) :
    (Scheme.stalkClosedPointTo p).hom (atO _ _ h a) = q ((onPatch g).symm a) := by
  have hi (x) : g x ∈ (patch g).val := ⟨x,trivial,rfl⟩
  refine (evalComp g hi q p hp h a).trans ?_
  exact congrArg q (ConcreteCategory.congr_hom (congrArg
    (· ≫ (Scheme.ΓSpecIso (.of BinaryPolynomial)).hom) (g.appIso_hom ⊤).symm) a)

theorem affineRead (j : ℕ) (t : Γ(tensorPow L j,⊤)) (p : Pt y.G.π ground)
    (q : BinaryPolynomial →+* ground) (hp : p.val = spMap q ≫ y.G.base.ι) :
    ∃ c : O (supp p.val), germ _ t (supp p.val) trivial =
      c • germ _ (powerSec L (restrictSection E.model E.whole.t) j) (supp p.val)
        (E.whole.inside p q hp) ∧
      (Scheme.stalkClosedPointTo p.val).hom c =
        q (readLog y A.C A.inside (E.powers laws) j t) := by
  let x := supp p.val
  have hx : x ∈ planeU y := by
    change supp p.val ∈ _
    rw [hp]
    exact ⟨_,trivial,rfl⟩
  let u : (A.C.pow j).M (planeU y) := Seat59.cut _ (planeU y)
    (((E.powers laws) j).hom.app ⊤ t)
  let a := coord y A.C A.inside j u
  have eq : (A.C.pow j).times A.C.o A.inside a = u :=
    (coord y A.C A.inside j).symm_apply_apply _
  refine ⟨atO _ _ hx a,?_,planeEval y.G.base.ι _ _ hp hx a⟩
  let B := Classical.choice (laws.powers E.e j)
  apply (B.β x).injective
  have e : atO (S := y.G.X) (planeU y) x hx a * (A.C.f A.C.o x)^j = B.β x (germ _ t x trivial) :=
    congrArg (fun v : (A.C.pow j).M (planeU y) => v.val ⟨x,hx⟩) eq
  refine e.symm.trans ?_
  erw [map_smul (B.β x),smul_eq_mul,B.pure]
  exact congrArg (fun z : O x => atO (S := y.G.X) (planeU y) x hx a * z^j) (E.baseAt _ A.plane x _).symm

def Link.equations (tr : Trace y) (P : Seat58.Archimedean y.G.π L) :
    Equations (A.charts tr (E.powers laws)) (E.transport b).atlas P E.whole where
  tensor := laws
  finite j t i := by
    let B := Classical.choice (laws.powers E.e j)
    let z := i.val
    let R := refineNet A.D
    obtain ⟨s,hs⟩ := coefficient E.e (restrictSection E.model (R.frames.t z))
      (E.baseGen _ (R.sub z)) j B t
    obtain ⟨a,ha⟩ := finiteRing E (R.U z) (R.aff z) s
    refine ⟨a,fun p w q ext h => ?_⟩
    obtain ⟨hx,eq⟩ := ha p w q ext h
    exact ⟨hx,atO _ _ hx s,hs _ hx,eq⟩
  complex j t i := complexRing b (P.P i) E.e j t (Classical.choice (laws.powers E.e j))
  affine j t p q hp := affineRead E laws j t p q hp

end Rational
end EndCharts64
end

/- clean/R27Charts64Application.lean -/
noncomputable section
namespace EndCharts64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical Blowup60
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper IntegralPlane.op
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

theorem more : Further := by
  intro f hn x hx support
  obtain ⟨y,_,a,m,pres⟩ := Successor63.produce hn x hx support
  exact ⟨y,a,m,pres⟩

def canonicalInput : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f), free y →
    Successor.valid f hn y → ∃ K, Canonical y.G.π K

variable {f : BinaryPolynomial} {y : State f} {hn : 0 < f.totalDegree}

/-- The outstanding geometric implication and tensor interface. -/
structure Geometric (A : ModelData y hn) (r : ℕ) where
  iso : logLine y.G f r ≅ A.C.L
  laws : TensorLaws (logLine y.G f r)

namespace Geometric
variable {A : ModelData y hn} {r : ℕ} (q : Geometric A r)
def frames := (Frames.logFrames y r (isoLine A.C q.iso)).choose
theorem trivialize : ∀ x, Nonempty
    (SheafOfModules.over (logLine y.G f r) (q.frames.U x) ≅ SheafOfModules.unit _) :=
  (Frames.logFrames y r (isoLine A.C q.iso)).choose_spec
def link : Link A (logLine y.G f r) := linkOfIso q.iso q.frames.basis
include q in
theorem matched (t : Trace y) :
    Nonempty (pb y.G.j A.D.L ≅ logLine y.G f r) ∧
    Nonempty (ChartSystem y.G.π (logLine y.G f r) (boundary y t) (A.a t)) :=
  ⟨⟨q.link.ident⟩,⟨A.charts t (q.link.powers q.laws)⟩⟩
end Geometric

structure Comparison (A : ModelData y hn) (r : ℕ) where
  q : Geometric A r
  gauge : Gauge y.G.π q.frames.basis
  patches : Seat58.Archimedean y.G.π (logLine y.G f r)

theorem supply {A : ModelData y hn} {t : Trace y} {r : ℕ}
    (K : y.G.X.Modules) (k : Canonical y.G.π K) (z : Comparison A r) :
    Nonempty (Remaining y (boundary y t) r) := by
  let q := z.q
  let E := q.link
  exact ⟨⟨K,k,A.a t,A.nz t _,A.charts t (E.powers q.laws),q.frames,q.trivialize,
    A.D.L,A.D.line,E.ident,E.transport q.frames.basis,z.gauge,z.patches,E.whole,
    E.equations q.laws q.frames.basis t z.patches⟩⟩

theorem pass (hy : free y) (t : Trace y) (r : ℕ)
    (hr : ∀ i, r ∉ exceptions y hy t i) : ∀ i, r ∉ three y hy i := by
  intro i
  fin_cases i
  · exact hr 0
  · exact fun h => (show r ∉ excluded y t hy from hr 1) (.inl h)
  exact hr 2

def compareWork : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (path : Successor.valid f hn y),
    let t := Classical.choice (Trace.history hn path)
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
      IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) →
      Nonempty (Comparison (realized y hn path).choose r)

def geometricWork : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (path : Successor.valid f hn y),
    let t := Classical.choice (Trace.history hn path)
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
      IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) →
      Nonempty (Geometric (realized y hn path).choose r)

theorem history (geo : geometricWork) (hy : free y) (path : Successor.valid f hn y) :
    let t := Classical.choice (Trace.history hn path)
    ∃ H : y.G.Y.Modules, IsLine H ∧
      (∃ s : Γ(H,y.G.u.opensRange), ∀ x h, Generates H s x h) ∧
      ∃ a : (boundary y t).I → Kxy, a (boundary y t).old ≠ 0 ∧
        ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
          (∃ K, Canonical y.G.π K) →
          Nonempty (pb y.G.j H ≅ logLine y.G f r) ∧
          Nonempty (ChartSystem y.G.π (logLine y.G f r) (boundary y t) a) := by
  let A := (realized y hn path).choose
  let t := Classical.choice (Trace.history hn path)
  refine ⟨A.D.L,A.D.line,⟨A.anchor,A.D.generates _ A.plane⟩,A.a t,A.nz t _,?_⟩
  rintro r hr ne ⟨K,k⟩
  obtain ⟨q⟩ := geo f hn y hy path r hr ne (selectedLog y hy r (pass hy t r hr) K k)
  exact q.matched t

theorem work (can : canonicalInput) (cmp : compareWork) : ChartWork := by
  intro f hn y hy path
  let t := Classical.choice (Trace.history hn path)
  obtain ⟨K,k⟩ := can f hn y hy path
  intro _ r hr ne
  have sel := selectedLog y hy r (pass hy t r hr) K k
  obtain ⟨q⟩ := cmp f hn y hy path r hr ne sel
  exact supply K k q

theorem atLevel (can : canonicalInput) (cmp : compareWork) (hy : free y)
    (path : Successor.valid f hn y) :
    let t := Classical.choice (Trace.history hn path)
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
      Nonempty (Charts y.G (boundary y t) f r) := by
  let t := Classical.choice (Trace.history hn path)
  intro _ r hr ne
  exact (restIff y hy _ r (pass hy t r hr)).mp (work can cmp f hn y hy path r hr ne)

theorem terminal (can : canonicalInput) (cmp : compareWork) : EndGoal :=
  endFromData (work can cmp)

def tower (can : canonicalInput) (cmp : compareWork)
    (f : BinaryPolynomial) (hn : 0 < f.totalDegree) : Tower f :=
  assemble more (terminal can cmp) f hn

theorem endCharts (can : canonicalInput) (cmp : compareWork)
    (hy : free y) (path : Successor.valid f hn y) : Nonempty (Terminal y) :=
  (tower can cmp f hn).endCharts y path hy path

theorem application (tv : Row27.TVSpec) (can : canonicalInput) (cmp : compareWork)
    (sectors : R27Smooth62.SectorWork target (sectorT more (terminal can cmp)))
    (planes : R27Smooth62.PlaneWork target (planeT more (terminal can cmp))) :
    PolynomialValues.Statement :=
  applicationAtLine tv more (work can cmp) sectors planes
end EndCharts64
end
