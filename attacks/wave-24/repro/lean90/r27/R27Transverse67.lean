import R27Initial66
import R27Step66
import R27Real66
import R27Sector66Places

/-! The second map is always distinguished from the map defined by f. -/
noncomputable section
namespace R27Transverse67
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Sector65 R27Sector66
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

section Selected
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Smooth62 R27Terminal63 R27Canonical64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

theorem tails67 : Tails :=
  R27Tail65.tails (R27Line65.exactReduction.mpr (R27Initial66.descend R27Step66.successor))

variable {f : R} (Y : Seat59.Fixed f)

def ratio (m : ℕ) (u v : Sec Y m) := inc (read Y m u) / inc (read Y m v)

theorem chartQuotient (m : ℕ) (u v : Sec Y m) (c : Y.C.E.C) :
    Y.C.E.coeff m c (Seat59.cut _ (Y.C.E.U c) u) /
      Y.C.E.coeff m c (Seat59.cut _ (Y.C.E.U c) v) = ratio Y m u v := by
  rw [Y.C.E.restriction,Y.C.E.restriction]
  rfl

theorem actualQuotient (m : ℕ) :
    ∃ B : Seat58.PowerBasis Y.C.frames.basis m,
      ∀ (p : Pt Y.G.π Seat56.ground) (q : R →+* Seat56.ground),
      p.val = spMap q ≫ Y.G.base.ι → ∀ u v : Sec Y m, q (read Y m v) ≠ 0 →
      Seat57.sectionAt B.β v p ≠ 0 ∧
      Seat57.sectionAt B.β u p / Seat57.sectionAt B.β v p = q (read Y m u) / q (read Y m v) := by
  obtain ⟨D⟩ := Y.C.equations.realize Y.inv Y.C.old Y.C.dim m
  refine ⟨D.B,fun p q hp u v nv => ?_⟩
  obtain ⟨c,nc,all⟩ := D.plane p q hp
  have ev (w : Sec Y m) : Seat57.sectionAt D.B.β w p = c^m * q (read Y m w) := by
    let _ := globals Y.G.π (tensorPow Y.bundle m)
    let e := LinearEquiv.ofInjective (Y.C.E.read m) (Y.C.E.inject m)
    have h := all (e w)
    change Seat57.sectionAt D.B.β (e.symm (e w)) p = _ at h
    rw [e.symm_apply_apply] at h
    exact h
  rw [ev,ev]
  exact ⟨mul_ne_zero (pow_ne_zero _ nc) nv,mul_div_mul_left _ _ (pow_ne_zero _ nc)⟩

theorem genericQuotient (m : ℕ) (u v : Sec Y m) (nv : read Y m v ≠ 0) (c : E f) :
    ratio Y m u v = c.val ↔ genericRead Y m u = scalar f c * genericRead Y m v := by
  have ec : toField f (scalar f c) = c.val := (toField f).commutes c
  rw [← (toField_injective f).eq_iff,map_mul,ec]
  unfold genericRead ratio
  rw [toField_j,toField_j,div_eq_iff ((map_ne_zero_iff _ inc_injective).mpr nv)]

theorem zeroPower (P : R) (p : P ∈ Y.adj.W 0) : P = MvPolynomial.C (P.coeff 0) := by
  apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro u h
  have b := (MvPolynomial.mem_restrictDegree _ P (Y.adj.D * 0)).mp (Y.adj.limit 0 p) u h
  rw [Origin62.weight]
  have := b 0
  have := b 1
  omega

theorem noGrowth {s t : ℝ} (hs : s < t) (hd : 0 < f.totalDegree)
    (ns : ¬SingleParameter (cone s t) (Row27.value (liftRat f)))
    (arc : ArcPair s t (liftRat f)) (low : Small Y) : ¬ Y.big := by
  intro big
  obtain ⟨m,hm,jump⟩ := (jumpIff Y hd hs ns arc).mpr big
  unfold Jump at jump
  dsimp only at jump
  rw [Y.adj.rank] at jump
  have le := low m hm
  nlinarith [Nat.mul_le_mul_left (2*(Y.adj.D*m+1)) hd]

structure Pair where
  m : ℕ
  pos : 0 < m
  u : Sec Y m
  v : Sec Y m
  un : read Y m u ≠ 0
  vn : read Y m v ≠ 0
  outside : ratio Y m u v ∉ IntermediateField.adjoin ℚ {inc f}
  independent : AlgebraicIndependent ℚ ![inc f,ratio Y m u v]
  closed : closedRead Y m v ≠ 0
  separates : ∀ c : ℚ, closedRead Y m u ≠ closedMap Y (MvPolynomial.C c) * closedRead Y m v

theorem extractPair (hd : 0 < f.totalDegree) (reg : Regular f) (res : ResidueCase Y)
    (nc : ¬Composed Y) : RigidPole Y ∧ Nonempty (Pair Y) := by
  obtain ⟨rigid,_⟩ := res.resolve_right fun h => nc h.1
  have pair : GenericPair Y := by
    by_contra bad
    exact nc (composedOfRankOne Y hd bad)
  obtain ⟨m,u,v,nv,tr⟩ := pair
  have nu : read Y m u ≠ 0 := fun z => tr 0 (by unfold genericRead; rw [z,map_zero,map_zero,zero_mul])
  have out : ratio Y m u v ∉ IntermediateField.adjoin ℚ {inc f} :=
    fun h => tr ⟨_,h⟩ ((genericQuotient Y m u v nv _).mp rfl)
  have pos : 0 < m := by
    by_contra! k
    have cm (w : Sec Y m) : inc (read Y m w) ∈ IntermediateField.adjoin ℚ {inc f} := by
      exact memField (v := f) (x := read Y m w) (by
        have e := zeroPower Y (read Y m w) (by rw [← Nat.eq_zero_of_le_zero k]; exact ⟨w,rfl⟩)
        rw [e]
        exact Subalgebra.algebraMap_mem _ _)
    exact out (div_mem (cm u) (cm v))
  have survive (Q : R) (mem : Q ∈ Y.adj.W m) (nz : Q ≠ 0) : closedMap Y Q ≠ 0 := by
    intro z
    obtain ⟨H,e⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp z)
    exact (rigidIff Y).mp rigid ((poleCriterion Y hd).mp
      ⟨m,H,pos,fun h => nz (by rw [e,h,mul_zero]),e ▸ mem⟩)
  refine ⟨rigid,⟨m,pos,u,v,nu,nv,out,R27Pencil59.transverse reg out,
    survive _ ⟨v,rfl⟩ nv,fun c e => ?_⟩⟩
  have d : read Y m u - MvPolynomial.C c * read Y m v ∈ Y.adj.W m := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (Y.adj.W m).sub_mem ⟨u,rfl⟩ ((Y.adj.W m).smul_mem c ⟨v,rfl⟩)
  have nz : read Y m u - MvPolynomial.C c * read Y m v ≠ 0 := by
    intro z
    apply tr (param f (Polynomial.C c))
    unfold genericRead
    rw [sub_eq_zero.mp z,map_mul,commute,baseC]
  apply survive _ d nz
  rw [map_sub,map_mul,sub_eq_zero]
  exact e

end Selected
/-! Over algebraically closed constants the divisor of a base function
modulo constants lies in degree zero. A Laurent monomial modulo constants
is represented by that divisor together with its signed exponent. -/
open Finsupp
abbrev total (F : Type) : (F →₀ ℤ) →+ ℤ := liftAddHom (fun _ => AddMonoidHom.id ℤ)
abbrev ZeroDiv (F : Type) := (total F).ker
abbrev UnitsMod (F : Type) := ↥(ZeroDiv F) × ℤ

structure Places (I F : Type) where
  above : I → F
  mult : I → ℕ
  positive : ∀ i, 0 < mult i
  val : I → UnitsMod F →+ ℤ
  pull : ∀ i (b : ZeroDiv F), val i (b,0) = mult i * b.val (above i)
  finite : ∀ x, {i | val i x ≠ 0}.Finite
  trivial : ∀ x, (∀ i, val i x = 0) → x = 0
  equations : ∀ i, ∃ x, ∀ k, val k x = if k = i then 1 else 0

namespace Places
variable {I F : Type} (D : Places I F)

def divs : UnitsMod F →+ (I →₀ ℤ) where
  toFun x := ofSupportFinite (fun i => D.val i x) (D.finite x)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; exact map_add (D.val i) x y

@[simp] theorem atDiv (x : UnitsMod F) (i : I) : D.divs x i = D.val i x := rfl

theorem divsBijective : Function.Bijective D.divs := by
  constructor
  · intro x y eq
    exact sub_eq_zero.mp (D.trivial _ fun i => by
      rw [← atDiv,map_sub,eq,sub_self,Finsupp.zero_apply])
  intro w
  induction w using Finsupp.induction with
  | zero => exact ⟨0,map_zero _⟩
  | single_add i b w _ _ ih =>
    obtain ⟨x,hx⟩ := D.equations i
    obtain ⟨y,rfl⟩ := ih
    refine ⟨b • x + y,?_⟩
    rw [map_add,map_zsmul]
    congr 1
    ext k
    by_cases h : k = i <;> simp [hx,h]

def equiv : UnitsMod F ≃+ (I →₀ ℤ) := AddEquiv.ofBijective _ D.divsBijective
def pullback : ↥(ZeroDiv F) →+ (I →₀ ℤ) :=
  D.divs.comp (AddMonoidHom.inl _ ℤ)
def exponent : (I →₀ ℤ) →+ ℤ := (AddMonoidHom.snd _ _).comp D.equiv.symm.toAddMonoidHom

theorem columnAt (b : ZeroDiv F) (i : I) :
    D.pullback b i = D.mult i * b.val (D.above i) := D.pull i b

@[simp] theorem expDiv (x : UnitsMod F) : D.exponent (D.divs x) = x.2 :=
  congrArg Prod.snd (D.equiv.symm_apply_apply x)

theorem injective : Function.Injective D.pullback :=
  fun _ _ h => congrArg Prod.fst (D.divsBijective.1 h)

theorem onto : Function.Surjective D.exponent := fun n => ⟨_,D.expDiv (0,n)⟩

theorem exactColumn : D.pullback.range = D.exponent.ker := by
  ext w
  change (∃ b, D.divs (b,0) = w) ↔ D.exponent w = 0
  obtain ⟨⟨b,n⟩,rfl⟩ := D.divsBijective.2 w
  rw [expDiv]
  exact ⟨fun ⟨_,e⟩ => (congrArg Prod.snd (D.divsBijective.1 e)).symm,
    fun e => ⟨b,by change n = 0 at e; rw [e]⟩⟩

def cokernel : ((I →₀ ℤ) ⧸ D.pullback.range) ≃+ ℤ :=
  D.exactColumn.symm ▸ QuotientAddGroup.quotientKerEquivOfSurjective D.exponent D.onto

theorem saturated (w : I →₀ ℤ) (n : ℤ) (hn : n ≠ 0) (h : n • w ∈ D.pullback.range) :
    w ∈ D.pullback.range := by
  rw [D.exactColumn,AddMonoidHom.mem_ker,map_zsmul,zsmul_eq_mul] at h
  rw [D.exactColumn,AddMonoidHom.mem_ker]
  exact (mul_eq_zero.mp h).resolve_left hn

def diff (a b : F) : ZeroDiv F :=
  ⟨single a 1 - single b 1,by rw [AddMonoidHom.mem_ker,map_sub,liftAddHom_apply_single,liftAddHom_apply_single,sub_self]⟩

theorem omission {a b : F} (ha : ∀ i, D.above i ≠ a) (hb : ∀ i, D.above i ≠ b) : a = b := by
  have z : diff a b = 0 := D.injective (by
    ext i
    simp [columnAt,diff,(ha i).symm,(hb i).symm])
  by_contra ne
  have e := congrArg (fun d : ZeroDiv F => d.val a) z
  simp [diff,Ne.symm ne] at e

theorem supported (sur : Function.Surjective D.above) (a : F) (w : I →₀ ℤ)
    (loc : ∀ i, D.above i ≠ a → w i = 0) (hz : D.exponent w = 0) : w = 0 := by
  obtain ⟨b,rfl⟩ := (show w ∈ D.pullback.range from by rwa [D.exactColumn,AddMonoidHom.mem_ker])
  have eq : b.val = single a (b.val a) := by
    ext t
    by_cases h : t = a
    · simp [h]
    obtain ⟨i,rfl⟩ := sur t
    have pos : (D.mult i : ℤ) ≠ 0 := by exact_mod_cast (D.positive i).ne'
    simp [Ne.symm h]
    exact (mul_eq_zero.mp ((D.columnAt b i).symm.trans (loc i h))).resolve_left pos
  have e : total F b.val = 0 := b.property
  rw [eq,liftAddHom_apply_single] at e
  change b.val a = 0 at e
  have z : b = 0 := Subtype.ext (by rw [eq,e,single_zero]; rfl)
  rw [z,map_zero]

theorem oneComponent (sur : Function.Surjective D.above) : Function.Injective D.above := by
  intro i j eq
  by_contra ne
  let u : I →₀ ℤ := single i 1
  let v : I →₀ ℤ := single j 1
  have ni : D.exponent u ≠ 0 := by
    intro z
    have e := D.supported sur (D.above i) u (fun k hk => by
      have t : i ≠ k := fun h => hk (congrArg D.above h.symm)
      simp [u,t]) z
    simp [u] at e
  have h := D.supported sur (D.above i) (D.exponent u • v - D.exponent v • u) (by
    intro k hk
    have a : i ≠ k := fun h => hk (congrArg D.above h.symm)
    have b : j ≠ k := fun h => hk ((congrArg D.above h.symm).trans eq.symm)
    simp [u,v,a,b]) (by simp [mul_comm])
  have e := congrArg (fun w : I →₀ ℤ => w j) h
  apply ni
  simpa [u,v,single_apply,ne] using e

/-- At the unique omitted point, split off the pole of each simple base divisor. -/
def readings (a : F) (miss : ∀ i, D.above i ≠ a) :
    Readings I {t : F // t ≠ a} ↥(ZeroDiv F) where
  base i := ⟨D.above i,miss i⟩
  mult := D.mult
  pos := D.positive
  factor i := (D.equations i).choose
  atPrime := D.val
  atValue t := (Finsupp.applyAddHom t.val).comp (ZeroDiv F).subtype
  whole t := diff t.val a
  simple t u := by
    change (single u.val (1:ℤ) - single a 1 : F →₀ ℤ) t.val = _
    simp only [Finsupp.sub_apply,single_apply,Ne.symm t.property,↓reduceIte,sub_zero]
    rw [eq_comm (a := u.val),Subtype.val_inj]
  pull := D.pull
  delta i j := (D.equations j).choose_spec i
  finite := D.finite
  constant x hx := congrArg Prod.snd (D.trivial x hx)

theorem omitted (a : F) (miss : ∀ i, D.above i ≠ a) :
    ∃ i j, j ≠ i ∧ D.above j = D.above i ∧ Nat.Coprime (D.mult i) (D.mult j) ∧
      (∀ k, D.above k = D.above i → k = i ∨ k = j) ∧
      ∀ k, D.above k ≠ D.above i → D.mult k = 1 ∧ ∀ l, D.above l = D.above k → l = k := by
  obtain ⟨i,j,ne,h,c,t,o⟩ := vertical (orders (D.readings a miss))
  exact ⟨i,j,ne,congrArg Subtype.val h,c,fun k e => t k (Subtype.ext e),fun k e =>
    ⟨(o k (fun q => e (congrArg Subtype.val q))).1,fun l g =>
    (o k (fun q => e (congrArg Subtype.val q))).2 l (Subtype.ext g)⟩⟩

end Places

open Polynomial

/-! Descent of an affine coordinate. A rational inverse is used solely to
force degree one. Integrality in the fibre variable is needed first. -/
section Descent
abbrev kinc := algebraMap L[X] Kt
abbrev extQ := algebraMap ℚ L
abbrev embedQ := kinc.comp (mapRingHom extQ)
theorem embedQinj : Function.Injective embedQ :=
  (RatFunc.algebraMap_injective L).comp (Polynomial.map_injective extQ extQ.injective)
def baseExt : T →+* Kt := IsFractionRing.lift embedQinj
theorem baseExtEq (p : ℚ[X]) : baseExt (rationalInc p) = kinc (p.map extQ) :=
  IsFractionRing.lift_algebraMap embedQinj p

abbrev Gal := L ≃ₐ[ℚ] L
abbrev aut (σ : Gal) := σ.toRingEquiv.toRingHom
theorem autoInj (σ : Gal) : Function.Injective (kinc.comp (mapRingHom (aut σ))) :=
  (RatFunc.algebraMap_injective L).comp (Polynomial.map_injective _ σ.injective)
def autoK (σ : Gal) : Kt →+* Kt := IsFractionRing.lift (autoInj σ)
theorem autoEq (σ : Gal) (p : L[X]) : autoK σ (kinc p) = kinc (p.map (aut σ)) :=
  IsFractionRing.lift_algebraMap (autoInj σ) p

theorem liftPoly {U V : Type} [Field U] [Field V] (ι : U →+* V) (P : V[X])
    (h : ∀ n, ∃ c, ι c = P.coeff n) : ∃ Q : U[X], Q.map ι = P := by
  choose c hc using h
  refine ⟨∑ n ∈ P.support, C (c n) * X ^ n,?_⟩
  ext n
  rw [coeff_map,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,apply_ite ι,hc,map_zero]
  split
  · rfl
  next hn => exact (not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hn)).symm

theorem fixedPoly (p : L[X]) (h : ∀ σ : Gal, p.map (aut σ) = p) :
    ∃ q : ℚ[X], q.map extQ = p := by
  apply liftPoly
  intro n
  apply IntermediateField.mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro σ
  exact (coeff_map (p := p) (aut σ) n).symm.trans (congrArg (fun r : L[X] => r.coeff n) (h σ))

theorem fixedFraction (z : Kt) (hz : ∀ σ : Gal, autoK σ z = z) :
    ∃ x : T, baseExt x = z := by
  have both (σ : Gal) : z.denom.map (aut σ) = z.denom ∧ z.num.map (aut σ) = z.num := by
    have e : kinc (z.num.map (aut σ)) / kinc (z.denom.map (aut σ)) =
        kinc z.num / kinc z.denom := by
      rw [← autoEq,← autoEq,← map_div₀,RatFunc.num_div_denom,hz]
    have dn := RatFunc.algebraMap_ne_zero z.denom_ne_zero
    have dσ := RatFunc.algebraMap_ne_zero ((z.monic_denom.map (aut σ)).ne_zero)
    have rel : z.num.map (aut σ) * z.denom = z.num * z.denom.map (aut σ) :=
      RatFunc.algebraMap_injective L (by rw [map_mul,map_mul]; exact (div_eq_div_iff dσ dn).mp e)
    have dv : z.denom ∣ z.denom.map (aut σ) :=
      z.isCoprime_num_denom.symm.dvd_of_dvd_mul_left ⟨_,rel.symm.trans (mul_comm _ _)⟩
    have fix := eq_of_monic_of_dvd_of_natDegree_le z.monic_denom
      (z.monic_denom.map (aut σ)) dv natDegree_map_le
    rw [fix] at rel
    exact ⟨fix,mul_right_cancel₀ z.denom_ne_zero rel⟩
  obtain ⟨p,hp⟩ := fixedPoly z.num fun σ => (both σ).2
  obtain ⟨q,hq⟩ := fixedPoly z.denom fun σ => (both σ).1
  exact ⟨rationalInc p / rationalInc q,by
    rw [map_div₀,baseExtEq,baseExtEq,hp,hq,RatFunc.num_div_denom]⟩

structure AffineChart (v : R) where
  φ : A →+* Kt[X]
  inj : Function.Injective φ
  base : ∀ p : L[X], φ (pol v p) = C (kinc p)

def Recovers (P : Kt[X]) : Prop :=
  ∃ a b : Kt[X], b.comp P ≠ 0 ∧ a.comp P = X * b.comp P

theorem degreeOne {P : Kt[X]} (recov : Recovers P) : P.natDegree = 1 := by
  obtain ⟨a,b,hb,eq⟩ := recov
  have deg := congrArg natDegree eq
  rw [natDegree_mul X_ne_zero hb,natDegree_X,natDegree_comp,natDegree_comp] at deg
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr
    (show P.natDegree ∣ 1 + b.natDegree * P.natDegree by rw [← deg]; exact dvd_mul_left _ _))

namespace AffineChart
variable {v : R} (D : AffineChart v)

theorem replace (u : A) (deg : (D.φ u).natDegree = 1) :
    ∃ H : AffineChart v, H.φ u = X := by
  let P := D.φ u
  have dn : P ≠ 0 := fun e => by change P.natDegree = 1 at deg; simp [e] at deg
  have f := eq_X_add_C_of_degree_eq_one
    (show P.degree = 1 by rw [degree_eq_natDegree dn,deg]; rfl)
  let Q := C P.leadingCoeff⁻¹ * (X - C (P.coeff 0))
  have e : P.comp Q = X := by
    conv => lhs; arg 1; rw [f]
    rw [add_comp,mul_comp,C_comp,X_comp,C_comp]
    unfold Q
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr dn),map_one,one_mul,
      sub_add_cancel]
  have b : Q.comp P = X := by
    unfold Q
    rw [mul_comp,C_comp,sub_comp,X_comp,C_comp]
    conv => lhs; arg 2; lhs; rw [f]
    rw [add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr dn),
      map_one,one_mul]
  have inj : Function.Injective (compRingHom Q) := by
    intro p q h
    have g := congrArg (fun r : Kt[X] => r.comp P) (show p.comp Q = q.comp Q from h)
    rwa [comp_assoc,comp_assoc,b,comp_X,comp_X] at g
  exact ⟨⟨(compRingHom Q).comp D.φ,inj.comp D.inj,fun p => by
    change (D.φ (pol v p)).comp Q = _
    rw [D.base,C_comp]⟩,e⟩

theorem actBase (σ : Gal) (p : L[X]) :
    act σ (pol v p) = pol v (p.map (aut σ)) := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq => rw [map_add,map_add,ip,iq,Polynomial.map_add,map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
      Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,map_mul,map_pow]
    simp only [pol,coe_eval₂RingHom,eval₂_C,eval₂_X,actRational]
    exact congrArg (· * extend L v ^ n) (MvPolynomial.map_C _ _)

/-- Two readings with the same base values and image of a chosen generator
agree on the plane. The rescaling r is common to both sides of the identity. -/
theorem unique (w : A) (hw : D.φ w = X) (α β : A →+* Kt[X])
    (baseEq : ∀ p : L[X], α (pol v p) = β (pol v p)) (eq : α w = β w)
    (units : ∀ d : L[X], d ≠ 0 → β (pol v d) ≠ 0) (x : A) : α x = β x := by
  have clear (P : Kt[X]) : ∃ (d : L[X]) (y : A), d ≠ 0 ∧
      D.φ y = C (kinc d) * P ∧ α y = β y := by
    induction P using Polynomial.induction_on' with
    | add p q ip iq =>
      obtain ⟨d,y,nd,yd,ey⟩ := ip
      obtain ⟨e,z,ne,ze,ez⟩ := iq
      refine ⟨d*e,pol v e*y + pol v d*z,mul_ne_zero nd ne,?_,?_⟩
      · rw [map_add,map_mul,map_mul,D.base,D.base,yd,ze,map_mul,map_mul]
        ring
      · rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,baseEq,baseEq,ey,ez]
    | monomial n a =>
      refine ⟨a.denom,pol v a.num * w^n,a.denom_ne_zero,?_,?_⟩
      · have h : kinc a.num = kinc a.denom * a :=
          ((div_eq_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp
            (RatFunc.num_div_denom a)).trans (mul_comm _ _)
        rw [map_mul,map_pow,hw,D.base,h,map_mul,mul_assoc,C_mul_X_pow_eq_monomial]
      · rw [map_mul,map_mul,map_pow,map_pow,baseEq,eq]
  obtain ⟨d,y,nd,hy,ey⟩ := clear (D.φ x)
  have h : y = pol v d * x := D.inj (by rw [map_mul,D.base,hy])
  rw [h,map_mul,map_mul,baseEq] at ey
  exact mul_left_cancel₀ (units d nd) ey

theorem fixedImage {u : R} (hu : D.φ (extend L u) = X) (x : R) (σ : Gal) :
    (D.φ (extend L x)).map (autoK σ) = D.φ (extend L x) := by
  let α := (mapRingHom (autoK σ)).comp D.φ
  let β := D.φ.comp (act σ)
  have b (p : L[X]) : β (pol v p) = C (kinc (p.map (aut σ))) := by
    rw [show β (pol v p) = D.φ (act σ (pol v p)) from rfl,actBase,D.base]
  have h := D.unique (extend L u) hu α β (by
    intro p
    change (D.φ (pol v p)).map (autoK σ) = _
    rw [b,D.base,map_C,autoEq]) (by
      change (D.φ (extend L u)).map (autoK σ) = D.φ (act σ (extend L u))
      rw [actRational,hu,map_X]) (by
    intro d nd
    rw [b]
    exact C_ne_zero.mpr (RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff (aut σ).injective).mpr nd))) (extend L x)
  exact h.trans (congrArg D.φ (actRational σ x))

theorem descend {u : R} (hu : D.φ (extend L u) = X) : Coordinate v u := by
  let k := mapRingHom baseExt
  have ki : Function.Injective k := Polynomial.map_injective _ baseExt.injective
  let e := RingEquiv.ofLeftInverse (f := k) (Function.leftInverse_invFun ki)
  let g := D.φ.comp (extend L)
  have inside (x : R) : g x ∈ k.range := by
    change ∃ q : T[X], q.map baseExt = D.φ (extend L x)
    apply liftPoly
    intro n
    apply fixedFraction
    intro σ
    exact (coeff_map (p := D.φ (extend L x)) (autoK σ) n).symm.trans
      (congrArg (fun p : Kt[X] => p.coeff n) (D.fixedImage hu x σ))
  let φ := e.symm.toRingHom.comp (g.codRestrict k.range inside)
  have applyK (x : R) : k (φ x) = D.φ (extend L x) :=
    congrArg Subtype.val (e.apply_symm_apply ((g.codRestrict k.range inside) x))
  refine ⟨φ,fun x y h => MvPolynomial.map_injective _ extQ.injective (D.inj
    ((applyK x).symm.trans ((congrArg k h).trans (applyK y)))),fun p => ki ?_,ki ?_⟩
  · rw [applyK]
    have eq : extend L (atBase v p) = pol v (p.map extQ) := by
      induction p using Polynomial.induction_on' with
      | add p q ip iq => rw [map_add,map_add,ip,iq,Polynomial.map_add,map_add]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,baseX,baseC,map_mul,map_pow]
        simp [pol,extend,extQ]
    rw [eq,D.base]
    change _ = Polynomial.map baseExt (C (rationalInc p))
    rw [map_C,baseExtEq]
  rw [applyK,hu]
  exact (map_X baseExt).symm

theorem companion {u : R} (r : Recovers (D.φ (extend L u))) :
    Coordinate v u ∧ ∃ d : ℚ[X], d ≠ 0 ∧ Generates v u d := by
  obtain ⟨H,h⟩ := D.replace _ (degreeOne r)
  have e := H.descend h
  exact ⟨e,(R27Pencil59.generate e).2⟩

end AffineChart
end Descent

section GenericLine
open scoped nonZeroDivisors

/-- This is the original generic affine ring, with its actual E f algebra. -/
theorem lineFibre {f u : R} (coord : Coordinate f u) :
    Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f)) := by
  have tr := nonconstant (R27Pencil59.generate coord).1
  obtain ⟨φ,inj,b,e⟩ := coord
  have frac := parameterFraction tr
  let ρ := IsLocalization.algEquiv ℚ[X]⁰ T (E f)
  let k := Polynomial.mapEquiv ρ.toRingEquiv
  let g := k.toRingHom.comp φ
  have base (p : ℚ[X]) : g (atBase f p) = C (param f p) := by
    change (φ (atBase f p)).map ρ.toRingEquiv.toRingHom = _
    rw [b,map_C]
    exact congrArg C (ρ.commutes p)
  have units : ∀ y : S f, IsUnit (g y.val) := by
    rintro ⟨y,hy⟩
    rw [← mappedDenominators tr] at hy
    obtain ⟨p,hp,rfl⟩ := hy
    rw [base]
    have i := (RingHom.injective_iff_ker_eq_bot _).mpr (parameterKer tr).2
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ i).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hp))).map _
  let h : FibreRing f →+* Polynomial (E f) := IsLocalization.lift units
  have hj (x : R) : h (j f x) = g x := IsLocalization.lift_eq units x
  have hc : h.comp (scalar f) = C := by
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    apply RingHom.ext
    intro p
    change h (scalar f (param f p)) = C (param f p)
    rw [commute,hj,base]
  let l : FibreRing f →ₐ[E f] Polynomial (E f) :=
    { h with commutes' := fun a => DFunLike.congr_fun hc a }
  have hi : Function.Injective h := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := S f) _ h
    intro x hx
    change h (j f x) = 0 at hx
    rw [hj] at hx
    have gi : Function.Injective g := k.injective.comp inj
    rw [gi (hx.trans (map_zero g).symm),map_zero]
  refine ⟨AlgEquiv.ofBijective l ⟨hi,?_⟩⟩
  intro P
  induction P using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact ⟨x+y,map_add _ _ _⟩
  | monomial n a =>
    refine ⟨scalar f a * j f u ^ n,?_⟩
    change h _ = _
    have hu : h (j f u) = X := by
      rw [hj]
      change (φ u).map _ = _
      rw [e,map_X]
    rw [map_mul,map_pow,hu,show h (scalar f a) = C a from DFunLike.congr_fun hc a,
      C_mul_X_pow_eq_monomial]

end GenericLine


/-- Geometric embedding input only. No rational choice of a companion is made. -/
def GeometricAxis (v : R) : Prop := ∃ (D : AffineChart v) (w : A), D.φ w = X

namespace AffineChart
variable {v : R} (D : AffineChart v) {w : A}

theorem coeff (c : L) : D.φ (MvPolynomial.C c) = C (kinc (C c)) := by
  simpa [pol] using D.base (C c)

theorem conjugate (hw : D.φ w = X) (σ : Gal) (x : A) :
    D.φ (act σ x) = ((D.φ x).map (autoK σ)).comp (D.φ (act σ w)) := by
  let α := (compRingHom (D.φ (act σ w))).comp ((mapRingHom (autoK σ)).comp D.φ)
  let β := D.φ.comp (act σ)
  have b (p : L[X]) : β (pol v p) = C (kinc (p.map (aut σ))) := by
    rw [show β (pol v p) = D.φ (act σ (pol v p)) from rfl,actBase,D.base]
  symm
  apply D.unique w hw α β
  · intro p
    change ((D.φ (pol v p)).map (autoK σ)).comp _ = _
    rw [b,D.base,map_C,autoEq,C_comp]
  · change ((D.φ w).map (autoK σ)).comp _ = _
    rw [hw,map_X,X_comp]; rfl
  intro d nd
  rw [b]
  exact C_ne_zero.mpr (RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff (aut σ).injective).mpr nd))

theorem conjugateDegree (hw : D.φ w = X) (σ : Gal) (x : A) :
    (D.φ (act σ x)).natDegree = (D.φ x).natDegree := by
  have eq : act σ (act σ.symm w) = w :=
    (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv).apply_symm_apply w
  have e := congrArg natDegree (D.conjugate hw σ (act σ.symm w))
  rw [eq,hw,natDegree_X,natDegree_comp] at e
  have one := Nat.eq_one_of_dvd_one (show (D.φ (act σ w)).natDegree ∣ 1 by
    rw [e]; exact dvd_mul_left _ _)
  rw [D.conjugate hw,natDegree_comp,one,mul_one,natDegree_map]

/-- Minimize finite plane support among degree-one images. Eliminating
any one coefficient annihilates the linear term. Thus every coefficient
has the same conjugation ratio. -/
theorem rationalLinear (hw : D.φ w = X) : ∃ u : R, (D.φ (extend L u)).natDegree = 1 := by
  have ex : ∃ n : ℕ, ∃ p : A, p.support.card = n ∧ (D.φ p).natDegree = 1 :=
    ⟨_,w,rfl,by rw [hw,natDegree_X]⟩
  obtain ⟨p,size,deg⟩ := Nat.find_spec ex
  have pn : p ≠ 0 := fun h => by simp [h] at deg
  obtain ⟨i,hi⟩ := MvPolynomial.support_nonempty.mpr pn
  have nz := MvPolynomial.mem_support_iff.mp hi
  let t := (p.coeff i)⁻¹
  let y := MvPolynomial.C t * p
  have fixed (σ : Gal) : act σ y = y := by
    let q := act σ p
    let a := fun n => q.coeff n / p.coeff n
    have d : (D.φ q).natDegree = 1 := (D.conjugateDegree hw σ p).trans deg
    have lead (n : Fin 2 →₀ ℕ) (hn : n ∈ p.support) :
        (D.φ q).coeff 1 = kinc (C (a n)) * (D.φ p).coeff 1 := by
      let r := q - MvPolynomial.C (a n) * p
      have smaller : r.support ⊂ p.support := by
        constructor
        · intro j hj
          by_contra h
          have z := not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr h)
          apply MvPolynomial.mem_support_iff.mp hj
          simp [r,q,act,MvPolynomial.coeff_map,z]
        · intro h
          apply MvPolynomial.mem_support_iff.mp (h hn)
          rw [show r = _ from rfl,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,
            div_mul_cancel₀ _ (MvPolynomial.mem_support_iff.mp hn),sub_self]
      have le : (D.φ r).natDegree ≤ 1 := by
        rw [show r = q - MvPolynomial.C (a n) * p from rfl,map_sub,map_mul,D.coeff]
        apply (natDegree_sub_le _ _).trans
        apply max_le d.le
        exact (natDegree_mul_le).trans (by simp [deg])
      have ne : (D.φ r).natDegree ≠ 1 := fun e =>
        (Finset.card_lt_card smaller).not_ge (size.le.trans (Nat.find_min' ex ⟨r,rfl,e⟩))
      have z := coeff_eq_zero_of_natDegree_lt (show (D.φ r).natDegree < 1 by omega)
      unfold r at z
      rw [map_sub,map_mul,D.coeff,coeff_sub,coeff_C_mul,sub_eq_zero] at z
      exact z
    have ln : (D.φ p).coeff 1 ≠ 0 := by
      rw [← deg]; exact leadingCoeff_ne_zero.mpr (fun z => by simp [z] at deg)
    have eq : q = MvPolynomial.C (a i) * p := by
      ext n
      rw [MvPolynomial.coeff_C_mul]
      by_cases h : n ∈ p.support
      · have e := mul_right_cancel₀ ln ((lead n h).symm.trans (lead i hi))
        have hn := C_injective (RatFunc.algebraMap_injective L e)
        rw [← hn]
        exact (div_mul_cancel₀ _ (MvPolynomial.mem_support_iff.mp h)).symm
      have z := not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr h)
      simp [q,act,MvPolynomial.coeff_map,z]
    have c : aut σ t * a i = t := by
      have n := (map_ne_zero (aut σ)).mpr nz
      unfold a q act t
      rw [MvPolynomial.coeff_map,map_inv₀,div_eq_mul_inv,← mul_assoc,
        inv_mul_cancel₀ n,one_mul]
    change act σ (MvPolynomial.C t * p) = _
    rw [map_mul,show act σ p = _ from eq,← mul_assoc]
    rw [show act σ (MvPolynomial.C t) = MvPolynomial.C (aut σ t) from MvPolynomial.map_C _ _]
    rw [← map_mul,c]
  obtain ⟨u,hu⟩ := fixedPolynomial y fixed
  refine ⟨u,?_⟩
  rw [hu,show y = _ from rfl,map_mul,D.coeff,natDegree_C_mul
    (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr (inv_ne_zero nz)))]
  exact deg

end AffineChart

theorem axisRuling {v : R} (axis : GeometricAxis v) : Ruled v := by
  obtain ⟨D,w,h⟩ := axis
  obtain ⟨u,deg⟩ := D.rationalLinear h
  obtain ⟨H,e⟩ := D.replace _ deg
  exact Or.inl (lineFibre (H.descend e))

/-- An embedded affine line, described over the algebraic closure by its
coordinate ring. -/
def Embedded (p : A) : Prop :=
  ∃ e : A →+* L[X], Function.Surjective e ∧ (∀ a : L, e (MvPolynomial.C a) = C a) ∧
    ∀ x, e x = 0 ↔ p ∣ x

theorem changeEquation {p q : A} (a : Associated p q) (line : Embedded p) : Embedded q := by
  obtain ⟨e,s,c,k⟩ := line
  exact ⟨e,s,c,fun x => (k x).trans ⟨dvd_trans a.symm.dvd,dvd_trans a.dvd⟩⟩

/-- The remaining affine-line embedding theorem. The coordinate on the
generic leaf and the generator need only exist over algebraic constants. -/
def EmbeddingTheorem : Prop := ∀ (v : R) (b : ℚ),
  Embedded (level v (extQ b)) → GeometricAxis v

theorem scalarOnLine {p g : A} (line : Embedded p) (comax : IsCoprime p g) :
    ∃ a : L, p ∣ g - MvPolynomial.C a := by
  obtain ⟨e,_,c,k⟩ := line
  obtain ⟨u,v,h⟩ := comax
  have ev := congrArg e h
  rw [map_add,map_mul,map_mul,(k _).mpr dvd_rfl,mul_zero,zero_add,map_one] at ev
  obtain ⟨a,_,eq⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_one (show e g ∣ 1 from ⟨_,ev.symm.trans (mul_comm _ _)⟩))
  exact ⟨a,(k _).mp (by rw [map_sub,c,eq,sub_self])⟩

/-- Normalize a Galois-stable prime ideal at a nonzero coefficient. -/
theorem equationDescent {p : A} (hp : Prime p) (fixed : ∀ σ : Gal, Associated p (act σ p)) :
    ∃ q : R, Associated p (extend L q) := by
  obtain ⟨i,hi⟩ := MvPolynomial.support_nonempty.mpr hp.ne_zero
  have nz := MvPolynomial.mem_support_iff.mp hi
  let r := MvPolynomial.C (p.coeff i)⁻¹ * p
  have ri : r.coeff i = 1 := by rw [show r = _ from rfl,MvPolynomial.coeff_C_mul,inv_mul_cancel₀ nz]
  have a : Associated p r := by
    have u := (isUnit_iff_ne_zero.mpr (inv_ne_zero nz)).map (MvPolynomial.C (σ := Fin 2))
    exact ⟨u.unit,mul_comm _ _⟩
  have eq (σ : Gal) : act σ r = r := by
    have b := a.symm.trans ((fixed σ).trans (Associated.map (act σ) a))
    have ci : (act σ r).coeff i = 1 := by rw [act,MvPolynomial.coeff_map,ri,map_one]
    obtain ⟨u,hu⟩ := b
    obtain ⟨d,_,hd⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    rw [hd,mul_comm] at hu
    rw [← hu,MvPolynomial.coeff_C_mul,ri,mul_one] at ci
    rw [← hu,ci,map_one,one_mul]
  obtain ⟨q,hq⟩ := fixedPolynomial r eq
  exact ⟨q,by rwa [hq]⟩

theorem rationalTranslate {f : R} {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (ams : EmbeddingTheorem) {p : A} (hp : Prime p) (line : Embedded p)
    (fixed : ∀ σ : Gal, Associated p (act σ p))
    (constant : ∃ a : L, p ∣ level f a) : Ruled f := by
  obtain ⟨q,hq⟩ := equationDescent hp fixed
  obtain ⟨a,ha⟩ := constant
  have dv : extend L (q - MvPolynomial.C (0:ℚ)) ∣ extend L f - MvPolynomial.C a := by
    rw [map_zero,sub_zero]
    exact dvd_trans hq.symm.dvd ha
  obtain ⟨b,db⟩ := projectResidue q f 0 a dv
  rw [map_zero,sub_zero] at db
  have nq : ¬ IsUnit q := fun u => hp.not_isUnit (hq.isUnit_iff.mpr (u.map _))
  obtain ⟨y,e⟩ := db
  have u := ((primeLevel hs arc b).irreducible.isUnit_or_isUnit e).resolve_left nq
  have rel : Associated q (f - MvPolynomial.C b) := ⟨u.unit,e.symm⟩
  apply axisRuling
  apply ams f b
  have rel' := hq.trans (Associated.map (extend L) rel)
  rw [map_sub,show extend L (MvPolynomial.C b) = MvPolynomial.C (extQ b) from
    MvPolynomial.map_C _ _] at rel'
  exact changeEquation rel' line


/-! Direct Euler bound. Each indexed normalization is a projective line
minus a nonempty finite set. The loss counts identifications. Smooth
two-puncture terms vanish outside the finite sum. -/
structure Euler {I : Type} (eqn : I → A) where
  holes : I → ℕ
  pos : ∀ i, 0 < holes i
  affine : ∀ i, holes i = 1 → Embedded (eqn i)
  bad : Finset I
  general : ∀ i, i ∉ bad → holes i = 2
  loss : ℕ
  formula : (∑ i ∈ bad, (2 - (holes i : ℤ))) = 1 + loss

namespace Euler
variable {I : Type} {eqn : I → A} (Q : Euler eqn)

theorem existsLine : ∃ i, Q.holes i = 1 := by
  by_contra! h
  have z : (∑ i ∈ Q.bad, (2 - (Q.holes i : ℤ))) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by have := Q.pos i; have := h i; omega
  rw [Q.formula] at z
  omega

theorem uniqueLine (smooth : Q.loss = 0) (cap : ∀ i, Q.holes i ≤ 2) :
    ∃! i, Q.holes i = 1 := by
  obtain ⟨i,hi⟩ := Q.existsLine
  refine ⟨i,hi,fun j hj => ?_⟩
  by_contra ne
  have mem (k : I) (h : Q.holes k = 1) : k ∈ Q.bad := by
    by_contra n
    have := Q.general k n
    omega
  have s : ({j,i} : Finset I) ⊆ Q.bad := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact mem _ hj
    rw [Finset.mem_singleton.mp h]
    exact mem _ hi
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => 2 - (Q.holes k : ℤ)) s
    (fun k _ _ => by have := cap k; omega)
  rw [Finset.sum_pair ne,Q.formula,hi,hj,smooth] at h
  norm_num at h

end Euler

/-- A boundary branch or direct puncture assigned to one of the two
horizontal sections. Distinct missing points must use different sections. -/
structure OntoPencil (g : R) where
  I : Type
  F : Type
  D : Places I F
  onto : Function.Surjective D.above
  eqn : I → A
  prime : ∀ i, Prime (eqn i)
  disjoint : ∀ i j, D.above i ≠ D.above j → IsCoprime (eqn i) (eqn j)
  marked : ∃ i, Associated (eqn i) (extend L g)
  euler : Euler eqn
  smooth : Function.Injective D.above → euler.loss = 0
  attach : Function.Injective D.above → ∀ i, Nonempty (Fin (euler.holes i) ↪ Fin 2)
  conjugate : ∀ (σ : Gal) i, ∃ j, Associated (eqn j) (act σ (eqn i)) ∧
    euler.holes j = euler.holes i

theorem ontoRuling {f : R} {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (ams : EmbeddingTheorem) (r : ℕ) (P : OntoPencil (f - (r : R))) : Ruled f := by
  have one := P.D.oneComponent P.onto
  obtain ⟨i,hi,only⟩ := P.euler.uniqueLine (P.smooth one) (fun k => by
    obtain ⟨e⟩ := P.attach one k
    simpa using Fintype.card_le_of_injective e e.injective)
  have line := P.euler.affine i hi
  apply rationalTranslate hs arc ams (P.prime i) line
  · intro σ
    obtain ⟨j,hj,eq⟩ := P.conjugate σ i
    rwa [only j (eq.trans hi)] at hj
  obtain ⟨j,hj⟩ := P.marked
  by_cases e : i = j
  · subst j
    exact ⟨(r : L),by simpa [level] using hj.dvd⟩
  have co := (P.disjoint i j (fun h => e (one h))).of_isCoprime_of_dvd_right hj.symm.dvd
  obtain ⟨a,dv⟩ := scalarOnLine line co
  refine ⟨(r : L)+a,?_⟩
  rw [level,map_add,map_natCast,← sub_sub,← map_natCast (extend L),← map_sub]
  exact dv


namespace Omitted
open LaurentChart
attribute [local instance] LaurentChart.normPlane
variable {v g : R} (D : LaurentChart v)

def AllOther (i : Component v) : Prop :=
  ∀ k : Component v, below k ≠ below i → Associated k.val (level v (below k))

structure Double (i j : Component v) : Prop where
  distinct : j ≠ i
  same : below j = below i
  coprime : Nat.Coprime (mult i) (mult j)
  only : ∀ k : Component v, below k = below i → k = i ∨ k = j
  special : Associated (i.val ^ mult i * j.val ^ mult j) (level v (below i))
  ordinary : AllOther i
  rational : ∃ b : ℚ, extQ b = below i

theorem force (i : Component v) (moving : (D.readings.factor i).2 ≠ 0) :
    ∃ j, Double i j := by
  let B := orders D.readings
  obtain ⟨j,hj,ne⟩ := neighbour B i moving
  have two (k) (eq : B.base k = B.base i) : k = i ∨ k = j := by
    by_cases z : B.ord k = 0
    · exact Or.inl ((inactive B k z).2 i eq.symm).symm
    exact onlyTwo B moving hj ne k z
  have other (k) (miss : B.base k ≠ B.base i) :
      B.mult k = 1 ∧ ∀ l, B.base l = B.base k → l = k := by
    apply inactive
    by_contra hn
    rcases onlyTwo B moving hj ne k hn with rfl|rfl
    · exact miss rfl
    exact miss hj
  have supp : parts v (below i) = {i,j} := by
    ext k
    rw [memParts,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨two k,fun e => e.elim (fun t => congrArg below t) (fun t => (congrArg below t).trans hj)⟩
  have pair := D.prodParts (below i)
  rw [supp,Finset.prod_pair ne.symm] at pair
  have ord : AllOther i := by
    intro k miss
    obtain ⟨one,un⟩ := other k miss
    have s : parts v (below k) = {k} := by
      ext l
      rw [memParts,Finset.mem_singleton]
      exact ⟨un _,congrArg below⟩
    have a := D.prodParts (below k)
    change mult k = 1 at one
    rwa [s,Finset.prod_singleton,one,pow_one] at a
  have away (a : L) (ha : a ≠ below i) : Prime (level v a) := by
    obtain ⟨k,rfl⟩ := D.above a
    exact (ord k ha).prime (prime k)
  have dbl : doubleSupport v (below i) (mult i) (mult j) :=
    ⟨_,_,prime i,prime j,D.components.distinct i j ne,pair⟩
  exact ⟨j,ne,hj,primitivePair B hj ne two,two,pair,ord,
    doubleValue dbl (fun _ => uniqueValue (positive i) (positive j) away)⟩

theorem companionFixed {i j : Component v} (S : Double i j)
    (gi : Associated i.val (extend L g)) (σ : Gal) : Associated j.val (act σ j.val) := by
  obtain ⟨b,hb⟩ := S.rational
  have fix : act σ (level v (below i)) = level v (below i) := by
    have a : level v (below i) = extend L (v - MvPolynomial.C b) := by
      rw [level,← hb,map_sub,show extend L (MvPolynomial.C b) = MvPolynomial.C (extQ b) from
        MvPolynomial.map_C _ _]
    rw [a,actRational]
  have dv : act σ j.val ∣ i.val ^ mult i * j.val ^ mult j := by
    apply dvd_trans _ S.special.symm.dvd
    rw [← fix]
    exact map_dvd _ (dvd_trans (dvd_mul_of_dvd_right
      (dvd_pow_self _ (positive j).ne') _) S.special.dvd)
  have pr := actPrime σ (prime j)
  rcases pr.dvd_or_dvd dv with a|a
  · have b' := pr.associated_of_dvd (prime i) (pr.dvd_of_dvd_pow a)
    have h := Associated.map (act σ) gi
    rw [actRational] at h
    have neq : ¬Associated j.val i.val := fun he =>
      S.distinct (Subtype.ext (he.eq_of_normalized (normal j) (normal i)))
    exact (actSeparate σ neq ((b'.trans gi).trans h.symm)).elim
  exact (pr.associated_of_dvd (prime j) (pr.dvd_of_dvd_pow a)).symm

theorem splitEquation {i j : Component v} (S : Double i j) (gi : Associated i.val (extend L g)) :
    ∃ (h : R) (b c : ℚ), Associated j.val (extend L h) ∧ extQ b = below i ∧
      c ≠ 0 ∧ v = product b c g h (mult i) (mult j) := by
  obtain ⟨h,hj⟩ := equationDescent (prime j) (companionFixed S gi)
  obtain ⟨b,hb⟩ := S.rational
  let p := g ^ mult i * h ^ mult j
  have assoc : Associated (extend L p) (extend L (v - MvPolynomial.C b)) := by
    unfold p
    rw [map_mul,map_pow,map_pow,map_sub,show extend L (MvPolynomial.C b) = MvPolynomial.C (extQ b)
      from MvPolynomial.map_C _ _,hb]
    exact (associated_of_dvd_dvd
      (mul_dvd_mul (pow_dvd_pow_of_dvd gi.symm.dvd _) (pow_dvd_pow_of_dvd hj.symm.dvd _))
      (mul_dvd_mul (pow_dvd_pow_of_dvd gi.dvd _) (pow_dvd_pow_of_dvd hj.dvd _))).trans S.special
  obtain ⟨u,eu⟩ := assoc
  obtain ⟨a,na,ea⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [ea] at eu
  have np : extend L p ≠ 0 := by
    unfold p
    rw [map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (gi.ne_zero_iff.mp (prime i).ne_zero))
      (pow_ne_zero _ (hj.ne_zero_iff.mp (prime j).ne_zero))
  have rational : ∃ c : ℚ, extQ c = a := by
    apply IntermediateField.mem_bot.mp
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro σ
    have t := congrArg (act σ) eu
    rw [map_mul,actRational,actRational,← eu] at t
    exact MvPolynomial.C_injective (Fin 2) L ((MvPolynomial.map_C (aut σ) a).symm.trans
      (mul_left_cancel₀ np t))
  obtain ⟨c,rfl⟩ := rational
  refine ⟨h,b,c,hj,hb,fun z => na.ne_zero (by rw [z,map_zero]),?_⟩
  have e : p * MvPolynomial.C c = v - MvPolynomial.C b := by
    apply MvPolynomial.map_injective _ extQ.injective
    rw [map_mul,MvPolynomial.map_C]
    exact eu
  refine (sub_eq_iff_eq_add.mp e.symm).trans ?_
  unfold product p
  ring

theorem degreePos {p : A} (h : Prime p) : 0 < p.totalDegree := by
  by_contra! z
  have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero z)
  have nz : p.coeff 0 ≠ 0 := fun e => h.ne_zero (by rw [eq,e,map_zero])
  apply h.not_isUnit
  rw [eq]
  exact (isUnit_iff_ne_zero.mpr nz).map _

theorem shiftDegree {p : A} (h : 0 < p.totalDegree) (a : L) :
    (p - MvPolynomial.C a).totalDegree = p.totalDegree := by
  rw [sub_eq_add_neg,← map_neg]
  exact MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by simpa using h)

theorem leDegree {p q : A} (d : p ∣ q) (n : q ≠ 0) : p.totalDegree ≤ q.totalDegree := by
  obtain ⟨c,rfl⟩ := d
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)]
  omega

theorem noOther {i j : Component v} (S : Double i j) (k : Component v)
    (miss : below k ≠ below i) (line : Embedded k.val) : False := by
  have comax : IsCoprime (level v (below k)) (level v (below i)) := by
    let a := below i - below k
    have n : a ≠ 0 := sub_ne_zero.mpr (Ne.symm miss)
    refine ⟨MvPolynomial.C a⁻¹,-MvPolynomial.C a⁻¹,?_⟩
    rw [neg_mul,← sub_eq_add_neg,← mul_sub,level,level,sub_sub_sub_cancel_left,← map_sub,
      ← map_mul,inv_mul_cancel₀ n,map_one]
  have di := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (positive i).ne') _) S.special.dvd
  obtain ⟨a,dv⟩ := scalarOnLine line
    ((comax.of_isCoprime_of_dvd_left (S.ordinary k miss).dvd).of_isCoprime_of_dvd_right di)
  have nz : i.val - MvPolynomial.C a ≠ 0 := fun e => by
    have d := degreePos (prime i)
    rw [sub_eq_zero.mp e,MvPolynomial.totalDegree_C] at d
    omega
  have ub := leDegree (dvd_trans (S.ordinary k miss).symm.dvd dv) nz
  rw [shiftDegree (degreePos (prime i))] at ub
  have nz' := S.special.ne_zero_iff.mp (mul_ne_zero
    (pow_ne_zero _ (prime i).ne_zero) (pow_ne_zero _ (prime j).ne_zero))
  have low := leDegree (dvd_trans (mul_dvd_mul (dvd_pow_self _ (positive i).ne')
    (dvd_pow_self _ (positive j).ne')) S.special.dvd) nz'
  rw [MvPolynomial.totalDegree_mul_of_isDomain (prime i).ne_zero (prime j).ne_zero] at low
  have pos := degreePos (prime j)
  have base : 0 < (extend L v).totalDegree := by
    apply lt_of_lt_of_le (show 0 < (level v (below i)).totalDegree by omega)
    unfold level
    rw [sub_eq_add_neg,← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  rw [level,shiftDegree base] at ub low
  omega

theorem lineChoice {i j : Component v} (S : Double i j)
    (euler : Euler (fun k : Component v => k.val)) : Embedded i.val ∨ Embedded j.val := by
  obtain ⟨k,hk⟩ := euler.existsLine
  have line := euler.affine k hk
  by_cases t : below k = below i
  · rcases S.only k t with rfl | rfl
    · exact .inl line
    exact .inr line
  exact (noOther S k t line).elim
end Omitted

/-! Transport the Laurent coordinate to the function field of the
companion chart. All base denominators are proved nonzero there. -/
namespace Transfer
open R27Sector66.LaurentChart
abbrev J := FractionRing Kt[X]
abbrev ι := algebraMap Kt[X] J
theorem inj : Function.Injective ι := IsFractionRing.injective _ _

variable {v h : R} (D : LaurentChart v) (H : AffineChart h)
open scoped nonZeroDivisors

theorem transport :
    ∃ w : LP →+* J, ∀ x : A, w (D.φ x) = ι (H.φ x) := by
  have du : ∀ y : denominators v, IsUnit (D.φ y.val) := by
    rintro ⟨_,p,hp,rfl⟩
    exact D.baseUnit (mem_nonZeroDivisors_iff_ne_zero.mp hp)
  let k : generic v →+* LP := IsLocalization.lift du
  have ke (P : A) : k (embed v P) = D.φ P := IsLocalization.lift_eq du P
  have ki : Function.Injective k := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := denominators v) _ k
    intro x hx
    change k (embed v x) = 0 at hx
    rw [ke] at hx
    rw [D.inj (hx.trans (map_zero D.φ).symm),map_zero]
  have ks : Function.Surjective k := by
    intro z
    obtain ⟨P,p,np,e⟩ := D.clear z
    let d : denominators v := ⟨pol v p,p,mem_nonZeroDivisors_of_ne_zero np,rfl⟩
    obtain ⟨u,hu⟩ := IsLocalization.map_units (generic v) d
    refine ⟨embed v P * ↑u⁻¹,?_⟩
    apply (du d).mul_right_cancel
    rw [← ke]
    change k _ * k (algebraMap A (generic v) d.val) = _
    rw [← map_mul,← hu,Units.inv_mul_cancel_right,ke,e,hu]
    exact congrArg (z * ·) (ke d.val).symm
  let e := RingEquiv.ofBijective k ⟨ki,ks⟩
  have u : ∀ y : denominators v, IsUnit ((ι.comp H.φ) y.val) := by
    intro y
    have nz : y.val ≠ 0 := fun z => (du y).ne_zero (by rw [z,map_zero])
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (ι.comp H.φ) (inj.comp H.inj)).mpr nz)
  let l : generic v →+* J := IsLocalization.lift u
  refine ⟨l.comp e.symm.toRingHom,fun x => ?_⟩
  have a : e (embed v x) = D.φ x := ke x
  change l (e.symm (D.φ x)) = _
  rw [← a,e.symm_apply_apply]
  exact IsLocalization.lift_eq u x

open IntermediateField
abbrev lc := LaurentPolynomial.C (R := Kt)
abbrev ltMon : ℤ → LP := LaurentPolynomial.T

def powers (S : IntermediateField Kt J) (w : LP →+* J) : AddSubgroup ℤ where
  carrier := {n | w (ltMon n) ∈ S}
  zero_mem' := by simp [ltMon]
  add_mem' := by
    intro a b ha hb
    change w (ltMon (a+b)) ∈ S
    rw [ltMon,LaurentPolynomial.T_add,map_mul]
    exact mul_mem ha hb
  neg_mem' := by
    intro a ha
    change w (ltMon (-a)) ∈ S
    have e : w (ltMon (-a)) * w (ltMon a) = 1 := by
      rw [← map_mul,ltMon,← LaurentPolynomial.T_add,neg_add_cancel,LaurentPolynomial.T_zero,map_one]
    rw [← inv_eq_of_mul_eq_one_left e]
    exact inv_mem ha

theorem laurentSpan (S : IntermediateField Kt J) (w : LP →+* J)
    (base : ∀ c : Kt, w (lc c) ∈ S)
    (planes : ∀ k : Component v, (D.readings.factor k).2 ≠ 0 → w (D.φ k.val) ∈ S) :
    ∀ P : LP, w P ∈ S := by
  let U := powers S w
  have term (k : Component v) : (D.readings.factor k).2 ∈ U := by
    by_cases z : (D.readings.factor k).2 = 0
    · rw [z]; exact U.zero_mem
    have mem := planes k z
    let x := D.readings.factor k
    have form : D.φ k.val = mon x := (D.factorForm k).choose_spec
    rw [form,mon,map_mul] at mem
    have nz : w (lc x.1.toMul.val) ≠ 0 := ((x.1.toMul.isUnit.map lc).map w).ne_zero
    have b := S.div_mem mem (base x.1.toMul.val)
    rw [mul_div_cancel_left₀ _ nz] at b
    exact b
  have every (n : ℤ) : n ∈ U := by
    obtain ⟨s,a,ha⟩ := realizeOrder D.readings n
    rw [← ha]
    exact U.sum_mem (fun k _ => by simpa using U.zsmul_mem (term k) (a k))
  intro P
  induction P using LaurentPolynomial.induction_on with
  | h_C a => exact base a
  | h_add x y => rw [map_add]; exact add_mem x y
  | h_C_mul_T n a _ => rw [map_mul]; exact mul_mem (base a) (every _)
  | h_C_mul_T_Z n a _ => rw [map_mul]; exact mul_mem (base a) (every _)

theorem scalars (S : IntermediateField Kt J) (w : LP →+* J)
    (on : ∀ x, w (D.φ x) = ι (H.φ x)) (vb : ι (H.φ (extend L v)) ∈ S) :
    ∀ c : Kt, w (lc c) ∈ S := by
  have con (c : Kt) : ι (C c) ∈ S := S.algebraMap_mem _
  have each (q : L[X]) : w (lc (kinc q)) ∈ S := by
    rw [show lc (kinc q) = D.φ (pol v q) from (D.base _).symm,on]
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      simp only [pol,coe_eval₂RingHom,eval₂_C,eval₂_X,map_mul,map_pow,H.coeff]
      exact mul_mem (con _) (pow_mem vb _)
  intro c
  have eq : lc (kinc c.num) = lc c * lc (kinc c.denom) := by
    rw [← map_mul]
    exact congrArg lc ((div_eq_iff (RatFunc.algebraMap_ne_zero c.denom_ne_zero)).mp c.num_div_denom)
  have nz := ((isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero c.denom_ne_zero)).map lc).map w
  have m := S.div_mem (each c.num) (each c.denom)
  rwa [eq,map_mul,mul_div_cancel_right₀ _ nz.ne_zero] at m

theorem fieldToPolynomial {P : Kt[X]} (h : ι X ∈ Kt⟮ι P⟯) : Recovers P := by
  obtain ⟨a,b,e⟩ := (mem_adjoin_simple_iff Kt _).mp h
  have ev (q : Kt[X]) : aeval (ι P) q = ι (q.comp P) := by
    rw [ι,aeval_algebraMap_apply]
    rfl
  rw [ev,ev] at e
  have nz : ι (b.comp P) ≠ 0 := fun z => ((map_ne_zero_iff ι inj).mpr X_ne_zero)
    (by rw [e,z,div_zero])
  exact ⟨a,b,(map_ne_zero_iff ι inj).mp nz,inj (by rw [map_mul]; exact ((eq_div_iff nz).mp e).symm)⟩

theorem associatedMem (S : IntermediateField Kt J) {p q : A} (a : Associated p q)
    (mem : ι (H.φ q) ∈ S) : ι (H.φ p) ∈ S := by
  obtain ⟨u,e⟩ := a.symm
  obtain ⟨c,_,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [← e,hc,map_mul,map_mul,H.coeff]
  exact mul_mem mem (S.algebraMap_mem _)

theorem recovery {i j : Component v} (d : Omitted.Double i j)
    (moving : (D.readings.factor i).2 ≠ 0) {f : R} {r : ℕ}
    (gi : Associated i.val (extend L (f - (r : R)))) (hj : Associated j.val (extend L h))
    {b c : ℚ} (eq : v = product b c (f - (r:R)) h (mult i) (mult j))
    (x : A) (hx : H.φ x = X) : Recovers (H.φ (extend L f)) := by
  let S := Kt⟮ι (H.φ (extend L f))⟯
  have fmem : ι (H.φ (extend L f)) ∈ S := mem_adjoin_simple_self _ _
  have gmem : ι (H.φ (extend L (f - (r : R)))) ∈ S := by
    simp only [map_sub,map_natCast]
    exact sub_mem fmem (IntermediateField.natCast_mem _ _)
  have hmem : ι (H.φ (extend L h)) ∈ S := by
    have e : H.φ (extend L h) = C (kinc X) := by simpa [pol] using H.base X
    rw [e]; exact S.algebraMap_mem _
  have cm (a : ℚ) : ι (H.φ (extend L (MvPolynomial.C a))) ∈ S := by
    rw [show extend L (MvPolynomial.C a) = MvPolynomial.C (extQ a) from MvPolynomial.map_C _ _,H.coeff]
    exact S.algebraMap_mem _
  have vm : ι (H.φ (extend L v)) ∈ S := by
    rw [eq]
    simp only [product,map_add,map_mul,map_pow]
    exact add_mem (cm _) (mul_mem (mul_mem (cm _) (pow_mem gmem _)) (pow_mem hmem _))
  obtain ⟨w,on⟩ := transport D H
  have terms (k : Component v) (nk : (D.readings.factor k).2 ≠ 0) : w (D.φ k.val) ∈ S := by
    rw [on]
    rcases onlyTwo (orders D.readings) moving d.same d.distinct k nk with e|e
    · rw [e]; exact associatedMem H S gi gmem
    rw [e]; exact associatedMem H S hj hmem
  have u := laurentSpan D S w (scalars D H S w on vm) terms (D.φ x)
  rw [on,hx] at u
  exact fieldToPolynomial u

end Transfer

/-- Actual ordinary generic Laurent ring for the second polynomial v.
The mark is the chosen affine translate, and moves in the Laurent leaf. -/
structure MissingPencil (g : R) where
  v : R
  D : LaurentChart v
  i : LaurentChart.Component v
  mark : Associated i.val (extend L g)
  moving : (D.readings.factor i).2 ≠ 0
  euler : Euler (fun k : LaurentChart.Component v => k.val)

theorem missingRuling {f : R} (ams : EmbeddingTheorem) (r : ℕ)
    (P : MissingPencil (f - (r : R))) : Ruled f := by
  obtain ⟨j,d⟩ := Omitted.force P.D P.i P.moving
  obtain ⟨h,b,c,hj,_,_,eq⟩ := Omitted.splitEquation d P.mark
  rcases Omitted.lineChoice d P.euler with left|right
  · apply axisRuling
    apply ams f (r:ℚ)
    simpa [level,extQ] using changeEquation P.mark left
  have axis : GeometricAxis h := ams h 0 (by simpa [level] using changeEquation hj right)
  obtain ⟨H,x,hx⟩ := axis
  have recov := Transfer.recovery P.D H d P.moving P.mark hj eq x hx
  exact Or.inr ⟨h,(H.companion recov).1⟩

section Surface
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Smooth62 R27Terminal63 R27Canonical64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {f : R} {Y : Seat59.Fixed f}
abbrev Curve (Y : Seat59.Fixed f) := {x : Y.G.X // ringKrullDim (O x) = 1}
abbrev Effective (Y : Seat59.Fixed f) := Curve Y →₀ ℕ
abbrev Frame (p : Pair Y) := Seat58.PowerBasis Y.C.frames.basis p.m

def localRead (p : Pair Y) (B : Frame p) (u : Sec Y p.m) (x : Y.G.X) :=
  B.β x (germ _ u x trivial)

def OrdersAt (p : Pair Y) (B : Frame p) (u : Sec Y p.m) (A : Effective Y) : Prop :=
  ∀ x : Curve Y, Ideal.span {localRead p B u x.val} =
    IsLocalRing.maximalIdeal (O x.val) ^ A x

def PrincipalPair (p : Pair Y) (B : Frame p) (x : Y.G.X) : Prop :=
  localRead p B p.u x ∣ localRead p B p.v x ∨ localRead p B p.v x ∣ localRead p B p.u x

def Apart (A B : Effective Y) : Prop := ∀ x, A x = 0 ∨ B x = 0

/-- Explicit classical inputs on the actual powers. The positivity test
for the intersection of residual members uses local base ideals. The
growth input includes the comparison into powers of the original line. -/
structure Intersection (p : Pair Y) where
  frame : Frame p
  a : Effective Y
  b : Effective Y
  first : OrdersAt p frame p.u a
  second : OrdersAt p frame p.v b
  dot : Effective Y →+ Effective Y →+ ℤ
  symm : ∀ A B, dot A B = dot B A
  linear : ∀ C, dot a C = dot b C
  proper : ∀ A B, Apart A B → 0 ≤ dot A B
  length : ∀ Z M N, a = M + Z → b = N + Z → Apart M N →
    ∀ x, ¬ PrincipalPair p frame x → 0 < dot M N
  rr : ∀ (k : ℕ), 0 < k → ∀ A, A ≤ k • a → 0 < dot A A →
    ∃ C n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      n^2 ≤ C * dimensionOfSections Y.G.π (tensorPow Y.bundle (p.m*k*n))

namespace Intersection
variable {p : Pair Y} (I : Intersection p)
abbrev Z := I.a ⊓ I.b
abbrev M := I.a - I.Z
abbrev N := I.b - I.Z
theorem strip : I.a = I.M + I.Z ∧ I.b = I.N + I.Z ∧ Apart I.M I.N := by
  refine ⟨(tsub_add_cancel_of_le inf_le_left).symm,(tsub_add_cancel_of_le inf_le_right).symm,?_⟩
  intro x
  simp only [M,N,Z,tsub_apply,inf_apply]
  omega

theorem sameClass (C : Effective Y) : I.dot I.M C = I.dot I.N C := by
  have e := I.linear C
  rw [I.strip.1,I.strip.2.1,map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply] at e
  exact add_right_cancel e

theorem nef (C : Effective Y) : 0 ≤ I.dot I.M C := by
  induction C using Finsupp.induction with
  | zero => rw [map_zero]
  | single_add x n D _ _ ih =>
    rw [map_add]
    apply add_nonneg _ ih
    have aux (U : Effective Y) (h : U x = 0) : Apart U (single x n) := by
      intro y
      by_cases eq : y = x
      · exact .inl (eq.symm ▸ h)
      exact .inr (by simp [Ne.symm eq])
    rcases I.strip.2.2 x with l|r
    · exact I.proper _ _ (aux _ l)
    rw [I.sameClass]
    exact I.proper _ _ (aux _ r)

theorem noSquare (low : Small Y) (k : ℕ) (pos : 0 < k)
    (A : Effective Y) (le : A ≤ k • I.a) : I.dot A A ≤ 0 := by
  by_contra! sq
  obtain ⟨C,N,h⟩ := I.rr k pos A le sq
  let n := N + C*(Y.adj.D*(p.m*k)+1) + 1
  have hn : 0 < n := by unfold n; omega
  have dim := h n (by unfold n; omega)
  rw [Y.adj.rank] at dim
  have ub := dim.trans (Nat.mul_le_mul_left _ (low _ (Nat.mul_pos (Nat.mul_pos p.pos pos) hn)))
  have lt : C*(Y.adj.D*(p.m*k)+1) < n := by unfold n; omega
  have bound := Nat.mul_lt_mul_of_pos_right lt hn
  nlinarith only [ub,bound,Nat.mul_le_mul_left C (show 1 ≤ n from hn)]

theorem isotropic (low : Small Y) : I.dot I.M I.M = 0 ∧ I.dot I.M I.Z = 0 := by
  have sq := (I.noSquare low 1 one_pos I.M (by rw [one_smul]; exact tsub_le_self)).antisymm (I.nef _)
  refine ⟨sq,le_antisymm ?_ (I.nef _)⟩
  by_contra! pos
  let k := (I.dot I.Z I.Z).natAbs + 1
  have hk : 0 < k := Nat.succ_pos _
  have le : k • I.M + I.Z ≤ k • I.a := by
    have e := congrArg (fun A : Effective Y => k • A) I.strip.1
    change k • I.a = k • (I.M + I.Z) at e
    rw [e,smul_add]
    apply add_le_add le_rfl
    rw [show k = (I.dot I.Z I.Z).natAbs + 1 from rfl,add_smul,one_smul]
    exact le_add_self
  have h := I.noSquare low k hk _ le
  simp only [map_add,map_nsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    nsmul_eq_mul,sq,mul_zero,zero_add,I.symm I.Z I.M] at h
  have z : -(k : ℤ) < I.dot I.Z I.Z := by unfold k; omega
  have kp : (0:ℤ) < k := by omega
  nlinarith

theorem free (low : Small Y) : ∀ x, PrincipalPair p I.frame x := by
  intro x
  by_contra bad
  have a := I.length _ _ _ I.strip.1 I.strip.2.1 I.strip.2.2 x bad
  rw [I.symm,← I.sameClass I.M] at a
  exact (I.isotropic low).1.not_gt a

end Intersection

/-- The Stein map must factor the actual rational quotient on the same
surface. Its generic curve is the pullback at the generic point of the base
chart. The marked affine curve is separately defined by f minus Y.r. -/
abbrev eta (P : Extension Y) := spMap rationalInc ≫ P.chart
abbrev genericLeaf (P : Extension Y) (p : Y.G.X ⟶ P.T) := pullback p (eta P)

abbrev LeafPoint (P : Extension Y) (p : Y.G.X ⟶ P.T) :=
  {x : sp (AlgebraicClosure T) ⟶ genericLeaf P p //
    x ≫ pullback.snd p (eta P) = spMap (algebraMap T (AlgebraicClosure T))}

def BoundaryPoint (P : Extension Y) (p : Y.G.X ⟶ P.T) (x : LeafPoint P p) : Prop :=
  ¬ ∃ q : R →+* AlgebraicClosure T, x.val ≫ pullback.fst p (eta P) = spMap q ≫ Y.G.base.ι

def LevelPoint (P : Extension Y) (p : Y.G.X ⟶ P.T) (x : LeafPoint P p) : Prop :=
  ∃ q : R →+* AlgebraicClosure T, x.val ≫ pullback.fst p (eta P) = spMap q ≫ Y.G.base.ι ∧
    q (f - (Y.r : R)) = 0

theorem separateMarks (P : Extension Y) (p : Y.G.X ⟶ P.T) (x : LeafPoint P p)
    (b : BoundaryPoint P p x) : ¬LevelPoint P p x := by
  rintro ⟨q,e,_⟩
  exact b ⟨q,e⟩

structure Stein (P : Extension Y) {pair : Pair Y} (I : Intersection pair) where
  map : Y.G.X ⟶ P.T
  triangle : map ≫ P.π = Y.G.π
  parameter : K
  transcendental : Transcendental ℚ parameter
  generic : spMap inc ≫ Y.G.base.ι ≫ map = spMap (aeval (R := ℚ) parameter).toRingHom ≫ P.chart
  factor : ratio Y pair.m pair.u pair.v ∈ IntermediateField.adjoin ℚ {parameter}
  smooth : Smooth (pullback.snd map (eta P))
  integral : GeometricallyIntegral (pullback.snd map (eta P))
  multiple : ℕ
  positive : 0 < multiple
  self : ℤ
  logDegree : ℤ
  square : (multiple : ℤ)^2 * self = I.dot I.M I.M
  mixed : (pair.m : ℤ) * multiple * logDegree = I.dot I.M I.a
  genus : ℕ
  infinity : ℕ
  hits : ℕ
  countInfinity : infinity = Nat.card {x // BoundaryPoint P map x}
  countLevel : hits = Nat.card {x // LevelPoint P map x}
  noncomplete : 0 < infinity
  signs : Transcendental (IntermediateField.adjoin ℚ {parameter}) (inc (f - (Y.r : R))) →
    2 ≤ hits + infinity
  adjunction : 2 * (genus : ℤ) - 2 + hits + infinity = logDegree + self

namespace Stein
variable {P : Extension Y} {pair : Pair Y} {I : Intersection pair} (S : Stein P I)

theorem transverseLevel (reg : Regular f) :
    Transcendental (IntermediateField.adjoin ℚ {S.parameter}) (inc (f - (Y.r : R))) := by
  have out : S.parameter ∉ IntermediateField.adjoin ℚ {inc f} :=
    fun h => pair.outside (IntermediateField.adjoin_simple_le_iff.mpr h S.factor)
  have hi := R27Pencil59.transverse reg out
  have ht := hi.transcendental_adjoin (i := 0) (s := {(1 : Fin 2)}) (by decide)
  rw [Set.image_singleton] at ht
  change Transcendental (Algebra.adjoin ℚ {S.parameter}) (inc f) at ht
  intro a
  have z : IsAlgebraic (IntermediateField.adjoin ℚ {S.parameter}) ((Y.r:ℕ) : K) := by
    exact isAlgebraic_natCast _
  rw [map_sub,map_natCast] at a
  have e := a.add z
  rw [sub_add_cancel] at e
  exact ht (IntermediateField.isAlgebraic_adjoin_iff.mp e)

theorem numbers (reg : Regular f) (low : Small Y) :
    S.self = 0 ∧ S.logDegree = 0 ∧ S.genus = 0 ∧
    ((S.hits = 1 ∧ S.infinity = 1) ∨ (S.hits = 0 ∧ S.infinity = 2)) := by
  obtain ⟨mm,mz⟩ := I.isotropic low
  have k : (S.multiple : ℤ) ≠ 0 := by exact_mod_cast S.positive.ne'
  have n : (pair.m : ℤ) ≠ 0 := by exact_mod_cast pair.pos.ne'
  have sq := (mul_eq_zero.mp (S.square.trans mm)).resolve_left (pow_ne_zero _ k)
  have mix := S.mixed
  rw [I.strip.1,map_add,mm,mz,add_zero] at mix
  have l := (mul_eq_zero.mp mix).resolve_left (mul_ne_zero n k)
  have := S.adjunction
  have := S.noncomplete
  have := S.signs (S.transverseLevel reg)
  refine ⟨sq,l,?_⟩
  omega

/-- Conversion of the actual marked generic leaf to affine equations,
the unit readings and the compactly supported Euler calculation. -/
def AffineData : Prop :=
  S.self = 0 → S.logDegree = 0 → S.genus = 0 →
    (S.hits = 1 → S.infinity = 1 →
      ∃ (v : R) (H : AffineChart v),
        IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter} ∧ Recovers (H.φ (extend L f))) ∧
    (S.hits = 0 → S.infinity = 2 →
      Nonempty (OntoPencil (f - (Y.r:R))) ∨
      ∃ D : MissingPencil (f - (Y.r:R)),
        IntermediateField.adjoin ℚ {inc D.v} = IntermediateField.adjoin ℚ {S.parameter})

theorem classify {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (reg : Regular f) (low : Small Y) (ams : EmbeddingTheorem) (data : S.AffineData) : Ruled f := by
  obtain ⟨sq,l,g,alt⟩ := S.numbers reg low
  obtain ⟨yes,no⟩ := data sq l g
  rcases alt with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨v,H,_,r⟩ := yes a b
    exact .inr ⟨v,(H.companion r).1⟩
  rcases no a b with D|D
  · exact ontoRuling hs arc ams Y.r D.some
  exact missingRuling ams Y.r D.choose

end Stein

def SurfaceInput (P : Extension Y) (p : Pair Y) : Prop :=
  ∃ I : Intersection p, (∀ x, PrincipalPair p I.frame x) →
    ∃ S : Stein P I, S.AffineData

theorem fromSurface (P : Extension Y) {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree)
    (ns : ¬SingleParameter (cone s t) (Row27.value (liftRat f)))
    (arc : ArcPair s t (liftRat f)) (low : Small Y) (res : ResidueCase Y)
    (nc : ¬Composed Y) (ams : EmbeddingTheorem)
    (work : RigidPole Y → ¬Y.big → ∀ p : Pair Y, SurfaceInput P p) : Ruled f := by
  have pos : 0 < f.totalDegree := by omega
  obtain ⟨rigid,⟨p⟩⟩ := extractPair Y pos (domainRegular f _ ns) res nc
  obtain ⟨I,fromFree⟩ := work rigid (noGrowth Y hs pos ns arc low) p
  obtain ⟨S,data⟩ := fromFree (I.free low)
  exact S.classify hs arc (domainRegular f _ ns) low ams data

def Work (tails : Tails)
    (Q : ℝ → ℝ → (a : R) → (Y : Seat59.Fixed a) → Extension Y → Prop) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Q s t f z.fixed P

def SurfaceWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y P => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ p : Pair Y, SurfaceInput P p

def Transverse (tails : Tails) : Prop := Work tails fun _ _ f Y _ => ¬Composed Y → Ruled f
def ComposedWork (tails : Tails) : Prop := Work tails fun _ _ f Y _ => Composed Y → Ruled f
def LastShear (tails : Tails) : Prop := Work tails fun s t f _ _ => PlaneCoordinate f → LastStep s t f

theorem transverse (tails : Tails) (ams : EmbeddingTheorem) (surface : SurfaceWork tails) :
    Transverse tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc
  exact fromSurface P hs hd ns arc low res nc ams
    (surface s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc)

theorem assemble (tails : Tails) (tr : Transverse tails) (other : ComposedWork tails)
    (last : LastShear tails) : Frontier tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg
  refine ⟨?_,last s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg⟩
  by_cases comp : Composed z.fixed
  · exact other s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg comp
  exact tr s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg comp

theorem sectors (tails : Tails) (ams : EmbeddingTheorem) (surface : SurfaceWork tails)
    (other : ComposedWork tails) (last : LastShear tails) :
    R27Smooth62.SectorWork target (sectorT further (endGoal tails)) :=
  sectorFromFrontier tails (assemble tails (transverse tails ams surface) other last)

theorem application (tails : Tails) (ams : EmbeddingTheorem) (surface : SurfaceWork tails)
    (other : ComposedWork tails) (last : LastShear tails)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual tails) : PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails (sectors tails ams surface other last) planes

theorem finalApplication (ams : EmbeddingTheorem) (surface : SurfaceWork tails67)
    (other : ComposedWork tails67) (last : LastShear tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual tails67) : PolynomialValues.Statement :=
  application tails67 ams surface other last tv planes

end Surface
end R27Transverse67
end
