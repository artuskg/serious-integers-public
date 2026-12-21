import R27Sector65
import R27Plane65

/-! The split multiplicative generic affine curve, after extending constants.
The presentation below records the two ring maps and clearing by base polynomials.
The components, their multiplicities and all order homomorphisms are constructed. -/
noncomputable section
namespace R27Sector66
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65
open UniqueFactorizationMonoid LaurentPolynomial
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

abbrev A := PlaneL L
abbrev Kt := RatFunc L
abbrev LP := LaurentPolynomial Kt
abbrev pol (f : R) := Polynomial.eval₂RingHom (MvPolynomial.C : L →+* A) (extend L f)
abbrev lin (a : L) := Polynomial.X - Polynomial.C a
abbrev level (f : R) (a : L) := extend L f - MvPolynomial.C a

/-- Injectivity on the plane and surjectivity after inverting the nonzero
base polynomials, over the indicated parameter. -/
structure LaurentChart (f : R) where
  φ : A →+* LP
  inj : Function.Injective φ
  base : ∀ p : Polynomial L, φ (pol f p) = C (algebraMap (Polynomial L) Kt p)
  clear : ∀ w : LP, ∃ (P : A) (q : Polynomial L), q ≠ 0 ∧ φ P = w * φ (pol f q)

theorem unitForm {k : Type} [Field k] (w : LaurentPolynomial k) (h : IsUnit w) :
    ∃ (b : kˣ) (n : ℤ), w = C b.val * T n := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨m,P,hP⟩ := exists_T_pow (u.val)
  obtain ⟨n,Q,hQ⟩ := exists_T_pow (u⁻¹.val)
  have mul : P * Q = Polynomial.X ^ (m+n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,hP,hQ,mul_mul_mul_comm,Units.mul_inv,one_mul,
      Polynomial.toLaurent_X_pow,Nat.cast_add,T_add]
  obtain ⟨j,_,assoc⟩ := (dvd_prime_pow Polynomial.prime_X (m+n)).mp ⟨Q,mul.symm⟩
  obtain ⟨v,hv⟩ := assoc.symm
  obtain ⟨b,⟨a,ha⟩,he⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨a,(j:ℤ)-m,?_⟩
  apply (isUnit_T (R := k) (m:ℤ)).mul_right_cancel
  rw [← hP,← hv,← he,← ha,map_mul,Polynomial.toLaurent_X_pow,Polynomial.toLaurent_C,
    mul_assoc,← T_add,sub_add_cancel,mul_comm]

namespace LaurentChart
variable {f : R} (D : LaurentChart f)
local instance normPlane : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid

theorem polLin (f : R) (a : L) : pol f (lin a) = level f a := by
  simp [lin,pol,level]

include D in
theorem baseUnit {q : Polynomial L} (nq : q ≠ 0) : IsUnit (D.φ (pol f q)) := by
  rw [D.base]
  exact (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero nq)).map _

include D in
theorem shiftUnit (a : L) : IsUnit (D.φ (level f a)) := by
  rw [← polLin]
  exact D.baseUnit (Polynomial.X_sub_C_ne_zero a)

include D in
theorem shiftNe (a : L) : level f a ≠ 0 :=
  fun h => (D.shiftUnit a).ne_zero (by rw [h,map_zero])

include D in
theorem shiftNonunit (a : L) : ¬ IsUnit (level f a) := by
  intro unit
  obtain ⟨c,_,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp unit
  have sub : pol f (lin a - Polynomial.C c) = 0 := by
    rw [map_sub,polLin,e,sub_eq_zero]
    simp [pol]
  have nz : lin a - Polynomial.C c ≠ 0 := by
    intro he
    have eq := congrArg (fun p : Polynomial L => p.coeff 1) he
    simp [lin] at eq
  exact (D.baseUnit nz).ne_zero (by rw [sub,map_zero])

abbrev fs (f : R) (a : L) := normalizedFactors (level f a)
abbrev Component (f : R) := {p : A // ∃ a : L, p ∈ fs f a}
def below (i : Component f) : L := i.property.choose
theorem here (i : Component f) : i.val ∈ fs f (below i) := i.property.choose_spec
theorem prime (i : Component f) : Prime i.val := prime_of_normalized_factor _ (here i)
theorem normal (i : Component f) : normalize i.val = i.val := normalize_normalized_factor _ (here i)
def mult (i : Component f) := (fs f (below i)).count i.val
theorem positive (i : Component f) : 0 < mult i := Multiset.count_pos.mpr (here i)

theorem whereOver (i : Component f) (a : L) : i.val ∈ fs f a ↔ below i = a := by
  refine ⟨fun h => ?_,fun e => e ▸ here i⟩
  by_contra ne
  have dv := dvd_sub (dvd_of_mem_normalizedFactors h) (dvd_of_mem_normalizedFactors (here i))
  rw [level,level,sub_sub_sub_cancel_left,← map_sub] at dv
  exact (prime i).not_isUnit (isUnit_of_dvd_unit dv
    ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map _))

def parts (f : R) (a : L) : Finset (Component f) :=
  (fs f a).toFinset.attach.image fun p =>
    ⟨p.val,a,Multiset.mem_toFinset.mp p.property⟩

theorem memParts (i : Component f) (a : L) : i ∈ parts f a ↔ below i = a := by
  rw [← whereOver]
  refine ⟨fun h => ?_,fun h => Finset.mem_image.mpr
    ⟨⟨i.val,Multiset.mem_toFinset.mpr h⟩,Finset.mem_attach _ _,rfl⟩⟩
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
  exact Multiset.mem_toFinset.mp p.property

include D in
theorem prodParts (a : L) :
    Associated (∏ i ∈ parts f a, i.val ^ mult i) (level f a) := by
  have e : (∏ i ∈ parts f a, i.val ^ mult i) = (fs f a).prod := by
    rw [Finset.prod_multiset_count]
    apply Finset.prod_bij (fun i _ => i.val)
    · exact fun i h => Multiset.mem_toFinset.mpr ((whereOver i a).mpr ((memParts i a).mp h))
    · exact fun _ _ _ _ => Subtype.ext
    · intro p hp
      let i : Component f := ⟨p,a,Multiset.mem_toFinset.mp hp⟩
      exact ⟨i,(memParts i a).mpr ((whereOver i a).mp (Multiset.mem_toFinset.mp hp)),rfl⟩
    intro i h
    rw [mult,(memParts i a).mp h]
  rw [e]
  exact prod_normalizedFactors (D.shiftNe a)

/-- Count in the plane, before extending scalars to the parameter field. -/
def occ (p P : A) : ℤ := (normalizedFactors P).count p

theorem addOcc (p : A) {P Q : A} (h : P ≠ 0) (k : Q ≠ 0) :
    occ p (P*Q) = occ p P + occ p Q := by
  simp only [occ,normalizedFactors_mul h k,Multiset.count_add,Nat.cast_add]

theorem delta (i j : Component f) :
    occ i.val j.val = if i = j then 1 else 0 := by
  rw [occ,normalizedFactors_irreducible (prime j).irreducible,normal,Multiset.count_singleton]
  simp [Subtype.val_inj]

theorem fibreCount (i : Component f) (a : L) :
    occ i.val (level f a) = if below i = a then (mult i:ℤ) else 0 := by
  split
  · next h => rw [← h]; rfl
  next h => simp only [occ,Multiset.count_eq_zero.mpr (mt (whereOver i a).mp h),Nat.cast_zero]

include D in
theorem polynomialCount (p : A) (a : L) (m : ℕ)
    (rule : ∀ b, occ p (level f b) = if a = b then (m:ℤ) else 0)
    (q : Polynomial L) (nz : q ≠ 0) :
    occ p (pol f q) = (m:ℤ) * q.roots.count a := by
  have aux (S : Multiset L) :
      (S.map (level f)).prod ≠ 0 ∧
      occ p (S.map (level f)).prod = (m:ℤ) * S.count a := by
    induction S using Multiset.induction_on with
    | empty => simp [occ]
    | cons b S ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      refine ⟨mul_ne_zero (D.shiftNe b) ih.1,?_⟩
      rw [addOcc p (D.shiftNe b) ih.1,rule,ih.2,Multiset.count_cons]
      split <;> simp [mul_add, add_comm]
  have eq : pol f q = MvPolynomial.C q.leadingCoeff * (q.roots.map (level f)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    rw [map_mul,map_multiset_prod,Multiset.map_map]
    simp [pol,level,Function.comp_def]
  have unit : IsUnit (MvPolynomial.C q.leadingCoeff : A) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr nz)).map _
  rw [eq,addOcc p unit.ne_zero (aux q.roots).1,(aux q.roots).2]
  simp only [occ,(normalizedFactors_eq_zero_iff unit.ne_zero).mpr unit,Multiset.count_zero,
    Nat.cast_zero,zero_add]

abbrev B := Additive Ktˣ
abbrev Gr := B × ℤ
def mon (x : Gr) : LP := C x.1.toMul.val * T x.2

theorem monUnit (x : Gr) : IsUnit (mon x) := (x.1.toMul.isUnit.map C).mul (isUnit_T _)
theorem monAdd (x y : Gr) : mon (x+y) = mon x * mon y := by
  change C (x.1.toMul.val*y.1.toMul.val) * T (x.2+y.2) = _
  rw [map_mul,T_add,mul_mul_mul_comm]
  rfl

def Represents (x : Gr) (P Q : A) : Prop :=
  P ≠ 0 ∧ Q ≠ 0 ∧ D.φ P = mon x * D.φ Q

theorem rep (x : Gr) : ∃ P Q, D.Represents x P Q := by
  obtain ⟨P,q,nq,h⟩ := D.clear (mon x)
  have hq := D.baseUnit nq
  exact ⟨P,pol f q,fun z => ((monUnit x).mul hq).ne_zero (by rw [← h,z,map_zero]),
    fun z => hq.ne_zero (by rw [z,map_zero]),h⟩

theorem uniqueOrder (p : A) {x : Gr} {P Q U V : A}
    (h : D.Represents x P Q) (k : D.Represents x U V) :
    occ p P - occ p Q = occ p U - occ p V := by
  have cross : P * V = U * Q := D.inj (by rw [map_mul,map_mul,h.2.2,k.2.2]; ring)
  have e := congrArg (occ p) cross
  rw [addOcc p h.1 k.2.1,addOcc p k.1 h.2.1] at e
  omega

def valueAt (p : A) (x : Gr) := occ p (D.rep x).choose - occ p (D.rep x).choose_spec.choose

theorem valueEq (p : A) {x : Gr} {P Q : A} (h : D.Represents x P Q) :
    D.valueAt p x = occ p P - occ p Q :=
  D.uniqueOrder p (D.rep x).choose_spec.choose_spec h

theorem valueSum (p : A) (x y : Gr) :
    D.valueAt p (x+y) = D.valueAt p x + D.valueAt p y := by
  obtain ⟨P,Q,h⟩ := D.rep x
  obtain ⟨U,V,k⟩ := D.rep y
  have r : D.Represents (x+y) (P*U) (Q*V) :=
    ⟨mul_ne_zero h.1 k.1,mul_ne_zero h.2.1 k.2.1,by
      rw [map_mul,map_mul,h.2.2,k.2.2,monAdd]; ring⟩
  rw [D.valueEq p r,D.valueEq p h,D.valueEq p k,addOcc p h.1 k.1,addOcc p h.2.1 k.2.1]
  omega

def atP (p : A) : Gr →+ ℤ where
  toFun := D.valueAt p
  map_zero' := by have h := D.valueSum p 0 0; rw [zero_add] at h; omega
  map_add' := D.valueSum p

theorem onPlane (p P : A) (x : Gr) (h : D.φ P = mon x) : D.atP p x = occ p P := by
  have ne : P ≠ 0 := fun z => (monUnit x).ne_zero (by rw [← h,z,map_zero])
  change D.valueAt p x = _
  rw [D.valueEq p (show D.Represents x P 1 from ⟨ne,one_ne_zero,by rw [map_one,mul_one,h]⟩)]
  simp [occ]

def baseCount (a : L) (b : B) : ℤ :=
  (b.toMul.val.num.roots.count a : ℤ) - b.toMul.val.denom.roots.count a

theorem pullback (i : Component f) (b : B) :
    D.atP i.val (b,0) = mult i * baseCount (below i) b := by
  let c := b.toMul.val
  have n := RatFunc.num_ne_zero b.toMul.ne_zero
  have d := RatFunc.denom_ne_zero c
  have r : D.Represents (b,0) (pol f c.num) (pol f c.denom) := by
    refine ⟨fun z => (D.baseUnit n).ne_zero (by rw [show pol f b.toMul.val.num = 0 from z,map_zero]),
      fun z => (D.baseUnit d).ne_zero (by rw [z,map_zero]),?_⟩
    change D.φ _ = C c * T 0 * D.φ _
    rw [T_zero,mul_one,D.base,D.base,← map_mul]
    exact congrArg C ((div_eq_iff (RatFunc.algebraMap_ne_zero d)).mp c.num_div_denom)
  change D.valueAt i.val (b,0) = _
  rw [D.valueEq _ r,D.polynomialCount _ _ _ (fibreCount i) _ n,
    D.polynomialCount _ _ _ (fibreCount i) _ d,baseCount,mul_sub]

include D in
theorem above (a : L) : ∃ i : Component f, below i = a := by
  have nz : fs f a ≠ 0 := mt (normalizedFactors_eq_zero_iff (D.shiftNe a)).mp (D.shiftNonunit a)
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero nz
  exact ⟨⟨p,a,hp⟩,(whereOver _ a).mp hp⟩

include D in
theorem baseSum (a : L) (b c : B) :
    baseCount a (b+c) = baseCount a b + baseCount a c := by
  obtain ⟨i,rfl⟩ := D.above a
  apply mul_left_cancel₀ (show (mult i:ℤ) ≠ 0 by exact_mod_cast (positive i).ne')
  rw [mul_add,← D.pullback,← D.pullback,← D.pullback,← map_add,Prod.mk_add_mk,zero_add]

def atB (E : LaurentChart f) (a : L) : B →+ ℤ where
  toFun := baseCount a
  map_zero' := by have h := E.baseSum a 0 0; rw [zero_add] at h; omega
  map_add' := E.baseSum a

def columnUnit (a : L) : B := Additive.ofMul (Units.mk0
  (algebraMap (Polynomial L) Kt (lin a))
  (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)))

theorem simple (a b : L) :
    D.atB a (columnUnit b) = if a = b then 1 else 0 := by
  obtain ⟨i,rfl⟩ := D.above a
  have h : D.φ (level f b) = mon (columnUnit b,0) := by
    rw [← polLin,D.base,mon]
    simp [columnUnit]
  apply mul_left_cancel₀ (show (mult i:ℤ) ≠ 0 by exact_mod_cast (positive i).ne')
  change (mult i:ℤ) * baseCount (below i) (columnUnit b) = _
  rw [← D.pullback,D.onPlane _ _ _ h,fibreCount]
  split <;> simp

theorem factorForm (i : Component f) : ∃ x : Gr, D.φ i.val = mon x := by
  have h := isUnit_of_dvd_unit (map_dvd D.φ (dvd_of_mem_normalizedFactors (here i)))
    (D.shiftUnit (below i))
  obtain ⟨c,n,e⟩ := unitForm _ h
  exact ⟨(Additive.ofMul c,n),e⟩

theorem finiteOrders (x : Gr) : {i : Component f | D.atP i.val x ≠ 0}.Finite := by
  obtain ⟨P,Q,h⟩ := D.rep x
  refine (((Multiset.finite_toSet (normalizedFactors P)).union
    (Multiset.finite_toSet (normalizedFactors Q))).preimage
      (Subtype.val_injective (p := fun p => ∃ a, p ∈ fs f a)).injOn).subset ?_
  intro i hi
  by_contra miss
  have a : i.val ∉ normalizedFactors P := fun m => miss (Or.inl m)
  have b : i.val ∉ normalizedFactors Q := fun m => miss (Or.inr m)
  apply hi
  change D.valueAt i.val x = _
  rw [D.valueEq _ h]
  simp [occ,Multiset.count_eq_zero.mpr a,Multiset.count_eq_zero.mpr b]

/-- The denominators are vertical. Applying the same inequality to the inverse
also rules out a horizontal numerator. -/
theorem offFibres (p : A) (hp : ¬∃ a, p ∈ fs f a) (x : Gr) :
    D.atP p x = 0 := by
  have nonneg (y : Gr) : 0 ≤ D.atP p y := by
    obtain ⟨P,q,nq,h⟩ := D.clear (mon y)
    have hq := D.baseUnit nq
    have r : D.Represents y P (pol f q) :=
      ⟨fun z => ((monUnit y).mul hq).ne_zero (by rw [← h,z,map_zero]),
        fun z => hq.ne_zero (by rw [z,map_zero]),h⟩
    have rule (b : L) : occ p (level f b) = if (0:L) = b then ((0:ℕ):ℤ) else 0 := by
      have notmem : p ∉ normalizedFactors (level f b) := fun e => hp ⟨b,e⟩
      simp [occ,Multiset.count_eq_zero.mpr notmem]
    change 0 ≤ D.valueAt p y
    rw [D.valueEq _ r,D.polynomialCount p 0 0 rule q nq]
    simp [occ]
  have h := nonneg (-x)
  rw [map_neg,neg_nonneg] at h
  exact h.antisymm (nonneg x)

theorem kernel (x : Gr) (h : ∀ i : Component f, D.atP i.val x = 0) : x.2 = 0 := by
  obtain ⟨P,Q,r⟩ := D.rep x
  have eq : normalizedFactors Q = normalizedFactors P := by
    apply Multiset.ext'
    intro p
    have z : D.valueAt p x = 0 := by
      by_cases k : ∃ a, p ∈ fs f a
      · exact h ⟨p,k⟩
      exact D.offFibres p k x
    rw [D.valueEq _ r,occ,occ] at z
    omega
  obtain ⟨u,hu⟩ := (associated_iff_normalizedFactors_eq_normalizedFactors r.2.1 r.1).mpr eq
  obtain ⟨c,hc,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have form : mon x = D.φ u.val := by
    apply mul_left_cancel₀ ((map_ne_zero_iff D.φ D.inj).mpr r.2.1)
    rw [mul_comm,← r.2.2,← map_mul,hu]
  have ec : MvPolynomial.C c = pol f (Polynomial.C c) := by simp [pol]
  rw [e,ec,D.base] at form
  have z := congrArg LaurentPolynomial.degree form
  rw [mon,degree_C_mul_T _ _ x.1.toMul.ne_zero,
    degree_C (RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc.ne_zero))] at z
  exact_mod_cast z

def readings : Readings (Component f) L B where
  base := below
  mult := mult
  pos := positive
  factor i := (D.factorForm i).choose
  atPrime i := D.atP i.val
  atValue := D.atB
  whole := columnUnit
  simple := D.simple
  pull := D.pullback
  delta i j := by
    rw [D.onPlane i.val j.val _ (D.factorForm j).choose_spec, delta]
    split <;> simp_all
  finite := D.finiteOrders
  constant := D.kernel

def components : ComponentsOver f (orders D.readings) where
  factor := Subtype.val
  prime := prime
  distinct i j ne h := ne (Subtype.ext (h.eq_of_normalized (normal i) (normal j)).symm)
  support := parts f
  member a i := memParts i a
  productAt := D.prodParts

include D in
theorem givesVertical : Vertical f :=
  ⟨Component f,B,inferInstance,D.readings,⟨D.components⟩⟩

include D in
theorem classified :
    ∃ (b : L) (m n : ℕ), 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ doubleSupport f b m n ∧
      (∀ a : L, a ≠ b → Prime (extend L f - MvPolynomial.C a)) :=
  uniqueSupport D.components

end LaurentChart

open scoped nonZeroDivisors

abbrev denominators (f : R) : Submonoid A :=
  (nonZeroDivisors (Polynomial L)).map (pol f).toMonoidHom
abbrev generic (f : R) := Localization (denominators f)
abbrev embed (f : R) := algebraMap A (generic f)

/-- The ordinary geometric generic affine ring, with the parameter fixed. -/
def Multiplicative (f : R) : Prop :=
  ∃ e : generic f ≃+* LP, ∀ p : Polynomial L,
    e (embed f (pol f p)) = C (algebraMap (Polynomial L) Kt p)

theorem chartOfGeneric {f : R} (h : Multiplicative f) : Nonempty (LaurentChart f) := by
  obtain ⟨e,comm⟩ := h
  have regular : denominators f ≤ nonZeroDivisors A := by
    rintro _ ⟨q,hq,rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    change pol f q ≠ 0
    intro z
    have unit : IsUnit (e (embed f (pol f q))) := by
      rw [comm]
      exact (isUnit_iff_ne_zero.mpr
        (RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hq))).map _
    exact unit.ne_zero (by rw [z,map_zero,map_zero])
  refine ⟨⟨e.toRingHom.comp (embed f),e.injective.comp
    (IsLocalization.injective (generic f) regular),comm,?_⟩⟩
  intro w
  obtain ⟨⟨P,⟨_,q,hq,rfl⟩⟩,eq⟩ := IsLocalization.surj (denominators f) (e.symm w)
  change e.symm w * embed f (pol f q) = embed f P at eq
  refine ⟨P,q,mem_nonZeroDivisors_iff_ne_zero.mp hq,?_⟩
  change e (embed f P) = w * e (embed f (pol f q))
  rw [← eq,map_mul,e.apply_symm_apply]


theorem genericOfChart {f : R} (D : LaurentChart f) : Multiplicative f := by
  have units : ∀ y : denominators f, IsUnit (D.φ y.val) := by
    rintro ⟨_,p,hp,rfl⟩
    exact D.baseUnit (mem_nonZeroDivisors_iff_ne_zero.mp hp)
  let h : generic f →+* LP := IsLocalization.lift units
  have applyBase (P : A) : h (embed f P) = D.φ P := IsLocalization.lift_eq units P
  have inj : Function.Injective h := by
    intro x y eq
    obtain ⟨P,Q,d,hp,hq⟩ := IsLocalization.surj₂ (denominators f) (generic f) x y
    have e : P = Q := D.inj (by
      rw [← applyBase,← applyBase]
      change h (algebraMap A (generic f) P) = h (algebraMap A (generic f) Q)
      rw [← hp,← hq,map_mul,map_mul,eq])
    exact (IsLocalization.map_units (generic f) d).mul_right_cancel
      (hp.trans ((congrArg _ e).trans hq.symm))
  have surj : Function.Surjective h := by
    intro w
    obtain ⟨P,q,nq,eq⟩ := D.clear w
    let d : denominators f :=
      ⟨pol f q,q,mem_nonZeroDivisors_iff_ne_zero.mpr nq,rfl⟩
    obtain ⟨u,hu⟩ := IsLocalization.map_units (generic f) d
    refine ⟨embed f P * ↑u⁻¹,?_⟩
    apply (units d).mul_right_cancel
    rw [← applyBase]
    change h _ * h (algebraMap A (generic f) d.val) = _
    rw [← map_mul,← hu,Units.inv_mul_cancel_right,applyBase,eq,hu]
    exact congrArg (w * ·) (applyBase d.val).symm
  exact ⟨RingEquiv.ofBijective h ⟨inj,surj⟩,fun p => (applyBase _).trans (D.base p)⟩

theorem verticalOfGeneric {f : R} (h : Multiplicative f) : Vertical f :=
  (chartOfGeneric h).some.givesVertical

theorem multiplicativeSector {s t : ℝ} {f : R} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (h : Multiplicative f) : Vertical f ∧ Two f :=
  ⟨verticalOfGeneric h,twoOfVertical hs arc (verticalOfGeneric h)⟩

section Power
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {f : R} (Y : Seat59.Fixed f)

/-- Use one denominator in degree d for an arbitrary finite family, including
the chosen fibre equation. All inequalities are simultaneous, also at extra
vertical components. -/
theorem denominator {I : Type} [Fintype I] [Nonempty I] (D : Seat59.Boundary)
    (g : I → R) (nz : ∀ i, g i ≠ 0) (d : ℕ) (deg : ∀ i, (g i).totalDegree ≤ d) :
    ∃ q : R, q ≠ 0 ∧ q.totalDegree ≤ d ∧
      ∀ i j, inc (g j) / inc q ∈ (D.v i).R := by
  let _ := D.fin
  let m (i : D.I) := Finset.univ.inf' Finset.univ_nonempty (fun a => (D.v i).v (inc (g a)))
  let V (i : D.I) := ((D.v i).above (m i)).comap (R27Plane65.Bideg d).subtype
  have proper (i) : V i ≠ ⊤ := by
    obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => (D.v i).v (inc (g a)))
    intro he
    have h : (⟨g a,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (deg a)⟩ :
        R27Plane65.Bideg d) ∈ V i := by rw [he]; trivial
    exact (show m i = _ from e).not_lt (Or.resolve_left
      (show g a ∈ (D.v i).above (m i) from h) (nz a))
  obtain ⟨q,hq⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V proper
  have ne : q.val ≠ 0 := fun e => hq D.old (Or.inl e)
  refine ⟨q.val,ne,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,fun i a => ?_⟩
  apply ((D.v i).quotient (Seat59.inc_ne (nz a)) (Seat59.inc_ne ne)).mpr
  exact (le_of_not_gt (fun h => hq i (Or.inr h))).trans
    (Finset.inf'_le _ (Finset.mem_univ a))

theorem primitiveFamily (hd : 0 < f.totalDegree) {m : ℕ} {I : Type} (g : I → R)
    (h : ∃ Q : R, Q ≠ 0 ∧ ∀ i, g i * Q ∈ Y.adj.W m) :
    ∃ Q : R, ¬ f - (Y.r:R) ∣ Q ∧ ∀ i, g i * Q ∈ Y.adj.W m := by
  obtain ⟨Q,n,w⟩ := h
  induction Q using WellFounded.induction (measure (fun x : R => x.totalDegree)).wf with
  | h Q ih =>
    by_cases dv : f - (Y.r:R) ∣ Q
    · obtain ⟨H,rfl⟩ := dv
      have ne := right_ne_zero_of_mul n
      refine ih H (degreeDrop Y hd ne) ne (fun i => divide Y ?_)
      rw [mul_left_comm]
      exact w i
    exact ⟨Q,dv,w⟩

theorem fixedFamily (hd : 0 < f.totalDegree) {m : ℕ} (large : Jump Y m)
    {I : Type} [Fintype I] [Nonempty I] (g : I → R)
    (nz : ∀ i, g i ≠ 0) (deg : ∀ i, (g i).totalDegree ≤ f.totalDegree) :
    ∃ Q : R, ¬ f - (Y.r:R) ∣ Q ∧ ∀ i, g i * Q ∈ Y.adj.W m := by
  obtain ⟨q,nq,d,b⟩ := denominator Y.D g nz _ deg
  unfold Jump at large
  dsimp only at large
  rw [Y.adj.rank] at large
  have le := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left d (Y.adj.D*m)) 1) 2
  obtain ⟨H,nh,good⟩ := Seat58.divisible (g := q) (Y.adj.limit m) (le.trans_lt large)
  apply primitiveFamily Y hd g
  refine ⟨H,nh,fun j => (Y.adj.regular _ _).mpr fun i => ?_⟩
  have a := (Y.adj.R i).mul_mem (b i j) ((Y.adj.regular _ _).mp good i)
  rwa [map_mul,mul_assoc,← mul_assoc,div_mul_cancel₀ _ (Seat59.inc_ne nq),← mul_assoc,
    ← map_mul] at a

abbrev g0 := f - (Y.r:R)
def Block (m : ℕ) (Q : R) : Prop :=
  (¬ g0 Y ∣ Q) ∧ Q ∈ Y.adj.W m ∧ g0 Y * Q ∈ Y.adj.W m ∧
    ∀ i, MvPolynomial.X i * Q ∈ Y.adj.W m

theorem samePower (hd : 0 < f.totalDegree) {m : ℕ} (large : Jump Y m) :
    ∃ Q, Block Y m Q := by
  let g : Option (Option (Fin 2)) → R
    | none => 1
    | some none => g0 Y
    | some (some i) => MvPolynomial.X i
  have nz (i) : g i ≠ 0 := by
    rcases i with _|(_|i)
    · exact one_ne_zero
    · exact Y.genuine
    exact MvPolynomial.X_ne_zero i
  have deg (i) : (g i).totalDegree ≤ f.totalDegree := by
    rcases i with _|(_|i)
    · simp [g]
    · exact (R27Terminal63.degreeShift f Y.r).le
    simpa [g] using (show 1 ≤ f.totalDegree from hd)
  obtain ⟨Q,p,w⟩ := fixedFamily Y hd large g nz deg
  exact ⟨Q,p,by simpa [g] using w none,w (some none),fun i => w (some (some i))⟩

/-- The common denominator clears at least the full order of the pole.
The local coefficient is allowed to be zero exactly when its frame is zero
in positive power. The polynomial itself is always nonzero. -/
def ClearsAll (m : ℕ) (Q : R) : Prop :=
  inc Q ≠ 0 ∧ ∀ i, (Y.D.v i).v (inc (g0 Y)) < 0 →
    let c := inc Q * Y.C.a i ^ m
    (c = 0 ↔ Y.C.a i = 0) ∧
      (Y.C.a i ≠ 0 → c ≠ 0 ∧ -(Y.D.v i).v (inc (g0 Y)) ≤ (Y.D.v i).v c)

theorem poleOrders {m : ℕ} (hm : 0 < m) {Q : R} (b : Block Y m Q) : ClearsAll Y m Q := by
  have nq : inc Q ≠ 0 := Seat59.inc_ne (fun z => b.1 (by rw [z]; exact dvd_zero _))
  refine ⟨nq,?_⟩
  intro i _ c
  have iff0 : c = 0 ↔ Y.C.a i = 0 := by
    unfold c
    exact ⟨fun h => eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left nq),
      fun z => by rw [z,zero_pow hm.ne',mul_zero]⟩
  refine ⟨iff0,fun e => ⟨mt iff0.mp e,?_⟩⟩
  have h : inc (g0 Y * Q) * Y.C.a i ^ m ∈ (Y.D.v i).R :=
    (Y.adj.regular _ _).mp b.2.2.1 i
  rw [map_mul,mul_assoc] at h
  have ng := Seat59.inc_ne Y.genuine
  have v := ((Y.D.v i).regular _).mp h |>.resolve_left (mul_ne_zero ng (mt iff0.mp e))
  rw [(Y.D.v i).product ng (mt iff0.mp e)] at v
  exact neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact v)

theorem transverse {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (hd : 2 < f.totalDegree) {m : ℕ} {Q : R} (b : Block Y m Q) (i : Fin 2) (c : ℚ) :
    ¬ g0 Y ∣ MvPolynomial.X i * Q - MvPolynomial.C c * Q := by
  have pr : Prime (g0 Y) := by simpa [g0] using primeLevel hs arc Y.r
  rw [← sub_mul]
  intro dv
  obtain ⟨U,e⟩ := (pr.dvd_or_dvd dv).resolve_right b.1
  have nz : U ≠ 0 := by
    intro z
    rw [z,mul_zero,sub_eq_zero] at e
    have h := congrArg MvPolynomial.totalDegree e
    simp at h
  have le : (MvPolynomial.X i - MvPolynomial.C c : R).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg,← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  rw [e,MvPolynomial.totalDegree_mul_of_isDomain Y.genuine nz,R27Terminal63.degreeShift] at le
  omega

/-- One kernel section and both transverse sections on the original line.
Here the common chart polynomial Q can itself be a product. -/
def Witness (m : ℕ) (Q : R) : Prop :=
  Block Y m Q ∧ ClearsAll Y m Q ∧
    ∃ (k v : Sec Y m) (u : Fin 2 → Sec Y m), read Y m k = g0 Y * Q ∧ read Y m v = Q ∧
      genericRead Y m k ≠ 0 ∧ closedRead Y m k = 0 ∧ closedRead Y m v ≠ 0 ∧
      ∀ i, read Y m (u i) = MvPolynomial.X i * Q ∧
        (∀ c : ℚ, closedRead Y m (u i) ≠ closedMap Y (MvPolynomial.C c) * closedRead Y m v) ∧
        ∀ c : E f, genericRead Y m (u i) ≠ scalar f c * genericRead Y m v

theorem liftBlock {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (hd : 2 < f.totalDegree) {m : ℕ} (hm : 0 < m) {Q : R} (b : Block Y m Q) :
    Witness Y m Q ∧ RestrictionData Y.adj ∧ Simultaneous Y := by
  have nq : Q ≠ 0 := fun z => b.1 (by rw [z]; exact dvd_zero _)
  have diff := transverse Y hs arc hd b
  have w : Witness Y m Q := by
    obtain ⟨k,ek⟩ := b.2.2.1
    obtain ⟨v,ev⟩ := b.2.1
    have e : ∀ i, ∃ u : Sec Y m, read Y m u = MvPolynomial.X i * Q := b.2.2.2
    choose u eu using e
    change read Y _ k = _ at ek
    change read Y _ v = _ at ev
    refine ⟨b,poleOrders Y hm b,k,v,u,ek,ev,?_,(closedKernel Y _ _).mpr
      (ek.symm ▸ dvd_mul_right _ _),fun h => b.1 (ev ▸ (closedKernel Y _ _).mp h),
      fun i => ⟨eu i,?_,?_⟩⟩
    · unfold genericRead
      rw [ek]
      exact (map_ne_zero_iff _ (j_injective f)).mpr (mul_ne_zero Y.genuine nq)
    · intro c eq
      apply diff i c
      rw [← eu i,← ev]
      refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
      rw [map_sub,map_mul,sub_eq_zero]
      exact eq
    intro a eq
    unfold genericRead at eq
    rw [eu,ev] at eq
    obtain ⟨c,hc⟩ := constantRestriction (nonconstant (notConstant arc)) nq
      (genericConstant nq ⟨a,eq⟩) Y.r (by simpa [g0] using b.1)
    exact diff i c (by simpa [g0] using hc)
  refine ⟨w,⟨m,m,Q,MvPolynomial.X 0 * Q,Q,hm,nq,b.2.2.1,b.2.2.2 0,b.2.1,b.1,diff 0⟩,?_⟩
  obtain ⟨_,_,k,v,u,_,_,nk,zk,nv,h⟩ := w
  exact ⟨m,k,u 0,v,hm,nk,zk,nv,(h 0).2⟩

/-- At exactly the tested power and, simultaneously, with the three products
H Q, H P and g H Q for H = Q and P = Xᵢ Q in the doubled power. -/
theorem intrinsic {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (hd : 2 < f.totalDegree) {m : ℕ} (hm : 0 < m)
    (large : 2*f.totalDegree*(Y.adj.D*m+1)+f.totalDegree^2 <
      dimensionOfSections Y.G.π (tensorPow Y.bundle m)) :
    RestrictionData Y.adj ∧ Simultaneous Y ∧
      ∃ Q, Witness Y m Q ∧ Witness Y (m+m) (Q*Q) := by
  have jump : Jump Y m := by
    unfold Jump
    dsimp only
    nlinarith
  obtain ⟨Q,b⟩ := samePower Y (by omega) jump
  obtain ⟨w,r,u⟩ := liftBlock Y hs arc hd hm b
  have pr : Prime (g0 Y) := by simpa [g0] using primeLevel hs arc Y.r
  have bb : Block Y (m+m) (Q*Q) := by
    refine ⟨fun dv => (pr.dvd_or_dvd dv).elim b.1 b.1,Y.adj.multiply b.2.1 b.2.1,?_,fun i => ?_⟩
    · rw [← mul_assoc]; exact Y.adj.multiply b.2.2.1 b.2.1
    rw [← mul_assoc]; exact Y.adj.multiply (b.2.2.2 i) b.2.1
  exact ⟨r,u,Q,w,(liftBlock Y hs arc hd (by omega) bb).1⟩
end Power

section String
open Polynomial
variable {f : R} (Y : Seat59.Fixed f)

theorem descend {m i n : ℕ} {Q : R} (le : i ≤ n)
    (ok : g0 Y ^ n * Q ∈ Y.adj.W m) : g0 Y ^ i * Q ∈ Y.adj.W m := by
  induction n, le using Nat.le_induction with
  | base => exact ok
  | succ n _ ih =>
    apply ih
    apply divide Y
    rw [← mul_assoc,← pow_succ']
    exact ok

theorem scaleIff {m : ℕ} (c : ℚ) (nc : c ≠ 0) (Q : R) :
    MvPolynomial.C c * Q ∈ Y.adj.W m ↔ Q ∈ Y.adj.W m := by
  rw [← MvPolynomial.smul_eq_C_mul]
  refine ⟨fun h => ?_,(Y.adj.W m).smul_mem c⟩
  simpa only [inv_smul_smul₀ nc] using (Y.adj.W m).smul_mem c⁻¹ h

/-- Division saturation at the chosen level leaves no gaps in the string of
parameter multiples. The leading coefficient can be removed over ℚ. -/
theorem saturated (m : ℕ) (p : ℚ[X]) (np : p ≠ 0) (Q : R) (q : Q ∈ Y.adj.W m) :
    atBase (g0 Y) p * Q ∈ Y.adj.W m ↔ g0 Y ^ p.natDegree * Q ∈ Y.adj.W m := by
  induction p using WellFounded.induction (measure (fun a : ℚ[X] => a.natDegree)).wf
    generalizing Q with
  | h p ih =>
    by_cases zero : p.divX = 0
    · have e := divX_eq_zero_iff.mp zero
      have nc : p.coeff 0 ≠ 0 := fun z => np (by rw [e,z,map_zero])
      rw [e,baseC,natDegree_C,pow_zero,one_mul,scaleIff Y _ nc]
    let u := p.divX
    have deg : p.natDegree = u.natDegree + 1 := by
      conv_lhs => rw [← p.divX_mul_X_add]
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,natDegree_mul_X zero]; omega),
        natDegree_mul_X zero]
    have lt : u.natDegree < p.natDegree := by omega
    have recu := ih u lt zero
    have low : MvPolynomial.C (p.coeff 0) * Q ∈ Y.adj.W m := by
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (Y.adj.W m).smul_mem _ q
    have form : atBase (g0 Y) p * Q =
        atBase (g0 Y) u * (g0 Y * Q) + MvPolynomial.C (p.coeff 0) * Q := by
      conv_lhs => rw [← p.divX_mul_X_add]
      rw [map_add,map_mul,baseX,baseC,add_mul,mul_assoc]
    rw [form,deg,pow_succ,mul_assoc,Submodule.add_mem_iff_left _ low]
    constructor
    · intro h
      have next : g0 Y * Q ∈ Y.adj.W m := by
        by_cases z : u.natDegree = 0
        · have c : u.coeff 0 ≠ 0 := fun bad =>
            zero (by change u = 0; rw [eq_C_of_natDegree_eq_zero z,bad,map_zero])
          rwa [eq_C_of_natDegree_eq_zero z,baseC,scaleIff Y _ c] at h
        have prev : atBase (g0 Y) u * Q ∈ Y.adj.W m := by
          apply divide Y
          rw [mul_left_comm]
          exact h
        simpa only [pow_one] using descend Y (i := 1) (by omega : 1 ≤ u.natDegree)
          ((recu Q q).mp prev)
      exact (recu _ next).mp h
    intro h
    have next : g0 Y * Q ∈ Y.adj.W m := by
      rw [← mul_assoc,← pow_succ] at h
      simpa only [pow_one] using descend Y (i := 1) (Nat.succ_pos _) h
    exact (recu _ next).mpr h

theorem lengthBound {m n : ℕ} {Q : R}
    (nq : Q ≠ 0) (h : g0 Y ^ n * Q ∈ Y.adj.W m) :
    n * f.totalDegree + Q.totalDegree ≤ Y.adj.D * m := by
  have degree (a : ℕ) : (g0 Y ^ a).totalDegree = a * f.totalDegree := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ,MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ Y.genuine) Y.genuine,
        ih,R27Terminal63.degreeShift,Nat.succ_mul]
  have b := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (R27Plane65.oldBound Y m h)
  rwa [MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ Y.genuine) nq,degree] at b

def StringAt (m : ℕ) (Q : R) (n : ℕ) : Prop :=
  Q ∈ Y.adj.W m ∧ (¬ g0 Y ∣ Q) ∧
  (∀ i : ℕ, g0 Y ^ i * Q ∈ Y.adj.W m ↔ i ≤ n) ∧
  (∀ P : R, P ∈ Y.adj.W m ↔ ∃ p : ℚ[X], p.natDegree ≤ n ∧ P = atBase (g0 Y) p * Q) ∧
  n * f.totalDegree + Q.totalDegree ≤ Y.adj.D * m ∧
  Module.finrank ℚ (Y.adj.W m) = n+1

theorem stringAt (hd : 0 < f.totalDegree) (comp : Composed Y) (m : ℕ) :
    Y.adj.W m = ⊥ ∨ ∃ Q n, StringAt Y m Q n := by
  rcases comp m with z|⟨Q,q,survive,all⟩
  · exact Or.inl ((Submodule.eq_bot_iff _).mpr z)
  have nq : Q ≠ 0 := fun z => survive (by rw [z]; exact dvd_zero _)
  let ok (i : ℕ) := g0 Y ^ i * Q ∈ Y.adj.W m
  let n := Nat.findGreatest ok (Y.adj.D*m)
  have top : ok n := Nat.findGreatest_spec (Nat.zero_le _) (by simpa [ok] using q)
  have iffPow (i) : ok i ↔ i ≤ n := by
    refine ⟨fun h => Nat.le_findGreatest ?_ h,fun le => descend Y le top⟩
    have := lengthBound Y nq h
    exact (Nat.le_mul_of_pos_right i hd).trans ((Nat.le_add_right _ _).trans this)
  have rep (P : R) :
      P ∈ Y.adj.W m ↔ ∃ p : ℚ[X], p.natDegree ≤ n ∧ P = atBase (g0 Y) p * Q := by
    constructor
    · intro w
      obtain ⟨p,e⟩ := all P w
      let u := p.comp (X + Polynomial.C (Y.r:ℚ))
      have eq : P = atBase (g0 Y) u * Q := by
        rw [e]
        simp [u,atBase,eval₂_comp,g0]
      refine ⟨u,?_,eq⟩
      by_cases z : u = 0
      · simp [z]
      rw [eq] at w
      exact (iffPow _).mp ((saturated Y m u z Q q).mp w)
    rintro ⟨p,le,rfl⟩
    by_cases z : p = 0
    · simp [z]
    exact (saturated Y m p z Q q).mpr ((iffPow _).mpr le)
  refine Or.inr ⟨Q,n,q,survive,iffPow,rep,lengthBound Y nq top,?_⟩
  let F := (LinearMap.mulRight ℚ Q).comp
    ((aeval (g0 Y)).toLinearMap.comp (degreeLT ℚ (n+1)).subtype)
  have act (p : degreeLT ℚ (n+1)) : F p = atBase (g0 Y) p.val * Q := rfl
  have inj : Function.Injective F := by
    intro p r e
    have tr := nonconstant (v := g0 Y) (fun c eq => by
      have h : 0 < (g0 Y).totalDegree := by rw [g0,R27Terminal63.degreeShift]; exact hd
      simp [eq] at h)
    exact Subtype.ext ((transcendental_iff_injective.mp tr) (mul_right_cancel₀ nq e))
  have lm (p : ℚ[X]) : p ∈ degreeLT ℚ (n+1) ↔ p.natDegree ≤ n := by
    by_cases hp : p = 0
    · simp [hp]
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hp,Nat.lt_succ_iff]
  have full : Y.adj.W m = LinearMap.range F := by
    ext P
    rw [rep]
    exact ⟨fun ⟨p,h,e⟩ => ⟨⟨p,(lm _).mpr h⟩,e.symm⟩,
      fun ⟨p,h⟩ => ⟨p.val,(lm _).mp p.property,h.symm.trans (act p)⟩⟩
  rw [full,LinearMap.finrank_range_of_inj inj,(degreeLTEquiv ℚ (n+1)).finrank_eq]
  simp

end String

section Residual
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Smooth62 R27Terminal63 R27Canonical64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {f : R} (Y : Seat59.Fixed f)

theorem rigidInjection (pos : 0 < f.totalDegree) (rigid : RigidPole Y) (m : ℕ) (hm : 0 < m) :
    Function.Injective (closedRead Y m) := by
  intro u v h
  have diff : g0 Y ∣ read Y m u - read Y m v :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub,sub_eq_zero]; exact h))
  obtain ⟨Q,e⟩ := diff
  apply Y.C.E.inject m
  by_cases nq : Q = 0
  · rw [nq,mul_zero] at e
    exact sub_eq_zero.mp e
  have w : g0 Y * Q ∈ Y.adj.W m := by
    rw [← e]
    exact (Y.adj.W m).sub_mem ⟨u,rfl⟩ ⟨v,rfl⟩
  exact ((rigidIff Y).mp rigid ((poleCriterion Y pos).mp ⟨m,Q,hm,nq,w⟩)).elim

theorem commonLimit (hd : 0 < f.totalDegree) (comp : Composed Y) (m : ℕ) :
    Module.finrank ℚ (Y.adj.W m) ≤ Y.adj.D*m / f.totalDegree + 1 ∧
    (RigidPole Y → 0 < m → Module.finrank ℚ (Y.adj.W m) ≤ 1) := by
  rcases stringAt Y hd comp m with z|⟨Q,n,q,nq,h,_,le,eq⟩
  · rw [z,finrank_bot]; simp
  rw [eq]
  refine ⟨Nat.add_le_add_right ((Nat.le_div_iff_mul_le hd).mpr
    ((Nat.le_add_right _ _).trans le)) _,fun rigid hm => ?_⟩
  by_contra! big
  have w := (h 1).mpr (by omega)
  rw [pow_one] at w
  exact (rigidIff Y).mp rigid ((poleCriterion Y hd).mp
    ⟨m,Q,hm,fun z => nq (by rw [z]; exact dvd_zero _),w⟩)

/-- A residual expressed entirely at the same selected level. -/
def Small : Prop :=
  ∀ m, 0 < m → Module.finrank ℚ (Y.adj.W m) ≤ Y.adj.D*m + 1

def ResidueCase : Prop :=
  (RigidPole Y ∧ ∀ m, 0 < m → Function.Injective (closedRead Y m)) ∨
  (Composed Y ∧ ∀ m, (Y.adj.W m = ⊥ ∨ ∃ Q n, StringAt Y m Q n) ∧
    Module.finrank ℚ (Y.adj.W m) ≤ Y.adj.D*m / f.totalDegree + 1 ∧
    (RigidPole Y → 0 < m → Module.finrank ℚ (Y.adj.W m) ≤ 1))

theorem residualCase (hd : 0 < f.totalDegree) (bad : RigidPole Y ∨ Composed Y) :
    ResidueCase Y := bad.imp (fun h => ⟨h,rigidInjection Y hd h⟩)
      (fun c => ⟨c,fun m => ⟨stringAt Y hd c m,commonLimit Y hd c m⟩⟩)

def Geometry (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      ¬ Multiplicative f → Ruled f ∧ (PlaneCoordinate f → LastStep s t f)

theorem reduce (tails : Tails) (work : Geometry tails) : R27Sector65.Remaining tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss bad
  have pos : 0 < f.totalDegree := by omega
  by_cases jump : ∃ m, 0 < m ∧ 2*f.totalDegree*(z.fixed.adj.D*m+1)+f.totalDegree^2 <
      dimensionOfSections z.fixed.G.π (tensorPow z.fixed.bundle m)
  · obtain ⟨m,hm,h⟩ := jump
    have w := intrinsic z.fixed hs arc hd hm h
    exact (noObstruction z.fixed hs hd ns arc (.inl (.inl w.1)) bad).elim
  have low : Small z.fixed := by
    intro m hm
    by_contra! large
    exact noObstruction z.fixed hs hd ns arc (.inl (R27Plane65.sections z.fixed hm large)) bad
  by_cases ring : Multiplicative f
  · exact .inl (multiplicativeSector hs arc ring).1
  exact .inr (work s t f hs hd hi hu ns arc cl ge cmp sm miss low
    (residualCase z.fixed pos bad) ring)

theorem exactGeometry (tails : Tails) : Geometry tails ↔ R27Sector65.Remaining tails := by
  refine ⟨reduce tails,?_⟩
  intro work s t f hs hd hi hu ns arc z P cl ge cmp sm miss _ small _
  have bad : RigidPole z.fixed ∨ Composed z.fixed := small.imp And.left And.left
  exact (work s t f hs hd hi hu ns arc cl ge cmp sm miss bad).resolve_left (noVertical hs ns arc)

theorem sector (tails : Tails) (work : Geometry tails) :
    R27Smooth62.SectorWork target (sectorT further (endGoal tails)) :=
  R27Sector65.sector tails (reduce tails work)

theorem application (tv : Row27.TVSpec) (tails : Tails) (work : Geometry tails)
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv tails (sector tails work) planes
end Residual
end R27Sector66
