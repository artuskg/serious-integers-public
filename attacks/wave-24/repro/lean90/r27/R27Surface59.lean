import R27Model58
import R27Classification58
import R27Area58

noncomputable section
namespace Seat59
open Row27 Seat54 Seat57 Seat58 Filter
open Seat56 hiding inc
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
attribute [local instance] Seat58.Atlas.fin Seat58.Archimedean.fin Seat58.Patch.ring Seat58.Patch.op
local instance : NumberField ground := ⟨⟩
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {X : Scheme.{0}} {π : X ⟶ sp ℚ} {L : X.Modules}
  {f : BinaryPolynomial} {r : ℕ} {ι : sp BinaryPolynomial ⟶ X}
  {m : Model π L} {b : StalkCoordinates L}


/-! Standard degree-zero Rees charts, as subrings of the same function
field. Saturation takes place before adjoining fractions. -/
section Rees

def rationalize (A : Subring Kxy) : Subring Kxy where
  carrier := {z | ∃ n : ℕ, n ≠ 0 ∧ n*z ∈ A}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  one_mem' := ⟨1,one_ne_zero,by simp⟩
  neg_mem' := by
    rintro x ⟨n,h,hx⟩
    exact ⟨n,h,by rw [mul_neg]; exact A.neg_mem hx⟩
  mul_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨k,hk,hy⟩
    exact ⟨n*k,mul_ne_zero hn hk,by rw [Nat.cast_mul,mul_mul_mul_comm]; exact A.mul_mem hx hy⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨k,hk,hy⟩
    refine ⟨n*k,mul_ne_zero hn hk,?_⟩
    rw [Nat.cast_mul,mul_add,mul_assoc _ _ y,mul_comm (n:Kxy),mul_assoc]
    exact A.add_mem (A.mul_mem (show (k:Kxy) ∈ A by simp) hx) (A.mul_mem (show (n:Kxy) ∈ A by simp) hy)

theorem base_le (A : Subring Kxy) : A ≤ rationalize A :=
  fun _ h => ⟨1,one_ne_zero,by rwa [Nat.cast_one,one_mul]⟩

theorem rat_le {A C : Subring Kxy} (h : A ≤ C) : rationalize A ≤ rationalize C := by
  rintro z ⟨n,hn,hz⟩
  exact ⟨n,hn,h hz⟩

def rees (A : Subring Kxy) (J : Set Kxy) (d : Kxy) :=
  A ⊔ Subring.closure ((fun z => z/d) '' J)

theorem reesFraction (A : Subring Kxy) (J : Set Kxy) (d : Kxy) {z : Kxy} (hz : z ∈ J) :
    z/d ∈ rees A J d :=
  (show Subring.closure _ ≤ rees A J d from le_sup_right)
    (Subring.subset_closure ⟨_,hz,rfl⟩)

/-- J is the generic centre ideal as a set in K. Its contraction is literal
intersection. Works without smoothness of the closure or a rational centre. -/
theorem reesGeneric (A : Subring Kxy) (J : Set Kxy) (hJ : J ⊆ rationalize A)
    (mul : ∀ (n : ℕ) z, z ∈ J → n*z ∈ J) (d : Kxy) :
    rationalize (rees A (J ∩ (A : Set Kxy)) d) = rees (rationalize A) J d := by
  let C := rees (rationalize A) J d
  have le : rees A (J ∩ (A : Set Kxy)) d ≤ C := by
    refine sup_le ((base_le A).trans le_sup_left) (Subring.closure_le.mpr ?_)
    rintro _ ⟨z,hz,rfl⟩
    exact reesFraction _ _ _ hz.1
  apply le_antisymm
  · rintro z ⟨n,hn,hz⟩
    have hu : (n : Kxy)⁻¹ ∈ rationalize A :=
      ⟨n,hn,by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]; exact A.one_mem⟩
    have h := C.mul_mem ((show rationalize A ≤ C from le_sup_left) hu) (le hz)
    rwa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)] at h
  · refine sup_le (rat_le le_sup_left) (Subring.closure_le.mpr ?_)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn,h⟩ := hJ hz
    exact ⟨n,hn,by rw [← mul_div_assoc]; exact reesFraction _ _ _ ⟨mul n z hz,h⟩⟩

theorem unchanged (A : Subring Kxy) (J : Set Kxy) (d : Kxy) (h : J ⊆ A)
    (unit : d⁻¹ ∈ A) : rees A J d = A := by
  refine le_antisymm (sup_le le_rfl (Subring.closure_le.mpr ?_)) le_sup_left
  rintro _ ⟨z,hz,rfl⟩
  change z/d ∈ A
  rw [div_eq_mul_inv]
  exact A.mul_mem (h hz) unit

/-- Termination from the actual intersection drop. Step is a relation on
models, with the residue degree and base multiplicity retained as labels. -/
theorem terminate {S : Type 1} (mass : S → ℕ) (free : S → Prop)
    (step : S → S → ℕ → ℕ → Prop)
    (next : ∀ x, ¬ free x → ∃ y d k, step x y d k ∧ 0 < d ∧ 0 < k ∧
      mass y + d*k^2 = mass x) (x : S) :
    ∃ y, free y ∧ Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) x y := by
  by_cases done : free x
  · exact ⟨x,done,.refl⟩
  obtain ⟨y,d,k,move,hd,hk,eq⟩ := next x done
  have lt : mass y < mass x := eq ▸ Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨z,hz,path⟩ := terminate mass free step next y
  exact ⟨z,hz,.head ⟨d,k,move⟩ path⟩
termination_by mass x

end Rees

/-! The open plane on a generic fibre is forced by the integral open.
The pushout works over any subring of the rationals. -/
section Ground
open CategoryTheory.Limits
variable {B : ℕ} {S : Type} [CommRing S]

theorem ratAgreement {T : Type} [CommRing T] (j : S →+* ℚ) (hj : Function.Injective j)
    (c : ℚ →+* T) (u : S →+* T) : u = c.comp j := by
  apply RingHom.ext
  intro a
  let q := j a
  have h : (q.den:S) * a = (q.num:S) := by
    apply hj
    rw [map_mul,map_natCast,map_intCast]
    exact (mul_comm _ _).trans ((div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp
      q.num_div_den).symm
  have e := congrArg u h
  rw [map_mul,map_natCast,map_intCast] at e
  have e' := congrArg (c.comp j) h
  rw [map_mul,map_natCast,map_intCast] at e'
  have hu : IsUnit (q.den : T) := by
    rw [← map_natCast c]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr q.den_ne_zero)).map _
  exact hu.mul_left_cancel (e.trans e'.symm)

theorem planePushout (hB : B ≠ 0) (j : S →+* ℚ) (hj : Function.Injective j)
    (u : S →+* OpenPlane B) :
    IsPushout (CommRingCat.ofHom j) (CommRingCat.ofHom u)
      (CommRingCat.ofHom (algebraMap ℚ BinaryPolynomial)) (CommRingCat.ofHom (genericPlane hB)) := by
  let d (s : PushoutCocone (CommRingCat.ofHom j) (CommRingCat.ofHom u)) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom s.inl.hom
      (fun i => s.inr.hom (algebraMap ZPlane (OpenPlane B) (MvPolynomial.X i))))
  have comm : CommRingCat.ofHom j ≫ CommRingCat.ofHom (algebraMap ℚ BinaryPolynomial) =
      CommRingCat.ofHom u ≫ CommRingCat.ofHom (genericPlane hB) :=
    CommRingCat.hom_ext (ratAgreement j hj _ ((genericPlane hB).comp u)).symm
  refine ⟨⟨comm⟩,⟨PushoutCocone.IsColimit.mk comm d (fun s => CommRingCat.hom_ext
    (RingHom.ext_rat _ _)) ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (B : ZPlane))
    apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
    intro i
    change (d s).hom (genericPlane hB (algebraMap ZPlane _ (MvPolynomial.X i))) = _
    rw [genericPlane,IsLocalization.Away.lift_eq,toQ,MvPolynomial.map_X]
    exact MvPolynomial.eval₂Hom_X' _ _ i
  · intro s m _ hr
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _)
    intro i
    have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr)
      (algebraMap ZPlane (OpenPlane B) (MvPolynomial.X i))
    change m.hom (genericPlane hB (algebraMap ZPlane _ (MvPolynomial.X i))) = _ at e
    rw [genericPlane,IsLocalization.Away.lift_eq,toQ,MvPolynomial.map_X] at e
    rw [e]
    exact (MvPolynomial.eval₂Hom_X' s.inl.hom
      (fun k => s.inr.hom (algebraMap ZPlane (OpenPlane B) (MvPolynomial.X k))) i).symm

theorem planePullback (hB : B ≠ 0) (j : S →+* ℚ) (hj : Function.Injective j)
    (u : sp (OpenPlane B) ⟶ sp S) :
    IsPullback (spMap (genericPlane hB)) (spMap (algebraMap ℚ BinaryPolynomial)) u (spMap j) := by
  obtain ⟨t,rfl⟩ := Spec.map_surjective u
  exact (planePushout hB j hj t.hom).op.map Scheme.Spec

/-- Only the integral open immersion and the generic fibre of the proper
model are supplied. No rational chart, density or inside premise. -/
def fromOpen (M : CountingModel π) [Smooth π] [IsProper π] [IsIntegral X]
    (hB : B ≠ 0) (u : sp (OpenPlane B) ⟶ M.Y) [op : IsOpenImmersion u] : Seat58.Base := by
  have full := planePullback hB (integers M.S₀).val.toRingHom
    (fun _ _ h => Subtype.ext h) (u ≫ M.model)
  let g := spMap (genericPlane hB)
  let v := spMap (algebraMap ℚ BinaryPolynomial)
  have e : (g ≫ u) ≫ M.model = v ≫ spMap (integers M.S₀).val.toRingHom :=
    (Category.assoc _ _ _).trans full.w
  let i := M.genericFibre.lift (g ≫ u) v e
  have square : i ≫ M.j = g ≫ u := M.genericFibre.lift_fst _ _ _
  have base : i ≫ π = v := M.genericFibre.lift_snd _ _ _
  have sub : IsPullback g i u M.j := by
    have eq : IsPullback g (i ≫ π) (u ≫ M.model) (spMap (integers M.S₀).val.toRingHom) := by
      rw [base]; exact full
    exact eq.of_bot square.symm M.genericFibre
  have oi : IsOpenImmersion i := IsOpenImmersion.of_isPullback sub op
  refine ⟨X,π,inferInstance,inferInstance,inferInstance,i,oi,base,
    i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _),M,B,hB,u,op,square.symm,?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := M.j) y x hy
  exact ⟨sub.isoPullback.inv z,by rw [← Scheme.Hom.comp_apply,sub.isoPullback_inv_snd,hz]⟩

end Ground

/-- The equality of subrings really computes a localization, with the
inclusion as structure map. -/
theorem localized (A : Subring Kxy) :
    letI := (Subring.inclusion (base_le A)).toAlgebra
    IsLocalization (positive A) (rationalize A) := by
  let _ := (Subring.inclusion (base_le A)).toAlgebra
  refine ⟨⟨?_,?_,?_⟩⟩
  · intro y
    obtain ⟨n,hn,he⟩ := Submonoid.mem_map.mp y.property
    change (n:A) = y.val at he
    rw [← he,map_natCast]
    have h := Nat.cast_ne_zero (R := Kxy) |>.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn)
    refine isUnit_iff_exists_inv.mpr ⟨⟨(n:Kxy)⁻¹,n,mem_nonZeroDivisors_iff_ne_zero.mp hn,
      by rw [mul_inv_cancel₀ h]; exact A.one_mem⟩,Subtype.ext ?_⟩
    rw [Subring.coe_mul,Subring.coe_natCast]
    exact mul_inv_cancel₀ h
  · intro x
    obtain ⟨n,hn,h⟩ := x.property
    have hm : (n:A) ∈ positive A :=
      Submonoid.mem_map.mpr ⟨n,mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩
    refine ⟨(⟨n*x.val,h⟩,⟨n,hm⟩),Subtype.ext ?_⟩
    change x.val * ((n:A) : Kxy) = n * x.val
    rw [Subring.coe_natCast,mul_comm]
  · intro x y h
    obtain rfl := Subring.inclusion_injective (base_le A) h
    exact ⟨1,rfl⟩

theorem localizedSquare {S A C : Type} [CommRing S] [CommRing A] [CommRing C]
    [Algebra A C] [IsLocalization (positive A) C] (j : S →+* ℚ) (hj : Function.Injective j)
    (u : S →+* A) (q : ℚ →+* C) :
    IsPullback (spMap (algebraMap A C)) (spMap q) (spMap u) (spMap j) := by
  have square : IsPushout (CommRingCat.ofHom j) (CommRingCat.ofHom u)
      (CommRingCat.ofHom q) (CommRingCat.ofHom (algebraMap A C)) := by
    have unit (s : CategoryTheory.Limits.PushoutCocone (CommRingCat.ofHom j)
        (CommRingCat.ofHom u)) (y : positive A) : IsUnit (s.inr.hom y.val) := by
      obtain ⟨n,hn,he⟩ := Submonoid.mem_map.mp y.property
      change (n:A) = y.val at he
      rw [← he,map_natCast,← map_natCast s.inl.hom]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn))).map _
    have comm : CommRingCat.ofHom j ≫ CommRingCat.ofHom q =
        CommRingCat.ofHom u ≫ CommRingCat.ofHom (algebraMap A C) :=
      CommRingCat.hom_ext (ratAgreement j hj q ((algebraMap A C).comp u)).symm
    refine ⟨⟨comm⟩,⟨CategoryTheory.Limits.PushoutCocone.IsColimit.mk comm
      (fun s => CommRingCat.ofHom (IsLocalization.lift (S := C) (unit s)))
      (fun _ => CommRingCat.hom_ext (RingHom.ext_rat _ _)) ?_ ?_⟩⟩
    · intro s
      exact CommRingCat.hom_ext (RingHom.ext (fun x => IsLocalization.lift_eq (unit s) x))
    · intro s m _ h
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (positive A)
      exact (congrArg CommRingCat.Hom.hom h).trans
        (RingHom.ext (fun x => (IsLocalization.lift_eq (unit s) x).symm))
  exact square.op.map Scheme.Spec

/-- Actual Spec pullback of the standard chart of the contracted ideal. -/
theorem reesSquare (A : Subring Kxy) (J : Set Kxy) (hJ : J ⊆ rationalize A)
    (mul : ∀ (n : ℕ) z, z ∈ J → n*z ∈ J) (d : Kxy) :
    let R := rees A (J ∩ (A : Set Kxy)) d
    let T := rees (rationalize A) J d
    ∃ ρ : R →+* T, Function.Injective ρ ∧ (∀ x, (ρ x : Kxy) = (x : Kxy)) ∧
      ∀ (u : 𝓞 ℚ →+* R) (q : ℚ →+* T), IsPullback (spMap ρ) (spMap q) (spMap u)
        (spMap (algebraMap (𝓞 ℚ) ℚ)) := by
  dsimp only
  rw [← reesGeneric A J hJ mul d]
  let R := rees A (J ∩ (A : Set Kxy)) d
  let _ := (Subring.inclusion (base_le R)).toAlgebra
  let _ := localized R
  exact ⟨Subring.inclusion (base_le R),Subring.inclusion_injective _,fun _ => rfl,
    fun u q => localizedSquare _ (IsFractionRing.injective _ _) u q⟩

/-- In particular both structure maps of the previous square exist. -/
def constants (A : Subring Kxy) : ℚ →+* rationalize A :=
  (algebraMap ℚ Kxy).codRestrict (rationalize A) (by
    intro q
    refine ⟨q.den,q.den_ne_zero,?_⟩
    have h : (q.den : ℚ) * q = q.num :=
      (mul_comm _ _).trans ((div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp
        q.num_div_den).symm
    rw [← map_natCast (algebraMap ℚ Kxy),← map_mul,h,map_intCast]
    simp)

def integersMap (A : Subring Kxy) : 𝓞 ℚ →+* A :=
  (Int.castRingHom A).comp Rat.ringOfIntegersEquiv.toRingHom

theorem reesFibre (A : Subring Kxy) (J : Set Kxy) (hJ : J ⊆ rationalize A)
    (mul : ∀ (n : ℕ) z, z ∈ J → n*z ∈ J) (d : Kxy) :
    let R := rees A (J ∩ (A : Set Kxy)) d
    let T := rees (rationalize A) J d
    ∃ (ρ : R →+* T) (q : ℚ →+* T), Function.Injective ρ ∧ (∀ x, (ρ x : Kxy) = (x : Kxy)) ∧
      IsPullback (spMap ρ) (spMap q) (spMap (integersMap R)) (spMap (algebraMap (𝓞 ℚ) ℚ)) := by
  obtain ⟨ρ,hi,he,h⟩ := reesSquare A J hJ mul d
  let q := (Subring.inclusion (show rationalize A ≤ rees (rationalize A) J d from le_sup_left)).comp
    (constants A)
  exact ⟨ρ,q,hi,he,h _ _⟩

abbrev every := integers (k := ℚ) ∅

def allIntegers : 𝓞 ℚ ≃+* every :=
  RingEquiv.ofBijective (algebraMap (𝓞 ℚ) every) (by
    constructor
    · intro a b h
      exact IsFractionRing.injective (𝓞 ℚ) ℚ (congrArg (fun z : every => z.val) h)
    · intro q
      obtain ⟨a,ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
        (R := 𝓞 ℚ) ℚ q.val (fun v => q.property v (by simp))
      exact ⟨a,Subtype.ext ha⟩)

def transportBase : sp (𝓞 ℚ) ≅ sp every :=
  Scheme.Spec.mapIso allIntegers.symm.toCommRingCatIso.op

theorem transportSquare : spMap (algebraMap (𝓞 ℚ) ℚ) ≫ transportBase.hom =
    spMap every.val.toRingHom := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom allIntegers.symm.toRingHom) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact congrArg Subtype.val (allIntegers.apply_symm_apply a)

/-- The same Y and generic inclusion serve for counting and for the metric. -/
def counting {Y : Scheme.{0}} (p : Y ⟶ sp (𝓞 ℚ)) [IsProper p] (j : X ⟶ Y)
    (g : IsPullback j π p (spMap (algebraMap (𝓞 ℚ) ℚ))) : CountingModel π where
  S₀ := ∅
  Y := Y
  model := p ≫ transportBase.hom
  proper := inferInstance
  j := j
  genericFibre := g.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) transportBase
    (by simp) (by simp) (by simp) (by simp [transportSquare])

structure IntegralPlane where
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  smooth : Smooth π
  proper : IsProper π
  integral : IsIntegral X
  Y : Scheme.{0}
  p : Y ⟶ sp (𝓞 ℚ)
  project : IsProper p
  j : X ⟶ Y
  generic : IsPullback j π p (spMap (algebraMap (𝓞 ℚ) ℚ))
  B : ℕ
  pos : B ≠ 0
  u : sp (OpenPlane B) ⟶ Y
  op : IsOpenImmersion u

attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral
  IntegralPlane.project IntegralPlane.op

def IntegralPlane.base (G : IntegralPlane) : Seat58.Base :=
  fromOpen (counting G.p G.j G.generic) G.pos G.u (op := G.op)

def IntegralPlane.height (G : IntegralPlane) {N : G.X.Modules} (E : G.Y.Modules)
    (line : IsLine E) (e : pb G.j E ≅ N) : Model G.π N :=
  ⟨G.Y,G.p,G.project,G.j,G.generic,E,line,e⟩

/-- The reduced union of infinity with the selected fibre. -/
def divisor (G : Seat58.Base) (f : BinaryPolynomial) (r : ℕ) : G.X.IdealSheafData :=
  let _ := G.openPlane
  let U := PrimeSpectrum.basicOpen (f - r)
  .vanishingIdeal ⟨(G.ι '' (U : Set (PrimeSpectrum BinaryPolynomial)))ᶜ,(G.ι.isOpenEmbedding.isOpenMap _ U.isOpen).isClosed_compl⟩

theorem support (G : Seat58.Base) (f : BinaryPolynomial) (r : ℕ) :
    ((divisor G f r).support : Set G.X) =
    (G.ι '' (PrimeSpectrum.basicOpen (f - r) : Set (PrimeSpectrum BinaryPolynomial)))ᶜ := by
  unfold divisor
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

theorem traceIff (G : Seat58.Base) (f : BinaryPolynomial) (r : ℕ)
    (q : PrimeSpectrum BinaryPolynomial) :
    G.ι q ∈ (divisor G f r).support ↔ f - r ∈ q.asIdeal := by
  let _ := G.openPlane
  change G.ι q ∈ ((divisor G f r).support : Set G.X) ↔ _
  rw [support,Set.mem_compl_iff]
  constructor
  · exact fun h => by
      by_contra he
      exact h ⟨q,(PrimeSpectrum.mem_basicOpen _ _).mpr he,rfl⟩
  rintro h ⟨x,hx,he⟩
  obtain rfl := G.ι.isOpenEmbedding.injective he
  exact (PrimeSpectrum.mem_basicOpen _ _).mp hx h

theorem reduced (G : Seat58.Base) (f : BinaryPolynomial) (r : ℕ) :
    (divisor G f r).radical = divisor G f r := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  unfold divisor
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  exact SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

theorem normal {Δ : X.IdealSheafData} (simple : HasSimpleNormalCrossings Δ) :
    HasNormalCrossings Δ := by
  intro x
  refine ⟨X,𝟙 X,inferInstance,x,rfl,?_⟩
  rw [Scheme.IdealSheafData.comap_id]
  exact simple x

theorem selected {Δ : X.IdealSheafData} {K F : X.Modules} (k : Canonical π K)
    (l : LineOf Δ F) : IsLogCanonicalBundle π Δ (logCanonicalBundle π Δ) := by
  let _ : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  exact Classical.epsilon_spec ⟨tensor K F,K,F,k,l,⟨Iso.refl _⟩⟩
/-! Boundary orders, including conjugate closed components. The order at zero
is never used. -/
structure Place where
  R : Subring Kxy
  v : Kxy → ℤ
  regular : ∀ z, z ∈ R ↔ z = 0 ∨ 0 ≤ v z
  product : ∀ {z w}, z ≠ 0 → w ≠ 0 → v (z*w) = v z + v w
  sum : ∀ {z w}, z ≠ 0 → w ≠ 0 → z+w ≠ 0 → min (v z) (v w) ≤ v (z+w)
  constant : ∀ q : ℚ, q ≠ 0 → v (inc (MvPolynomial.C q)) = 0

theorem inc_ne {P : BinaryPolynomial} (h : P ≠ 0) : inc P ≠ 0 :=
  (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr h

namespace Place
variable (p : Place)
theorem one : p.v 1 = 0 := by simpa using p.constant 1 one_ne_zero

theorem power {a : Kxy} (ha : a ≠ 0) (j : ℕ) :
    p.v (a^j) = j * p.v a := by
  induction j with
  | zero => simp [p.one]
  | succ j ih => rw [pow_succ,p.product (pow_ne_zero _ ha) ha,ih,Nat.cast_succ,add_mul,one_mul]

theorem quotient {a b : Kxy} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / b ∈ p.R ↔ p.v b ≤ p.v a := by
  have h := p.product (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at h
  rw [p.regular, or_iff_right (div_ne_zero ha hb)]
  omega

def above (n : ℤ) : Submodule ℚ BinaryPolynomial where
  carrier := {P | P = 0 ∨ n < p.v (inc P)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro P Q (rfl|hp) (rfl|hq)
    · exact Or.inl (add_zero _)
    · simpa only [zero_add, Set.mem_ofPred_eq] using
        (Or.inr hq : Q = 0 ∨ n < p.v (inc Q))
    · simpa only [add_zero, Set.mem_ofPred_eq] using
        (Or.inr hp : P = 0 ∨ n < p.v (inc P))
    change P + Q = 0 ∨ _
    by_cases a : P = 0
    · rw [a,zero_add]; exact Or.inr hq
    by_cases b : Q = 0
    · rw [b,add_zero]; exact Or.inr hp
    refine or_iff_not_imp_left.mpr fun h => ?_
    rw [map_add]
    exact lt_of_lt_of_le (lt_min hp hq)
      (p.sum (inc_ne a) (inc_ne b) (by rw [← map_add]; exact inc_ne h))
  smul_mem' := by
    intro q P h
    change q • P = 0 ∨ _
    by_cases a : q = 0
    · simp [a]
    by_cases b : P = 0
    · simp [b]
    right
    rw [MvPolynomial.smul_eq_C_mul,map_mul,p.product (inc_ne (MvPolynomial.C_ne_zero.mpr a))
      (inc_ne b),p.constant q a,zero_add]
    exact Or.resolve_left h b

theorem vertical (f : BinaryPolynomial) :
    {n : ℕ | f - n ∈ p.above 0}.Finite := by
  apply Set.Subsingleton.finite
  intro n hn m hm
  by_contra ne
  have h := (p.above 0).sub_mem hm hn
  rw [sub_sub_sub_cancel_left] at h
  have hq : (n:ℚ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have e : (n:BinaryPolynomial) - (m:BinaryPolynomial) = MvPolynomial.C ((n:ℚ) - m) := by simp
  rw [e] at h
  exact (p.constant _ hq).not_gt (Or.resolve_left h (MvPolynomial.C_ne_zero.mpr hq))

theorem inverse {z : BinaryPolynomial} (h : z ∉ p.above 0) : (inc z)⁻¹ ∈ p.R := by
  have hz : z ≠ 0 := fun e => h (Or.inl e)
  rw [← one_div,p.quotient one_ne_zero (inc_ne hz),p.one]
  exact le_of_not_gt (fun e => h (Or.inr e))

end Place

structure Boundary where
  I : Type
  fin : Finite I
  v : I → Place
  old : I
  degree : ∀ P : BinaryPolynomial, P ≠ 0 → (v old).v (inc P) = -(P.totalDegree : ℤ)

attribute [local instance] Boundary.fin

/-- One exclusion for the entire boundary, all corners, ramification and singular fibres. -/
theorem transverse (D : Boundary) (f : BinaryPolynomial) (bad : Fin 3 → Set ℕ)
    (finite : ∀ i, (bad i).Finite) :
    ∃ r : ℕ, f - r ≠ 0 ∧ (∀ i, r ∉ bad i) ∧ ∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R := by
  obtain ⟨r,h⟩ := ((Set.finite_iUnion finite).union
    (Set.finite_iUnion (fun i => (D.v i).vertical f))).exists_notMem
  have hr (i) : f - r ∉ (D.v i).above 0 :=
    fun e => h (Or.inr (Set.mem_iUnion.mpr ⟨i,e⟩))
  exact ⟨r,fun e => hr D.old (Or.inl e),fun i e => h (Or.inl (Set.mem_iUnion.mpr ⟨i,e⟩)),
    fun i => (D.v i).inverse (hr i)⟩

/-- One avoidance argument works for every finite set of requested ratios.
Each forbidden set is the subspace of polynomials with too high an order. -/
theorem avoid (D : Boundary) {J : Type} [Fintype J] [Nonempty J]
    (g : J → BinaryPolynomial) (hg : ∀ i, g i ≠ 0) :
    ∃ d : BinaryPolynomial, d ≠ 0 ∧ ∀ i a, inc (g a) / inc d ∈ (D.v i).R := by
  let m (i : D.I) := Finset.univ.inf' Finset.univ_nonempty (fun a => (D.v i).v (inc (g a)))
  have proper (i : D.I) : (D.v i).above (m i) ≠ ⊤ := by
    obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => (D.v i).v (inc (g a)))
    intro he
    have h : g a ∈ (D.v i).above (m i) := by rw [he]; trivial
    exact (show m i = _ from e).not_lt (Or.resolve_left h (hg a))
  obtain ⟨d,hd⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => (D.v i).above (m i)) proper
  have ne : d ≠ 0 := fun e => hd D.old (Or.inl e)
  refine ⟨d,ne,fun i a => ((D.v i).quotient (inc_ne (hg a)) (inc_ne ne)).mpr ?_⟩
  exact (le_of_not_gt (fun h => hd i (Or.inr h))).trans
    (Finset.inf'_le _ (Finset.mem_univ a))

/-! A nonempty test of the order calculus on the actual rational function
field. This is the strict line at infinity, not a resolved pencil. -/
namespace Old
open MvPolynomial

theorem repr (x : Kxy) (h : x ≠ 0) :
    ∃ P Q : BinaryPolynomial, P ≠ 0 ∧ Q ≠ 0 ∧ inc P / inc Q = x := by
  obtain ⟨P,Q,hQ,e⟩ := IsFractionRing.div_surjective BinaryPolynomial x
  refine ⟨P,Q,?_,mem_nonZeroDivisors_iff_ne_zero.mp hQ,e⟩
  rintro rfl
  simp [← e] at h

def v (x : Kxy) : ℤ :=
  if h : x ≠ 0 then
    ((repr x h).choose_spec.choose.totalDegree : ℤ) - (repr x h).choose.totalDegree
  else 0

theorem frac {P Q : BinaryPolynomial} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    v (inc P / inc Q) = (Q.totalDegree : ℤ) - P.totalDegree := by
  have h := div_ne_zero (inc_ne hP) (inc_ne hQ)
  rw [v,dite_eq_left h]
  obtain ⟨ha,hb,e⟩ := (repr _ h).choose_spec.choose_spec
  have a := (div_eq_div_iff (inc_ne hb) (inc_ne hQ)).mp e
  rw [← map_mul,← map_mul] at a
  have eq := congrArg MvPolynomial.totalDegree (IsFractionRing.injective BinaryPolynomial Kxy a)
  rw [totalDegree_mul_of_isDomain ha hQ,totalDegree_mul_of_isDomain hP hb] at eq
  omega

theorem polynomial (P : BinaryPolynomial) (hp : P ≠ 0) :
    v (inc P) = -(P.totalDegree : ℤ) := by
  simpa using frac hp one_ne_zero

theorem prod {z w : Kxy} (hz : z ≠ 0) (hw : w ≠ 0) : v (z*w) = v z + v w := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := repr z hz
  obtain ⟨R,S,hR,hS,rfl⟩ := repr w hw
  rw [div_mul_div_comm,← map_mul,← map_mul,frac (mul_ne_zero hP hR) (mul_ne_zero hQ hS),
    frac hP hQ,frac hR hS,totalDegree_mul_of_isDomain hQ hS,totalDegree_mul_of_isDomain hP hR]
  omega

theorem add {z w : Kxy} (hz : z ≠ 0) (hw : w ≠ 0) (h : z+w ≠ 0) :
    min (v z) (v w) ≤ v (z+w) := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := repr z hz
  obtain ⟨R,S,hR,hS,rfl⟩ := repr w hw
  rw [div_add_div _ _ (inc_ne hQ) (inc_ne hS),← map_mul,← map_mul,← map_mul,← map_add] at h ⊢
  have hn : P*S+Q*R ≠ 0 := by
    intro e
    rw [e,map_zero,zero_div] at h
    contradiction
  rw [frac hn (mul_ne_zero hQ hS),frac hP hQ,frac hR hS,totalDegree_mul_of_isDomain hQ hS]
  have e := totalDegree_add (P*S) (Q*R)
  rw [totalDegree_mul_of_isDomain hP hS,totalDegree_mul_of_isDomain hQ hR] at e
  omega

def ringAt : Subring Kxy where
  carrier := {z | z = 0 ∨ 0 ≤ v z}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (by simpa using (polynomial 1 one_ne_zero).ge)
  add_mem' := by
    intro x y hx hy
    by_cases ex : x = 0
    · rwa [ex,zero_add]
    by_cases ey : y = 0
    · rwa [ey,add_zero]
    exact or_iff_not_imp_left.mpr fun h => (le_min (Or.resolve_left hx ex)
      (Or.resolve_left hy ey)).trans (add ex ey h)
  mul_mem' := by
    intro x y hx hy
    by_cases ex : x = 0
    · exact Or.inl (by rw [ex,zero_mul])
    by_cases ey : y = 0
    · exact Or.inl (by rw [ey,mul_zero])
    right
    rw [prod ex ey]
    exact add_nonneg (Or.resolve_left hx ex) (Or.resolve_left hy ey)
  neg_mem' := by
    intro x hx
    by_cases ex : x = 0
    · exact Or.inl (by rw [ex,neg_zero])
    have h : v (-1) = 0 := by simpa using polynomial (-1) (by simp)
    right
    rw [← neg_one_mul,prod (by simp) ex,h,zero_add]
    exact Or.resolve_left hx ex

def line : Place :=
  ⟨ringAt,v,fun _ => Iff.rfl,prod,add,fun q h => by
    rw [polynomial _ (C_ne_zero.mpr h),totalDegree_C]; simp⟩

def boundary : Boundary := ⟨Unit,inferInstance,fun _ => line,(),polynomial⟩

theorem control (k : Fin 2) : inc (MvPolynomial.X k) ∉ line.R ∧
    inc (MvPolynomial.X k) / inc (MvPolynomial.X 0) ∈ line.R := by
  have hv (i : Fin 2) : line.v (inc (MvPolynomial.X i)) = -1 := by
    change v _ = _
    rw [polynomial _ (X_ne_zero i),totalDegree_X]; simp
  rw [line.regular,line.quotient (inc_ne (X_ne_zero _)) (inc_ne (X_ne_zero _)),hv,hv]
  exact ⟨fun h => (by decide : ¬(0:ℤ) ≤ -1) (h.resolve_left (inc_ne (X_ne_zero _))),le_rfl⟩

end Old

/-! Local extension in effective equations. A chart can meet any number of
boundary primes. Its reduced boundary has equation h. Only division modulo
the first power of h is required of the chart. -/
def cleared (A : Subring Kxy) (h : Kxy) (hh : h ∈ A) : Subring Kxy where
  carrier := {z | ∃ n : ℕ, z*h^n ∈ A}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨k,hk⟩
    refine ⟨n+k,?_⟩
    rw [add_mul,pow_add,← mul_assoc,mul_comm (h^n),← mul_assoc]
    exact A.add_mem (A.mul_mem hn (A.pow_mem hh k)) (A.mul_mem hk (A.pow_mem hh n))
  neg_mem' := by
    rintro x ⟨n,hn⟩
    exact ⟨n,by rw [neg_mul]; exact A.neg_mem hn⟩
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨k,hk⟩
    exact ⟨n+k,by rw [pow_add,mul_mul_mul_comm]; exact A.mul_mem hn hk⟩

structure AffineTest (D : Boundary) (a : D.I → Kxy) where
  A : Subring Kxy
  h : Kxy
  ne : h ≠ 0
  eqn : h ∈ A
  branch : Set D.I
  order : ∀ i ∈ branch, (D.v i).v h = 1
  includeRing : ∀ i ∈ branch, A ≤ (D.v i).R
  reduced : ∀ z ∈ A, (∀ i ∈ branch, 0 < (D.v i).v z) → z/h ∈ A
  rat : ∀ q : ℚ, inc (MvPolynomial.C q) ∈ A
  vars : ∀ i, inc (MvPolynomial.X i) ∈ cleared A h eqn
  frame : Kxy
  away : frame ∈ cleared A h eqn
  change : ∀ i ∈ branch, ∃ u ∈ (D.v i).R, u⁻¹ ∈ (D.v i).R ∧ u ≠ 0 ∧ frame = a i * u

variable {D : Boundary} {a : D.I → Kxy}

theorem AffineTest.cancel (T : AffineTest D a) (z : Kxy)
    (hz : z ∈ cleared T.A T.h T.eqn)
    (hv : ∀ i ∈ T.branch, z ∈ (D.v i).R) : z ∈ T.A := by
  obtain ⟨n,hn⟩ := hz
  by_cases h : z = 0
  · rw [h]; exact T.A.zero_mem
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    have pos (i) (hi : i ∈ T.branch) : 0 < (D.v i).v (z*T.h^(n+1)) := by
      have aux := ((D.v i).regular z).mp (hv i hi) |>.resolve_left h
      rw [(D.v i).product h (pow_ne_zero _ T.ne),(D.v i).power T.ne,T.order i hi,mul_one]
      omega
    have he := T.reduced _ hn pos
    rwa [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ T.ne] at he

theorem AffineTest.test (T : AffineTest D a) (P : BinaryPolynomial) (j : ℕ) :
    inc P * T.frame ^ j ∈ T.A ↔ ∀ i ∈ T.branch, inc P * a i ^ j ∈ (D.v i).R := by
  constructor
  · intro h i hi
    obtain ⟨u,_,hu,hn,e⟩ := T.change i hi
    have h' := (D.v i).R.mul_mem (T.includeRing i hi h) ((D.v i).R.pow_mem hu j)
    rwa [e,mul_pow,← mul_assoc,inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ hn)] at h'
  intro h
  apply T.cancel
  · apply Subring.mul_mem _ _ (Subring.pow_mem _ T.away _)
    clear h
    induction P using MvPolynomial.induction_on with
    | C q => exact ⟨0,by rw [pow_zero,mul_one]; exact T.rat q⟩
    | add P Q hP hQ => rw [map_add]; exact Subring.add_mem _ hP hQ
    | mul_X P i hP => rw [map_mul]; exact Subring.mul_mem _ hP (T.vars i)
  intro i hi
  obtain ⟨u,hu,_,_,e⟩ := T.change i hi
  rw [e,mul_pow,← mul_assoc]
  exact (D.v i).R.mul_mem (h i hi) ((D.v i).R.pow_mem hu j)

/-- Gluing for the actual sheaf of modules over the top open. -/
def cut (M : X.Modules) (U : X.Opens) (s : Γ(M,⊤)) : Γ(M,U) :=
  M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s

theorem glueTop (M : X.Modules) {C : Type} (U : C → X.Opens) (cover : iSup U = ⊤)
    (s : ∀ i, Γ(M,U i)) (hs : TopCat.Presheaf.IsCompatible M.presheaf U s) :
    ∃! t : Γ(M,⊤), ∀ i, cut M (U i) t = s i := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  have gen (V : X.Opens) (e : ∀ i, U i ≤ V) (eq : iSup U = V) :
      ∃! t : Γ(M,V), ∀ i, M.presheaf.map (homOfLE (e i)).op t = s i := by
    subst V
    exact F.existsUnique_gluing U s hs
  exact gen ⊤ (fun _ => le_top) cover

/-- Each chart reads a rational coefficient in the plane frame. Overlap
identities only concern local sections. The global linear map is restriction
to the plane, with no global image or injectivity hypothesis. -/
structure ChartSystem (π : X ⟶ sp ℚ) (L : X.Modules) (D : Boundary) (a : D.I → Kxy) where
  C : Type
  T : C → AffineTest D a
  all : ∀ i, ∃ c, i ∈ (T c).branch
  U : C → X.Opens
  cover : iSup U = ⊤
  read : ∀ j : ℕ, letI := globals π (tensorPow L j)
                  Γ(tensorPow L j,⊤) →ₗ[ℚ] BinaryPolynomial
  coeff : ∀ j c, Γ(tensorPow L j,U c) → Kxy
  faithful : ∀ j c, Function.Injective (coeff j c)
  localImage : ∀ j c z, z ∈ Set.range (coeff j c) ↔ z * (T c).frame ^ j ∈ (T c).A
  restriction : ∀ j (s : Γ(tensorPow L j,⊤)) c,
    coeff j c (cut _ (U c) s) = inc (read j s)
  overlap : ∀ j (s : ∀ c, Γ(tensorPow L j,U c)), (∀ c d, coeff j c (s c) = coeff j d (s d)) →
    TopCat.Presheaf.IsCompatible (tensorPow L j).presheaf U s

namespace ChartSystem
variable (E : ChartSystem π L D a)

theorem inject (j : ℕ) : Function.Injective (E.read j) := by
  intro s t h
  let u := fun c => cut _ (E.U c) s
  have eq : ∀ c d, E.coeff j c (u c) = E.coeff j d (u d) := by
    intro c d
    unfold u
    rw [E.restriction,E.restriction]
  apply (glueTop _ _ E.cover u (E.overlap j u eq)).unique (fun _ => rfl)
  intro c
  apply E.faithful j c
  unfold u
  rw [E.restriction,E.restriction,h]

theorem image (j : ℕ) (P : BinaryPolynomial) :
    P ∈ Set.range (E.read j) ↔ ∀ i, inc P * a i ^ j ∈ (D.v i).R := by
  constructor
  · rintro ⟨s,rfl⟩ i
    obtain ⟨c,hc⟩ := E.all i
    apply ((E.T c).test _ j).mp _ i hc
    exact (E.localImage j c _).mp ⟨_,E.restriction j s c⟩
  intro h
  have avail (c) : ∃ s, E.coeff j c s = inc P :=
    (E.localImage j c _).mpr (((E.T c).test P j).mpr fun i _ => h i)
  choose s hs using avail
  obtain ⟨t,ht,_⟩ := glueTop _ _ E.cover s
    (E.overlap j s (fun c d => (hs c).trans (hs d).symm))
  obtain ⟨c,_⟩ := E.all D.old
  refine ⟨t,IsFractionRing.injective BinaryPolynomial Kxy ?_⟩
  change inc (E.read j t) = inc P
  rw [← E.restriction j t c,ht,hs]

def adjoint (f : BinaryPolynomial) (r : ℕ) (inv : ∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R)
    (na : a D.old ≠ 0) (dim : topologicalKrullDim X = 2) : Adjoint π L f r where
  I := D.I
  R i := (D.v i).R
  a := a
  inverse := inv
  W j := letI := globals π (tensorPow L j); LinearMap.range (E.read j)
  extend j := (LinearEquiv.ofInjective (E.read j) (E.inject j)).symm
  regular := E.image
  D := ((D.v D.old).v (a D.old)).toNat
  limit := by
    intro j P h
    by_cases hp : P = 0
    · rw [hp]; exact Submodule.zero_mem _
    have h' := (E.image j P).mp h D.old
    have h0 := ((D.v D.old).regular _).mp h' |>.resolve_left
      (mul_ne_zero (inc_ne hp) (pow_ne_zero j na))
    rw [(D.v D.old).product (inc_ne hp) (pow_ne_zero _ na),D.degree P hp,
      (D.v D.old).power na] at h0
    apply (boxIff _ _).mpr
    intro i
    apply (MvPolynomial.degreeOf_le_totalDegree _ _).trans
    have h1 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.v D.old).v (a D.old)))
      (Int.natCast_nonneg j)
    rw [mul_comm]
    omega
  dim := dim

end ChartSystem

/-- A stalk generator with no annihilator gives actual coordinates. -/
def basisOf {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (e : M)
    (gen : Submodule.span R {e} = ⊤) (free : ∀ c : R, c • e = 0 → c = 0) :
    M ≃ₗ[R] R :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M e) (by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      exact free
    · intro y
      exact Submodule.mem_span_singleton.mp (show y ∈ Submodule.span R {e} by rw [gen]; trivial))).symm

structure LocalFrames (L : X.Modules) where
  U : X → X.Opens
  mem : ∀ x, x ∈ U x
  t : ∀ x, Γ(L,U x)
  gen : ∀ x y h, Generates L (t x) y h
  free : ∀ x (c : O x), c • germ L (t x) x (mem x) = 0 → c = 0

def LocalFrames.basis (F : LocalFrames L) : StalkCoordinates L :=
  fun x => basisOf _ (F.gen x x (F.mem x)) (F.free x)

/-- The two structural comparisons for a sheaf tensor. No iterated basis
or evaluation formula is assumed. -/
structure TensorLaws (L : X.Modules) where
  unit : StalkCoordinates (tensorPow L 0)
  unit_one : ∀ U x hx, unit x (germ (tensorPow L 0) (1 : Γ(X,U)) x hx) = 1
  pair : ∀ (M : X.Modules) (x : X), stalk (tensor M L) x ≃ₗ[O x]
    (stalk M x ⊗[O x] stalk L x)
  onPair : ∀ (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) (t : Γ(L,U)) (x : X) (h : x ∈ U),
    pair M x (germ _ (pairSec M L s t) x h) = germ M s x h ⊗ₜ[O x] germ L t x h

def TensorLaws.step (F : TensorLaws L) {M : X.Modules}
    (c : StalkCoordinates M) (b : StalkCoordinates L) : StalkCoordinates (tensor M L) :=
  fun x => (F.pair M x).trans ((TensorProduct.congr (c x) (b x)).trans (TensorProduct.lid _ _))

theorem TensorLaws.pairFormula (F : TensorLaws L) {M : X.Modules}
    (c : StalkCoordinates M) (b : StalkCoordinates L)
    {U : X.Opens} (s : Γ(M,U)) (t : Γ(L,U)) (x : X) (h : x ∈ U) :
    F.step c b x (germ _ (pairSec M L s t) x h) =
      c x (germ M s x h) * b x (germ L t x h) := by
  unfold step
  rw [LinearEquiv.trans_apply,F.onPair,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    TensorProduct.lid_tmul,smul_eq_mul]

theorem TensorLaws.powers (F : TensorLaws L) (b : StalkCoordinates L) (j : ℕ) :
    Nonempty (PowerBasis b j) := by
  induction j with
  | zero => exact ⟨F.unit,fun U _ x h => (F.unit_one U x h).trans (pow_zero _).symm⟩
  | succ j ih =>
    obtain ⟨B⟩ := ih
    have e : tensorPow L (j+1) = tensor (tensorPow L j) L :=
      Function.iterate_succ_apply' (fun M => tensor M L) j _
    refine ⟨e.symm ▸ F.step B.β b,?_⟩
    intro U s x h
    have aux (N : X.Modules) (a : N = tensor (tensorPow L j) L) :
        (a.symm ▸ F.step B.β b : StalkCoordinates N) x
          (germ N (a.symm ▸ pairSec _ _ (powerSec L s j) s) x h) =
          (b x (germ L s x h))^(j+1) := by
      subst N
      rw [F.pairFormula,B.pure,pow_succ]
    exact aux _ e

/-! Quotient metric. On test charts the two sets of homogeneous coordinates
are given after shrinking by a principal denominator. -/
open scoped Topology

def size {N : ℕ} (z : Fin N → ℂ) : ℝ := ∑ i, ‖z i‖

theorem sizePos {N : ℕ} {z : Fin N → ℂ} (h : ∃ i, z i ≠ 0) : 0 < size z := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨i,Finset.mem_univ _,norm_pos_iff.mpr hi⟩

structure Gauge (π : X ⟶ sp ℚ) (b : StalkCoordinates L) where
  N : ℕ
  A : (sp ℂ ⟶ X) → Fin N → ℂ
  C : (sp ℂ ⟶ X) → Fin N → ℂ
  ha : ∀ x, ∃ i, A x i ≠ 0
  hc : ∀ x, ∃ i, C x i ≠ 0
  realA : ∀ x i, A (spMap (starRingEnd ℂ) ≫ x) i = star (A x i)
  realC : ∀ x i, C (spMap (starRingEnd ℂ) ≫ x) i = star (C x i)
  formula : ∀ (U : X.Opens) (s : Γ(L,U)), (∀ x h, Generates L s x h) →
    ∀ (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i y ∈ U)
      (p : R →+* ℂ), ∃ (d : R) (u v : Fin N → R), p d ≠ 0 ∧ (∃ k, p (v k) ≠ 0) ∧
        ∀ q : R →+* ℂ, q d ≠ 0 →
          size (A (spMap q ≫ i)) / size (C (spMap q ≫ i)) *
            ‖OAI.NumberTheory.Vojta.value b s (spMap q ≫ i) (hi _)‖ =
          size (fun k => q (u k)) / size (fun k => q (v k))

def Gauge.metric (G : Gauge π b) : Hermitian π b where
  scale x := size (G.A x) / size (G.C x)
  pos x := div_pos (sizePos (G.ha x)) (sizePos (G.hc x))
  conj x := by simp only [size,G.realA,G.realC,norm_star]
  continuous := by
    intro U s frame R _ i _ hi σ
    let _ : TopologicalSpace (R →+* ℂ) :=
      .induced (fun p => (p : R → ℂ)) inferInstance
    have ev (a : R) : Continuous (fun q : R →+* ℂ => q a) :=
      (continuous_apply a).comp (continuous_induced_dom (f := fun q : R →+* ℂ => (q : R → ℂ)))
    have cs (u : Fin G.N → R) : Continuous (fun q : R →+* ℂ => size (fun k => q (u k))) :=
      continuous_finsetSum _ fun k _ => (ev (u k)).norm
    intro p _
    obtain ⟨d,u,v,hd,hv,e⟩ := G.formula U s frame R i hi p
    apply ContinuousAt.continuousWithinAt
    apply ((cs u).continuousAt.div (cs v).continuousAt (sizePos hv).ne').congr
    filter_upwards [(ev d).continuousAt.eventually_ne hd] with q hq
    exact (e q hq).symm

/-- Comparison in the two fibres before choosing a scalar. -/
structure Transport (m : Model π L) (b : StalkCoordinates L) where
  F : LocalFrames m.ext
  transfer : ∀ (p : Pt π ground) (w : Primes ground) y, Extends m p w y →
    ∃ l : Kv w ≃ₗ[Kv w] Kv w,
    ∀ (V : m.Y.Opens) (h : supp y ∈ V) (t : Γ(m.ext,V)),
      ∃ hx, algebraMap ground (Kv w)
        (OAI.NumberTheory.Vojta.value b (restrictSection m t) p.val hx) =
        l ((OAI.NumberTheory.Vojta.value F.basis t y h : Ov w) : Kv w)

theorem Transport.finiteCover (J : Transport m b) :
    ∃ s : Finset m.Y, ∀ y : m.Y, ∃ i : s, y ∈ J.F.U i.val := by
  let _ := m.proper
  have hc : IsCompact (Set.univ : Set m.Y) := by
    simpa using QuasiCompact.isCompact_preimage (f := m.base) (Set.univ : Set (sp (𝓞 ℚ)))
      isOpen_univ isCompact_univ
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun i => (J.F.U i : Set m.Y))
    (fun i => (J.F.U i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,J.F.mem x⟩)
  refine ⟨s,fun y => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨h,hy⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i,h⟩,hy⟩

def Transport.atlas (J : Transport m b) : Atlas m b where
  I := ↥J.finiteCover.choose
  fin := inferInstance
  U i := J.F.U i.val
  cover := J.finiteCover.choose_spec
  s i := J.F.t i.val
  gen i := J.F.gen i.val
  c := J.F.basis
  compare := by
    intro p w y hy
    obtain ⟨l,hl⟩ := J.transfer p w y hy
    refine ⟨l 1,(map_ne_zero_iff l l.injective).mpr one_ne_zero,fun V h t => ?_⟩
    obtain ⟨hx,e⟩ := hl V h t
    refine ⟨hx,e.trans ?_⟩
    symm
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

section Lattice
/-- An integral trivialization on an open that contains the integral plane.
The *larger* open is useful if a separate counting chart localizes at B. -/
structure Whole (m : Model π L) (ι : sp BinaryPolynomial ⟶ X) where
  V : m.Y.Opens
  t : Γ(m.ext,V)
  gen : ∀ y h, Generates m.ext t y h
  baseChange : ∀ x h, Generates L (restrictSection m t) x h
  u : sp ZPlane ⟶ m.Y
  inV : ∀ x, u x ∈ V
  sq : spMap toQ ≫ u = ι ≫ m.j

variable (W : Whole m ι) (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial))

theorem Whole.inside (p : Pt π ground) (q : BinaryPolynomial →+* ground)
    (hp : p.val = spMap q ≫ ι) : supp p.val ∈ m.j ⁻¹ᵁ W.V := by
  rw [m.j.mem_preimage]
  unfold supp
  change (p.val ≫ m.j) _ ∈ W.V
  rw [hp,Category.assoc,← W.sq,← Category.assoc]
  exact W.inV _

def Whole.coeff (b : StalkCoordinates L) (z : Plane) : ground :=
  OAI.NumberTheory.Vojta.value b (restrictSection m W.t) (point ι hι z).val
    (W.inside (point ι hι z) ((algebraMap ℚ ground).comp (evalZ z)) rfl)

theorem Whole.inLattice (b : StalkCoordinates L) (z : Plane) (w : Primes ground) :
    Frame m b (point ι hι z) w (W.coeff hι b z) := by
  let q : ZPlane →+* Ov w := (Int.castRingHom (Ov w)).comp (atZ z)
  let y := spMap q ≫ W.u
  have e : (Ov w).subtype.comp q =
      (((algebraMap ground (Kv w)).comp (algebraMap ℚ ground)).comp (evalZ z)).comp toQ := by
    apply RingHom.ext
    intro a
    simp only [q,RingHom.comp_apply,evalCompat,Int.coe_castRingHom,map_intCast]
  refine ⟨y,?_,W.V,W.inV _,W.t,W.gen,
    W.inside (point ι hι z) ((algebraMap ℚ ground).comp (evalZ z)) rfl,rfl⟩
  change spMap (Ov w).subtype ≫ spMap q ≫ W.u =
    spMap (algebraMap ground (Kv w)) ≫
      (spMap ((algebraMap ℚ ground).comp (evalZ z)) ≫ ι) ≫ m.j
  rw [Category.assoc _ ι,← W.sq]
  simp only [spMap,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,e]

/-- The counting model may have bad primes. An integral frame over the
whole plane permits Q=1 in the height model at *all* primes. -/
theorem Whole.compare (T : Atlas m b) (z : Plane) (w : Primes ground) (e : ground)
    (he : Frame m b (point ι hι z) w e) :
    algebraMap ground (Kv w) (W.coeff hι b z / e) ∈ Ov w ∧
      algebraMap ground (Kv w) (e / W.coeff hι b z) ∈ Ov w := by
  have ha := W.inLattice hι b z w
  have change {a c} (h : Frame m b (point ι hι z) w a) (k : Frame m b (point ι hι z) w c) :
      algebraMap ground (Kv w) (c / a) ∈ Ov w := by
    obtain ⟨u,hu⟩ := T.transition h k
    have hn := (map_ne_zero_iff (algebraMap ground (Kv w))
      (algebraMap ground (Kv w)).injective).mpr (T.nonzero h)
    rw [map_div₀,hu,mul_comm,mul_div_cancel_right₀ _ hn]
    exact u.val.property
  exact ⟨change he ha,change ha he⟩

def comparison (s : Area58.Surface f) {m : Model s.π s.L} {b : StalkCoordinates s.L}
    (W : Whole m s.ι) (T : Atlas m b) (H : Hermitian s.π b) : Area58.LogFrame s where
  model := m
  b := b
  met := H
  U := m.j ⁻¹ᵁ W.V
  frame := restrictSection m W.t
  generates := W.baseChange
  inside z := W.inside (s.pt z) ((algebraMap ℚ ground).comp (evalZ z)) rfl
  a := W.coeff s.compat b
  coord _ := rfl
  nz z := (unitAt b _ _ _ (W.baseChange _ _)).ne_zero
  refs z := T.frames (s.pt z)
  Q := 1
  pos := one_ne_zero
  reg z w e he := by simpa only [Nat.cast_one,one_mul] using (W.compare s.compat T z w e he).1
  dual z w e he := by simpa only [Nat.cast_one,div_one] using (W.compare s.compat T z w e he).2

end Lattice

/-- An equality of germs implies the value identity for every choice of
compatible tensor coordinates. -/
theorem evaluate {j : ℕ} (B : PowerBasis b j) (t : Γ(tensorPow L j,⊤))
    {U : X.Opens} (u : Γ(L,U)) (p : Pt π ground) (h : supp p.val ∈ U)
    (c : O (supp p.val))
    (eq : germ _ t (supp p.val) trivial = c • germ _ (powerSec L u j) (supp p.val) h) :
    sectionAt B.β t p = (Scheme.stalkClosedPointTo p.val).hom c *
      (OAI.NumberTheory.Vojta.value b u p.val h)^j := by
  rw [← B.eval]
  unfold sectionAt OAI.NumberTheory.Vojta.value
  rw [eq,map_smul,smul_eq_mul]
  exact map_mul (Scheme.stalkClosedPointTo p.val).hom _ _

/-- The remaining chart equations concern the *sections themselves*,
independent of all choices of bases for positive powers. -/
structure Equations (E : ChartSystem π L D a) (T : Atlas m b)
    (P : Archimedean π L) (W : Whole m ι) where
  tensor : TensorLaws L
  finite : ∀ j (t : Γ(tensorPow L j,⊤)) i, ∃ z : RatChart Γ(m.Y,T.U i),
    ∀ (p : Pt π ground) (w : Primes ground) y, Extends m p w y →
      ∀ h : supp y ∈ T.U i, ∃ (hx : supp p.val ∈ m.j ⁻¹ᵁ T.U i) (c : O (supp p.val)),
      germ _ t (supp p.val) trivial =
        c • germ _ (powerSec L (restrictSection m (T.s i)) j) (supp p.val) hx ∧
      algebraMap ground (Kv w) ((Scheme.stalkClosedPointTo p.val).hom c) = genericMap y h z
  complex : ∀ j (t : Γ(tensorPow L j,⊤)) i, ∃ z : (P.P i).R,
    ∀ (p : Pt π ground) (v : InfinitePlace ground) (q : (P.P i).R →+* ℂ), q ∈ (P.P i).K →
      spMap v.embedding ≫ p.val = spMap q ≫ (P.P i).i →
      ∃ (h : supp p.val ∈ (P.P i).U) (c : O (supp p.val)),
        germ _ t (supp p.val) trivial =
          c • germ _ (powerSec L (P.P i).s j) (supp p.val) h ∧
        v.embedding ((Scheme.stalkClosedPointTo p.val).hom c) = q z ∧
        v.embedding (OAI.NumberTheory.Vojta.value b (P.P i).s p.val h) =
          OAI.NumberTheory.Vojta.value b (P.P i).s (spMap q ≫ (P.P i).i) ((P.P i).inside _)
  affine : ∀ j (t : Γ(tensorPow L j,⊤)) (p : Pt π ground)
    (q : BinaryPolynomial →+* ground) (hp : p.val = spMap q ≫ ι),
    ∃ c : O (supp p.val), germ _ t (supp p.val) trivial =
      c • germ _ (powerSec L (restrictSection m W.t) j) (supp p.val) (W.inside p q hp) ∧
      (Scheme.stalkClosedPointTo p.val).hom c = q (E.read j t)

namespace Equations
variable {E : ChartSystem π L D a} {T : Atlas m b} {P : Archimedean π L}
  {W : Whole m ι} (F : Equations E T P W)

def expand {j : ℕ} (B : PowerBasis b j) : Expansion T B where
  coord t i := (F.finite j t i).choose
  formula := by
    intro t p w y hy i h
    obtain ⟨hx,c,he,hc⟩ := (F.finite j t i).choose_spec p w y hy h
    refine ⟨hx,?_⟩
    rw [evaluate B t _ p hx c he,map_mul,hc,B.eval]

include F in
theorem regular {j : ℕ} (B : PowerBasis b j) (t : Γ(tensorPow L j,⊤)) (i : P.I) :
    (P.P i).Regular B t := by
  obtain ⟨z,hz⟩ := F.complex j t i
  refine ⟨z,fun p v q h eq => ?_⟩
  obtain ⟨h',c,he,hc,hf⟩ := hz p v q h eq
  rw [evaluate B t _ p h' c he,map_mul,hc,map_pow,hf]
  congr 1
  exact ((congrArg (Scheme.stalkClosedPointTo (spMap q ≫ (P.P i).i)).hom
    (B.pure (P.P i).U (P.P i).s _ ((P.P i).inside _))).trans
    (map_pow (Scheme.stalkClosedPointTo (spMap q ≫ (P.P i).i)).hom _ _)).symm

include F in
theorem realize (inv : ∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R)
    (na : a D.old ≠ 0) (dim : topologicalKrullDim X = 2) (j : ℕ) :
    Nonempty (Realization (E.adjoint f r inv na dim) ι T P j) := by
  obtain ⟨B⟩ := F.tensor.powers b j
  refine ⟨B,F.expand B,F.regular B,?_⟩
  intro p q hp
  let h := W.inside p q hp
  refine ⟨_,(unitAt b (restrictSection m W.t) p.val h (W.baseChange _ h)).ne_zero,?_⟩
  intro Q
  let t := (E.adjoint f r inv na dim).extend j Q
  obtain ⟨c,he,hc⟩ := F.affine j t p q hp
  have eq : E.read j t = Q.val := by
    let _ := globals π (tensorPow L j)
    exact congrArg Subtype.val ((LinearEquiv.ofInjective (E.read j) (E.inject j)).apply_symm_apply Q)
  rw [eq] at hc
  exact (evaluate B t _ p h c he).trans (by rw [hc,mul_comm])

end Equations

/-- Obtain a common polynomial multiplier by a *single* kernel calculation. -/
theorem multiplier (A : Adjoint π L f r) (big : Big π L)
    {J : Type} (g : J → BinaryPolynomial)
    (den : ∃ d : BinaryPolynomial, d ≠ 0 ∧ ∀ i a, inc (g a) / inc d ∈ A.R i) :
    ∃ j : ℕ, 0 < j ∧ ∃ Q : BinaryPolynomial, Q ≠ 0 ∧ ∀ a, Q * g a ∈ A.W j := by
  obtain ⟨d,hd,h⟩ := den
  obtain ⟨e,he,C,hC⟩ := big
  have eq : e = 2 := by exact_mod_cast he.symm.trans A.dim
  subst e
  obtain ⟨j,hj,hl⟩ := (hC.and_eventually (eventually_gt_atTop
    (C * (2*A.D*d.totalDegree + 2*d.totalDegree + d.totalDegree^2)))).exists
  rw [A.rank] at hj
  obtain ⟨Q,hQ,hP⟩ := divisible (g := d) (A.limit j) (width hl hj)
  refine ⟨j,lt_of_le_of_lt (Nat.zero_le _) hl,Q,hQ,fun a => (A.regular _ _).mpr fun i => ?_⟩
  have reg := (A.R i).mul_mem (h i a) ((A.regular _ _).mp hP i)
  rwa [map_mul,mul_assoc,← mul_assoc,div_mul_cancel₀ _ (inc_ne hd),← mul_assoc,
    mul_comm (inc (g a)),← map_mul] at reg

theorem triangleIff (E : ChartSystem π L D a)
    (inv : ∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R)
    (na : a D.old ≠ 0) (dim : topologicalKrullDim X = 2) :
    Big π L ↔ Triangle (E.adjoint f r inv na dim) := by
  let A := E.adjoint f r inv na dim
  refine ⟨fun big => ?_,A.big⟩
  let g : Option (Fin 2) → BinaryPolynomial := fun i =>
    match i with
    | none => 1
    | some k => MvPolynomial.X k
  have hg (i) : g i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some k => exact MvPolynomial.X_ne_zero k
  obtain ⟨j,hj,Q,hQ,h⟩ := multiplier A big g (avoid D g hg)
  exact ⟨j,hj,Q,hQ,by simpa only [g,mul_one] using h none,fun i => h (some i)⟩

variable {T : Atlas m b} {P : Archimedean π L} {j : ℕ} {B : PowerBasis b j}

theorem clearFamily (E : Expansion T B) {J : Type} [Fintype J]
    (s : J → Γ(tensorPow L j,⊤)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ a (p : Pt π ground) w e, Frame m b p w e →
      algebraMap ground (Kv w) (sectionAt B.β (n • s a) p / e ^ j) ∈ Ov w := by
  let R := fun q : J × T.I => (Γ(m.Y,T.U q.2) : Type)
  let c := fun q : J × T.I => E.coord (s q.1) q.2
  obtain ⟨n,hn,h⟩ := clearAtlas (R := R) c
  exact ⟨n,hn,fun a => E.integral (s a) n (fun i => h (a,i))⟩

/-- Simultaneous denominator, zero set, tensor coordinates and bound. -/
theorem coordinateSections {A : Adjoint π L f r} (H : Hermitian π b)
    [IsOpenImmersion ι] (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial))
    (test : Triangle A)
    (data : ∀ j : ℕ, 0 < j → Nonempty (Realization A ι T P j)) :
    ∃ (k : ℕ) (_ : 0 < k) (S : ∀ i : Fin 2, Sections m b H ι hι (MvPolynomial.X i) k)
      (β : PowerBasis b k), (∀ i, (S i).β = β.β ∧ (S i).s₀ = (S 0).s₀ ∧
        (S i).Z = (S 0).Z ∧ (S i).K = (S 0).K) ∧
      ∀ i (p : Pt π ground) w e, Frame m b p w e →
        algebraMap ground (Kv w) (sectionAt β.β (S i).s₁ p / e^k) ∈ Ov w := by
  obtain ⟨k,hk,Q,hQ,hq,hx⟩ := test
  obtain ⟨R⟩ := data k hk
  let W : Option (Fin 2) → A.W k := fun i =>
    match i with
    | none => ⟨Q,hq⟩
    | some a => ⟨Q * MvPolynomial.X a,hx a⟩
  let s i := A.extend k (W i)
  obtain ⟨n,hn,hi⟩ := clearFamily R.finite s
  obtain ⟨Z,hc,hp,hz⟩ := fixedZeros R (W none) hQ n hn
  choose K hK using fun i => P.bound H (R.regular (n • s i))
  obtain ⟨C,hC⟩ := (Set.finite_range K).bddAbove
  have bound (i) (p : Pt π ground) (v : InfinitePlace ground) :
      H.scale (spMap v.embedding ≫ p.val) ^ k *
        ‖v.embedding (sectionAt R.B.β (n • s i) p)‖ ≤ max 1 C :=
    (hK i p v).trans ((hC (Set.mem_range_self i)).trans (le_max_right _ _))
  have ratio (i : Fin 2) (z : Plane) :
      sectionAt R.B.β (n • s (some i)) (point ι hι z) =
      sectionAt R.B.β (n • s none) (point ι hι z) *
        algebraMap ℚ ground (evalZ z (MvPolynomial.X i)) := by
    obtain ⟨c,_,eq⟩ := R.plane (point ι hι z) ((algebraMap ℚ ground).comp (evalZ z)) rfl
    unfold s
    rw [sectionScale,sectionScale,eq,eq]
    simp only [W,RingHom.comp_apply,map_mul,mul_assoc]
  have two (i : Fin 2) (p : Pt π ground) (v : InfinitePlace ground)
      (t) (ht : t ∈ ({n • s none,n • s (some i)} : Set _)) :
      H.scale (spMap v.embedding ≫ p.val) ^ k *
        ‖v.embedding (sectionAt R.B.β t p)‖ ≤ max 1 C := by
    rcases Set.mem_insert_iff.mp ht with e|e
    · rw [e]; exact bound none p v
    · rw [Set.mem_singleton_iff.mp e]; exact bound (some i) p v
  let S (i : Fin 2) : Sections m b H ι hι (MvPolynomial.X i) k :=
    ⟨R.B.β,n • s none,n • s (some i),Z,hc,hp,hz,ratio i,T.frames,hi none,max 1 C,
      zero_lt_one.trans_le (le_max_left _ _),two i⟩
  exact ⟨k,hk,S,R.B,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun i => hi (some i)⟩

/-- Restrict an integral generator from the whole plane when B=1. -/
def wholeAtOne (G : IntegralPlane) {N : G.X.Modules} {E : G.Y.Modules}
    {line : IsLine E} {e : pb G.j E ≅ N}
    (t : Γ(E,G.u.opensRange)) (gen : ∀ y h, Generates E t y h)
    (bc : ∀ x h, Generates N (restrictSection (G.height E line e) t) x h)
    (one : G.B = 1) : Whole (G.height E line e) G.base.ι where
  V := G.u.opensRange
  t := t
  gen := gen
  baseChange := bc
  u := spMap (IsLocalization.Away.lift (G.B:ZPlane) (g := RingHom.id ZPlane) (by simp [one])) ≫ G.u
  inV x := ⟨_,rfl⟩
  sq := by
    let hu : IsUnit ((RingHom.id ZPlane) (G.B:ZPlane)) := by simp [one]
    have h : toQ.comp (IsLocalization.Away.lift (G.B:ZPlane) hu : OpenPlane G.B →+* ZPlane) =
        genericPlane G.pos := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (G.B:ZPlane))
      apply RingHom.ext
      intro P
      simp only [RingHom.comp_apply,IsLocalization.Away.lift_eq,genericPlane,RingHom.id_apply]
    have sq : spMap (genericPlane G.pos) ≫ G.u = G.base.ι ≫ G.j := G.base.square
    change spMap toQ ≫ spMap (IsLocalization.Away.lift (G.B:ZPlane) hu :
      OpenPlane G.B →+* ZPlane) ≫ G.u = G.base.ι ≫ G.j
    rw [← Category.assoc,← sq]
    unfold spMap
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,h]

abbrev logLine (G : IntegralPlane) (f : BinaryPolynomial) (r : ℕ) :=
  logCanonicalBundle G.π (divisor G.base f r)

/-- Terminal chart equations. Neither growth, extension of adjoints,
realizations, simultaneous coordinates nor a frame inequality is a field. -/
structure Charts (G : IntegralPlane) (D : Boundary) (f : BinaryPolynomial) (r : ℕ) where
  crossing : HasSimpleNormalCrossings (divisor G.base f r)
  K : G.X.Modules
  F : G.X.Modules
  canonical : Canonical G.π K
  lineOf : LineOf (divisor G.base f r) F
  dim : topologicalKrullDim G.X = 2
  a : D.I → Kxy
  old : a D.old ≠ 0
  E : ChartSystem G.π (logLine G f r) D a
  frames : LocalFrames (logLine G f r)
  trivialize : ∀ x, Nonempty
    (SheafOfModules.over (logLine G f r) (frames.U x) ≅ SheafOfModules.unit _)
  ext : G.Y.Modules
  line : IsLine ext
  ident : pb G.j ext ≅ logLine G f r
  transport : Transport (G.height ext line ident) frames.basis
  metric : Gauge G.π frames.basis
  patches : Archimedean G.π (logLine G f r)
  whole : Whole (G.height ext line ident) G.base.ι
  equations : Equations E transport.atlas patches whole

structure Resolved (f : BinaryPolynomial) where
  G : IntegralPlane
  D : Boundary
  bad : Fin 3 → Set ℕ
  finite : ∀ i, (bad i).Finite
  charts : ∀ r, (∀ i, r ∉ bad i) → f - r ≠ 0 → Nonempty (Charts G D f r)

/-- The state may carry the entire finite history. The free-state provider
is required only at reachable terminals. -/
structure PencilData (f : BinaryPolynomial) where
  State : Type 1
  start : State
  free : State → Prop
  mass : State → ℕ
  initial : mass start = f.totalDegree^2
  step : State → State → ℕ → ℕ → Prop
  advance : ∀ x, ¬ free x → ∃ y d k, step x y d k ∧ 0 < d ∧ 0 < k ∧
    mass y + d*k^2 = mass x
  terminal : ∀ y, free y → Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) start y →
    Nonempty (Resolved f)

theorem PencilData.finish (U : PencilData f) : Nonempty (Resolved f) := by
  obtain ⟨y,hy,path⟩ := terminate U.mass U.free U.step U.advance U.start
  exact U.terminal y hy path

structure Fixed (f : BinaryPolynomial) where
  G : IntegralPlane
  D : Boundary
  r : ℕ
  genuine : f - r ≠ 0
  inv : ∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R
  C : Charts G D f r

theorem Resolved.choose (Y : Resolved f) : ∃ r : ℕ, (∀ i, r ∉ Y.bad i) ∧
    (f - r ≠ 0) ∧ (∀ i, (inc (f-r))⁻¹ ∈ (Y.D.v i).R) ∧ Nonempty (Charts Y.G Y.D f r) := by
  obtain ⟨n,h,g,e⟩ := transverse Y.D f Y.bad Y.finite
  exact ⟨n,g,h,e,Y.charts n g h⟩

def Resolved.fix (Y : Resolved f) : Fixed f :=
  let h := Y.choose.choose_spec
  ⟨Y.G,Y.D,Y.choose.choose,h.2.1,h.2.2.1,Classical.choice h.2.2.2⟩

def PencilData.fix (U : PencilData f) : Fixed f := (Classical.choice U.finish).fix

namespace Fixed
variable (Y : Fixed f)

abbrev bundle := logLine Y.G f Y.r
abbrev big := Big Y.G.π Y.bundle
abbrev adj := Y.C.E.adjoint f Y.r Y.inv Y.C.old Y.C.dim
abbrev model := Y.G.height Y.C.ext Y.C.line Y.C.ident

theorem chosen : IsLogCanonicalBundle Y.G.π (divisor Y.G.base f Y.r) Y.bundle :=
  selected Y.C.canonical Y.C.lineOf

theorem isLine : IsLine Y.bundle :=
  fun x => ⟨_,Y.C.frames.mem x,Y.C.trivialize x⟩

def fibre (h : Y.big) : Seat58.Fibre Y.G.base f Y.r where
  Δ := divisor Y.G.base f Y.r
  nc := normal Y.C.crossing
  line := Y.isLine
  trace q := (traceIff _ _ _ q).mp
  A := Y.adj
  growth := Or.inl h
  m := Y.model
  b := Y.C.frames.basis
  H := Y.C.metric.metric
  T := Y.C.transport.atlas
  P := Y.C.patches
  data j _ := Y.C.equations.realize Y.inv Y.C.old Y.C.dim j

/-- The same chart is defined before growth. -/
def chart : Seat57.Chart Y.G.base.M Y.G.base.ι (divisor Y.G.base f Y.r).support f Y.r
    (OpenPlane Y.G.B) :=
  ⟨Y.G.base.u,Y.G.base.op,genericPlane Y.G.pos,IsLocalization.Away.lift_eq _ (rationalUnit Y.G.pos),
    Y.G.base.square,Y.G.base.inside,fun q => (traceIff _ _ _ q).mp⟩

theorem same (h : Y.big) : (Y.fibre h).chart = Y.chart := rfl

def area : Area58.Base f where
  r := Y.r
  genuine := Y.genuine
  X := Y.G.X
  π := Y.G.π
  smooth := Y.G.smooth
  proper := Y.G.proper
  integral := Y.G.integral
  ι := Y.G.base.ι
  compat := Y.G.base.baseEq
  dense := Y.G.base.dense
  Δ := divisor Y.G.base f Y.r
  nc := normal Y.C.crossing
  line := Y.isLine
  M := Y.G.base.M
  B := Y.G.B
  positive := Y.G.pos
  A := OpenPlane Y.G.B
  localizes := inferInstance
  chart := Y.chart

abbrev surface (h : Y.big) : Area58.Surface f := ⟨Y.area,h⟩

def strip (h : Y.big) : Area58.LogFrame (Y.surface h) :=
  comparison _ Y.C.whole Y.C.transport.atlas Y.C.metric.metric

theorem growth : Y.big ↔ Triangle Y.adj :=
  triangleIff Y.C.E Y.inv Y.C.old Y.C.dim

theorem coordinates (h : Y.big) : Area58.Coordinates (Y.surface h) := by
  let _ : IsOpenImmersion (show sp BinaryPolynomial ⟶ Y.G.X from Y.G.base.ι) := Y.G.base.openPlane
  obtain ⟨j,_,S,_⟩ := coordinateSections (T := Y.C.transport.atlas) (P := Y.C.patches)
    Y.C.metric.metric Y.G.base.baseEq (Y.growth.mp h)
    (fun j _ => Y.C.equations.realize Y.inv Y.C.old Y.C.dim j)
  exact ⟨Y.model,Y.C.frames.basis,Y.C.metric.metric,j,fun i => ⟨S i⟩⟩

end Fixed

/-! A single strictly interior order vector, with no prescribed power or
margin, suffices. The converse uses that each component lies over infinity. -/
namespace Fixed
variable (Y : Fixed f)

def slack : Prop := ∃ j : ℕ, 0 < j ∧ ∃ Q : BinaryPolynomial, Q ≠ 0 ∧
  ∀ i, 0 < (Y.D.v i).v (inc Q * Y.C.a i ^ j)

def infinity : Prop :=
  (∀ i, Y.C.a i ≠ 0) ∧ ∀ i, ∃ k, (Y.D.v i).v (inc (MvPolynomial.X k)) < 0

theorem slackOfBig (poles : Y.infinity) (h : Y.big) : Y.slack := by
  obtain ⟨m,hm,Q,hQ,_,hx⟩ := Y.growth.mp h
  refine ⟨m,hm,Q,hQ,fun i => ?_⟩
  obtain ⟨k,hk⟩ := poles.2 i
  have c := (Y.C.E.image m _).mp (hx k) i
  rw [map_mul,mul_right_comm] at c
  have hq := mul_ne_zero (inc_ne hQ) (pow_ne_zero m (poles.1 i))
  have hn := inc_ne (MvPolynomial.X_ne_zero (R := ℚ) k)
  have r := ((Y.D.v i).regular _).mp c |>.resolve_left (mul_ne_zero hq hn)
  rw [(Y.D.v i).product hq hn] at r
  omega

theorem bigOfSlack (h : Y.slack) : Y.big := by
  obtain ⟨m,hm,Q,hQ,hv⟩ := h
  let w := fun z : Y.D.I × Fin 2 => (-(Y.D.v z.1).v (inc (MvPolynomial.X z.2))).toNat
  obtain ⟨n,hn⟩ := (Set.finite_range w).bddAbove
  have hq : Q ∈ Y.adj.W m := by
    apply (Y.C.E.image m Q).mpr
    exact fun i => ((Y.D.v i).regular _).mpr (Or.inr (hv i).le)
  apply Y.growth.mpr
  refine ⟨m*(n+1),by positivity,Q^(n+1),pow_ne_zero _ hQ,Y.adj.raise hq _,fun k => ?_⟩
  apply (Y.C.E.image _ _).mpr
  intro i
  rw [map_mul,map_pow,pow_mul,mul_right_comm,← mul_pow]
  let z := inc Q * Y.C.a i ^ m
  by_cases hz : z = 0
  · change z^(n+1) * _ ∈ _
    rw [hz,zero_pow (by omega : n+1 ≠ 0),zero_mul]
    exact Subring.zero_mem _
  apply ((Y.D.v i).regular _).mpr
  right
  rw [(Y.D.v i).product (pow_ne_zero _ hz) (inc_ne (MvPolynomial.X_ne_zero k)),
    (Y.D.v i).power hz]
  have hw : (-(Y.D.v i).v (inc (MvPolynomial.X k))).toNat ≤ n := hn (Set.mem_range_self (i,k))
  have hp : 1 ≤ (Y.D.v i).v z := hv i
  have e := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg (n+1))
  omega

/-- A nonnegative weighted test on orders can refute growth without
bounding section ranks. -/
theorem obstruction (poles : Y.infinity) [Fintype Y.D.I]
    (w : Y.D.I → ℤ) (hw : ∀ i, 0 ≤ w i) (nz : ∃ i, 0 < w i)
    (certificate : ∀ Q : BinaryPolynomial, Q ≠ 0 →
      ∑ i, w i * (Y.D.v i).v (inc Q) ≤ 0)
    (classBound : ∑ i, w i * (Y.D.v i).v (Y.C.a i) ≤ 0) : ¬Y.big := by
  intro big
  obtain ⟨j,_,Q,hQ,hv⟩ := Y.slackOfBig poles big
  obtain ⟨i,hi⟩ := nz
  have h : 0 < ∑ k, w k * (Y.D.v k).v (inc Q * Y.C.a k ^ j) :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hw k) (hv k).le)
      ⟨i,Finset.mem_univ _,mul_pos hi (hv i)⟩
  have eq (k) : w k * (Y.D.v k).v (inc Q * Y.C.a k ^ j) =
      w k * (Y.D.v k).v (inc Q) + (j : ℤ) * (w k * (Y.D.v k).v (Y.C.a k)) := by
    rw [(Y.D.v k).product (inc_ne hQ) (pow_ne_zero _ (poles.1 k)),(Y.D.v k).power (poles.1 k)]
    ring
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum] at h
  exact h.not_ge (add_nonpos (certificate Q hQ)
    (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) classBound))

end Fixed

/-! Final consumer. The two providers only occur under their own guards. -/
def Sectors :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, Row27.value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (Row27.value (liftRat f)) → ArcPair s t (liftRat f) →
    PencilData f

def Growth (U : Sectors) : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial) hst hd hi hu hs hp,
    (U s t f hst hd hi hu hs hp).fix.big

theorem construction (U : Sectors) (grow : Growth U) : Seat58.Construction := by
  intro s t f hst hd hi hu hs hp
  let Y := (U s t f hst hd hi hu hs hp).fix
  exact ⟨Y.G.base,Y.r,⟨Y.fibre (grow s t f hst hd hi hu hs hp)⟩⟩

theorem surface (U : Sectors) (grow : Growth U) : Seat56.SurfaceInput :=
  Seat58.surface (construction U grow)

theorem covers (U : Sectors) (grow : Growth U) : CoverArithmetic :=
  Seat58.covers (construction U grow)

theorem sectorConsumer (tv : TVSpec) (U : Sectors) (grow : Growth U) (cnt : RemainingCounts) :
    PolynomialValues.Statement :=
  Seat58.assembled tv (construction U grow) cnt

def Planes :=
  Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (Row27.value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬Split55.BoxesOnly f → ¬Split55.Mixed f → PencilData f

def LocalWork (V : Planes) : Prop :=
  ∀ cap f hf ns hg hp hb hm,
    let Y := (V cap f hf ns hg hp hb hm).fix
    (∀ h : Y.big, Area58.LogFrame (Y.surface h) → Area58.LocalFaces f) ∧
      (¬ Y.big → Saving f)

theorem residual (V : Planes) (work : LocalWork V) : Area58.Residual := by
  intro cap f hf ns hg hp hb hm
  let Y := (V cap f hf ns hg hp hb hm).fix
  obtain ⟨yes,no⟩ := work cap f hf ns hg hp hb hm
  exact ⟨Y.area,fun h => ⟨Y.coordinates h,yes h (Y.strip h)⟩,no⟩

theorem assembled (tv : TVSpec) (U : Sectors) (grow : Growth U)
    (V : Planes) (work : LocalWork V) : PolynomialValues.Statement :=
  sectorConsumer tv U grow (Split55.reducedCounts (Area58.openCounts (residual V work)))

/-- Definitional comparison against the declaration-only interface. -/
theorem specification : TVSpec ↔ TruncatedHeightInequality := Iff.rfl

/-- The local work may use the normalized strip estimate from this very model. -/
theorem stripBound (Y : Fixed f) (h : Y.big) (cap : Capture) {τ : ℝ} (ht : 0 < τ) :
    ∃ P : BinaryPolynomial, P ≠ 0 ∧
      ∀ᶠ N : ℝ in atTop, ∀ z, |Area58.level f z| ≤ N → Area58.away P z →
        N^(-τ) ≤ Area58.weight (Y.strip h) z := by
  obtain ⟨P,hp,hP⟩ := Area58.modelWeight (Y.strip h) cap ht
  refine ⟨P,hp,?_⟩
  filter_upwards [hP] with N hN
  intro z hz ho
  have e := hN z hz ho
  rw [show (Y.strip h).Q = 1 from rfl,Nat.cast_one,inv_one,one_mul] at e
  exact e

end Seat59
end
