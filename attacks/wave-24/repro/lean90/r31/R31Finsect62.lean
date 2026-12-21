import R31Differentials61
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open R31Expand56 R31Producer57 R31Relations57 R31Places57 R31Walk57
open R31Query57 R31Target57 R31Expand56.Ready Row31 Row31.Machine Row31.Ladder
open R31Recipes58 R31Realize58 R31Model59 R31Lines60 R31Proj60 R31Roots57 R31Disc57
open R31Graph57 (Torus)
open R31Plane56.Powers
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace R31Finsect62
open MvPolynomial
section Algebra
variable {ι K : Type} [Field K]

/-- Multiplicative size at infinity. Zero is treated separately. -/
def polynomialSize (K ι : Type) [Field K] :
    Valuation (MvPolynomial ι K) (WithZero (Multiplicative ℤ)) := by
  classical
  refine
    { toFun := fun p => if p = 0 then 0 else WithZero.exp (p.totalDegree : ℤ)
      map_zero' := ite_eq_left rfl
      map_one' := by simp
      map_mul' := ?_
      map_add_le_max' := ?_ }
  · intro p q
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simp only [ite_eq_right hp, ite_eq_right hq, ite_eq_right (mul_ne_zero hp hq),
      totalDegree_mul_of_isDomain hp hq, Nat.cast_add, WithZero.exp_add]
  · intro p q
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    by_cases hs : p + q = 0
    · simp [hs]
    simp only [ite_eq_right hp, ite_eq_right hq, ite_eq_right hs, le_max_iff, WithZero.exp_le_exp,
      Nat.cast_le]
    exact le_max_iff.mp (totalDegree_add p q)

theorem size_ne (p : MvPolynomial ι K) (hp : p ≠ 0) :
    polynomialSize K ι p = WithZero.exp (p.totalDegree : ℤ) := by
  classical
  exact ite_eq_right hp

theorem size_support (K ι : Type) [Field K] :
    nonZeroDivisors (MvPolynomial ι K) ≤ (polynomialSize K ι).supp.primeCompl := by
  intro p hp
  change p ∉ (polynomialSize K ι).supp
  rw [Valuation.mem_supp_iff,size_ne p (nonZeroDivisors.ne_zero hp)]
  exact WithZero.exp_ne_zero

def infinity (K ι : Type) [Field K] :
    Valuation (FractionRing (MvPolynomial ι K)) (WithZero (Multiplicative ℤ)) :=
  (polynomialSize K ι).extendToLocalization (size_support K ι) _

theorem infinity_apply (p : MvPolynomial ι K) :
    infinity K ι (algebraMap _ _ p) = polynomialSize K ι p :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

theorem infinity_X (i : ι) :
    infinity K ι (algebraMap _ _ (X i : MvPolynomial ι K)) = WithZero.exp (1:ℤ) := by
  rw [infinity_apply,size_ne _ (X_ne_zero _),totalDegree_X,Nat.cast_one]

theorem infinity_base (c : K) :
    algebraMap K (FractionRing (MvPolynomial ι K)) c ∈ (infinity K ι).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply K (MvPolynomial ι K)
    (FractionRing (MvPolynomial ι K)), infinity_apply]
  change polynomialSize K ι (C c) ≤ 1
  by_cases hc : C c = (0 : MvPolynomial ι K)
  · rw [hc,map_zero]; exact zero_le
  rw [size_ne _ hc,totalDegree_C,Nat.cast_zero,WithZero.exp_zero]

theorem infinity_bound (p : MvPolynomial ι K) (d : ℕ) :
    infinity K ι (algebraMap _ _ p) ≤ WithZero.exp (1:ℤ)^d ↔ p.totalDegree ≤ d := by
  rw [infinity_apply]
  by_cases hp : p = 0
  · simp [hp]
  rw [size_ne _ hp,← WithZero.exp_nsmul,WithZero.exp_le_exp,nsmul_eq_mul,mul_one,
    Nat.cast_le]

/-- The polynomial subring is the intersection of its valuation overrings.
    This handles every affine coordinate pole at once. -/
theorem polynomial_of_centres {R F : Type} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [IsIntegrallyClosed R] (z : F)
    (h : ∀ A : ValuationSubring F, (∀ p, algebraMap R F p ∈ A) → z ∈ A) :
    ∃ p, algebraMap R F p = z := by
  let S := (algebraMap R F).range
  let : Algebra R S := (algebraMap R F).rangeRestrict.toAlgebra
  let : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hs : Function.Surjective (algebraMap R S) := by
    rintro ⟨a,b,rfl⟩
    exact ⟨b,rfl⟩
  have : Algebra.IsIntegral R S := Algebra.isIntegral_of_surjective hs
  have : IsIntegrallyClosedIn S F := by
    refine isIntegrallyClosedIn_iff.mpr ⟨fun _ _ e => Subtype.ext e,?_⟩
    intro x hx
    have hx' : IsIntegral R x := isIntegral_trans x hx
    obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
    exact ⟨algebraMap R S p,hp⟩
  change z ∈ S
  by_contra hn
  obtain ⟨A,ha,hz⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  exact hz (h A fun p => ha (show algebraMap R F p ∈ S from ⟨p,rfl⟩))

/-- A normalized local frame gives one simultaneous unit and integral tuple.
    Its first entry has size exactly the inverse of the maximum size. -/
theorem first_size {F G I : Type} [Field F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (b : F) (u : I → F) (m : G)
    (h : ∀ i, b * u i ∈ v.valuationSubring) (he : ∃ i, b * u i = 1)
    (hub : ∀ i, v (u i) ≤ m) (hm : ∃ i, v (u i) = m) :
    v b * m = 1 := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := he
  apply le_antisymm
  · rw [← hi,← map_mul]
    exact h i
  · have eq : v b * v (u j) = 1 := by rw [← map_mul,hj,map_one]
    exact eq.symm.le.trans (mul_le_mul_of_nonneg_left (hub j) zero_le)

theorem support_size {F G : Type} [Field F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) {z b : F} {d : ℕ} {m : G}
    (hb : v b * m = 1) (hw : z * b^d ∈ v.valuationSubring) :
    v z ≤ m^d := by
  have h : v z * v b ^ d ≤ 1 := by rw [← map_pow,← map_mul];exact hw
  have e := mul_le_mul_of_nonneg_right h (show 0 ≤ m ^ d from zero_le)
  rwa [mul_assoc,← mul_pow,hb,one_pow,mul_one,one_mul] at e

theorem degree_zero (p : MvPolynomial ι K) :
    infinity K ι (algebraMap _ _ p) ≤ 1 ↔ p = C (p.coeff 0) := by
  simpa only [pow_zero,Nat.le_zero,totalDegree_eq_zero_iff_eq_C] using infinity_bound p 0

theorem pole_control (K : Type) [Field K] (i : ι) (d : ℕ) :
    infinity K ι (algebraMap _ _ ((X i : MvPolynomial ι K)^d)) ≤ WithZero.exp (1:ℤ)^d ∧
    ¬ infinity K ι (algebraMap _ _ ((X i : MvPolynomial ι K)^(d+1))) ≤
      WithZero.exp (1:ℤ)^d := by
  simp only [infinity_bound,totalDegree_X_pow,le_refl,Nat.not_succ_le_self,not_false_eq_true,
    and_self]

/-- Omitting the affine coordinate test would admit 1/Xᵢ even in degree zero. -/
theorem missing_control (K : Type) [Field K] (i : ι) :
    let F := FractionRing (MvPolynomial ι K)
    let x := algebraMap (MvPolynomial ι K) F (X i)
    infinity K ι x⁻¹ ≤ 1 ∧
    ∃ A : ValuationSubring F, (∀ p, algebraMap (MvPolynomial ι K) F p ∈ A) ∧ x⁻¹ ∉ A := by
  intro F x
  constructor
  · change infinity K ι (algebraMap _ _ (X i : MvPolynomial ι K))⁻¹ ≤ 1
    rw [map_inv₀,infinity_X,← WithZero.exp_neg,← WithZero.exp_zero (M := ℤ),
      WithZero.exp_le_exp]
    decide
  · by_contra! h
    obtain ⟨p,hp⟩ := polynomial_of_centres (R := MvPolynomial ι K) x⁻¹ h
    have hn : x ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι K) F)).mpr (X_ne_zero i)
    apply (X_prime (R := K) (i := i)).not_isUnit
    apply IsUnit.of_mul_eq_one p
    apply IsFractionRing.injective (MvPolynomial ι K) F
    rw [map_mul,hp,map_one]
    exact mul_inv_cancel₀ hn
end Algebra

section Geometry
variable {K F I : Type} [Field K] [Field F] [Algebra K F]
    {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U V : Y.Opens} {L : Y.Modules}

/-- Properness extends this very generic test point over the valuation ring. -/
theorem extend_point (hp : IsProper π) (x : Y.pt F)
    (he : π.pt x = Sp.pt (algebraMap K F))
    (A : ValuationSubring F) (ha : ∀ c, algebraMap K F c ∈ A) :
    ∃ y : Sp A ⟶ Y, Sp.map A.subtype ≫ y = x.hom := by
  let b := (algebraMap K F).codRestrict A ha
  have eq : x.hom ≫ π = Sp.map (algebraMap K F) := congrArg Scheme.pt.hom he
  have sq : CommSq x.hom (Sp.map A.subtype) π (Sp.map b) := by
    constructor
    rw [eq]
    unfold Sp.map
    rw [← Spec.map_comp]
    rfl
  let S : ValuativeCommSq π := ⟨A,F,x.hom,Sp.map b,sq⟩
  have hv : ValuativeCriterion π := by
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  have : sq.HasLift := hv.existence S
  exact ⟨sq.lift,sq.fac_left⟩

theorem integral_chart (hp : IsProper π) (x : Y.pt F)
    (he : π.pt x = Sp.pt (algebraMap K F))
    (A : ValuationSubring F) (ha : ∀ c, algebraMap K F c ∈ A) :
    ∃ z : Y, ∀ V : Y.Opens, z ∈ V →
      ∃ hv : ⊤ ≤ x.hom ⁻¹ᵁ V, ∀ p : Γ(Y,V), R31Model59.read x.hom hv p ∈ A := by
  obtain ⟨y,hy⟩ := extend_point hp x he A ha
  refine ⟨y (IsLocalRing.closedPoint A),?_⟩
  intro V hz
  have hall : ⊤ ≤ y ⁻¹ᵁ V := ((IsLocalRing.closedPoint_mem_iff (y ⁻¹ᵁ V)).mp hz).ge
  have hg : ⊤ ≤ (Sp.map A.subtype ≫ y) ⁻¹ᵁ V := fun t _ => hall
    (show Sp.map A.subtype t ∈ (⊤ : (Sp A).Opens) from trivial)
  rw [← hy]
  refine ⟨hg,fun p => ?_⟩
  have e : R31Model59.read (Sp.map A.subtype ≫ y) hg p =
      A.subtype (R31Model59.read y hall p) :=
    R31Plane56.Degree.read_base A.subtype y hall hg p
  rw [e]
  exact (R31Model59.read y hall p).property

/-- Compare the same two coefficients after restriction to the overlap. -/
theorem read_change (x : Y.pt F) (hu : ⊤ ≤ x.hom ⁻¹ᵁ U) (hv : ⊤ ≤ x.hom ⁻¹ᵁ V)
    {s t : Γ(L,⊤)} (hs : FreeOn s U) (ht : FreeOn t V) (w : Γ(L,⊤)) :
    R31Model59.read x.hom hv (R31Plane56.Powers.coeff ht w) =
    R31Model59.read x.hom hu (R31Plane56.Powers.coeff hs w) *
      R31Model59.read x.hom hv (R31Plane56.Powers.coeff ht s) := by
  let i := homOfLE (show V ⊓ U ≤ V from inf_le_left)
  let j := homOfLE (show V ⊓ U ≤ U from inf_le_right)
  have h : ⊤ ≤ x.hom ⁻¹ᵁ (V ⊓ U) := fun _ hz => ⟨hv hz,hu hz⟩
  have e := R31Plane56.Powers.compare ht hs w i j _ (restrict_coeff ht s i).symm
  have eq := congrArg (R31Model59.read x.hom h) e
  dsimp only [i,j] at eq
  rw [map_mul,read_res,read_res,read_res] at eq
  exact eq

theorem coeff_power {s t : Γ(L,⊤)} (ht : FreeOn t V) (d : ℕ) :
    R31Plane56.Powers.coeff (power_free t ht d) (power Y s d) =
      R31Plane56.Powers.coeff ht s ^ d := by
  apply (power_free t ht d V le_rfl).1
  exact (coeff_spec _ _).trans (scale_power s t V _ (coeff_spec ht s).symm d)

/-- All tuple entries, a unit pivot, and all tensor powers use one local frame. -/
theorem centre (hp : IsProper π) (x : Y.pt F) (hx : x.support ∈ U)
    (he : π.pt x = Sp.pt (algebraMap K F))
    (s : Γ(L,⊤)) (hs : FreeOn s U) (t : I → Γ(L,⊤)) (r : I → Γ(Y,U))
    (hr : ∀ i, raw (t i) U = r i • raw s U)
    (hc : ∀ y : Y, ∃ (i : I) (V : Y.Opens), y ∈ V ∧ FreeOn (t i) V)
    (A : ValuationSubring F) (ha : ∀ c, algebraMap K F c ∈ A) :
    let f := R31Model59.read x.hom (all_spec x hx)
    ∃ b : F, b ∈ A ∧ (∀ i, b * f (r i) ∈ A) ∧ (∃ i, b * f (r i) = 1) ∧
      ∀ (d : ℕ) (w : Γ(tp L d,⊤)),
        f (R31Plane56.Powers.coeff (power_free s hs d) w) * b^d ∈ A := by
  intro f
  obtain ⟨z,hz⟩ := integral_chart hp x he A ha
  obtain ⟨j,V,hzv,ht⟩ := hc z
  obtain ⟨hv,hm⟩ := hz V hzv
  let g := R31Model59.read x.hom hv
  let b := g (R31Plane56.Powers.coeff ht s)
  have h (i : I) : b * f (r i) = g (R31Plane56.Powers.coeff ht (t i)) := by
    have e : R31Plane56.Powers.coeff hs (t i) = r i :=
      (hs U le_rfl).1 ((coeff_spec _ _).trans (hr i))
    rw [mul_comm,← e]
    exact (read_change x (all_spec x hx) hv hs ht (t i)).symm
  refine ⟨b,hm _,fun i => (h i).symm ▸ hm _,⟨j,?_⟩,?_⟩
  · have e : R31Plane56.Powers.coeff ht (t j) = 1 :=
      (ht V le_rfl).1 ((coeff_spec _ _).trans (one_smul _ _).symm)
    rw [h,e,map_one]
  · intro d w
    have e := read_change x (all_spec x hx) hv (power_free s hs d) (power_free (t j) ht d) w
    rw [coeff_power,map_pow] at e
    exact e ▸ hm _
end Geometry

section Support
open Growth
variable {K : Type} [Field K] {n : ℕ} {I : Type}
    {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens} {L : Y.Modules}

/-- Apply the local calculation first over all polynomial overrings, then at infinity.
    No converse or dimension estimate is needed. -/
theorem simplex (u : I → FF K n)
    (hu : ∀ i, u i = 1 ∨ ∃ j, u i = xx K n j)
    (hone : ∃ i, u i = 1) (hvar : ∃ i j, u i = xx K n j)
    (z : FF K n) (d : ℕ)
    (h : ∀ A : ValuationSubring (FF K n), (∀ c, algebraMap K (FF K n) c ∈ A) →
      ∃ b, (∀ i, b * u i ∈ A) ∧ (∃ i, b * u i = 1) ∧ z * b^d ∈ A) :
    z ∈ (restrictTotalDegree (Fin n) K d).map (emb K n).toLinearMap := by
  have affine (A : ValuationSubring (FF K n))
      (ha : ∀ p, algebraMap (P K n) (FF K n) p ∈ A) : z ∈ A := by
    obtain ⟨b,hb,he,hw⟩ := h A (fun c => by
      rw [IsScalarTower.algebraMap_apply K (P K n) (FF K n)];exact ha _)
    have ht : ∀ i, A.valuation (u i) ≤ 1 := by
      intro i
      rcases hu i with e|⟨j,e⟩
      · rw [e,map_one]
      · rw [e,A.valuation_le_one_iff]
        exact ha (X j)
    obtain ⟨i,hi⟩ := hone
    have hsize := first_size A.valuation b u 1 (by
      rw [A.valuationSubring_valuation];exact hb) he ht ⟨i,by rw [hi,map_one]⟩
    have e := support_size A.valuation (z := z) (d := d) hsize (by
      rw [A.valuationSubring_valuation];exact hw)
    rwa [one_pow,A.valuation_le_one_iff] at e
  obtain ⟨p,hp⟩ := polynomial_of_centres z affine
  refine ⟨p,(mem_restrictTotalDegree _ _ _).mpr ?_,hp⟩
  let v := infinity K (Fin n)
  obtain ⟨b,hb,he,hw⟩ := h v.valuationSubring infinity_base
  have ht : ∀ i, v (u i) ≤ WithZero.exp (1:ℤ) := by
    intro i
    rcases hu i with e|⟨j,e⟩
    · rw [e,map_one,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp];decide
    · rw [e];exact (infinity_X j).le
  obtain ⟨i,j,hj⟩ := hvar
  have hsize := first_size v b u _ hb he ht ⟨i,by rw [hj];exact infinity_X j⟩
  rw [← infinity_bound,hp]
  exact support_size v hsize hw

/-- The extra coordinate is the inverse product. Clear a single power of the
    product before using polynomial injectivity. -/
theorem torus_injective (T : Torus π U n) (x : Y.pt (FF K n))
    (hx : x.support ∈ U) (he : π.pt x = Sp.pt (algebraMap K (FF K n)))
    (ht : ∀ j : Fin n, R31Model59.read x.hom (all_spec x hx) (T.ρ (X j.castSucc)) =
      xx K n j) :
    Function.Injective (R31Model59.read x.hom (all_spec x hx)) := by
  let f := R31Model59.read x.hom (all_spec x hx)
  let a : P K n →+* Γ(Y,U) := T.ρ.comp (rename Fin.castSucc).toRingHom
  have ag (p : P K n) : a p = T.ρ (rename Fin.castSucc p) := rfl
  have ax (i : Fin n) : a (X i) = T.ρ (X i.castSucc) := by rw [ag,rename_X]
  have comp : f.comp a = algebraMap (P K n) (FF K n) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,ag,rename_C,T.base]
      have e (s : Γ(Y,U)) : R31Graph57.sectionEv x hx s = f s := by
        have e' := R31Plane56.readout s x hx (all_spec x hx)
        change x.evalOs (R31Plane56.extend U s x.support) = _ at e'
        rw [R31Plane56.extend,dite_eq_left hx] at e'
        exact e'
      rw [← e]
      have h := DFunLike.congr_fun (R31Graph57.sectionScalar (π := π) T.aff x hx) c
      rw [he] at h
      refine h.trans ?_
      change (Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap K (FF K n))))).hom c = _
      rw [Spec.preimage_map]
      exact IsScalarTower.algebraMap_apply K (P K n) (FF K n) c
    · intro j
      rw [RingHom.comp_apply,ax]
      exact ht j
  let D : P K n := ∏ j : Fin n, X j
  have inv : a D * T.ρ (X (Fin.last n)) = 1 := by
    have hh : T.ρ (R31Graph57.rel K n) = 0 := by
      rw [← RingHom.mem_ker,T.kernel]; exact Ideal.subset_span (Set.mem_singleton _)
    rw [R31Graph57.rel,map_sub,map_prod,map_one,sub_eq_zero,Fin.prod_univ_castSucc] at hh
    simp only [D,map_prod,ax]
    exact hh
  have clear (q : MvPolynomial (Fin (n+1)) K) :
      ∃ (m : ℕ) (p : P K n), T.ρ q * a D ^ m = a p := by
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨0,C c,by rw [pow_zero,mul_one,ag,rename_C]⟩
    | add q q' h h' =>
      obtain ⟨m,p,e⟩ := h
      obtain ⟨l,p',e'⟩ := h'
      refine ⟨m+l,p*D^l+p'*D^m,?_⟩
      rw [map_add,add_mul,map_add,map_mul,map_mul,map_pow,map_pow,← e,← e',pow_add]
      ring
    | mul_X q i h =>
      obtain ⟨m,p,e⟩ := h
      cases i using Fin.lastCases with
      | last =>
        refine ⟨m+1,p,?_⟩
        rw [map_mul,pow_succ,← e]
        calc
          _ = T.ρ q * a D ^ m * (a D * T.ρ (X (Fin.last n))) := by ring
          _ = _ := by rw [inv,mul_one]
      | cast i =>
        refine ⟨m,p * X i,?_⟩
        rw [map_mul,map_mul,ax,← e,mul_right_comm]
  intro y y' e
  have ef : f (y-y') = 0 := (map_sub f _ _).trans (sub_eq_zero.mpr e)
  obtain ⟨q,hq⟩ := T.onto (y-y')
  obtain ⟨m,p,ec⟩ := clear q
  rw [hq] at ec
  have hz : p = 0 := by
    apply IsFractionRing.injective (P K n) (FF K n)
    rw [map_zero,← comp,RingHom.comp_apply,← ec,map_mul,ef,zero_mul]
  rw [hz,map_zero] at ec
  apply sub_eq_zero.mp
  apply ((IsUnit.of_mul_eq_one _ inv).pow m).mul_right_cancel
  rw [ec,zero_mul]

variable [AlgebraicGeometry.IsIntegral Y]

/-- An actual K-linear injection for the structural action on the global sections. -/
theorem bounded_embedding (hp : IsProper π) (T : Torus π U n)
    (x : Y.pt (FF K n)) (hx : x.support ∈ U) (he : π.pt x = Sp.pt (algebraMap K (FF K n)))
    (ht : ∀ j : Fin n, R31Model59.read x.hom (all_spec x hx) (T.ρ (X j.castSucc)) =
      xx K n j)
    (s : Γ(L,⊤)) (hs : FreeOn s U) (t : I → Γ(L,⊤)) (r : I → Γ(Y,U))
    (hr : ∀ i, raw (t i) U = r i • raw s U)
    (hc : ∀ y : Y, ∃ (i : I) (V : Y.Opens), y ∈ V ∧ FreeOn (t i) V)
    (hu : ∀ i, r i = 1 ∨ ∃ j : Fin n, r i = T.ρ (X j.castSucc))
    (hone : ∃ i, r i = 1) (hvar : ∃ (i : I) (j : Fin n), r i = T.ρ (X j.castSucc))
    (d : ℕ) :
    let _mod := globals π (tp L d)
    ∃ φ : Γ(tp L d,⊤) →ₗ[K] ↥((restrictTotalDegree (Fin n) K d).map (emb K n).toLinearMap),
      Function.Injective φ := by
  intro _mod
  let f := R31Model59.read x.hom (all_spec x hx)
  let φ : Γ(tp L d,⊤) →ₗ[K] FF K n := Growth.evaluate π x hx he (power_free s hs d)
  have hf : Function.Injective φ := by
    apply (torus_injective T x hx he ht).comp
    apply coeff_inj (power_free s hs d) ⟨x.support,hx⟩
    intro y
    obtain ⟨i,V,hv,ht'⟩ := hc y
    exact ⟨V,_,hv,power_free (t i) ht' d⟩
  let u := fun i => f (r i)
  have hv (i) (j : Fin n) (e : r i = T.ρ (X j.castSucc)) : u i = xx K n j :=
    (congrArg f e).trans (ht j)
  have h1 (i) (e : r i = 1) : u i = 1 := (congrArg f e).trans (map_one _)
  have hall : ∀ i, u i = 1 ∨ ∃ j, u i = xx K n j := by
    intro i
    rcases hu i with e|⟨j,e⟩
    · exact Or.inl (h1 i e)
    · exact Or.inr ⟨j,hv i j e⟩
  obtain ⟨k,hk⟩ := hone
  obtain ⟨i,j,hi⟩ := hvar
  have bound (w : Γ(tp L d,⊤)) :
      φ w ∈ (restrictTotalDegree (Fin n) K d).map (emb K n).toLinearMap := by
    apply simplex u hall ⟨k,h1 k hk⟩ ⟨i,j,hv i j hi⟩
    intro A ha
    obtain ⟨b,_,hb,he',hw⟩ := centre hp x hx he s hs t r hr hc A ha
    exact ⟨b,hb,he',hw d w⟩
  exact ⟨φ.codRestrict _ bound,fun _ _ e => hf (congrArg Subtype.val e)⟩

open Ordered
/-- The ordered tuple is exactly [1,X₁,...,Xₙ], including the original order of its
    sections. The units on the generating loci give the cover used at the centres. -/
theorem finite_line {q : Request} {α : K} {T : Torus π U n} (hp : IsProper π)
    (hn : dimQ q = n) (hn' : 0 < n)
    (H : Frames.Covered (generic T α (errorPlus q))) :
    FiniteSections π (Ordered.line H).L := by
  subst n
  let ps := errorPlus q
  let i : Fin ps.length := ⟨0,by simp [ps,errorPlus]⟩
  let r := entries T α ps
  have h1 : r i = 1 := by
    change T.ρ (unitP.val α (dimQ q + 1)) = _
    simp [unitP,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]
  let hunit : IsUnit (r i) := h1.symm ▸ isUnit_one
  let A : Frames.Chart (generic T α ps) i :=
    ⟨U,generic_torus T,r,hunit,1,by intro l;rw [Units.val_one,one_mul];rfl⟩
  let D := Frames.glueData H
  let s := Frames.sec D i
  have hs : FreeOn s U := fun V hv => Frames.on_open D i V (hv.trans (Frames.inside A))
  have hr (k : Fin ps.length) : raw (Frames.sec D k) U = r k • raw s U := by
    have hinv : (↑hunit.unit⁻¹ : Γ(Y,U)) = 1 := by
      have h := hunit.val_inv_mul
      exact (mul_one _).symm.trans ((congrArg (fun a => (↑hunit.unit⁻¹ : Γ(Y,U)) * a) h1.symm).trans h)
    apply Subtype.ext
    funext y
    have h := Frames.coordinate H A y.val y.property k
    change _ = (Y.germOs U _ _ (r k) * Y.germOs U _ _ (↑hunit.unit⁻¹)) * _ at h
    rw [hinv,map_one,mul_one] at h
    exact h
  have hc (y : Y) : ∃ (k : Fin ps.length) (V : Y.Opens), y ∈ V ∧ FreeOn (Frames.sec D k) V := by
    obtain ⟨k,hk⟩ := D.cover y
    exact ⟨k,D.U k,hk,fun V hv => Frames.on_open D k V hv⟩
  let j : Fin (dimQ q) → Fin ps.length := fun a => ⟨a.val+1,by simp [ps,errorPlus]⟩
  have hj (a : Fin (dimQ q)) : r (j a) = T.ρ (X a.castSucc) := by
    have e : r (j a) = T.ρ ((atom a.val).val α (dimQ q + 1)) := by
      simp [r,entries,j,ps,errorPlus]
    exact e.trans (R31Differentials61.Xatom T α a)
  have hcase (k : Fin ps.length) : r k = 1 ∨ ∃ a : Fin (dimQ q), r k = T.ρ (X a.castSucc) := by
    rcases k with ⟨_|l,hk⟩
    · exact Or.inl h1
    · have hl : l < dimQ q := by simpa [ps,errorPlus] using hk
      exact Or.inr ⟨⟨l,hl⟩,hj ⟨l,hl⟩⟩
  obtain ⟨x,he,hx,ht⟩ := torus_variables T α
  have ht' (a : Fin (dimQ q)) :
      R31Model59.read x.hom (all_spec x hx) (T.ρ (X a.castSucc)) = xx K (dimQ q) a := by
    have e := ht a
    rw [R31Differentials61.Xatom] at e
    exact e
  intro d
  let _mod := globals π (tp (Ordered.line H).L d)
  let a : Fin (dimQ q) := ⟨0,hn'⟩
  obtain ⟨φ,hφ⟩ := bounded_embedding hp T x hx he ht' s hs (Frames.sec D) r hr hc hcase
    ⟨i,h1⟩ ⟨j a,a,hj a⟩ d
  have := Module.Finite.map (restrictTotalDegree (Fin (dimQ q)) K d)
    (emb K (dimQ q)).toLinearMap
  exact Module.Finite.of_injective φ hφ
end Support

/-- The right conjunct at the unmodified application binders. The line is identified
    by the equality in the witness, without reducing the existential choice. -/
theorem finiteSections :
  ∀ f : Solver, ∀ (hrec : Partrec f) (hp : Positive f),
  ∀ t, ∀ (ht : R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t),
  ∀ a, ∀ (ha : a ∈ openState (install (payload t))) (hne : alone a.1.2.1 = false),
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    ∀ (hf : Fixed σ α z c o ambient V v) (hx : Local σ z c o ambient V v a.1 a.2 p b G' g),
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let Y := space hu α
      let π : Y ⟶ Sp K := baseMap hu α
      Growth.FiniteSections π
        (R31Differentials61.application f hrec hp t ht a ha hne K _ _ σ α z c o n ambient V v p b G' r g hf hx u hu).choose := by
  intro f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G r g hf hx u hu
  have h := (R31Differentials61.application f hrec hp t ht a ha hne K hK hN σ α z c o n
    ambient V v p b G r g hf hx u hu).choose_spec.1
  obtain ⟨hn,_,ρ,T,hi,hc,S,hL,_⟩ := h
  dsimp only
  rw [hL]
  exact finite_line (R31Proj60.proper hu α) hn (by omega)
    (LocalCalculation.covers hc hu S.sites).2.2

/-- Only the original left conjunct. -/
def Dimension : Prop :=
  ∀ f : Solver, ∀ (_hrec : Partrec f) (_hp : Positive f),
  ∀ t, ∀ (_ht : R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t),
  ∀ a, ∀ (_ha : a ∈ openState (install (payload t))) (_hne : alone a.1.2.1 = false),
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    ∀ (_hf : Fixed σ α z c o ambient V v) (_hx : Local σ z c o ambient V v a.1 a.2 p b G' g),
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let Y := space hu α
      topologicalKrullDim Y = ↑(r+2 : ℕ)
theorem producers (dimension : Dimension) : R31Lines60.Producers := by
  apply R31Differentials61.producers
  intro f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G r g hf hx u hu
  exact ⟨dimension f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G r g hf hx u hu,
    finiteSections f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G r g hf hx u hu⟩

theorem strict (dimension : Dimension) (construct : R31Resolve60.Construct)
    (hs : solveSpec) : Frozen.Statement :=
  R31Lines60.strict (R31Resolve60.resolve construct) (producers dimension) hs

theorem endpoint (dimension : Dimension) (construct : R31Resolve60.Construct) :
    solveSpec → SkolemPositivity.Statement :=
  R31Application60.endpoint (R31Resolve60.resolve construct) (producers dimension)

end R31Finsect62
end
