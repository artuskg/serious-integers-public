import R27Adjoint69
import R27Log68

/-! Polynomial and multiplicative parametrizations of the actual generic rings.
The pole-selection calculation generalizes R27Pencil59 to the coefficient field
of the parametrization. The source and polynomial target are normalized together. -/
noncomputable section
namespace R27Adjoint69Marks
open Polynomial IntermediateField
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 6500

section Normal
variable {k : Type} [Field k]
local instance (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

theorem bigger {x y : (RatFunc k)} (hy : y ≠ 0) (h : x.intDegree < y.intDegree) :
    x + y ≠ 0 ∧ (x + y).intDegree = y.intDegree := by
  have hs : x + y ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e, RatFunc.intDegree_neg] at h
    exact lt_irrefl _ h
  refine ⟨hs, le_antisymm ((RatFunc.intDegree_add_le hy hs).trans (max_eq_right h.le).le) ?_⟩
  have e : -x + (x + y) = y := by ring
  have u := RatFunc.intDegree_add_le hs (show -x + (x+y) ≠ 0 by rwa [e])
  rw [e,RatFunc.intDegree_neg] at u
  exact (le_max_iff.mp u).resolve_left (not_le.mpr h)

theorem degreeAtPole (w : (RatFunc k)) (hw : 0 < w.intDegree) (p : k[X]) (hp : p ≠ 0) :
    aeval w p ≠ 0 ∧ (aeval w p).intDegree = p.natDegree * w.intDegree := by
  have wn : w ≠ 0 := fun e => by simp [e] at hw
  induction p using Polynomial.recOnHorner with
  | M0 => exact (hp rfl).elim
  | MC p a h0 ha ih =>
    rw [map_add,aeval_C,show algebraMap k (RatFunc k) = RatFunc.C from rfl,natDegree_add_C]
    by_cases h : p = 0
    · rw [h,map_zero,zero_add,RatFunc.intDegree_C,natDegree_zero,Nat.cast_zero,zero_mul]
      exact ⟨(_root_.map_ne_zero RatFunc.C).mpr ha,rfl⟩
    have hd : 0 < p.natDegree := Nat.pos_of_ne_zero (fun he =>
      h (by rw [eq_C_of_natDegree_eq_zero he,h0,map_zero]))
    obtain ⟨ne,de⟩ := ih h
    rw [add_comm]
    have u := bigger ne (show (RatFunc.C a).intDegree < (aeval w p).intDegree by
      rw [RatFunc.intDegree_C,de]; positivity)
    exact ⟨u.1,u.2.trans de⟩
  | MX p h ih =>
    obtain ⟨ne,de⟩ := ih h
    rw [map_mul,aeval_X,natDegree_mul_X h,RatFunc.intDegree_mul ne wn,de]
    exact ⟨mul_ne_zero ne wn, by push_cast; ring⟩

theorem shiftAtInfinity (w : (RatFunc k)) (nc : ∀ c : k, w ≠ RatFunc.C c)
    (hw : w.intDegree ≤ 0) : ∃ c : k, (w - RatFunc.C c).intDegree < 0 := by
  rcases hw.eq_or_lt with he|lt
  · let a := w.num.leadingCoeff / w.denom.leadingCoeff
    have hn : w.num ≠ 0 := RatFunc.num_ne_zero (by simpa using nc 0)
    have hd := w.denom_ne_zero
    have hdl := leadingCoeff_ne_zero.mpr hd
    have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hn) hdl
    let p := w.num - C a * w.denom
    have dp : p.degree < w.num.degree := by
      apply degree_sub_lt_left _ hn
      · rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ hdl]
      rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha),degree_eq_natDegree hd,
        degree_eq_natDegree hn]
      unfold RatFunc.intDegree at he
      congr 1
      omega
    have e : w - RatFunc.C a = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) w.denom := by
      have eq := RatFunc.num_div_denom w
      unfold p
      rw [map_sub,map_mul,RatFunc.algebraMap_C,sub_div,eq,
        mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hd)]
    have heq : w.num.natDegree = w.denom.natDegree := by
      unfold RatFunc.intDegree at he
      omega
    have pn : p ≠ 0 := by
      intro h
      apply nc a
      exact sub_eq_zero.mp (by rw [e,h,map_zero,zero_div])
    refine ⟨a,?_⟩
    rw [e,RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero pn)
      (RatFunc.algebraMap_ne_zero hd),RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
    have dl := natDegree_lt_natDegree pn dp
    omega
  exact ⟨0,by simpa using lt⟩

theorem poleGenerator (E : IntermediateField k (RatFunc k)) (u : (RatFunc k)) (hu : u ∈ E)
    (du : 0 < u.intDegree) : ∃ w : (RatFunc k), 0 < w.intDegree ∧ E = k⟮w⟯ := by
  let w := RatFunc.Luroth.generator E
  have e : E = k⟮w⟯ := RatFunc.Luroth.eq_adjoin_generator
  have nc (c : k) : w ≠ RatFunc.C c := by
    intro h
    have sub : E ≤ ⊥ := by
      rw [e,adjoin_simple_le_iff,mem_bot]
      exact ⟨c,h.symm⟩
    obtain ⟨a,ha⟩ := mem_bot.mp (sub hu)
    change RatFunc.C a = u at ha
    rw [← ha,RatFunc.intDegree_C] at du
    exact lt_irrefl _ du
  by_cases pos : 0 < w.intDegree
  · exact ⟨w,pos,e⟩
  obtain ⟨c,hc⟩ := shiftAtInfinity w nc (not_lt.mp pos)
  let v := (w - RatFunc.C c)⁻¹
  refine ⟨v,by unfold v; rw [RatFunc.intDegree_inv]; omega,?_⟩
  rw [e]
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    have mem := k⟮v⟯.add_mem (k⟮v⟯.inv_mem (mem_adjoin_simple_self k v))
      (k⟮v⟯.algebraMap_mem c)
    change (w - RatFunc.C c)⁻¹⁻¹ + RatFunc.C c ∈ k⟮v⟯ at mem
    simpa using mem
  exact adjoin_simple_le_iff.mpr (k⟮w⟯.inv_mem
    (k⟮w⟯.sub_mem (mem_adjoin_simple_self k w) (k⟮w⟯.algebraMap_mem c)))

/-- The same monic equation applies to the normal source and to the polynomial target. -/
theorem liftPole {B J : Type} [CommRing B] [IsDomain B] [Algebra k B] [IsIntegrallyClosed B]
    [Field J] [Algebra k J] [Algebra B J] [IsScalarTower k B J] [IsFractionRing B J]
    (z : J) (f : B) (p q : k[X]) (hd : q.natDegree < p.natDegree)
    (e : aeval z p = algebraMap B J f * aeval z q) : ∃ v : B, algebraMap B J v = z := by
  let j := algebraMap k B
  let P := p.map j - C f * q.map j
  have hp : p ≠ 0 := fun h => by simp [h] at hd
  have lc : P.leadingCoeff = j p.leadingCoeff := by
    unfold P
    rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_map_of_injective (algebraMap k B).injective]
    apply degree_lt_degree
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [natDegree_map,natDegree_map]
    exact hd
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine ⟨P * C (j p.leadingCoeff⁻¹), Monic.def.mpr ?_, ?_⟩
  · rw [leadingCoeff_mul,lc,leadingCoeff_C,← map_mul,mul_inv_cancel₀
      (leadingCoeff_ne_zero.mpr hp),map_one]
  rw [← aeval_def]
  unfold P j
  rw [map_mul,map_sub,map_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap,
    e,sub_self,zero_mul]

/-- The intersection of the polynomial ring with a simple subfield
generated by a nonconstant polynomial is the corresponding polynomial subring. -/
theorem polynomialPart {v x : k[X]} (tr : Transcendental k v)
    (h : algebraMap k[X] (RatFunc k) x ∈ k⟮algebraMap k[X] (RatFunc k) v⟯) :
    ∃ p : k[X], aeval v p = x := by
  let j : k[X] →+* (RatFunc k) := (algebraMap k[X] (RatFunc k)).comp (aeval v).toRingHom
  have ji : Function.Injective j := (RatFunc.algebraMap_injective k).comp (transcendental_iff_injective.mp tr)
  let ι : (RatFunc k) →+* (RatFunc k) := IsFractionRing.lift ji
  have im (p : k[X]) : ι (algebraMap k[X] (RatFunc k) p) = (algebraMap k[X] (RatFunc k)) (aeval v p) :=
    IsFractionRing.lift_algebraMap ji p
  obtain ⟨a,b,hab⟩ := (mem_adjoin_simple_iff k _).mp h
  let z := algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b
  have e : ι z = (algebraMap k[X] (RatFunc k)) x := by
    unfold z
    rw [map_div₀,im,im,hab,aeval_algebraMap_apply,aeval_algebraMap_apply]
  have e' : (algebraMap k[X] (RatFunc k)) (aeval v z.num) / (algebraMap k[X] (RatFunc k)) (aeval v z.denom) = (algebraMap k[X] (RatFunc k)) x := by
    rw [← im,← im,← map_div₀,RatFunc.num_div_denom,e]
  have ne : (algebraMap k[X] (RatFunc k)) (aeval v z.denom) ≠ 0 := by
    rw [← im]
    exact (map_ne_zero ι).mpr (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have eq : aeval v z.num = x * aeval v z.denom :=
    RatFunc.algebraMap_injective k (by rw [map_mul]; exact (div_eq_iff ne).mp e')
  have hu : IsUnit (aeval v z.denom) :=
    ((RatFunc.isCoprime_num_denom z).symm.map (aeval v).toRingHom).isUnit_of_dvd
      (by change aeval v z.denom ∣ aeval v z.num; rw [eq]; exact dvd_mul_left _ _)
  obtain ⟨c,hc,eqc⟩ := Polynomial.isUnit_iff.mp hu
  exact ⟨z.num * C c⁻¹,by rw [map_mul,aeval_C,eq,← eqc,mul_assoc,
    show algebraMap k k[X] = C from rfl,← map_mul,mul_inv_cancel₀ hc.ne_zero,map_one,mul_one]⟩

variable {B : Type} [CommRing B] [IsDomain B] [Algebra k B] [IsIntegrallyClosed B]

/-- The polynomial part has a generator that lifts to B. We translate it
to vanish at zero, which allows subsequent localization on the split chart. -/
theorem joint (g : B →ₐ[k] RatFunc k) (hg : Function.Injective g)
    (a : B) (P : k[X]) (deg : 0 < P.natDegree)
    (ha : g a = algebraMap k[X] (RatFunc k) P) :
    ∃ (v : B) (w : k[X]), 0 < w.natDegree ∧ w.eval 0 = 0 ∧
      g v = algebraMap k[X] (RatFunc k) w ∧
      Function.Injective (aeval (R := k) v) ∧
      ∀ (x : B) (Q : k[X]), g x = algebraMap k[X] (RatFunc k) Q →
        ∃ r : k[X], aeval v r = x ∧ aeval w r = Q := by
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
  have pos : 0 < (j (ι a)).intDegree := by
    rw [eq,ha,RatFunc.intDegree_polynomial]; exact_mod_cast deg
  obtain ⟨u,hu,hE⟩ := poleGenerator j.fieldRange _ (AlgHom.mem_fieldRange.mpr ⟨_,rfl⟩) pos
  obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp (show u ∈ j.fieldRange from
    hE.symm ▸ mem_adjoin_simple_self k u)
  have belongs (x : B) : g x ∈ k⟮u⟯ := by
    rw [← hE]; exact AlgHom.mem_fieldRange.mpr ⟨_,eq x⟩
  obtain ⟨p,q,r⟩ := (mem_adjoin_simple_iff k _).mp (belongs a)
  have hn : g a ≠ 0 := fun e => by rw [eq,e] at pos; simp at pos
  have hp : p ≠ 0 := fun e => hn (by rw [r,e,map_zero,zero_div])
  have hq : q ≠ 0 := fun e => hn (by rw [r,e,map_zero,div_zero])
  obtain ⟨np,dp⟩ := degreeAtPole u hu p hp
  obtain ⟨nq,dq⟩ := degreeAtPole u hu q hq
  have gt : q.natDegree < p.natDegree := by
    rw [eq,r,RatFunc.intDegree_div np nq,dp,dq,sub_pos] at pos
    exact_mod_cast (lt_of_mul_lt_mul_right pos hu.le)
  have e := ((eq_div_iff nq).mp r).symm
  obtain ⟨b,hb⟩ := liftPole t a p q gt (j.injective (by
    change j (aeval t p) = j (ι a * aeval t q)
    rw [map_mul,← aeval_algHom_apply,← aeval_algHom_apply,ht]
    exact (show aeval u p = j (ι a) * aeval u q by rw [eq]; exact e)))
  obtain ⟨W,hW⟩ := liftPole u P p q gt (by rw [← ha]; exact e)
  let d := W.eval 0
  let v := b - algebraMap k B d
  let w := W - C d
  have hv : g v = algebraMap k[X] (RatFunc k) w := by
    have hu' : g b = u := (eq b).symm.trans ((congrArg j hb).trans ht)
    unfold v w
    rw [map_sub,hu',g.commutes,map_sub,RatFunc.algebraMap_C,hW]
    rfl
  have hw : 0 < w.natDegree := by
    rw [show w = W + C (-d) by simp [w,sub_eq_add_neg],natDegree_add_C]
    rw [← hW,RatFunc.intDegree_polynomial] at hu
    exact_mod_cast hu
  have tr : Transcendental k w := Polynomial.transcendental w hw.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr (by
      intro z; rw [z,natDegree_zero] at hw; omega)))
  have ev (r : k[X]) : g (aeval v r) = algebraMap k[X] (RatFunc k) (aeval w r) := by
    rw [← aeval_algHom_apply,hv,aeval_algebraMap_apply]
  refine ⟨v,w,hw,by simp [w,d],hv,?_,?_⟩
  · intro m n e
    apply transcendental_iff_injective.mp tr
    apply RatFunc.algebraMap_injective k
    rw [← ev,← ev,e]
  intro x Q xq
  have sub : k⟮u⟯ ≤ k⟮algebraMap k[X] (RatFunc k) w⟯ := by
    apply adjoin_simple_le_iff.mpr
    let S := k⟮algebraMap k[X] (RatFunc k) w⟯
    have m := S.add_mem (mem_adjoin_simple_self k _) (S.algebraMap_mem d)
    change algebraMap k[X] (RatFunc k) (W-C d) + RatFunc.C d ∈ S at m
    rw [map_sub,RatFunc.algebraMap_C,sub_add_cancel,hW] at m
    exact m
  obtain ⟨r,hr⟩ := polynomialPart tr (xq ▸ sub (belongs x))
  exact ⟨r,hg (by rw [ev,hr,xq]),hr⟩
end Normal

section Parameters
open R27Classification58 R27Pencil59 R27Sector65 R27Sector66 R27Fibre60
open R27Adjoint69 R27Composed67
variable {f : R}

/-- Neither a rational inverse nor any prescribed pole order is required. -/
def AffineMap (f : R) : Prop :=
  ∃ φ : FibreRing f →ₐ[E f] Polynomial (E f), Function.Injective φ

theorem oneParam (h : AffineMap f) : OneMark f := by
  obtain ⟨φ,inj⟩ := h
  let _ : IsDomain (FibreRing f) := Function.Injective.isDomain φ.toRingHom inj
  by_cases pos : ∃ a, 0 < (φ a).natDegree
  · obtain ⟨a,d⟩ := pos
    let k := E f
    let g := (IsScalarTower.toAlgHom k k[X] (RatFunc k)).comp φ
    have ig : Function.Injective g := (RatFunc.algebraMap_injective k).comp inj
    obtain ⟨v,w,_,_,_,_,hit⟩ := joint g ig a (φ a) d rfl
    refine ⟨v,fun i => ?_⟩
    let z := j f (MvPolynomial.X i)
    obtain ⟨r,hr,_⟩ := hit z (φ z) rfl
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨r,hr⟩
  push Not at pos
  refine ⟨0,fun i => ?_⟩
  let z := j f (MvPolynomial.X i)
  have e : z = algebraMap (E f) (FibreRing f) ((φ z).coeff 0) := inj (by
    rw [φ.commutes]; exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (pos z)))
  change z ∈ Algebra.adjoin (E f) {(0:FibreRing f)}
  rw [e]
  exact (Algebra.adjoin (E f) {(0:FibreRing f)}).algebraMap_mem _

/-- A nonconstant unit in the source together with a dominant Laurent
parametrization. The unit need not have primitive order. -/
def LaurentMap (f : R) : Prop :=
  ∃ φ : generic f →+* LP, Function.Injective φ ∧
    (∀ p : L[X], φ (embed f (pol f p)) = LaurentPolynomial.C (algebraMap L[X] Kt p)) ∧
    ∃ u : generic f, IsUnit u ∧ ∀ c : Kt, φ u ≠ LaurentPolynomial.C c

abbrev lc := LaurentPolynomial.C (R := Kt)
abbrev mon : ℤ → LP := LaurentPolynomial.T

theorem liftConstants (φ : generic f →+* LP) (inj : Function.Injective φ)
    (base : ∀ p : L[X], φ (embed f (pol f p)) = lc (algebraMap L[X] Kt p)) :
    ∃ l : Kt →+* generic f, ∀ c, φ (l c) = lc c := by
  have hit (a : Kt) : lc a ∈ φ.range := by
    let d : denominators f := ⟨pol f a.denom,a.denom,
      mem_nonZeroDivisors_of_ne_zero a.denom_ne_zero,rfl⟩
    obtain ⟨u,hu⟩ := IsLocalization.map_units (generic f) d
    change u.val = embed f (pol f a.denom) at hu
    refine ⟨embed f (pol f a.num) * ↑u⁻¹,?_⟩
    apply (u.isUnit.map φ).mul_right_cancel
    rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hu,base,base,← map_mul]
    exact congrArg lc
      ((div_eq_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp a.num_div_denom)
  let e := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h),φ.rangeRestrict_surjective⟩
  let l := lc.codRestrict φ.range hit
  exact ⟨e.symm.toRingHom.comp l,fun c => congrArg Subtype.val (e.apply_symm_apply (l c))⟩

theorem positiveUnit {B : Type} [CommRing B] (φ : B →+* LP)
    (l : Kt →+* B) (base : ∀ c, φ (l c) = lc c)
    (u : B) (hu : IsUnit u) (nc : ∀ c : Kt, φ u ≠ lc c) :
    ∃ (a : B) (n : ℕ), 0 < n ∧ IsUnit a ∧ φ a = mon n := by
  obtain ⟨b,n,eq⟩ := unitForm _ (hu.map φ)
  have nz : n ≠ 0 := by
    intro e
    apply nc b.val
    simpa [e] using eq
  let a := l b.val⁻¹ * u
  have unit : IsUnit a := ((b.isUnit.inv.map l).mul hu)
  have ha : φ a = mon n := by
    rw [map_mul,base,eq,← mul_assoc,← map_mul,inv_mul_cancel₀ b.ne_zero,map_one,one_mul]
  rcases lt_or_gt_of_ne nz with neg|pos
  · obtain ⟨y,hy⟩ := unit
    refine ⟨↑y⁻¹,(-n).toNat,by omega,y⁻¹.isUnit,?_⟩
    apply ((show IsUnit a from ⟨y,hy⟩).map φ).mul_right_cancel
    rw [← map_mul,← hy,Units.inv_mul,map_one,hy,ha,mon,← LaurentPolynomial.T_add,
      show ((-n).toNat:ℤ)+n = 0 by omega,LaurentPolynomial.T_zero]
  exact ⟨a,n.toNat,by omega,unit,by rwa [Int.toNat_of_nonneg pos.le]⟩

theorem localIso {B : Type} [CommRing B] [Algebra Kt B] (v : B)
    (unit : IsUnit v) (inj : Function.Injective (aeval (R := Kt) v))
    (clear : ∀ x : B, ∃ (m : ℕ) (p : Kt[X]), aeval v p = x * v^m) :
    ∃ e : LP ≃+* B, ∀ c, e (lc c) = algebraMap Kt B c := by
  have ux : IsUnit ((aeval v : Kt[X] →ₐ[Kt] B).toRingHom X) := by
    change IsUnit (aeval v (X : Kt[X])); rwa [aeval_X]
  let g : LP →+* B := IsLocalization.Away.lift X ux
  have agree (p : Kt[X]) : g (toLaurent p) = aeval v p := IsLocalization.Away.lift_eq X ux p
  have power (n : ℕ) : g (mon n) = v^n := by
    rw [mon,← toLaurent_X_pow,agree,map_pow,aeval_X]
  have ig : Function.Injective g := by
    intro x y e
    obtain ⟨n,p,h⟩ := LaurentPolynomial.exists_T_pow (x-y)
    have z : p = 0 := inj (by rw [← agree,h,map_mul,map_sub,e,sub_self,zero_mul,map_zero])
    apply sub_eq_zero.mp
    apply (LaurentPolynomial.isUnit_T (R := Kt) (n:ℤ)).mul_right_cancel
    rw [← h,z,map_zero,zero_mul]
  have sg : Function.Surjective g := by
    intro x
    obtain ⟨n,p,h⟩ := clear x
    refine ⟨toLaurent p * mon (-n),?_⟩
    rw [map_mul,agree,h,← power,mul_assoc,← map_mul,mon,← LaurentPolynomial.T_add,
      add_neg_cancel,LaurentPolynomial.T_zero,map_one,mul_one]
  refine ⟨RingEquiv.ofBijective g ⟨ig,sg⟩,fun c => ?_⟩
  change g (LaurentPolynomial.C c) = _
  rw [← toLaurent_C,agree,aeval_C]

theorem twoParam (h : LaurentMap f) : SplitMarks f := by
  obtain ⟨φ,inj,base,u,unit,nc⟩ := h
  let B := generic f
  let _ : IsDomain B := Function.Injective.isDomain φ inj
  obtain ⟨l,hl⟩ := liftConstants φ inj base
  let _ : Algebra Kt B := l.toAlgebra
  obtain ⟨a,n,hn,ua,ha⟩ := positiveUnit φ l hl u unit nc
  obtain ⟨e,ie,ep,_⟩ := R27Log68.laurentImage
  let g : B →ₐ[Kt] RatFunc Kt :=
    { e.comp φ with
      commutes' := fun c => by
        change e (φ (l c)) = _
        rw [hl,lc,← toLaurent_C,ep,intoRat,RatFunc.algebraMap_C]; rfl }
  have ig : Function.Injective g := ie.comp inj
  have ga : g a = intoRat (X^n) := by
    change e (φ a) = _
    rw [ha,mon,← toLaurent_X_pow,ep]
  obtain ⟨v,w,_,zero,gv,iv,hit⟩ := joint g ig a (X^n) (by rw [natDegree_X_pow]; exact hn) ga
  obtain ⟨r,vr,wr⟩ := hit a (X^n) ga
  have dr : X ∣ r := by
    change r.comp w = X^n at wr
    have z := congrArg (Polynomial.eval 0) wr
    rw [eval_comp,zero,eval_pow,eval_X,zero_pow hn.ne'] at z
    exact X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,z])
  have uv : IsUnit v := by
    obtain ⟨s,hs⟩ := dr
    rw [hs,map_mul,aeval_X] at vr
    exact isUnit_of_dvd_unit ⟨_,vr.symm⟩ ua
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show w.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,zero])
  have clear (x : B) : ∃ (m : ℕ) (p : Kt[X]), aeval v p = x * v^m := by
    obtain ⟨m,P,hP⟩ := LaurentPolynomial.exists_T_pow (φ x)
    have z : g (x*v^m) = intoRat (P*b^m) := by
      rw [map_mul,map_pow,gv,hb,map_mul,mul_pow,← mul_assoc]
      change e (φ x) * intoRat X ^ m * intoRat b ^ m = _
      rw [← map_pow,← ep,toLaurent_X_pow,← map_mul,← hP,ep,map_mul,map_pow]
    obtain ⟨p,hp,_⟩ := hit _ _ z
    exact ⟨m,p,hp⟩
  obtain ⟨E,cE⟩ := localIso v uv iv clear
  refine ⟨E.symm.toRingHom,E.symm.injective,fun p => ?_,E.symm.surjective _,E.symm.surjective _⟩
  apply E.injective
  change E (E.symm _) = E (lc _)
  rw [E.apply_symm_apply,cE]
  apply inj
  exact (base p).trans (hl _).symm
end Parameters

section Reduction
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
open R27Adjoint69

/-- Same plane proof, same order of selection. Input maps can have
nontrivial covering degree, with no exact image description. -/
def Maps (tails : Tails) : Prop :=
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
          AffineMap f ∨ LaurentMap f ∨ R27Composed67.QuadraticModel Kt (R27Sector66.generic f) ∨
            (R27Composed67.Moving A ∧ ∃ D : R27Composed67.SectionOrders A, R27Composed67.PositiveDegree D)) ∧
       (GenericPair A → RigidPole A → Link69 (onMeeting z t m P)))

theorem lower (tails : Tails) (work : Maps tails) : Remainder69 tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,use⟩ := work cap f hf ns ng np nb nm cl gi cmp sm neg low
  refine ⟨m,fun order sec few => ?_⟩
  obtain ⟨one,many⟩ := use order sec few
  refine ⟨fun comp bound => .inr (.inr ?_),many⟩
  rcases one comp bound with h|h|h|h
  · exact .inr (.inl (oneParam h))
  · exact .inr (.inr (.inl (twoParam h)))
  · exact .inr (.inr (.inr h))
  exact .inl h

theorem supply (w : Maps R27Tails67.tails67) : R27Growth68.Inputs R27Tails67.tails67 :=
  R27Adjoint69.reduce R27Tails67.tails67 (lower R27Tails67.tails67 w)

theorem application (w : Maps R27Tails67.tails67) (tv : TVSpec)
    (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Growth68.application (supply w) tv h l
end Reduction
end R27Adjoint69Marks
end
