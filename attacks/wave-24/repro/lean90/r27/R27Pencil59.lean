import R27Area58
import R27Classification58
import R27Model58

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace R27Pencil59

open Polynomial IntermediateField R27Classification58
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 Seat54
open scoped nonZeroDivisors

abbrev K := FractionRing R
abbrev inc := algebraMap R K
abbrev T := RatFunc ℚ
local instance : Algebra ℚ T := RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-! The pole on the normal intermediate curve is selected by the point at
infinity on a rational line in the plane. Use the signed degree there. -/

theorem bigger {x y : T} (hy : y ≠ 0) (h : x.intDegree < y.intDegree) :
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

theorem degreeAtPole (w : T) (hw : 0 < w.intDegree) (p : ℚ[X]) (hp : p ≠ 0) :
    aeval w p ≠ 0 ∧ (aeval w p).intDegree = p.natDegree * w.intDegree := by
  have wn : w ≠ 0 := fun e => by simp [e] at hw
  induction p using Polynomial.recOnHorner with
  | M0 => exact (hp rfl).elim
  | MC p a h0 ha ih =>
    rw [map_add,aeval_C,show algebraMap ℚ T = RatFunc.C from rfl,natDegree_add_C]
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

theorem shiftAtInfinity (w : T) (nc : ∀ c : ℚ, w ≠ RatFunc.C c)
    (hw : w.intDegree ≤ 0) : ∃ c : ℚ, (w - RatFunc.C c).intDegree < 0 := by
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
    have e : w - RatFunc.C a = algebraMap ℚ[X] T p / algebraMap ℚ[X] T w.denom := by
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

theorem poleGenerator (E : IntermediateField ℚ T) (u : T) (hu : u ∈ E)
    (du : 0 < u.intDegree) : ∃ w : T, 0 < w.intDegree ∧ E = ℚ⟮w⟯ := by
  let w := RatFunc.Luroth.generator E
  have e : E = ℚ⟮w⟯ := RatFunc.Luroth.eq_adjoin_generator
  have nc (c : ℚ) : w ≠ RatFunc.C c := by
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
    have mem := ℚ⟮v⟯.add_mem (ℚ⟮v⟯.inv_mem (mem_adjoin_simple_self ℚ v))
      (ℚ⟮v⟯.algebraMap_mem c)
    change (w - RatFunc.C c)⁻¹⁻¹ + RatFunc.C c ∈ ℚ⟮v⟯ at mem
    simpa using mem
  exact adjoin_simple_le_iff.mpr (ℚ⟮w⟯.inv_mem
    (ℚ⟮w⟯.sub_mem (mem_adjoin_simple_self ℚ w) (ℚ⟮w⟯.algebraMap_mem c)))

/-- A pole of the value at the selected pole of the generator makes the
generator integral on the entire plane, by a monic equation there. -/
theorem integralGenerator (z : K) (f : R) (p q : ℚ[X])
    (hd : q.natDegree < p.natDegree)
    (e : aeval z p = inc f * aeval z q) : ∃ v : R, inc v = z := by
  let j := algebraMap ℚ R
  let P := p.map j - C f * q.map j
  have hp : p ≠ 0 := fun h => by simp [h] at hd
  have lc : P.leadingCoeff = j p.leadingCoeff := by
    unfold P
    rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_map_of_injective (algebraMap ℚ R).injective]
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

theorem lineTest {v : R} (nc : ∀ c : ℚ, v ≠ MvPolynomial.C c) :
    ∃ l : R →ₐ[ℚ] ℚ[X], 0 < (l v).natDegree := by
  obtain ⟨x,hx⟩ : ∃ x : Fin 2 → ℚ, MvPolynomial.eval x v ≠ MvPolynomial.eval 0 v := by
    by_contra! h
    exact nc _ (MvPolynomial.funext fun x => by rw [MvPolynomial.eval_C,h x])
  let l : R →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval (fun i => C (x i) * X)
  have test (a : ℚ) (p : R) :
      (l p).eval a = MvPolynomial.eval (fun i => x i * a) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [l]
    | add p q ip iq => rw [map_add,eval_add,ip,iq,map_add]
    | mul_X p i ip => rw [map_mul,eval_mul,ip,map_mul]; simp [l]
  refine ⟨l,Nat.pos_of_ne_zero fun h => hx ?_⟩
  have u := test 1 v
  have w := test 0 v
  rw [eq_C_of_natDegree_eq_zero h,eval_C] at u w
  simpa using u.symm.trans w

theorem nonconstant {v : R} (nc : ∀ c : ℚ, v ≠ MvPolynomial.C c) :
    Transcendental ℚ v := by
  obtain ⟨l,hl⟩ := lineTest nc
  have hn : l v ≠ 0 := fun e => by simp [e] at hl
  have tr := Polynomial.transcendental (l v) hl.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hn))
  apply transcendental_iff_injective.mpr
  intro p q h
  apply transcendental_iff_injective.mp tr
  rw [aeval_algHom_apply,aeval_algHom_apply,h]

theorem inc_injective : Function.Injective inc := IsFractionRing.injective R K

theorem memField {v x : R} (h : x ∈ Algebra.adjoin ℚ {v}) :
    inc x ∈ ℚ⟮inc v⟯ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,rfl⟩ := h
  apply algebra_adjoin_le_adjoin ℚ {inc v}
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p,aeval_algebraMap_apply K v p⟩

/-- No new regular plane functions from a rational function of v. -/
theorem intersection {v x : R} (tr : Transcendental ℚ v)
    (h : inc x ∈ ℚ⟮inc v⟯) : ∃ p : ℚ[X], aeval v p = x := by
  let j : ℚ[X] →+* K := inc.comp (aeval v).toRingHom
  have ji : Function.Injective j := inc_injective.comp (transcendental_iff_injective.mp tr)
  let ι : T →+* K := IsFractionRing.lift ji
  have im (p : ℚ[X]) : ι (algebraMap ℚ[X] T p) = inc (aeval v p) :=
    IsFractionRing.lift_algebraMap ji p
  obtain ⟨a,b,hab⟩ := (mem_adjoin_simple_iff ℚ _).mp h
  let z := algebraMap ℚ[X] T a / algebraMap ℚ[X] T b
  have e : ι z = inc x := by
    unfold z
    rw [map_div₀,im,im,hab,aeval_algebraMap_apply,aeval_algebraMap_apply]
  have e' : inc (aeval v z.num) / inc (aeval v z.denom) = inc x := by
    rw [← im,← im,← map_div₀,RatFunc.num_div_denom,e]
  have ne : inc (aeval v z.denom) ≠ 0 := by
    rw [← im]
    exact (map_ne_zero ι).mpr (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have eq : aeval v z.num = x * aeval v z.denom :=
    inc_injective (by rw [map_mul]; exact (div_eq_iff ne).mp e')
  have hu : IsUnit (aeval v z.denom) :=
    ((RatFunc.isCoprime_num_denom z).symm.map (aeval v).toRingHom).isUnit_of_dvd
      (by change aeval v z.denom ∣ aeval v z.num; rw [eq]; exact dvd_mul_left _ _)
  obtain ⟨hc,hd⟩ := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu
  let c := (aeval v z.denom).coeff 0
  have eqc : aeval v z.denom = algebraMap ℚ R c :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  exact ⟨z.num * C c⁻¹,by rw [map_mul,aeval_C,eq,eqc,mul_assoc,← map_mul,
    mul_inv_cancel₀ (show c ≠ 0 from hc.ne_zero),map_one,mul_one]⟩

/-- The base admits its usual fractions inside the plane function field. -/
theorem restrictBase {f : R} {x : K} (h : IsAlgebraic ℚ⟮inc f⟯ x) :
    IsAlgebraic (Algebra.adjoin ℚ {f}) x := by
  let A := Algebra.adjoin ℚ {f}
  let E := ℚ⟮inc f⟯
  let j : A →+* E := (algebraMap A K).codRestrict E fun a => memField a.property
  let : Algebra A E := j.toAlgebra
  have : IsScalarTower A E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr
    (fun _ _ e => Subtype.ext (inc_injective (congrArg Subtype.val e)))
  have : IsFractionRing A E := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a,b,e⟩ := (mem_adjoin_simple_iff ℚ _).mp z.property
    have m (p : ℚ[X]) : aeval f p ∈ A := by
      unfold A
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p,rfl⟩
    refine ⟨⟨_,m a⟩,⟨_,m b⟩,Subtype.ext ?_⟩
    rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at e
    exact e
  exact (IsFractionRing.isAlgebraic_iff A E K).mpr h

/-- Carry the pole-selected generator through two embeddings of the same
field. No extension of the restriction map to the whole plane field is used. -/
theorem transport {U : Type} [Field U] [Algebra ℚ U] (i : U →ₐ[ℚ] K)
    (j : U →ₐ[ℚ] T) (a : U) (f : R) (ea : i a = inc f)
    (pos : 0 < (j a).intDegree) :
    ∃ v : R, Transcendental ℚ v ∧ ∀ b : U, i b ∈ ℚ⟮inc v⟯ := by
  obtain ⟨w,hw,hE⟩ := poleGenerator j.fieldRange (j a) (AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩) pos
  obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp (show w ∈ j.fieldRange from
    hE.symm ▸ mem_adjoin_simple_self ℚ w)
  have expr (b : U) : ∃ p q : ℚ[X], b = aeval t p / aeval t q := by
    have m : j b ∈ ℚ⟮w⟯ := hE ▸ (AlgHom.mem_fieldRange.mpr ⟨b,rfl⟩ : j b ∈ j.fieldRange)
    obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff ℚ _).mp m
    refine ⟨p,q,j.injective ?_⟩
    change j b = j (aeval t p / aeval t q)
    rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,ht]
    exact e
  obtain ⟨p,q,eq⟩ := expr a
  have ja : j a = aeval w p / aeval w q := by
    rw [eq,map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,ht]
  have jn : j a ≠ 0 := fun e => by simp [e] at pos
  have hp : p ≠ 0 := fun e => jn (by rw [ja,e,map_zero,zero_div])
  have hq : q ≠ 0 := fun e => jn (by rw [ja,e,map_zero,div_zero])
  obtain ⟨np,dp⟩ := degreeAtPole w hw p hp
  obtain ⟨nq,dq⟩ := degreeAtPole w hw q hq
  have gt : q.natDegree < p.natDegree := by
    rw [ja,RatFunc.intDegree_div np nq,dp,dq,sub_pos] at pos
    exact_mod_cast (lt_of_mul_lt_mul_right pos hw.le)
  have nt : aeval t q ≠ 0 := fun e => nq (by rw [← ht,aeval_algHom_apply,e,map_zero])
  have ie := congrArg i ((eq_div_iff nt).mp eq)
  rw [map_mul,ea,← aeval_algHom_apply,← aeval_algHom_apply] at ie
  obtain ⟨v,hv⟩ := integralGenerator (i t) f p q gt ie.symm
  refine ⟨v,nonconstant (fun c ec => ?_),fun b => ?_⟩
  · have et : t = algebraMap ℚ U c := i.injective (by
      change i t = i (algebraMap ℚ U c)
      rw [← hv,ec,i.commutes,IsScalarTower.algebraMap_apply ℚ R K]; rfl)
    rw [← ht,et,j.commutes,show algebraMap ℚ T = RatFunc.C from rfl,RatFunc.intDegree_C] at hw
    exact lt_irrefl _ hw
  obtain ⟨r,s,eb⟩ := expr b
  rw [hv]
  apply (mem_adjoin_simple_iff ℚ _).mpr
  exact ⟨r,s,by rw [eb,map_div₀,aeval_algHom_apply,aeval_algHom_apply]⟩

theorem baseInjective (f : R) (l : R →ₐ[ℚ] ℚ[X]) (hl : 0 < (l f).natDegree) :
    Function.Injective (fun x : Algebra.adjoin ℚ {f} => l x.val) := by
  have hn : l f ≠ 0 := fun h => by simp [h] at hl
  have tr := Polynomial.transcendental (l f) hl.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hn))
  rintro ⟨x,hx⟩ ⟨y,hy⟩ e
  change l x = l y at e
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx hy
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  change l (aeval f p) = l (aeval f q) at e
  rw [← aeval_algHom_apply,← aeval_algHom_apply] at e
  exact Subtype.ext (congrArg (aeval f) (transcendental_iff_injective.mp tr e))

theorem liftFraction {B L : Type} [CommRing B] [IsDomain B] [CharZero B] [Field L]
    [Algebra ℚ L] (g : B →+* L) (hi : Function.Injective g) :
    ∃ i : FractionRing B →ₐ[ℚ] L, ∀ b : B, i (algebraMap B (FractionRing B) b) = g b :=
  ⟨(IsFractionRing.lift (K := FractionRing B) hi).toRatAlgHom,
    fun b => IsFractionRing.lift_algebraMap hi b⟩

/-- Normalization in the plane. A nonzero integral element divides a
nonzero base element, so restriction to one varying line is faithful. -/
theorem normalization (f : R) (nc : ∀ c : ℚ, f ≠ MvPolynomial.C c) :
    ∃ v : R, Transcendental ℚ v ∧
      ∀ x : R, IsIntegral (Algebra.adjoin ℚ {f}) x → ∃ p : ℚ[X], aeval v p = x := by
  obtain ⟨l,hl⟩ := lineTest nc
  let A := Algebra.adjoin ℚ {f}
  let B : Subalgebra A R := integralClosure A R
  let U := FractionRing ↥B
  let g : B →+* K := inc.comp B.val.toRingHom
  let k : B →+* T := (algebraMap ℚ[X] T).comp (l.toRingHom.comp B.val.toRingHom)
  have gi : Function.Injective g := inc_injective.comp Subtype.val_injective
  have ki : Function.Injective k := by
    apply (injective_iff_map_eq_zero (G := ↥B) (H := T) k).mpr
    intro b hb
    by_contra ne
    have nz : b.val ≠ 0 := fun e => ne (Subtype.ext e)
    have int : IsIntegral A b.val := b.property
    obtain ⟨c,hc,d,ed⟩ := int.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero nz)
    have lb : l b.val = 0 := (RatFunc.algebraMap_injective ℚ) (by rw [map_zero]; exact hb)
    apply hc
    apply baseInjective f l hl
    change l (algebraMap A R c) = l 0
    rw [ed,map_mul,lb,zero_mul,map_zero]
  obtain ⟨i,ii⟩ := liftFraction (B := ↥B) (L := K) g gi
  obtain ⟨j,jj⟩ := liftFraction (B := ↥B) (L := T) k ki
  let a : A := ⟨f,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let b := algebraMap A B a
  have dj : 0 < (j (algebraMap B U b)).intDegree := by
    rw [jj]
    change 0 < (algebraMap ℚ[X] T (l f)).intDegree
    rw [RatFunc.intDegree_polynomial]
    exact_mod_cast hl
  obtain ⟨v,tr,all⟩ := transport i j _ f (ii b) dj
  refine ⟨v,tr,fun x hx => intersection tr ?_⟩
  have m := all (algebraMap B U ⟨x,hx⟩)
  rw [ii] at m
  exact m

theorem linearInField {f v : R} (reg : Regular f) {p : ℚ[X]} (e : aeval v p = f) :
    inc v ∈ ℚ⟮inc f⟯ := by
  have d : p.natDegree = 1 := by
    have hi : ¬2 ≤ p.natDegree := fun h => reg.2 v p h e.symm
    have lo : p.natDegree ≠ 0 := by
      intro h
      apply reg.1 (p.coeff 0)
      rw [← e,eq_C_of_natDegree_eq_zero h,aeval_C,coeff_C_zero]
      rfl
    omega
  have hp : p ≠ 0 := fun e => by simp [e] at d
  have hc := leadingCoeff_ne_zero.mpr hp
  apply memField
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨C p.leadingCoeff⁻¹ * (X - C (p.coeff 0)),?_⟩
  change aeval f _ = v
  have he := eq_X_add_C_of_degree_eq_one (show p.degree = 1 by rw [degree_eq_natDegree hp,d];rfl)
  rw [he,map_add,map_mul,aeval_C,aeval_C,aeval_X] at e
  rw [map_mul,map_sub,aeval_C,aeval_C,aeval_X,← e,add_sub_cancel_right,← mul_assoc,← map_mul,
    inv_mul_cancel₀ hc,map_one,one_mul]

/-- Relative algebraic closure in the actual two-variable function field. -/
theorem relativelyClosed {f : R} (reg : Regular f) (z : K) (hz : IsAlgebraic ℚ⟮inc f⟯ z) :
    z ∈ ℚ⟮inc f⟯ := by
  let A := Algebra.adjoin ℚ {f}
  obtain ⟨v,_,normal⟩ := normalization f reg.1
  let a : A := ⟨f,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  obtain ⟨p,ep⟩ := normal f (isIntegral_algebraMap (A := R) (R := A) (x := a))
  have sub : ℚ⟮inc v⟯ ≤ ℚ⟮inc f⟯ := adjoin_simple_le_iff.mpr (linearInField reg ep)
  obtain ⟨d,hd,hi⟩ := (restrictBase hz).exists_integral_multiple
  rw [Algebra.smul_def] at hi
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.tower_top (A := R))
  rw [← hx] at hi
  obtain ⟨q,hq⟩ := normal x (IsIntegral.tower_bot inc_injective hi)
  have mx : inc x ∈ ℚ⟮inc f⟯ := by
    apply sub
    apply memField
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q,hq⟩
  have nd : inc d.val ≠ 0 := fun e =>
    hd (Subtype.ext (inc_injective (e.trans (map_zero inc).symm)))
  have h := ℚ⟮inc f⟯.div_mem mx (memField d.property)
  change inc x = inc d.val * z at hx
  rwa [hx,mul_div_cancel_left₀ _ nd] at h

theorem domainRegular (f : R) (S : Set Plane)
    (ns : ¬SingleParameter S (value (liftRat f))) : Regular f := by
  apply regular
  rintro ⟨p,hp,h⟩
  exact ns ⟨p,hp,fun z _ => h z (Set.mem_univ _)⟩

section Exchange

variable {L : Type} [Field L] [Algebra ℚ L] [IsGalois ℚ L] [CharZero L]

abbrev PlaneL (L : Type) [Field L] := MvPolynomial (Fin 2) L
abbrev extend (L : Type) [Field L] [Algebra ℚ L] : R →+* PlaneL L :=
  MvPolynomial.map (algebraMap ℚ L)
abbrev act (σ : L ≃ₐ[ℚ] L) : PlaneL L →+* PlaneL L :=
  MvPolynomial.map σ.toRingEquiv.toRingHom

omit [CharZero L] in
theorem fixedPolynomial (p : PlaneL L) (h : ∀ σ : L ≃ₐ[ℚ] L, act σ p = p) :
    ∃ u : R, extend L u = p := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨n,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
  apply mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro σ
  have eq := congrArg (fun q : PlaneL L => q.coeff n) (h σ)
  exact (MvPolynomial.coeff_map _ p n).symm.trans eq

/-- Pick the scale from an actual differing coefficient. The trace and
the divided difference descend coefficient by coefficient even over an
infinite Galois splitting field. -/
theorem exchangedProduct {A B : PlaneL L} (ne : A ≠ B)
    (pair : ∀ σ : L ≃ₐ[ℚ] L, (act σ A = A ∧ act σ B = B) ∨ (act σ A = B ∧ act σ B = A))
    (swap : ∃ σ : L ≃ₐ[ℚ] L, act σ A = B) :
    ∃ (q : ℚ) (U V : R), (∀ r : ℚ, (0:ℚ)^2 - 4 * (-q) ≠ r^2) ∧
      extend L (quadratic 0 1 0 (-q) U V) = A * B := by
  obtain ⟨n,hn⟩ : ∃ n, A.coeff n ≠ B.coeff n := by
    by_contra! h
    exact ne (MvPolynomial.ext _ _ h)
  let d := A.coeff n - B.coeff n
  have dn : d ≠ 0 := sub_ne_zero.mpr hn
  have sign (σ : L ≃ₐ[ℚ] L) :
      (σ d = d ∧ act σ A = A ∧ act σ B = B) ∨
      (σ d = -d ∧ act σ A = B ∧ act σ B = A) := by
    have cm (p : PlaneL L) : σ (p.coeff n) = (act σ p).coeff n :=
      (MvPolynomial.coeff_map σ.toRingEquiv.toRingHom p n).symm
    rcases pair σ with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨by unfold d; rw [map_sub,cm,cm,a,b],a,b⟩
    exact Or.inr ⟨by unfold d; rw [map_sub,cm,cm,a,b,neg_sub],a,b⟩
  obtain ⟨q,hq⟩ : ∃ q : ℚ, algebraMap ℚ L q = d^2 := by
    apply mem_bot.mp
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro σ
    rw [map_pow]
    rcases sign σ with h|h <;> simp [h.1]
  have ns (r : ℚ) : (0:ℚ)^2 - 4 * (-q) ≠ r^2 := by
    intro h
    have sq : q = (r/2)^2 := by linarith
    have dsq : d^2 = (algebraMap ℚ L (r/2))^2 := by rw [← hq,sq,map_pow]
    obtain ⟨σ,e⟩ := swap
    have hneg : σ d = -d := ((sign σ).resolve_left
      (fun h => ne (h.2.1.symm.trans e))).1
    have hfix : σ d = d := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp dsq with l|l
      · rw [l,σ.commutes]
      rw [l,map_neg,σ.commutes]
    exact dn (neg_eq_self.mp (hneg.symm.trans hfix))
  obtain ⟨u,hu⟩ := fixedPolynomial (A+B) (fun σ => by
    rw [map_add]
    rcases pair σ with h|h <;> rw [h.1,h.2]
    ring)
  obtain ⟨v,hv⟩ := fixedPolynomial (MvPolynomial.C d⁻¹ * (A-B)) (fun σ => by
    rw [map_mul,map_sub]
    have ec : act σ (MvPolynomial.C d⁻¹) = MvPolynomial.C (σ d)⁻¹ := by
      unfold act
      rw [MvPolynomial.map_C]
      exact congrArg MvPolynomial.C (map_inv₀ σ d)
    rw [ec]
    rcases sign σ with ⟨h,a,b⟩|⟨h,a,b⟩
    · rw [h,a,b]
    rw [h,a,b,inv_neg,map_neg]
    ring)
  let half : R := MvPolynomial.C (1/2 : ℚ)
  refine ⟨q,half*u,half*v,ns,?_⟩
  have hqv : extend L (MvPolynomial.C q) * (extend L v)^2 = (A-B)^2 := by
    rw [hv,show extend L (MvPolynomial.C q) = MvPolynomial.C (d^2) by
      unfold extend; rw [MvPolynomial.map_C,hq],mul_pow,← mul_assoc,← map_pow,← map_mul,
      ← mul_pow,mul_inv_cancel₀ dn,one_pow,map_one,one_mul]
  have hh : 2 * extend L half = 1 := by
    have e : 2 * half = 1 := by
      unfold half
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 2) (R := ℚ)) 2,← map_mul]
      norm_num
    simpa using congrArg (extend L) e
  simp only [quadratic,map_zero,map_one,map_neg,map_add,map_mul,map_pow,zero_mul,add_zero,
    zero_add,one_mul,hu]
  linear_combination
    -(extend L half)^2 * hqv + (2 * extend L half + 1)*A*B * hh

theorem exchangeDescent {f : R} {β c : ℚ} {A B : PlaneL L} {m : ℕ}
    (eq : extend L f = extend L (MvPolynomial.C β) + extend L (MvPolynomial.C c) * (A * B)^m)
    (ne : A ≠ B)
    (pair : ∀ σ : L ≃ₐ[ℚ] L, (act σ A = A ∧ act σ B = B) ∨ (act σ A = B ∧ act σ B = A))
    (swap : ∃ σ : L ≃ₐ[ℚ] L, act σ A = B) :
    ∃ (q : ℚ) (U V : R), (∀ r : ℚ, (0:ℚ)^2 - 4 * (-q) ≠ r^2) ∧
      f = MvPolynomial.C β + MvPolynomial.C c * (quadratic 0 1 0 (-q) U V)^m := by
  obtain ⟨q,U,V,ns,h⟩ := exchangedProduct ne pair swap
  refine ⟨q,U,V,ns,MvPolynomial.map_injective (algebraMap ℚ L)
    (algebraMap ℚ L).injective ?_⟩
  change extend L f = extend L _
  rw [map_add,map_mul,map_pow,h,eq]

theorem exchangeSieve {f : R} {β c : ℚ} (hc : c ≠ 0) {A B : PlaneL L}
    (eq : extend L f = extend L (MvPolynomial.C β) + extend L (MvPolynomial.C c) * (A * B))
    (ne : A ≠ B)
    (pair : ∀ σ : L ≃ₐ[ℚ] L, (act σ A = A ∧ act σ B = B) ∨ (act σ A = B ∧ act σ B = A))
    (swap : ∃ σ : L ≃ₐ[ℚ] L, act σ A = B) :
    ParityLevels f ∧ LandauFew f ∧ ∀ s t : ℝ, ¬ArcPair s t (liftRat f) := by
  obtain ⟨q,U,V,ns,h⟩ := exchangeDescent (m := 1) (f := f) (β := β) (c := c)
    (by simpa using eq) ne pair swap
  have e : f = quadratic β c 0 (-q) U V := by simpa [quadratic] using h
  obtain ⟨d,P,Q,hs,hn,hd⟩ := sameNorm β c 0 (-q) U V ns
  rw [e,hd]
  exact R27Sieve57.conjugate hs hn β hc P Q

end Exchange

section LineDescent

variable {E L : Type} [Field E] [Field L]

/-- A scalar extension cannot create a new constant residue. Project the
whole divisibility identity linearly, including its quotient. -/
theorem projectResidue [Algebra E L] (v w : PlaneL E) (a : E) (c : L)
    (h : MvPolynomial.map (algebraMap E L) (v - MvPolynomial.C a) ∣
      MvPolynomial.map (algebraMap E L) w - MvPolynomial.C c) :
    ∃ b : E, v - MvPolynomial.C a ∣ w - MvPolynomial.C b := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap E L)
    (LinearMap.ker_eq_bot.mpr (algebraMap E L).injective)
  have re (x : E) : r (algebraMap E L x) = x := LinearMap.congr_fun hr x
  obtain ⟨u,e⟩ := h
  let p : PlaneL E := ∑ n ∈ u.support, MvPolynomial.monomial n (r (u.coeff n))
  have pc (n : Fin 2 →₀ ℕ) : p.coeff n = r (u.coeff n) := by
    unfold p
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
    split
    · rfl
    next hn => rw [not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hn),map_zero]
  refine ⟨r c,p,MvPolynomial.ext _ _ fun n => ?_⟩
  have he := congrArg (fun q : PlaneL L => r (q.coeff n)) e
  have scale (b : E) (x : L) : r (algebraMap E L b * x) = b * r x := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  simp only [MvPolynomial.coeff_sub,MvPolynomial.coeff_map,MvPolynomial.coeff_C,
    MvPolynomial.coeff_mul,map_sum,scale] at he
  simp only [map_sub,re,apply_ite r,map_zero] at he
  simp only [MvPolynomial.coeff_sub,MvPolynomial.coeff_C,MvPolynomial.coeff_mul,pc]
  exact he

theorem splitDivisor [IsAlgClosed L] {D : PlaneL L} (hd : Prime D) (W : PlaneL L)
    (P : L[X]) (hp : P ≠ 0) (h : D ∣ eval₂ MvPolynomial.C W P) :
    ∃ c : L, D ∣ W - MvPolynomial.C c := by
  have lc := leadingCoeff_ne_zero.mpr hp
  rw [(IsAlgClosed.splits P).eq_prod_roots,eval₂_mul,eval₂_C] at h
  have hn : ¬D ∣ MvPolynomial.C P.leadingCoeff := fun dv =>
    hd.not_isUnit (isUnit_of_dvd_unit dv ((isUnit_iff_ne_zero.mpr lc).map MvPolynomial.C))
  have hm := (hd.dvd_or_dvd h).resolve_left hn
  clear h
  generalize P.roots = s at hm
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,eval₂_one] at hm
    exact (hd.not_isUnit (isUnit_of_dvd_one hm)).elim
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C] at hm
    exact (hd.dvd_or_dvd hm).elim (fun dv => ⟨a,dv⟩) ih

theorem rebase {J : Type} [CommRing J] {S U : Type} [CommRing S] [CommRing U]
    (g : S →+* U) (k : J →+* S) (x : S) (p : J[X]) :
    g (eval₂ k x p) = eval₂ (g.comp k) (g x) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq => rw [eval₂_add,map_add,ip,iq,eval₂_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
      map_mul,map_pow,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]; rfl

theorem pairModulo {S : Type} [CommRing S] (v w : R) (P : Polynomial (Polynomial ℚ))
    (π : R →+* S) (j : L →+* S) (k : ℚ[X] →+* L)
    (comm : ∀ b : ℚ[X], π (atBase v b) = j (k b)) :
    π (atPair v w P) = eval₂ j (π w) (P.map k) := by
  induction P using Polynomial.induction_on' with
  | add p q ip iq => rw [map_add,map_add,ip,iq,Polynomial.map_add,eval₂_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,pairX,pairC,map_mul,map_pow,comm,
      Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]

/-- Geometric integrality is needed just at the selected root of h.
The coefficient field on the fibre is E = Q[T]/h. -/
theorem residue {v w : R} {h : ℚ[X]} (hh : Irreducible h) {P : Polynomial (Polynomial ℚ)}
    (hd : atBase v h ∣ atPair v w P) (hp : ¬ C h ∣ P)
    (geom : ∀ (F : Type) [Field F] [IsAlgClosed F] (i : ℚ →+* F) (a : F),
      eval₂ i a h = 0 → Prime (MvPolynomial.map i v - MvPolynomial.C a)) :
    ∃ b : ℚ[X], atBase v h ∣ w - atBase v b := by
  have : Fact (Irreducible h) := ⟨hh⟩
  let E := AdjoinRoot h
  let L := AlgebraicClosure E
  let k : ℚ[X] →+* L := (algebraMap E L).comp (AdjoinRoot.mk h)
  let i : ℚ →+* L := k.comp C
  let a := k X
  let α := AdjoinRoot.root h
  let D : PlaneL L := MvPolynomial.map i v - MvPolynomial.C a
  have ke (p : ℚ[X]) : k p = eval₂ i a p := by
    induction p using Polynomial.induction_on' with
    | add p q ip iq => rw [map_add,ip,iq,eval₂_add]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]; rfl
  have kh : k h = 0 := by
    unfold k
    rw [RingHom.comp_apply,AdjoinRoot.mk_self,map_zero]
  have pr : Prime D := geom L i a ((ke h).symm.trans kh)
  have pn : P.map k ≠ 0 := by
    intro e
    apply hp
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro n
    have en := congrArg (fun q : L[X] => q.coeff n) e
    simp only [coeff_map,coeff_zero] at en
    apply AdjoinRoot.mk_eq_zero.mp
    exact (algebraMap E L).injective (by rw [map_zero]; exact en)
  let I := Ideal.span ({D} : Set (PlaneL L))
  let π := Ideal.Quotient.mk I
  let g := π.comp (MvPolynomial.map i)
  let j := π.comp (MvPolynomial.C (σ := Fin 2))
  have dv (x : PlaneL L) : D ∣ x ↔ π x = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have gv : g v = j a := sub_eq_zero.mp (by
    change π (MvPolynomial.map i v) - π (MvPolynomial.C a) = 0
    rw [← map_sub]; exact (dv D).mp dvd_rfl)
  have comm (b : ℚ[X]) : g (atBase v b) = j (k b) := by
    change g (eval₂ MvPolynomial.C v b) = _
    rw [rebase,ke,rebase,gv]
    have ec : g.comp (MvPolynomial.C (σ := Fin 2)) = j.comp i := by
      ext c
      change π (MvPolynomial.map i (MvPolynomial.C c)) = π (MvPolynomial.C (i c))
      rw [MvPolynomial.map_C]
    rw [ec]
  have dW : D ∣ eval₂ MvPolynomial.C (MvPolynomial.map i w) (P.map k) := by
    have u := map_dvd g hd
    rw [comm,kh,map_zero,zero_dvd_iff,pairModulo v w P g j k comm] at u
    apply (dv _).mpr
    rw [rebase]
    exact u
  obtain ⟨c,hc⟩ := splitDivisor pr _ _ pn dW
  let m := MvPolynomial.map (σ := Fin 2) (AdjoinRoot.of h)
  have rel (x : R) : MvPolynomial.map (algebraMap E L) (m x) = MvPolynomial.map i x := by
    unfold m
    rw [MvPolynomial.map_map]
    rfl
  obtain ⟨b,hb⟩ := projectResidue (L := L) (m v) (m w) α c (by
    rw [map_sub,rel,rel,MvPolynomial.map_C]; exact hc)
  obtain ⟨t,et⟩ := AdjoinRoot.mk_surjective b
  let J := Ideal.span ({atBase v h} : Set R)
  let ρ := Ideal.Quotient.mk J
  let η := ρ.comp (MvPolynomial.C (σ := Fin 2))
  have rho (p : ℚ[X]) : ρ (atBase v p) = eval₂ η (ρ v) p :=
    rebase ρ MvPolynomial.C v p
  have root : eval₂ η (ρ v) h = 0 := by
    rw [← rho]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  let θ := AdjoinRoot.lift η (ρ v) root
  let φ := MvPolynomial.eval₂Hom θ (fun i : Fin 2 => ρ (MvPolynomial.X i))
  have inv (p : R) : φ (m p) = ρ p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      unfold φ m θ
      rw [MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,AdjoinRoot.lift_of]
      rfl
    | add p q ip iq => rw [map_add,map_add,ip,iq,map_add]
    | mul_X p n ip =>
      rw [map_mul,map_mul,ip,map_mul]
      unfold m φ
      rw [MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
  have hφ := map_dvd φ hb
  rw [map_sub,map_sub,inv,inv,← et] at hφ
  have φb : φ (MvPolynomial.C (AdjoinRoot.mk h t)) = ρ (atBase v t) := by
    unfold φ θ
    rw [MvPolynomial.eval₂Hom_C,AdjoinRoot.lift_mk,rho]
  have φα : φ (MvPolynomial.C α) = ρ v := by
    unfold φ θ α
    rw [MvPolynomial.eval₂Hom_C,AdjoinRoot.lift_root]
  rw [φb,φα,sub_self,zero_dvd_iff,← map_sub] at hφ
  exact ⟨t,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hφ)⟩

theorem geometricLine {v u : R} (nc : ∀ c : ℚ, v ≠ MvPolynomial.C c)
    {d : ℚ[X]} (dn : d ≠ 0) (gen : Generates v u d)
    (geom : ∀ (F : Type) [Field F] [IsAlgClosed F] (i : ℚ →+* F) (a : F),
      eval₂ i a d = 0 → Prime (MvPolynomial.map i v - MvPolynomial.C a)) :
    Line v u := by
  have inj : Function.Injective (atBase v) := transcendental_iff_injective.mp (nonconstant nc)
  refine ⟨d,dn,gen,fun h hh hd => ⟨fun e => hh.ne_zero
    (inj (e.trans (map_zero _).symm)),?_,fun w P rel nz => residue hh rel nz ?_⟩⟩
  · intro hu
    obtain ⟨a,ha,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    exact hh.not_isUnit (inj (he.trans (baseC v a).symm) ▸ (isUnit_C.mpr ha) : IsUnit h)
  intro F _ _ i a ha
  apply geom
  obtain ⟨p,rfl⟩ := hd
  rw [eval₂_mul,ha,zero_mul]

/-- A generic affine-line embedding over the specified parameter. -/
def IntoLine (V : PlaneL L) : Prop :=
  ∃ φ : PlaneL L →+* Polynomial (RatFunc L), Function.Injective φ ∧
    ∀ p : L[X], φ (eval₂ MvPolynomial.C V p) = C (algebraMap L[X] (RatFunc L) p)

theorem fibrePrime {V : PlaneL L} (line : IntoLine V) (a : L) :
    Prime (V - MvPolynomial.C a) := by
  obtain ⟨φ,inj,im⟩ := line
  let j := algebraMap L[X] (RatFunc L)
  let k : L[X] →+* PlaneL L := eval₂RingHom MvPolynomial.C V
  have eq (p : L[X]) : φ (k p) = C (j p) := im p
  have ki : Function.Injective k := by
    intro p q h
    apply RatFunc.algebraMap_injective L
    apply C_injective
    exact (eq p).symm.trans ((congrArg φ h).trans (eq q))
  have constant (x : PlaneL L) (hx : IsUnit (φ x)) : ∃ p : L[X], k p = x := by
    obtain ⟨w,_,hw⟩ := Polynomial.isUnit_iff.mp hx
    have we : k w.num = x * k w.denom := by
      apply inj
      rw [map_mul,eq,eq,← hw,← map_mul]
      exact congrArg C ((div_eq_iff (RatFunc.algebraMap_ne_zero w.denom_ne_zero)).mp
        (RatFunc.num_div_denom w))
    have u : IsUnit (k w.denom) := ((w.isCoprime_num_denom.symm.map k).isUnit_of_dvd
      (by rw [we]; exact dvd_mul_left _ _))
    obtain ⟨c,hc,ec⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u
    have kc (b : L) : k (C b) = MvPolynomial.C b := eval₂_C _ _
    refine ⟨w.num * C c⁻¹,?_⟩
    rw [map_mul,we,ec,kc,mul_assoc,← map_mul,mul_inv_cancel₀ hc.ne_zero,map_one,mul_one]
  have e : k (X - C a) = V - MvPolynomial.C a := by
    rw [map_sub]
    exact congrArg₂ (· - ·) (eval₂_X _ _) (eval₂_C _ _)
  have ir := irreducible_X_sub_C a
  rw [← e]
  apply Irreducible.prime
  refine ⟨fun h => ?_,fun x y he => ?_⟩
  · obtain ⟨c,hc,hk⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    have ec : X - C a = C c := ki (hk.trans (show k (C c) = MvPolynomial.C c from
      eval₂_C _ _).symm)
    exact ir.not_isUnit (ec.symm ▸ isUnit_C.mpr hc)
  have hu : IsUnit (φ x * φ y) := by
    rw [← map_mul,← he,eq]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero ir.ne_zero))
  obtain ⟨p,hp⟩ := constant x (isUnit_of_dvd_unit (dvd_mul_right _ _) hu)
  obtain ⟨q,hq⟩ := constant y (isUnit_of_dvd_unit (dvd_mul_left _ _) hu)
  have he' : X - C a = p * q := ki (by rw [map_mul,hp,hq,he])
  rw [← hp,← hq]
  exact (ir.isUnit_or_isUnit he').imp (fun h => h.map k) (fun h => h.map k)

abbrev rationalInc := algebraMap ℚ[X] T

theorem clearGeneric (P : Polynomial T) :
    ∃ (d : ℚ[X]) (Q : Split55.Bi), d ≠ 0 ∧ Q.map rationalInc = C (rationalInc d) * P := by
  induction P using Polynomial.induction_on' with
  | add p q ip iq =>
    obtain ⟨d,A,hd,ha⟩ := ip
    obtain ⟨e,B,he,hb⟩ := iq
    refine ⟨d*e,C e * A + C d * B,mul_ne_zero hd he,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,ha,hb,
      map_mul,map_mul]
    ring
  | monomial n a =>
    refine ⟨a.denom,C a.num * X^n,a.denom_ne_zero,?_⟩
    have e : rationalInc a.num = rationalInc a.denom * a :=
      ((div_eq_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp
        (RatFunc.num_div_denom a)).trans (mul_comm _ _)
    rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,← C_mul_X_pow_eq_monomial,
      e,map_mul,mul_assoc]

/-- Ground coordinates on the generic line, without integral assumptions. -/
def Coordinate (v u : R) : Prop :=
  ∃ φ : R →+* Polynomial T, Function.Injective φ ∧
    (∀ p : ℚ[X], φ (atBase v p) = C (rationalInc p)) ∧ φ u = X

theorem generate {v u : R} (coord : Coordinate v u) :
    (∀ c : ℚ, v ≠ MvPolynomial.C c) ∧ ∃ d : ℚ[X], d ≠ 0 ∧ Generates v u d := by
  obtain ⟨φ,inj,hv,hu⟩ := coord
  have pair (P : Split55.Bi) : φ (atPair v u P) = P.map rationalInc := by
    induction P using Polynomial.induction_on' with
    | add p q ip iq => rw [map_add,map_add,ip,iq,Polynomial.map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,pairC,pairX,map_mul,hv,map_pow,hu,
        Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
  constructor
  · intro c h
    have e : (X : ℚ[X]) = C c := RatFunc.algebraMap_injective ℚ
      (C_injective (by change C (rationalInc X) = C (rationalInc (C c))
                       rw [← hv,← hv,baseX,baseC,h]))
    have := congrArg natDegree e
    simp at this
  have single (i : Fin 2) : ∃ (d : ℚ[X]) (P : Split55.Bi), d ≠ 0 ∧
      atPair v u P = atBase v d * MvPolynomial.X i := by
    obtain ⟨d,Q,h,e⟩ := clearGeneric (φ (MvPolynomial.X i))
    exact ⟨d,Q,h,inj (by rw [pair,e,map_mul,hv])⟩
  obtain ⟨d,P,hd,hp⟩ := single 0
  obtain ⟨e,Q,he,hq⟩ := single 1
  refine ⟨d*e,mul_ne_zero hd he,fun i => ?_⟩
  fin_cases i
  · exact ⟨C e * P,by rw [map_mul,pairC,hp,map_mul,mul_left_comm,← mul_assoc]; rfl⟩
  exact ⟨C d * Q,by rw [map_mul,pairC,hq,map_mul,mul_assoc]; rfl⟩

def GeometricEmbedding (v : R) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (i : ℚ →+* F), IntoLine (MvPolynomial.map i v)

theorem ofGeneric {v u : R} (coord : Coordinate v u) (geom : GeometricEmbedding v) :
    Line v u := by
  obtain ⟨nc,d,hd,gen⟩ := generate coord
  exact geometricLine nc hd gen fun F _ _ i a _ => fibrePrime (geom F i) a

end LineDescent

/-- Rigidity after clearing the same denominator in both coordinates. -/
theorem rigid {S : Type} [CommRing S] [IsDomain S] {v u : R} {d : ℚ[X]}
    (gen : Generates v u d) (g k : R →+* S)
    (c : ∀ a : ℚ, g (MvPolynomial.C a) = k (MvPolynomial.C a))
    (ev : g v = k v) (eu : g u = k u) (ne : k (atBase v d) ≠ 0) : g = k := by
  have b : g.comp (atBase v) = k.comp (atBase v) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,baseC,c]
    simp only [RingHom.comp_apply,baseX,ev]
  have t : g.comp (atPair v u) = k.comp (atPair v u) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply,pairC]
      exact DFunLike.congr_fun b p
    simp only [RingHom.comp_apply,pairX,eu]
  apply MvPolynomial.ringHom_ext c
  intro n
  obtain ⟨P,hP⟩ := gen n
  have h : g (atPair v u P) = k (atPair v u P) := DFunLike.congr_fun t P
  rw [hP,map_mul,map_mul,show g (atBase v d) = k (atBase v d) from DFunLike.congr_fun b d] at h
  exact mul_left_cancel₀ ne h

/-- Base change of the generic-line chart. The inverse is only used with
values in the plane fraction field. -/
theorem baseChange {v u : R} (coord : Coordinate v u) : GeometricEmbedding v := by
  obtain ⟨nc,d,hd,gen⟩ := generate coord
  obtain ⟨φ,_,hv,hu⟩ := coord
  intro F _ _ i
  let j := algebraMap F[X] (RatFunc F)
  let r := j.comp (mapRingHom i)
  have ri : Function.Injective r := (RatFunc.algebraMap_injective F).comp
    (Polynomial.map_injective i i.injective)
  let l : T →+* RatFunc F := IsFractionRing.lift ri
  have lq (p : ℚ[X]) : l (rationalInc p) = j (p.map i) :=
    IsFractionRing.lift_algebraMap ri p
  let m : R →+* PlaneL F := MvPolynomial.map i
  let e := mapRingHom l
  let a : F →+* Polynomial (RatFunc F) := C.comp (j.comp C)
  let ψ := MvPolynomial.eval₂Hom a (fun n : Fin 2 => e (φ (MvPolynomial.X n)))
  have ψc (x : F) : ψ (MvPolynomial.C x) = C (j (C x)) := MvPolynomial.eval₂Hom_C _ _ _
  have comm : ψ.comp m = e.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ψ (MvPolynomial.map i (MvPolynomial.C x)) = (φ (MvPolynomial.C x)).map l
      rw [MvPolynomial.map_C,ψc,← baseC v,hv,map_C,lq,map_C]
    intro n
    change ψ (MvPolynomial.map i (MvPolynomial.X n)) = _
    rw [MvPolynomial.map_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have ψv : ψ (m v) = C (j X) := by
    change (ψ.comp m) v = _
    rw [comm]
    change (φ v).map l = _
    rw [← baseX v,hv,map_C,lq,map_X]
  have ψu : ψ (m u) = X := by
    change (ψ.comp m) u = _
    rw [comm]
    change (φ u).map l = _
    rw [hu,map_X]
  let b : F[X] →+* PlaneL F := eval₂RingHom MvPolynomial.C (m v)
  have ψb : ψ.comp b = C.comp j := by
    apply Polynomial.ringHom_ext
    · intro x
      change ψ (eval₂ MvPolynomial.C (m v) (C x)) = C (j (C x))
      rw [eval₂_C,ψc]
    change ψ (eval₂ MvPolynomial.C (m v) X) = C (j X)
    rw [eval₂_X,ψv]
  refine ⟨ψ,?_,fun p => DFunLike.congr_fun ψb p⟩
  let J := FractionRing (PlaneL F)
  let ι := algebraMap (PlaneL F) J
  have ii : Function.Injective ι := IsFractionRing.injective _ _
  have bi : Function.Injective b := by
    have hi : Function.Injective (ψ.comp b) := by
      rw [ψb]
      exact C_injective.comp (RatFunc.algebraMap_injective F)
    exact fun _ _ h => hi (congrArg ψ h)
  let γ : RatFunc F →+* J := IsFractionRing.lift (g := ι.comp b) (ii.comp bi)
  let θ : Polynomial (RatFunc F) →+* J := eval₂RingHom γ (ι (m u))
  have θc (p : F[X]) : θ (C (j p)) = ι (b p) := by
    change eval₂ γ (ι (m u)) (C (j p)) = _
    rw [eval₂_C]
    exact IsFractionRing.lift_algebraMap (g := ι.comp b) (ii.comp bi) p
  have fix (x : F) : θ (ψ (MvPolynomial.C x)) = ι (MvPolynomial.C x) := by
    rw [ψc,θc]
    exact congrArg ι (eval₂_C _ _)
  have eq : (θ.comp ψ).comp m = ι.comp m := by
    apply rigid gen
    · intro x
      simp only [m,RingHom.comp_apply,MvPolynomial.map_C,fix]
    · simp only [RingHom.comp_apply,ψv,θc]
      exact congrArg ι (eval₂_X _ _)
    · simp only [RingHom.comp_apply,ψu]
      exact eval₂_X _ _
    have ai : Function.Injective (atBase v) := transcendental_iff_injective.mp (nonconstant nc)
    intro h
    apply hd
    apply ii.comp ((MvPolynomial.map_injective (σ := Fin 2) i i.injective).comp ai)
    simpa only [Function.comp_apply,map_zero,RingHom.comp_apply,m] using h
  have back : θ.comp ψ = ι := by
    apply MvPolynomial.ringHom_ext fix
    intro n
    have h := DFunLike.congr_fun eq (MvPolynomial.X n)
    simp only [RingHom.comp_apply,m,MvPolynomial.map_X] at h
    exact h
  have hi : Function.Injective (θ.comp ψ) := back.symm ▸ ii
  exact fun _ _ h => hi (congrArg θ h)

theorem lineOfCoordinate {v u : R} (coord : Coordinate v u) : Line v u :=
  ofGeneric coord (baseChange coord)

/-- A rational line coordinate need only belong to the localization.
Clear its denominator and change the generic parameter by one scalar. -/
theorem clearCoordinate {v : R} (φ : R →+* Polynomial T) (inj : Function.Injective φ)
    (hv : ∀ p : ℚ[X], φ (atBase v p) = C (rationalInc p))
    (gen : ∃ (d : ℚ[X]) (u : R), d ≠ 0 ∧ φ u = C (rationalInc d) * X) :
    ∃ u : R, Coordinate v u := by
  obtain ⟨d,u,hd,hu⟩ := gen
  have ne : rationalInc d ≠ 0 := RatFunc.algebraMap_ne_zero hd
  let ρ := eval₂RingHom (C : T →+* Polynomial T) (C (rationalInc d)⁻¹ * X)
  have hi : Function.Injective ρ := by
    let σ := eval₂RingHom (C : T →+* Polynomial T) (C (rationalInc d) * X)
    have e : σ.comp ρ = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [σ,ρ]
      simp only [σ,ρ,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X,eval₂_mul,eval₂_C,
        RingHom.id_apply,← mul_assoc,← map_mul,inv_mul_cancel₀ ne,map_one,one_mul]
    exact fun x y h => by
      have h' : σ.comp ρ x = σ.comp ρ y := congrArg σ h
      rwa [e] at h'
  refine ⟨u,ρ.comp φ,hi.comp inj,fun p => ?_,?_⟩
  · rw [RingHom.comp_apply,hv]
    exact eval₂_C _ _
  rw [RingHom.comp_apply,hu,map_mul]
  simp only [ρ,coe_eval₂RingHom,eval₂_X,eval₂_C,← mul_assoc,← map_mul,
    mul_inv_cancel₀ ne,map_one,one_mul]

section Growth

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Filter
open Polynomial.Bivariate
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

theorem transverse {f : R} (reg : Regular f) {z : K} (hz : z ∉ ℚ⟮inc f⟯) :
    AlgebraicIndependent ℚ ![inc f,z] := by
  let E := ℚ⟮inc f⟯
  let a : E := ⟨inc f,mem_adjoin_simple_self _ _⟩
  have nz : Transcendental E z := fun h => hz (relativelyClosed reg z h)
  have ia : Function.Injective (aeval (R := ℚ) a) := by
    intro p q h
    apply transcendental_iff_injective.mp (nonconstant reg.1)
    apply inc_injective
    have he : aeval (inc f) p = aeval (inc f) q := by
      change aeval (E.val a) p = aeval (E.val a) q
      rw [aeval_algHom_apply,aeval_algHom_apply,h]
    rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at he
    exact he
  let l := MvPolynomial.aeval (R := ℚ) ![inc f,z]
  let k := aeval (R := ℚ) a
  let u := aeval (R := E) z
  let j : Split55.Bi →+* K := l.toRingHom.comp (equivMvPolynomial ℚ).toRingEquiv.toRingHom
  have e : j = u.toRingHom.comp (mapRingHom k.toRingHom) := by
    apply Polynomial.ringHom_ext
    · apply funext_iff.mp
      change (fun p => (j.comp C) p) = (fun p => ((u.toRingHom.comp
        (mapRingHom k.toRingHom)).comp C) p)
      suffices j.comp C = (u.toRingHom.comp (mapRingHom k.toRingHom)).comp C by rw [this]
      apply Polynomial.ringHom_ext
      · intro c
        simp [j,l,k,u,IsScalarTower.algebraMap_apply ℚ E K]
      simp [j,l,k,u,a]
    simp [j,l,k,u]
  have ij : Function.Injective j := by
    rw [e]
    exact (transcendental_iff_injective.mp nz).comp (Polynomial.map_injective _ ia)
  intro p q he
  obtain ⟨p,rfl⟩ := (equivMvPolynomial ℚ).surjective p
  obtain ⟨q,rfl⟩ := (equivMvPolynomial ℚ).surjective q
  exact congrArg (equivMvPolynomial ℚ) (ij (a₁ := p) (a₂ := q) he)

variable {X₀ : Scheme.{0}} {π : X₀ ⟶ sp ℚ} {L₀ : X₀.Modules} {f : R} {r : ℕ}
    (A : Seat58.Adjoint π L₀ f r)

def IndependentRatios : Prop :=
  ∃ (m : ℕ) (Q : R) (P : Fin 2 → R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ A.W m ∧
    (∀ i, P i ∈ A.W m) ∧ AlgebraicIndependent ℚ (fun i => inc (P i) / inc Q)

local instance : Module ℚ K := Algebra.toModule

theorem ratiosBig (test : IndependentRatios A) : Big π L₀ := by
  obtain ⟨m,Q,P,hm,hn,hq,hp,hi⟩ := test
  have ne := (map_ne_zero_iff inc inc_injective).mpr hn
  let z := fun i => inc (P i) / inc Q
  let l := (IsScalarTower.toAlgHom ℚ R K).toLinearMap
  refine ⟨2,by simpa using A.dim,(m*2)^2,frequently_atTop.mpr ?_⟩
  intro n
  let V := (A.W (m*(2*n))).map l
  have block (p : R) (h : p ∈ Seat58.Box n) :
      (inc Q)^(2*n) * MvPolynomial.aeval z p ∈ V := by
    have hu := (MvPolynomial.mem_restrictDegree _ p n).mp h
    rw [MvPolynomial.as_sum p,map_sum,Finset.mul_sum]
    apply Submodule.sum_mem
    intro d hd
    let k := 2*n - (d 0+d 1)
    have ek : d 0 + d 1 + k = 2*n := by
      dsimp [k]
      have := hu d hd 0
      have := hu d hd 1
      omega
    have hr := A.multiply (A.multiply (A.raise (hp 0) (d 0)) (A.raise (hp 1) (d 1)))
      (A.raise hq k)
    rw [← mul_add,← mul_add,ek] at hr
    apply Submodule.mem_map.mpr
    refine ⟨_,(A.W _).smul_mem (p.coeff d) hr,?_⟩
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    simp only [l,AlgHom.toLinearMap_apply,IsScalarTower.toAlgHom_apply,Algebra.smul_def,
      map_mul,map_pow,← IsScalarTower.algebraMap_apply ℚ R K]
    unfold z
    rw [← ek,pow_add,pow_add,div_pow,div_pow]
    unfold inc at *
    field_simp
  let F := ((LinearMap.mulLeft ℚ (inc Q ^ (2*n))).comp
    (MvPolynomial.aeval (R := ℚ) z).toLinearMap).comp (Seat58.Box n).subtype
  let U := F.codRestrict V (fun p => block p p.property)
  have inj : Function.Injective U := by
    intro p q h
    exact Subtype.ext (hi (mul_left_cancel₀ (pow_ne_zero _ ne)
      (show inc Q ^ (2*n) * MvPolynomial.aeval z p.val =
        inc Q ^ (2*n) * MvPolynomial.aeval z q.val from congrArg Subtype.val h)))
  let _ := Seat58.boxFinite (A.D*(m*(2*n)))
  let _ := Module.Finite.of_injective (Submodule.inclusion (A.limit (m*(2*n))))
    (Submodule.inclusion_injective _)
  have h := (LinearMap.finrank_le_finrank_of_injective inj).trans
    (Submodule.finrank_map_le l (A.W (m*(2*n))))
  rw [Seat58.boxRank] at h
  refine ⟨m*(2*n),le_trans (by omega : n ≤ 2*n) (Nat.le_mul_of_pos_left _ hm),?_⟩
  rw [A.rank,← mul_assoc,mul_pow]
  rw [← mul_assoc] at h
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans h)

/-- A section pair moving in the base direction and a second pair
separating the generic fibre suffice, in possibly different powers. -/
theorem crossBig (reg : Regular f) {a b : ℕ} (ha : 0 < a)
    {H P Q : R} (nh : H ≠ 0) (nq : Q ≠ 0)
    (hH : H ∈ A.W a) (hf : f*H ∈ A.W a) (hP : P ∈ A.W b) (hQ : Q ∈ A.W b)
    (diff : inc P / inc Q ∉ ℚ⟮inc f⟯) : Big π L₀ := by
  apply ratiosBig A
  refine ⟨a+b,H*Q,![f*H*Q,H*P],by omega,mul_ne_zero nh nq,A.multiply hH hQ,?_,?_⟩
  · intro i
    fin_cases i
    · exact A.multiply hf hQ
    exact A.multiply hH hP
  have e : (fun i => inc (![f*H*Q,H*P] i) / inc (H*Q)) = ![inc f,inc P / inc Q] := by
    funext i
    have hh := (map_ne_zero_iff inc inc_injective).mpr nh
    have hq := (map_ne_zero_iff inc inc_injective).mpr nq
    fin_cases i <;> simp [map_mul] <;> field_simp
  rw [e]
  exact transverse reg diff

end Growth

section Vertical
open scoped Classical

/-- Use additive notation for the base units. A localized Laurent unit
is a pair (base unit, exponent of W). The data below are divisor readings,
not relations among the order columns. -/
structure Readings (I F B : Type) [AddCommGroup B] where
  base : I → F
  mult : I → ℕ
  pos : ∀ i, 0 < mult i
  factor : I → B × ℤ
  atPrime : I → (B × ℤ) →+ ℤ
  atValue : F → B →+ ℤ
  whole : F → B
  simple : ∀ a b, atValue a (whole b) = if a = b then 1 else 0
  pull : ∀ i c, atPrime i (c,0) = mult i * atValue (base i) c
  delta : ∀ i j, atPrime i (factor j) = if i = j then 1 else 0
  finite : ∀ x, {i | atPrime i x ≠ 0}.Finite
  constant : ∀ x, (∀ i, atPrime i x = 0) → x.2 = 0

variable {I F B : Type} [AddCommGroup B] (D : Readings I F B)

/-- Finite component divisors map onto the puncture lattice. -/
theorem realizeOrder (n : ℤ) :
    ∃ (s : Finset I) (a : I → ℤ), ∑ i ∈ s, a i * (D.factor i).2 = n := by
  let x : B × ℤ := (0,n)
  let s := (D.finite x).toFinset
  let a := fun i => D.atPrime i x
  let y := ∑ i ∈ s, a i • D.factor i
  have e (k : I) : D.atPrime k (x-y) = 0 := by
    simp only [y,map_sub,map_sum,map_zsmul,D.delta,smul_ite,smul_zero,zsmul_eq_mul,mul_one,
      Finset.sum_ite_eq]
    by_cases hk : k ∈ s
    · simp [hk,a]
    have ez : D.atPrime k x = 0 := not_ne_iff.mp (fun ne =>
      hk ((D.finite x).mem_toFinset.mpr ne))
    simp [hk,ez]
  have eq := D.constant (x-y) e
  refine ⟨s,a,?_⟩
  have en : y.2 = n := (sub_eq_zero.mp (show n - y.2 = 0 from eq)).symm
  rw [← en]
  simp [y,Prod.snd_sum]

/-- The two slots need not be distinct. Only the two represented
base values can contribute to a relation. -/
theorem twoKernel (i j : I) (a b : ℤ) :
    a * (D.factor i).2 + b * (D.factor j).2 = 0 ↔
      ∀ l : I, ∃ q : ℤ, ∀ k, D.base k = D.base l →
        column i a k + column j b k = D.mult k * q := by
  let x := a • D.factor i + b • D.factor j
  have dx (k : I) : D.atPrime k x = column i a k + column j b k := by
    simp [x,map_zsmul,D.delta,column,mul_ite]
  have sx : x.2 = a * (D.factor i).2 + b * (D.factor j).2 := by simp [x]
  rw [← sx]
  constructor
  · intro h l
    refine ⟨D.atValue (D.base l) x.1,fun k hk => ?_⟩
    rw [← dx,← hk,← D.pull,show (x.1,(0:ℤ)) = x by rw [← h]]
  intro h
  obtain ⟨p,hp⟩ := h i
  obtain ⟨q,hq⟩ := h j
  let c := p • D.whole (D.base i) +
    (if D.base j = D.base i then 0 else q • D.whole (D.base j))
  have e (k : I) : D.atPrime k (x - (c,0)) = 0 := by
    rw [map_sub,sub_eq_zero,dx,D.pull]
    by_cases ki : D.base k = D.base i
    · rw [hp k ki]
      by_cases ji : D.base j = D.base i
      · simp [c,ji,map_zsmul,D.simple,ki]
      simp [c,ji,map_zsmul,D.simple,ki,Ne.symm ji]
    by_cases kj : D.base k = D.base j
    · have ji : D.base j ≠ D.base i := fun he => ki (kj.trans he)
      rw [hq k kj]
      simp [c,ji,map_zsmul,D.simple,kj]
    have ni : k ≠ i := fun he => ki (congrArg D.base he)
    have nj : k ≠ j := fun he => kj (congrArg D.base he)
    by_cases ji : D.base j = D.base i <;>
      simp [column,ni,nj,c,ji,map_zsmul,D.simple,ki,kj]
  simpa using D.constant _ e

def orders : Orders I F where
  base := D.base
  mult := D.mult
  pos := D.pos
  ord i := (D.factor i).2
  nonzero := by
    by_contra! h
    obtain ⟨s,a,ha⟩ := realizeOrder D 1
    simp [h] at ha
  kernel := twoKernel D

end Vertical

def AxisData (v w : R) : Prop :=
  (∀ c : ℚ, v ≠ MvPolynomial.C c) ∧ (∃ m : ℕ, Generates v w (X^m)) ∧
  ∀ (F : Type) [Field F] [IsAlgClosed F] (i : ℚ →+* F), Prime (MvPolynomial.map i v)

theorem axisLine {v w : R} (data : AxisData v w) : Line v w := by
  obtain ⟨nc,⟨m,h⟩,pr⟩ := data
  apply geometricLine nc (pow_ne_zero m X_ne_zero) h
  intro F _ _ i a ha
  rw [eval₂_pow,eval₂_X] at ha
  rw [eq_zero_of_pow_eq_zero ha,map_zero,sub_zero]
  exact pr F i

def Exchange (f : R) (m : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : IsGalois ℚ L) (_ : CharZero L)
    (β c : ℚ) (A B : PlaneL L), c ≠ 0 ∧
      extend L f = extend L (MvPolynomial.C β) + extend L (MvPolynomial.C c) * (A * B)^m ∧
      A ≠ B ∧
      (∀ σ : L ≃ₐ[ℚ] L, (act σ A = A ∧ act σ B = B) ∨ (act σ A = B ∧ act σ B = A)) ∧
      (∃ σ : L ≃ₐ[ℚ] L, act σ A = B)

theorem noLaurentPair {f : R} (op : OpenPencil f)
    {I F B : Type} [AddCommGroup B] (D : Readings I F B)
    (descend : ∀ i j, j ≠ i → D.base j = D.base i →
      (∀ k, D.base k = D.base i → k = i ∨ k = j) →
      (∀ k, D.base k ≠ D.base i → D.mult k = 1 ∧ ∀ l, D.base l = D.base k → l = k) →
      (∃ (v w : R) (β c : ℚ), c ≠ 0 ∧ f = product β c v w (D.mult i) (D.mult j) ∧
        (AxisData v w ∨ AxisData w v)) ∨ (D.mult i = D.mult j ∧ Exchange f (D.mult i))) :
    False := by
  apply noLaurent op (orders D)
  intro i j ne hj two other
  rcases descend i j ne hj two other with ⟨v,w,β,c,hc,e,l⟩|⟨m,L,_,_,_,_,β,c,A,B',hc,e,h,p,s⟩
  · exact Or.inl ⟨v,w,β,c,hc,e,l.imp axisLine axisLine⟩
  obtain ⟨q,U,V,ns,eq⟩ := exchangeDescent e h p s
  exact Or.inr ⟨m,β,c,0,-q,U,V,hc,ns,eq⟩

theorem sectorExchange {s t : ℝ} {f : R} (arc : ArcPair s t (liftRat f))
    (ex : Exchange f 1) : False := by
  obtain ⟨L,_,_,_,_,β,c,A,B,hc,e,h,p,z⟩ := ex
  rw [pow_one] at e
  exact (exchangeSieve hc e h p z).2.2 s t arc

/-- A simultaneous integral grid for the original pair. -/
theorem anchored {v w : R} (coord : Coordinate v w) :
    ∃ (a b : ℚ[X]) (s t : ℚ) (D : ℤ), a ≠ 0 ∧ 0 < D ∧
      ∀ i j : ℤ, ∃ z, integerEvaluation v z = s + D*i ∧
        integerEvaluation w z = a.eval (s+D*i) * (t+D*j) + b.eval (s+D*i) := by
  obtain ⟨a,b,P,Q,s,t,ha,hp,hq,H⟩ := lineChart (lineOfCoordinate coord)
  obtain ⟨d,hd,g⟩ := R27Sieve57.step P s t hp
  obtain ⟨e,he,k⟩ := R27Sieve57.step Q s t hq
  refine ⟨a,b,s,t,d*e,ha,by positivity,fun i j => ?_⟩
  obtain ⟨x,hx⟩ := g (e*i) (e*j)
  obtain ⟨y,hy⟩ := k (d*i) (d*j)
  rw [Int.cast_mul,Int.cast_mul,← mul_assoc,← mul_assoc] at hx hy
  rw [mul_comm (e:ℚ) d] at hy
  have u := H (s+(d:ℚ)*e*i) (t+(d:ℚ)*e*j)
  rw [hx,hy] at u
  refine ⟨(x,y),?_⟩
  rw [Int.cast_mul]
  exact u

section Consumers
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

def Cross {X₀ : Scheme.{0}} {π : X₀ ⟶ sp ℚ} {L : X₀.Modules} {f : R} {r : ℕ}
    (A : Seat58.Adjoint π L f r) : Prop :=
  ∃ (a b : ℕ) (H P Q : R), 0 < a ∧ H ≠ 0 ∧ Q ≠ 0 ∧ H ∈ A.W a ∧
    f*H ∈ A.W a ∧ P ∈ A.W b ∧ Q ∈ A.W b ∧ inc P / inc Q ∉ ℚ⟮inc f⟯

theorem fromSections {X₀ : Scheme.{0}} {π : X₀ ⟶ sp ℚ} {L : X₀.Modules} {f : R} {r : ℕ}
    (A : Seat58.Adjoint π L f r) (reg : Regular f)
    (h : Cross A ∨ IndependentRatios A) : Big π L := by
  rcases h with ⟨_,_,_,_,_,ha,nh,nq,hH,hf,hP,hQ,d⟩|h
  · exact crossBig A reg ha nh nq hH hf hP hQ d
  exact ratiosBig A h

def LaurentData (f : R) : Prop :=
  ∃ (I F B : Type) (_ : AddCommGroup B) (D : Readings I F B),
    ∀ i j, j ≠ i → D.base j = D.base i →
      (∀ k, D.base k = D.base i → k = i ∨ k = j) →
      (∀ k, D.base k ≠ D.base i → D.mult k = 1 ∧ ∀ l, D.base l = D.base k → l = k) →
      (∃ (v w : R) (β c : ℚ), c ≠ 0 ∧ f = product β c v w (D.mult i) (D.mult j) ∧
        (AxisData v w ∨ AxisData w v)) ∨ (D.mult i = D.mult j ∧ Exchange f (D.mult i))

/-- The alternatives still to be obtained from geometry, at a specified
plane model. They say nothing about other choices of boundary. -/
def PlaneCases {f : R} (M : Area58.Base f) : Prop :=
  (∃ A : Seat58.Adjoint M.π (logCanonicalBundle M.π M.Δ) f M.r,
      Cross A ∨ IndependentRatios A) ∨
  (∃ w, Coordinate f w) ∨ (∃ v, Coordinate v f) ∨ LaurentData f

theorem planeBig {f : R} (op : OpenPencil f) (M : Area58.Base f) (cases : PlaneCases M) :
    Big M.π (logCanonicalBundle M.π M.Δ) := by
  rcases cases with ⟨A,h⟩|⟨w,h⟩|⟨v,h⟩|⟨I,F,B,_,D,h⟩
  · exact fromSections A op.primitive h
  · exact (op.puncture w (lineOfCoordinate h)).elim
  · exact (op.ruling v (lineOfCoordinate h)).elim
  exact (noLaurentPair op D h).elim

def PlaneInput : Prop :=
  Capture → ∀ f : R, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (value (liftRat f)) →
    (∀ g h : R, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬Split55.BoxesOnly f → ¬Split55.Mixed f →
    (∀ z : K, IsAlgebraic ℚ⟮inc f⟯ z → z ∈ ℚ⟮inc f⟯) →
    ∃ M : Area58.Base f, PlaneCases M ∧
      ∀ h : Big M.π (logCanonicalBundle M.π M.Δ),
        Area58.Coordinates (f := f) ⟨M,h⟩ ∧ Area58.LocalFaces f

theorem plane (build : PlaneInput) : Area58.Residual := by
  intro cap f hf ns ng np nb nm
  have op := classify hf ns np
  obtain ⟨M,cases,data⟩ := build cap f hf ns ng np nb nm (relativelyClosed op.primitive)
  exact ⟨M,data,fun no => (no (planeBig op M cases)).elim⟩

theorem sectorGrowth {s t : ℝ} {f : R} (ns : ¬SingleParameter (cone s t) (value (liftRat f)))
    (arc : ArcPair s t (liftRat f)) {G : Seat58.Base} {r : ℕ} {Δ : G.X.IdealSheafData}
    (A : Seat58.Adjoint G.π (logCanonicalBundle G.π Δ) f r)
    (h : (Cross A ∨ IndependentRatios A) ∨ Exchange f 1) :
    Big G.π (logCanonicalBundle G.π Δ) ∨ Seat58.Triangle A := by
  rcases h with h|ex
  · exact Or.inl (fromSections A (domainRegular f _ ns) h)
  exact (sectorExchange arc ex).elim

def SectorInput : Prop :=
  ∀ (s t : ℝ) (f : R), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (value (liftRat f)) → ArcPair s t (liftRat f) →
    (∀ z : K, IsAlgebraic ℚ⟮inc f⟯ z → z ∈ ℚ⟮inc f⟯) →
    ∃ (G : Seat58.Base) (r : ℕ) (Δ : G.X.IdealSheafData)
      (A : Seat58.Adjoint G.π (logCanonicalBundle G.π Δ) f r),
      ((Cross A ∨ IndependentRatios A) ∨ Exchange f 1) ∧
      ((Big G.π (logCanonicalBundle G.π Δ) ∨ Seat58.Triangle A) →
        ∃ F : Seat58.Fibre G f r, F.Δ = Δ ∧ HEq F.A A)

theorem sector (build : SectorInput) : Seat58.Construction := by
  intro s t f hst hd hi hu ns arc
  obtain ⟨G,r,Δ,A,h,finish⟩ := build s t f hst hd hi hu ns arc
    (relativelyClosed (domainRegular f _ ns))
  obtain ⟨F,_,_⟩ := finish (sectorGrowth ns arc (G := G) (Δ := Δ) A h)
  exact ⟨G,r,⟨F⟩⟩

end Consumers
end R27Pencil59
end
