import R27Balance69

/-! Integral intersection on the given surface. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 IsLocalRing
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] R27Intersection68.rat
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 240000

namespace R27Trace70

section Product
variable {S : Type} [CommRing S]

/-- The left map is multiplication by t. The right map is reduction.
    No smoothness of the branch quotient is needed. -/
theorem productLength (P I : Ideal S) (pr : P.IsPrime) {t : S} (ht : t ∉ P) :
    Module.length S (S ⧸ (P ⊔ Ideal.span {t} * I)) =
      Module.length S (S ⧸ (P ⊔ I)) + Module.length S (S ⧸ (P ⊔ Ideal.span {t})) := by
  let L := P ⊔ I
  let M := P ⊔ Ideal.span {t} * I
  let N := P ⊔ Ideal.span {t}
  have sub : M ≤ N := sup_le_sup le_rfl Ideal.mul_le_left
  let g := M.mkQ.comp (LinearMap.mulLeft S t)
  have ker (r : S) : g r = 0 ↔ r ∈ L := by
    change M.mkQ (t*r) = 0 ↔ _
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
      obtain ⟨u,hu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
      have hu' : r-u ∈ P := (pr.mem_or_mem (show t*(r-u) ∈ P by
        rw [mul_sub,← e,add_sub_cancel_right]; exact ha)).resolve_left ht
      exact Submodule.mem_sup.mpr ⟨_,hu',_,hu,sub_add_cancel _ _⟩
    intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨_,P.mul_mem_left t ha,_,Ideal.mem_span_singleton_mul.mpr
      ⟨b,hb,rfl⟩,(mul_add _ _ _).symm⟩
  let i := L.liftQ g (fun r h => (ker r).mpr h)
  let q := (Ideal.Quotient.factorₐ S sub).toLinearMap
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact fun e => Ideal.Quotient.eq_zero_iff_mem.mpr ((ker a).mp e)
  have ex : Function.Exact i q := by
    intro z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk N r = 0 ↔ ∃ u, i u = Ideal.Quotient.mk M r
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨Ideal.Quotient.mk L u,?_⟩
      change Ideal.Quotient.mk M (t*u) = _
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ M from
        (show P ≤ M from le_sup_left) ha),zero_add]
    rintro ⟨u,hu⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (Ideal.Quotient.mk M r) = 0
    rw [← hu]
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
    change Ideal.Quotient.mk N (t*a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show Ideal.span {t} ≤ N from le_sup_right) (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  exact Module.length_eq_add_of_exact i q inj (Ideal.Quotient.factor_surjective sub) ex
end Product

variable {f : R} {Y : Seat59.Fixed f}

def cut (C : Divisor Y) (A : Effective Y) (x : Y.G.X) := branch C x ⊔ lineIdeal A x
def weight (C : Divisor Y) (A : Effective Y) (x : Y.G.X) := mass (Y := Y) (cut C A) x

theorem oneLength (C D : Divisor Y) (ne : C ≠ D) (x : Y.G.X) :
    Module.length (O x) (O x ⧸ (branch C x ⊔ branch D x)) ≠ ⊤ := by
  by_cases h : x ≤ C.val ∧ x ≤ D.val
  · exact (properLocal C D x ne h.1 h.2).2.ne
  have top : branch C x ⊔ branch D x = ⊤ := by
    by_cases hc : x ≤ C.val
    · rw [sup_comm,branch,dite_eq_right (fun hd => h ⟨hc,hd⟩),top_sup_eq]
    rw [branch,dite_eq_right hc,top_sup_eq]
  rw [top,Module.length_eq_zero]
  simp

theorem stepLength (C D : Divisor Y) (ne : C ≠ D) (A : Effective Y) (x : Y.G.X) :
    Module.length (O x) (O x ⧸ cut C (A + unitCurve D) x) =
      Module.length (O x) (O x ⧸ cut C A x) +
      Module.length (O x) (O x ⧸ (branch C x ⊔ branch D x)) := by
  unfold cut
  rw [lineAdd,lineSingle,mul_comm]
  by_cases hc : x ≤ C.val
  · obtain ⟨t,ht,inj,_⟩ := restrictExact C D ne x hc
    have pr := (branchData C x hc).1
    have out : t ∉ branch C x := by
      intro h
      exact one_ne_zero (inj (show Ideal.Quotient.mk (branch C x) t * 1 =
        Ideal.Quotient.mk (branch C x) t * 0 by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,zero_mul,zero_mul]))
    rw [ht]
    exact productLength _ _ pr out
  have e : branch C x = ⊤ := by rw [branch,dite_eq_right hc]
  rw [e,top_sup_eq,top_sup_eq,top_sup_eq,Module.length_eq_zero,add_zero]

theorem weightedData (C : Divisor Y) (A : Effective Y) (ha : A C = 0) :
    (∀ x, Module.length (O x) (O x ⧸ cut C A x) ≠ ⊤) ∧
    (Function.support (weight C A)).Finite ∧
    away A C = (↑(∑ᶠ x, weight C A x) : ℤ) := by
  induction A using byCurve with
  | zero =>
    have z (x : Y.G.X) : cut C 0 x = ⊤ := by simp [cut,lineIdeal]
    have w : weight C 0 = 0 := by
      funext x
      simp [weight,mass,z,Module.length_eq_zero]
    rw [w]
    refine ⟨fun x => ?_,by simp,by simp [away]⟩
    rw [z,Module.length_eq_zero]
    simp
  | step A D ih =>
    have ne : C ≠ D := by
      rintro rfl
      simp [unitCurve] at ha
    rw [Finsupp.add_apply] at ha
    obtain ⟨fin,supp,tot⟩ := ih (by omega)
    have sum : weight C (A + unitCurve D) = weight C A + contribution C D := by
      funext x
      rw [Pi.add_apply,← massEq]
      unfold weight mass
      rw [stepLength C D ne,ENat.toNat_add (fin x) (oneLength C D ne x),add_mul]
    have sf : (Function.support (contribution C D)).Finite := by
      apply (meetingsFinite C D ne).subset
      intro x hx
      change x ≤ C.val ∧ x ≤ D.val
      by_contra h
      exact hx (by rw [contribution,ite_eq_right h])
    refine ⟨fun x => ?_,?_,?_⟩
    · rw [stepLength C D ne]
      simp [ENat.add_eq_top,fin x,oneLength C D ne x]
    · rw [sum]
      exact (supp.union sf).subset (Function.support_add _ _)
    rw [sum]
    simp only [Pi.add_apply]
    rw [finsum_add_distrib supp sf,awayStep C A D ne,tot,Nat.cast_add,meetSymm D C]
    rfl

theorem weighted (C : Divisor Y) (A : Effective Y) (ha : A C = 0) :
    away A C = (↑(∑ᶠ x, mass (Y := Y) (fun z => branch C z ⊔ lineIdeal A z) x) : ℤ) :=
  (weightedData C A ha).2.2

/-- Exactness pins the entire ideal, even for the arbitrary family in torsion. -/
theorem identifyCut (C : Divisor Y) (A : Effective Y) (J : ∀ x : Y.G.X, Ideal (O x))
    (r : ∀ x, x ≤ C.val → Restriction C x (lineIdeal A x) (J x))
    (s : ∀ x, J x ≠ ⊤ → x ≤ C.val) :
    A C = 0 ∧ J = cut C A := by
  constructor
  · obtain ⟨t,ht,inj,_⟩ := r C.val le_rfl
    rw [lineAt] at ht
    by_contra bad
    have h : t ∈ branch C C.val := by
      rw [atCurve]
      apply Ideal.pow_le_self bad
      rw [ht]
      exact Ideal.subset_span (Set.mem_singleton _)
    have := (branchData C C.val le_rfl).1
    exact one_ne_zero (inj (show Ideal.Quotient.mk (branch C C.val) t * 1 =
      Ideal.Quotient.mk (branch C C.val) t * 0 by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,zero_mul,zero_mul]))
  funext x
  by_cases hc : x ≤ C.val
  · obtain ⟨t,ht,_,le,ex,_⟩ := r x hc
    rw [cut,ht]
    ext a
    have eq := ex (Ideal.Quotient.mk (branch C x) a)
    change Ideal.Quotient.mk (J x) a = 0 ↔ ∃ b,
      Ideal.Quotient.mk (branch C x) t * b = Ideal.Quotient.mk (branch C x) a at eq
    rw [Ideal.Quotient.eq_zero_iff_mem] at eq
    rw [eq]
    constructor
    · rintro ⟨b,e⟩
      obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul] at e
      have k : a-t*v ∈ branch C x := Ideal.Quotient.eq_zero_iff_mem.mp
        (by rw [map_sub,e,sub_self])
      exact Submodule.mem_sup.mpr ⟨_,k,_,Ideal.mem_span_singleton.mpr
        (dvd_mul_right t v),sub_add_cancel _ _⟩
    intro h
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hw
    exact ⟨Ideal.Quotient.mk _ v,by rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hu,
      zero_add,map_mul]⟩
  have e : J x = ⊤ := by by_contra h; exact hc (s x h)
  rw [e,cut,branch,dite_eq_right hc,top_sup_eq]

def Balanced (e : Divisor Y → ℤ) : Prop :=
  ∀ A B : Effective Y, Shift A B → ∀ C, diff A B C * e C = gap A B C

def index (b e : Divisor Y → ℤ) (he : Balanced e) : CurveIndex Y where
  chi C A := b C + dot e A (unitCurve C)
  invariant C A B h := by
    have eq := he A B h C
    unfold diff gap at eq
    rw [unitCurve,R27Intersection68.column,R27Intersection68.column]
    linear_combination eq
  torsion C L A J r _ s := by
    obtain ⟨h,rfl⟩ := identifyCut C A J r (fun x hx => (s x hx).1)
    rw [map_add,AddMonoidHom.add_apply,unitCurve,R27Intersection68.column C e A,
      h,Nat.cast_zero,zero_mul,add_zero]
    have e' := weightedData C A h
    change _ = (↑(∑ᶠ x, weight C A x) : ℤ)
    rw [← e'.2.2]
    abel

theorem selfIndex (b e : Divisor Y → ℤ) (he : Balanced e) :
    selfDegree (index b e he) = e := by
  funext C
  simp [selfDegree,index,unitCurve,dot,entry]

theorem curveLaw : (∀ C : Divisor Y, ProperTrace C) ↔
    ∀ b : Divisor Y → ℤ, ∃ H : CurveIndex Y, ∀ C, H.chi C 0 = b C := by
  constructor
  · intro h b
    obtain ⟨e,he⟩ := simultaneousCriterion.mp h
    exact ⟨index b e (fun A B s => (he A B s).1),fun C => by simp [index]⟩
  intro h C U V hu hv s
  obtain ⟨H,_⟩ := h 0
  have eq := balance H s C
  rw [diff,hu,hv,gap] at eq
  simp at eq
  omega

/-! Specialization of the selected local equations. -/

theorem localize (x : Y.G.X) (z : PrimeSpectrum (O x))
    (sp : Y.G.X.fromSpecStalk x z ⤳ x) :
    let j := (Y.G.X.presheaf.stalkSpecializes sp).hom
    (∀ t : O x, IsUnit (j t) ↔ t ∉ z.asIdeal) ∧
    ∀ b : O (Y.G.X.fromSpecStalk x z), ∃ a d : O x, IsUnit (j d) ∧ b * j d = j a := by
  intro j
  let y := Y.G.X.fromSpecStalk x z
  let l := atPrime x z
  let i := algebraMap (O x) (Localization.AtPrime z.asIdeal)
  have inj : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    intro b h
    obtain ⟨a,d,nd,frac⟩ := IsFractionRing.div_surjective (O x) (atG (Y := Y) y b)
    have hd := mem_nonZeroDivisors_iff_ne_zero.mp nd
    have eq : j a = b * j d := by
      apply atGinj (Y := Y) y
      unfold j
      rw [map_mul,fieldSpec x sp d,fieldSpec x sp a]
      exact (div_eq_iff ((map_ne_zero_iff _ (atGinj x)).mpr hd)).mp frac
    have zero : i a = 0 := by
      rw [← primeSpec x z sp a]
      change l (j a) = 0
      rw [eq,map_mul,h,zero_mul]
    have az : a = 0 := (map_eq_zero_iff i (IsLocalization.injective
      (Localization.AtPrime z.asIdeal) z.asIdeal.primeCompl_le_nonZeroDivisors)).mp zero
    have nz : j d ≠ 0 := by
      intro e
      apply (map_ne_zero_iff _ (atGinj x)).mpr hd
      rw [← fieldSpec x sp d]
      exact (congrArg (atG (Y := Y) y) e).trans (map_zero _)
    rw [az,map_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right nz
  have sur : Function.Surjective l :=
    (Spec.stalkIso (.of (O x)) z).commRingCatIsoToRingEquiv.surjective.comp
      (SurjectiveOnStalks.stalkMap_surjective (Y.G.X.fromSpecStalk x) z)
  have unit (t : O x) : IsUnit (j t) ↔ t ∉ z.asIdeal := by
    have eq : l (j t) = i t := primeSpec x z sp t
    have test : IsUnit (i t) ↔ t ∉ z.asIdeal :=
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime z.asIdeal) z.asIdeal t
    rw [← test,← eq]
    constructor
    · exact fun h => h.map l
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨c,rfl⟩ := sur b
    exact isUnit_iff_exists_inv.mpr ⟨c,inj (by rw [map_mul,hb,map_one])⟩
  refine ⟨unit,fun b => ?_⟩
  obtain ⟨⟨a,d⟩,h⟩ := IsLocalization.surj z.asIdeal.primeCompl (l b)
  refine ⟨a,d.val,(unit d.val).mpr d.property,inj ?_⟩
  rw [map_mul]
  change l b * atPrime x z ((Y.G.X.presheaf.stalkSpecializes sp).hom d.val) =
    atPrime x z ((Y.G.X.presheaf.stalkSpecializes sp).hom a)
  rw [primeSpec,primeSpec]
  exact h

abbrev specialize (x : Y.G.X) (C : Divisor Y) (h : x ≤ C.val) :=
  (Y.G.X.presheaf.stalkSpecializes (Scheme.le_iff_specializes.mp h)).hom

theorem atBranch (x : Y.G.X) (C : Divisor Y) (h : x ≤ C.val) :
    (∀ t : O x, IsUnit (specialize x C h t) ↔ t ∉ branch C x) ∧
    ∀ b : O C.val, ∃ a d : O x, IsUnit (specialize x C h d) ∧
      b * specialize x C h d = specialize x C h a := by
  rw [branch,dite_eq_left h]
  have l := localize (Y := Y) x (lifts C x h).choose
  rw [(lifts C x h).choose_spec] at l
  exact l (Scheme.le_iff_specializes.mp h)

theorem specializeLine (x : Y.G.X) (C : Divisor Y) (h : x ≤ C.val) (A : Effective Y) :
    Ideal.map (specialize x C h) (lineIdeal A x) = maximalIdeal (O C.val) ^ A C := by
  let j := specialize x C h
  obtain ⟨unit,den⟩ := atBranch x C h
  induction A using byCurve with
  | zero => simp [lineIdeal,Ideal.map_top]
  | step A D ih =>
    rw [lineAdd,Ideal.map_mul,ih,Finsupp.add_apply,pow_add,lineSingle]
    apply congrArg (_ * ·)
    by_cases eq : C = D
    · subst D
      rw [unitCurve,Finsupp.single_eq_same,pow_one]
      refine le_antisymm (specializeMem C x h) ?_
      intro b hb
      obtain ⟨a,d,u,e⟩ := den b
      have mem : a ∈ branch C x := by
        by_contra n
        exact hb (isUnit_of_mul_isUnit_left (e ▸ (unit a).mpr n : IsUnit (b * j d)))
      have m := Ideal.mem_map_of_mem j mem
      change j a ∈ _ at m
      rw [← e] at m
      obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp u
      have k := (Ideal.map j (branch C x)).mul_mem_right r m
      rw [mul_assoc,hr,mul_one] at k
      exact k
    rw [unitCurve,Finsupp.single_eq_of_ne eq,pow_zero,Ideal.one_eq_top]
    obtain ⟨t,ht,inj,_⟩ := restrictExact C D eq x h
    have := (branchData C x h).1
    have out : t ∉ branch C x := by
      intro k
      exact one_ne_zero (inj (show Ideal.Quotient.mk (branch C x) t * 1 =
        Ideal.Quotient.mk (branch C x) t * 0 by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr k,zero_mul,zero_mul]))
    rw [ht,Ideal.map_span,Set.image_singleton]
    exact Ideal.span_singleton_eq_top.mpr ((unit t).mpr out)

def ScalarShift (A B : Effective Y) (q : FF Y) : Prop :=
  q ≠ 0 ∧ ∀ D : Divisor Y, ∃ a b : O D.val,
    Ideal.span {a} = maximalIdeal (O D.val) ^ A D ∧
    Ideal.span {b} = maximalIdeal (O D.val) ^ B D ∧
    atG (Y := Y) D.val a = q * atG (Y := Y) D.val b

theorem reciprocal {A B : Effective Y} {q : FF Y} (s : ScalarShift A B q) :
    ScalarShift B A q⁻¹ := by
  refine ⟨inv_ne_zero s.1,fun D => ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := s.2 D
  exact ⟨b,a,hb,ha,by rw [e,inv_mul_cancel_left₀ s.1]⟩

theorem quotientRegular {A B : Effective Y} {q : FF Y} (s : ScalarShift A B q)
    (x : Y.G.X) {a b : O x} (ha : lineIdeal A x = Ideal.span {a})
    (hb : lineIdeal B x = Ideal.span {b}) (na : a ≠ 0) :
    regularAt x (q * atG (Y := Y) x b / atG (Y := Y) x a) := by
  apply extendAt
  intro D hd
  let j := specialize x D hd
  obtain ⟨u,v,hu,hv,eq⟩ := s.2 D
  have p := specializeLine x D hd A
  have r := specializeLine x D hd B
  rw [ha,Ideal.map_span,Set.image_singleton,← hu] at p
  rw [hb,Ideal.map_span,Set.image_singleton,← hv] at r
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp (p.ge (Ideal.subset_span (Set.mem_singleton u)))
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (r.le (Ideal.subset_span (Set.mem_singleton (j b))))
  change u = j a * k at hk
  change j b = v * w at hw
  refine ⟨k*w,(eq_div_iff ((map_ne_zero_iff _ (atGinj x)).mpr na)).mpr ?_⟩
  have ax : atG (Y := Y) D.val (j a) = atG (Y := Y) x a := fieldSpec x _ a
  have bx : atG (Y := Y) D.val (j b) = atG (Y := Y) x b := fieldSpec x _ b
  rw [hk,map_mul,ax] at eq
  rw [← bx,hw,map_mul,map_mul]
  linear_combination atG (Y := Y) D.val w * eq

theorem localEquations {A B : Effective Y} {q : FF Y} (s : ScalarShift A B q)
    (x : Y.G.X) : ∃ a b : O x, lineIdeal A x = Ideal.span {a} ∧
      lineIdeal B x = Ideal.span {b} ∧ atG (Y := Y) x a = q * atG (Y := Y) x b := by
  obtain ⟨a,na,ha⟩ := lineGenerator A x
  obtain ⟨b,nb,hb⟩ := lineGenerator B x
  obtain ⟨r,hr⟩ := quotientRegular s x ha hb na
  obtain ⟨t,ht⟩ := quotientRegular (reciprocal s) x hb ha nb
  have ga := (map_ne_zero_iff _ (atGinj x)).mpr na
  have gb := (map_ne_zero_iff _ (atGinj x)).mpr nb
  have un : IsUnit r := isUnit_iff_exists_inv.mpr ⟨t,by
    apply atGinj (Y := Y) x
    rw [map_mul,hr,ht,map_one]
    have := s.1
    field_simp⟩
  refine ⟨a*r,b,?_,hb,?_⟩
  · rw [ha,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr un,← Ideal.one_eq_top,mul_one]
  rw [map_mul,hr,mul_comm,div_mul_cancel₀ _ ga]

def genericRead (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val) :=
  (IsLocalRing.residue (O C.val)).comp (specialize x C hx)

theorem readZero (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val) (a : O x) :
    genericRead C x hx a = 0 ↔ a ∈ branch C x := by
  change IsLocalRing.residue (O C.val) _ = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff]
  change ¬ IsUnit (specialize x C hx a) ↔ _
  rw [(atBranch x C hx).1 a,not_not]

theorem readNonzero (C : Divisor Y) (A : Effective Y) (ha : A C = 0)
    (x : Y.G.X) (hx : x ≤ C.val) {a : O x} (e : lineIdeal A x = Ideal.span {a}) :
    genericRead C x hx a ≠ 0 := by
  have m := specializeLine x C hx A
  rw [e,Ideal.map_span,Set.image_singleton,ha,pow_zero,Ideal.one_eq_top] at m
  exact mt (readZero C x hx a).mp
    ((atBranch x C hx).1 a |>.mp (Ideal.span_singleton_eq_top.mp m))

/-- One nonzero element of the actual curve function field, with compatible
    local numerators and denominators simultaneously at every specialization. -/
theorem restrictShift (C : Divisor Y) (A B : Effective Y) (ha : A C = 0) (hb : B C = 0)
    (s : Shift A B) :
    ∃ r : ResidueField (O C.val), r ≠ 0 ∧ ∀ (x : Y.G.X) (hx : x ≤ C.val),
      ∃ a b : O x, lineIdeal A x = Ideal.span {a} ∧ lineIdeal B x = Ideal.span {b} ∧
      genericRead C x hx a ≠ 0 ∧ genericRead C x hx b ≠ 0 ∧
      genericRead C x hx a = r * genericRead C x hx b := by
  obtain ⟨q,hq⟩ := s
  obtain ⟨u,v,hu,hv,e⟩ := hq.2 C
  rw [ha,pow_zero,Ideal.one_eq_top] at hu
  rw [hb,pow_zero,Ideal.one_eq_top] at hv
  let ρ := IsLocalRing.residue (O C.val)
  have nu := ((Ideal.span_singleton_eq_top.mp hu).map ρ).ne_zero
  have nv := ((Ideal.span_singleton_eq_top.mp hv).map ρ).ne_zero
  refine ⟨ρ u / ρ v,div_ne_zero nu nv,fun x hx => ?_⟩
  obtain ⟨a,b,ea,eb,ab⟩ := localEquations (show ScalarShift A B q from hq) x
  have cross : specialize x C hx a * v = u * specialize x C hx b := by
    apply atGinj (Y := Y) C.val
    unfold specialize
    rw [map_mul,map_mul,fieldSpec,fieldSpec,ab,e]
    ring
  refine ⟨a,b,ea,eb,readNonzero C A ha x hx ea,readNonzero C B hb x hx eb,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff nv]
  exact (map_mul ρ _ _).symm.trans ((congrArg ρ cross).trans (map_mul ρ _ _))

/-! Constants. A finite subfield has a common denominator in the local curve
    ring. Applying this to arbitrarily high powers removes its entire cost. -/
section Constants
variable {S F k₀ : Type} [Field k₀] [CommRing S] [Field F] [Algebra k₀ F]

theorem commonDenominator (l : S →+* F) (k : k₀ →+* S) (comm : l.comp k = algebraMap k₀ F)
    (frac : ∀ t : F, ∃ d : S, l d ≠ 0 ∧ t * l d ∈ l.range)
    (E : IntermediateField k₀ F) [FiniteDimensional k₀ E] :
    ∃ d : S, l d ≠ 0 ∧ ∀ t ∈ E, t * l d ∈ l.range := by
  let B := Module.finBasis k₀ E
  choose g nz ok using fun i => frac (B i).val
  let d := ∏ i, g i
  have u : l d ≠ 0 := by
    unfold d
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => nz i)
  refine ⟨d,u,fun t ht => ?_⟩
  have base (q : k₀) : algebraMap k₀ F q ∈ l.range :=
    ⟨k q,DFunLike.congr_fun comm q⟩
  let z : E := ⟨t,ht⟩
  change E.val z * l d ∈ l.range
  rw [← B.sum_repr z,map_sum,Finset.sum_mul]
  apply Subring.sum_mem
  intro i hi
  have h : l d = l (g i) * l (∏ j ∈ Finset.univ.erase i, g j) :=
    congrArg l (Finset.mul_prod_erase Finset.univ g hi).symm |>.trans (map_mul _ _ _)
  have sc : E.val (B.repr z i • B i) = algebraMap k₀ F (B.repr z i) * E.val (B i) :=
    (E.val.toLinearMap.map_smul (B.repr z i) (B i)).trans (Algebra.smul_def _ _)
  rw [sc,mul_assoc,h,← mul_assoc (E.val (B i))]
  exact l.range.mul_mem (base _) (l.range.mul_mem (ok i) ⟨_,rfl⟩)
end Constants

def ord (C : Divisor Y) (x : Y.G.X) (a : O x) : ℕ :=
  (Module.length (O x) (O x ⧸ (branch C x ⊔ Ideal.span {a}))).toNat

theorem finiteOrder (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {t : O x} (ht : t ∉ branch C x) :
    Module.length (O x) (O x ⧸ (branch C x ⊔ Ideal.span {t})) ≠ ⊤ := by
  by_cases full : branch C x ⊔ Ideal.span {t} = ⊤
  · rw [full,Module.length_eq_zero]
    simp
  have := Extension.regularSurface Y x
  apply ne_of_lt
  apply (R27Intersection68.colength _ full ?_).2
  intro P hp le
  by_contra bad
  let z : PrimeSpectrum (O x) := ⟨P,hp⟩
  have l := strictAbove (X := Y.G.X) x z bad
  have m := (branchData C x hx).2 P hp (le_sup_left.trans le)
  have n : Y.G.X.fromSpecStalk x z ≠ C.val := by
    intro eq
    have e : z = (lifts C x hx).choose := (Y.G.X.fromSpecStalk x).isEmbedding.injective
      (eq.trans (lifts C x hx).choose_spec.symm)
    apply ht
    rw [branch,dite_eq_left hx,← e]
    exact le (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton t)))
  have h := Order.coheight_add_one_le (lt_of_le_not_ge m (fun u => n
    ((Scheme.le_iff_specializes.mp m).antisymm (Scheme.le_iff_specializes.mp u)).eq.symm))
  rw [R27Intersection68.height] at h
  have low : (1:ℕ∞)+1+1 ≤ 2 :=
    (add_le_add_left h 1).trans ((Order.coheight_add_one_le l).trans (upper (Y := Y) x))
  norm_num at low

theorem orderMul (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {a b : O x} (na : genericRead C x hx a ≠ 0) (nb : genericRead C x hx b ≠ 0) :
    ord C x (a*b) = ord C x a + ord C x b := by
  have a' := mt (readZero C x hx a).mpr na
  have b' := mt (readZero C x hx b).mpr nb
  unfold ord
  rw [← Ideal.span_singleton_mul_span_singleton,
    productLength _ _ (branchData C x hx).1 a',
    ENat.toNat_add (finiteOrder C x hx b') (finiteOrder C x hx a'),add_comm]

theorem orderEq (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {a b : O x} (e : genericRead C x hx a = genericRead C x hx b) :
    ord C x a = ord C x b := by
  have le (u v : O x) (h : genericRead C x hx u = genericRead C x hx v) :
      branch C x ⊔ Ideal.span {u} ≤ branch C x ⊔ Ideal.span {v} := by
    refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have m := (readZero C x hx (u-v)).mp (by rw [map_sub,h,sub_self])
    exact Submodule.mem_sup.mpr ⟨_,m,v,Ideal.subset_span (Set.mem_singleton v),sub_add_cancel _ _⟩
  unfold ord
  rw [le_antisymm (le a b e) (le b a e.symm)]

theorem orderPow (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {a : O x} (na : genericRead C x hx a ≠ 0) (n : ℕ) : ord C x (a^n) = n * ord C x a := by
  induction n with
  | zero => simp [ord,Module.length_eq_zero]
  | succ n ih =>
    rw [pow_succ,orderMul C x hx (by rw [map_pow]; exact pow_ne_zero n na) na,ih,Nat.succ_mul]

theorem orderLe (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {a b d : O x} (na : genericRead C x hx a ≠ 0) (nb : genericRead C x hx b ≠ 0)
    (nd : genericRead C x hx d ≠ 0)
    (bound : ∀ n : ℕ, ∃ z : O x, genericRead C x hx (a^n*d) = genericRead C x hx (b^n*z)) :
    ord C x b ≤ ord C x a := by
  let n := ord C x d + 1
  obtain ⟨z,e⟩ := bound n
  have an : genericRead C x hx (a^n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ na
  have bn : genericRead C x hx (b^n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ nb
  have zn : genericRead C x hx z ≠ 0 := by
    intro h
    rw [map_mul,map_mul,h,mul_zero] at e
    exact mul_ne_zero an nd e
  have w := orderEq C x hx e
  rw [orderMul C x hx an nd,orderMul C x hx bn zn,orderPow C x hx na,
    orderPow C x hx nb] at w
  by_contra! h
  have k := Nat.mul_le_mul_left n h
  change n * (ord C x a + 1) ≤ n * ord C x b at k
  rw [Nat.mul_add,mul_one] at k
  omega

abbrev baseField (C : Divisor Y) : Algebra ℚ (ResidueField (O C.val)) :=
  ((IsLocalRing.residue (O C.val)).comp (ratAt Y C.val)).toAlgebra
attribute [local instance] baseField

theorem algebraicOrder (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {a b : O x} {r : ResidueField (O C.val)} (nr : r ≠ 0)
    (alg : IsAlgebraic ℚ r) (na : genericRead C x hx a ≠ 0)
    (nb : genericRead C x hx b ≠ 0) (eq : genericRead C x hx a = r * genericRead C x hx b) :
    ord C x a = ord C x b := by
  let l := genericRead C x hx
  let E := IntermediateField.adjoin ℚ ({r} : Set (ResidueField (O C.val)))
  let _ : Fintype (↥({r} : Set (ResidueField (O C.val)))) := (Set.finite_singleton r).fintype
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun y h => (Set.mem_singleton_iff.mp h).symm ▸ alg.isIntegral)
  have frac (t : ResidueField (O C.val)) : ∃ d : O x, l d ≠ 0 ∧ t * l d ∈ l.range := by
    obtain ⟨v,rfl⟩ := IsLocalRing.residue_surjective (R := O C.val) t
    obtain ⟨a,d,u,e⟩ := (atBranch x C hx).2 v
    refine ⟨d,(u.map (IsLocalRing.residue (O C.val))).ne_zero,a,?_⟩
    exact (congrArg (IsLocalRing.residue (O C.val)) e.symm).trans (map_mul _ _ _)
  obtain ⟨d,nd,hd⟩ := commonDenominator l (ratAt Y x) (Subsingleton.elim _ _) frac E
  have inE : r ∈ E := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have comp (s : ResidueField (O C.val)) (hs : s ∈ E) (u v : O x)
      (e : l u = s * l v) (n : ℕ) : ∃ w : O x, l (u^n*d) = l (v^n*w) := by
    obtain ⟨w,hw⟩ := hd (s^n) (pow_mem hs n)
    exact ⟨w,by rw [map_mul,map_pow,e,mul_pow,map_mul,map_pow,hw]; ring⟩
  exact le_antisymm (orderLe C x hx nb na nd
    (comp _ (E.inv_mem inE) b a (by change l a = r*l b at eq; rw [eq,inv_mul_cancel_left₀ nr])))
    (orderLe C x hx na nb nd (comp r inE a b eq))

/-! The normalization defect as modules over the original local ring. -/
section Defect

variable {S N W L : Type} [CommRing S]
  [AddCommGroup N] [Module S N] [AddCommGroup W] [Module S W]
  [AddCommGroup L] [Module S L]

def times (t : S) (M : Type) [AddCommGroup M] [Module S M] : M →ₗ[S] M :=
  t • (LinearMap.id : M →ₗ[S] M)

theorem middleLength {A B D : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup D] [Module S D]
    (a : A →ₗ[S] B) (b : B →ₗ[S] D) (inj : Function.Injective a)
    (ex : Function.Exact a b) :
    Module.length S B = Module.length S A + Module.length S (LinearMap.range b) := by
  apply Module.length_eq_add_of_exact a b.rangeRestrict inj
    (LinearMap.range_eq_top.mp b.range_rangeRestrict)
  intro x
  exact (show b.rangeRestrict x = 0 ↔ b x = 0 from
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩).trans (ex x)

theorem defectLength (t : S) (W : Type) [AddCommGroup W] [Module S W]
    (fin : Module.length S W ≠ ⊤) :
    Module.length S (LinearMap.ker (times t W)) =
    Module.length S (W ⧸ LinearMap.range (times t W)) := by
  let f := times t W
  have a := middleLength (LinearMap.ker f).subtype f Subtype.val_injective
    (by intro w; exact ⟨fun h => ⟨⟨w,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩)
  have b := Module.length_eq_add_of_exact (LinearMap.range f).subtype
    (LinearMap.range f).mkQ Subtype.val_injective (Submodule.mkQ_surjective _)
    (by
      intro w
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact ⟨fun h => ⟨⟨w,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩)
  have nf : Module.length S (LinearMap.range f) ≠ ⊤ := by
    intro h
    exact fin (a.trans (by rw [h,add_top]))
  exact le_antisymm ((ENat.add_le_add_iff_right nf).mp
    ((a.symm.trans b).trans (add_comm _ _)).le)
    ((ENat.add_le_add_iff_right nf).mp ((a.symm.trans b).trans (add_comm _ _)).ge)

/-- i is the inclusion after the branch quotient, p the defect quotient.
    j is reduction on the normalization. The connecting map sends the
    class of n to the class of a when t n = i a. -/
theorem defectExact (P : Ideal S) (t : S) (i : S →ₗ[S] N) (p : N →ₗ[S] W)
    (ki : ∀ a, i a = 0 ↔ a ∈ P) (ep : Function.Exact i p)
    (sp : Function.Surjective p) (nt : Function.Injective (times t N))
    (j : N →ₗ[S] L) (ej : Function.Exact (times t N) j) (sj : Function.Surjective j) :
    ∃ (δ : LinearMap.ker (times t W) →ₗ[S] S ⧸ (P ⊔ Ideal.span {t}))
      (u : S ⧸ (P ⊔ Ideal.span {t}) →ₗ[S] L)
      (v : L →ₗ[S] W ⧸ LinearMap.range (times t W)),
      (∀ w n a, p n = w.val → t • n = i a → δ w = Ideal.Quotient.mk _ a) ∧
      (∀ a, u (Ideal.Quotient.mk _ a) = j (i a)) ∧
      (∀ n, v (j n) = (LinearMap.range (times t W)).mkQ (p n)) ∧
      Function.Injective δ ∧ Function.Exact δ u ∧ Function.Exact u v ∧ Function.Surjective v := by
  let I := P ⊔ Ideal.span {t}
  let K := LinearMap.ker (times t W)
  let C := LinearMap.range (times t W)
  let q := Ideal.Quotient.mk I
  have ker (a : S) : q a = 0 ↔ ∃ b : S, i a = t • i b := by
    rw [show q = Ideal.Quotient.mk I from rfl,Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hy
      exact ⟨b,by rw [map_add,(ki _).mpr hz,zero_add,← map_smul]; rfl⟩
    rintro ⟨b,e⟩
    have m : a-t*b ∈ P := (ki _).mp (by rw [map_sub,e,← map_smul]; exact sub_self _)
    exact Submodule.mem_sup.mpr ⟨_,m,_,Ideal.mem_span_singleton.mpr
      (dvd_mul_right t b),sub_add_cancel _ _⟩
  have lift (w : K) : ∃ n : N, ∃ a : S, p n = w.val ∧ t • n = i a := by
    obtain ⟨n,hn⟩ := sp w.val
    have e : p (t • n) = 0 := (map_smul p t n).trans (by rw [hn]; exact w.property)
    obtain ⟨a,ha⟩ := (ep _).mp e
    exact ⟨n,a,hn,ha.symm⟩
  choose n a hn ha using lift
  have unique (w : K) (m : N) (b : S) (h : p m = w.val) (e : t • m = i b) :
      q (a w) = q b := by
    obtain ⟨c,hc⟩ := (ep (n w - m)).mp (by rw [map_sub,hn,h,sub_self])
    rw [← sub_eq_zero,← map_sub,ker]
    exact ⟨c,by rw [map_sub,hc,smul_sub,ha,e]⟩
  let δ : K →ₗ[S] S ⧸ I :=
    { toFun := fun w => q (a w)
      map_add' := by
        intro x y
        rw [← map_add]
        exact unique _ (n x+n y) _ (by rw [map_add,hn,hn]; rfl)
          (by rw [smul_add,ha,ha,map_add])
      map_smul' := by
        intro c x
        change q (a (c • x)) = c • q (a x)
        rw [show c • q (a x) = q (c • a x) from (I.mkQ.map_smul c (a x)).symm]
        exact unique _ (c • n x) _ (by rw [map_smul,hn]; rfl)
          (by rw [smul_comm t c,ha,map_smul]) }
  let u := I.liftQ (j.comp i) (by
    intro b hb
    obtain ⟨c,hc⟩ := (ker b).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
    exact (ej (i b)).mpr ⟨i c,hc.symm⟩)
  have vpre (y : L) : ∃ z, j z = y := sj y
  choose pre hpre using vpre
  have vuniq (y : L) (z : N) (hz : j z = y) : C.mkQ (p (pre y)) = C.mkQ (p z) := by
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ,← map_sub]
    obtain ⟨w,hw⟩ := (ej (pre y-z)).mp (by rw [map_sub,hpre,hz,sub_self])
    exact ⟨p w,by rw [← hw]; exact (map_smul p t w).symm⟩
  let v : L →ₗ[S] W ⧸ C :=
    { toFun := fun y => C.mkQ (p (pre y))
      map_add' := by
        intro x y
        rw [← map_add,← map_add]
        exact vuniq _ _ (by rw [map_add,hpre,hpre])
      map_smul' := by
        intro c x
        change C.mkQ (p (pre (c • x))) = c • C.mkQ (p (pre x))
        rw [← map_smul,← map_smul]
        exact vuniq _ _ (by rw [map_smul,hpre]) }
  have ueq (x : S) : u (q x) = j (i x) := rfl
  have veq (x : N) : v (j x) = C.mkQ (p x) := vuniq _ x rfl
  refine ⟨δ,u,v,unique,ueq,veq,?_,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero δ).mpr
    intro w e
    obtain ⟨b,hb⟩ := (ker (a w)).mp e
    have eq : n w = i b := nt ((ha w).trans hb)
    apply Subtype.ext
    rw [← hn,eq]
    exact (ep _).mpr ⟨b,rfl⟩
  · intro y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change u (q b) = 0 ↔ _
    constructor
    · rw [ueq]
      intro h
      obtain ⟨w,hw⟩ := (ej _).mp h
      have m : p w ∈ K := (map_smul p t w).symm.trans
        ((congrArg p hw).trans ((ep _).mpr ⟨b,rfl⟩))
      exact ⟨⟨p w,m⟩,unique _ w b rfl hw⟩
    rintro ⟨w,hw⟩
    rw [← hw]
    change u (q (a w)) = 0
    rw [ueq]
    exact (ej _).mpr ⟨n w,ha w⟩
  · intro y
    obtain ⟨z,rfl⟩ := sj y
    constructor
    · rw [veq,← LinearMap.mem_ker,Submodule.ker_mkQ]
      rintro ⟨w,hw⟩
      obtain ⟨d,rfl⟩ := sp w
      have m : p (z-t • d) = 0 := by
        rw [map_sub,map_smul]
        exact sub_eq_zero.mpr hw.symm
      obtain ⟨b,hb⟩ := (ep _).mp m
      exact ⟨q b,by rw [ueq,hb,map_sub,(ej (t • d)).mpr ⟨d,rfl⟩,sub_zero]⟩
    rintro ⟨y,e⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← e]
    change v (u (q b)) = 0
    rw [ueq,veq,(ep _).mpr ⟨b,rfl⟩,map_zero]
  intro y
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective C y
  obtain ⟨z,rfl⟩ := sp w
  exact ⟨j z,veq z⟩

theorem compareLength (P : Ideal S) (t : S) (i : S →ₗ[S] N) (p : N →ₗ[S] W)
    (ki : ∀ a, i a = 0 ↔ a ∈ P) (ep : Function.Exact i p)
    (sp : Function.Surjective p) (nt : Function.Injective (times t N))
    (j : N →ₗ[S] L) (ej : Function.Exact (times t N) j) (sj : Function.Surjective j)
    (fin : Module.length S W ≠ ⊤) :
    Module.length S (S ⧸ (P ⊔ Ideal.span {t})) = Module.length S L := by
  obtain ⟨δ,u,v,_,_,_,idelta,ex,ey,sv⟩ := defectExact P t i p ki ep sp nt j ej sj
  have second : Module.length S L = Module.length S (LinearMap.range u) +
      Module.length S (W ⧸ LinearMap.range (times t W)) := by
    apply Module.length_eq_add_of_exact (LinearMap.range u).subtype v Subtype.val_injective sv
    intro y
    rw [ey y]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩
  rw [middleLength δ u idelta ex,defectLength t W fin,second,add_comm]
end Defect

/-! The two split line charts. Each quotient has a finite presentation
    in coordinates of the residue layers. No equality of ranks is a field. -/
section Branch
variable {S : Type} [CommRing S]

/-- A finite module M over the original local ring, presented by a surjection
    from N with kernel t N. The quotient by the common ideal is D and the
    remaining kernel has m composition factors over S. -/
def Reduction {N D : Type} [AddCommGroup N] [Module S N] [AddCommGroup D] [Module S D]
    (t : S) (m : ℕ) (k : N →ₗ[S] D) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module S M) (j : N →ₗ[S] M) (p : M →ₗ[S] D),
    Function.Exact (times t N) j ∧ Function.Surjective j ∧
    p.comp j = k ∧ Module.length S (LinearMap.ker p) = m

/-- Use one overmodule and one common quotient for both equations.
    For the normalization k is reduction modulo the sum of the two ideals. -/
def Branches (P : Ideal S) (a b : S) (m n : ℕ) : Prop :=
  ∃ (N W D : Type) (_ : AddCommGroup N) (_ : Module S N)
    (_ : AddCommGroup W) (_ : Module S W) (_ : AddCommGroup D) (_ : Module S D)
    (i : S →ₗ[S] N) (p : N →ₗ[S] W) (k : N →ₗ[S] D),
    (∀ t, i t = 0 ↔ t ∈ P) ∧ Function.Exact i p ∧ Function.Surjective p ∧
    Module.length S W ≠ ⊤ ∧ Function.Surjective k ∧
    Function.Injective (times a N) ∧ Function.Injective (times b N) ∧
    Reduction a m k ∧ Reduction b n k

theorem reduceLength {N W D : Type} [AddCommGroup N] [Module S N]
    [AddCommGroup W] [Module S W] [AddCommGroup D] [Module S D]
    (P : Ideal S) (i : S →ₗ[S] N) (p : N →ₗ[S] W) (k : N →ₗ[S] D)
    (ki : ∀ t, i t = 0 ↔ t ∈ P) (ep : Function.Exact i p) (sp : Function.Surjective p)
    (fw : Module.length S W ≠ ⊤) (sk : Function.Surjective k)
    {a : S} {m : ℕ} (an : Function.Injective (times a N)) (red : Reduction a m k) :
    Module.length S (S ⧸ (P ⊔ Ideal.span {a})) = m + Module.length S D := by
  obtain ⟨M,_,_,j,v,ej,sj,fact,num⟩ := red
  have onto : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := sk y
    exact ⟨j x,DFunLike.congr_fun fact x⟩
  rw [compareLength P a i p ki ep sp an j ej sj fw,← num]
  apply Module.length_eq_add_of_exact (LinearMap.ker v).subtype v Subtype.val_injective onto
  intro y
  exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,by rintro ⟨w,rfl⟩; exact w.property⟩
end Branch

theorem orderBranches (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {a b : O x} (na : genericRead C x hx a ≠ 0) (_nb : genericRead C x hx b ≠ 0)
    {m n : ℕ} (br : Branches (branch C x) a b m n) :
    ord C x a + n = ord C x b + m := by
  obtain ⟨N,W,D,_,_,_,_,_,_,i,p,k,ki,ep,sp,fw,sk,an,bn,u,v⟩ := br
  have e := reduceLength _ i p k ki ep sp fw sk an u
  have g := reduceLength _ i p k ki ep sp fw sk bn v
  have fD : Module.length (O x) D ≠ ⊤ := by
    have fin := finiteOrder C x hx (mt (readZero C x hx a).mpr na)
    rw [e] at fin
    intro h
    exact fin (by rw [h,add_top])
  unfold ord
  rw [e,g,ENat.toNat_add (by simp) fD,ENat.toNat_add (by simp) fD,
    ENat.toNat_natCast,ENat.toNat_natCast]
  omega

def layers (Y : Seat59.Fixed f) (m : Y.G.X → ℕ) (x : Y.G.X) := m x * residueDegree Y x

/-- Coordinates of a free direct image on a split affine chart, modulo its
    coordinate. Each residue composition factor contributes its full degree. -/
def Chart (Y : Seat59.Fixed f) (d : ℕ) (m : Y.G.X → ℕ) : Prop :=
  ∃ s : Finset Y.G.X, Function.support m ⊆ ↑s ∧
    ∃ g : (Fin d → Polynomial ℚ) →ₗ[ℚ]
        (∀ x : ↥s, Fin (m x.val) → Fin (residueDegree Y x.val) → ℚ),
      Function.Surjective g ∧ ∀ p, g p = 0 ↔ ∀ i, Polynomial.X ∣ p i

open Polynomial in
theorem chartDegree (Y : Seat59.Fixed f) {d : ℕ} {m : Y.G.X → ℕ} (ch : Chart Y d m) :
    (Function.support (layers Y m)).Finite ∧ ∑ᶠ x, layers Y m x = d := by
  obtain ⟨s,supp,g,sur,ker⟩ := ch
  have sub : Function.support (layers Y m) ⊆ (s : Set Y.G.X) := by
    intro x hx
    exact supp (show m x ≠ 0 from fun h => hx (by rw [layers,h,zero_mul]))
  let c : (Fin d → ℚ) →ₗ[ℚ] (Fin d → Polynomial ℚ) :=
    { toFun := fun a i => Polynomial.C (a i)
      map_add' := by intros; ext i : 1; simp
      map_smul' := by intros; ext i : 1; simp [Algebra.smul_def] }
  have inj : Function.Injective (g.comp c) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    funext i
    have h := X_dvd_iff.mp ((ker (c a)).mp ha i)
    simpa [c] using h
  have onto : Function.Surjective (g.comp c) := by
    intro y
    obtain ⟨p,rfl⟩ := sur y
    refine ⟨fun i => (p i).coeff 0,?_⟩
    rw [LinearMap.comp_apply,← sub_eq_zero,← map_sub,ker]
    intro i
    rw [X_dvd_iff]
    simp [c]
  have eq := (LinearEquiv.ofBijective (g.comp c) ⟨inj,onto⟩).finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi_fintype,Module.finrank_self,mul_one,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at eq
  refine ⟨s.finite_toSet.subset sub,?_⟩
  rw [finsum_eq_sum_of_support_subset _ sub]
  exact (Finset.sum_attach s (layers Y m)).symm.trans eq.symm

/-- Formal local and affine presentations needed only for nonconstant r.
    The two charts have the same generic rank. -/
def FiniteLine (C : Divisor Y) (r : ResidueField (O C.val)) : Prop :=
  ∃ (d : ℕ) (m n : Y.G.X → ℕ), 0 < d ∧ Chart Y d m ∧ Chart Y d n ∧
    (∀ x, ¬ x ≤ C.val → m x = 0 ∧ n x = 0) ∧
    ∀ (x : Y.G.X) (hx : x ≤ C.val) (a b : O x),
      genericRead C x hx a ≠ 0 → genericRead C x hx b ≠ 0 →
      genericRead C x hx a = r * genericRead C x hx b →
      Branches (branch C x) a b (m x) (n x)

def ChartsAt (C : Divisor Y) : Prop :=
  ∀ r : ResidueField (O C.val), r ≠ 0 → Transcendental ℚ r → FiniteLine C r

theorem weightEq (C : Divisor Y) (A : Effective Y) (x : Y.G.X) {a : O x}
    (e : lineIdeal A x = Ideal.span {a}) :
    weight C A x = ord C x a * residueDegree Y x := by
  unfold weight mass cut ord
  rw [e]

theorem outside (C : Divisor Y) (A : Effective Y) (x : Y.G.X) (h : ¬ x ≤ C.val) :
    weight C A x = 0 := by
  unfold weight mass cut
  rw [branch,dite_eq_right h,top_sup_eq,Module.length_eq_zero]
  simp

theorem properOfCharts (C : Divisor Y) (ch : ChartsAt C) : ProperTrace C := by
  intro A B ha hb s
  obtain ⟨r,nr,atx⟩ := restrictShift C A B ha hb s
  obtain ⟨_,fa,wa⟩ := weightedData C A ha
  obtain ⟨_,fb,wb⟩ := weightedData C B hb
  rw [wa,wb]
  by_cases alg : IsAlgebraic ℚ r
  · have eq : weight C A = weight C B := by
      funext x
      by_cases hx : x ≤ C.val
      · obtain ⟨a,b,ea,eb,na,nb,e⟩ := atx x hx
        rw [weightEq C A x ea,weightEq C B x eb,algebraicOrder C x hx nr alg na nb e]
      rw [outside C A x hx,outside C B x hx]
    rw [eq]
  obtain ⟨d,m,n,_,z,p,off,onC⟩ := ch r nr alg
  obtain ⟨fm,sm⟩ := chartDegree Y z
  obtain ⟨fn,sn⟩ := chartDegree Y p
  have eq : (fun x => weight C A x + layers Y n x) =
      (fun x => weight C B x + layers Y m x) := by
    funext x
    by_cases hx : x ≤ C.val
    · obtain ⟨a,b,ea,eb,na,nb,e⟩ := atx x hx
      rw [weightEq C A x ea,weightEq C B x eb,layers,layers,← add_mul,← add_mul,
        orderBranches C x hx na nb (onC x hx a b na nb e)]
    rw [outside C A x hx,outside C B x hx,layers,layers,(off x hx).1,(off x hx).2]
  have total := congrArg finsum eq
  rw [finsum_add_distrib fa fn,finsum_add_distrib fb fm,sn,sm] at total
  exact congrArg Nat.cast (Nat.add_right_cancel total)

/-! Integrating the difference law. The resulting nonnegative indices
    certify the formal surface axioms. There is no identification with
    geometric cohomology in this construction. -/
def linearTerm (l : Divisor Y → ℤ) (D : Effective Y) : ℤ :=
  D.sum fun C n => (n : ℤ) * l C

theorem linearStep (l : Divisor Y → ℤ) (D : Effective Y) (C : Divisor Y) :
    linearTerm l (D + unitCurve C) = linearTerm l D + l C := by
  unfold linearTerm unitCurve
  rw [Finsupp.sum_add_index',Finsupp.sum_single_index (by simp)]
  · simp
  · simp
  intro i a b
  simp [add_mul]

def twice (e b : Divisor Y → ℤ) (D : Effective Y) : ℤ :=
  dot e D D + linearTerm (fun C => 2*b C + e C) D

theorem twiceStep (e b : Divisor Y → ℤ) (D : Effective Y) (C : Divisor Y) :
    twice e b (D + unitCurve C) = twice e b D +
      2 * (b C + dot e (D + unitCurve C) (unitCurve C)) := by
  have diag : dot e (unitCurve C) (unitCurve C) = e C := by simp [unitCurve,dot,entry]
  unfold twice
  simp only [linearStep,map_add,AddMonoidHom.add_apply,R27Intersection68.symm e (unitCurve C) D,diag]
  ring

theorem parity (e b : Divisor Y → ℤ) (D : Effective Y) :
    2 * (twice e b D / 2) = twice e b D := by
  induction D using byCurve with
  | zero => simp [twice,linearTerm]
  | step D C ih => rw [twiceStep]; omega

/-- One linear loss on the whole effective monoid. Neither higher
    cohomology nor an Euler recurrence appears in this lower bound. -/
def Envelope (e : Divisor Y → ℤ) : Prop :=
  ∃ (l : Divisor Y → ℤ) (u : ℕ), ∀ D : Effective Y,
    dot e D D + linearTerm l D ≤ 2 * (Module.finrank ℚ (sections D) : ℤ) + 2*u

theorem roundDown {e : Divisor Y → ℤ} (en : Envelope e) :
    ∃ (b : Divisor Y → ℤ) (u : ℕ), ∀ D : Effective Y,
      twice e b D / 2 ≤ (Module.finrank ℚ (sections D) : ℤ) + u := by
  obtain ⟨l,u,le⟩ := en
  let b (C : Divisor Y) := (l C - e C) / 2
  refine ⟨b,u,fun D => ?_⟩
  have low : linearTerm (fun C => 2*b C + e C) D ≤ linearTerm l D := by
    induction D using byCurve with
    | zero => simp [linearTerm]
    | step A C ih =>
      rw [linearStep,linearStep]
      exact add_le_add ih (by dsimp [b]; omega)
  have := le D
  unfold twice
  omega

theorem surfaceOfEnvelope {e : Divisor Y → ℤ} (he : Balanced e) (en : Envelope e) :
    ∃ (b : Divisor Y → ℤ) (F : SurfaceIndex (index b e he)),
      (∀ C, (index b e he).chi C 0 = b C) ∧
      (∀ D, 2 * chi F D = twice e b D) ∧ (∀ D, F.h2 D = F.h2 0) := by
  obtain ⟨b,u,low⟩ := roundDown en
  let r (D : Effective Y) := ((Module.finrank ℚ (sections D) : ℤ) + u - twice e b D / 2).toNat
  have val (D : Effective Y) : 2 * euler r (fun _ => u) D = twice e b D := by
    have := low D
    have := parity e b D
    simp only [euler,r]
    omega
  have step (D : Effective Y) (C : Divisor Y) :
      euler r (fun _ => u) (D+unitCurve C) - euler r (fun _ => u) D =
        (index b e he).chi C (D+unitCurve C) := by
    have z := val (D+unitCurve C)
    rw [twiceStep] at z
    have := val D
    change _ = b C + dot e (D+unitCurve C) (unitCurve C)
    omega
  exact ⟨b,⟨r,fun _ => u,step,fun _ _ => le_rfl⟩,fun C => by simp [index],val,fun _ => rfl⟩

theorem exactEuler {H : CurveIndex Y} (F : SurfaceIndex H) (D : Effective Y) :
    2 * (chi F D - chi F 0) = twice (selfDegree H) (fun C => H.chi C 0) D := by
  induction D using byCurve with
  | zero => simp [twice,linearTerm]
  | step D C ih =>
    have s : chi F (D+unitCurve C) - chi F D = H.chi C (D+unitCurve C) := F.restriction _ _
    have c := curveDegree H C 0 (D+unitCurve C)
    rw [zero_add] at c
    rw [twiceStep]
    omega

theorem envelopeOfSurface {H : CurveIndex Y} (F : SurfaceIndex H) :
    Envelope (selfDegree H) := by
  refine ⟨fun C => 2 * H.chi C 0 + selfDegree H C,F.h2 0 + (chi F 0).natAbs,fun D => ?_⟩
  change twice (selfDegree H) (fun C => H.chi C 0) D ≤ _
  rw [← exactEuler F]
  have bound : chi F D ≤ (Module.finrank ℚ (sections D) : ℤ) + F.h2 0 := by
    have := topBound F D
    unfold chi euler
    omega
  omega

theorem uniqueBalance {e g : Divisor Y → ℤ} (he : Balanced e) (hg : Balanced g) : e = g := by
  funext C
  obtain ⟨M,N,hm,hn,h⟩ := move C
  have eq := (he _ _ h C).trans (hg _ _ h C).symm
  simpa [diff,unitCurve,hm,hn] using eq

theorem indicesIff :
    (∃ H : CurveIndex Y, Nonempty (SurfaceIndex H)) ↔
    (∀ C : Divisor Y, ProperTrace C) ∧ (∀ e : Divisor Y → ℤ, Balanced e → Envelope e) := by
  constructor
  · rintro ⟨H,⟨F⟩⟩
    have hb : Balanced (selfDegree H) := fun _ _ s => balance H s
    refine ⟨fun C U V hu hv s => ?_,fun e he => (uniqueBalance hb he) ▸ envelopeOfSurface F⟩
    have eq := hb U V s C
    rw [diff,hu,hv,gap] at eq
    simp at eq
    omega
  rintro ⟨t,en⟩
  obtain ⟨e,h⟩ := simultaneousCriterion.mp t
  have he : Balanced e := fun A B s => (h A B s).1
  obtain ⟨b,F,_⟩ := surfaceOfEnvelope he (en e he)
  exact ⟨index b e he,⟨F⟩⟩

/-- A single curve index with its prescribed constants, a compatible surface
    index, and the exact same diagonal for every section pair and every n. -/
theorem assembled (t : ∀ C : Divisor Y, ProperTrace C)
    (en : ∀ e : Divisor Y → ℤ, Balanced e → Envelope e) :
    ∃ H : CurveIndex Y, Nonempty (SurfaceIndex H) ∧
    (∀ A B : Effective Y, Shift A B →
      (∀ C, diff A B C * selfDegree H C = gap A B C) ∧
      Reciprocity A B ∧ diagonal A B (selfDegree H) = selfDegree H) ∧
    ∀ p : R27Transverse67.Pair Y,
      Estimate (members p).first (selfDegree H) ∧ Numerical p := by
  obtain ⟨e,h⟩ := simultaneousCriterion.mp t
  have he : Balanced e := fun A B s => (h A B s).1
  obtain ⟨b,F,_⟩ := surfaceOfEnvelope he (en e he)
  let H := index b e he
  have eq : selfDegree H = e := selfIndex b e he
  refine ⟨H,⟨F⟩,by rw [eq]; exact h,fun p => ?_⟩
  have est : Estimate (members p).first (selfDegree H) := estimate F _
  obtain ⟨_,dv,di⟩ := h _ _ (pairShift p)
  rw [eq] at est ⊢
  exact ⟨est,dv,e,by rw [di]; exact est⟩

def LineWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ C : Divisor Y, ChartsAt C

def RankWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ e : Divisor Y → ℤ, Balanced e → Envelope e

theorem fromLine (tails : Tails) (line : LineWork tails) :
    Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ C : Divisor Y, ProperTrace C := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb C
  exact properOfCharts C (line s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb C)

theorem cohomology (tails : Tails) (line : LineWork tails) (ranks : RankWork tails) :
    R27Balance69.Cohomology tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb
  exact indicesIff.mpr
    ⟨fromLine tails line s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb,
     ranks s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb⟩

theorem uniform (tails : Tails) (line : LineWork tails) (ranks : RankWork tails) :
    Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
      ∃ H : CurveIndex Y, Nonempty (SurfaceIndex H) ∧
      (∀ A B : Effective Y, Shift A B →
        (∀ C, diff A B C * selfDegree H C = gap A B C) ∧
        Reciprocity A B ∧ diagonal A B (selfDegree H) = selfDegree H) ∧
      ∀ p : R27Transverse67.Pair Y,
        Estimate (members p).first (selfDegree H) ∧ Numerical p := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb
  exact assembled
    (fromLine tails line s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb)
    (ranks s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb)

theorem numbers (tails : Tails) (line : LineWork tails) (ranks : RankWork tails) :
    NumericalWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p
  obtain ⟨_,_,_,h⟩ :=
    uniform tails line ranks s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb
  exact (h p).2

theorem strongestSelected (line : LineWork R27Transverse67.tails67)
    (ranks : RankWork R27Transverse67.tails67)
    (w : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Intersection68.strongestSelected (numbers _ line ranks) (R27Balance69.connected _ w)
    payment tv planes

/-! Realization of the local presentation on the integral closure in
    the *actual* residue field of the generic point of C. -/
section Normalization

variable {S F : Type} [CommRing S] [Field F] [Algebra S F]

theorem finiteTorsion {W : Type} [AddCommGroup W] [Module S W] [Module.Finite S W]
    (small : ∀ w : W, ∃ I : Ideal S, Module.length S (S ⧸ I) ≠ ⊤ ∧
      ∀ s ∈ I, s • w = 0) : Module.length S W ≠ ⊤ := by
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := S) (M := W))
  choose I fin zero using fun w : ↥s => small w.val
  let g (w : ↥s) := (I w).liftQ (LinearMap.toSpanSingleton S W w.val)
    (fun a h => zero w a h)
  let V := ∀ w : ↥s, S ⧸ I w
  let Φ : V →ₗ[S] W := ∑ w : ↥s, (g w).comp (LinearMap.proj w)
  have sur : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    intro w hw
    let j : ↥s := ⟨w,hw⟩
    let e : V := Pi.single j (Ideal.Quotient.mk (I j) 1)
    refine ⟨e,?_⟩
    unfold Φ
    rw [LinearMap.sum_apply,Finset.sum_eq_single j]
    · change g j (e j) = w
      rw [show e j = Ideal.Quotient.mk (I j) 1 from Pi.single_eq_same ..]
      change (1 : S) • w = w
      exact one_smul _ _
    · intro i _ ne
      change g i (e i) = 0
      rw [show e i = 0 from Pi.single_eq_of_ne ne _,map_zero]
    simp
  have bound := Module.length_le_of_surjective Φ sur
  have ok : Module.length S V ≠ ⊤ := by
    unfold V
    rw [Module.length_pi_of_fintype]
    exact ENat.sum_ne_top.mpr (fun i _ => fin i)
  exact ne_top_of_le_ne_top ok bound

/-- Denominator ideal inside the overring. For v(r)>0 this has
    colength v(r) in the corresponding DVR, and otherwise colength zero. -/
def divisible (A : Subalgebra S F) (r : F) : Submodule S A where
  carrier := {x | ∃ y : A, x.val = r*y.val}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x z ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by change x.val+z.val = r * (u.val + v.val); rw [hu,hv,mul_add]⟩
  smul_mem' := by
    rintro a x ⟨u,hu⟩
    exact ⟨a • u,by
      change a • x.val = r * (a • u.val)
      rw [hu,mul_smul_comm]⟩

theorem reductionReal (A : Subalgebra S F) {r : F} {a b : S}
    (rel : algebraMap S F a = r * algebraMap S F b) (nb : algebraMap S F b ≠ 0)
    (fin : Module.length S (A ⧸ LinearMap.range (times a A)) ≠ ⊤) :
    Reduction a (Module.length S (A ⧸ divisible A r)).toNat
      (LinearMap.range (times a A) ⊔ LinearMap.range (times b A)).mkQ := by
  let I := LinearMap.range (times a A)
  let J := I ⊔ LinearMap.range (times b A)
  let p : (A ⧸ I) →ₗ[S] (A ⧸ J) := I.liftQ J.mkQ (by
    rw [Submodule.ker_mkQ]; exact le_sup_left)
  let m := I.mkQ.comp (times b A)
  have ker : m.ker = divisible A r := by
    ext x
    rw [LinearMap.mem_ker,show m x = I.mkQ (b • x) from rfl,
      ← LinearMap.mem_ker,Submodule.ker_mkQ]
    change (∃ y : A, a • y = b • x) ↔ ∃ y : A, x.val = r*y.val
    apply exists_congr
    intro y
    rw [← Subtype.val_inj]
    change a • y.val = b • x.val ↔ _
    rw [Algebra.smul_def,Algebra.smul_def,rel,mul_comm r,mul_assoc]
    exact ⟨fun h => (mul_left_cancel₀ nb h).symm,fun h => by rw [h]⟩
  have image : m.range = p.ker := by
    ext z
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective I z
    rw [LinearMap.mem_ker,show p (I.mkQ x) = J.mkQ x from rfl,← LinearMap.mem_ker,
      Submodule.ker_mkQ]
    constructor
    · rintro ⟨y,e⟩
      have h : x - b • y ∈ I := by
        rw [← Submodule.ker_mkQ I,LinearMap.mem_ker,map_sub]
        exact sub_eq_zero.mpr e.symm
      exact Submodule.mem_sup.mpr ⟨_,h,_,⟨y,rfl⟩,sub_add_cancel _ _⟩
    intro h
    obtain ⟨u,hu,v,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    have h₀ : I.mkQ u = 0 := by rw [← LinearMap.mem_ker,Submodule.ker_mkQ]; exact hu
    exact ⟨y,by rw [map_add,h₀,zero_add]; rfl⟩
  have eq : Module.length S (A ⧸ divisible A r) = Module.length S (LinearMap.ker p) := by
    rw [← ker,← image]
    exact le_antisymm
      (Module.length_le_of_surjective _ m.quotKerEquivRange.symm.surjective)
      (Module.length_le_of_surjective _ m.quotKerEquivRange.surjective)
  have small : Module.length S (LinearMap.ker p) ≠ ⊤ :=
    ne_top_of_le_ne_top fin (Module.length_le_of_injective (LinearMap.ker p).subtype
      Subtype.val_injective)
  refine ⟨A ⧸ I,inferInstance,inferInstance,I.mkQ,p,?_,Submodule.mkQ_surjective _,rfl,?_⟩
  · intro x
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact Iff.rfl
  rw [eq,ENat.natCast_toNat small]

end Normalization

/-- The algebra is defined by specialization and residue, not by a chosen
    parametrization of the curve. -/
abbrev stalkAction (C : Divisor Y) (x : Y.G.X) (h : x ≤ C.val) :=
  (genericRead C x h).toAlgebra

abbrev normalization (C : Divisor Y) (x : Y.G.X) (h : x ≤ C.val) :
    let _ := stalkAction C x h
    Subalgebra (O x) (ResidueField (O C.val)) :=
  let _ := stalkAction C x h
  integralClosure (O x) (ResidueField (O C.val))

def normalizedOrder (C : Divisor Y) (r : ResidueField (O C.val)) (x : Y.G.X) : ℕ :=
  if h : x ≤ C.val then
    let _ := stalkAction C x h
    let A := normalization C x h
    (Module.length (O x) (A ⧸ divisible A r)).toNat
  else 0

def FiniteNormalization (C : Divisor Y) : Prop :=
  ∀ (x : Y.G.X) (h : x ≤ C.val),
    let _ := stalkAction C x h
    Module.Finite (O x) (normalization C x h)

theorem finiteDefect (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val) (fn : FiniteNormalization C) :
    let _ := stalkAction C x hx
    let A := normalization C x hx
    Module.length (O x) (A ⧸ LinearMap.range (Algebra.linearMap (O x) A)) ≠ ⊤ := by
  intro alg A
  have : Module.Finite (O x) A := fn x hx
  let i := Algebra.linearMap (O x) A
  let q := i.range.mkQ
  apply finiteTorsion
  intro w
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective i.range w
  obtain ⟨v,hv⟩ := IsLocalRing.residue_surjective (R := O C.val) z.val
  obtain ⟨a,d,u,e⟩ := (atBranch x C hx).2 v
  have eq : d • z = i a := by
    apply Subtype.ext
    change genericRead C x hx d * z.val = genericRead C x hx a
    rw [← hv,mul_comm]
    exact (map_mul (IsLocalRing.residue (O C.val)) v (specialize x C hx d)).symm.trans
      (congrArg (IsLocalRing.residue (O C.val)) e)
  refine ⟨branch C x ⊔ Ideal.span {d},finiteOrder C x hx (((atBranch x C hx).1 d).mp u),?_⟩
  intro t ht
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hc
  have bz : b • z = 0 := by
    apply Subtype.ext
    change genericRead C x hx b * z.val = 0
    rw [(readZero C x hx b).mpr hb,zero_mul]
  rw [← map_smul,add_smul,bz,zero_add,mul_comm d,mul_smul,eq,← map_smul,
    ← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨_,rfl⟩

theorem normalizedBranches (C : Divisor Y) (fn : FiniteNormalization C)
    (r : ResidueField (O C.val)) (nr : r ≠ 0) (x : Y.G.X) (hx : x ≤ C.val)
    (a b : O x) (na : genericRead C x hx a ≠ 0) (nb : genericRead C x hx b ≠ 0)
    (rel : genericRead C x hx a = r * genericRead C x hx b) :
    Branches (branch C x) a b (normalizedOrder C r x) (normalizedOrder C r⁻¹ x) := by
  let _ := stalkAction C x hx
  let A := normalization C x hx
  let i := Algebra.linearMap (O x) A
  let I (t : O x) := LinearMap.range (times t A)
  let J := I a ⊔ I b
  have inj (t : O x) (nt : genericRead C x hx t ≠ 0) : Function.Injective (times t A) := by
    intro u v h
    apply Subtype.ext
    exact mul_left_cancel₀ nt (congrArg Subtype.val h)
  have ki (t : O x) : i t = 0 ↔ t ∈ branch C x := by
    rw [← Subtype.val_inj]
    exact readZero C x hx t
  have exactQ {V : Type} [AddCommGroup V] [Module (O x) V] (m : V →ₗ[O x] A) :
      Function.Exact m m.range.mkQ := by
    intro z
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact Iff.rfl
  have len (t : O x) (nt : genericRead C x hx t ≠ 0) :
      Module.length (O x) (A ⧸ I t) ≠ ⊤ := by
    rw [← compareLength (branch C x) t i i.range.mkQ ki (exactQ i) (Submodule.mkQ_surjective _)
      (inj t nt) (I t).mkQ (exactQ (times t A)) (Submodule.mkQ_surjective _)
      (finiteDefect C x hx fn)]
    exact finiteOrder C x hx (mt (readZero C x hx t).mpr nt)
  rw [normalizedOrder,dite_eq_left hx,normalizedOrder,dite_eq_left hx]
  refine ⟨A,A ⧸ i.range,A ⧸ J,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,i,i.range.mkQ,J.mkQ,ki,exactQ i,Submodule.mkQ_surjective _,
    finiteDefect C x hx fn,Submodule.mkQ_surjective _,inj a na,inj b nb,?_,?_⟩
  · exact reductionReal A (a := a) (b := b) (r := r) rel nb (len a na)
  change Reduction b _ (I a ⊔ I b).mkQ
  rw [sup_comm]
  exact reductionReal A (a := b) (b := a) (r := r⁻¹)
    (by change genericRead C x hx b = r⁻¹ * genericRead C x hx a; rw [rel,inv_mul_cancel_left₀ nr])
    na (len b nb)

def SplitFibres (C : Divisor Y) : Prop :=
  ∀ r : ResidueField (O C.val), r ≠ 0 → Transcendental ℚ r →
    ∃ d : ℕ, 0 < d ∧ Chart Y d (normalizedOrder C r) ∧ Chart Y d (normalizedOrder C r⁻¹)

theorem normalizedLine (C : Divisor Y) (fn : FiniteNormalization C) (split : SplitFibres C) :
    ChartsAt C := by
  intro r nr tr
  obtain ⟨d,pos,z,p⟩ := split r nr tr
  exact ⟨d,normalizedOrder C r,normalizedOrder C r⁻¹,pos,z,p,
    fun x h => by simp [normalizedOrder,h],normalizedBranches C fn r nr⟩

theorem normalizedTrace (C : Divisor Y) (fn : FiniteNormalization C) (split : SplitFibres C) :
    ProperTrace C := properOfCharts C (normalizedLine C fn split)

def NormalWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ C : Divisor Y, FiniteNormalization C ∧ SplitFibres C

theorem lineWork (tails : Tails) (h : NormalWork tails) : LineWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb C
  obtain ⟨fn,split⟩ := h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb C
  exact normalizedLine C fn split

theorem normalSelected (h : NormalWork R27Transverse67.tails67)
    (ranks : RankWork R27Transverse67.tails67)
    (w : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  strongestSelected (lineWork _ h) ranks w payment tv planes

/-! A test using two copies of the plane jet system, so that the
    triangular numbers never require division in the cost calculation. -/
def bill (δ : ℕ) (m : ℤ) := δ * (m.toNat * (m.toNat + 1))

def JetSystem (e : Divisor Y → ℤ) : Prop :=
  ∃ (k : ℕ) (δ : Fin k → ℕ) (m : Fin k → Effective Y →+ ℤ),
    (∀ i, 0 < δ i) ∧ ∀ D : Effective Y, ∃ d : ℕ,
      dot e D D = (d : ℤ)^2 - ∑ i, (δ i : ℤ) * (m i D)^2 ∧
      Module.Finite ℚ (sections D) ∧
      ∃ (J : (Fin ((d+1)*(d+2)) → ℚ) →ₗ[ℚ] (Fin (∑ i, bill (δ i) (m i D)) → ℚ))
        (L : LinearMap.ker J →ₗ[ℚ] (sections D × sections D)), Function.Injective L

theorem billBound (δ : ℕ) (z : ℤ) :
    (bill δ z : ℤ) ≤ δ * z^2 + δ * |z| := by
  unfold bill
  push_cast
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  by_cases h : 0 ≤ z
  · rw [Int.toNat_of_nonneg h,abs_of_nonneg h]
    exact le_of_eq (by ring)
  rw [Int.toNat_of_nonpos (by omega)]
  simp only [Nat.cast_zero,zero_mul]
  exact add_nonneg (sq_nonneg _) (abs_nonneg _)

theorem jetEnvelope {e : Divisor Y → ℤ} (data : JetSystem e) : Envelope e := by
  obtain ⟨k,δ,m,_,data⟩ := data
  let cost (D : Effective Y) := ∑ i, (δ i : ℤ) * |m i D|
  let l (C : Divisor Y) := -cost (unitCurve C)
  refine ⟨l,0,fun D => ?_⟩
  have loss : linearTerm l D ≤ -cost D := by
    induction D using byCurve with
    | zero => simp [linearTerm,cost]
    | step A C ih =>
      have sub : cost (A+unitCurve C) ≤ cost A + cost (unitCurve C) := by
        unfold cost
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [map_add,← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Int.natCast_nonneg _)
      rw [linearStep]
      change linearTerm l A + -cost (unitCurve C) ≤ _
      omega
  obtain ⟨d,sq,fd,J,L,inj⟩ := data D
  have total := J.finrank_range_add_finrank_ker
  have into := LinearMap.finrank_le_finrank_of_injective inj
  have size := Submodule.finrank_le (LinearMap.range J)
  rw [Module.finrank_prod] at into
  rw [Module.finrank_pi,Fintype.card_fin] at total size
  have dim : (d+1)*(d+2) ≤ (∑ i, bill (δ i) (m i D)) +
      2 * Module.finrank ℚ (sections D) := by omega
  zify at dim
  have all : (∑ i, (bill (δ i) (m i D) : ℤ)) ≤
      (∑ i, (δ i : ℤ) * (m i D)^2) + cost D := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => billBound _ _)
  rw [sq]
  push_cast at dim ⊢
  linarith [Int.natCast_nonneg d]

def JetWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ e : Divisor Y → ℤ, Balanced e → JetSystem e

theorem rankWork (tails : Tails) (h : JetWork tails) : RankWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  exact jetEnvelope (h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb e he)

theorem jetSelected (normal : NormalWork R27Transverse67.tails67)
    (jets : JetWork R27Transverse67.tails67)
    (w : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  normalSelected normal (rankWork _ jets) w payment tv planes

/-! Finiteness of the normalization used above. -/
section Affine
open scoped nonZeroDivisors

theorem finiteAffine (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  obtain ⟨n,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg ℚ B
  let P := MvPolynomial (Fin n) ℚ
  let _ : Algebra P B := g.toRingHom.toAlgebra
  have : Module.IsTorsionFree P B := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  have : Module.Finite P B := RingHom.finite_algebraMap.mp fg
  let F := FractionRing B
  let A := integralClosure B F
  have : IsIntegralClosure A P F := by
    refine ⟨Subtype.val_injective,fun {x} => ⟨fun h => ⟨⟨x,h.tower_top⟩,rfl⟩,?_⟩⟩
    rintro ⟨z,rfl⟩
    exact isIntegral_trans z.val (show IsIntegral B z.val from z.property)
  let _ : Algebra (FractionRing P) F := FractionRing.liftAlgebra P F
  have := FractionRing.isScalarTower_liftAlgebra P F
  have : Module.Finite P A := IsIntegralClosure.finite P (FractionRing P) F A
  exact Module.Finite.of_restrictScalars_finite P B A

theorem finiteOverField (B F : Type) [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] [Field F] [Algebra B F] [IsFractionRing B F] :
    Module.Finite B (integralClosure B F) := by
  let e := IsLocalization.algEquiv B⁰ (FractionRing B) F
  let h : integralClosure B (FractionRing B) →ₗ[B] integralClosure B F :=
    { toFun := fun x => ⟨e x.val,IsIntegral.map e x.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (e.toLinearMap.map_smul _ _) }
  have := finiteAffine B
  apply Module.Finite.of_surjective h
  intro x
  exact ⟨⟨e.symm x.val,IsIntegral.map e.symm x.property⟩,Subtype.ext (e.apply_symm_apply _)⟩

theorem finiteTransfer (A B F : Type) [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] [CommRing B] [IsDomain B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (inj : Function.Injective (algebraMap A B))
    [Field F] [Algebra B F] [IsFractionRing B F] :
    Module.Finite B (integralClosure B F) := by
  let _ : Algebra A F := ((algebraMap B F).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    ((IsFractionRing.injective B F).comp inj)
  have : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective B z
    obtain ⟨⟨u,d⟩,hd⟩ := IsLocalization.surj M a
    obtain ⟨⟨v,t⟩,ht⟩ := IsLocalization.surj M b
    have nd := ((IsLocalization.map_units B d).map (algebraMap B F)).ne_zero
    have nt := ((IsLocalization.map_units B t).map (algebraMap B F)).ne_zero
    change a * algebraMap A B d.val = algebraMap A B u at hd
    change b * algebraMap A B t.val = algebraMap A B v at ht
    refine ⟨u*t.val,v*d.val,?_⟩
    rw [← e,IsScalarTower.algebraMap_apply A B F,IsScalarTower.algebraMap_apply A B F,
      map_mul (algebraMap A B),map_mul (algebraMap A B),← hd,← ht]
    simp only [map_mul]
    rw [mul_assoc,mul_assoc,mul_comm (algebraMap B F (algebraMap A B t.val))]
    exact (mul_div_mul_right _ _ (mul_ne_zero nd nt)).symm
  let D := integralClosure B F
  let _ : Algebra A D := ((algebraMap B D).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  let i : integralClosure A F →ₗ[A] D :=
    { toFun := fun x => ⟨x.val,IsIntegral.tower_top (A := B) (show IsIntegral A x.val from x.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := finiteOverField A F
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A F)
  let V := Submodule.span B (↑(s.image i) : Set D)
  have all (a : integralClosure A F) : i a ∈ V := by
    have inc : (⊤ : Submodule A (integralClosure A F)) ≤
        Submodule.comap i (V.restrictScalars A) := by
      rw [← hs]
      apply Submodule.span_le.mpr
      intro x hx
      exact Submodule.subset_span (show i x ∈ (↑(s.image i) : Set D) from
        Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    exact inc (trivial : a ∈ (⊤ : Submodule A (integralClosure A F)))
  apply Module.Finite.of_fg_top
  refine ⟨s.image i,top_unique ?_⟩
  intro z _
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M z.val
    (show IsIntegral B z.val from z.property)
  have eq : algebraMap A B m.val • z = i ⟨_,hm⟩ := by
    apply Subtype.ext
    change algebraMap A B m.val • z.val = m.val • z.val
    rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply A B F]
  have mem : algebraMap A B m.val • z ∈ V := eq.symm ▸ all ⟨_,hm⟩
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units B m)
  have h := V.smul_mem u mem
  rw [smul_smul,mul_comm,hu,one_smul] at h
  exact h

theorem finiteLocalized (B F : Type) [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.EssFiniteType ℚ B] [Field F] [Algebra B F] [IsFractionRing B F] :
    Module.Finite B (integralClosure B F) := by
  obtain ⟨A,M,ft,loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra ℚ B).mp inferInstance
  exact finiteTransfer A B F M Subtype.val_injective

end Affine

theorem finiteNormalization (C : Divisor Y) : FiniteNormalization C := by
  intro x hx act
  let e := R27Smooth62.baseIso ℚ (Y.G.π x)
  let _ : Algebra ℚ (O x) := ((Y.G.π.stalkMap x).hom.comp e.hom.hom).toAlgebra
  have : Algebra.EssFiniteType ℚ (O x) :=
    (RingHom.FiniteType.of_surjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).surjective).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap Y.G.π x)
  let F := ResidueField (O C.val)
  let g : O x →ₐ[ℚ] F :=
    { genericRead C x hx with
      commutes' := fun z => DFunLike.congr_fun (RingHom.ext_rat ((genericRead C x hx).comp (algebraMap ℚ (O x))) (algebraMap ℚ F)) z }
  let B := g.range
  let _ : Algebra (O x) B := g.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower (O x) B F := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType ℚ B :=
    Algebra.EssFiniteType.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have : IsFractionRing B F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨v,rfl⟩ := IsLocalRing.residue_surjective (R := O C.val) z
    obtain ⟨a,d,u,eq⟩ := (atBranch x C hx).2 v
    refine ⟨g.rangeRestrict a,g.rangeRestrict d,(eq_div_iff
      (u.map (IsLocalRing.residue (O C.val))).ne_zero).mpr ?_⟩
    exact (map_mul _ _ _).symm.trans (congrArg (IsLocalRing.residue (O C.val)) eq)
  have : Module.Finite (O x) B := RingHom.finite_algebraMap.mp
    (RingHom.Finite.of_surjective _ g.rangeRestrict_surjective)
  have := finiteLocalized B F
  have : Module.Finite (O x) (integralClosure B F) := Module.Finite.trans B _
  have := Extension.regularSurface Y x
  let D := normalization C x hx
  let i : D →ₗ[O x] integralClosure B F :=
    { toFun := fun z => ⟨z.val,IsIntegral.tower_top (A := B)
        (show IsIntegral (O x) z.val from z.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective i (fun _ _ h => Subtype.ext (congrArg (fun z : integralClosure B F => z.val) h))

theorem splitTrace (C : Divisor Y) (s : SplitFibres C) : ProperTrace C :=
  normalizedTrace C (finiteNormalization C) s

def FibreWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ C : Divisor Y, SplitFibres C

theorem normalWork (tails : Tails) (h : FibreWork tails) : NormalWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb C
  exact ⟨finiteNormalization C,
    h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb C⟩

theorem fibreSelected (fibres : FibreWork R27Transverse67.tails67)
    (ranks : RankWork R27Transverse67.tails67)
    (w : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  normalSelected (normalWork _ fibres) ranks w payment tv planes

/-! Valuative description of the two affine fibres. A centre is taken
    on the original proper X. Its generic map is fixed before taking
    the valuative lift. -/

set_option maxHeartbeats 950000
section Centres
open R27Intersection68.Chart (specComp)
attribute [local instance high] ValuationRing.isLocalRing

theorem residueSpec (C : Divisor Y) (x : Y.G.X) (h : x ≤ C.val) :
    spMap (genericRead C x h) ≫ Y.G.X.fromSpecStalk x = Y.G.X.fromSpecResidueField C.val := by
  rw [genericRead,← specComp,Category.assoc]
  erw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Scheme.le_iff_specializes.mp h)]
  rfl

def Over (C : Divisor Y) (x : Y.G.X) (V : ValuationSubring (ResidueField (O C.val))) : Prop :=
  ∃ hx : x ≤ C.val, ∀ a, genericRead C x hx a ∈ V

theorem centre (C : Divisor Y) (V : ValuationSubring (ResidueField (O C.val)))
    (base : ∀ q : ℚ, algebraMap ℚ (ResidueField (O C.val)) q ∈ V) :
    ∃ x : Y.G.X, Over C x V := by
  let F := ResidueField (O C.val)
  let b := (algebraMap ℚ F).codRestrict V.toSubring base
  let g := Y.G.X.fromSpecResidueField C.val
  let sq : ValuativeCommSq Y.G.π := ⟨V,F,g,spMap b,⟨R27Smooth62.ratUnique _ _⟩⟩
  have hc := (inferInstance : IsProper Y.G.π).toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  let y : sp V ⟶ Y.G.X := sq.commSq.lift
  have he : spMap V.subtype ≫ y = g := sq.commSq.fac_left
  let x := y (IsLocalRing.closedPoint V)
  let l := (Scheme.stalkClosedPointTo y).hom
  have comp : spMap (V.subtype.comp l) ≫ Y.G.X.fromSpecStalk x = g := by
    erw [← specComp,Category.assoc]
    exact (congrArg (spMap V.subtype ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk y)).trans he
  have hx : x ≤ C.val := by
    rw [Scheme.le_iff_specializes]
    change C.val ∈ {z | z ⤳ x}
    rw [← Scheme.range_fromSpecStalk]
    let p := IsLocalRing.closedPoint F
    refine ⟨spMap (V.subtype.comp l) p,?_⟩
    exact (congrArg (fun u : sp F ⟶ Y.G.X => u p) comp).trans
      (Scheme.fromSpecResidueField_apply C.val p)
  have eq : V.subtype.comp l = genericRead C x hx := by
    have a := (cancel_mono (Y.G.X.fromSpecStalk x)).mp (comp.trans (residueSpec C x hx).symm)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective a)
  refine ⟨x,hx,fun t => ?_⟩
  rw [← eq]
  exact (l t).property

theorem uniqueCentre (C : Divisor Y) (V : ValuationSubring (ResidueField (O C.val)))
    (proper : V ≠ ⊤) {x y : Y.G.X} (u : Over C x V) (v : Over C y V) : x = y := by
  let F := ResidueField (O C.val)
  have point (z : Y.G.X) (h : Over C z V) :
      ∃ a : sp V ⟶ Y.G.X, spMap V.subtype ≫ a = Y.G.X.fromSpecResidueField C.val ∧
        a (IsLocalRing.closedPoint V) = z := by
    obtain ⟨hz,all⟩ := h
    let l := (genericRead C z hz).codRestrict V.toSubring all
    let a : sp V ⟶ Y.G.X := spMap l ≫ Y.G.X.fromSpecStalk z
    have e : spMap V.subtype ≫ a = Y.G.X.fromSpecResidueField C.val := by
      rw [show a = _ from rfl,← Category.assoc,specComp]
      exact residueSpec C z hz
    let w := a (IsLocalRing.closedPoint V)
    have le : z ≤ w := by
      rw [Scheme.le_iff_specializes]
      change w ∈ {b | b ⤳ z}
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨spMap l (IsLocalRing.closedPoint V),rfl⟩
    have lc : w ≤ C.val := by
      let p := spMap V.subtype (IsLocalRing.closedPoint F)
      have s : p ⤳ IsLocalRing.closedPoint V := IsLocalRing.specializes_closedPoint p
      have eq : a p = C.val :=
        (congrArg (fun b : sp F ⟶ Y.G.X => b (IsLocalRing.closedPoint F)) e).trans
          (Scheme.fromSpecResidueField_apply C.val _)
      exact Scheme.le_iff_specializes.mpr (eq ▸ s.map a.continuous)
    refine ⟨a,e,?_⟩
    change w = z
    by_contra ne
    have wc : w = C.val := by
      by_contra neq
      have h := Order.coheight_add_one_le (lt_of_le_not_ge lc (fun j => neq ((Scheme.le_iff_specializes.mp j).antisymm (Scheme.le_iff_specializes.mp lc)).eq))
      rw [R27Intersection68.height] at h
      have low : (1:ℕ∞)+1+1 ≤ 2 :=
        (add_le_add_left h 1).trans ((Order.coheight_add_one_le
          (lt_of_le_not_ge le (fun j => (Ne.symm ne) ((Scheme.le_iff_specializes.mp j).antisymm (Scheme.le_iff_specializes.mp le)).eq))).trans (upper (Y := Y) z))
      norm_num at low
    let j := (Scheme.stalkClosedPointTo a).hom
    have cmp : spMap (V.subtype.comp j) ≫ Y.G.X.fromSpecStalk w =
        Y.G.X.fromSpecResidueField C.val := by
      erw [← specComp,Category.assoc]
      exact (congrArg (spMap V.subtype ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk a)).trans e
    have he : V.subtype.comp j = genericRead C w lc := by
      have t := (cancel_mono (Y.G.X.fromSpecStalk w)).mp (cmp.trans (residueSpec C w lc).symm)
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective t)
    have sur : Function.Surjective (genericRead C w lc) := by
      clear he
      revert lc
      rw [wc]
      intro lt z
      obtain ⟨b,rfl⟩ := IsLocalRing.residue_surjective (R := O C.val) z
      have h : specialize C.val C lt b = b := congrArg
        (fun k => (CommRingCat.Hom.hom k) b) (Y.G.X.presheaf.stalkSpecializes_refl _)
      exact ⟨b,congrArg (IsLocalRing.residue (O C.val)) h⟩
    apply proper
    apply top_unique
    intro t _
    obtain ⟨b,hb⟩ := sur t
    rw [← hb,← he]
    exact (j b).property
  obtain ⟨a,ea,ha⟩ := point x u
  obtain ⟨b,eb,hb⟩ := point y v
  have ab := Seat57.dvrUnique Y.G.π (R := V) (K := F) a b (ea.trans eb.symm)
  exact ha.symm.trans ((congrArg (fun l : sp V ⟶ Y.G.X => l (IsLocalRing.closedPoint V)) ab).trans hb)
end Centres

section AffineTest
open Polynomial
variable {F : Type} [Field F] [Algebra ℚ F]

def Constants (V : ValuationSubring F) : Prop :=
  ∀ q : ℚ, algebraMap ℚ F q ∈ V

/-- Integral at the whole affine chart. -/
def Aff (r : F) : Subalgebra ℚ F where
  carrier := {a | ∀ V : ValuationSubring F, Constants V → r ∈ V → a ∈ V}
  mul_mem' := fun ha hb V c m => V.toSubring.mul_mem (ha V c m) (hb V c m)
  add_mem' := fun ha hb V c m => V.toSubring.add_mem (ha V c m) (hb V c m)
  zero_mem' := fun V _ _ => V.zero_mem
  one_mem' := fun V _ _ => V.one_mem
  algebraMap_mem' := fun q _ c _ => c q

def AtZero (r : F) (V : ValuationSubring F) : Prop :=
  Constants V ∧ r ∈ V ∧ r⁻¹ ∉ V

def NearZero (r z : F) : Prop := ∀ V, AtZero r V → z ∈ V

def Vanish (r z : F) : Prop := ∀ V, AtZero r V → z/r ∈ V

/-- A finite free chart in the field. It specifies no fibre or multiplicity. -/
def FreeAffine (r : F) (d : ℕ) : Prop :=
  (∀ z : F, ∃ p : ℚ[X], p ≠ 0 ∧ aeval r p * z ∈ Aff r) ∧
  ∃ b : (Fin d → ℚ[X]) →ₗ[ℚ] F, Function.Injective b ∧
    (∀ z, z ∈ Aff r ↔ ∃ p, b p = z) ∧ ∀ p, b (fun i => X * p i) = r * b p

theorem polyRegular {r : F} (V : ValuationSubring F) (base : Constants V) (m : r ∈ V)
    (q : ℚ[X]) : aeval r q ∈ V := by
  induction q using Polynomial.induction_on' with
  | add u v hu hv => rw [map_add]; exact V.toSubring.add_mem hu hv
  | monomial i u =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact V.toSubring.mul_mem (base u) (V.toSubring.pow_mem m _)

theorem affineClear {r : F} {d : ℕ} (h : FreeAffine r d) (nr : r ≠ 0)
    (z : F) (reg : NearZero r z) : ∃ w ∈ Aff r, Vanish r (w-z) := by
  obtain ⟨p,np,hp⟩ := h.1 z
  have strip (p : ℚ[X]) (np : p ≠ 0) (hp : aeval r p * z ∈ Aff r) :
      ∃ q : ℚ[X], q.eval 0 ≠ 0 ∧ aeval r q * z ∈ Aff r := by
    generalize hn : p.natDegree = n
    induction n using Nat.strong_induction_on generalizing p with
    | h n ih =>
      by_cases c : p.eval 0 = 0
      · obtain ⟨q,rfl⟩ := X_dvd_iff.mpr (show p.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,c])
        have nq : q ≠ 0 := right_ne_zero_of_mul np
        rw [natDegree_X_mul nq] at hn
        apply ih q.natDegree (by omega) q nq _ rfl
        rw [map_mul,aeval_X,mul_assoc] at hp
        intro V base m
        by_cases a : r⁻¹ ∈ V
        · have k := V.toSubring.mul_mem a (hp V base m)
          rwa [inv_mul_cancel_left₀ nr] at k
        have b := reg V ⟨base,m,a⟩
        exact V.toSubring.mul_mem (polyRegular V base m q) b
      exact ⟨p,c,hp⟩
  obtain ⟨q,nq,mq⟩ := strip p np hp
  let c := algebraMap ℚ F (q.eval 0)
  have nc : c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr nq
  have mem : c⁻¹ ∈ Aff r := by
    unfold c
    rw [← map_inv₀]
    exact (Aff r).algebraMap_mem _
  refine ⟨c⁻¹ * (aeval r q * z),(Aff r).mul_mem mem mq,fun V v => ?_⟩
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr (show (q - Polynomial.C (q.eval 0)).coeff 0 = 0 by
    simp [coeff_zero_eq_eval_zero])
  have val : aeval r q - c = r * aeval r u := by
    simpa [c] using congrArg (aeval r) hu
  have hu' := polyRegular V v.1 v.2.1 u
  have eq : (c⁻¹ * (aeval r q * z) - z)/r = c⁻¹ * (aeval r u * z) := by
    field_simp
    linear_combination z * val
  rw [eq]
  exact V.toSubring.mul_mem (mem V v.1 v.2.1) (V.toSubring.mul_mem hu' (reg V v))

theorem affDiv {r w : F} (hw : w ∈ Aff r) :
    w/r ∈ Aff r ↔ Vanish r w := by
  refine ⟨fun h V v => h V v.1 v.2.1,fun h V c m => ?_⟩
  by_cases u : r⁻¹ ∈ V
  · rw [div_eq_mul_inv]
    exact V.toSubring.mul_mem (hw V c m) u
  exact h V ⟨c,m,u⟩

theorem frameKernel {r : F} {d : ℕ} (nr : r ≠ 0)
    (b : (Fin d → ℚ[X]) →ₗ[ℚ] F) (inj : Function.Injective b)
    (onto : ∀ z, z ∈ Aff r ↔ ∃ p, b p = z)
    (act : ∀ p, b (fun i => X * p i) = r * b p) (p : Fin d → ℚ[X]) :
    Vanish r (b p) ↔ ∀ i, X ∣ p i := by
  rw [← affDiv ((onto _).mpr ⟨p,rfl⟩),onto]
  constructor
  · rintro ⟨q,e⟩
    have eq : (fun i => X * q i) = p := inj (by rw [act,e,mul_div_cancel₀ _ nr])
    exact fun i => ⟨q i,(congrFun eq i).symm⟩
  intro h
  choose q hq using h
  exact ⟨q,(eq_div_iff nr).mpr (by rw [mul_comm,← act,funext hq])⟩

end AffineTest

/-- Test a single point of the zero fibre, allowing all branches above it. -/
def LocalZero (C : Divisor Y) (r : ResidueField (O C.val)) (x : Y.G.X)
    (z : ResidueField (O C.val)) : Prop :=
  ∀ V, AtZero r V → Over C x V → z/r ∈ V

abbrev BlockAt (C : Divisor Y) (r : ResidueField (O C.val)) (x : Y.G.X) :=
  Fin (normalizedOrder C r x) → Fin (residueDegree Y x) → ℚ

/-- Local tests only. The interpolation elements may have arbitrary poles
    away from the zero fibre. No global rank or total degree is supplied. -/
def PointTests (C : Divisor Y) (r : ResidueField (O C.val)) : Prop :=
  ∃ s : Finset Y.G.X, Function.support (normalizedOrder C r) ⊆ ↑s ∧
    (∀ V, AtZero r V → ∀ x, Over C x V → x ∈ s) ∧
    (∀ x : ↥s, ∃ u : ResidueField (O C.val) →ₗ[ℚ] BlockAt C r x.val,
      (∀ z, NearZero r z → (u z = 0 ↔ LocalZero C r x.val z)) ∧
      (∀ a, ∃ z, NearZero r z ∧ u z = a)) ∧
    ∀ x y : ↥s, x ≠ y → ∃ z, NearZero r z ∧
      LocalZero C r x.val (z-1) ∧ LocalZero C r y.val z

section Approximation
variable {F : Type} [Field F] [Algebra ℚ F] {r : F}

theorem NearZero.mul {a b : F} (ha : NearZero r a) (hb : NearZero r b) :
    NearZero r (a*b) := fun V t => V.toSubring.mul_mem (ha V t) (hb V t)

theorem NearZero.sub {a b : F} (ha : NearZero r a) (hb : NearZero r b) :
    NearZero r (a-b) := fun V t => V.toSubring.sub_mem (ha V t) (hb V t)

theorem nearOne : NearZero r 1 := fun V _ => V.one_mem

end Approximation

variable {C : Divisor Y} {r : ResidueField (O C.val)} {x : Y.G.X}

theorem LocalZero.mul {a b : ResidueField (O C.val)}
    (ha : LocalZero C r x a) (hb : NearZero r b) : LocalZero C r x (a*b) := by
  intro V v ovr
  rw [mul_div_right_comm]
  exact V.toSubring.mul_mem (ha V v ovr) (hb V v)

theorem LocalZero.add {a b : ResidueField (O C.val)}
    (ha : LocalZero C r x a) (hb : LocalZero C r x b) : LocalZero C r x (a+b) := by
  intro V v ovr
  rw [add_div]
  exact V.toSubring.add_mem (ha V v ovr) (hb V v ovr)

theorem indicator (s : Finset Y.G.X) (i : ↥s)
    (sep : ∀ x y : ↥s, x ≠ y → ∃ z, NearZero r z ∧
      LocalZero C r x.val (z-1) ∧ LocalZero C r y.val z) :
    ∃ z, NearZero r z ∧ LocalZero C r i.val (z-1) ∧
      ∀ j : ↥s, i ≠ j → LocalZero C r j.val z := by
  have aux (t : Finset ↥s) (off : i ∉ t) :
      ∃ z, NearZero r z ∧ LocalZero C r i.val (z-1) ∧
        ∀ j ∈ t, LocalZero C r j.val z := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨1,nearOne,?_,by simp⟩
      intro V _ _
      rw [sub_self,zero_div]
      exact V.zero_mem
    | @insert j t _ ih =>
      obtain ⟨ij,no⟩ := (not_or.mp (Finset.mem_insert.not.mp off))
      obtain ⟨a,ha,ka,pa⟩ := sep i j ij
      obtain ⟨b,hb,kb,pb⟩ := ih no
      refine ⟨a*b,ha.mul hb,?_,?_⟩
      · rw [show a*b-1 = (a-1)*b+(b-1) by ring]
        exact (ka.mul hb).add kb
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact pa.mul hb
      rw [mul_comm]
      exact (pb k h).mul ha
  obtain ⟨z,h,k,p⟩ := aux (Finset.univ.erase i) (Finset.notMem_erase _ _)
  exact ⟨z,h,k,fun j ne => p j (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)⟩

theorem pointChart (C : Divisor Y) (r : ResidueField (O C.val)) (nr : r ≠ 0)
    {d : ℕ} (free : FreeAffine r d) (pt : PointTests C r) :
    Chart Y d (normalizedOrder C r) := by
  obtain ⟨s,supp,cover,localData,sep⟩ := pt
  choose u hu su using localData
  obtain ⟨b,inj,onto,act⟩ := free.2
  have reg (p) : NearZero r (b p) := fun V v => ((onto _).mpr ⟨p,rfl⟩) V v.1 v.2.1
  let g := LinearMap.pi fun x : ↥s => (u x).comp b
  refine ⟨s,supp,g,?_,?_⟩
  · intro a
    have single (i : ↥s) : ∃ p, g p = Pi.single i (a i) := by
      obtain ⟨e,he,ke,off⟩ := indicator s i sep
      obtain ⟨z,hz,kz⟩ := su i (a i)
      obtain ⟨w,hw,van⟩ := affineClear free nr (e*z) (he.mul hz)
      obtain ⟨p,rfl⟩ := (onto w).mp hw
      have eq (j : ↥s) : g p j = u j (e*z) := by
        have k : LocalZero C r j.val (b p-e*z) := fun V hv _ => van V hv
        exact sub_eq_zero.mp ((map_sub (u j) _ _).symm.trans
          ((hu j _ ((reg p).sub (he.mul hz))).mpr k))
      refine ⟨p,?_⟩
      funext j
      rw [eq]
      by_cases same : i = j
      · subst j
        rw [Pi.single_eq_same,← kz,← sub_eq_zero,← map_sub,hu i _ ((he.mul hz).sub hz)]
        rw [show e*z-z = (e-1)*z by ring]
        exact ke.mul hz
      rw [Pi.single_eq_of_ne (Ne.symm same),hu j _ (he.mul hz)]
      exact (off j same).mul hz
    choose p eq using single
    refine ⟨∑ i, p i,?_⟩
    rw [map_sum]
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rw [eq,Pi.single_eq_same]
    · intro i _ ne
      rw [eq,Pi.single_eq_of_ne ne.symm]
    simp
  intro p
  rw [← frameKernel nr b inj onto act]
  constructor
  · intro h V v
    obtain ⟨x,hx⟩ := centre C V v.1
    let i : ↥s := ⟨x,cover V v x hx⟩
    exact (hu i _ (reg p)).mp (congrFun h i) V v hx
  intro h
  funext i
  exact (hu i _ (reg p)).mpr (fun V v _ => h V v)

def MapData (C : Divisor Y) : Prop :=
  ∀ r : ResidueField (O C.val), r ≠ 0 → Transcendental ℚ r →
    (∃ d : ℕ, 0 < d ∧ FreeAffine r d ∧ FreeAffine r⁻¹ d) ∧ PointTests C r ∧ PointTests C r⁻¹

theorem fibresOfMap (C : Divisor Y) (h : MapData C) : SplitFibres C := by
  intro r nr tr
  obtain ⟨⟨d,p,a,b⟩,z,w⟩ := h r nr tr
  exact ⟨d,p,pointChart C r nr a z,pointChart C r⁻¹ (inv_ne_zero nr) b w⟩

theorem mapTrace (C : Divisor Y) (h : MapData C) : ProperTrace C :=
  splitTrace C (fibresOfMap C h)

def MapWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ C : Divisor Y, MapData C

theorem mapFibres (tails : Tails) (h : MapWork tails) : FibreWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb C
  exact fibresOfMap C (h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb C)

section CurveField
open Polynomial IntermediateField
open Polynomial.Bivariate in

theorem independentPair {L : Type} [Field L] [Algebra ℚ L] {w z : L}
    (tw : Transcendental ℚ w) (tz : Transcendental ℚ⟮w⟯ z) :
    AlgebraicIndependent ℚ ![w,z] := by
  let E := ℚ⟮w⟯
  let a : E := ⟨w,mem_adjoin_simple_self _ _⟩
  have ia : Function.Injective (aeval (R := ℚ) a) := by
    intro p q h
    apply transcendental_iff_injective.mp tw
    have s (P : ℚ[X]) : E.val (aeval a P) = aeval w P := by
      induction P using Polynomial.induction_on' with
      | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,
          map_mul,map_pow,map_mul,map_pow,aeval_X,aeval_C]
        exact congrArg (· * _) (DFunLike.congr_fun (RingHom.ext_rat
          (E.toSubfield.subtype.comp (algebraMap ℚ E)) (algebraMap ℚ _)) c)
    rw [← s,← s,h]
  let l := MvPolynomial.aeval (R := ℚ) ![w,z]
  let k := aeval (R := ℚ) a
  let u := aeval (R := E) z
  let j := l.toRingHom.comp (equivMvPolynomial ℚ).toRingEquiv.toRingHom
  have e : j = u.toRingHom.comp (mapRingHom k.toRingHom) := by
    apply Polynomial.ringHom_ext
    · apply funext_iff.mp
      change (fun p => (j.comp Polynomial.C) p) = (fun p => ((u.toRingHom.comp
        (mapRingHom k.toRingHom)).comp Polynomial.C) p)
      suffices j.comp Polynomial.C = (u.toRingHom.comp (mapRingHom k.toRingHom)).comp
          Polynomial.C by rw [this]
      apply Polynomial.ringHom_ext
      · intro c
        simp [j,l,k,u,IsScalarTower.algebraMap_apply ℚ E L]
      simp [j,l,k,u,a]
    simp [j,l,k,u]
  have ij : Function.Injective j := by
    rw [e]
    exact (transcendental_iff_injective.mp tz).comp (Polynomial.map_injective _ ia)
  intro p q he
  obtain ⟨p,rfl⟩ := (equivMvPolynomial ℚ).surjective p
  obtain ⟨q,rfl⟩ := (equivMvPolynomial ℚ).surjective q
  exact congrArg (equivMvPolynomial ℚ) (ij (a₁ := p) (a₂ := q) he)

/-- A nonzero element killed in the residue cannot be algebraic
    over a subalgebra that embeds in the residue. -/
theorem drop {A L : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field L] [Algebra ℚ L] (l : A →ₐ[ℚ] L) (t : A) (nt : t ≠ 0) (ht : l t = 0)
    (dim : Algebra.trdeg ℚ A ≤ 2) (a : Fin 2 → A)
    (ind : AlgebraicIndependent ℚ (l ∘ a)) : False := by
  have ia : AlgebraicIndependent ℚ a := ind.of_comp l
  have basis := ia.isTranscendenceBasis_of_trdeg_le (dim.trans_lt (by simp)) (by simpa using dim)
  let D := Algebra.adjoin ℚ (Set.range a)
  have inj : Function.Injective (l.comp D.val) := by
    have mem (b : D) : ∃ p : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval a p = b.val := by
      have h := b.property
      unfold D at h
      exact (show b.val ∈ (MvPolynomial.aeval (R := ℚ) a).range from
        (Algebra.adjoin_range_eq_range_aeval ℚ a).le h)
    intro x y e
    obtain ⟨p,hp⟩ := mem x
    obtain ⟨q,hq⟩ := mem y
    change l x.val = l y.val at e
    have co : l.comp (MvPolynomial.aeval a) = MvPolynomial.aeval (l ∘ a) := by
      ext i
      simp
    rw [← hp,← hq,← AlgHom.comp_apply,← AlgHom.comp_apply,co] at e
    exact Subtype.ext (hp.symm.trans ((congrArg (MvPolynomial.aeval a) (ind e)).trans hq))
  have alg : Algebra.IsAlgebraic D A := basis.isAlgebraic
  obtain ⟨p,np,eq⟩ := (Algebra.isAlgebraic_def.mp alg) t
  obtain ⟨q,hq,nq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd np 0
  simp only [map_zero,sub_zero] at hq nq
  rw [hq,map_mul,map_pow,aeval_X] at eq
  have root := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ nt)
  apply nq
  apply X_dvd_iff.mpr
  apply inj
  have ev (p : Polynomial D) : l (aeval t p) = (l.comp D.val) (p.coeff 0) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,coeff_add,map_add,ha,hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,map_mul,
        map_pow,ht,coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_pow,eval_X]
      cases n
      · simp
      simp
  exact (ev q).symm.trans ((congrArg l root).trans (map_zero _)) |>.trans (map_zero _).symm

theorem finiteCurveField (C : Divisor Y) (r : ResidueField (O C.val))
    (tr : Transcendental ℚ r) : Module.Finite ℚ⟮r⟯ (ResidueField (O C.val)) := by
  let A := O C.val
  let F := ResidueField A
  let _ : Algebra ℚ A := (ratAt Y C.val).toAlgebra
  let l : A →ₐ[ℚ] F := { IsLocalRing.residue A with commutes' := fun _ => rfl }
  have sur : Function.Surjective l := IsLocalRing.residue_surjective
  have op := Y.G.base.openPlane
  have : AlgebraicGeometry.IsIntegral Y.G.base.X := Y.G.integral
  obtain ⟨m⟩ := Origin62.Global.field Y.G.base.ι Seat58.inc (IsFractionRing.injective _ _)
  let u := m.comp (atG (Y := Y) C.val)
  let j : A →ₐ[ℚ] Seat58.Kxy :=
    { u with commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat
        (u.comp (algebraMap ℚ A)) (algebraMap ℚ Seat58.Kxy)) q }
  have dim : Algebra.trdeg ℚ A ≤ 2 :=
    (trdeg_le_of_injective j (m.injective.comp (atGinj C.val))).trans Origin62.Integral.trdeg
  have := Extension.regularSurface Y C.val
  have := R27Intersection68.dvr C.property
  have nm : maximalIdeal A ≠ ⊥ := mt isField_iff_maximalIdeal_eq.mpr
    (IsDiscreteValuationRing.not_isField A)
  obtain ⟨t,ht,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nm
  have alg : Algebra.IsAlgebraic ℚ⟮r⟯ F := by
    rw [Algebra.isAlgebraic_def]
    intro z
    by_contra h
    have pair := independentPair tr (show Transcendental ℚ⟮r⟯ z from h)
    choose a ha using fun i => sur (![r,z] i)
    exact drop l t nt ((IsLocalRing.residue_eq_zero_iff t).mpr ht) dim a
      (by rw [show l ∘ a = ![r,z] from funext ha]; exact pair)
  let e := R27Smooth62.baseIso ℚ (Y.G.π C.val)
  have ft : Algebra.EssFiniteType ℚ A := by
    rw [← RingHom.essFiniteType_algebraMap]
    rw [RingHom.ext_rat (algebraMap ℚ A) ((Y.G.π.stalkMap C.val).hom.comp e.hom.hom)]
    exact (RingHom.FiniteType.of_surjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).surjective).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap Y.G.π C.val)
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.of_surjective l sur
  have : IsScalarTower ℚ ℚ⟮r⟯ F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.EssFiniteType.of_comp ℚ ℚ⟮r⟯ F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end CurveField

section Free
open Polynomial IntermediateField
open scoped nonZeroDivisors

theorem valuativeIntegral {A F : Type} [CommRing A] [Field F] [Algebra A F] (z : F) :
    IsIntegral A z ↔ ∀ V : ValuationSubring F, (∀ a : A, algebraMap A F a ∈ V) → z ∈ V := by
  constructor
  · intro h V hv
    let i := (algebraMap A F).codRestrict V.toSubring hv
    let _ := i.toAlgebra
    have : IsScalarTower A V F := IsScalarTower.of_algebraMap_eq' rfl
    have ic : IsIntegrallyClosedIn V F := inferInstance
    obtain ⟨a,rfl⟩ := ic.isIntegral_iff.mp (h.tower_top (A := V))
    exact a.property
  intro h
  let D := integralClosure A F
  have ic : IsIntegrallyClosedIn D.toSubring F := by
    constructor
    · exact Subtype.val_injective
    intro a
    constructor
    · intro t
      exact ⟨⟨a,isIntegral_trans a (show IsIntegral D a from t)⟩,rfl⟩
    rintro ⟨a,rfl⟩
    exact isIntegral_algebraMap
  by_contra bad
  obtain ⟨V,base,miss⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show z ∉ D.toSubring from bad)
  exact miss (h V (fun a => base (D.algebraMap_mem a)))

theorem localMembership (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    (z : ResidueField (O C.val)) :
    z ∈ normalization C x hx ↔ ∀ V, Over C x V → z ∈ V := by
  let _ := stalkAction C x hx
  change IsIntegral (O x) z ↔ _
  rw [valuativeIntegral]
  exact ⟨fun h V ⟨_,v⟩ => h V v,fun h V v => h V ⟨hx,v⟩⟩

theorem principalTest (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    (r : ResidueField (O C.val)) (nr : r ≠ 0) (z : normalization C x hx) :
    let _ := stalkAction C x hx
    z ∈ divisible (normalization C x hx) r ↔ LocalZero C r x z.val := by
  intro st
  constructor
  · rintro ⟨b,eq⟩ V _ o
    rw [eq,mul_div_cancel_left₀ _ nr]
    exact (localMembership C x hx _).mp b.property V o
  intro h
  have ok : z.val/r ∈ normalization C x hx := by
    rw [localMembership]
    intro V o
    by_cases ha : r⁻¹ ∈ V
    · rw [div_eq_mul_inv]
      exact V.toSubring.mul_mem ((localMembership C x hx _).mp z.property V o) ha
    have c : Constants V := by
      obtain ⟨_,v⟩ := o
      intro q
      have e := DFunLike.congr_fun (RingHom.ext_rat
        (algebraMap ℚ (ResidueField (O C.val))) ((genericRead C x hx).comp (ratAt Y x))) q
      rw [e]
      exact v _
    exact h V ⟨c,(V.mem_or_inv_mem r).resolve_right ha,ha⟩ o
  exact ⟨⟨_,ok⟩,(mul_div_cancel₀ _ nr).symm⟩

variable {F : Type} [Field F] [Algebra ℚ F]

theorem affineBasis (r : F) (tr : Transcendental ℚ r)
    (ft : Module.Finite ℚ⟮r⟯ F) : FreeAffine r (Module.finrank ℚ⟮r⟯ F) := by
  let E := ℚ⟮r⟯
  let a : E := ⟨r,mem_adjoin_simple_self _ _⟩
  let P := ℚ[X]
  let l := (aeval (R := ℚ) r).toRingHom
  let j := (aeval (R := ℚ) a).toRingHom
  let _ : Algebra P E := j.toAlgebra
  let _ : Algebra P F := l.toAlgebra
  have comm (p : P) : E.val (j p) = l p :=
    by
      change E.val (aeval a p) = aeval r p
      induction p using Polynomial.induction_on' with
      | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,
          map_mul,map_pow,map_mul,map_pow,aeval_X,aeval_C]
        exact congrArg (· * _) (DFunLike.congr_fun (RingHom.ext_rat
          (E.toSubfield.subtype.comp (algebraMap ℚ E)) (algebraMap ℚ _)) c)
  have : IsScalarTower P E F := IsScalarTower.of_algebraMap_eq fun p => (comm p).symm
  have inj : Function.Injective (algebraMap P F) := transcendental_iff_injective.mp tr
  have : FaithfulSMul P E := (faithfulSMul_iff_algebraMap_injective P E).mpr
    (fun _ _ e => inj (by rw [IsScalarTower.algebraMap_apply P E F,
      IsScalarTower.algebraMap_apply P E F,e]))
  have : IsFractionRing P E := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff ℚ _).mp z.property
    refine ⟨p,q,E.val.injective ?_⟩
    rw [map_div₀]
    change z.val = E.val (j p) / E.val (j q)
    rw [comm,comm]
    exact h
  let D := integralClosure P F
  have val (z : F) : z ∈ Aff r ↔ z ∈ D := by
    change _ ↔ IsIntegral P z
    rw [valuativeIntegral]
    constructor
    · intro hz V base
      apply hz V
      · intro q
        rw [← aeval_C (R := ℚ) r q]
        exact base (Polynomial.C q)
      have t := base X
      change aeval r X ∈ V at t
      rwa [aeval_X] at t
    intro hz V base m
    exact hz V (polyRegular V base m)
  have : Module.Finite P D := IsIntegralClosure.finite P E F D
  have : Module.IsTorsionFree P D := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun _ _ e => inj (congrArg Subtype.val e))
  have : Module.Free P D := inferInstance
  have : IsFractionRing D F := IsIntegralClosure.isFractionRing_of_finite_extension P E F D
  have rank : Module.finrank P D = Module.finrank E F := (IsFractionRing.finrank_eq P E D F).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid D P⁰) F :=
    IsIntegralClosure.isLocalization P E F D
  constructor
  · intro z
    obtain ⟨⟨u,p⟩,hp⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid D P⁰) z
    obtain ⟨q,hq,e⟩ := p.property
    refine ⟨q,mem_nonZeroDivisors_iff_ne_zero.mp hq,(val _).mpr ?_⟩
    rw [mul_comm]
    change z * algebraMap P F q ∈ D
    rw [IsScalarTower.algebraMap_apply P D F,e]
    change z * algebraMap D F p.val = algebraMap D F u at hp
    rw [hp]
    exact u.property
  let b := ((Module.finBasis P D).reindex (finCongr rank)).equivFun.symm
  let i : (Fin (Module.finrank E F) → ℚ[X]) →+ F :=
    D.val.toRingHom.toAddMonoidHom.comp b.toLinearMap.toAddMonoidHom
  refine ⟨i.toRatLinearMap,fun _ _ e => b.injective (Subtype.ext e),fun z => ?_,fun p => ?_⟩
  · rw [val]
    exact ⟨fun h => ⟨b.symm ⟨z,h⟩,congrArg Subtype.val (b.apply_symm_apply _)⟩,
      by rintro ⟨p,rfl⟩; exact (b p).property⟩
  change (b ((X : P) • p)).val = r * (b p).val
  rw [map_smul]
  change (X : P) • (b p).val = _
  rw [Algebra.smul_def]
  exact congrArg (· * (b p).val) (aeval_X r)

end Free

/-! Finite approximation in the curve field. -/
section Weak
open Polynomial IntermediateField
variable {F : Type} [Field F] [Algebra ℚ F]

def Full (F : Type) [Field F] [Algebra ℚ F] : Prop :=
  ∀ r : F, Transcendental ℚ r → ∃ d, FreeAffine r d

theorem curveFull (C : Divisor Y) : Full (ResidueField (O C.val)) :=
  fun r tr => ⟨_,affineBasis r tr (finiteCurveField C r tr)⟩

def Tiny (V : ValuationSubring F) (a : F) : Prop :=
  a = 0 ∨ a⁻¹ ∉ V

variable {V W : ValuationSubring F} {a b : F}

omit [Algebra ℚ F] in
theorem Tiny.mem (h : Tiny V a) : a ∈ V := by
  rcases h with rfl|h
  · exact V.zero_mem
  exact (V.mem_or_inv_mem a).resolve_right h

omit [Algebra ℚ F] in
theorem Tiny.times (h : Tiny V a) (m : b ∈ V) : Tiny V (a*b) := by
  by_cases z : a*b = 0
  · exact Or.inl z
  right
  intro u
  apply h.resolve_left (left_ne_zero_of_mul z)
  have k := V.toSubring.mul_mem m u
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (right_ne_zero_of_mul z),one_mul] at k
  exact k

omit [Algebra ℚ F] in
theorem Tiny.plus (ha : Tiny V a) (hb : Tiny V b) : Tiny V (a+b) := by
  let x : V := ⟨a,ha.mem⟩
  let y : V := ⟨b,hb.mem⟩
  have nz (t : V) (h : Tiny V t.val) : ¬ IsUnit t := by
    intro u
    obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp u
    have eq : t.val*s.val = 1 := congrArg Subtype.val hs
    have nt : t.val ≠ 0 := left_ne_zero_of_mul (eq ▸ one_ne_zero)
    exact h.resolve_left nt ((inv_eq_of_mul_eq_one_right eq).symm ▸ s.property)
  by_cases n : a+b = 0
  · exact Or.inl n
  right
  intro h
  have u : IsUnit (x+y) := isUnit_iff_exists_inv.mpr
    ⟨⟨_,h⟩,Subtype.ext (mul_inv_cancel₀ n)⟩
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add u).elim (nz x ha) (nz y hb)

theorem tinyConstant (base : Constants V) {q : ℚ}
    (h : Tiny V (algebraMap ℚ F q)) : q = 0 := by
  rcases h with h|h
  · exact (map_eq_zero_iff _ (algebraMap ℚ F).injective).mp h
  rw [← map_inv₀] at h
  exact (h (base _)).elim

theorem tinyTrans (base : Constants V) (ha : Tiny V a) (n : a ≠ 0) :
    Transcendental ℚ a := by
  intro alg
  let _ := ((algebraMap ℚ F).codRestrict V.toSubring base).toAlgebra
  have : IsScalarTower ℚ V F := IsScalarTower.of_algebraMap_eq' rfl
  have ic : IsIntegrallyClosedIn V F := inferInstance
  obtain ⟨u,hu⟩ := ic.isIntegral_iff.mp (alg.inv.isIntegral.tower_top (A := V))
  exact ha.resolve_left n (hu ▸ u.property)

theorem tinyUnit (base : Constants V) (ha : Tiny V a) (p : ℚ[X])
    (nz : p.eval 0 ≠ 0) : (aeval a p)⁻¹ ∈ V := by
  by_contra bad
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr (show (p - Polynomial.C (p.eval 0)).coeff 0 = 0 by
    simp [coeff_zero_eq_eval_zero])
  have val : aeval a p - algebraMap ℚ F (p.eval 0) = a * aeval a q := by
    simpa using congrArg (aeval a) hq
  have tiny : Tiny V (aeval a p) := Or.inr bad
  have t := tiny.plus (ha.times (V.toSubring.neg_mem (polyRegular V base ha.mem q)))
  apply nz
  apply tinyConstant base
  rwa [show aeval a p+a*(-aeval a q) = algebraMap ℚ F (p.eval 0) by linear_combination val] at t

theorem powerClears (all : Full F) (base : Constants V) (ha : Tiny V a) (n : a ≠ 0)
    (z : F) : ∃ k : ℕ, a^k*z ∈ V := by
  obtain ⟨_,free⟩ := all a (tinyTrans base ha n)
  obtain ⟨p,np,hp⟩ := free.1 z
  have v := hp V base ha.mem
  clear hp
  generalize hn : p.natDegree = m
  induction m using Nat.strong_induction_on generalizing z p with
  | h m ih =>
    by_cases c : p.eval 0 = 0
    · obtain ⟨q,rfl⟩ := X_dvd_iff.mpr (show p.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,c])
      have nq : q ≠ 0 := right_ne_zero_of_mul np
      rw [natDegree_X_mul nq] at hn
      rw [map_mul,aeval_X,mul_assoc] at v
      obtain ⟨k,hk⟩ := ih q.natDegree (by omega) (z := a*z) q nq (by
        rw [mul_left_comm]; exact v) rfl
      exact ⟨k+1,by rw [pow_succ,mul_assoc]; exact hk⟩
    have u := tinyUnit base ha p c
    have k := V.toSubring.mul_mem u v
    have nz : aeval a p ≠ 0 := (map_ne_zero_iff _
      (transcendental_iff_injective.mp (tinyTrans base ha n))).mpr np
    rw [inv_mul_cancel_left₀ nz] at k
    exact ⟨0,by simpa using k⟩

/-- A common scalar avoiding cancellation in a finite family, including
    branches with nontrivial residue field. -/
theorem avoidScalar (s : Finset (ValuationSubring F)) (base : ∀ V ∈ s, Constants V) (z : F) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ V ∈ s,
      1 + algebraMap ℚ F c * z ≠ 0 ∧ (1 + algebraMap ℚ F c * z)⁻¹ ∈ V := by
  let bad (V : ValuationSubring F) := {q : ℚ | Tiny V (1 + algebraMap ℚ F q * z)}
  have one (V) (h : V ∈ s) : (bad V).Subsingleton := by
    intro c hc d hd
    have tc : Tiny V (1 + algebraMap ℚ F c * z) := hc
    have td : Tiny V (1 + algebraMap ℚ F d * z) := hd
    have t := (td.times (base V h c)).plus (tc.times (V.toSubring.neg_mem (base V h d)))
    apply sub_eq_zero.mp
    apply tinyConstant (base V h)
    rw [map_sub]
    convert t using 1
    ring
  have fin := s.finite_toSet.biUnion (fun V h => (one V h).finite)
  obtain ⟨c,hc⟩ := (fin.insert 0).exists_notMem
  refine ⟨c,fun h => hc (.inl h),fun V h => ?_⟩
  have ok : ¬Tiny V (1 + algebraMap ℚ F c * z) :=
    fun t => hc (.inr (Set.mem_iUnion₂.mpr ⟨V,h,t⟩))
  exact ⟨fun h => ok (.inl h),not_not.mp (fun h => ok (.inr h))⟩

theorem incomparable (all : Full F) (b : Constants W) (ne : V ≠ W)
    (v : V ≠ ⊤) : ∃ a : F, a ∉ V ∧ a ∈ W := by
  by_contra! inc
  have le : W ≤ V := fun a m => not_not.mp (fun no => inc a no m)
  have out : ∃ z : F, z ∈ V ∧ z ∉ W := by
    by_contra! h
    exact ne (le_antisymm (fun a ma => h a ma) le)
  obtain ⟨z,m,no⟩ := out
  have nz : z ≠ 0 := by rintro rfl; exact no W.zero_mem
  have tiny : Tiny W z⁻¹ := Or.inr (by rwa [inv_inv])
  apply v
  apply top_unique
  intro x _
  obtain ⟨k,hk⟩ := powerClears all (V := W) b tiny (inv_ne_zero nz) x
  have t := V.toSubring.mul_mem (V.toSubring.pow_mem m k) (le hk)
  rwa [inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero k nz),one_mul] at t

theorem separateValues (all : Full F) (s : Finset (ValuationSubring F))
    (base : ∀ V ∈ s, Constants V) (proper : ∀ V ∈ s, V ≠ ⊤)
    (v : V ∈ s) (w : W ∈ s) (ne : V ≠ W) (z : F) :
    ∃ e : F, (∀ T ∈ s, e ∈ T) ∧ (e-1)*z ∈ V ∧ e*z ∈ W := by
  obtain ⟨a,av,aw⟩ := incomparable all (base _ v) ne.symm (proper _ w)
  obtain ⟨b,bw,bv⟩ := incomparable all (base _ w) ne (proper _ v)
  have na : a ≠ 0 := by rintro rfl; exact av W.zero_mem
  have nb : b ≠ 0 := by rintro rfl; exact bw V.zero_mem
  let t := a*b⁻¹
  have nt : t ≠ 0 := mul_ne_zero na (inv_ne_zero nb)
  have tv : Tiny V t := by
    rw [show t = b⁻¹*a from mul_comm _ _]
    exact Tiny.times (.inr (by rwa [inv_inv])) aw
  have tw : Tiny W t⁻¹ := by
    rw [show t⁻¹ = a⁻¹*b by simp [t,mul_comm]]
    exact Tiny.times (.inr (by rwa [inv_inv])) bv
  obtain ⟨i,hi⟩ := powerClears all (base _ v) tv nt z
  obtain ⟨j,hj⟩ := powerClears all (base _ w) tw (inv_ne_zero nt) z
  let y := t^(i+j)
  have yv : y*z ∈ V := by
    rw [show y*z = t^j*(t^i*z) by rw [← mul_assoc,← pow_add,add_comm]]
    exact V.toSubring.mul_mem (V.toSubring.pow_mem tv.mem _) hi
  have yw : y⁻¹*z ∈ W := by
    rw [show y⁻¹*z = (t⁻¹)^i*((t⁻¹)^j*z) by rw [← mul_assoc,← pow_add,inv_pow]]
    exact W.toSubring.mul_mem (W.toSubring.pow_mem tw.mem _) hj
  obtain ⟨c,nc,hc⟩ := avoidScalar s base y
  let d := algebraMap ℚ F c
  have nd : d ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr nc
  let e := (1+d*y)⁻¹
  have hm (T) (h : T ∈ s) : e ∈ T := (hc T h).2
  have val : e * (1+d*y) = 1 := inv_mul_cancel₀ (hc V v).1
  refine ⟨e,hm,?_,?_⟩
  · rw [show (e-1)*z = -e * (d * (y*z)) by linear_combination z * val]
    exact V.toSubring.mul_mem (V.toSubring.neg_mem (hm _ v))
      (V.toSubring.mul_mem (base _ v c) yv)
  have eq : e*z = (1-e)*d⁻¹*(y⁻¹*z) := by
    have ny : y ≠ 0 := pow_ne_zero _ nt
    field_simp
    linear_combination z * val
  have m : d⁻¹ ∈ W := by unfold d; rw [← map_inv₀]; exact base _ w _
  rw [eq]
  exact W.toSubring.mul_mem (W.toSubring.mul_mem (W.toSubring.sub_mem W.one_mem
    (hm _ w)) m) yw

theorem atOnePlace (all : Full F) (s : Finset (ValuationSubring F))
    (base : ∀ V ∈ s, Constants V) (proper : ∀ V ∈ s, V ≠ ⊤)
    (v : V ∈ s) (z : F) :
    ∃ e : F, (e-1)*z ∈ V ∧ ∀ W ∈ s, V ≠ W → e*z ∈ W := by
  have aux (t : Finset (ValuationSubring F)) (sub : t ⊆ s) (off : V ∉ t) :
      ∃ e : F, (∀ W ∈ s, e ∈ W) ∧ (e-1)*z ∈ V ∧ ∀ W ∈ t, e*z ∈ W := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,fun T _ => T.one_mem,by simp,by simp⟩
    | @insert W t _ ih =>
      obtain ⟨n,no⟩ := (not_or.mp (Finset.mem_insert.not.mp off))
      obtain ⟨w,sub⟩ := Finset.insert_subset_iff.mp sub
      obtain ⟨a,ha,ka,pa⟩ := separateValues all s base proper v w n z
      obtain ⟨b,hb,kb,pb⟩ := ih sub no
      refine ⟨a*b,fun T ht => T.toSubring.mul_mem (ha _ ht) (hb _ ht),?_,?_⟩
      · rw [show (a*b-1)*z = (a-1)*z*b + (b-1)*z by ring]
        exact V.toSubring.add_mem (V.toSubring.mul_mem ka (hb _ v)) kb
      intro T h
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [mul_right_comm]
        exact T.toSubring.mul_mem pa (hb _ w)
      rw [mul_assoc]
      exact T.toSubring.mul_mem (ha _ (sub h)) (pb _ h)
  obtain ⟨e,_,k,p⟩ := aux (s.erase V) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
  exact ⟨e,k,fun W w ne => p _ (Finset.mem_erase.mpr ⟨ne.symm,w⟩)⟩

theorem approximate (all : Full F) (s : Finset (ValuationSubring F))
    (base : ∀ V ∈ s, Constants V) (proper : ∀ V ∈ s, V ≠ ⊤)
    (y : ValuationSubring F → F) (r : F) :
    ∃ z : F, ∀ V ∈ s, (z-y V)/r ∈ V := by
  choose e he h using fun v : ↥s => atOnePlace all s base proper v.property (y v.val / r)
  let f (v : ↥s) := e v * y v.val
  refine ⟨∑ v, f v,fun V v => ?_⟩
  let i : ↥s := ⟨V,v⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),add_sub_right_comm,add_div,
    Finset.sum_div]
  apply V.toSubring.add_mem
  · rw [show (f i - y V)/r = (e i-1)*(y V/r) by
      change (e i*y V-y V)/r = _
      ring]
    exact he i
  apply V.toSubring.sum_mem
  intro j hj
  rw [show f j / r = e j * (y j.val / r) from mul_div_assoc _ _ _]
  exact h j _ v (fun a => (Finset.mem_erase.mp hj).1 (Subtype.ext a))

theorem sameBase (r : F) (v : AtZero r V) (w : AtZero r W)
    (b : ℚ⟮r⟯) (h : b.val ∈ V) : b.val ∈ W := by
  obtain ⟨p,q,hq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp b.property
  by_cases nz : aeval r q = 0
  · rw [hq,nz,div_zero]; exact W.zero_mem
  have eq : b.val * aeval r q = aeval r p := (eq_div_iff nz).mp hq
  clear hq
  generalize hn : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases c : q.eval 0 = 0
    · obtain ⟨t,rfl⟩ := X_dvd_iff.mpr (show q.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,c])
      have nt : t ≠ 0 := by intro e; apply nz; rw [e,mul_zero,map_zero]
      rw [map_mul,aeval_X] at eq nz
      rw [natDegree_X_mul nt] at hn
      have cp : p.eval 0 = 0 := by
        by_contra ncp
        have u := tinyUnit v.1 (show Tiny V r from .inr v.2.2) p ncp
        have tny := (Tiny.times (show Tiny V r from .inr v.2.2)
          (V.toSubring.mul_mem h (polyRegular V v.1 v.2.1 t)))
        rw [mul_left_comm,eq] at tny
        exact tny.resolve_left (fun e => by
          have j := transcendental_iff_injective.mp
            (tinyTrans v.1 (show Tiny V r from .inr v.2.2) (left_ne_zero_of_mul nz))
          have e' := j (e.trans (map_zero _).symm)
          exact ncp (by rw [e',eval_zero])) u
      obtain ⟨p,rfl⟩ := X_dvd_iff.mpr (show p.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,cp])
      rw [map_mul,aeval_X,mul_left_comm] at eq
      exact ih t.natDegree (by omega) p t (right_ne_zero_of_mul nz)
        (mul_left_cancel₀ (left_ne_zero_of_mul nz) eq) rfl
    rw [(eq_div_iff nz).mpr eq,div_eq_mul_inv]
    exact W.toSubring.mul_mem (polyRegular W w.1 w.2.1 p)
      (tinyUnit w.1 (.inr w.2.2) q c)

omit [Algebra ℚ F] in
theorem largest (V : ValuationSubring F) {ι : Type} (f : ι → F)
    (s : Finset ι) (h : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ ∀ j ∈ s, f j / f i ∈ V := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s _ ih =>
    by_cases p : ∃ j ∈ s, f j ≠ 0
    · obtain ⟨j,hj,nj,b⟩ := ih p
      rcases V.mem_or_inv_mem (f i / f j) with yes|yes
      · exact ⟨j,Finset.mem_insert_of_mem hj,nj,fun k hk =>
          (Finset.mem_insert.mp hk).elim (fun e => e.symm ▸ yes) (b k)⟩
      rw [inv_div] at yes
      by_cases ni : f i = 0
      · refine ⟨j,Finset.mem_insert_of_mem hj,nj,fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with e|m
        · rw [e,ni,zero_div]; exact V.zero_mem
        exact b _ m
      refine ⟨i,Finset.mem_insert_self _ _,ni,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with e|m
      · rw [e,div_self ni]; exact V.one_mem
      have t := V.toSubring.mul_mem (b _ m) yes
      rwa [div_mul_div_cancel₀ nj] at t
    push Not at p
    have n : f i ≠ 0 := by
      obtain ⟨j,hj,nj⟩ := h
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact nj
      exact (nj (p _ m)).elim
    refine ⟨i,Finset.mem_insert_self _ _,n,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with e|m
    · rw [e,div_self n]; exact V.one_mem
    rw [p _ m,zero_div]
    exact V.zero_mem

theorem finiteZeros (all : Full F) (r : F)
    (fd : Module.Finite ℚ⟮r⟯ F) : {V | AtZero r V}.Finite := by
  by_contra inf
  obtain ⟨s,hs,card⟩ := Set.Infinite.exists_subset_card_eq inf (Module.finrank ℚ⟮r⟯ F + 1)
  have ovr (V : ↥s) : AtZero r V.val := hs V.property
  have b (V) (h : V ∈ s) := (ovr ⟨V,h⟩).1
  have p (V) (h : V ∈ s) : V ≠ ⊤ := fun e => (ovr ⟨V,h⟩).2.2 (show r⁻¹ ∈ V by rw [e]; trivial)
  choose a ha using fun i : ↥s =>
    approximate all s b p (fun W => if i.val = W then 1 else 0) r
  have ind : LinearIndependent ℚ⟮r⟯ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq j
    by_contra nz
    obtain ⟨i,_,ni,bnd⟩ := largest j.val (fun k => (c k).val) Finset.univ
      ⟨j,Finset.mem_univ _,fun e => nz (Subtype.ext e)⟩
    have act (k) : (c k).val / (c i).val ∈ i.val :=
      sameBase r (ovr j) (ovr i) (c k / c i) (bnd k (Finset.mem_univ _))
    have q : ∑ k, ((c k).val / (c i).val) * a k = 0 := by
      have eq' : ∑ k, (c k).val * a k = 0 := eq
      simp only [div_mul_eq_mul_div,← Finset.sum_div,eq',zero_div]
    have h : (∑ k, ((c k).val / (c i).val) *
        (a k - (if k.val = i.val then 1 else 0)))/r ∈ i.val := by
      rw [Finset.sum_div]
      apply i.val.toSubring.sum_mem
      intro k _
      rw [mul_div_assoc]
      exact i.val.toSubring.mul_mem (act k) (ha k _ i.property)
    simp only [mul_sub,Finset.sum_sub_distrib,q,zero_sub,mul_ite,mul_one,mul_zero,
      Subtype.val_inj,Finset.sum_ite_eq',Finset.mem_univ,ite_true,div_self ni,neg_div,one_div] at h
    have e := i.val.toSubring.neg_mem h
    rw [neg_neg] at e
    exact (ovr i).2.2 e
  have small := ind.fintype_card_le_finrank
  rw [Fintype.card_coe,card] at small
  omega

end Weak

section Places
attribute [local instance high] ValuationRing.isLocalRing
variable {C : Divisor Y} {x : Y.G.X} {V : ValuationSubring (ResidueField (O C.val))}

theorem Over.base (o : Over C x V) : Constants V := by
  obtain ⟨hx,v⟩ := o
  intro q
  rw [DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (ResidueField (O C.val)))
    ((genericRead C x hx).comp (ratAt Y x))) q]
  exact v _

theorem overTiny (o : Over C x V) (pr : V ≠ ⊤) (hx : x ≤ C.val)
    (a : O x) (ha : ¬ IsUnit a) : Tiny V (genericRead C x hx a) := by
  let F := ResidueField (O C.val)
  obtain ⟨_,mem⟩ := o
  let l := (genericRead C x hx).codRestrict V.toSubring mem
  let y : sp V ⟶ Y.G.X := spMap l ≫ Y.G.X.fromSpecStalk x
  let w := y (IsLocalRing.closedPoint V)
  let j := (Scheme.stalkClosedPointTo y).hom
  have cmp : spMap (V.subtype.comp j) ≫ Y.G.X.fromSpecStalk w =
      Y.G.X.fromSpecResidueField C.val := by
    erw [← R27Intersection68.Chart.specComp,Category.assoc]
    refine (congrArg (spMap V.subtype ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk y)).trans ?_
    unfold y
    rw [← Category.assoc,R27Intersection68.Chart.specComp]
    exact residueSpec C x hx
  have wc : w ≤ C.val := by
    rw [Scheme.le_iff_specializes]
    change C.val ∈ {z | z ⤳ w}
    rw [← Scheme.range_fromSpecStalk]
    let p := IsLocalRing.closedPoint F
    exact ⟨spMap (V.subtype.comp j) p,(congrArg (fun u : sp F ⟶ Y.G.X => u p) cmp).trans
      (Scheme.fromSpecResidueField_apply C.val p)⟩
  have he : V.subtype.comp j = genericRead C w wc := by
    have t := (cancel_mono (Y.G.X.fromSpecStalk w)).mp (cmp.trans (residueSpec C w wc).symm)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective t)
  have eq : w = x := uniqueCentre C V pr ⟨wc,fun t => by rw [← he]; exact (j t).property⟩ ⟨hx,mem⟩
  have e : PrimeSpectrum.comap l (IsLocalRing.closedPoint V) = IsLocalRing.closedPoint (O x) :=
    (Y.G.X.fromSpecStalk x).isEmbedding.injective (eq.trans Scheme.fromSpecStalk_closedPoint.symm)
  have h : ¬ IsUnit (l a) := by
    change a ∈ (PrimeSpectrum.comap l (IsLocalRing.closedPoint V)).asIdeal
    rw [e]
    exact ha
  by_cases z : genericRead C x hx a = 0
  · exact Or.inl z
  right
  intro u
  exact h (isUnit_iff_exists_inv.mpr ⟨⟨_,u⟩,Subtype.ext (mul_inv_cancel₀ z)⟩)

theorem finiteOver (C : Divisor Y) (x : Y.G.X) :
    {V | Over C x V ∧ V ≠ ⊤}.Finite := by
  by_cases h : ∃ V, Over C x V ∧ V ≠ ⊤
  · obtain ⟨W,o,pr⟩ := h
    have miss : ∃ z, z ∉ W := by
      by_contra! bad
      exact pr (top_unique (fun z _ => bad z))
    obtain ⟨z,hz⟩ := miss
    obtain ⟨hx,v⟩ := o
    obtain ⟨b,rfl⟩ := IsLocalRing.residue_surjective (R := O C.val) z
    obtain ⟨a,d,u,e⟩ := (atBranch x C hx).2 b
    let t := genericRead C x hx d
    have nt : t ≠ 0 := (u.map (IsLocalRing.residue (O C.val))).ne_zero
    have inv : t⁻¹ ∉ W := by
      intro m
      have ma := W.toSubring.mul_mem (v a) m
      change IsLocalRing.residue (O C.val) (specialize x C hx a) * t⁻¹ ∈ W at ma
      rw [← e,map_mul] at ma
      change IsLocalRing.residue (O C.val) b * t * t⁻¹ ∈ W at ma
      exact hz (by rwa [mul_inv_cancel_right₀ nt] at ma)
    have nv : ¬IsUnit d := by
      intro g
      obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp g
      have val : t * genericRead C x hx s = 1 :=
        (map_mul _ _ _).symm.trans (by rw [hs,map_one])
      exact inv ((inv_eq_of_mul_eq_one_right val).symm ▸ v s)
    have tr := tinyTrans (Over.base (C := C) (x := x) (V := W) ⟨hx,v⟩) (a := t) (.inr inv) nt
    apply (finiteZeros (curveFull C) t (finiteCurveField C t tr)).subset
    rintro V ⟨o,p⟩
    have sm := overTiny o p hx d nv
    exact ⟨o.base,sm.mem,sm.resolve_left nt⟩
  exact (Set.finite_empty.subset fun V e => h ⟨V,e⟩)

theorem regularLift (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    (r z : ResidueField (O C.val)) (nr : r ≠ 0) (reg : NearZero r z) :
    ∃ a : normalization C x hx, LocalZero C r x (z-a.val) := by
  let s := (finiteOver C x).toFinset
  have base (V) (h : V ∈ s) : Constants V := ((finiteOver C x).mem_toFinset.mp h).1.base
  have pr (V) (h : V ∈ s) : V ≠ ⊤ := ((finiteOver C x).mem_toFinset.mp h).2
  let f (V : ValuationSubring (ResidueField (O C.val))) := if AtZero r V then z else 0
  obtain ⟨c,nc,avoid⟩ := avoidScalar s base r
  let d := algebraMap ℚ (ResidueField (O C.val)) c
  have nd : d ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ _).injective).mpr nc
  let t := r/(1+d*r)
  obtain ⟨a,ha⟩ := approximate (curveFull C) s base pr f t
  have comp (V) (h : V ∈ s) : (a - f V)/r ∈ V := by
    have k := V.toSubring.mul_mem (ha V h) (avoid V h).2
    rwa [show (a-f V)/t * (1+d*r)⁻¹ = (a-f V)/r by
      unfold t; have e : 1+d*r ≠ 0 := (avoid V h).1; rw [div_div_eq_mul_div,mul_div_right_comm,mul_inv_cancel_right₀ e]] at k
  have mem : a ∈ normalization C x hx := by
    rw [localMembership]
    intro V o
    by_cases h : V = ⊤
    · rw [h]; trivial
    have hv : V ∈ s := (finiteOver C x).mem_toFinset.mpr ⟨o,h⟩
    have val := comp V hv
    by_cases t : AtZero r V
    · rw [show f V = z from ite_eq_left t] at val
      have st := V.toSubring.add_mem (V.toSubring.mul_mem val t.2.1) (reg V t)
      rwa [div_mul_cancel₀ _ nr,sub_add_cancel] at st
    have k := ha V hv
    rw [show f V = 0 from ite_eq_right t,sub_zero] at k
    have e : 1+d*r ≠ 0 := (avoid V hv).1
    have m : d⁻¹ ∈ V := by unfold d; rw [← map_inv₀]; exact base _ hv _
    have u := V.toSubring.mul_mem m (V.toSubring.sub_mem V.one_mem (avoid V hv).2)
    have g := V.toSubring.mul_mem k u
    change a / (r/(1+d*r)) * (d⁻¹ * (1 - (1+d*r)⁻¹)) ∈ V at g
    have ueq : 1 - (1+d*r)⁻¹ = d*r/(1+d*r) := by
      rw [sub_eq_iff_eq_add,← one_div,← add_div,add_comm,div_self e]
    rw [ueq,← mul_div_assoc,inv_mul_cancel_left₀ nd,div_mul_cancel₀ _ (div_ne_zero nr e)] at g
    exact g
  refine ⟨⟨a,mem⟩,fun V hv o => ?_⟩
  have p : V ≠ ⊤ := fun h => hv.2.2 (by rw [h]; trivial)
  have k := comp V ((finiteOver C x).mem_toFinset.mpr ⟨o,p⟩)
  rw [show f V = z from ite_eq_left hv] at k
  change (z-a)/r ∈ V
  rw [← neg_sub a z,neg_div]
  exact V.toSubring.neg_mem k

end Places

section LocalData
variable {C : Divisor Y} {r : ResidueField (O C.val)} {x : Y.G.X}

def modZero (C : Divisor Y) (r : ResidueField (O C.val)) (x : Y.G.X) :
    Submodule ℚ (ResidueField (O C.val)) where
  carrier := {z | LocalZero C r x z}
  zero_mem' := by intro V _ _; rw [zero_div]; exact V.zero_mem
  add_mem' := fun a b => LocalZero.add a b
  smul_mem' := by
    intro c a h V v o
    rw [Algebra.smul_def,mul_div_assoc]
    exact V.toSubring.mul_mem (v.1 c) (h V v o)

theorem atZeroProper {V : ValuationSubring (ResidueField (O C.val))} (v : AtZero r V) :
    V ≠ ⊤ := fun e => v.2.2 (by rw [e]; trivial)

theorem zeroFamily (C : Divisor Y) (r : ResidueField (O C.val)) (nr : r ≠ 0)
    (tr : Transcendental ℚ r) (x : Y.G.X) (a : ResidueField (O C.val))
    (ok : ∀ V, AtZero r V → Over C x V → a ∈ V) :
    ∃ z, NearZero r z ∧ LocalZero C r x (z-a) ∧
      ∀ y, x ≠ y → LocalZero C r y z := by
  let h := finiteZeros (curveFull C) r (finiteCurveField C r tr)
  let g (V : ValuationSubring (ResidueField (O C.val))) := if Over C x V then a else 0
  obtain ⟨z,hz⟩ := approximate (curveFull C) h.toFinset
    (fun _ v => (h.mem_toFinset.mp v).1) (fun _ v => atZeroProper (C := C) (h.mem_toFinset.mp v)) g r
  refine ⟨z,fun V v => ?_,fun V v o => ?_,fun y ne V v o => ?_⟩
  · have m : g V ∈ V := by
      unfold g
      split
      next x' => exact ok V v x'
      exact V.zero_mem
    have b := V.toSubring.add_mem (V.toSubring.mul_mem (hz V (h.mem_toFinset.mpr v)) v.2.1) m
    rwa [div_mul_cancel₀ _ nr,sub_add_cancel] at b
  · have b := hz V (h.mem_toFinset.mpr v)
    rwa [show g V = a from ite_eq_left o] at b
  have b := hz V (h.mem_toFinset.mpr v)
  have n : ¬Over C x V := fun ov => ne (uniqueCentre C V (atZeroProper v) ov o)
  rwa [show g V = 0 from ite_eq_right n,sub_zero] at b

theorem noZero (C : Divisor Y) (r : ResidueField (O C.val)) (nr : r ≠ 0)
    (x : Y.G.X) (none : ∀ V, AtZero r V → ¬ Over C x V) : normalizedOrder C r x = 0 := by
  by_cases h : x ≤ C.val
  · let _ := stalkAction C x h
    have eq : divisible (normalization C x h) r = ⊤ := by
      apply top_unique
      intro a _
      exact (principalTest C x h r nr a).mpr (fun V v o => (none V v o).elim)
    rw [normalizedOrder,dite_eq_left h]
    change (Module.length (O x) (normalization C x h ⧸ divisible (normalization C x h) r)).toNat = 0
    rw [eq,Module.length_eq_zero]
    rfl
  rw [normalizedOrder,dite_eq_right h]

theorem closedOver (C : Divisor Y) (x : Y.G.X) {V : ValuationSubring (ResidueField (O C.val))} (o : Over C x V) (p : V ≠ ⊤) :
    IsClosed ({x} : Set Y.G.X) := by
  obtain ⟨hx,mem⟩ := o
  have ne : x ≠ C.val := by
    rintro rfl
    apply p
    apply top_unique
    intro z _
    obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective (R := O C.val) z
    have e : specialize C.val C hx a = a := congrArg
      (fun l => (CommRingCat.Hom.hom l) a) (Y.G.X.presheaf.stalkSpecializes_refl _)
    exact (show genericRead C C.val hx a = _ from congrArg (IsLocalRing.residue _) e) ▸ mem a
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro y m
  have le : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr m)
  change y = x
  by_contra n
  have h := Order.coheight_add_one_le (lt_of_le_not_ge hx (fun j => ne ((Scheme.le_iff_specializes.mp j).antisymm (Scheme.le_iff_specializes.mp hx)).eq))
  rw [R27Intersection68.height] at h
  have low : (1:ℕ∞)+1+1 ≤ 2 :=
    (add_le_add_left h 1).trans ((Order.coheight_add_one_le
      (lt_of_le_not_ge le (fun j => n ((Scheme.le_iff_specializes.mp j).antisymm (Scheme.le_iff_specializes.mp le)).eq))).trans (upper (Y := Y) y))
  norm_num at low

end LocalData

section FibreLength
variable {S : Type} [CommRing S] [IsLocalRing S] [Algebra ℚ S]

theorem lengthRank {M : Type} [AddCommGroup M] [Module S M]
    (fin : IsFiniteLength S M) (fd : Module.Finite ℚ (ResidueField S)) :
    ∀ [Module ℚ M] [IsScalarTower ℚ S M],
      Module.Finite ℚ M ∧
      Module.finrank ℚ M = (Module.length S M).toNat * Module.finrank ℚ (ResidueField S) := by
  induction fin with
  | of_subsingleton =>
    intro a b
    exact ⟨inferInstance,by rw [Module.length_eq_zero_iff.mpr inferInstance,Module.finrank_zero_of_subsingleton]; simp⟩
  | @of_simple_quotient M _ _ N simple _ ih =>
    intro a b
    obtain ⟨I,mx,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp simple
    rw [eq_maximalIdeal mx] at e
    let g : (M ⧸ N) ≃ₗ[ℚ] ResidueField S := e.restrictScalars ℚ
    have fq := Module.Finite.equiv g.symm
    obtain ⟨fn,en⟩ := ih
    have : Module.Finite ℚ (N.restrictScalars ℚ) := fn
    have : Module.Finite ℚ (M ⧸ N.restrictScalars ℚ) := fq
    have := Module.Finite.of_submodule_quotient (N.restrictScalars ℚ)
    refine ⟨inferInstance,?_⟩
    have d := Submodule.finrank_quotient_add_finrank (N.restrictScalars ℚ)
    change Module.finrank ℚ (M ⧸ N) + Module.finrank ℚ N = Module.finrank ℚ M at d
    have finite : Module.length S N ≠ ⊤ := Module.length_ne_top_iff.mpr ‹IsFiniteLength S N›
    rw [← d,g.finrank_eq,en,Module.length_eq_add_of_exact N.subtype N.mkQ
      Subtype.val_injective (Submodule.mkQ_surjective N) (fun x => by
        rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
        exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩),
      Module.length_eq_one_iff.mpr simple,ENat.toNat_add finite (by simp)]
    simp [add_mul,add_comm]

end FibreLength

theorem finiteLayer (C : Divisor Y) (x : Y.G.X) (h : x ≤ C.val)
    (r : ResidueField (O C.val)) (nr : r ≠ 0) :
    let _ := stalkAction C x h
    let N := normalization C x h
    Module.length (O x) (N ⧸ divisible N r) ≠ ⊤ := by
  intro st N
  have : Module.Finite (O x) N := finiteNormalization C x h
  obtain ⟨v,rfl⟩ := IsLocalRing.residue_surjective (R := O C.val) r
  obtain ⟨a,b,u,eq⟩ := (atBranch x C h).2 v
  have rel : genericRead C x h a = IsLocalRing.residue _ v * genericRead C x h b := by
    unfold genericRead
    rw [RingHom.comp_apply,RingHom.comp_apply,← eq,map_mul]
  have na : genericRead C x h a ≠ 0 := rel.symm ▸
    mul_ne_zero nr (u.map (IsLocalRing.residue (O C.val))).ne_zero
  apply finiteTorsion
  intro w
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective (divisible N (IsLocalRing.residue _ v)) w
  refine ⟨branch C x ⊔ Ideal.span {a},finiteOrder C x h (mt (readZero C x h a).mpr na),?_⟩
  intro d hd
  obtain ⟨p,hp,t,ht,rfl⟩ := Submodule.mem_sup.mp hd
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp ht
  rw [← map_smul,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨(b*q) • z,?_⟩
  change genericRead C x h (p+a*q)*z.val =
    IsLocalRing.residue (O C.val) v * (genericRead C x h (b*q)*z.val)
  rw [map_add,(readZero C x h _).mpr hp,zero_add,map_mul,map_mul,rel]
  ring

theorem coordinate (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    (cl : IsClosed ({x} : Set Y.G.X)) (r : ResidueField (O C.val)) (nr : r ≠ 0)
    (tr : Transcendental ℚ r) :
    ∃ u : ResidueField (O C.val) →ₗ[ℚ] BlockAt C r x,
      (∀ z, NearZero r z → (u z = 0 ↔ LocalZero C r x z)) ∧
      ∀ a, ∃ z, NearZero r z ∧ u z = a := by
  let F := ResidueField (O C.val)
  let S := O x
  let _ : Algebra ℚ S := (ratAt Y x).toAlgebra
  let _ := stalkAction C x hx
  have : IsScalarTower ℚ S F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let N := normalization C x hx
  let M := N ⧸ divisible N r
  have deg : Module.finrank ℚ (ResidueField S) = residueDegree Y x := by
    unfold residueDegree
    congr 1
    exact Subsingleton.elim _ _
  have fd : Module.Finite ℚ (ResidueField S) := by
    apply Module.finite_of_finrank_pos
    rw [deg]
    exact degreePos x cl
  obtain ⟨fm,rank⟩ := lengthRank (S := S) (M := M)
    (Module.length_ne_top_iff.mp (finiteLayer C x hx r nr)) fd
  have eq : Module.finrank ℚ M = Module.finrank ℚ (BlockAt C r x) := by
    rw [rank,deg]
    unfold BlockAt
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype,Module.finrank_self,mul_one,Fintype.card_fin,
      Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rw [normalizedOrder,dite_eq_left hx]
  let b : M ≃ₗ[ℚ] BlockAt C r x := LinearEquiv.ofFinrankEq M (BlockAt C r x) eq
  let J := modZero C r x
  let g := (J.mkQ.restrictScalars ℚ).comp (N.val.toLinearMap.restrictScalars ℚ)
  have ker : g.ker = (divisible N r).restrictScalars ℚ := by
    ext z
    rw [LinearMap.mem_ker]
    change J.mkQ z.val = 0 ↔ z ∈ divisible N r
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact (principalTest C x hx r nr z).symm
  let e : M ≃ₗ[ℚ] LinearMap.range g :=
    (Submodule.quotEquivOfEq _ _ ker.symm).trans g.quotKerEquivRange
  let i := (LinearMap.range g).subtype.comp e.toLinearMap
  have inj : Function.Injective i := Subtype.val_injective.comp e.injective
  obtain ⟨j,hj⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr inj)
  let u := b.toLinearMap.comp (j.comp J.mkQ)
  have acts (a : N) : u a.val = b ((divisible N r).mkQ a) := by
    change b (j (i ((divisible N r).mkQ a))) = _
    exact congrArg b (DFunLike.congr_fun hj _)
  have test (z : F) (a : N) (h : LocalZero C r x (z-a.val)) : u z = u a.val := by
    have v : z-a.val ∈ J := h
    rw [← Submodule.ker_mkQ J,LinearMap.mem_ker,map_sub] at v
    exact congrArg (fun t => b (j t)) (sub_eq_zero.mp v)
  refine ⟨u,fun z hz => ?_,fun w => ?_⟩
  · obtain ⟨a,ha⟩ := regularLift C x hx r z nr hz
    rw [test z a ha,acts,map_eq_zero_iff _ b.injective,← LinearMap.mem_ker,Submodule.ker_mkQ]
    refine (principalTest C x hx r nr a).trans ?_
    constructor
    · intro m
      simpa only [sub_add_cancel] using ha.add m
    intro m
    change a.val ∈ J
    rw [show a.val = z - (z-a.val) by abel]
    exact J.sub_mem m ha
  obtain ⟨a,ha⟩ := Submodule.mkQ_surjective (divisible N r) (b.symm w)
  obtain ⟨z,hz,m,_⟩ := zeroFamily C r nr tr x a.val
    (fun V _ o => (localMembership C x hx _).mp a.property V o)
  exact ⟨z,hz,by rw [test z a m,acts,ha,b.apply_symm_apply]⟩

theorem actualPoints (C : Divisor Y) (r : ResidueField (O C.val)) (nr : r ≠ 0)
    (tr : Transcendental ℚ r) : PointTests C r := by
  let h := finiteZeros (curveFull C) r (finiteCurveField C r tr)
  let I := ↥{V | AtZero r V}
  let _ : Fintype I := h.fintype
  choose f hf using fun V : I => centre C V.val V.property.1
  let s := Finset.univ.image f
  have cover (V) (v : AtZero r V) (x) (o : Over C x V) : x ∈ s :=
    Finset.mem_image.mpr ⟨⟨V,v⟩,Finset.mem_univ _,uniqueCentre C V (atZeroProper v) (hf _) o⟩
  refine ⟨s,?_,cover,?_,?_⟩
  · intro x nz
    by_contra m
    exact nz (noZero C r nr x (fun V v o => m (cover _ v _ o)))
  · intro x
    obtain ⟨V,_,e⟩ := Finset.mem_image.mp x.property
    have o : Over C x.val V.val := e ▸ hf V
    exact coordinate C x.val o.choose (closedOver C x.val o (atZeroProper V.property)) r nr tr
  intro x y ne
  obtain ⟨z,hz,k,u⟩ := zeroFamily C r nr tr x.val 1 (fun V _ _ => V.one_mem)
  exact ⟨z,hz,k,u _ (fun e => ne (Subtype.ext e))⟩

open IntermediateField in
theorem actualMap (C : Divisor Y) : MapData C := by
  intro r nr tr
  have ti : Transcendental ℚ r⁻¹ := fun h => tr (by simpa using h.inv)
  have ft := finiteCurveField C r tr
  have inv := affineBasis r⁻¹ ti (finiteCurveField C r⁻¹ ti)
  have eq : ℚ⟮r⁻¹⟯ = ℚ⟮r⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr ((ℚ⟮r⟯).inv_mem (mem_adjoin_simple_self _ _))
    apply adjoin_simple_le_iff.mpr
    simpa using (ℚ⟮r⁻¹⟯).inv_mem (mem_adjoin_simple_self _ _)
  rw [eq] at inv
  exact ⟨⟨_,Module.finrank_pos,affineBasis r tr ft,inv⟩,
    actualPoints C r nr tr,actualPoints C r⁻¹ (inv_ne_zero nr) ti⟩

theorem properTrace (C : Divisor Y) : ProperTrace C := mapTrace C (actualMap C)

theorem actualWork (tails : Tails) : MapWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb C
  exact actualMap C

theorem trace (tails : Tails) :
    Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ C : Divisor Y, ProperTrace C := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb C
  exact properTrace C

theorem rankIff (tails : Tails) : R27Balance69.Cohomology tails ↔ RankWork tails := by
  constructor
  · intro a s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb
    exact (indicesIff.mp (a s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb)).2
  exact cohomology tails (lineWork _ (normalWork _ (mapFibres _ (actualWork _))))

theorem rankSelected (ranks : RankWork R27Transverse67.tails67)
    (w : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  fibreSelected (mapFibres _ (actualWork _)) ranks w payment tv planes

open IntermediateField in
/-- The complete principal degree calculation, with the actual generic
    degree for a nonconstant function and degree zero for every constant. -/
theorem principalDegree (C : Divisor Y) (r : ResidueField (O C.val)) (nr : r ≠ 0) :
    let d := if IsAlgebraic ℚ r then 0 else Module.finrank ℚ⟮r⟯ (ResidueField (O C.val))
    let m := layers Y (normalizedOrder C r)
    let n := layers Y (normalizedOrder C r⁻¹)
    (Function.support m).Finite ∧ (Function.support n).Finite ∧
      (∑ᶠ x, m x) = d ∧ (∑ᶠ x, n x) = d := by
  dsimp only
  by_cases h : IsAlgebraic ℚ r
  · have zero (u : ResidueField (O C.val)) (nu : u ≠ 0) (alg : IsAlgebraic ℚ u) :
        layers Y (normalizedOrder C u) = 0 := by
      funext x
      have e := noZero C u nu x (fun _ v _ => tinyTrans v.1 (.inr v.2.2) nu alg)
      rw [layers,e,zero_mul]
      rfl
    rw [ite_eq_left h,zero r nr h,zero r⁻¹ (inv_ne_zero nr) h.inv]
    simp
  have ti : Transcendental ℚ r⁻¹ := fun a => h (by simpa using a.inv)
  have inv := affineBasis r⁻¹ ti (finiteCurveField C r⁻¹ ti)
  have eq : ℚ⟮r⁻¹⟯ = ℚ⟮r⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr ((ℚ⟮r⟯).inv_mem (mem_adjoin_simple_self _ _))
    apply adjoin_simple_le_iff.mpr
    simpa using (ℚ⟮r⁻¹⟯).inv_mem (mem_adjoin_simple_self _ _)
  rw [eq] at inv
  obtain ⟨fm,sm⟩ := chartDegree Y (pointChart C r nr (affineBasis r h
    (finiteCurveField C r h)) (actualPoints C r nr h))
  obtain ⟨fn,sn⟩ := chartDegree Y (pointChart C r⁻¹ (inv_ne_zero nr) inv
    (actualPoints C r⁻¹ (inv_ne_zero nr) ti))
  rw [ite_eq_right h]
  exact ⟨fm,fn,sm,sn⟩

theorem allPairs (Y : Seat59.Fixed f) :
    ∃ e : Divisor Y → ℤ, Balanced e ∧
      (∀ g : Divisor Y → ℤ, Balanced g → g = e) ∧
      ∀ p : R27Transverse67.Pair Y, Reciprocity (members p).first (members p).second ∧
        diagonal (members p).first (members p).second e = e := by
  obtain ⟨e,he⟩ := (simultaneousCriterion (Y := Y)).mp properTrace
  have b : Balanced e := fun A B s => (he A B s).1
  exact ⟨e,b,fun _ h => uniqueBalance h b,fun p => (he _ _ (pairShift p)).2⟩

/-- The formal top law admits surjective linear maps. This does not
    identify the chosen models with sheaf cohomology. -/
theorem topMaps {H : CurveIndex Y} (F : SurfaceIndex H) (D : Effective Y) (C : Divisor Y) :
    ∃ p : (Fin (F.h2 D) → ℚ) →ₗ[ℚ] (Fin (F.h2 (D+unitCurve C)) → ℚ),
      Function.Surjective p ∧ ∀ z, z ∈ p.ker ↔
        ∀ i : Fin (F.h2 (D+unitCurve C)), z (Fin.castLE (F.top D C) i) = 0 := by
  let e := Fin.castLE (F.top D C)
  let p : (Fin (F.h2 D) → ℚ) →ₗ[ℚ] (Fin (F.h2 (D+unitCurve C)) → ℚ) :=
    LinearMap.pi fun i => LinearMap.proj (e i)
  refine ⟨p,?_,fun z => ?_⟩
  · intro y
    refine ⟨fun i => if h : i.val < F.h2 (D+unitCurve C) then y ⟨i.val,h⟩ else 0,?_⟩
    funext j
    change (if h : j.val < F.h2 (D+unitCurve C) then y ⟨j.val,h⟩ else 0) = y j
    rw [dite_eq_left j.isLt]
  exact ⟨fun h i => congrFun (LinearMap.mem_ker.mp h) i,fun h => funext h⟩

end R27Trace70
end
