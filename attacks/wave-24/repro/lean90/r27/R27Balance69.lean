import R27Intersection68

/-! Cartier restrictions, the integral diagonal, and the plane of the connected pencil. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

open IsLocalRing
namespace R27Balance69
variable {f : R} {Y : Seat59.Fixed f}

/-- Local factoriality in dimension two in the form actually needed.
Modulo a parameter outside P the maximal ideal becomes principal.
Lift a generator and use Nakayama on P, not on the ambient ring. -/
theorem principalAway {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v}) (P : Ideal A)
    (pr : P.IsPrime) (out : u ∉ P) : ∃ b, P = Ideal.span {b} := by
  let I := Ideal.span {u}
  let B := A ⧸ I
  let q := Ideal.Quotient.mk I
  have mu : u ∈ maximalIdeal A := gen.ge (Ideal.subset_span (by simp))
  have proper : I ≠ ⊤ := (lt_of_le_of_lt
    ((Ideal.span_singleton_le_iff_mem _).mpr mu) (maximalIdeal.isMaximal A).lt_top).ne
  have nt : Nontrivial B := (Ideal.Quotient.nontrivial_iff).mpr proper
  have loc := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have lh : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have mg : maximalIdeal B = Ideal.span {q v} := by
    rw [← Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective (maximalIdeal B),
      maximalIdeal_comap q,gen,Ideal.span_insert,Ideal.map_sup,
      show Ideal.map q (Ideal.span {u}) = ⊥ from Ideal.map_quotient_self I,bot_sup_eq,
      Ideal.map_span,Set.image_singleton]
  have lift : ∃ b ∈ P, ∀ x ∈ P, q b ∣ q x := by
    by_cases all : ∀ x ∈ P, q x = 0
    · exact ⟨0,P.zero_mem,fun x hx => all x hx ▸ dvd_zero _⟩
    push Not at all
    obtain ⟨x,hx,nx⟩ := all
    let pred (n : ℕ) := ∃ b ∈ P, ∃ z, IsUnit z ∧ q b = (q v)^n*z
    have ex : ∃ n, pred n := by
      obtain ⟨n,z,hz,e⟩ := Successor63.pure mg nx
      exact ⟨n,x,hx,z,hz,e⟩
    obtain ⟨b,hb,z,hz,e⟩ := Nat.find_spec ex
    refine ⟨b,hb,fun a ha => ?_⟩
    by_cases za : q a = 0
    · rw [za]; exact dvd_zero _
    obtain ⟨n,w,hw,eq⟩ := Successor63.pure mg za
    have le := Nat.find_min' ex (show pred n from ⟨a,ha,w,hw,eq⟩)
    rw [e,eq]
    exact mul_dvd_mul (pow_dvd_pow _ le) (hz.dvd)
  obtain ⟨b,hb,fac⟩ := lift
  refine ⟨b,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hb)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A)
    (IsNoetherian.noetherian P) (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  intro x hx
  obtain ⟨z,hz⟩ := fac x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  have mem : x - b*a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
    (show q (x-b*a) = 0 by rw [map_sub,map_mul,hz]; exact sub_self _)
  obtain ⟨t,et⟩ := Ideal.mem_span_singleton.mp mem
  have ht := (pr.mem_or_mem (et ▸ P.sub_mem hx (P.mul_mem_right _ hb) : u*t ∈ P)).resolve_left out
  rw [show x = b*a + u*t by rw [← et]; ring]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    (Submodule.smul_mem_smul mu ht)

def unitCurve (C : Divisor Y) : Effective Y := Finsupp.single C 1

theorem atCurve (C : Divisor Y) : branch C C.val = maximalIdeal (O C.val) := by
  let z := (lifts C C.val le_rfl).choose
  have eq : z = closedPoint (O C.val) := (Y.G.X.fromSpecStalk C.val).isEmbedding.injective
    ((lifts C C.val le_rfl).choose_spec.trans Scheme.fromSpecStalk_closedPoint.symm)
  rw [branch,dite_eq_left (le_refl C.val)]
  exact congrArg PrimeSpectrum.asIdeal eq

theorem branchPrincipal (C : Divisor Y) (x : Y.G.X) : ∃ t, branch C x = Ideal.span {t} := by
  by_cases h : x ≤ C.val
  · have := Extension.regularSurface Y x
    by_cases e : x = C.val
    · subst x
      rw [atCurve]
      have := dvr C.property
      exact (Submodule.isPrincipal_iff _).mp (IsPrincipalIdealRing.principal _)
    have two := Order.coheight_add_one_le (lt_of_le_not_ge h (fun k => e ((Scheme.le_iff_specializes.mp k).antisymm
      (Scheme.le_iff_specializes.mp h)).eq))
    rw [R27Intersection68.height] at two
    have dim : ringKrullDim (O x) = 2 := (ringKrullDim_stalk_eq_coheight x).trans
      (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) ((upper (Y := Y) x).antisymm two))
    obtain ⟨u,v,gen⟩ := parameters (Y := Y) x dim
    obtain ⟨pr,_⟩ := branchData C x h
    by_cases a : u ∈ branch C x
    · have b : v ∉ branch C x := by
        intro b
        have eq : branch C x = maximalIdeal (O x) := by
          apply le_antisymm (le_maximalIdeal pr.ne_top)
          rw [gen,Ideal.span_insert]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr a)
            ((Ideal.span_singleton_le_iff_mem _).mpr b)
        have eq' : (lifts C x h).choose = closedPoint (O x) := by
          apply PrimeSpectrum.ext
          rw [branch,dite_eq_left h] at eq
          exact eq
        exact e (Scheme.fromSpecStalk_closedPoint.symm.trans
          ((congrArg (Y.G.X.fromSpecStalk x) eq'.symm).trans (lifts C x h).choose_spec))
      rw [Set.pair_comm] at gen
      exact principalAway gen _ pr b
    exact principalAway gen _ pr a
  exact ⟨1,by rw [branch,dite_eq_right h,Ideal.span_singleton_one]⟩

def Restriction (C : Divisor Y) (x : Y.G.X) (I J : Ideal (O x)) : Prop :=
  ∃ t : O x, I = Ideal.span {t} ∧
    Function.Injective (fun a : O x ⧸ branch C x => Ideal.Quotient.mk (branch C x) t * a) ∧
    ∃ h : branch C x ≤ J,
      Function.Exact (fun a : O x ⧸ branch C x => Ideal.Quotient.mk (branch C x) t * a)
        (Ideal.Quotient.factor h) ∧ Function.Surjective (Ideal.Quotient.factor h)

theorem restrictExact (C D : Divisor Y) (ne : C ≠ D) (x : Y.G.X) (hc : x ≤ C.val) :
    Restriction C x (branch D x) (branch C x ⊔ branch D x) := by
  obtain ⟨t,ht⟩ := branchPrincipal D x
  have pr := (branchData C x hc).1
  have out : t ∉ branch C x := by
    intro ht'
    have le : branch D x ≤ branch C x := ht.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr ht')
    by_cases hd : x ≤ D.val
    · have h := (branchData D x hd).2 _ pr le
      have e : (⟨branch C x,pr⟩ : PrimeSpectrum (O x)) = (lifts C x hc).choose := by
        apply PrimeSpectrum.ext
        change branch C x = _
        rw [branch,dite_eq_left hc]
      rw [e,(lifts C x hc).choose_spec] at h
      exact ne (sameCurve C D h)
    rw [branch,dite_eq_right hd] at le
    exact pr.ne_top (top_unique le)
  let q := Ideal.Quotient.mk (branch C x)
  have nz : q t ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp out
  refine ⟨t,ht,fun _ _ e => mul_left_cancel₀ nz e,le_sup_left,?_,
    Ideal.Quotient.factor_surjective _⟩
  intro y
  rw [← RingHom.mem_ker,Ideal.Quotient.factor_ker,Ideal.map_sup,Ideal.map_quotient_self,
    bot_sup_eq,ht,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  exact ⟨fun ⟨z,e⟩ => ⟨z,e.symm⟩,fun ⟨z,e⟩ => ⟨z,e.symm⟩⟩

/-- Stalk of the ideal of an effective divisor. Global sections of its
inverse below are computed inside the actual surface function field. -/
def lineIdeal (A : Effective Y) (x : Y.G.X) : Ideal (O x) :=
  A.prod fun D m => (branch D x)^m

theorem lineAdd (A B : Effective Y) (x : Y.G.X) :
    lineIdeal (A+B) x = lineIdeal A x * lineIdeal B x :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem lineSingle (C : Divisor Y) (x : Y.G.X) : lineIdeal (unitCurve C) x = branch C x := by
  rw [lineIdeal,unitCurve,Finsupp.prod_single_index (by simp)]
  exact pow_one _


theorem branchNonzero (C : Divisor Y) (x : Y.G.X) : branch C x ≠ ⊥ := by
  intro h
  by_cases hc : x ≤ C.val
  · have sp : genericPoint Y.G.X ∈ Set.range (Y.G.X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact genericPoint_specializes x
    obtain ⟨z,hz⟩ := sp
    have le := (branchData C x hc).2 z.asIdeal z.isPrime (h ▸ bot_le)
    change Y.G.X.fromSpecStalk x z ≤ C.val at le
    rw [hz] at le
    have eq := ((Scheme.le_iff_specializes.mp le).antisymm (genericPoint_specializes C.val)).eq
    have a := R27Intersection68.height C
    rw [eq] at a
    have mx : IsMax (genericPoint Y.G.X) := fun y _ =>
      Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
    rw [Order.coheight_eq_zero.mpr mx] at a
    exact zero_ne_one a
  rw [branch,dite_eq_right hc] at h
  exact top_ne_bot h

theorem lineGenerator (A : Effective Y) (x : Y.G.X) :
    ∃ t : O x, t ≠ 0 ∧ lineIdeal A x = Ideal.span {t} := by
  induction A using Finsupp.induction_linear with
  | zero => exact ⟨1,one_ne_zero,by simp [lineIdeal]⟩
  | add A B i j =>
    obtain ⟨a,na,ha⟩ := i
    obtain ⟨b,nb,hb⟩ := j
    exact ⟨a*b,mul_ne_zero na nb,by rw [lineAdd,ha,hb,Ideal.span_singleton_mul_span_singleton]⟩
  | single C m =>
    obtain ⟨t,ht⟩ := branchPrincipal C x
    have nz : t ≠ 0 := fun e => branchNonzero C x (ht.trans (Ideal.span_singleton_eq_bot.mpr e))
    refine ⟨t^m,pow_ne_zero m nz,?_⟩
    rw [lineIdeal,Finsupp.prod_single_index (by simp)]
    exact (congrArg (· ^ m) ht).trans (Ideal.span_singleton_pow _ _)

theorem lineAt (A : Effective Y) (C : Divisor Y) :
    lineIdeal A C.val = maximalIdeal (O C.val) ^ A C := by
  unfold lineIdeal Finsupp.prod
  rw [Finset.prod_eq_single C]
  · exact congrArg (· ^ A C) (atCurve C)
  · intro D _ ne
    have h : ¬ C.val ≤ D.val := fun le => ne (sameCurve _ _ le).symm
    change branch D C.val ^ A D = 1
    rw [branch,dite_eq_right h,← Ideal.one_eq_top,one_pow]
  intro h
  change branch C C.val ^ A C = 1
  rw [Finsupp.notMem_support_iff.mp h,pow_zero]

theorem specializeMem (C : Divisor Y) (x : Y.G.X) (hc : x ≤ C.val) :
    Ideal.map (Y.G.X.presheaf.stalkSpecializes (Scheme.le_iff_specializes.mp hc)).hom
      (branch C x) ≤ maximalIdeal (O C.val) := by
  suffices aux : ∀ (z : PrimeSpectrum (O x)) (sp : Y.G.X.fromSpecStalk x z ⤳ x),
      Ideal.map (Y.G.X.presheaf.stalkSpecializes sp).hom z.asIdeal ≤
        maximalIdeal (O (Y.G.X.fromSpecStalk x z)) by
    rw [branch,dite_eq_left hc]
    exact (by
      have H := aux (lifts C x hc).choose
      rw [(lifts C x hc).choose_spec] at H
      exact H _)
  intro z sp
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr unit
  have hu := unit.map (atPrime x z)
  rw [primeSpec x z sp] at hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mp hu hr

theorem sectionTest (A : Effective Y) (n : ℕ) (q : FF Y) :
    poleBound A n q ↔ ∀ x : Y.G.X, ∀ t ∈ lineIdeal (n • A) x,
      regularAt x (q * atG (Y := Y) x t) := by
  constructor
  · intro h x t ht
    apply extendAt
    intro C hc
    let sp := Scheme.le_iff_specializes.mp hc
    let l := (Y.G.X.presheaf.stalkSpecializes sp).hom
    have le : lineIdeal (n • A) x ≤ branch C x ^ ((n • A) C) := by
      by_cases m : C ∈ (n • A).support
      · exact Ideal.prod_le_inf.trans (Finset.inf_le m)
      rw [Finsupp.notMem_support_iff.mp m,pow_zero,Ideal.one_eq_top]
      exact le_top
    have mem := Ideal.mem_map_of_mem l (le ht)
    rw [Ideal.map_pow,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at mem
    have hz := h C (l t) ((Ideal.pow_right_mono (specializeMem C x hc) _) mem)
    rw [fieldSpec x sp t] at hz
    exact hz
  intro h C t ht
  apply h C.val t
  rw [lineAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]
  exact ht

attribute [local instance] rat

def sections (A : Effective Y) : Submodule ℚ (FF Y) where
  carrier := {q | ∀ x : Y.G.X, ∀ t ∈ lineIdeal A x, regularAt x (q * atG (Y := Y) x t)}
  zero_mem' := by
    intro x t _
    exact ⟨0,by simp⟩
  add_mem' := by
    intro q r hq hr x t ht
    obtain ⟨v,hv⟩ := hq x t ht
    obtain ⟨w,hw⟩ := hr x t ht
    exact ⟨v+w,by rw [map_add,hv,hw,add_mul]⟩
  smul_mem' := by
    intro c q hq x t ht
    obtain ⟨v,hv⟩ := hq x t ht
    have e : atG (Y := Y) x (ratAt Y x c) = algebraMap ℚ (FF Y) c :=
      atGerm x (U := ⊤) trivial ((Y.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom) c)
    exact ⟨ratAt Y x c * v,by rw [map_mul,e,hv,Algebra.smul_def,mul_assoc]⟩

theorem poles_eq (A : Effective Y) (n : ℕ) : poles A n = sections (n • A) := by
  ext q
  exact sectionTest A n q

/-- Equality of fractional lines in codimension one with one global scalar.
The two generators are nonzero as their spans are DVR powers. -/
def Shift (A B : Effective Y) : Prop :=
  ∃ q : FF Y, q ≠ 0 ∧ ∀ D : Divisor Y, ∃ a b : O D.val,
    Ideal.span {a} = maximalIdeal (O D.val) ^ A D ∧
    Ideal.span {b} = maximalIdeal (O D.val) ^ B D ∧
    atG (Y := Y) D.val a = q * atG (Y := Y) D.val b

theorem pairShift (p : R27Transverse67.Pair Y) :
    Shift (members p).first (members p).second := by
  let B := (members p).basis
  let z := genericPoint Y.G.X
  let a := localRead p B p.u z
  let b := localRead p B p.v z
  have na : a ≠ 0 := nowhereZeroGerm p B p.u p.un z
  have nb : b ≠ 0 := nowhereZeroGerm p B p.v p.vn z
  refine ⟨a/b,div_ne_zero na nb,fun D => ⟨_,_,(members p).ordU D,(members p).ordV D,?_⟩⟩
  obtain ⟨U,i,hx,u,hu⟩ := display p B p.u D.val
  obtain ⟨V,j,hy,v,hv⟩ := display p B p.v D.val
  have hz := (genericPoint_specializes D.val).mem_open U.isOpen hx
  have hw := (genericPoint_specializes D.val).mem_open V.isOpen hy
  change atG (Y := Y) D.val (localRead p B p.u D.val) =
    (localRead p B p.u z / localRead p B p.v z) * atG (Y := Y) D.val (localRead p B p.v D.val)
  rw [div_mul_eq_mul_div,eq_div_iff (show localRead p B p.v z ≠ 0 from nb),hu D.val hx,hv D.val hy,hu z hz,hv z hw,
      map_mul,map_mul,atGerm,atGerm]
  ring

theorem orderExists (D : Divisor Y) (a : O D.val) (nz : a ≠ 0) :
    ∃ n : ℕ, Ideal.span {a} = maximalIdeal (O D.val) ^ n := by
  have := Extension.regularSurface Y D.val
  have d := dvr D.property
  have all : ∀ I : Ideal (O D.val), I ≠ ⊥ → ∃ n : ℕ, I = maximalIdeal (O D.val) ^ n :=
    ((IsDiscreteValuationRing.TFAE (O D.val) (IsDiscreteValuationRing.not_isField _)).out 1 7).mp d
  exact all _ (mt Ideal.span_singleton_eq_bot.mp nz)

/-- Move one copy of C off itself. At C use a uniformizer. At every
other prime write that same rational function as a fraction. Both
supports lie in the complement of a single dense basic open plus C. -/
theorem move (C : Divisor Y) :
    ∃ M N : Effective Y, M C = 0 ∧ N C = 0 ∧ Shift (unitCurve C + M) N := by
  have := Extension.regularSurface Y C.val
  have := dvr C.property
  obtain ⟨t,ht⟩ := (Submodule.isPrincipal_iff _).mp
    (IsPrincipalIdealRing.principal (maximalIdeal (O C.val)))
  have nt : t ≠ 0 := by
    intro e
    exact IsDiscreteValuationRing.not_isField (O C.val)
      (isField_iff_maximalIdeal_eq.mpr (ht.trans (Ideal.span_singleton_eq_bot.mpr e)))
  let q := atG (Y := Y) C.val t
  have nq : q ≠ 0 := (map_ne_zero_iff _ (atGinj C.val)).mpr nt
  obtain ⟨U,hU,w,hw⟩ := Y.G.X.presheaf.exists_germ_eq (x := C.val) t
  have hη := (genericPoint_specializes C.val).mem_open U.isOpen hU
  have atη : (Y.G.X.presheaf.germ U _ hη).hom w = q :=
    (atGerm C.val hU w).symm.trans (congrArg (atG (Y := Y) C.val) hw)
  have openη : genericPoint Y.G.X ∈ Y.G.X.basicOpen w :=
    (Y.G.X.mem_basicOpen w _ hη).mpr (isUnit_iff_ne_zero.mpr (atη ▸ nq))
  let Z : Set Y.G.X := (Y.G.X.basicOpen w : Set Y.G.X)ᶜ
  have fin := (finiteCurves (Y := Y) Z (Y.G.X.basicOpen w).isOpen.isClosed_compl
    (not_not.mpr openη)).insert C
  have ind (D : Divisor Y) : ∃ m n : ℕ,
      (D = C → m = 1 ∧ n = 0) ∧ (D ≠ C → D.val ∉ Z → m = 0 ∧ n = 0) ∧
      ∃ a b : O D.val, Ideal.span {a} = maximalIdeal (O D.val) ^ m ∧
        Ideal.span {b} = maximalIdeal (O D.val) ^ n ∧
        atG (Y := Y) D.val a = q * atG (Y := Y) D.val b := by
    by_cases e : D = C
    · subst D
      exact ⟨1,0,fun _ => ⟨rfl,rfl⟩,fun h => (h rfl).elim,t,1,by rw [pow_one,ht],
        by simp,by simp [q]⟩
    by_cases outside : D.val ∈ Z
    · obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (O D.val) q
      have nb := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have na : a ≠ 0 := by
        intro z
        apply nq
        rw [← h,z,map_zero,zero_div]
      obtain ⟨m,hm⟩ := orderExists D a na
      obtain ⟨n,hn⟩ := orderExists D b nb
      exact ⟨m,n,fun he => (e he).elim,fun _ k => (k outside).elim,a,b,hm,hn,
        (div_eq_iff ((map_ne_zero_iff _ (atGinj D.val)).mpr nb)).mp h⟩
    have inside : D.val ∈ Y.G.X.basicOpen w := not_not.mp outside
    have h := Y.G.X.basicOpen_le w inside
    exact ⟨0,0,fun he => (e he).elim,fun _ _ => ⟨rfl,rfl⟩,_,1,
      (Ideal.span_singleton_eq_top.mpr ((Y.G.X.mem_basicOpen w D.val h).mp inside)).trans
        (by simp),by simp,by rw [map_one,mul_one]; exact (atGerm D.val h w).trans atη⟩
  choose m n hm hn h using ind
  have fm : (Function.support m).Finite := by
    apply fin.subset
    intro D hD
    by_cases e : D = C
    · exact Set.mem_insert_iff.mpr (.inl e)
    exact Set.mem_insert_iff.mpr (.inr (by by_contra k; exact hD (hn D e k).1))
  have fn : (Function.support n).Finite := by
    apply fin.subset
    intro D hD
    by_cases e : D = C
    · exact Set.mem_insert_iff.mpr (.inl e)
    exact Set.mem_insert_iff.mpr (.inr (by by_contra k; exact hD (hn D e k).2))
  let A := Finsupp.ofSupportFinite m fm
  have one : A C = 1 := (hm C rfl).1
  refine ⟨A.erase C,Finsupp.ofSupportFinite n fn,Finsupp.erase_same,(hm C rfl).2,q,nq,?_⟩
  rw [unitCurve,← one,Finsupp.single_add_erase]
  exact h

/-- The moving relation is stable under any common twist. -/
theorem shiftAdd {A B : Effective Y} (h : Shift A B) (L : Effective Y) :
    Shift (L+A) (L+B) := by
  obtain ⟨q,nq,h⟩ := h
  refine ⟨q,nq,fun D => ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := h D
  have := Extension.regularSurface Y D.val
  have := dvr D.property
  obtain ⟨t,ht⟩ := (Submodule.isPrincipal_iff _).mp
    (IsPrincipalIdealRing.principal (maximalIdeal (O D.val) ^ L D))
  refine ⟨t*a,t*b,?_,?_,?_⟩
  · rw [Finsupp.add_apply,pow_add,ht,← ha,Ideal.span_singleton_mul_span_singleton]
  · rw [Finsupp.add_apply,pow_add,ht,← hb,Ideal.span_singleton_mul_span_singleton]
  rw [map_mul,map_mul,e,mul_left_comm]

/-- Rational multiplication on the actual section spaces, in both directions. -/
theorem scaleSections {A B : Effective Y} (h : Shift A B) :
    ∃ q : FF Y, q ≠ 0 ∧ ∀ r : FF Y, r ∈ sections A ↔ r*q ∈ sections B := by
  obtain ⟨q,nq,h⟩ := h
  refine ⟨q,nq,fun r => ?_⟩
  have one (L : Effective Y) : poles L 1 = sections L := by rw [poles_eq,one_smul]
  rw [← one,← one]
  change poleBound A 1 r ↔ poleBound B 1 (r*q)
  simp only [poleBound,one_mul]
  constructor
  · intro hr C t ht
    obtain ⟨a,b,ha,hb,e⟩ := h C
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (hb.symm ▸ ht : t ∈ Ideal.span {b})
    have v := hr C (a*c) (ha ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right a c))
    rw [map_mul,e] at v
    rw [map_mul,mul_assoc,← mul_assoc q]
    exact v
  intro hr C t ht
  obtain ⟨a,b,ha,hb,e⟩ := h C
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (ha.symm ▸ ht : t ∈ Ideal.span {a})
  have v := hr C (b*c) (hb ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right b c))
  rw [map_mul,mul_assoc,← mul_assoc q] at v
  rw [map_mul,e]
  exact v


/- The numerical residue without cohomology. Only relations with BOTH
members avoiding C have to be tested. Even in the presence of a fixed
component this reduction takes place before integer division. -/
theorem shiftSum {A B D E : Effective Y} (h : Shift A B) (k : Shift D E) :
    Shift (A+D) (B+E) := by
  obtain ⟨q,nq,h⟩ := h
  obtain ⟨r,nr,k⟩ := k
  refine ⟨q*r,mul_ne_zero nq nr,fun C => ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := h C
  obtain ⟨d,u,hd,hu,l⟩ := k C
  refine ⟨a*d,b*u,?_,?_,?_⟩
  · rw [Finsupp.add_apply,pow_add,← ha,← hd,Ideal.span_singleton_mul_span_singleton]
  · rw [Finsupp.add_apply,pow_add,← hb,← hu,Ideal.span_singleton_mul_span_singleton]
  rw [map_mul,map_mul,e,l,mul_mul_mul_comm]

theorem shiftPower {A B : Effective Y} (h : Shift A B) (n : ℕ) : Shift (n • A) (n • B) := by
  obtain ⟨q,nq,h⟩ := h
  refine ⟨q^n,pow_ne_zero _ nq,fun C => ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := h C
  refine ⟨a^n,b^n,?_,?_,by rw [map_pow,map_pow,e,mul_pow]⟩
  · rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,mul_comm, pow_mul,← ha,Ideal.span_singleton_pow]
  rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,mul_comm,pow_mul,← hb,Ideal.span_singleton_pow]

theorem cancelCommon {A B : Effective Y} (h : Shift A B) (C : Divisor Y) (eq : A C = B C) :
    Shift (A.erase C) (B.erase C) := by
  obtain ⟨q,nq,h⟩ := h
  refine ⟨q,nq,fun D => ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := h D
  by_cases same : D = C
  · subst D
    rw [eq] at ha
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hb.trans ha.symm)
    have := Extension.regularSurface Y C.val
    have := dvr C.property
    have nb : b ≠ 0 := by
      intro z
      obtain ⟨t,ht⟩ := (Submodule.isPrincipal_iff _).mp
        (IsPrincipalIdealRing.principal (maximalIdeal (O C.val)))
      have nt : t ≠ 0 := fun l => IsDiscreteValuationRing.not_isField _
        (isField_iff_maximalIdeal_eq.mpr (ht.trans (Ideal.span_singleton_eq_bot.mpr l)))
      rw [ht,Ideal.span_singleton_pow] at hb
      exact pow_ne_zero (B C) nt (Ideal.span_singleton_eq_bot.mp
        (hb.symm.trans (Ideal.span_singleton_eq_bot.mpr z)))
    refine ⟨u,1,by rw [Finsupp.erase_same,pow_zero,Ideal.one_eq_top,
      Ideal.span_singleton_eq_top.mpr u.isUnit],by simp,?_⟩
    rw [← hu,map_mul,mul_comm] at e
    rw [map_one,mul_one]
    exact mul_right_cancel₀ ((map_ne_zero_iff _ (atGinj C.val)).mpr nb) e
  rw [Finsupp.erase_ne same,Finsupp.erase_ne same]
  exact ⟨a,b,ha,hb,e⟩

def ProperTrace (C : Divisor Y) : Prop :=
  ∀ U V : Effective Y, U C = 0 → V C = 0 → Shift U V → away U C = away V C

theorem neutral (C : Divisor Y) (h : ProperTrace C) {A B : Effective Y} (s : Shift A B)
    (eq : A C = B C) : away A C = away B C := by
  have eraseAway (L : Effective Y) : away (L.erase C) C = away L C := by
    conv => rhs; rw [← Finsupp.single_add_erase C L]
    unfold away
    rw [Finsupp.sum_add_index',Finsupp.sum_single_index (by simp)]
    · simp
    · simp
    intro i m n
    by_cases e : i = C <;> simp [e,add_mul]
  rw [← eraseAway A,← eraseAway B]
  exact h _ _ Finsupp.erase_same Finsupp.erase_same (cancelCommon s C eq)

theorem traceBalance (C : Divisor Y) (h : ProperTrace C)
    {M N : Effective Y} (hm : M C = 0) (hn : N C = 0) (m : Shift (unitCurve C + M) N)
    {A B : Effective Y} (s : Shift A B) :
    diff A B C * (away N C - away M C) = gap A B C := by
  have opp : Shift N (unitCurve C + M) := by
    obtain ⟨q,nq,e⟩ := m
    refine ⟨q⁻¹,inv_ne_zero nq,fun D => ?_⟩
    obtain ⟨a,b,ha,hb,ef⟩ := e D
    exact ⟨b,a,hb,ha,by rw [ef,inv_mul_cancel_left₀ nq]⟩
  have t := shiftSum (shiftSum s (shiftPower m (B C))) (shiftPower opp (A C))
  have v := neutral C h t (by simp [unitCurve,hm,hn,add_comm])
  have w (U : Effective Y) : away U C = dot 0 U (unitCurve C) := by
    rw [unitCurve,R27Intersection68.column]
    simp
  rw [w,w] at v
  have z : dot 0 (unitCurve C) (unitCurve C) = 0 := by simp [unitCurve,dot,entry]
  simp only [map_add,map_nsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    nsmul_eq_mul,z,zero_add] at v
  unfold diff gap
  rw [w,w,w,w]
  linear_combination v

theorem properCriterion (C : Divisor Y) :
    ProperTrace C ↔ ∃! e : ℤ, ∀ A B : Effective Y, Shift A B → diff A B C * e = gap A B C := by
  constructor
  · intro h
    obtain ⟨M,N,hm,hn,m⟩ := move C
    refine ⟨_,fun _ _ s => traceBalance C h hm hn m s,fun e he => ?_⟩
    have u := he _ _ m
    rw [diff,Finsupp.add_apply,unitCurve,Finsupp.single_eq_same,hm,hn] at u
    norm_num at u
    exact u.trans (traceBalance C h hm hn m m |>.symm.trans (by simp [diff,unitCurve,hm,hn]))
  rintro ⟨e,he,_⟩ U V hu hv s
  have eq := he U V s
  rw [diff,hu,hv,gap] at eq
  simp at eq
  omega

theorem simultaneousCriterion :
    (∀ C : Divisor Y, ProperTrace C) ↔
      ∃ e : Divisor Y → ℤ, ∀ A B : Effective Y, Shift A B →
        (∀ C, diff A B C * e C = gap A B C) ∧ Reciprocity A B ∧ diagonal A B e = e := by
  constructor
  · intro t
    choose e he using fun C => ((properCriterion C).mp (t C)).exists
    refine ⟨e,fun A B h => ⟨fun C => he C A B h,fun C => ⟨e C,(he C A B h).symm⟩,?_⟩⟩
    funext C
    unfold diagonal
    split
    · rfl
    next nz => rw [← he C A B h,Int.mul_ediv_cancel_left _ nz]
  rintro ⟨e,h⟩ C U V hu hv s
  have k := (h U V s).1 C
  rw [diff,hu,hv,gap] at k
  simp at k
  omega

def mass (J : ∀ x : Y.G.X, Ideal (O x)) (x : Y.G.X) : ℕ :=
  (Module.length (O x) (O x ⧸ J x)).toNat * residueDegree Y x

theorem massEq (C D : Divisor Y) (x : Y.G.X) :
    mass (Y := Y) (fun y => branch C y ⊔ branch D y) x = contribution C D x := by
  rw [mass,contribution]
  split
  · rfl
  next h =>
    have e : branch C x ⊔ branch D x = ⊤ := by
      by_cases hc : x ≤ C.val
      · rw [sup_comm,branch,dite_eq_right (fun hd => h ⟨hc,hd⟩),top_sup_eq]
      rw [branch,dite_eq_right hc,top_sup_eq]
    rw [e,Module.length_eq_zero]
    simp

/-- The unproved curve cohomology input. chi C A denotes the Euler
characteristic of O(A) restricted to C. The second law is additivity for
an injective twist with a zero-dimensional cokernel, given by stalks.
It does not prescribe a self-intersection or any pairing. -/
structure CurveIndex (Y : Seat59.Fixed f) where
  chi : Divisor Y → Effective Y → ℤ
  invariant : ∀ C A B, Shift A B → chi C A = chi C B
  torsion : ∀ (C : Divisor Y) (L A : Effective Y) (J : ∀ x : Y.G.X, Ideal (O x)),
    (∀ x, x ≤ C.val → Restriction C x (lineIdeal A x) (J x)) →
    {x | J x ≠ ⊤}.Finite →
    (∀ x, J x ≠ ⊤ → x ≤ C.val ∧ IsClosed ({x} : Set Y.G.X) ∧
      Module.length (O x) (O x ⧸ J x) < ⊤) →
    chi C (L+A) - chi C L = (↑(∑ᶠ x, mass (Y := Y) J x) : ℤ)

variable (H : CurveIndex Y)

theorem offDiagonal (C D : Divisor Y) (ne : C ≠ D) (L : Effective Y) :
    H.chi C (L+unitCurve D) - H.chi C L = (meet D C : ℤ) := by
  let J (x : Y.G.X) := branch C x ⊔ branch D x
  have cut (x : Y.G.X) (h : J x ≠ ⊤) : x ≤ C.val ∧ x ≤ D.val := by
    constructor
    · by_contra bad
      apply h
      unfold J
      rw [branch,dite_eq_right bad,top_sup_eq]
    · by_contra bad
      apply h
      unfold J
      rw [sup_comm,branch,dite_eq_right bad,top_sup_eq]
  rw [H.torsion C L (unitCurve D) J,meetSymm D C,meet]
  · exact congrArg Nat.cast (congrArg finsum (funext (massEq C D)))
  · intro x hx
    rw [lineSingle]
    exact restrictExact C D ne x hx
  · exact (meetingsFinite C D ne).subset (fun x h => cut x h)
  intro x hx
  obtain ⟨a,b⟩ := cut x hx
  exact ⟨a,special C D ne a b,(properLocal C D x ne a b).2⟩

/-- Induction by adding exactly one prime at a time. -/
theorem byCurve {Q : Effective Y → Prop} (zero : Q 0)
    (step : ∀ A C, Q A → Q (A+unitCurve C)) (A : Effective Y) : Q A := by
  induction A using Finsupp.induction₂ with
  | zero => exact zero
  | add_single D m A _ _ ih =>
    suffices ∀ n, Q (A+Finsupp.single D n) from this m
    intro n
    induction n with
    | zero => simpa using ih
    | succ n h =>
      rw [Finsupp.single_add,← add_assoc]
      exact step _ _ h

/-- The diagonal is the degree of O(C)|C, with the very same chi. -/
def selfDegree (C : Divisor Y) : ℤ := H.chi C (unitCurve C) - H.chi C 0

theorem awayStep (C : Divisor Y) (A : Effective Y) (D : Divisor Y) (ne : C ≠ D) :
    away (A+unitCurve D) C = away A C + (meet D C : ℤ) := by
  unfold away unitCurve
  rw [Finsupp.sum_add_index',Finsupp.sum_single_index (by simp)]
  · simp [Ne.symm ne]
  · simp
  intro i a b
  by_cases e : i = C <;> simp [e,add_mul]

theorem avoid (C : Divisor Y) (L A : Effective Y) (ha : A C = 0) :
    H.chi C (L+A) = H.chi C L + away A C := by
  induction A using byCurve with
  | zero => simp [away]
  | step A D ih =>
    have ne : C ≠ D := by
      rintro rfl
      simp [unitCurve] at ha
    rw [Finsupp.add_apply] at ha
    have m : A C = 0 := by omega
    rw [← add_assoc,awayStep C A D ne,← add_assoc,← ih m]
    exact sub_eq_iff_eq_add'.mp (offDiagonal H C D ne (L+A))

theorem sameStep (C : Divisor Y) (L : Effective Y) :
    H.chi C (L+unitCurve C) - H.chi C L = selfDegree H C := by
  obtain ⟨M,N,hm,hn,h⟩ := move C
  have e := H.invariant C _ _ (shiftAdd h L)
  have a := H.invariant C _ _ h
  rw [← add_assoc,avoid H C _ M hm,avoid H C _ N hn] at e
  have b := avoid H C 0 N hn
  rw [zero_add] at b
  rw [avoid H C _ M hm,b] at a
  unfold selfDegree
  omega

theorem curveDegree (C : Divisor Y) (L A : Effective Y) :
    H.chi C (L+A) = H.chi C L + dot (selfDegree H) A (unitCurve C) := by
  induction A using byCurve with
  | zero => simp
  | step A D ih =>
    rw [← add_assoc,map_add,AddMonoidHom.add_apply,← add_assoc,← ih]
    have unit : dot (selfDegree H) (unitCurve D) (unitCurve C) = entry (selfDegree H) D C := by
      simp [unitCurve,dot]
    rw [unit,entry]
    by_cases e : D = C
    · subst D
      rw [ite_eq_left rfl]
      exact sub_eq_iff_eq_add'.mp (sameStep H C _)
    rw [ite_eq_right e]
    exact sub_eq_iff_eq_add'.mp (offDiagonal H C D (Ne.symm e) _)

theorem balance {A B : Effective Y} (h : Shift A B) (C : Divisor Y) :
    diff A B C * selfDegree H C = gap A B C := by
  have a := curveDegree H C 0 A
  have b := curveDegree H C 0 B
  rw [zero_add,H.invariant C A B h,unitCurve,R27Intersection68.column] at a
  rw [zero_add,unitCurve,R27Intersection68.column] at b
  unfold diff gap
  linear_combination b - a

theorem movedDegree (C : Divisor Y) {M N : Effective Y} (hm : M C = 0) (hn : N C = 0)
    (h : Shift (unitCurve C + M) N) : selfDegree H C = away N C - away M C := by
  have e := balance H h C
  have a : away (unitCurve C + M) C = away M C := by
    unfold away unitCurve
    rw [Finsupp.sum_add_index',Finsupp.sum_single_index (by simp)]
    · simp
    · simp
    intro i m n
    by_cases k : i = C <;> simp [k,add_mul]
  rw [gap,a,diff,Finsupp.add_apply,unitCurve,Finsupp.single_eq_same,hm,hn] at e
  simpa using e

include H in
theorem divides {A B : Effective Y} (h : Shift A B) : Reciprocity A B :=
  fun C => ⟨selfDegree H C,(balance H h C).symm⟩

theorem unchanged {A B : Effective Y} (h : Shift A B) :
    diagonal A B (selfDegree H) = selfDegree H := by
  funext C
  unfold diagonal
  split
  · rfl
  next nz => rw [← balance H h C,Int.mul_ediv_cancel_left _ nz]

/-- Keep the surface inputs distinct. The last arrow in the restriction
sequence surjects on H², so an upper bound suffices, with no vanishing,
duality, canonical class, or Riemann–Roch hypothesis. -/
def euler (a b : Effective Y → ℕ) (D : Effective Y) : ℤ :=
  (Module.finrank ℚ (sections D) : ℤ) - a D + b D

structure SurfaceIndex (H : CurveIndex Y) where
  h1 : Effective Y → ℕ
  h2 : Effective Y → ℕ
  restriction : ∀ (D : Effective Y) (C : Divisor Y),
    euler h1 h2 (D + unitCurve C) - euler h1 h2 D = H.chi C (D + unitCurve C)
  top : ∀ (D : Effective Y) (C : Divisor Y), h2 (D + unitCurve C) ≤ h2 D

variable {H} (F : SurfaceIndex H)
abbrev chi (D : Effective Y) : ℤ := euler F.h1 F.h2 D

theorem topBound (D : Effective Y) : F.h2 D ≤ F.h2 0 := by
  induction D using byCurve with
  | zero => exact le_rfl
  | step A C ih => exact (F.top A C).trans ih

theorem polarization (D A : Effective Y) :
    chi F (D + A) - chi F D - chi F A + chi F 0 = dot (selfDegree H) D A := by
  induction A using byCurve with
  | zero => simp
  | step A C ih =>
    have a : chi F (D+A+unitCurve C) - chi F (D+A) = H.chi C (D+A+unitCurve C) :=
      F.restriction _ _
    have b : chi F (A+unitCurve C) - chi F A = H.chi C (A+unitCurve C) := F.restriction _ _
    rw [add_assoc] at a
    have c := curveDegree H C (A+unitCurve C) D
    rw [add_comm _ D] at c
    rw [map_add]
    omega

def slope (A : Effective Y) : ℤ := 2*(chi F A - chi F 0) - dot (selfDegree H) A A

theorem quadratic (A : Effective Y) (n : ℕ) :
    2 * chi F (n • A) = dot (selfDegree H) A A * (n : ℤ)^2 + slope F A * n + 2 * chi F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := polarization F (n • A) A
    rw [map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul] at step
    rw [succ_nsmul,Nat.cast_succ]
    unfold slope at *
    linear_combination ih + 2 * step

def error (A : Effective Y) : ℕ :=
  (slope F A).natAbs + 2 * ((chi F 0).natAbs + F.h2 0)

/-- The same error works already at n = 0. -/
theorem hilbert (A : Effective Y) (sq : 0 < dot (selfDegree H) A A) (n : ℕ) :
    (dot (selfDegree H) A A).toNat * n^2 ≤
      2 * Module.finrank ℚ (poles A n) + error F A * (n+1) := by
  rw [poles_eq]
  have top : chi F (n • A) ≤ (Module.finrank ℚ (sections (n • A)) : ℤ) + F.h2 0 := by
    have := topBound F (n • A)
    unfold chi euler
    omega
  have q := quadratic F A n
  have loss := mul_le_mul_of_nonneg_right
    (show -(slope F A) ≤ (error F A : ℤ) by unfold error; omega) (Int.natCast_nonneg n)
  have b : 2 * ((F.h2 0 : ℤ) - chi F 0) ≤ (error F A : ℤ) := by unfold error; omega
  zify
  rw [Int.toNat_of_nonneg sq.le]
  linear_combination 2 * top + loss + b - q

include F in
theorem estimate (a : Effective Y) : Estimate a (selfDegree H) :=
  fun _ _ A _ sq => ⟨error F A,0,fun n _ => hilbert F A sq n⟩

include F in
theorem integrated (p : R27Transverse67.Pair Y) :
    let a := (members p).first
    let b := (members p).second
    (∀ C, diff a b C * selfDegree H C = gap a b C) ∧
    Reciprocity a b ∧ diagonal a b (selfDegree H) = selfDegree H ∧ Estimate a (selfDegree H) :=
  ⟨balance H (pairShift p),divides H (pairShift p),unchanged H (pairShift p),estimate F _⟩

include F in
theorem numerical (p : R27Transverse67.Pair Y) : Numerical p := by
  obtain ⟨_,dv,di,est⟩ := integrated F p
  exact ⟨dv,selfDegree H,di.symm ▸ est⟩

def Cohomology (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∃ H : CurveIndex Y, Nonempty (SurfaceIndex H)

theorem numbers (tails : Tails) (h : Cohomology tails) : NumericalWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p
  obtain ⟨_,⟨F⟩⟩ := h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb
  exact numerical F p

namespace Plane
open Polynomial
open scoped nonZeroDivisors
attribute [local instance] Extension.op Extension.sep

variable {p : R27Transverse67.Pair Y} {P : Extension Y} {I : R27Transverse67.Intersection p}
  (S : Stein P I) {v : R}

theorem reduced {X Z : Scheme.{0}} (u : X ⟶ Z) [Flat u] [IsPreimmersion u]
    [AlgebraicGeometry.IsIntegral Z] : AlgebraicGeometry.IsReduced X := by
  have (x : X) : _root_.IsReduced (O x) := by
    let h := (u.stalkMap x).hom
    let _ := h.toAlgebra
    have : Module.Flat (O (u x)) (O x) := Flat.stalkMap u x
    have : IsLocalHom (algebraMap (O (u x)) (O x)) :=
      inferInstanceAs (IsLocalHom (u.stalkMap x).hom)
    have : Module.FaithfullyFlat (O (u x)) (O x) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    let e : O (u x) ≃+* O x := RingEquiv.ofBijective h
      ⟨RingHom.FaithfullyFlat.injective (f := h) this,SurjectiveOnStalks.stalkMap_surjective u x⟩
    have := Function.Injective.isDomain e.symm e.symm.injective
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem parameterTrans (eq : IntermediateField.adjoin ℚ {inc v} =
    IntermediateField.adjoin ℚ {S.parameter}) : Transcendental ℚ v := by
  apply R27Pencil59.nonconstant
  intro x h
  have m : S.parameter ∈ IntermediateField.adjoin ℚ {inc v} :=
    eq.ge (IntermediateField.mem_adjoin_simple_self _ _)
  obtain ⟨l,r,e⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp m
  have ex : inc v = algebraMap ℚ R27Pencil59.K x := by
    rw [h,IsScalarTower.algebraMap_apply ℚ R R27Pencil59.K]
    rfl
  rw [ex,aeval_algebraMap_apply,aeval_algebraMap_apply,← map_div₀] at e
  exact S.transcendental (e.symm ▸ isAlgebraic_algebraMap _)

abbrev Change (b : T ≃+* R27Fibre60.E v) : Prop :=
  ∀ H : Polynomial ℚ, ((b (rationalInc H) : R27Fibre60.E v) : R27Pencil59.K) =
    aeval S.parameter H

/-- The square for the *second* map, with a possible change of the
parameter on the base. Dominance and reducedness are established on the
scheme-theoretic pullback before invoking separation. -/
theorem square (tr : Transcendental ℚ v) (b : T ≃+* R27Fibre60.E v) (hb : Change S b) :
    IsPullback (spMap (j v)) (spMap ((scalar v).comp b.toRingHom))
      (Y.G.base.ι ≫ S.map) (eta P) := by
  let a := Y.G.base.ι ≫ S.map
  let W := pullback a (eta P)
  let l : W ⟶ sp R := pullback.fst a (eta P)
  let r : W ⟶ sp T := pullback.snd a (eta P)
  let k := spMap ((scalar v).comp b.toRingHom)
  let back := spMap b.symm.toRingHom
  have undo : k ≫ back = spMap (scalar v) := by
    rw [Chart.specComp]
    exact congrArg spMap (RingHom.ext fun x => congrArg (scalar v) (b.apply_symm_apply x))
  have backMono : Mono back := by
    have : back ≫ spMap b.toRingHom = 𝟙 (sp T) := by
      rw [Chart.specComp,show b.symm.toRingHom.comp b.toRingHom = RingHom.id _ from
        RingHom.ext b.symm_apply_apply]
      exact Spec.map_id _
    exact mono_of_mono_fac this
  have e : spMap (j v) ≫ a = k ≫ eta P := Chart.agreement S b hb
  let m : sp (FibreRing v) ⟶ W := pullback.lift (spMap (j v)) k e
  have ml : m ≫ l = spMap (j v) := pullback.lift_fst _ _ _
  have mr : m ≫ r = k := pullback.lift_snd _ _ _
  have : IsPreimmersion (spMap rationalInc) := IsPreimmersion.of_isLocalization ℚ[X]⁰
  have : IsPreimmersion (eta P) := IsPreimmersion.comp _ _
  have : IsPreimmersion l := inferInstanceAs (IsPreimmersion (pullback.fst a (eta P)))
  have : Flat (spMap rationalInc) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T ℚ[X]⁰))
  have : Flat (eta P) := Flat.comp _ _
  have : Flat l := inferInstanceAs (Flat (pullback.fst a (eta P)))
  have := reduced l
  have : IsDomain (FibreRing v) := Function.Injective.isDomain (toField v) (toField_injective v)
  have : IsDominant m := by
    constructor
    intro y
    let x : sp (FibreRing v) := (⊥ : PrimeSpectrum (FibreRing v))
    have bot : l (m x) = (⊥ : PrimeSpectrum R) := by
      rw [← Scheme.Hom.comp_apply,ml]
      change PrimeSpectrum.comap (j v) ⊥ = ⊥
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
      exact Ideal.comap_bot_of_injective _ (j_injective v)
    have sp : m x ⤳ y := by
      apply l.isEmbedding.isInducing.specializes_iff.mp
      rw [bot]
      exact PrimeSpectrum.le_iff_specializes _ _ |>.mp bot_le
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self x)) sp.mem_closure
  have sq := genericSquare tr
  have cond : l ≫ spMap (atBase v) = (r ≫ back) ≫ spMap (param v) := by
    apply ext_of_isDominant_of_isSeparated (spMap (algebraMap ℚ ℚ[X])) (R27Smooth62.ratUnique _ _) m
    rw [← Category.assoc,ml,← Category.assoc,← Category.assoc,mr,undo,sq.w]
  have squareCond (s : PullbackCone a (eta P)) :
      s.fst ≫ spMap (atBase v) = (s.snd ≫ back) ≫ spMap (param v) := by
    let w := pullback.lift s.fst s.snd s.condition
    have wl : w ≫ l = s.fst := pullback.lift_fst _ _ _
    have wr : w ≫ r = s.snd := pullback.lift_snd _ _ _
    rw [← wl,← wr,Category.assoc,cond,Category.assoc,Category.assoc,Category.assoc]
  refine ⟨⟨e⟩,⟨PullbackCone.IsLimit.mk e
    (fun s => sq.lift s.fst (s.snd ≫ back) (squareCond s)) ?_ ?_ ?_⟩⟩
  · intro s
    exact sq.lift_fst _ _ _
  · intro s
    apply (cancel_mono back).mp
    rw [Category.assoc,undo]
    exact sq.lift_snd _ _ _
  intro s z hz hw
  refine sq.hom_ext (hz.trans (sq.lift_fst _ _ _).symm) ?_
  rw [sq.lift_snd,← undo,← Category.assoc,hw]

theorem planeAt (tr : Transcendental ℚ v) (b : T ≃+* R27Fibre60.E v) (hb : Change S b) :
    ∃ i : sp (FibreRing v) ⟶ genericLeaf P S.map,
      IsPullback (spMap (j v)) i Y.G.base.ι (pullback.fst S.map (eta P)) ∧
      i ≫ pullback.snd S.map (eta P) = spMap ((scalar v).comp b.toRingHom) ∧
      IsOpenImmersion i := by
  have h := square S tr b hb
  let k := spMap ((scalar v).comp b.toRingHom)
  let i := pullback.lift (spMap (j v) ≫ Y.G.base.ι) k ((Category.assoc _ _ _).trans h.w)
  have fst : i ≫ pullback.fst S.map (eta P) = spMap (j v) ≫ Y.G.base.ι := pullback.lift_fst _ _ _
  have snd : i ≫ pullback.snd S.map (eta P) = k := pullback.lift_snd _ _ _
  have sq : IsPullback (spMap (j v)) i Y.G.base.ι (pullback.fst S.map (eta P)) := by
    change IsPullback _ k _ _ at h
    rw [← snd] at h
    exact h.of_bot fst.symm (IsPullback.of_hasPullback S.map (eta P))
  exact ⟨i,sq,snd,IsOpenImmersion.of_isPullback sq Y.G.base.openPlane⟩

theorem planeSquare (v : R) (eq : IntermediateField.adjoin ℚ {inc v} =
    IntermediateField.adjoin ℚ {S.parameter}) :
    ∃ (b : T ≃+* R27Fibre60.E v) (i : sp (FibreRing v) ⟶ genericLeaf P S.map),
      Change S b ∧ IsPullback (spMap (j v)) i Y.G.base.ι (pullback.fst S.map (eta P)) ∧
      i ≫ pullback.snd S.map (eta P) = spMap ((scalar v).comp b.toRingHom) ∧
      IsOpenImmersion i := by
  obtain ⟨b,hb⟩ := Chart.changeBase S eq
  obtain ⟨i,h⟩ := planeAt S (parameterTrans S eq) b hb
  exact ⟨b,i,hb,h⟩


/-- A chart supplied geometrically over the parameter field on the actual
plane part of this leaf. No chosen equivalence on the localization. -/
def SplitOpen (P : Extension Y) (u : Y.G.X ⟶ P.T) (t : R27Pencil59.K) : Prop :=
  ∃ v : R, IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {t} ∧
    ∃ (b : T ≃+* R27Fibre60.E v) (a : sp (Polynomial (R27Fibre60.E v)) ⟶ sp R)
      (i : sp (Polynomial (R27Fibre60.E v)) ⟶ genericLeaf P u),
      (∀ H : Polynomial ℚ, ((b (rationalInc H) : R27Fibre60.E v) : R27Pencil59.K) = aeval t H) ∧
      IsPullback a i Y.G.base.ι (pullback.fst u (eta P)) ∧
      i ≫ pullback.snd u (eta P) = spMap (Polynomial.C.comp b.toRingHom)

/-- Contravariance on the two inverse maps. The compatibility with
constants is deduced by surjectivity of b, not by a choice of coordinates. -/
theorem algebraOfIso (b : T ≃+* R27Fibre60.E v)
    (e : sp (Polynomial (R27Fibre60.E v)) ≅ sp (FibreRing v))
    (compatBase : e.hom ≫ spMap ((scalar v).comp b.toRingHom) =
      spMap (Polynomial.C.comp b.toRingHom)) :
    Nonempty (FibreRing v ≃ₐ[R27Fibre60.E v] Polynomial (R27Fibre60.E v)) := by
  let j := (Spec.preimage e.hom).hom
  let k := (Spec.preimage e.inv).hom
  have hj : spMap j = e.hom := Spec.map_preimage _
  have hk : spMap k = e.inv := Spec.map_preimage _
  have jk : j.comp k = RingHom.id _ := by
    have eq : spMap (j.comp k) = spMap (RingHom.id _) := by
      rw [← Chart.specComp,hj,hk,e.hom_inv_id]
      exact (Spec.map_id _).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
  have kj : k.comp j = RingHom.id _ := by
    have eq : spMap (k.comp j) = spMap (RingHom.id _) := by
      rw [← Chart.specComp,hk,hj,e.inv_hom_id]
      exact (Spec.map_id _).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
  let d := RingEquiv.ofRingHom j k jk kj
  rw [← hj,Chart.specComp] at compatBase
  have eq : j.comp ((scalar v).comp b.toRingHom) = Polynomial.C.comp b.toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective compatBase)
  refine ⟨AlgEquiv.ofRingEquiv (f := d) ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := b.surjective x
  exact DFunLike.congr_fun eq y

theorem identify (h : SplitOpen P S.map S.parameter) :
    ∃ v : R, IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter} ∧
      Nonempty (FibreRing v ≃ₐ[R27Fibre60.E v] Polynomial (R27Fibre60.E v)) := by
  obtain ⟨v,eq,b,a,i,hb,sq,hi⟩ := h
  obtain ⟨l,sl,hl,_⟩ := planeAt S (parameterTrans S eq) b hb
  let e := sq.isoPullback ≪≫ sl.isoPullback.symm
  have same : e.hom ≫ l = i := by
    change (sq.isoPullback.hom ≫ sl.isoPullback.inv) ≫ l = i
    rw [Category.assoc,sl.isoPullback_inv_snd,sq.isoPullback_hom_snd]
  refine ⟨v,eq,algebraOfIso b e ?_⟩
  rw [← hl,← Category.assoc,same,hi]

end Plane

namespace Base
open Polynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.gradedAlgebra Extension.op Extension.sep

theorem irreducible : IrreducibleSpace R27Line62.line.T := by
  let G := R27Line62.G
  change IrreducibleSpace (ProjectiveSpectrum G)
  have proper : ¬ HomogeneousIdeal.irrelevant G ≤ ⊥ := by
    intro le
    have mem := le (HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < 1)
      (R27Line62.deg false))
    exact MvPolynomial.X_ne_zero (R := ℚ) false (Ideal.mem_bot.mp mem)
  let z : ProjectiveSpectrum G := ⟨⊥,by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,proper⟩
  have gp : IsGenericPoint z Set.univ := by
    rw [isGenericPoint_def]
    obtain ⟨s,hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus G _).mp
      (isClosed_closure (s := ({z} : Set (ProjectiveSpectrum G))))
    have hz : z ∈ ProjectiveSpectrum.zeroLocus G s := hs ▸ subset_closure (Set.mem_singleton z)
    rw [hs]
    refine Set.eq_univ_of_forall fun y => (ProjectiveSpectrum.mem_zeroLocus G y _).mpr ?_
    exact ((ProjectiveSpectrum.mem_zeroLocus G z _).mp hz).trans
      (show (z.asHomogeneousIdeal : Set R27Line62.S) ⊆ y.asHomogeneousIdeal from
        fun _ h => (show (⊥ : HomogeneousIdeal G) ≤ y.asHomogeneousIdeal from bot_le) h)
  exact (irreducibleSpace_def _).mpr gp.isIrreducible

variable (P : Extension Y)

theorem etaDominant [IrreducibleSpace P.T] : IsDominant (eta P) := by
  have : IsDominant (spMap rationalInc) := by
    constructor
    intro x
    apply closure_mono (Set.singleton_subset_iff.mpr
      (show (⊥ : PrimeSpectrum ℚ[X]) ∈ Set.range (spMap rationalInc) from ⟨(⊥ : PrimeSpectrum T),?_⟩))
    · change x ∈ closure ({⊥} : Set (PrimeSpectrum ℚ[X]))
      rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot]
      trivial
    change PrimeSpectrum.comap rationalInc ⊥ = ⊥
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
    exact Ideal.comap_bot_of_injective _ (RatFunc.algebraMap_injective ℚ)
  exact (IsDominant.comp_iff _ P.chart).mpr
    ⟨P.chart.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

/-- A finite field map and a commuting generic triangle suffice. The
comparison to the actual pullback is proper, a flat mono and dominant.
This does not assume an isomorphism from the shape of a square. -/
theorem generic [IrreducibleSpace P.T] (B : P.T ⟶ P.T) (σ : T →+* T)
    (fin : σ.Finite) (comm : eta P ≫ B = spMap σ ≫ eta P) :
    IsPullback (eta P) (spMap σ) B (eta P) := by
  let W := pullback B (eta P)
  let u : W ⟶ P.T := pullback.fst B (eta P)
  let v : W ⟶ sp T := pullback.snd B (eta P)
  let m : sp T ⟶ W := pullback.lift (eta P) (spMap σ) comm
  have mu : m ≫ u = eta P := pullback.lift_fst _ _ _
  have mv : m ≫ v = spMap σ := pullback.lift_snd _ _ _
  have : IsPreimmersion (spMap rationalInc) := IsPreimmersion.of_isLocalization ℚ[X]⁰
  have : IsPreimmersion (eta P) := IsPreimmersion.comp _ _
  have : IsPreimmersion u := inferInstanceAs (IsPreimmersion (pullback.fst B (eta P)))
  have : IsPreimmersion (m ≫ u) := mu.symm ▸ (inferInstance : IsPreimmersion (eta P))
  have := IsPreimmersion.of_comp m u
  have : IsDominant m := by
    constructor
    intro x
    rw [u.isEmbedding.isInducing.closure_eq_preimage_closure_image,← Set.range_comp]
    change u x ∈ closure (Set.range ⇑(m ≫ u))
    rw [mu]
    exact (etaDominant P).denseRange _
  have : IsSeparated (B ≫ P.π) := (R27Smooth62.ratUnique (B ≫ P.π) P.π).symm ▸ P.sep
  have := IsSeparated.of_comp B P.π
  have : IsSeparated v := inferInstanceAs (IsSeparated (pullback.snd B (eta P)))
  have : IsFinite (m ≫ v) := by rw [mv]; exact (IsFinite.SpecMap_iff _).mpr fin
  have := IsFinite.of_comp m v
  have := surjective_of_isDominant_of_isClosed_range m m.isClosedMap.isClosed_range
  have : Flat (spMap rationalInc) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T ℚ[X]⁰))
  have et : Flat (eta P) := Flat.comp _ _
  have sq : IsPullback (𝟙 (sp T)) m (eta P) u := by
    have e : 𝟙 (sp T) ≫ eta P = m ≫ u := (Category.id_comp _).trans mu.symm
    refine ⟨⟨e⟩,⟨PullbackCone.IsLimit.mk e (fun s => s.fst) (fun _ => Category.comp_id _) ?_ ?_⟩⟩
    · intro s
      apply (cancel_mono u).mp
      rw [Category.assoc,mu,s.condition]
    intro s a h _
    exact (Category.comp_id a).symm.trans h
  have : Flat m := MorphismProperty.of_isPullback sq et
  have := Flat.isIso_of_surjective_of_mono m
  refine (IsPullback.of_hasPullback B (eta P)).of_iso (asIso m).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change u ≫ 𝟙 _ = inv m ≫ eta P
    rw [← mu,IsIso.inv_hom_id_assoc,Category.comp_id]
  · change v ≫ 𝟙 _ = inv m ≫ spMap σ
    rw [← mv,IsIso.inv_hom_id_assoc,Category.comp_id]
  · simp
  · simp

end Base

namespace Connected
open Polynomial
attribute [local instance] Extension.sep
variable {p : R27Transverse67.Pair Y} {P : Extension Y} {I : R27Transverse67.Intersection p}
local notation "K₀" => R27Pencil59.K

def embed (t : K₀) (tr : Transcendental ℚ t) : T →+* K₀ :=
  IsFractionRing.lift (show Function.Injective (aeval (R := ℚ) t).toRingHom from
    transcendental_iff_injective.mp tr)

theorem embedEq (t : K₀) (tr : Transcendental ℚ t) (H : ℚ[X]) :
    embed t tr (rationalInc H) = aeval t H := IsFractionRing.lift_algebraMap _ _

def degree {A B : Type} [Field A] [Field B] (σ : A →+* B) : ℕ :=
  letI := σ.toAlgebra
  Module.finrank A B

theorem degreePos {A B : Type} [Field A] [Field B] (σ : A →+* B) (fin : σ.Finite) :
    0 < degree σ := by
  let _ := σ.toAlgebra
  have : Module.Finite A B := fin
  exact Module.finrank_pos

/-- The remaining connected geometry. Neither the equality for every
presenting g nor the generic pullback is a field. -/
structure Data (p : R27Transverse67.Pair Y) (P : Extension Y) where
  map : Y.G.X ⟶ P.T
  triangle : map ≫ P.π = Y.G.π
  t : K₀
  tr : Transcendental ℚ t
  generic : spMap inc ≫ Y.G.base.ι ≫ map = spMap (aeval (R := ℚ) t).toRingHom ≫ P.chart
  smooth : Smooth (pullback.snd map (eta P))
  integral : GeometricallyIntegral (pullback.snd map (eta P))
  B : P.T ⟶ P.T
  σ : T →+* T
  fin : σ.Finite
  comm : eta P ≫ B = spMap σ ≫ eta P
  value : embed t tr (σ (rationalInc X)) = ratio Y p.m p.u p.v

variable (d : Data p P)

theorem factor : ratio Y p.m p.u p.v ∈ IntermediateField.adjoin ℚ {d.t} := by
  rw [← d.value]
  apply (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective ℚ[X] (d.σ (rationalInc X))
  refine ⟨a,b,?_⟩
  rw [← e,map_div₀]
  exact congrArg₂ (· / ·) (embedEq d.t d.tr a) (embedEq d.t d.tr b)

theorem genericRatio :
    ((embed d.t d.tr).comp d.σ).comp rationalInc =
      eval₂RingHom (inc.comp MvPolynomial.C) (ratio Y p.m p.u p.v) := by
  apply Polynomial.ringHom_ext
  · intro x
    let h := ((embed d.t d.tr).comp d.σ).comp rationalInc
    let k := eval₂RingHom (inc.comp MvPolynomial.C) (ratio Y p.m p.u p.v)
    exact (h.map_rat_algebraMap x).trans (k.map_rat_algebraMap x).symm
  exact d.value.trans (eval₂_X _ _).symm

/-- Separatedness extends equality from the generic field of the given
plane; hence every presentation has this same factorization. -/
theorem every (g : Y.G.X ⟶ P.T) (hg : Ratio.Presents p P g) : d.map ≫ d.B = g := by
  let i : sp R ⟶ Y.G.X := Y.G.base.ι
  have : IsOpenImmersion i := Y.G.base.openPlane
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := Chart.dominant inc inc_injective
  apply ext_of_isDominant_of_isSeparated P.π (R27Smooth62.ratUnique _ _) i
  apply ext_of_isDominant_of_isSeparated P.π (R27Smooth62.ratUnique _ _) (spMap inc)
  unfold i
  have e : spMap inc ≫ Y.G.base.ι ≫ d.map = spMap (embed d.t d.tr) ≫ eta P := by
    erw [d.generic,R27Transverse67.eta,← Category.assoc,Chart.specComp,
        show (embed d.t d.tr).comp rationalInc = (aeval (R := ℚ) d.t).toRingHom from
          RingHom.ext (embedEq d.t d.tr)]
  erw [← Category.assoc Y.G.base.ι,← Category.assoc,e,Category.assoc,d.comm,
    ← Category.assoc,Chart.specComp,R27Transverse67.eta,← Category.assoc,Chart.specComp,genericRatio]
  exact (hg.2 _ inc ((map_ne_zero_iff _ inc_injective).mpr p.vn)).symm

abbrev infinity := Nat.card {x // BoundaryPoint P d.map x}
abbrev hits := Nat.card {x // LevelPoint P d.map x}

/-- Adjunction on the actual smooth geometric leaf, after isotropy. -/
structure MarksData (d : Data p P) where
  genus : ℕ
  puncture : 0 < infinity d
  adjunction : 2 * genus + hits d + infinity d = 2

def Descent (d : Data p P) : Prop :=
  hits d = 1 → infinity d = 1 → Plane.SplitOpen P d.map d.t

def stein (d : Data p P) (a : MarksData d) (I : R27Transverse67.Intersection p)
    (low : Small Y) : Stein P I where
  map := d.map
  triangle := d.triangle
  parameter := d.t
  transcendental := d.tr
  generic := d.generic
  factor := factor d
  smooth := d.smooth
  integral := d.integral
  multiple := degree d.σ
  positive := degreePos d.σ d.fin
  self := 0
  logDegree := 0
  square := by rw [mul_zero,(I.isotropic low).1]
  mixed := by
    obtain ⟨mm,mz⟩ := I.isotropic low
    rw [I.strip.1,map_add,mm,mz,add_zero,mul_zero]
  genus := a.genus
  infinity := infinity d
  hits := hits d
  countInfinity := rfl
  countLevel := rfl
  noncomplete := a.puncture
  signs := by intro _; have := a.puncture; have := a.adjunction; omega
  adjunction := by have := a.adjunction; omega

theorem fixed [IrreducibleSpace P.T] (a : MarksData d) (desc : Descent d) (low : Small Y)
    (g : Y.G.X ⟶ P.T) (hg : Ratio.Presents p P g) :
    Comparison.GenericSquare p (stein d a I low) g ∧ Chart.AffineLeaf (stein d a I low) := by
  refine ⟨⟨d.B,d.σ,every d g hg,Base.generic P d.B d.σ d.fin d.comm⟩,?_⟩
  intro _ _ _ one last
  exact Plane.identify (stein d a I low) (desc one last)

end Connected

/-- No dependency on a presentation. The splitting is only required for
the same connected map under the prescribed one-hit guards. -/
def Geometry (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y P => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
      (∀ x, PrincipalPair p (realized p h).frame x) →
        ∃ d : Connected.Data p P, Nonempty (Connected.MarksData d) ∧ Connected.Descent d

theorem connected (tails : Tails) (w : Geometry tails) : ConnectedWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p h free g hg
  obtain ⟨d,⟨a⟩,desc⟩ := w s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb p h free
  have : IrreducibleSpace P.T := Base.irreducible
  exact ⟨Connected.stein d a (realized p h) low,Connected.fixed d a desc low g hg⟩

theorem incidenceWork (tails : Tails) (h : Cohomology tails) (w : Geometry tails) :
    R27Transverse67.IncidenceWork tails :=
  R27Intersection68.incidenceWork tails (numbers tails h) (connected tails w)

theorem strongestSelected (h : Cohomology R27Transverse67.tails67)
    (w : Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  R27Intersection68.strongestSelected (numbers _ h) (connected _ w) payment tv planes

end R27Balance69
end
