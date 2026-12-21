import R27Blowup60
noncomputable section
namespace Origin62
namespace Rees
open CategoryTheory AlgebraicGeometry Blowup60 Seat58 Seat59 OAI.NumberTheory.Vojta
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1200000
variable {A : Subring Kxy} (I : Ideal A) (d : A)
variable {B : Type} [CommRing B] (f : A →+* B)

abbrev C := patch A I d.val

def base : A →+* C I d := Subring.inclusion (show A ≤ C I d from le_sup_left)

def coeff (a : A) (ha : a ∈ I) : C I d :=
  ⟨a.val/d.val,reesFraction _ _ _ ⟨a,ha,rfl⟩⟩

theorem clears (ne : d.val ≠ 0) (a : A) (ha : a ∈ I) :
    base I d d * coeff I d a ha = base I d a := by
  apply Subtype.ext
  exact mul_div_cancel₀ _ ne

theorem principal (hd : d ∈ I) (ne : d.val ≠ 0) :
    Ideal.map (base I d) I = Ideal.span {base I d d} := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact Ideal.mem_span_singleton.mpr ⟨_,(clears I d ne a ha).symm⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hd))

theorem regular (ne : d.val ≠ 0) : base I d d ∈ (C I d)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (fun e => ne (congrArg Subtype.val e))

theorem clearPower (hd : d ∈ I) (ne : d.val ≠ 0) (z : C I d) :
    ∃ (n : ℕ) (a : A), a ∈ I ^ n ∧ z * base I d d ^ n = base I d a := by
  have hz : z.val ∈ patch A I d.val := z.property
  rw [saturated I d hd ne] at hz
  obtain ⟨n,a,ha,e⟩ := hz
  exact ⟨n,a,ha,Subtype.ext (by rw [Subring.coe_mul,Subring.coe_pow]; exact e)⟩

theorem unique (hd : d ∈ I) (ne : d.val ≠ 0) (reg : f d ∈ B⁰)
    (g h : C I d →+* B) (eg : g.comp (base I d) = f) (eh : h.comp (base I d) = f) : g = h := by
  have hg (x : A) : g (base I d x) = f x := DFunLike.congr_fun eg x
  have hh (x : A) : h (base I d x) = f x := DFunLike.congr_fun eh x
  ext z
  obtain ⟨n,a,_,e⟩ := clearPower I d hd ne z
  apply (mul_cancel_right_mem_nonZeroDivisors (pow_mem reg n)).mp
  have p := congrArg g e
  have q := congrArg h e
  rw [map_mul,map_pow,hg,hg] at p
  rw [map_mul,map_pow,hh,hh] at q
  exact p.trans q.symm

theorem lift (hd : d ∈ I) (ne : d.val ≠ 0) (reg : f d ∈ B⁰)
    (gen : Ideal.map f I = Ideal.span {f d}) :
    ∃! g : C I d →+* B, g.comp (base I d) = f := by
  have ex (z : C I d) : ∃ b : B, ∃ (n : ℕ) (a : A),
      z * base I d d ^ n = base I d a ∧ b * f d ^ n = f a := by
    obtain ⟨n,a,ha,e⟩ := clearPower I d hd ne z
    have v := Ideal.mem_map_of_mem f ha
    rw [Ideal.map_pow,gen,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at v
    obtain ⟨b,hb⟩ := v
    exact ⟨b,n,a,e,(mul_comm _ _).trans hb.symm⟩
  choose b hb using ex
  have val (z : C I d) (n : ℕ) (a : A) (e : z * base I d d ^ n = base I d a) :
      b z * f d ^ n = f a := by
    obtain ⟨m,t,et,bt⟩ := hb z
    have eq : t * d^n = a * d^m := by
      have inj : Function.Injective (base I d) := Subring.inclusion_injective _
      apply inj
      rw [map_mul,map_mul,map_pow,map_pow,← et,← e]
      ring
    apply (mul_cancel_right_mem_nonZeroDivisors (pow_mem reg m)).mp
    rw [mul_right_comm,bt,← map_pow,← map_mul,eq,map_mul,map_pow]
  have bf (a : A) : b (base I d a) = f a := by
    simpa using val _ 0 a (by rw [pow_zero,mul_one])
  let g : C I d →+* B := {
    toFun := b
    map_one' := by simpa using bf 1
    map_zero' := by simpa using bf 0
    map_add' := by
      intro z w
      obtain ⟨n,a,ea,ba⟩ := hb z
      obtain ⟨m,c,ec,bc⟩ := hb w
      have h : (z+w) * base I d d ^ (n+m) = base I d (a*d^m+c*d^n) := by
        rw [map_add,map_mul,map_mul,map_pow,map_pow,← ea,← ec,pow_add]; ring
      apply (mul_cancel_right_mem_nonZeroDivisors (pow_mem reg (n+m))).mp
      rw [val _ _ _ h,map_add,map_mul,map_mul,map_pow,map_pow,← ba,← bc,pow_add]
      ring
    map_mul' := by
      intro z w
      obtain ⟨n,a,ea,ba⟩ := hb z
      obtain ⟨m,c,ec,bc⟩ := hb w
      have h : (z*w) * base I d d ^ (n+m) = base I d (a*c) := by
        rw [map_mul,← ea,← ec,pow_add]; ring
      apply (mul_cancel_right_mem_nonZeroDivisors (pow_mem reg (n+m))).mp
      rw [val _ _ _ h,map_mul,← ba,← bc,pow_add]
      ring }
  have he : g.comp (base I d) = f := RingHom.ext bf
  exact ⟨g,he,fun h hh => unique I d f hd ne reg h g hh he⟩

theorem select [IsLocalRing B] {r : B} (hr : r ∈ B⁰) (gen : Ideal.map f I = Ideal.span {r}) :
    ∃ a : A, a ∈ I ∧ a.val ≠ 0 ∧ f a ∈ B⁰ ∧ Ideal.map f I = Ideal.span {f a} := by
  have ex : ∃ a ∈ I, ∃ b : B, f a = r*b ∧ IsUnit b := by
    by_contra! h
    have le : Ideal.map f I ≤ Ideal.span {r} * IsLocalRing.maximalIdeal B := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      have hv := Ideal.mem_map_of_mem f ha
      rw [gen,Ideal.mem_span_singleton] at hv
      obtain ⟨b,hb⟩ := hv
      change f a ∈ Ideal.span {r} * IsLocalRing.maximalIdeal B
      rw [hb]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) (h a ha b hb)
    rw [gen] at le
    have le' : Ideal.span {r} * (⊤ : Ideal B) ≤ Ideal.span {r} * IsLocalRing.maximalIdeal B := by rwa [Ideal.mul_top]
    obtain ⟨z,hz,e⟩ := Ideal.span_singleton_mul_le_span_singleton_mul.mp le' 1 trivial
    exact hz (((mul_cancel_left_mem_nonZeroDivisors hr).mp e) ▸ isUnit_one)
  obtain ⟨a,ha,b,hb,hu⟩ := ex
  have reg : f a ∈ B⁰ := hb ▸ mul_mem hr hu.mem_nonZeroDivisors
  refine ⟨a,ha,?_,reg,?_⟩
  · intro eq
    have az : a = 0 := Subtype.ext eq
    exact nonZeroDivisors.ne_zero reg (by rw [az,map_zero])
  · rw [gen,hb,mul_comm,Ideal.span_singleton_mul_left_unit hu]

theorem two (hd : d ∈ I) (nd : d.val ≠ 0) (rd : f d ∈ B⁰)
    (e : A) (he : e ∈ I) (ne : e.val ≠ 0)
    (g : C I d →+* B) (h : C I e →+* B)
    (hg : g.comp (base I d) = f) (hh : h.comp (base I e) = f) :
    g (coeff I d e he) * h (coeff I e d hd) = 1 := by
  have gi (a : A) : g (base I d a) = f a := DFunLike.congr_fun hg a
  have hi (a : A) : h (base I e a) = f a := DFunLike.congr_fun hh a
  have ed := congrArg g (clears I d nd e he)
  have de := congrArg h (clears I e ne d hd)
  rw [map_mul,gi,gi] at ed
  rw [map_mul,hi,hi] at de
  apply (mul_cancel_left_mem_nonZeroDivisors rd).mp
  rw [← mul_assoc,ed,de,mul_one]

open Polynomial DirectSum
def grade (n : ℕ) : AddSubgroup (reesAlgebra I) where
  carrier := {p | ∃ a : A, p.val = monomial n a}
  zero_mem' := ⟨0,(map_zero _).symm⟩
  add_mem' := by
    rintro p q ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,← ha,← hb]; rfl⟩
  neg_mem' := by
    rintro p ⟨a,ha⟩
    exact ⟨-a,by rw [map_neg,← ha]; rfl⟩

theorem reconstruction (s : DirectSum ℕ fun n => ↥(grade I n)) (n : ℕ) :
    (s n).val.val = monomial n ((DirectSum.coeAddMonoidHom (grade I) s).val.coeff n) := by
  induction s using DirectSum.induction_on with
  | zero => simp
  | of i p =>
    rw [coeAddMonoidHom_of]
    obtain ⟨a,ha⟩ := p.property
    by_cases e : n = i
    · subst n
      simp [DirectSum.of_eq_same,ha]
    simp [DirectSum.of_eq_of_ne (β := fun k => ↥(grade I k)) i n p e,ha,coeff_monomial,Ne.symm e]
  | add x y hx hy =>
    rw [map_add,Subalgebra.coe_add,coeff_add,map_add,← hx,← hy]
    rfl

def term (n : ℕ) (a : A) (ha : a ∈ I^n) : reesAlgebra I :=
  ⟨monomial n a,reesAlgebra.monomial_mem.mpr ha⟩

theorem gradedInternal : DirectSum.IsInternal (grade I) := by
  constructor
  · intro x y h
    apply DFinsupp.ext; intro n
    exact Subtype.ext (Subtype.ext (by rw [reconstruction,reconstruction,h]))
  intro p
  let t (n : ℕ) : ↥(grade I n) := ⟨term I n (p.val.coeff n)
    ((mem_reesAlgebra_iff _ _).mp p.property n),_,rfl⟩
  refine ⟨∑ n ∈ p.val.support, DirectSum.of (fun i => ↥(grade I i)) n (t n),?_⟩
  rw [map_sum]
  apply Subtype.ext
  change (reesAlgebra I).val (∑ i ∈ p.val.support, DirectSum.coeAddMonoidHom (grade I) (DirectSum.of _ i (t i))) = _
  rw [map_sum]
  simp only [coeAddMonoidHom_of]
  exact p.val.as_sum_support.symm

instance grading : GradedRing (grade I) where
  one_mem := ⟨1,by rw [monomial_zero_left,map_one]; rfl⟩
  mul_mem := by
    rintro i j p q ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,by rw [← monomial_mul_monomial,← ha,← hb]; rfl⟩
  toDecomposition := DirectSum.IsInternal.chooseDecomposition _ (gradedInternal I)

def linearTerm (hd : d ∈ I) := term I 1 d (by simpa)
theorem linear (hd : d ∈ I) : linearTerm I d hd ∈ grade I 1 := ⟨d,rfl⟩

open HomogeneousLocalization

def ev : reesAlgebra I →+* Kxy :=
  (eval₂RingHom A.subtype 1).comp (reesAlgebra I).val.toRingHom

theorem evTerm (p : reesAlgebra I) (n : ℕ) (a : A) (ha : p.val = monomial n a) :
    ev I p = a.val := by
  change eval₂ A.subtype 1 p.val = _
  rw [ha,eval₂_monomial,one_pow,mul_one]
  rfl

abbrev degreeZero (hd : d ∈ I) := Away (grade I) (linearTerm I d hd)

def toAway (hd : d ∈ I) : degreeZero I d hd →+* Localization.Away (linearTerm I d hd) where
  toFun := HomogeneousLocalization.val
  map_zero' := val_zero
  map_add' := val_add
  map_one' := val_one
  map_mul' := val_mul

theorem evUnit (hd : d ∈ I) (ne : d.val ≠ 0) : IsUnit (ev I (linearTerm I d hd)) := by
  rw [evTerm I _ 1 d rfl]
  exact isUnit_iff_ne_zero.mpr ne

def read (hd : d ∈ I) (ne : d.val ≠ 0) : degreeZero I d hd →+* Kxy :=
  (IsLocalization.Away.lift _ (evUnit I d hd ne)).comp (toAway I d hd)

theorem readEq (hd : d ∈ I) (ne : d.val ≠ 0) (n : ℕ) (p : reesAlgebra I)
    (hp : p ∈ grade I (n • (1 : ℕ))) :
    read I d hd ne (Away.mk _ (linear I d hd) n p hp) * d.val ^ n = ev I p := by
  let r := linearTerm I d hd
  let l : Localization.Away r →+* Kxy := IsLocalization.Away.lift r (evUnit I d hd ne)
  let q := algebraMap (reesAlgebra I) (Localization.Away r)
  have e : toAway I d hd (Away.mk _ (linear I d hd) n p hp) * q r ^ n = q p := by
    rw [← map_pow]
    change HomogeneousLocalization.val (Away.mk _ (linear I d hd) n p hp) * _ = _
    rw [Away.val_mk,Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have t := congrArg l e
  have h (z : reesAlgebra I) : l (q z) = ev I z := IsLocalization.Away.lift_eq _ _ _
  rw [map_mul,map_pow,h,h,evTerm I r 1 d rfl] at t
  exact t

theorem faithful (hd : d ∈ I) (ne : d.val ≠ 0) : Function.Injective (read I d hd ne) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective _ (linear I d hd) z
  have aux := hp
  obtain ⟨a,ha⟩ := aux
  have e := readEq I d hd ne n p hp
  rw [hz,zero_mul,evTerm I _ _ a ha] at e
  have h : a = 0 := Subtype.ext e.symm
  apply HomogeneousLocalization.val_injective _
  erw [val_zero,Away.val_mk]
  have eq : p = 0 := Subtype.ext (by rw [ha,h,map_zero]; rfl)
  rw [eq,Localization.mk_eq_mk',IsLocalization.mk'_zero]

theorem mem (hd : d ∈ I) (ne : d.val ≠ 0) (z : degreeZero I d hd) :
    read I d hd ne z ∈ C I d := by
  unfold C
  rw [saturated I d hd ne]
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective _ (linear I d hd) z
  have aux := hp
  obtain ⟨a,ha⟩ := aux
  have hx := p.property
  rw [ha,reesAlgebra.monomial_mem,smul_eq_mul,mul_one] at hx
  exact ⟨n,a,hx,(readEq I d hd ne n p hp).trans (evTerm I _ _ a ha)⟩

def chartIso (hd : d ∈ I) (ne : d.val ≠ 0) : degreeZero I d hd ≃+* C I d := by
  let g := (read I d hd ne).codRestrict (C I d) (mem I d hd ne)
  refine RingEquiv.ofBijective g ⟨fun _ _ e => faithful I d hd ne (congrArg Subtype.val e),?_⟩
  intro z
  have hz : z.val ∈ patch A I d.val := z.property
  rw [saturated I d hd ne] at hz
  obtain ⟨n,a,ha,e⟩ := hz
  have hp : term I n a ha ∈ grade I (n • (1 : ℕ)) := by
    rw [smul_eq_mul,mul_one]; exact ⟨a,rfl⟩
  refine ⟨Away.mk _ (linear I d hd) n _ hp,Subtype.ext ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero n ne)
  exact ((readEq I d hd ne n _ hp).trans (evTerm I _ n a rfl)).trans e.symm

def chartScheme (hd : d ∈ I) (ne : d.val ≠ 0) :
    sp (C I d) ≅ (Proj.basicOpen (grade I) (linearTerm I d hd)).toScheme :=
  Scheme.Spec.mapIso (chartIso I d hd ne).toCommRingCatIso.op ≪≫
    (Proj.basicOpenIsoSpec _ _ (linear I d hd) Nat.one_pos).symm

abbrev blow := Proj (grade I)

def ground : A →+* ↥(grade I 0) where
  toFun a := ⟨algebraMap A (reesAlgebra I) a, a,(by rw [monomial_zero_left]; rfl)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def groundIso : A ≃+* ↥(grade I 0) := by
  refine RingEquiv.ofBijective (ground I) ⟨?_,?_⟩
  · intro a b e
    exact Polynomial.C_injective (congrArg (fun z : ↥(grade I 0) => z.val.val) e)
  · intro p
    obtain ⟨a,ha⟩ := p.property
    rw [monomial_zero_left] at ha
    exact ⟨a,Subtype.ext (Subtype.ext ha.symm)⟩

def projection : blow I ⟶ sp A :=
  Proj.toSpecZero (grade I) ≫ (Scheme.Spec.mapIso (groundIso I).toCommRingCatIso.op).hom

theorem proper [IsNoetherianRing A] : IsProper (projection I) := by
  have : Algebra.FiniteType (↥(grade I 0)) (reesAlgebra I) := by
    obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := A) (A := ↥(reesAlgebra I))
    refine ⟨⟨s,top_unique ?_⟩⟩
    intro x hx
    clear hx
    have hm : x ∈ Algebra.adjoin A (s : Set (reesAlgebra I)) := by rw [hs]; trivial
    induction hm using Algebra.adjoin_induction with
    | mem x h => exact Algebra.subset_adjoin h
    | algebraMap r => exact Subalgebra.algebraMap_mem _ (ground I r)
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  unfold projection
  infer_instance

def chart (hd : d ∈ I) (ne : d.val ≠ 0) : sp (C I d) ⟶ blow I :=
  (chartScheme I d hd ne).hom ≫ (Proj.basicOpen _ _).ι

instance openChart (hd : d ∈ I) (ne : d.val ≠ 0) : IsOpenImmersion (chart I d hd ne) := by
  unfold chart
  infer_instance

theorem toBase (hd : d ∈ I) (ne : d.val ≠ 0) :
    chart I d hd ne ≫ projection I = spMap (base I d) := by
  have eq : chart I d hd ne = spMap (chartIso I d hd ne).toRingHom ≫
      Proj.awayι (grade I) _ (linear I d hd) Nat.one_pos := by
    erw [← Proj.basicOpenIsoSpec_inv_ι,← Category.assoc]
    rfl
  erw [eq,projection,Category.assoc,← Category.assoc (Proj.awayι _ _ _ _),Proj.awayι_toSpecZero]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map (CommRingCat.ofHom (ground I)) = _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let p := (ground I r).val
  have hp : p ∈ grade I (0 • (1 : ℕ)) := by rw [zero_smul]; exact (ground I r).property
  have h : fromZeroRingHom (grade I) (Submonoid.powers (linearTerm I d hd)) (ground I r) =
      Away.mk _ (linear I d hd) 0 p hp := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers (linearTerm I d hd))
    unfold fromZeroRingHom
    erw [Away.val_mk]
    simp only [pow_zero]
    rfl
  change (chartIso I d hd ne) (fromZeroRingHom _ _ (ground I r)) = base I d r
  rw [h]
  have e := readEq I d hd ne 0 p hp
  rw [pow_zero,mul_one,evTerm I p 0 r (by rw [monomial_zero_left]; rfl)] at e
  exact Subtype.ext e

theorem covers (x : blow I) :
    ∃ (a : A) (ha : a ∈ I) (ne : a.val ≠ 0), x ∈ (chart I a ha ne).opensRange := by
  by_contra! h
  apply x.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  rintro (_|n) hn p hp
  · exact (lt_irrefl _ hn).elim
  let J := x.asHomogeneousIdeal.toIdeal
  obtain ⟨a,ha⟩ := (show p ∈ grade I (n+1) from hp)
  have mem := p.property
  rw [ha,reesAlgebra.monomial_mem,pow_succ] at mem
  have aux : ∃ z ∈ J, z.val = monomial (n+1) a := by
    refine Submodule.mul_induction_on mem ?_ ?_
    · intro b hb c hc
      have hc' : linearTerm I c hc ∈ J := by
        by_cases hz : c.val = 0
        · have e : linearTerm I c hc = 0 := Subtype.ext (by
            change monomial 1 c = 0
            rw [show c = 0 from Subtype.ext hz,map_zero])
          rw [e]; exact J.zero_mem
        by_contra nh
        apply h c hc hz
        unfold chart
        erw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Opens.opensRange_ι]
        exact (Proj.mem_basicOpen _ _ _).mpr nh
      exact ⟨_,J.mul_mem_left (term I n b hb) hc',monomial_mul_monomial _ _ _ _⟩
    · rintro b c ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      exact ⟨u+v,J.add_mem hu hv,by rw [map_add,← eu,← ev]; rfl⟩
  obtain ⟨z,hz,ez⟩ := aux
  exact (show z = p from Subtype.ext (ez.trans ha.symm)) ▸ hz

end Rees
end Origin62
