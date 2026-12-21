import R27Terminal63
import R27Residue62
/-!
Uniform first-order exclusions on the actual free pencil, followed by the
divisor sheaf and the exact residual interface for the terminal family.
All surfaces, levels and charts are those of the supplied Vojta statements.
The fractional ideal construction uses the pointwise gluing method of
Origin62.Twist with inverse local equations in the stalk fraction fields.
-/
noncomputable section
namespace R27Terminal63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace Critical
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 3200000

/-- A transcendental element admits a first jet of speed one.
The rational function field acts on the dual numbers through T ↦ t+ε. -/
theorem jet (L : Type) [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℚ[X] L] [IsFractionRing ℚ[X] L]
    (K : Type) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K]
    (t : K) (ht : Transcendental ℚ t) :
    ∃ d : K → K, d t = 1 ∧ (∀ q : ℚ, d (algebraMap ℚ K q) = 0) ∧
      (∀ x y, d (x+y) = d x + d y) ∧ (∀ x y, d (x*y) = x*d y + d x*y) := by
  let B := TrivSqZeroExt K K
  let p := (TrivSqZeroExt.fstHom K K K).toRingHom
  let w : B := TrivSqZeroExt.inl t + TrivSqZeroExt.inr (1 : K)
  let v : ℚ[X] →+* B := (aeval w).toRingHom
  have pv : p.comp v = (aeval t).toRingHom := by
    apply R27Smooth62.polyEq
    rw [RingHom.comp_apply,show v X = w from aeval_X _,show (aeval t).toRingHom X = t from aeval_X _]
    exact add_zero t
  have un (s : ℚ[X]⁰) : IsUnit (v s.val) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit ((p.comp v) s.val)
    rw [pv]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp s.property))
  let b : L →+* B := IsLocalization.lift un
  let c := p.comp b
  let aL : Algebra L K := c.toAlgebra
  let aB : Algebra L B := b.toAlgebra
  have tower : IsScalarTower ℚ L K :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat (algebraMap ℚ K) ((algebraMap L K).comp (algebraMap ℚ L)))
  have eft := Algebra.EssFiniteType.of_comp ℚ L K
  have := Algebra.FormallySmooth.of_perfectField (K := L) (L := K)
  let g : B →ₐ[L] K := { p with commutes' := fun _ => rfl }
  have sur : Function.Surjective g := TrivSqZeroExt.fst_surjective
  have nil : IsNilpotent (RingHom.ker g.toRingHom) := ⟨2,TrivSqZeroExt.kerIdeal_sq K K⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) g sur nil
  have fst (z : K) : (s z).fst = z :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id L K) g sur nil z
  have hX : b (algebraMap ℚ[X] L X) = w :=
    (IsLocalization.lift_eq un X).trans (aeval_X _)
  have hx : s t = w := by
    have te : algebraMap L K (algebraMap ℚ[X] L X) = t :=
      (congrArg p hX).trans (add_zero t)
    exact (congrArg s te.symm).trans ((s.commutes _).trans hX)
  refine ⟨fun z => (s z).snd,?_,?_,?_,?_⟩
  · dsimp only; rw [hx]; exact zero_add _
  · intro q
    have eq := DFunLike.congr_fun
      (RingHom.ext_rat (s.toRingHom.comp (algebraMap ℚ K))
        ((TrivSqZeroExt.inlHom K K).comp (algebraMap ℚ K))) q
    exact congrArg TrivSqZeroExt.snd eq
  · intro x y; dsimp only; rw [map_add]; rfl
  · intro x y; dsimp only; rw [map_mul,TrivSqZeroExt.snd_mul,fst,fst]; rfl

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]

theorem differentiate [IsDomain A] (t : A) (ht : Transcendental ℚ t) :
    ∃ D : A → A, D t ≠ 0 ∧ (∀ n : ℕ, D n = 0) ∧
      (∀ x y, D (x+y) = D x + D y) ∧ (∀ x y, D (x*y) = x*D y + D x*y) := by
  let K := FractionRing A
  let j := algebraMap A K
  have inj := IsFractionRing.injective A K
  have tr : Transcendental ℚ (j t) := by
    intro h
    obtain ⟨p,hp,he⟩ := h
    apply ht
    refine ⟨p,hp,inj ?_⟩
    rw [map_zero,← Polynomial.aeval_algebraMap_apply]
    exact he
  have := Algebra.EssFiniteType.of_isLocalization K A⁰
  have := Algebra.EssFiniteType.comp ℚ A K
  obtain ⟨d,dt,dq,da,dm⟩ := jet (RatFunc ℚ) K _ tr
  obtain ⟨S,hS⟩ := (Algebra.FiniteType.out (R := ℚ) (A := A))
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples A⁰ S (fun x => d (j x))
  let a := j b.val
  have all (x : A) : ∃ z, j z = a * d (j x) := by
    have hx : x ∈ Algebra.adjoin ℚ (S : Set A) := by rw [hS]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      have he := hb x h
      rw [Algebra.smul_def] at he
      exact he
    | algebraMap q =>
      refine ⟨0,?_⟩
      rw [map_zero,show j (algebraMap ℚ A q) = algebraMap ℚ K q from
        (IsScalarTower.algebraMap_apply ℚ A K q).symm,dq,mul_zero]
    | add x y _ _ ih ik =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨w,hw⟩ := ik
      exact ⟨v+w,by rw [map_add,map_add,hv,hw,da,mul_add]⟩
    | mul x y _ _ ih ik =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨w,hw⟩ := ik
      refine ⟨x*w+v*y,?_⟩
      rw [map_add,map_mul,map_mul,hv,hw,map_mul,dm]
      ring
  choose D hD using all
  refine ⟨D,?_,?_,?_,?_⟩
  · intro h
    have eq := hD t
    rw [h,map_zero,dt,mul_one] at eq
    exact mem_nonZeroDivisors_iff_ne_zero.mp b.property (inj (eq.symm.trans (map_zero j).symm))
  · intro n
    apply inj
    have h := dq n
    rw [map_natCast] at h
    rw [hD,map_natCast,h,mul_zero,map_zero]
  · intro x y
    apply inj
    rw [hD,map_add,map_add,hD,hD,da,mul_add]
  · intro x y
    apply inj
    rw [hD,map_mul,dm,map_add,map_mul,map_mul,hD,hD]
    ring

/-- The exceptions above a closed subscheme. The multiplier clears the
denominator of a local membership, including at nonrational primes. -/
def bad (t : A) (I : Ideal A) : Set ℕ :=
  {r | ∃ q : Ideal A, q.IsPrime ∧ I ≤ q ∧ ∃ s ∉ q, s * (t-r) ∈ I ⊔ q^2}

omit [Algebra ℚ A] [Algebra.FiniteType ℚ A] in
theorem raise (I : Ideal A) {a : A} (ha : a ∉ I) : I < I ⊔ Ideal.span {a} := by
  exact lt_of_le_not_ge le_sup_left (fun h => ha ((Ideal.span_singleton_le_iff_mem I).mp
    (le_trans le_sup_right h)))

omit [Algebra ℚ A] [Algebra.FiniteType ℚ A] in
theorem into (t : A) {I q : Ideal A} {r : ℕ} (hq : q.IsPrime)
    (le : I ≤ q) {s : A} (hs : s ∉ q) (h : s * (t-r) ∈ I ⊔ q^2) :
    t-r ∈ q :=
  (hq.mem_or_mem ((sup_le le (Ideal.pow_le_self (by decide : 2 ≠ 0))) h)).resolve_left hs

theorem differentiated {B : Type} [CommRing B] (D : B → B)
    (dn : ∀ n : ℕ, D n = 0) (da : ∀ x y, D (x+y) = D x + D y)
    (dm : ∀ x y, D (x*y) = x*D y + D x*y) (q : Ideal B) (hq : q.IsPrime)
    (t : B) (r : ℕ) (s : B) (hs : s ∉ q) (h : s * (t-r) ∈ q^2) : D t ∈ q := by
  have mem := (hq.mem_or_mem ((Ideal.pow_le_self (by decide : 2 ≠ 0)) h)).resolve_left hs
  have hd : D (s * (t-r)) ∈ q := by
    rw [sq] at h
    refine Submodule.mul_induction_on h (C := fun a => D a ∈ q) ?_ ?_
    · intro a ha b hb
      rw [dm]
      exact q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_left _ hb)
    intro a b ha hb
    rw [da]
    exact q.add_mem ha hb
  have diff : D (t-r) = D t := by
    have e := da (t-r) r
    rwa [sub_add_cancel,dn,add_zero,eq_comm] at e
  rw [dm,diff] at hd
  exact (hq.mem_or_mem ((q.add_mem_iff_left (q.mul_mem_left (D s) mem)).mp hd)).resolve_left hs

/-- Noetherian induction on closed subsets. Each prime quotient either puts
all its levels among the roots of one nonzero polynomial, or supplies a
nonzero derivative that forces all remaining failures into a proper closed subset. -/
theorem finiteBad (t : A) (I : Ideal A) : (bad t I).Finite := by
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  induction I using _root_.IsNoetherian.induction with
  | hgt I ih =>
    have pass (z : A) (hz : z ∉ I) := ih _ (raise I hz)
    have up {r : ℕ} {q : Ideal A} (hq : q.IsPrime) (le : I ≤ q)
        {s : A} (hs : s ∉ q) (hm : s * (t-r) ∈ I ⊔ q^2) {z : A} (hz : z ∈ q) :
        r ∈ bad t (I ⊔ Ideal.span {z}) :=
      ⟨q,hq,sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr hz),s,hs,
        (sup_le_sup_right (show I ≤ I ⊔ Ideal.span {z} from le_sup_left) (q^2)) hm⟩
    by_cases prop : I = ⊤
    · apply Set.finite_empty.subset
      rintro r ⟨q,hq,le,_⟩
      exact (hq.ne_top (top_unique (prop ▸ le))).elim
    by_cases pr : Ideal.IsPrime I
    · let B := A ⧸ I
      let j := Ideal.Quotient.mk I
      by_cases alg : IsAlgebraic ℚ (j t)
      · obtain ⟨p,hp,he⟩ := alg
        apply ((Polynomial.finite_setOfPred_isRoot hp).preimage
          (Nat.cast_injective (R := ℚ)).injOn).subset
        rintro r ⟨q,hq,le,s,hs,hm⟩
        let g := Ideal.Quotient.factorₐ ℚ le
        have val : g (j t) = algebraMap ℚ (A ⧸ q) (r : ℚ) := by
          rw [map_natCast]
          exact (Ideal.Quotient.eq.mpr (into t hq le hs hm)).trans (map_natCast _ _)
        have e := Polynomial.aeval_algHom_apply g (j t) p
        rw [he,map_zero,val,Polynomial.aeval_algebraMap_apply] at e
        have root := (map_eq_zero_iff _ (algebraMap ℚ (A ⧸ q)).injective).mp e
        simpa [Polynomial.aeval_def,Polynomial.IsRoot] using root
      obtain ⟨D,ht,dn,da,dm⟩ := differentiate (j t) alg
      obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (D (j t))
      have nz : z ∉ I := fun h => ht (hz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
      apply (pass z nz).subset
      rintro r ⟨q,hq,le,s,hs,hm⟩
      apply up hq le hs hm
      have ker : RingHom.ker j ≤ q := fun x hx => le (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      have sur : Function.Surjective j := Ideal.Quotient.mk_surjective
      have eq : Ideal.comap j (Ideal.map j q) = q :=
        (Ideal.comap_map_of_surjective' j sur q).trans (sup_eq_left.mpr ker)
      have he (x : A) : j x ∈ Ideal.map j q ↔ x ∈ q := SetLike.ext_iff.mp eq x
      rw [← he,hz]
      apply differentiated D dn da dm _ (Ideal.map_isPrime_of_surjective sur ker) _ r (j s)
        (fun h => hs ((he s).mp h))
      have h := Ideal.mem_map_of_mem j hm
      rwa [Ideal.map_sup,show Ideal.map j I = ⊥ from Ideal.map_quotient_self I,
        bot_sup_eq,Ideal.map_pow,map_mul,map_sub,map_natCast] at h
    have fail : ¬ ∀ a b : A, a*b ∈ I → a ∈ I ∨ b ∈ I :=
      fun h => pr (Ideal.isPrime_iff.mpr ⟨prop,fun {a b} => h a b⟩)
    push Not at fail
    obtain ⟨a,b,hab,ha,hb⟩ := fail
    apply ((pass a ha).union (pass b hb)).subset
    rintro r ⟨q,hq,le,s,hs,hm⟩
    exact (hq.mem_or_mem (le hab)).imp (up hq le hs hm) (up hq le hs hm)
omit [Algebra ℚ A] [Algebra.FiniteType ℚ A] in
theorem localGood (t : A) (I q : Ideal A) [q.IsPrime] (le : I ≤ q)
    (R : Type) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R q] [IsLocalRing R]
    (r : ℕ) (hr : r ∉ bad t I) :
    algebraMap A R (t-r) ∉ Ideal.map (algebraMap A R) I ⊔ IsLocalRing.maximalIdeal R ^ 2 := by
  intro h
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q,← Ideal.map_pow,← Ideal.map_sup] at h
  obtain ⟨s,hs,hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl R _ _).mp h
  exact hr ⟨q,inferInstance,le,s,hs,hm⟩

open IsLocalRing
section Two
variable {R : Type} [CommRing R] [IsRegularLocalRing R]

theorem pairOfParameter (dim : ringKrullDim R ≤ 2) (d : R) (mem : d ∈ maximalIdeal R)
    (nd : d ∉ maximalIdeal R ^ 2) (ne : Ideal.span {d} ≠ maximalIdeal R) :
    ringKrullDim R = 2 ∧ ∃ k, maximalIdeal R = Ideal.span {d,k} := by
  classical
  obtain ⟨ι,fi,z,_,hz,hc,n,i,ii,he⟩ := Origin62.oneCross d mem nd
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at hc
  have cu : Fintype.card ι ≤ 2 := by
    rw [hc] at dim
    exact_mod_cast dim
  have nu : n ≤ 2 := by simpa using (Fintype.card_le_of_injective i ii).trans cu
  have inM (j : ι) : z j ∈ maximalIdeal R := hz.ge (Ideal.subset_span ⟨j,rfl⟩)
  have md : d ∈ Ideal.span {∏ j, z (i j)} := he ▸ Ideal.subset_span (Set.mem_singleton _)
  interval_cases n
  · simp only [Fin.prod_univ_zero,Ideal.span_singleton_one] at he
    exact ((maximalIdeal.isMaximal R).ne_top (top_unique (he ▸
      ((Ideal.span_singleton_le_iff_mem _).mpr mem)))).elim
  · rw [Fin.prod_univ_one] at he
    have ex : ∃ j, z j ∉ Ideal.span {d} := by
      by_contra! h
      exact ne (le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr mem)
        (hz.le.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))))
    obtain ⟨j,hj⟩ := ex
    have nz : z (i 0) ∈ Ideal.span {d} := he.ge (Ideal.subset_span (Set.mem_singleton _))
    have diff : i 0 ≠ j := fun h => hj (h ▸ nz)
    let w : Fin 2 → ι := ![i 0,j]
    have inj : Function.Injective w := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [w,diff,diff.symm]
    have eq : Fintype.card ι = 2 := le_antisymm cu (by simpa using Fintype.card_le_of_injective w inj)
    have sur := (Fintype.bijective_iff_injective_and_card w).mpr ⟨inj,by simp [eq]⟩
    refine ⟨by rw [hc,eq]; norm_num,z j,le_antisymm ?_ ?_⟩
    · rw [hz]
      apply Ideal.span_le.mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨a,rfl⟩ := sur.surjective x
      fin_cases a
      · exact (Ideal.span_mono (show ({d} : Set R) ⊆ {d,z j} by simp)) nz
      exact Ideal.subset_span (by simp [w])
    apply Ideal.span_le.mpr
    rintro x (rfl|h)
    · exact mem
    exact (Set.mem_singleton_iff.mp h).symm ▸ inM j
  · rw [Fin.prod_univ_two] at md
    exact (nd (((Ideal.span_singleton_le_iff_mem _).mpr (show z (i 0) * z (i 1) ∈
      maximalIdeal R ^ 2 by rw [sq]; exact Ideal.mul_mem_mul (inM _) (inM _))) md)).elim

/-- In dimension two a minimal prime over a parameter misses its companion.
Nakayama then identifies that prime with the principal ideal itself. -/
theorem primeParameter (dim : ringKrullDim R ≤ 2) (d : R) (mem : d ∈ maximalIdeal R)
    (nd : d ∉ maximalIdeal R ^ 2) : (Ideal.span {d}).IsPrime := by
  by_cases e : Ideal.span {d} = maximalIdeal R
  · rw [e]; infer_instance
  obtain ⟨eq,k,hk⟩ := pairOfParameter dim d mem nd e
  obtain ⟨p,hp,pm⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr mem)
  have pr : p.IsPrime := hp.1.1
  have sub : Ideal.span {d} ≤ p := hp.1.2
  have nk : k ∉ p := by
    intro h
    have ee : maximalIdeal R = p := le_antisymm (hk.le.trans (Ideal.span_le.mpr
      (by
        rintro x (rfl|hx)
        · exact (Ideal.span_singleton_le_iff_mem _).mp sub
        exact (Set.mem_singleton_iff.mp hx).symm ▸ h))) pm
    have low := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
    have high : (p.height : WithBot ℕ∞) = 2 := by
      rw [← ee,maximalIdeal_height_eq_ringKrullDim,eq]
    have : (p.height : WithBot ℕ∞) ≤ 1 := WithBot.coe_le_coe.mpr low
    rw [high] at this
    norm_num at this
  have back : p ≤ Ideal.span {d} := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
      (IsNoetherian.noetherian p) (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    intro x hx
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp (hk.le (pm hx))
    have md := (Ideal.span_singleton_le_iff_mem _).mp sub
    have mb : b ∈ p := (pr.mem_or_mem ((p.add_mem_iff_right
      (p.mul_mem_left a md)).mp (e ▸ hx : a*d+b*k ∈ p))).resolve_right nk
    rw [← e]
    apply Submodule.add_mem_sup
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    rw [mul_comm]
    exact Submodule.smul_mem_smul (show k ∈ maximalIdeal R from
      hk.ge (Ideal.subset_span (by simp))) mb
  rw [le_antisymm sub back]
  exact pr

theorem branchParameter (I : Ideal R) (cr : Crossing I) (pr : I.IsPrime) :
    ∃ h, I = Ideal.span {h} ∧ h ∈ maximalIdeal R ∧ h ∉ maximalIdeal R ^ 2 := by
  obtain ⟨ι,fi,z,_,hz,hc,n,i,_,he⟩ := cr
  let w : ι → maximalIdeal R := fun j => ⟨z j,hz.ge (Ideal.subset_span ⟨j,rfl⟩)⟩
  have li := Origin62.Residue.tangent w hz hc
  have mem : ∏ j, z (i j) ∈ I := he.ge (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨j,hj,mj⟩ := Ideal.IsPrime.prod_mem_iff.mp mem
  refine ⟨z (i j),le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr mj),
    (w (i j)).property,?_⟩
  · rw [he,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact Finset.dvd_prod_of_mem (fun a => z (i a)) hj
  exact fun h => li.ne_zero (i j) (((maximalIdeal R).toCotangent_eq_zero (w (i j))).mpr h)

theorem crossPair (dim : ringKrullDim R ≤ 2) (I : Ideal R) (cr : Crossing I)
    (pr : I.IsPrime) (d : R) (md : d ∈ maximalIdeal R)
    (nd : d ∉ I ⊔ maximalIdeal R ^ 2) : Crossing (I ⊓ Ideal.span {d}) := by
  obtain ⟨h,eq,mh,nh⟩ := branchParameter I cr pr
  have ni : d ∉ I := fun hi => nd ((show I ≤ I ⊔ maximalIdeal R ^ 2 from le_sup_left) hi)
  have ne : Ideal.span {h} ≠ maximalIdeal R := fun he => ni ((eq.trans he).ge md)
  obtain ⟨dim',k,hk⟩ := pairOfParameter dim h mh nh ne
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp (hk.le md)
  have unit : IsUnit b := notMem_maximalIdeal.mp (by
    intro hb
    apply nd
    rw [← he,eq]
    apply Submodule.add_mem_sup
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    rw [sq]
    exact Ideal.mul_mem_mul hb (hk.ge (Ideal.subset_span (by simp))))
  have hh : h ∈ Ideal.span {h,d} := Ideal.subset_span (by simp)
  have dd : d ∈ Ideal.span {h,d} := Ideal.subset_span (by simp)
  have kk : k ∈ Ideal.span {h,d} := by
    have mb : b*k ∈ Ideal.span {h,d} :=
      ((Ideal.span {h,d}).add_mem_iff_right ((Ideal.span {h,d}).mul_mem_left a hh)).mp
        (he.symm ▸ dd)
    obtain ⟨u,rfl⟩ := unit
    simpa using (Ideal.span {h,d}).mul_mem_left (↑u⁻¹) mb
  have span : maximalIdeal R = Ideal.span {h,d} := by
    apply le_antisymm (hk.le.trans (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
    · rintro x (rfl|hx)
      · exact hh
      exact (Set.mem_singleton_iff.mp hx).symm ▸ kk
    rintro x (rfl|hx)
    · exact mh
    exact (Set.mem_singleton_iff.mp hx).symm ▸ md
  have hd : h ≠ d := fun e => ni (eq.ge (Ideal.mem_span_singleton.mpr (dvd_of_eq e)))
  let z : Fin 2 → R := ![h,d]
  refine ⟨Fin 2,inferInstance,z,?_,?_,by simpa using dim',2,id,Function.injective_id,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [z,hd,hd.symm]
  · rw [span]
    congr 1
    ext x
    constructor
    · rintro (rfl|hx)
      · exact ⟨0,rfl⟩
      exact ⟨1,(Set.mem_singleton_iff.mp hx).symm⟩
    rintro ⟨i,rfl⟩
    fin_cases i <;> simp [z]
  rw [Fin.prod_univ_two]
  change I ⊓ Ideal.span {d} = Ideal.span {h*d}
  apply le_antisymm
  · rintro x ⟨hi,hx⟩
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
    have hb := (pr.mem_or_mem hi).resolve_left ni
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (eq.le hb)
    exact Ideal.mem_span_singleton.mpr ⟨c,by ring⟩
  rw [eq,← Ideal.span_singleton_mul_span_singleton]
  exact le_inf Ideal.mul_le_left Ideal.mul_le_right
end Two

open TopologicalSpace R27Smooth62 IsLocalRing
variable {f : BinaryPolynomial} (y : State f) (hy : free y)

def finiteDomain : Set y.G.X := (morphism y hy) ⁻¹' Set.range (target.chart false)
def Aff := {U : y.G.X.affineOpens // (U.val : Set y.G.X) ⊆ finiteDomain y hy}

theorem coverFinite : ∃ s : Finset (Aff y hy),
    finiteDomain y hy ⊆ ⋃ U ∈ s, (U.val.val : Set y.G.X) := by
  have := target.op false
  have := y.G.proper
  have := QuasiCompact.compactSpace_of_compactSpace y.G.π
  have := (isNoetherian_iff y.G.X).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian y.G.π,inferInstance⟩
  have : NoetherianSpace y.G.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have cp : IsCompact (finiteDomain y hy) := NoetherianSpace.isCompact _
  apply cp.elim_finite_subcover (fun U : Aff y hy => (U.val.val : Set y.G.X))
    (fun U => U.val.val.isOpen)
  intro x hx
  let V : y.G.X.Opens := ⟨finiteDomain y hy,
    (target.chart false).isOpenEmbedding.isOpen_range.preimage (morphism y hy).continuous⟩
  obtain ⟨U,hU,mem,le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ V from hx)
  exact Set.mem_iUnion.mpr ⟨⟨⟨U,hU⟩,le⟩,mem⟩

variable (U : Aff y hy)
abbrev ringU := Γ(y.G.X,U.val.val)

theorem readAffine : ∃ b : ℚ[X] →+* ringU y hy U,
    U.val.property.fromSpec ≫ morphism y hy = spMap b ≫ target.chart false := by
  have := target.op false
  let g := U.val.property.fromSpec ≫ morphism y hy
  have le : Set.range g ⊆ Set.range (target.chart false) := by
    rintro _ ⟨z,rfl⟩
    apply U.property
    rw [← U.val.property.range_fromSpec]
    exact ⟨z,rfl⟩
  let l := IsOpenImmersion.lift (target.chart false) g le
  exact ⟨(Spec.preimage l).hom,by erw [spMap,Spec.map_preimage]; exact
    (IsOpenImmersion.lift_fac _ _ _).symm⟩

def coord := (readAffine y hy U).choose X

theorem onChart (r : ℕ) :
    U.val.property.fromSpec ⁻¹' fibre y hy r =
      PrimeSpectrum.zeroLocus (↑(Ideal.span {coord y hy U - r}) : Set (ringU y hy U)) := by
  let b := (readAffine y hy U).choose
  have := target.op false
  apply Set.ext
  intro (q : PrimeSpectrum (ringU y hy U))
  change morphism y hy (U.val.property.fromSpec q) = level r ↔ _
  erw [← Scheme.Hom.comp_apply,(readAffine y hy U).choose_spec,Scheme.Hom.comp_apply,level,
    (target.chart false).isOpenEmbedding.injective.eq_iff]
  change PrimeSpectrum.comap b q = _ ↔ Ideal.span {b X - r} ≤ q.asIdeal
  rw [Ideal.span_singleton_le_iff_mem]
  constructor
  · intro h
    have eq : X - (r : ℚ[X]) ∈ (PrimeSpectrum.comap b q).asIdeal := by
      rw [h]
      change _ ∈ RingHom.ker _
      rw [RingHom.mem_ker]; simp
    change b (X - (r : ℚ[X])) ∈ q.asIdeal at eq
    rwa [map_sub,map_natCast] at eq
  intro mem
  let a := Ideal.Quotient.mk q.asIdeal
  let c := (a.comp b).comp C
  have hf : a (b X) = (r : ringU y hy U ⧸ q.asIdeal) :=
    (Ideal.Quotient.eq.mpr mem).trans (map_natCast a _)
  have ev : a.comp b = c.comp (evalRingHom (r : ℚ)) := by
    apply Polynomial.ringHom_ext
    · intro x; simp [c]
    simp [hf]
  apply PrimeSpectrum.ext
  ext p
  change b p ∈ q.asIdeal ↔ evalRingHom (r : ℚ) p = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change (a.comp b) p = 0 ↔ _
  rw [ev,RingHom.comp_apply,map_eq_zero_iff _ c.injective]

open Components

theorem uniquePrime (x : y.G.X) (unique : ∃! i, x ∈ locus y i) :
    (idealAt (vanishing (infinitySet y)) x).IsPrime := by
  obtain ⟨i,hi,un⟩ := unique
  have := branchFinite y
  let W := ⋃ j : Branch y, ⋃ _ : i ≠ j, locus y j
  have cl : IsClosed W := isClosed_iUnion_of_finite (fun j =>
    isClosed_iUnion_of_finite fun _ => (branchClosed y j).isClosed)
  let V : y.G.X.Opens := ⟨Wᶜ,cl.isOpen_compl⟩
  have hV : x ∈ V := by
    intro h
    obtain ⟨j,hh⟩ := Set.mem_iUnion.mp (show x ∈ W from h)
    obtain ⟨ne,hj⟩ := Set.mem_iUnion.mp hh
    exact ne (un j hj).symm
  obtain ⟨T,ht,hx,le⟩ := exists_isAffineOpen_mem_and_subset hV
  have mem : eta y i ∈ T := by
    rw [← (generic y i).def] at hi
    obtain ⟨a,ha,he⟩ := mem_closure_iff.mp hi T T.isOpen hx
    exact (Set.mem_singleton_iff.mp he) ▸ ha
  let z : T := ⟨eta y i,mem⟩
  let t : T := ⟨x,hx⟩
  let q := ht.primeIdealOf t
  let p := ht.primeIdealOf z
  have he : ht.fromSpec ⁻¹' ({eta y i} : Set y.G.X) = {p} := by
    ext u
    change ht.fromSpec u = eta y i ↔ u = p
    exact ⟨fun h => ht.fromSpec.isOpenEmbedding.injective (h.trans (ht.fromSpec_primeIdealOf z).symm),
      fun h => h.symm ▸ ht.fromSpec_primeIdealOf z⟩
  have e : ht.fromSpec ⁻¹' infinitySet y = closure ({p} : Set (PrimeSpectrum Γ(y.G.X,T))) := by
    erw [← he,← ht.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      ht.fromSpec.continuous,(generic y i).def]
    ext u
    have uT : ht.fromSpec u ∈ (T : Set y.G.X) := by
      rw [← ht.range_fromSpec]; exact ⟨u,rfl⟩
    change ht.fromSpec u ∈ infinitySet y ↔ ht.fromSpec u ∈ locus y i
    rw [branchCover]
    refine ⟨?_,fun h => ⟨i,h⟩⟩
    rintro ⟨j,hj⟩
    by_cases h : i = j
    · rwa [h]
    exact ((le uT) (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨h,hj⟩⟩)).elim
  have pq : p.asIdeal ≤ q.asIdeal := by
    have heq : ht.fromSpec q = x := ht.fromSpec_primeIdealOf t
    have h : q ∈ closure ({p} : Set (PrimeSpectrum Γ(y.G.X,T))) := by
      rw [← e]
      change ht.fromSpec q ∈ infinitySet y
      rw [heq,branchCover]
      exact ⟨i,hi⟩
    rwa [PrimeSpectrum.closure_singleton] at h
  rw [idealAt_affine _ _ ⟨T,ht⟩ hx,vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,
    Closeds.coe_closure,(closedInfinity y).closure_eq]
  erw [e,PrimeSpectrum.vanishingIdeal_closure,PrimeSpectrum.vanishingIdeal_singleton]
  let alg : Algebra Γ(y.G.X,T) (O x) := (y.G.X.presheaf.germ T x hx).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) q.asIdeal := ht.isLocalization_stalk t
  exact IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl (O x) p.asIdeal
    p.isPrime (Set.disjoint_left.mpr (fun _ h h' => h (pq h')))

theorem emptyInfinity (x : y.G.X) (h : x ∉ infinitySet y) :
    idealAt (vanishing (infinitySet y)) x = ⊤ := by
  let V : y.G.X.Opens := ⟨(infinitySet y)ᶜ,(closedInfinity y).isOpen_compl⟩
  obtain ⟨T,ht,hx,le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ V from h)
  have he : ht.fromSpec ⁻¹' infinitySet y = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro u
    apply le
    change ht.fromSpec u ∈ (T : Set y.G.X)
    rw [← ht.range_fromSpec]
    exact ⟨u,rfl⟩
  rw [idealAt_affine _ _ ⟨T,ht⟩ hx,vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,
    Closeds.coe_closure,(closedInfinity y).closure_eq]
  erw [he,PrimeSpectrum.vanishingIdeal_empty,Ideal.map_top]

set_option maxHeartbeats 450000
def wall : Ideal (ringU y hy U) :=
  PrimeSpectrum.vanishingIdeal (U.val.property.fromSpec ⁻¹' infinitySet y)

theorem affineFinite (I : Ideal (ringU y hy U)) : (bad (coord y hy U) I).Finite := by
  have := y.G.proper
  let t := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv
  have ft := (LocallyOfFiniteType.finiteType_appLE y.G.π
    (isAffineOpen_top _) U.val.property (by simp)).comp
      (RingHom.FiniteType.of_surjective t.toRingHom t.surjective)
  let _ := ((y.G.π.appLE ⊤ U.val.val (by simp)).hom.comp t.toRingHom).toAlgebra
  have fg : Algebra.FiniteType ℚ (ringU y hy U) := ft
  exact finiteBad _ _

theorem readsWall (x : y.G.X) (hx : x ∈ U.val.val) :
    idealAt (vanishing (infinitySet y)) x =
      Ideal.map (y.G.X.presheaf.germ U.val.val x hx).hom (wall y hy U) := by
  rw [idealAt_affine _ _ U.val hx,vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,
    Closeds.coe_closure,(closedInfinity y).closure_eq]
  rfl

omit [Algebra ℚ A] [Algebra.FiniteType ℚ A] in
theorem localUnion (I : Ideal A) (d : A) (q : Ideal A) [q.IsPrime]
    (R : Type) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R q] :
    Ideal.map (algebraMap A R) (I ⊓ (Ideal.span {d}).radical) =
      Ideal.map (algebraMap A R) I ⊓ (Ideal.span {algebraMap A R d}).radical := by
  rw [IsLocalization.map_inf q.primeCompl,IsLocalization.map_radical q.primeCompl,
    Ideal.map_span,Set.image_singleton]

theorem chartIdeal (r : ℕ) :
    (vanishing (infinitySet y ∪ fibre y hy r)).ideal U.val =
      wall y hy U ⊓ (Ideal.span {coord y hy U - r}).radical := by
  rw [vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,Closeds.coe_closure,
    ((closedInfinity y).union (fibreClosed y hy r)).closure_eq]
  change PrimeSpectrum.vanishingIdeal
    ((U.val.property.fromSpec ⁻¹' infinitySet y) ∪ (U.val.property.fromSpec ⁻¹' fibre y hy r)) = _
  rw [PrimeSpectrum.vanishingIdeal_union]
  have e : PrimeSpectrum.vanishingIdeal (U.val.property.fromSpec ⁻¹' fibre y hy r) =
      (Ideal.span {coord y hy U - r}).radical :=
    (congrArg PrimeSpectrum.vanishingIdeal (onChart y hy U r)).trans
      (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _)
  exact congrArg (fun J => wall y hy U ⊓ J) e

theorem reducedAt (x : y.G.X) (hx : x ∈ U.val.val) (r : ℕ) :
    @idealAt y.G.X (Seat59.divisor y.G.base f r) x =
      idealAt (vanishing (infinitySet y)) x ⊓
        (Ideal.span {(y.G.X.presheaf.germ U.val.val x hx).hom (coord y hy U - r)}).radical := by
  let t : U.val.val := ⟨x,hx⟩
  let q := U.val.property.primeIdealOf t
  let alg : Algebra (ringU y hy U) (O x) := (y.G.X.presheaf.germ U.val.val x hx).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) q.asIdeal := U.val.property.isLocalization_stalk t
  rw [exactDivisor y hy r]
  change idealAt (vanishing (infinitySet y ∪ fibre y hy r)) x = _
  rw [readsWall y hy U x hx,idealAt_affine _ _ U.val hx,chartIdeal y hy U r]
  exact localUnion (wall y hy U) (coord y hy U - r) q.asIdeal (O x)

theorem firstOrder (x : y.G.X) (hx : x ∈ U.val.val) (r : ℕ) (hit : x ∈ fibre y hy r)
    (hs : r ∉ bad (coord y hy U) ⊥) (hb : r ∉ bad (coord y hy U) (wall y hy U)) :
    let d := (y.G.X.presheaf.germ U.val.val x hx).hom (coord y hy U - r)
    d ∈ maximalIdeal (O x) ∧ d ∉ maximalIdeal (O x) ^ 2 ∧
      (x ∈ infinitySet y → d ∉ idealAt (vanishing (infinitySet y)) x ⊔ maximalIdeal (O x) ^ 2) := by
  let t : U.val.val := ⟨x,hx⟩
  let q := U.val.property.primeIdealOf t
  let alg : Algebra (ringU y hy U) (O x) := (y.G.X.presheaf.germ U.val.val x hx).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) q.asIdeal := U.val.property.isLocalization_stalk t
  have heq : U.val.property.fromSpec q = x := U.val.property.fromSpec_primeIdealOf t
  have mem : q ∈ U.val.property.fromSpec ⁻¹' fibre y hy r := by
    change U.val.property.fromSpec q ∈ fibre y hy r
    rwa [heq]
  erw [onChart y hy U r] at mem
  have me : coord y hy U - r ∈ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).mp mem
  have nd := localGood _ _ q.asIdeal bot_le (O x) r hs
  rw [Ideal.map_bot,bot_sup_eq] at nd
  refine ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff (O x) q.asIdeal _).mpr me,nd,?_⟩
  intro h
  have le : wall y hy U ≤ q.asIdeal := by
    refine iInf₂_le q ?_
    change U.val.property.fromSpec q ∈ infinitySet y
    rwa [heq]
  rw [readsWall y hy U x hx]
  exact localGood _ _ q.asIdeal le (O x) r hb

theorem crossingHere (x : y.G.X) (hx : x ∈ U.val.val) (r : ℕ) (hit : x ∈ fibre y hy r)
    (hs : r ∉ bad (coord y hy U) ⊥) (hb : r ∉ bad (coord y hy U) (wall y hy U))
    (hv : r ∉ vertical y hy) (hc : r ∉ atCorner y hy) :
    Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) x) := by
  have := y.G.proper
  have := LocallyOfFiniteType.isLocallyNoetherian y.G.π
  have cr : Crossing (idealAt (vanishing (infinitySet y)) x) := y.snc x
  have reg : IsRegularLocalRing (O x) := R27Marked61.Extension.fromParameters cr
  have eq := y.dim
  rw [dimStalk] at eq
  have dim : ringKrullDim (O x) ≤ 2 := (le_iSup (fun z : y.G.X => ringKrullDim (O z)) x).trans eq.le
  obtain ⟨md,nd,wallGood⟩ := firstOrder y hy U x hx r hit hs hb
  rw [reducedAt y hy U x hx r,(primeParameter dim _ md nd).radical]
  by_cases inf : x ∈ infinitySet y
  · have pr := uniquePrime y x ((goodBoundary y hy r hv hc).2 x inf hit)
    exact crossPair dim _ cr pr _ md (wallGood inf)
  rw [emptyInfinity y x inf,top_inf_eq]
  exact Origin62.oneCross _ md nd

def onSurface : Set ℕ :=
  ⋃ V : ↥(coverFinite y hy).choose, bad (coord y hy V.val) ⊥

def onBoundary : Set ℕ :=
  ⋃ V : ↥(coverFinite y hy).choose, bad (coord y hy V.val) (wall y hy V.val)

/-- The first and third sets are defined by actual local ideal tests.
The restriction test is allowed to include constant branches as well. -/
def three : Fin 3 → Set ℕ :=
  ![onSurface y hy, vertical y hy ∪ atCorner y hy, onBoundary y hy]

theorem threeFinite : ∀ i, (three y hy i).Finite := by
  intro i
  fin_cases i
  · exact Set.finite_iUnion (fun V : ↥(coverFinite y hy).choose => affineFinite y hy V.val ⊥)
  · exact (finiteVertical y hy).union (finiteCorner y hy)
  exact Set.finite_iUnion (fun V : ↥(coverFinite y hy).choose =>
    affineFinite y hy V.val (wall y hy V.val))

/-- All levels outside the same finite family, with no height or section choice. -/
theorem transverse (r : ℕ) (hr : ∀ i, r ∉ three y hy i) :
    HasSimpleNormalCrossings (Seat59.divisor y.G.base f r) := by
  intro x
  by_cases hit : x ∈ fibre y hy r
  · have mem : x ∈ finiteDomain y hy := ⟨_,(show morphism y hy x = level r from hit).symm⟩
    obtain ⟨V,hV⟩ := Set.mem_iUnion.mp ((coverFinite y hy).choose_spec mem)
    obtain ⟨inS,hx⟩ := Set.mem_iUnion.mp hV
    have avoid : r ∉ vertical y hy ∪ atCorner y hy := hr 1
    exact crossingHere y hy V x hx r hit
      (fun h => hr 0 (Set.mem_iUnion.mpr ⟨⟨V,inS⟩,h⟩))
      (fun h => hr 2 (Set.mem_iUnion.mpr ⟨⟨V,inS⟩,h⟩))
      (fun h => avoid (.inl h)) (fun h => avoid (.inr h))
  exact crossingOff y hy r x hit

/-- A single finite family before r is chosen. In the middle slot only,
also exclude the auxiliary positive-order values for the chosen places. -/
def exceptions (t : Trace y) : Fin 3 → Set ℕ :=
  ![onSurface y hy, excluded y t hy, onBoundary y hy]

theorem family (t : Trace y) :
    (∀ i, (exceptions y hy t i).Finite) ∧
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) →
      HasSimpleNormalCrossings (Seat59.divisor y.G.base f r) ∧
      (∀ i, (inc (f-r))⁻¹ ∈ ((boundary y t).v i).R) ∧
      (infinitySet y ∩ fibre y hy r).Finite ∧
      (∀ x ∈ infinitySet y ∩ fibre y hy r,
        (∃! i, x ∈ locus y i) ∧ IsClosed ({x} : Set y.G.X) ∧
        ∃ a : Algebra ℚ (y.G.X.residueField x),
          @Module.Finite ℚ (y.G.X.residueField x) _ _ a.toModule ∧
          @Algebra.IsSeparable ℚ (y.G.X.residueField x) _ _ a) := by
  obtain ⟨fin,ok⟩ := simultaneous y t hy
  constructor
  · intro i
    fin_cases i
    · exact threeFinite y hy 0
    · exact fin
    exact threeFinite y hy 2
  intro r hr
  have hn : r ∉ excluded y t hy := hr 1
  obtain ⟨inv,small,_,hit,_,_⟩ := ok r hn
  refine ⟨transverse y hy r ?_,inv,small,hit⟩
  intro i
  fin_cases i
  · exact hr 0
  · exact fun h => hn (.inl h)
  exact hr 2

theorem reachable (hn : 0 < f.totalDegree)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y) :
    ∃ t : Trace y, let D := boundary y t
      (∀ P : BinaryPolynomial, P ≠ 0 → (D.v D.old).v (inc P) = -(P.totalDegree : ℤ)) ∧
      (∀ i, (exceptions y hy t i).Finite) ∧
      ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) →
        f-r ≠ 0 ∧ (∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R) ∧
        HasSimpleNormalCrossings (Seat59.divisor y.G.base f r) ∧
        topologicalKrullDim y.G.X = 2 := by
  obtain ⟨t⟩ := Trace.history hn path
  obtain ⟨fin,ok⟩ := family y hy t
  refine ⟨t,(boundary y t).degree,fin,?_⟩
  intro r hr
  obtain ⟨cr,inv,_⟩ := ok r hr
  exact ⟨(everyLevel f hn r).1,inv,cr,y.dim⟩

end Critical

namespace DivLine
open scoped nonZeroDivisors
set_option maxHeartbeats 900000

/-- Spread a local generator by clearing one multiplier for a finite generating set. -/
theorem principalNear {A : Type} [CommRing A] [IsNoetherianRing A]
    (J q : Ideal A) [q.IsPrime] (R : Type) [CommRing R] [IsDomain R] [Algebra A R]
    [IsLocalization.AtPrime R q] (d : R) (nd : d ≠ 0)
    (e : Ideal.map (algebraMap A R) J = Ideal.span {d}) :
    ∃ a ∈ J, a ≠ 0 ∧ ∃ w ∉ q, ∀ z ∈ J, a ∣ w*z := by
  let j := algebraMap A R
  have mem : d ∈ Ideal.map j J := e.ge (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨⟨a,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl R).mp mem
  change d * j s.val = j a.val at he
  have unit : IsUnit (j s.val) := IsLocalization.map_units R s
  have nz : a.val ≠ 0 := by
    intro h
    apply nd
    apply unit.mul_left_inj.mp
    rw [he,h,map_zero,zero_mul]
  have eq : Ideal.map j J = Ideal.map j (Ideal.span {a.val}) := by
    rw [e,Ideal.map_span,Set.image_singleton,← he]
    exact Ideal.span_singleton_eq_span_singleton.mpr (associated_mul_unit_right _ _ unit)
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian J
  have clear (x : S) : ∃ b : q.primeCompl, a.val ∣ b.val * x.val := by
    have h : x.val ∈ J := hS.le (Submodule.subset_span x.property)
    have m := Ideal.mem_map_of_mem j h
    rw [eq] at m
    obtain ⟨b,hb,hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      q.primeCompl R _ _).mp m
    exact ⟨⟨b,hb⟩,Ideal.mem_span_singleton.mp hm⟩
  choose b hb using clear
  let w := ∏ x : S, b x
  refine ⟨a.val,a.property,nz,w.val,w.property,?_⟩
  intro z hz
  rw [← hS] at hz
  induction hz using Submodule.span_induction with
  | mem u hu =>
    let x : S := ⟨u,hu⟩
    have div : (b x).val ∣ w.val := by
      exact map_dvd q.primeCompl.subtype (Finset.dvd_prod_of_mem b (Finset.mem_univ x))
    exact (hb x).trans (mul_dvd_mul_right div u)
  | zero => simp
  | add x y _ _ ih ik => rw [mul_add]; exact dvd_add ih ik
  | smul c x _ ih =>
    rw [smul_eq_mul,mul_left_comm]
    exact dvd_mul_of_dvd_right ih _

variable {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]

theorem nonzeroStalk [IsLocallyNoetherian S] (I : S.IdealSheafData)
    (cr : HasSimpleNormalCrossings I) (x : S) :
    ∃ d : O x, d ≠ 0 ∧ idealAt I x = Ideal.span {d} := by
  obtain ⟨ι,fi,z,_,hz,hc,n,i,_,he⟩ := cr x
  let w : ι → IsLocalRing.maximalIdeal (O x) :=
    fun j => ⟨z j,hz.ge (Ideal.subset_span ⟨j,rfl⟩)⟩
  have li := Origin62.Residue.tangent w hz hc
  refine ⟨_,Finset.prod_ne_zero_iff.mpr ?_,he⟩
  intro j _
  exact fun h => li.ne_zero (i j) ((IsLocalRing.maximalIdeal (O x)).toCotangent_eq_zero
    (w (i j)) |>.mpr (show z (i j) ∈ IsLocalRing.maximalIdeal (O x) ^ 2 by rw [h]; exact Submodule.zero_mem _))

theorem cartier [IsLocallyNoetherian S] (I : S.IdealSheafData)
    (cr : HasSimpleNormalCrossings I) : IsEffectiveCartier I := by
  intro x
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.Opens) from trivial)
  let U : S.affineOpens := ⟨V,hV⟩
  let t : V := ⟨x,hx⟩
  let q := hV.primeIdealOf t
  have noeth : IsNoetherianRing Γ(S,V) := IsLocallyNoetherian.component_noetherian U
  let alg : Algebra Γ(S,V) (O x) := (S.presheaf.germ V x hx).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) q.asIdeal := hV.isLocalization_stalk t
  obtain ⟨d,nd,e⟩ := nonzeroStalk I cr x
  rw [idealAt_affine I x U hx] at e
  obtain ⟨a,ha,na,w,hw,clear⟩ := principalNear (I.ideal U) q.asIdeal (O x) d nd e
  have unit : IsUnit ((S.presheaf.germ V x hx).hom w) :=
    IsLocalization.map_units (O x) (⟨w,hw⟩ : q.asIdeal.primeCompl)
  let W := S.affineBasicOpen (U := U) w
  have hx' : x ∈ W.val := (S.mem_basicOpen w x hx).mpr unit
  let r := (S.presheaf.map (homOfLE (S.affineBasicOpen_le (V := U) w)).op).hom
  have ne : Nonempty W.val := ⟨⟨x,hx'⟩⟩
  refine ⟨W,hx',r a,mem_nonZeroDivisors_iff_ne_zero.mpr ?_,?_⟩
  · intro h
    apply na
    apply germ_injective_of_isIntegral _ x hx
    have he : (S.presheaf.germ W.val x hx').hom (r a) = (S.presheaf.germ V x hx).hom a :=
      S.presheaf.germ_res_apply _ x hx' a
    rw [← he,h,map_zero,map_zero]
  let alg' : Algebra Γ(S,V) Γ(S,W.val) := r.toAlgebra
  have loc' : IsLocalization.Away w Γ(S,W.val) := hV.isLocalization_basicOpen w
  have u : IsUnit (r w) := IsLocalization.Away.algebraMap_isUnit w (S := Γ(S,W.val))
  rw [← I.map_ideal (show W ≤ U from S.affineBasicOpen_le w)]
  change Ideal.map r (I.ideal U) = Ideal.span {r a}
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem r ha))
  intro z hz
  apply Ideal.mem_span_singleton.mpr
  have div := map_dvd r (clear z hz)
  rw [map_mul] at div
  exact (u.dvd_mul_left).mp div

open CategoryTheory.Limits
variable (I : S.IdealSheafData)

structure Frame where
  V : S.affineOpens
  r : Γ(S,V.val)
  eqn : I.ideal V = Ideal.span {r}
  nz : ∀ x (h : x ∈ V.val), (S.presheaf.germ V.val x h).hom r ≠ 0

abbrev Frame.U {I : S.IdealSheafData} (F : Frame I) := F.V.val
abbrev A (x : S) := FractionRing (O x)
abbrev inc (x : S) := algebraMap (O x) (A x)
omit [AlgebraicGeometry.IsIntegral S] in
theorem inj (x : S) : Function.Injective (inc x) := IsFractionRing.injective _ _

def value (U : S.Opens) (x : S) (h : x ∈ U) : Γ(S,U) →+* A x :=
  (inc x).comp (S.presheaf.germ U x h).hom

abbrev res {U V : S.Opens} (e : U ≤ V) := (S.presheaf.map (homOfLE e).op).hom
omit [AlgebraicGeometry.IsIntegral S] in
theorem value_res {U V : S.Opens} (e : U ≤ V) (x : S) (h : x ∈ U) (a : Γ(S,V)) :
    value U x h (res e a) = value V x (e h) a :=
  congrArg (inc x) (S.presheaf.germ_res_apply (homOfLE e) x h a)

theorem frames [IsLocallyNoetherian S] (cr : HasSimpleNormalCrossings I) (x : S) :
    ∃ F : Frame I, x ∈ F.U := by
  obtain ⟨V,hx,r,hr,he⟩ := cartier I cr x
  have := (show Nonempty V.val from ⟨⟨x,hx⟩⟩)
  refine ⟨⟨V,r,he,fun z hz => ?_⟩,hx⟩
  exact (map_ne_zero_iff _ (germ_injective_of_isIntegral _ z hz)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hr)

open scoped Classical in
def factor (F : Frame I) (x : S) : A x :=
  if h : x ∈ F.U then (value F.U x h F.r)⁻¹ else 0

theorem cancel (F : Frame I) (x : S) (h : x ∈ F.U) :
    value F.U x h F.r * factor I F x = 1 := by
  have ne : value F.U x h F.r ≠ 0 := (map_ne_zero_iff _ (inj x)).mpr (F.nz x h)
  rw [factor,dite_eq_left h,mul_inv_cancel₀ ne]

theorem unit (F : Frame I) (x : S) (h : x ∈ F.U) : IsUnit (factor I F x) :=
  isUnit_of_mul_isUnit_right (show IsUnit (value F.U x h F.r * factor I F x) from
    (cancel I F x h).symm ▸ isUnit_one)

section Ratio
variable [IsAffineHom (pullback.diagonal (terminal.from S))]

theorem ratio (F G : Frame I) :
    ∃ u : Γ(S,F.U ⊓ G.U), ∀ x (h : x ∈ F.U ⊓ G.U),
      factor I F x = value _ x h u * factor I G x := by
  let W : S.affineOpens := ⟨F.U ⊓ G.U,IsAffineOpen.inf F.V.property G.V.property⟩
  have he : Ideal.span {res (inf_le_left : W.val ≤ F.U) F.r} =
      Ideal.span {res (inf_le_right : W.val ≤ G.U) G.r} := by
    have left := I.map_ideal (show W ≤ F.V from (inf_le_left : F.U ⊓ G.U ≤ F.U))
    have right := I.map_ideal (show W ≤ G.V from (inf_le_right : F.U ⊓ G.U ≤ G.U))
    rw [F.eqn,Ideal.map_span,Set.image_singleton] at left
    rw [G.eqn,Ideal.map_span,Set.image_singleton] at right
    exact left.trans right.symm
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
    (he.ge (Ideal.subset_span (Set.mem_singleton _)))
  refine ⟨u,fun x hx => ?_⟩
  have e := congrArg (value W.val x hx) hu
  erw [map_mul,value_res,value_res] at e
  have cf := cancel I F x hx.1
  have cg := cancel I G x hx.2
  calc
    _ = factor I F x * (value G.U x hx.2 G.r * factor I G x) := by rw [cg,mul_one]
    _ = (value F.U x hx.1 F.r * factor I F x) * (value W.val x hx u * factor I G x) := by
      rw [e]; ring
    _ = _ := by rw [cf,one_mul]

end Ratio
omit [AlgebraicGeometry.IsIntegral S] in
theorem ext {U : S.Opens} {s t : Γ(S,U)}
    (h : ∀ x (hx : x ∈ U), value U x hx s = value U x hx t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext (F := S.presheaf) S.sheaf.property (U := Opposite.op U)
  intro x hx
  obtain ⟨V,hV,i,j,e⟩ := S.presheaf.germ_eq x hx hx s t (inj x (h x hx))
  exact ⟨V,i.le,hV,by rwa [Subsingleton.elim j i] at e⟩

abbrev Family (U : S.Opens) := ∀ x : ↥U, A x.val

local instance action (U : S.Opens) : Module Γ(S,U) (Family U) :=
  Module.compHom (Family U) (RingHom.pi (fun x : ↥U => value U x.val x.property))

/-- Families of local fractions whose product with every local equation
is regular. Compatibility is checked on all frame overlaps. -/
def pieces (U : S.Opens) : Submodule Γ(S,U) (Family U) where
  carrier := {t | ∀ F : Frame I, ∃ a : Γ(S,U ⊓ F.U), ∀ x (hx : x ∈ U) (hy : x ∈ F.U),
    t ⟨x,hx⟩ = value (U ⊓ F.U) x ⟨hx,hy⟩ a * factor I F x}
  zero_mem' := by
    intro F
    refine ⟨0,fun x hx hy => ?_⟩
    rw [map_zero,zero_mul]; rfl
  add_mem' := by
    intro t u ht hu F
    obtain ⟨a,ha⟩ := ht F
    obtain ⟨b,hb⟩ := hu F
    refine ⟨a+b,fun x hx hy => ?_⟩
    rw [map_add,add_mul,← ha x hx hy,← hb x hx hy]; rfl
  smul_mem' := by
    intro r t ht F
    obtain ⟨a,ha⟩ := ht F
    refine ⟨res inf_le_left r * a,fun x hx hy => ?_⟩
    erw [map_mul,value_res,mul_assoc,← ha x hx hy]; rfl

abbrev M (U : S.Opens) := ↥(pieces I U)

def restrict {I : S.IdealSheafData} {U V : S.Opens} (e : U ≤ V) (t : M I V) : M I U := by
  refine ⟨fun x => t.val ⟨x.val,e x.property⟩,?_⟩
  intro F
  obtain ⟨a,ha⟩ := t.property F
  refine ⟨res (inf_le_inf e le_rfl) a,fun x hx hy => ?_⟩
  erw [value_res]
  exact ha x (e hx) hy

def pre : PresheafOfModules.{0} (S.presheaf ⋙ forget₂ _ RingCat) where
  obj U := ModuleCat.of Γ(S,U.unop) (M I U.unop)
  map {U V} i :=
    letI := Module.compHom (M I V.unop) (res i.unop.le)
    ModuleCat.ofHom (X := M I U.unop) (Y := M I V.unop) {
    toFun := restrict i.unop.le
    map_add' := by intros; rfl
    map_smul' := by
      intro a t
      apply Subtype.ext
      funext x
      change value U.unop x.val _ a * _ = value V.unop x.val x.property (res i.unop.le a) * _
      exact congrArg (fun a => a * t.val ⟨x.val,i.unop.le x.property⟩)
        (value_res i.unop.le x.val x.property a).symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

open TopologicalSpace.Opens

theorem glue {I : S.IdealSheafData} {ι : Type} (U : ι → S.Opens) (s : ∀ i, M I (U i))
    (hs : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), (s i).val ⟨x,hi⟩ = (s j).val ⟨x,hj⟩) :
    ∃! t : M I (iSup U), ∀ i, restrict (le_iSup U i) t = s i := by
  choose pick hp using (fun y : ↥(iSup U) => mem_iSup.mp y.property)
  let t : Family (iSup U) := fun y => (s (pick y)).val ⟨y.val,hp y⟩
  have agree (i : ι) (x : S) (hi : x ∈ U i) : t ⟨x,le_iSup U i hi⟩ = (s i).val ⟨x,hi⟩ :=
    hs _ _ _ _ _
  have ok : t ∈ pieces I (iSup U) := by
    intro F
    choose a ha using (fun i => (s i).property F)
    let V := fun i => U i ⊓ F.U
    have good : S.presheaf.IsCompatible V a := by
      intro i j
      change res (inf_le_left : V i ⊓ V j ≤ V i) (a i) = res inf_le_right (a j)
      apply ext
      intro x hx
      refine (value_res (inf_le_left : V i ⊓ V j ≤ V i) x hx (a i)).trans
        (Eq.trans ?_ (value_res (inf_le_right : V i ⊓ V j ≤ V j) x hx (a j)).symm)
      apply (unit I F x hx.1.2).mul_left_inj.mp
      exact (ha i x hx.1.1 hx.1.2).symm.trans
        ((hs i j x hx.1.1 hx.2.1).trans (ha j x hx.2.1 hx.2.2))
    have aux (W : S.Opens) (e : ∀ i, V i ≤ W) (eq : iSup V = W) :
        ∃ r : Γ(S,W), ∀ i, res (e i) r = a i := by
      subst W
      exact (S.sheaf.existsUnique_gluing V a good).exists
    obtain ⟨r,hr⟩ := aux (iSup U ⊓ F.U) (fun i => inf_le_inf (le_iSup U i) le_rfl)
      (iSup_inf_eq U F.U).symm
    refine ⟨r,fun x hx hy => ?_⟩
    obtain ⟨i,hi⟩ := mem_iSup.mp hx
    have eq := ha i x hi hy
    erw [← hr i,value_res] at eq
    exact (agree i x hi).trans eq
  refine ⟨⟨t,ok⟩,fun i => Subtype.ext (funext fun y => agree i y.val y.property),?_⟩
  intro u hu
  apply Subtype.ext
  funext y
  exact congrArg (fun z : M I (U (pick y)) => z.val ⟨y.val,hp y⟩) (hu (pick y))

def L : S.Modules := by
  refine ⟨pre I,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := S.toTopCat)
    (pre I).presheaf).mpr
  intro ι U s hs
  apply glue (I := I) U s
  intro i j x hi hj
  exact congrArg (fun z : M I (U i ⊓ U j) => z.val ⟨x,hi,hj⟩) (hs i j)

variable [IsAffineHom (pullback.diagonal (terminal.from S))]

def times (F : Frame I) {U : S.Opens} (h : U ≤ F.U) : Γ(S,U) →ₗ[Γ(S,U)] M I U where
  toFun a := ⟨fun y => value U y.val y.property a * factor I F y.val,by
    intro G
    obtain ⟨u,hu⟩ := ratio I F G
    let e : U ⊓ G.U ≤ F.U ⊓ G.U := inf_le_inf h le_rfl
    refine ⟨res inf_le_left a * res e u,fun x hx hy => ?_⟩
    dsimp only
    have ea := value_res (inf_le_left : U ⊓ G.U ≤ U) x ⟨hx,hy⟩ a
    have eb := value_res e x ⟨hx,hy⟩ u
    erw [map_mul,mul_assoc,ea,eb,← hu x ⟨h hx,hy⟩]⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    change value U _ _ (a+b) * _ = _ + _
    rw [map_add,add_mul]
  map_smul' a b := by
    apply Subtype.ext
    funext y
    change value U _ _ (a*b) * _ = value U _ _ a * _
    rw [map_mul,mul_assoc]

theorem bij (F : Frame I) {U : S.Opens} (h : U ≤ F.U) : Function.Bijective (times I F h) := by
  constructor
  · intro a b he
    apply ext
    intro x hx
    apply (unit I F x (h hx)).mul_left_inj.mp
    exact congrArg (fun z : M I U => z.val ⟨x,hx⟩) he
  intro t
  obtain ⟨a,ha⟩ := t.property F
  let e : U ≤ U ⊓ F.U := le_inf le_rfl h
  refine ⟨res e a,Subtype.ext (funext fun y => ?_)⟩
  exact (congrArg (fun z => z * factor I F y.val) (value_res e y.val y.property a)).trans
    (ha y.val y.property (h y.property)).symm

theorem natural (F : Frame I) {U V : S.Opens} (e : U ≤ V) (h : V ≤ F.U) (a : Γ(S,V)) :
    times I F (e.trans h) (res e a) = restrict e (times I F h a) := by
  apply Subtype.ext
  funext y
  exact congrArg (fun z => z * factor I F y.val) (value_res e y.val y.property a)

def trivialize (F : Frame I) :
    SheafOfModules.unit _ ≅ SheafOfModules.over (L I) F.U := by
  apply (SheafOfModules.forget _).preimageIso
  refine PresheafOfModules.isoMk (fun U =>
    (LinearEquiv.ofBijective _ (bij I F U.unop.hom.le)).toModuleIso) ?_
  intro U V i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact natural I F i.unop.left.le U.unop.hom.le a

omit [IsAffineHom (pullback.diagonal (terminal.from S))] in
def sectionOne : M I ⊤ := by
  refine ⟨fun _ => 1,?_⟩
  intro F
  refine ⟨res inf_le_right F.r,fun x hx hy => ?_⟩
  erw [value_res]
  exact (cancel I F x hy).symm

theorem eval_one (F : Frame I) :
    restrict (le_top : F.U ≤ ⊤) (sectionOne I) = times I F le_rfl F.r := by
  apply Subtype.ext
  funext y
  exact (cancel I F y.val y.property).symm

abbrev atPt {I : S.IdealSheafData} {U : S.Opens} (x : S) (hx : x ∈ U)
    (t : M I U) : stalk (L I) x := germ (L I) (U := U) t x hx

omit [IsAffineHom (pullback.diagonal (terminal.from S))] in
theorem at_res {I : S.IdealSheafData} {U V : S.Opens} (e : U ≤ V)
    (x : S) (hx : x ∈ U) (t : M I V) :
    atPt x hx (restrict e t) = atPt x (e hx) t :=
  (L I).presheaf.germ_res_apply (homOfLE e) x hx t

def toStalk (F : Frame I) (x : S) (hx : x ∈ F.U) : O x →ₗ[O x] stalk (L I) x :=
  LinearMap.toSpanSingleton _ _ (atPt x hx (times I F le_rfl 1))

theorem at_times (F : Frame I) {U : S.Opens} (e : U ≤ F.U)
    (x : S) (hx : x ∈ U) (a : Γ(S,U)) :
    atPt x hx (times I F e a) = toStalk I F x (e hx) ((S.presheaf.germ U x hx).hom a) := by
  have h : times I F e a = a • restrict e (times I F le_rfl 1) := by
    rw [← natural,map_one,← map_smul,smul_eq_mul,mul_one]
  rw [h]
  have s : ∀ t : M I U, atPt x hx (a • t) =
      (S.presheaf.germ U x hx).hom a • atPt x hx t :=
    fun t => (pre I).germ_smul (R := S.presheaf) x U hx a t
  rw [s,at_res]
  rfl

theorem stalkBij (F : Frame I) (x : S) (hx : x ∈ F.U) :
    Function.Bijective (toStalk I F x hx) := by
  constructor
  · intro a b eq
    obtain ⟨U,hu,r,rfl⟩ := S.presheaf.exists_germ_eq (x := x) a
    obtain ⟨V,hv,s,rfl⟩ := S.presheaf.exists_germ_eq (x := x) b
    let i : U ⊓ F.U ≤ F.U := inf_le_right
    let j : V ⊓ F.U ≤ F.U := inf_le_right
    have hU : x ∈ U ⊓ F.U := ⟨hu,hx⟩
    have hV : x ∈ V ⊓ F.U := ⟨hv,hx⟩
    let u : U ⊓ F.U ≤ U := inf_le_left
    let v : V ⊓ F.U ≤ V := inf_le_left
    have er : (S.presheaf.germ _ x hU).hom (res u r) = (S.presheaf.germ _ x hu).hom r :=
      S.presheaf.germ_res_apply _ x hU r
    have es : (S.presheaf.germ _ x hV).hom (res v s) = (S.presheaf.germ _ x hv).hom s :=
      S.presheaf.germ_res_apply _ x hV s
    have e : atPt x hU (times I F i (res u r)) = atPt x hV (times I F j (res v s)) := by
      rw [at_times,at_times,er,es]
      exact eq
    obtain ⟨W,hw,k,l,h⟩ := (L I).presheaf.germ_eq x hU hV
      (times I F i (res u r)) (times I F j (res v s)) e
    apply inj x
    apply (unit I F x hx).mul_left_inj.mp
    have m := congrArg (fun z : M I W => z.val ⟨x,hw⟩) h
    change value _ x hU (res u r) * factor I F x = value _ x hV (res v s) * factor I F x at m
    rw [value_res,value_res] at m
    exact m
  intro t
  obtain ⟨U,hu,r,rfl⟩ := (L I).presheaf.exists_germ_eq (x := x) t
  let e := (inf_le_left : U ⊓ F.U ≤ U)
  have h : x ∈ U ⊓ F.U := ⟨hu,hx⟩
  obtain ⟨a,ha⟩ := (bij I F (inf_le_right : U ⊓ F.U ≤ F.U)).surjective (restrict e r)
  refine ⟨(S.presheaf.germ _ x h).hom a,?_⟩
  exact (at_times I F inf_le_right x h a).symm.trans
    ((congrArg (atPt (I := I) x h) ha).trans (at_res e x h r))

def readAt (F : Frame I) (x : S) (hx : x ∈ F.U) : stalk (L I) x ≃ₗ[O x] O x :=
  (LinearEquiv.ofBijective _ (stalkBij I F x hx)).symm

theorem read_one (F : Frame I) (x : S) (hx : x ∈ F.U) :
    readAt I F x hx (atPt (U := ⊤) x trivial (sectionOne I)) =
      (S.presheaf.germ F.U x hx).hom F.r := by
  apply (readAt I F x hx).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (at_res le_top x hx (sectionOne I)).symm.trans
    ((congrArg (atPt x hx) (eval_one I F)).trans (at_times I F le_rfl x hx _))

theorem lineOf [IsLocallyNoetherian S] (cr : HasSimpleNormalCrossings I) : LineOf I (L I) := by
  constructor
  · intro x
    obtain ⟨F,hx⟩ := frames I cr x
    exact ⟨F.U,hx,⟨(trivialize I F).symm⟩⟩
  refine ⟨sectionOne I,fun x => ?_⟩
  obtain ⟨F,hx⟩ := frames I cr x
  refine ⟨readAt I F x hx,?_⟩
  change idealAt I x = Ideal.span {readAt I F x hx (atPt (U := ⊤) x trivial (sectionOne I))} ∧
    readAt I F x hx (atPt (U := ⊤) x trivial (sectionOne I)) ∈ (O x)⁰
  rw [read_one,idealAt_affine _ _ F.V hx,F.eqn,Ideal.map_span,Set.image_singleton]
  exact ⟨rfl,mem_nonZeroDivisors_iff_ne_zero.mpr (F.nz x hx)⟩

end DivLine

namespace Critical
open CategoryTheory.Limits Components
variable {f : BinaryPolynomial} (y : State f) (hy : free y)

theorem lineAt (r : ℕ) (hr : ∀ i, r ∉ three y hy i) :
    IsEffectiveCartier (Seat59.divisor y.G.base f r) ∧
      ∃ F : y.G.X.Modules, LineOf (Seat59.divisor y.G.base f r) F := by
  have := y.G.proper
  have := y.G.integral
  have := LocallyOfFiniteType.isLocallyNoetherian y.G.π
  have sep : IsSeparated (y.G.π ≫ terminal.from (sp ℚ)) := inferInstance
  rw [show y.G.π ≫ terminal.from (sp ℚ) = terminal.from y.G.X from Subsingleton.elim _ _] at sep
  let I : y.G.X.IdealSheafData := Seat59.divisor y.G.base f r
  have cr : HasSimpleNormalCrossings I := transverse y hy r hr
  exact ⟨DivLine.cartier I cr,DivLine.L I,DivLine.lineOf I cr⟩

theorem marked (hn : 0 < f.totalDegree)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y) :
    ∃ t : Trace y, let D := boundary y t
      (∀ P : BinaryPolynomial, P ≠ 0 → (D.v D.old).v (inc P) = -(P.totalDegree : ℤ)) ∧
      (∀ i, (exceptions y hy t i).Finite) ∧
      ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) →
        f-r ≠ 0 ∧ (∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R) ∧
        HasSimpleNormalCrossings (Seat59.divisor y.G.base f r) ∧
        IsEffectiveCartier (Seat59.divisor y.G.base f r) ∧
        (∃ F : y.G.X.Modules, LineOf (Seat59.divisor y.G.base f r) F) ∧
        topologicalKrullDim y.G.X = 2 := by
  obtain ⟨t,deg,fin,ok⟩ := reachable y hy hn path
  refine ⟨t,deg,fin,?_⟩
  intro r hr
  obtain ⟨ne,inv,cr,dim⟩ := ok r hr
  have pass : ∀ i, r ∉ three y hy i := by
    intro i
    fin_cases i
    · exact hr 0
    · exact fun h => (show r ∉ excluded y t hy from hr 1) (.inl h)
    exact hr 2
  obtain ⟨eff,F⟩ := lineAt y hy r pass
  exact ⟨ne,inv,cr,eff,F,dim⟩
end Critical

namespace Frames
open CategoryTheory.Limits
open scoped nonZeroDivisors
set_option maxHeartbeats 650000
variable {S : Scheme.{0}} (L : S.Modules) (U : S.Opens)
variable (e : SheafOfModules.unit _ ≅ SheafOfModules.over L U)

def times {V : S.Opens} (h : V ≤ U) : Γ(S,V) →ₗ[Γ(S,V)] Γ(L,V) :=
  (e.hom.val.app (Opposite.op (Over.mk (homOfLE h)))).hom

theorem bij {V : S.Opens} (h : V ≤ U) : Function.Bijective (times L U e h) := by
  let f := (SheafOfModules.evaluation _ (Opposite.op (Over.mk (homOfLE h)))).mapIso e
  exact ConcreteCategory.bijective_of_isIso f.hom

theorem res {V W : S.Opens} (k : W ≤ V) (h : V ≤ U) (a : Γ(S,V)) :
    times L U e (k.trans h) ((S.presheaf.map (homOfLE k).op).hom a) =
      L.presheaf.map (homOfLE k).op (times L U e h a) := by
  let i : Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE k) (Subsingleton.elim _ _)
  exact ConcreteCategory.congr_hom (e.hom.val.naturality i.op) a

def frame : Γ(L,U) := times L U e le_rfl 1

theorem at_times {V : S.Opens} (h : V ≤ U) (x : S) (hx : x ∈ V) (a : Γ(S,V)) :
    germ L (times L U e h a) x hx =
      (S.presheaf.germ V x hx).hom a • germ L (frame L U e) x (h hx) := by
  have eq : times L U e h a = a • L.presheaf.map (homOfLE h).op (frame L U e) := by
    rw [frame,← res,map_one,← map_smul,smul_eq_mul,mul_one]
  rw [eq]
  have s : ∀ t : Γ(L,V), germ L (a • t) x hx =
      (S.presheaf.germ V x hx).hom a • germ L t x hx :=
    fun t => L.val.germ_smul (R := S.presheaf) x V hx a t
  rw [s]
  exact congrArg ((S.presheaf.germ V x hx).hom a • ·)
    (L.presheaf.germ_res_apply (homOfLE h) x hx (frame L U e))

theorem generator (x : S) (hx : x ∈ U) : Generates L (frame L U e) x hx := by
  apply top_unique
  intro z _
  obtain ⟨V,hv,r,rfl⟩ := L.presheaf.exists_germ_eq (x := x) z
  let W := V ⊓ U
  have hw : x ∈ W := ⟨hv,hx⟩
  let i := homOfLE (show W ≤ V from inf_le_left)
  obtain ⟨a,ha⟩ := (bij L U e (show W ≤ U from inf_le_right)).surjective
    (L.presheaf.map i.op r)
  refine Submodule.mem_span_singleton.mpr ⟨(S.presheaf.germ W x hw).hom a,?_⟩
  rw [← at_times L U e (show W ≤ U from inf_le_right) x hw a,ha]
  exact L.presheaf.germ_res_apply i x hw r

theorem independent (x : S) (hx : x ∈ U) (c : O x)
    (hc : c • germ L (frame L U e) x hx = 0) : c = 0 := by
  obtain ⟨V,hv,r,rfl⟩ := S.presheaf.exists_germ_eq (x := x) c
  let W := V ⊓ U
  have hw : x ∈ W := ⟨hv,hx⟩
  let i := homOfLE (show W ≤ V from inf_le_left)
  let h : W ≤ U := inf_le_right
  let a := (S.presheaf.map i.op).hom r
  have he : (S.presheaf.germ W x hw).hom a = (S.presheaf.germ V x hv).hom r :=
    S.presheaf.germ_res_apply i x hw r
  have eq : germ L (times L U e h a) x hw = germ L (0 : Γ(L,W)) x hw := by
    rw [at_times,he]
    exact hc.trans (map_zero (L.presheaf.germ W x hw).hom).symm
  obtain ⟨T,ht,j,k,ht'⟩ := L.presheaf.germ_eq x hw hw (times L U e h a) 0 eq
  rw [map_zero] at ht'
  have zero : (S.presheaf.map j.op).hom a = 0 := by
    apply (bij L U e (j.le.trans h)).injective
    rw [map_zero]
    exact (res L U e j.le h a).trans ht'
  have hg : (S.presheaf.germ T x ht).hom ((S.presheaf.map j.op).hom a) =
      (S.presheaf.germ W x hw).hom a := S.presheaf.germ_res_apply j x ht a
  rw [zero,map_zero,he] at hg
  exact hg.symm

theorem localFrames (line : IsLine L) :
    ∃ F : LocalFrames L, ∀ x, Nonempty (SheafOfModules.over L (F.U x) ≅ SheafOfModules.unit _) := by
  choose V hv h using line
  let b := fun x => (Classical.choice (h x)).symm
  exact ⟨⟨V,hv,fun x => frame L _ (b x),fun x => generator L _ (b x),
    fun x => independent L _ (b x) x (hv x)⟩,h⟩

theorem logFrames {f : BinaryPolynomial} (y : State f) (r : ℕ)
    (line : IsLine (logLine y.G f r)) :
    ∃ F : LocalFrames (logLine y.G f r),
      ∀ x, Nonempty (SheafOfModules.over (logLine y.G f r) (F.U x) ≅ SheafOfModules.unit _) :=
  localFrames _ line

theorem integralFrames {f : BinaryPolynomial} (y : State f) (E : y.G.Y.Modules)
    (line : IsLine E) : ∃ F : LocalFrames E,
      ∀ x, Nonempty (SheafOfModules.over E (F.U x) ≅ SheafOfModules.unit _) :=
  localFrames _ line

end Frames

namespace Critical
open Components
variable {f : BinaryPolynomial} (y : State f) (hy : free y)

theorem arbitrarilyLarge (t : Trace y) (n : ℕ) :
    ∃ r > n, (∀ i, r ∉ exceptions y hy t i) ∧
      HasSimpleNormalCrossings (Seat59.divisor y.G.base f r) := by
  obtain ⟨fin,all⟩ := family y hy t
  obtain ⟨r,hr⟩ := ((Set.finite_iUnion fin).union (Set.finite_Iic n)).exists_notMem
  have h (i) : r ∉ exceptions y hy t i := fun e => hr (.inl (Set.mem_iUnion.mpr ⟨i,e⟩))
  exact ⟨r,lt_of_not_ge (fun e => hr (.inr e)),h,(all r h).1⟩

theorem selectedLog (r : ℕ) (hr : ∀ i, r ∉ three y hy i)
    (K : y.G.X.Modules) (k : Canonical y.G.π K) :
    IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) := by
  obtain ⟨_,F,hF⟩ := lineAt y hy r hr
  exact Seat59.selected k hF

/-- Precisely the fields still needed at a good level on the specified surface.
No choice of a different line, boundary or integral plane occurs here. -/
structure Remaining (D : Boundary) (r : ℕ) where
  K : y.G.X.Modules
  canonical : Canonical y.G.π K
  a : D.I → Kxy
  old : a D.old ≠ 0
  E : ChartSystem y.G.π (logLine y.G f r) D a
  frames : LocalFrames (logLine y.G f r)
  trivialize : ∀ x, Nonempty
    (SheafOfModules.over (logLine y.G f r) (frames.U x) ≅ SheafOfModules.unit _)
  ext : y.G.Y.Modules
  line : IsLine ext
  ident : pb y.G.j ext ≅ logLine y.G f r
  transport : Transport (y.G.height ext line ident) frames.basis
  metric : Gauge y.G.π frames.basis
  patches : Archimedean y.G.π (logLine y.G f r)
  whole : Whole (y.G.height ext line ident) y.G.base.ι
  equations : Equations E transport.atlas patches whole

theorem restIff (D : Boundary) (r : ℕ) (hr : ∀ i, r ∉ three y hy i) :
    Nonempty (Remaining y D r) ↔ Nonempty (Charts y.G D f r) := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨_,F,hF⟩ := lineAt y hy r hr
    exact ⟨⟨transverse y hy r hr,a.K,F,a.canonical,hF,y.dim,a.a,a.old,a.E,a.frames,
      a.trivialize,a.ext,a.line,a.ident,a.transport,a.metric,a.patches,a.whole,a.equations⟩⟩
  rintro ⟨a⟩
  exact ⟨⟨a.K,a.canonical,a.a,a.old,a.E,a.frames,a.trivialize,a.ext,a.line,a.ident,
    a.transport,a.metric,a.patches,a.whole,a.equations⟩⟩

def ChartWork : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y),
    let t := Classical.choice (Trace.history hn path)
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
      Nonempty (Remaining y (boundary y t) r)

theorem endFromData (work : ChartWork) : EndGoal := by
  intro f hn y hy path
  let t := Classical.choice (Trace.history hn path)
  refine ⟨⟨boundary y t,exceptions y hy t,(family y hy t).1,?_⟩⟩
  intro r hr ne
  apply (restIff y hy _ r ?_).mp (work f hn y hy path r hr ne)
  intro i
  fin_cases i
  · exact hr 0
  · exact fun h => (show r ∉ excluded y t hy from hr 1) (.inl h)
  exact hr 2

theorem applicationAtLine (tv : Row27.TVSpec) (s : Further) (w : ChartWork)
    (sectors : R27Smooth62.SectorWork target (sectorT s (endFromData w)))
    (planes : R27Smooth62.PlaneWork target (planeT s (endFromData w))) :
    PolynomialValues.Statement :=
  application tv s (endFromData w) sectors planes

end Critical

end R27Terminal63
