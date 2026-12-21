import R27Division62
import R27Point62
import R27Smooth62
import R27Local62
import R27Jets62

/-! Successors of a marked pencil at a closed point.

The final results are Successor63.complete, Successor63.atCentre and
Successor63.produce. The proof of Next.presentation compares finite jets
with the actual exceptional stalks and preserves the complementary algebra.
-/

/-! ## R27Chart63 -/
/-! A formal lifting argument on the two actual incidence charts. -/
noncomputable section
namespace Successor63
open IsLocalRing Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1200000
variable {A B : Type} [CommRing A] [CommRing B]

/-- A derivation in the transverse direction, including along the zero fibre. -/
structure Direction (u v : A) where
  D : A → A
  add : ∀ x y, D (x+y) = D x + D y
  mul : ∀ x y, D (x*y) = x * D y + y * D x
  fixed : D u = 0
  moves : D v = 1

variable {u v : A}

theorem correct (d : Direction u v) (f : A →+* B) (t : B) (I : Ideal B) (sq : I^2 = ⊥)
    (he : f u * t - f v ∈ I) :
    ∃ g : A →+* B, g u * t = g v ∧ ∀ x, g x - f x ∈ I := by
  let e := f u * t - f v
  have ee : e^2 = 0 := by
    have h := Ideal.pow_mem_pow he 2
    rw [sq] at h
    exact h
  have o : d.D 1 = 0 := by
    have h := d.mul 1 1
    rw [one_mul,one_mul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  have z : d.D 0 = 0 := by simpa using d.mul 0 0
  let g : A →+* B := {
    toFun := fun x => f x + e * f (d.D x)
    map_one' := by simp [o]
    map_zero' := by simp [z]
    map_add' := by intro x y; rw [d.add,map_add,map_add]; ring
    map_mul' := by
      intro x y
      rw [d.mul,map_mul,map_add,map_mul,map_mul]
      linear_combination -f (d.D x) * f (d.D y) * ee }
  refine ⟨g,?_,fun x => ?_⟩
  · change (f u + e * f (d.D u)) * t = f v + e * f (d.D v)
    rw [d.fixed,d.moves,map_zero,map_one,mul_one,mul_zero,add_zero]
    exact (add_sub_cancel _ _).symm.trans (by unfold e; ring)
  · change f x + e * f (d.D x) - f x ∈ I
    rw [add_sub_cancel_left]
    exact I.mul_mem_right _ he

def relation (u v : A) := C u * X - C v
abbrev rel (u v : A) := Ideal.span {relation u v}
abbrev Chart (u v : A) := A[X] ⧸ rel u v
abbrev incl (u v : A) := (Ideal.Quotient.mk (rel u v)).comp C

theorem rel_zero (u v : A) :
    incl u v u * Ideal.Quotient.mk (rel u v) X = incl u v v := by
  rw [incl,RingHom.comp_apply,RingHom.comp_apply,← map_mul,← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def toChart (f : A →+* B) (t : B) (eq : f u * t = f v) : Chart u v →+* B :=
  Ideal.Quotient.lift (rel u v) (eval₂RingHom f t) (by
    change rel u v ≤ RingHom.ker _
    rw [rel,Ideal.span_singleton_le_iff_mem]
    rw [RingHom.mem_ker,relation,map_sub,map_mul]
    simp [eq])

theorem toChart_incl (f : A →+* B) (t : B) (eq : f u * t = f v) :
    (toChart f t eq).comp (incl u v) = f := by
  ext x
  simp [toChart,incl]

theorem chart_regular [IsDomain A] (hu : u ≠ 0) (h : ∀ b, u ∣ v*b → u ∣ b) :
    incl u v u ∈ (Chart u v)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (rel u v) p * Ideal.Quotient.mk (rel u v) (C u) = 0 at hx
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,rel,Ideal.mem_span_singleton] at hx
  obtain ⟨q,hq⟩ := hx
  have dv : C u ∣ C v * q := by
    refine ⟨X*q-p,?_⟩
    unfold relation at hq
    linear_combination hq
  have dq : C u ∣ q := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro n
    apply h
    rw [← coeff_C_mul]
    exact (C_dvd_iff_dvd_coeff _ _).mp dv n
  obtain ⟨r,rfl⟩ := dq
  rw [Ideal.Quotient.eq_zero_iff_mem,rel,Ideal.mem_span_singleton]
  refine ⟨r,mul_right_cancel₀ (C_ne_zero.mpr hu) ?_⟩
  rw [hq]
  ring
end Successor63
namespace Successor63
open Polynomial IsLocalRing
set_option maxHeartbeats 1600000
variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FormallySmooth ℚ A] {u v : A}

theorem chart_lift (d : Direction u v) {B : Type} [CommRing B] [Algebra ℚ B]
    (I : Ideal B) (sq : I^2 = ⊥) (k : Chart u v →ₐ[ℚ] B ⧸ I) :
    ∃ r : Chart u v →ₐ[ℚ] B, (Ideal.Quotient.mkₐ ℚ I).comp r = k := by
  let e := (k.toRingHom.comp (incl u v)).toRatAlgHom
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_lift I ⟨2,sq⟩ e
  let q := Ideal.Quotient.mk (rel u v)
  let l := Ideal.Quotient.mk I
  have eq (x : A) : l (f x) = k (incl u v x) := DFunLike.congr_fun hf x
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (k (q X))
  have he : f u * t - f v ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change l _ = 0
    rw [map_sub,map_mul,eq,eq,show l t = k (q X) from ht,← map_mul,rel_zero,sub_self]
  obtain ⟨g,hg,hgf⟩ := correct d f.toRingHom t I sq he
  let r := toChart g t hg
  have comm : l.comp (r.comp q) = k.toRingHom.comp q := by
    apply Polynomial.ringHom_ext
    · intro x
      change l ((r.comp (incl u v)) x) = k (incl u v x)
      rw [show r.comp (incl u v) = _ from toChart_incl g t hg,← eq]
      exact Ideal.Quotient.eq.mpr (hgf x)
    · have hv : r (q X) = t := by simp [r,q,toChart]
      exact (congrArg l hv).trans ht
  refine ⟨r.toRatAlgHom,?_⟩
  apply AlgHom.ext
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact DFunLike.congr_fun comm p

theorem chart_smooth (d : Direction u v) : Algebra.FormallySmooth ℚ (Chart u v) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I sq k
  exact chart_lift d I sq k

end Successor63
end

/-! ## R27Directions63 -/
noncomputable section
namespace Successor63
open IsLocalRing
set_option maxHeartbeats 1400000
variable {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℚ A]

/-- Infinitesimal readings over the residue field lift because the old stalk is smooth. -/
abbrev D1 (A : Type) [CommRing A] [IsLocalRing A] := TrivSqZeroExt A (ResidueField A)

local instance rightK : Module Aᵐᵒᵖ (ResidueField A) :=
  Module.compHom _ (show Aᵐᵒᵖ →+* A from {
    toFun := MulOpposite.unop
    map_one' := rfl
    map_zero' := rfl
    map_add' := by intros; rfl
    map_mul' := by intro x y; exact mul_comm _ _ })

local instance centralK : IsCentralScalar A (ResidueField A) := ⟨fun _ _ => rfl⟩

def reduceD : DualNumber A →+* D1 A where
  toFun x := ⟨x.fst,residue A x.snd⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' := by
    intro x y
    exact TrivSqZeroExt.ext rfl (map_add (residue A) x.snd y.snd)
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext
    · rfl
    change residue A (x.fst * y.snd + x.snd * y.fst) =
      residue A x.fst * residue A y.snd + residue A y.fst * residue A x.snd
    rw [map_add,map_mul,map_mul,mul_comm (residue A x.snd)]

theorem liftD [Algebra.FormallySmooth ℚ A] (h : A →+* D1 A) (e : ∀ x, (h x).fst = x) :
    ∃ D : A → A, (∀ x y, D (x+y) = D x + D y) ∧
      (∀ x y, D (x*y) = x*D y + y*D x) ∧ ∀ x, residue A (D x) = (h x).snd := by
  have sur : Function.Surjective (reduceD (A := A)) := by
    intro z
    obtain ⟨y,hy⟩ := residue_surjective z.snd
    exact ⟨⟨z.fst,y⟩,TrivSqZeroExt.ext rfl hy⟩
  have nil : IsNilpotent (RingHom.ker (reduceD (A := A))) := by
    refine ⟨2,?_⟩
    change RingHom.ker (reduceD (A := A)) ^ (2 : ℕ) = ⊥
    refine (sq (RingHom.ker (reduceD (A := A)))).trans (bot_unique (Ideal.mul_le.mpr ?_))
    intro x hx y hy
    have ex : x.fst = 0 := congrArg TrivSqZeroExt.fst (RingHom.mem_ker.mp hx)
    have ey : y.fst = 0 := congrArg TrivSqZeroExt.fst (RingHom.mem_ker.mp hy)
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · change x.fst * y.fst = 0; rw [ex,zero_mul]
    · change x.fst * y.snd + x.snd * y.fst = 0; rw [ex,ey,mul_zero,zero_mul,zero_add]
  let r := (Algebra.FormallySmooth.liftOfSurjective h.toRatAlgHom (reduceD (A := A)).toRatAlgHom sur nil).toRingHom
  have eq (x : A) : reduceD (r x) = h x := DFunLike.congr_fun
    (Algebra.FormallySmooth.comp_liftOfSurjective h.toRatAlgHom (reduceD (A := A)).toRatAlgHom sur nil) x
  have fst (x : A) : (r x).fst = x :=
    (congrArg TrivSqZeroExt.fst (eq x)).trans (e x)
  refine ⟨fun x => (r x).snd,fun x y => ?_,fun x y => ?_,fun x => congrArg TrivSqZeroExt.snd (eq x)⟩
  · dsimp only; rw [map_add]; rfl
  · dsimp only; rw [map_mul]
    change (r x).fst * (r y).snd + (r x).snd * (r y).fst = _
    rw [fst,fst,mul_comm (r x).snd]

omit [Algebra ℚ A] in
theorem invertD {u v : A} (P Q : A → A)
    (pa : ∀ x y, P (x+y) = P x + P y) (pm : ∀ x y, P (x*y) = x*P y + y*P x)
    (qa : ∀ x y, Q (x+y) = Q x + Q y) (qm : ∀ x y, Q (x*y) = x*Q y + y*Q x)
    (pu : residue A (P u) = 1) (pv : residue A (P v) = 0)
    (qu : residue A (Q u) = 0) (qv : residue A (Q v) = 1) : Nonempty (Direction u v) := by
  have unit : IsUnit (P u * Q v - Q u * P v) := by
    by_contra h
    have eq := (residue_eq_zero_iff _).mpr h
    simp [pu,pv,qu,qv] at eq
  obtain ⟨r,hr⟩ := isUnit_iff_dvd_one.mp unit
  refine ⟨⟨fun x => (P u * Q x - Q u * P x) * r,?_,?_,?_,hr.symm⟩⟩
  · intro x y; rw [pa,qa]; ring
  · intro x y; rw [pm,qm]; ring
  · ring
end Successor63
namespace Successor63
attribute [local instance] rightK centralK
open Blowup60 Origin62 Origin62.Residue IsLocalRing MvPolynomial
open AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 1400000
variable {f : BinaryPolynomial} {x : State f} (a : Centre x)

abbrev Jets (z : Fin 2 → O a.pt) :=
  ∀ (D : ℕ) (h : 0 < D),
    Function.Surjective (evaluate a z D h) ∧ RingHom.ker (evaluate a z D h) = Residue.vars a.K (Fin 2) ^ D

theorem diff (z : Fin 2 → O a.pt) (hz : Jets a z) (gen : M a = Ideal.span (Set.range z)) (i : Fin 2) :
    ∃ h : O a.pt →+* D1 (O a.pt), (∀ x, (h x).fst = x) ∧
      ∀ j, (h (z j)).snd = if j = i then 1 else 0 := by
  let k := ResidueField (O a.pt)
  let w : Fin 2 → DualNumber k := fun j => ⟨0,if j = i then 1 else 0⟩
  let e := evaluate a z 2 (by decide)
  let r : Bi a.K →+* DualNumber k := eval₂Hom
    ((TrivSqZeroExt.inlHom k k).comp a.residue.toRingHom) w
  have h := hz 2 (by decide)
  let p : (O a.pt ⧸ M a ^ 2) ≃+* (Bi a.K ⧸ RingHom.ker e) :=
    (RingHom.quotientKerEquivOfSurjective h.1).symm
  have nil : RingHom.ker e ≤ RingHom.ker r := by
    rw [h.2,sq,Residue.vars,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,_,⟨l,rfl⟩,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,map_mul]
    rw [show r (X j) = w j from eval₂Hom_X' ..,show r (X l) = w l from eval₂Hom_X' ..]
    exact TrivSqZeroExt.inr_mul_inr k (if j = i then 1 else (0:k)) (if l = i then 1 else 0)
  let l := (Ideal.Quotient.lift _ r nil).comp p.toRingHom
  have eq (b : Bi a.K) : l (e b) = r b := by
    have q : p (e b) = Ideal.Quotient.mk _ b :=
      (congrArg p (RingHom.quotientKerEquivOfSurjective_apply_mk h.1 b).symm).trans (p.apply_symm_apply _)
    exact (congrArg (Ideal.Quotient.lift _ r nil) q).trans (Ideal.Quotient.lift_mk ..)
  let q := Ideal.Quotient.mk (M a ^ 2)
  let t := l.comp q
  have tv (j : Fin 2) : t (z j) = w j := by
    have ex : e (X j) = q (z j) := eval₂Hom_X' ..
    rw [show t (z j) = _ from RingHom.comp_apply l q _,← ex,eq]
    exact eval₂Hom_X' ..
  have fst (b : O a.pt) : (t b).fst = residue (O a.pt) b := by
    let u := reduction a (Ideal.pow_le_self (by decide : 2 ≠ 0))
    have er : (TrivSqZeroExt.fstHom k k k).toRingHom.comp r = u.comp e := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (r (C c)).fst = u (e (C c))
        erw [show r (C c) = _ from eval₂Hom_C ..,show e (C c) = _ from eval₂Hom_C ..]
        exact (DFunLike.congr_fun (coeffSpec a 2 (by decide)) c).symm
      intro j
      change (r (X j)).fst = u (e (X j))
      erw [show r (X j) = w j from eval₂Hom_X' ..,show e (X j) = q (z j) from eval₂Hom_X' ..]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (show z j ∈ M a from by
        rw [gen]; exact Ideal.subset_span ⟨j,rfl⟩)).symm
    obtain ⟨b',hb'⟩ := h.1 (q b)
    change (l (q b)).fst = u (q b)
    rw [← hb',eq]
    exact DFunLike.congr_fun er b'
  let out : O a.pt →+* D1 (O a.pt) := {
    toFun := fun b => ⟨b,(t b).snd⟩
    map_one' := by ext <;> simp
    map_zero' := by ext <;> simp
    map_add' := by
      intro b c
      apply TrivSqZeroExt.ext
      · rfl
      change (t (b+c)).snd = (t b).snd + (t c).snd
      rw [map_add]; rfl
    map_mul' := by
      intro b c
      apply TrivSqZeroExt.ext
      · rfl
      change (t (b*c)).snd = residue _ b * (t c).snd + residue _ c * (t b).snd
      rw [map_mul,← fst,← fst]; exact congrArg (_ + ·) (mul_comm _ _) }
  refine ⟨out,fun _ => rfl,fun j => ?_⟩
  exact congrArg TrivSqZeroExt.snd (tv j)
end Successor63
end

/-! ## R27Regular63 -/
noncomputable section
namespace Successor63
open IsLocalRing
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
set_option maxHeartbeats 1000000

theorem reg_generator {v : A} (gen : maximalIdeal A = Ideal.span {v})
    (ne : ∀ n : ℕ, v^n ≠ 0) (x : A) (h : v*x = 0) : x = 0 := by
  classical
  by_contra hx
  have ex : ∃ n : ℕ, x ∉ maximalIdeal A ^ (n+1) := by
    by_contra! hn
    apply hx
    rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
      (maximalIdeal.isMaximal A).ne_top,Submodule.mem_iInf]
    rintro (_|n)
    · simp
    exact hn n
  let n := Nat.find ex
  have m : x ∈ maximalIdeal A ^ n := by
    cases e : n with
    | zero => simp
    | succ k => exact not_not.mp (Nat.find_min ex (show k < n by omega))
  rw [gen,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at m
  obtain ⟨b,hb⟩ := m
  have ub : IsUnit b := by
    by_contra bad
    have t : v^n ∈ maximalIdeal A ^ n := by
      rw [gen,Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _)
    apply Nat.find_spec ex
    change x ∈ maximalIdeal A ^ (n+1)
    rw [hb,pow_succ]
    exact Ideal.mul_mem_mul t bad
  apply ne (n+1)
  apply ub.mul_left_eq_zero.mp
  rw [pow_succ',mul_assoc,← hb,h]

theorem not_power (dim : ringKrullDim A = 2) {u v : A}
    (gen : maximalIdeal A = Ideal.span {u,v}) (n : ℕ) : ¬ u ∣ v^n := by
  intro h
  have m : maximalIdeal A ∈ (Ideal.span {u}).minimalPrimes := by
    refine ⟨⟨inferInstance,?_⟩,?_⟩
    · rw [gen]
      exact Ideal.span_mono (by simp)
    rintro J ⟨pr,le⟩ _
    rw [gen,Ideal.span_insert, sup_le_iff,Ideal.span_singleton_le_iff_mem J (x := v)]
    exact ⟨le,pr.mem_of_pow_mem n (le (Ideal.mem_span_singleton.mpr h))⟩
  have e := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ m
  have eq : (maximalIdeal A).height = 2 := by
    rw [← maximalIdeal_height_eq_ringKrullDim] at dim
    exact WithBot.coe_eq_coe.mp dim
  rw [eq] at e
  norm_num at e

theorem regular_pair (dim : ringKrullDim A = 2) {u v : A}
    (gen : maximalIdeal A = Ideal.span {u,v}) : u ≠ 0 ∧ ∀ b, u ∣ v*b → u ∣ b := by
  have ne := not_power dim gen
  have nu : u ≠ 0 := fun h => not_power dim (gen.trans Ideal.span_pair_comm) 1 (by simp [h])
  let I := Ideal.span {u}
  have proper : I ≠ ⊤ := (lt_of_le_of_lt (show I ≤ maximalIdeal A by
    rw [gen]; exact Ideal.span_mono (by simp)) (maximalIdeal.isMaximal A).lt_top).ne
  let B := A ⧸ I
  let q := Ideal.Quotient.mk I
  have nt : Nontrivial B := (Ideal.Quotient.nontrivial_iff).mpr proper
  have loc := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have lh : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have mg : maximalIdeal B = Ideal.span {q v} := by
    rw [← Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective (maximalIdeal B),
      maximalIdeal_comap q,gen,Ideal.span_insert,Ideal.map_sup,
      show Ideal.map q (Ideal.span {u}) = ⊥ from Ideal.map_quotient_self I,bot_sup_eq,Ideal.map_span,Set.image_singleton]
  have nz (n : ℕ) : (q v)^n ≠ 0 := by
    rw [← map_pow]
    exact fun h => ne n (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  refine ⟨nu,fun b h => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  apply reg_generator mg nz
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
end Successor63
end

/-! ## R27Stalk63 -/
noncomputable section
namespace Successor63
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open Origin62 Origin62.Cartier Blowup60 IsLocalRing
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
variable {X Y : Scheme.{0}}

theorem source_at (I : X.IdealSheafData) (x : X) :
    source (I.comap (X.fromSpecStalk x)) = idealAt I x := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  let j := U.ι
  let k := U.fromSpecStalkOfMem x hx
  have au : IsAffine U.toScheme := hU
  let V := Global.image j ⟨⊤,isAffineOpen_top _⟩
  have hv : x ∈ V.val := ⟨⟨x,hx⟩,trivial,rfl⟩
  let e := (j.appIso ⊤).commRingCatIsoToRingEquiv
  have im : topIdeal (I.comap j) = (I.ideal V).map e := by
    have eq : topIdeal (I.comap j) = Ideal.comap e.symm (I.ideal V) :=
      I.ideal_comap_of_isOpenImmersion j ⟨⊤,isAffineOpen_top _⟩
    erw [Ideal.comap_symm] at eq
    exact eq
  have ej : k ≫ j = X.fromSpecStalk x := U.fromSpecStalkOfMem_ι x hx
  have h : ⊤ ≤ j ⁻¹ᵁ V.val := fun z _ => ⟨z,trivial,rfl⟩
  have aj : (j.appIso ⊤).hom = j.appLE V.val ⊤ h := by
    rw [Scheme.Hom.appIso_hom,Scheme.Hom.appLE]
    rfl
  have ak : k.appTop = k.appLE ⊤ ⊤ (by simp) := by
    rfl
  have germEq : (j.appIso ⊤).hom ≫ k.appTop ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom =
      X.presheaf.germ V.val x hv := by
    erw [aj,ak,← Category.assoc,Scheme.Hom.appLE_comp_appLE]
    have gen (a : Spec (X.presheaf.stalk x) ⟶ X) (ha : a = X.fromSpecStalk x) (l : ⊤ ≤ a ⁻¹ᵁ V.val) :
        a.appLE V.val ⊤ l ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom =
          X.presheaf.germ V.val x hv := by
      subst a
      erw [Scheme.Hom.appLE,Scheme.fromSpecStalk_app hv]
      simp only [Category.assoc,← Functor.map_comp,← op_comp]
      simp
    exact gen _ ej _
  erw [source,← ej,Scheme.IdealSheafData.comap_comp,comapTop,im,Ideal.map_map,Ideal.map_map,
    idealAt_affine _ _ V hv]
  exact congrArg (fun l => (I.ideal V).map l) (congrArg CommRingCat.Hom.hom germEq)

theorem pull_eq (I : X.IdealSheafData) (g : Y ⟶ X) (y : Y) :
    idealAt (I.comap g) y = Ideal.map (g.stalkMap y).hom (idealAt I (g y)) := by
  erw [← source_at,← Scheme.IdealSheafData.comap_comp,← Scheme.SpecMap_stalkMap_fromSpecStalk,
    Scheme.IdealSheafData.comap_comp,← source_at I (g y)]
  exact pullSpec _ _

theorem cartier_of_source {A : Type} [CommRing A] (I : (sp A).IdealSheafData)
    (d : A) (reg : d ∈ A⁰) (eq : source I = Ideal.span {d}) : IsEffectiveCartier I := by
  intro z
  let t := (ringIso A).symm
  refine ⟨⟨⊤,isAffineOpen_top _⟩,trivial,t d,regularMap t reg,?_⟩
  change topIdeal I = _
  rw [← Set.image_singleton,← Ideal.map_span t,← eq,source]
  exact (Ideal.map_of_equiv (ringIso A)).symm

theorem retract {I : X.IdealSheafData} {g : Y ⟶ X} (c : Blows I g) (y : Y)
    {C : Type} [CommRing C] [IsLocalRing C] (i : O (g y) →+* C) (r : C →+* O y)
    [IsLocalHom r] (eq : r.comp i = (g.stalkMap y).hom)
    (ci : ∃ d ∈ C⁰, (idealAt I (g y)).map i = Ideal.span {d}) :
    ∃ l : O y →+* C, r.comp l = RingHom.id _ ∧ l.comp (g.stalkMap y).hom = i := by
  let f := spMap i ≫ X.fromSpecStalk (g y)
  have cf : IsEffectiveCartier (I.comap f) := by
    obtain ⟨d,hd,he⟩ := ci
    apply cartier_of_source _ d hd
    erw [show f = _ from rfl,Scheme.IdealSheafData.comap_comp,pullSpec,source_at,he]
  obtain ⟨k,hk,_⟩ := c.universal f (.inr cf)
  have cr : IsEffectiveCartier (I.comap (Y.fromSpecStalk y ≫ g)) := by
    obtain ⟨e,re,ge⟩ := Division.generator _ c.cartier y
    apply cartier_of_source _ e re
    erw [Scheme.IdealSheafData.comap_comp,source_at,ge]
  have same : spMap r ≫ k = Y.fromSpecStalk y := by
    apply (c.universal _ (.inr cr)).unique _ rfl
    rw [Category.assoc,hk]
    have h : spMap r ≫ spMap i = Spec.map (g.stalkMap y) := by
      rw [spMap,spMap,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext eq)
    erw [show f = _ from rfl,← Category.assoc,h,Scheme.SpecMap_stalkMap_fromSpecStalk]
  have pt : k (closedPoint C) = y := by
    have p : spMap r (closedPoint (O y)) = closedPoint C := comap_closedPoint r
    erw [← p,← Scheme.Hom.comp_apply,same,Scheme.fromSpecStalk_closedPoint]
  have ex : ∃ l : O y →+* C, spMap l ≫ Y.fromSpecStalk y = k := by
    rw [← pt]
    exact ⟨(Scheme.stalkClosedPointTo k).hom,Scheme.Spec_stalkClosedPointTo_fromSpecStalk k⟩
  obtain ⟨l,hl⟩ := ex
  have triangle : spMap l ≫ Spec.map (g.stalkMap y) = spMap i := by
    apply (cancel_mono (X.fromSpecStalk (g y))).mp
    have he : Spec.map (g.stalkMap y) ≫ X.fromSpecStalk (g y) = Y.fromSpecStalk y ≫ g :=
      Scheme.SpecMap_stalkMap_fromSpecStalk g
    rw [Category.assoc,he,← Category.assoc,hl]
    exact hk
  rw [spMap,spMap,← Spec.map_comp] at triangle
  refine ⟨l,?_,congrArg CommRingCat.Hom.hom (Spec.map_injective triangle)⟩
  have he : spMap r ≫ spMap l = 𝟙 (sp (O y)) := by
    apply (cancel_mono (Y.fromSpecStalk y)).mp
    rw [Category.assoc,hl,same,Category.id_comp]
  rw [spMap,spMap,← Spec.map_comp,← Spec.map_id] at he
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
end Successor63
end

/-! ## R27Smooth63 -/
noncomputable section
namespace Successor63
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open Origin62 Origin62.Cartier Blowup60 IsLocalRing
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
variable {A B : Type} [CommRing A] [CommRing B]

theorem retract_smooth [Algebra ℚ A] [Algebra.FormallySmooth ℚ A]
    (r : A →+* B) (i : B →+* A) (h : r.comp i = RingHom.id B) :
    ∃ f : ℚ →+* B, f.FormallySmooth := by
  let t := r.comp (algebraMap ℚ A)
  let _ := t.toAlgebra
  refine ⟨t,RingHom.formallySmooth_algebraMap.mpr ?_⟩
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro C _ _ J sq p
  obtain ⟨s,hs⟩ := Algebra.FormallySmooth.exists_lift J ⟨2,sq⟩ (p.comp r.toRatAlgHom)
  refine ⟨s.comp i.toRatAlgHom,?_⟩
  apply AlgHom.ext
  intro b
  exact (DFunLike.congr_fun hs (i b)).trans (congrArg p (DFunLike.congr_fun h b))

theorem choose_chart [IsLocalRing B] (u v : A) (f : A →+* B) {e : B} (reg : e ∈ B⁰)
    (gen : Ideal.span {f u,f v} = Ideal.span {e}) : f u ∣ f v ∨ f v ∣ f u := by
  have mem : e ∈ Ideal.span {f u,f v} := gen.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨r,s,h⟩ := Ideal.mem_span_pair.mp mem
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (show f u ∈ Ideal.span {e} by
    rw [← gen]; exact Ideal.subset_span (by simp))
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show f v ∈ Ideal.span {e} by
    rw [← gen]; exact Ideal.subset_span (by simp))
  have eq : r*a+s*b = 1 := by
    apply (mul_cancel_left_mem_nonZeroDivisors reg).mp
    rw [ha,hb] at h
    linear_combination h
  have unit := isUnit_or_isUnit_of_isUnit_add (eq.symm ▸ isUnit_one : IsUnit (r*a+s*b))
  rw [ha,hb]
  exact unit.imp (fun t => mul_dvd_mul_left _ (isUnit_of_mul_isUnit_right t).dvd)
    (fun t => mul_dvd_mul_left _ (isUnit_of_mul_isUnit_right t).dvd)

def Parameters (A : Type) [CommRing A] [IsLocalRing A] : Prop :=
  ∃ u v : A, maximalIdeal A = Ideal.span {u,v} ∧
    Nonempty (Direction u v) ∧ Nonempty (Direction v u)

theorem parameters {f : BinaryPolynomial} {x : State f} (a : Centre x) : Parameters (O a.pt) := by
  obtain ⟨z,_,gen,_,jets⟩ := Point.system a
  have h : Jets a z := fun n hn => (jets n hn).1
  obtain ⟨s,hs⟩ := Residue.smooth a
  let _ := s.toAlgebra
  let _ := hs.toAlgebra
  obtain ⟨p,ep,dp⟩ := diff a z h gen 0
  obtain ⟨q,eq,dq⟩ := diff a z h gen 1
  obtain ⟨P,pa,pm,pd⟩ := liftD p ep
  obtain ⟨Q,qa,qm,qd⟩ := liftD q eq
  have p0 : residue _ (P (z 0)) = 1 := by rw [pd,dp]; rfl
  have p1 : residue _ (P (z 1)) = 0 := by rw [pd,dp]; rfl
  have q0 : residue _ (Q (z 0)) = 0 := by rw [qd,dq]; rfl
  have q1 : residue _ (Q (z 1)) = 1 := by rw [qd,dq]; rfl
  refine ⟨z 0,z 1,gen.trans ?_,invertD P Q pa pm qa qm p0 p1 q0 q1,
    invertD Q P qa qm pa pm q1 q0 p1 p0⟩
  congr 1
  ext r
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (rfl|hr)
  · exact ⟨0,rfl⟩
  exact ⟨1,hr.symm⟩

theorem local_chart [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra ℚ A] [Algebra.FormallySmooth ℚ A] [IsLocalRing B]
    (dim : ringKrullDim A = 2) (f : A →+* B) {u v : A}
    (gen : maximalIdeal A = Ideal.span {u,v}) (d : Direction u v) (div : f u ∣ f v) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (i : A →+* C) (r : C →+* B),
      IsLocalHom r ∧ r.comp i = f ∧ (∃ e ∈ C⁰, Ideal.map i (maximalIdeal A) = Ideal.span {e}) ∧
      ∃ l : ℚ →+* C, l.FormallySmooth := by
  obtain ⟨t,ht⟩ := div
  let k := toChart f t ht.symm
  let p := (maximalIdeal B).comap k
  have prime : p.IsPrime := Ideal.comap_isPrime _ _
  let C := Localization.AtPrime p
  let l := algebraMap (Chart u v) C
  let i := l.comp (incl u v)
  have hu (z : p.primeCompl) : IsUnit (k z.val) := by
    by_contra h
    exact z.property h
  let r : C →+* B := IsLocalization.lift hu
  have eq (x : Chart u v) : r (l x) = k x := IsLocalization.lift_eq hu x
  have h : r.comp l = k := RingHom.ext eq
  have loc : IsLocalHom r := by
    apply ((local_hom_TFAE r).out 1 3).mpr
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p C,Ideal.map_map]
    change Ideal.map (r.comp l) p ≤ _
    rw [h,Ideal.map_le_iff_le_comap]
  refine ⟨C,inferInstance,inferInstance,i,r,loc,?_,?_,?_⟩
  · rw [show i = _ from rfl,← RingHom.comp_assoc,h]
    exact toChart_incl f t ht.symm
  · obtain ⟨nu,reg⟩ := regular_pair dim gen
    refine ⟨i u,IsLocalization.nonZeroDivisors_le_comap p.primeCompl C (chart_regular nu reg),?_⟩
    have ev : i v = i u * l (Ideal.Quotient.mk (rel u v) Polynomial.X) := by
      change l (incl u v v) = l (incl u v u) * l _
      rw [← map_mul,rel_zero]
    rw [gen,Ideal.span_insert,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,
      Set.image_singleton,sup_eq_left,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨_,ev⟩
  · have sm := chart_smooth d
    have sl : Algebra.FormallySmooth (Chart u v) C := Algebra.FormallySmooth.of_isLocalization p.primeCompl
    exact ⟨algebraMap ℚ C,RingHom.formallySmooth_algebraMap.mpr (Algebra.FormallySmooth.comp ℚ (Chart u v) C)⟩

variable {X Y : Scheme.{0}} {I : X.IdealSheafData} {g : Y ⟶ X}
theorem smooth_stalk (c : Blows I g) (y : Y)
    (smooth : ∃ t : ℚ →+* O (g y), t.FormallySmooth)
    (hyp : idealAt I (g y) = ⊤ ∨ (idealAt I (g y) = maximalIdeal (O (g y)) ∧
       ringKrullDim (O (g y)) = 2 ∧ Parameters (O (g y))))
    [IsDomain (O (g y))] [IsNoetherianRing (O (g y))] :
    ∃ t : ℚ →+* O y, t.FormallySmooth := by
  obtain ⟨t,ht⟩ := smooth
  let _ := t.toAlgebra
  let _ := ht.toAlgebra
  let f := (g.stalkMap y).hom
  rcases hyp with out|⟨cen,dim,u,v,gen,⟨d⟩,⟨w⟩⟩
  · obtain ⟨i,hi,_⟩ := retract c y (RingHom.id _) f (RingHom.comp_id _) (by
      refine ⟨1,one_mem _,?_⟩
      rw [out,Ideal.map_top,Ideal.span_singleton_one])
    exact retract_smooth f i hi
  obtain ⟨e,re,he⟩ := Division.generator _ c.cartier y
  rw [pull_eq,cen,gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at he
  have go {b a : O (g y)} (ge : maximalIdeal (O (g y)) = Ideal.span {b,a})
      (D : Direction b a) (div : f b ∣ f a) : ∃ t : ℚ →+* O y, t.FormallySmooth := by
    obtain ⟨C,ring,loc,i,r,lh,eq,fr,s,hs⟩ := local_chart dim f ge D div
    let _ := s.toAlgebra
    let _ := hs.toAlgebra
    obtain ⟨j,hj,_⟩ := retract c y i r eq (by rw [cen]; exact fr)
    exact retract_smooth r j hj
  exact (choose_chart u v f re he).elim (go gen d) (go (gen.trans Ideal.span_pair_comm) w)
end Successor63

namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Origin62 Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1600000
variable {f : BinaryPolynomial} {x : State f} (a : Centre x)
variable {X : Scheme.{0}} (g : X ⟶ x.G.X)

theorem centre_or_away (y : x.G.X) :
    idealAt (vanishing {a.pt}) y = ⊤ ∨
    (idealAt (vanishing {a.pt}) y = IsLocalRing.maximalIdeal (O y) ∧
      ringKrullDim (O y) = 2 ∧ Parameters (O y)) := by
  by_cases h : y = a.pt
  · subst y
    exact .inr ⟨Division.atClosed _ (x.closed _ a.mem),Point.dimension a,parameters a⟩
  left
  apply offSupport
  change y ∉ ((vanishing {a.pt}).support : Set x.G.X)
  rw [Successor.centreSupport a]
  exact h

theorem composite [IsProper g] (c : Blows (vanishing {a.pt}) g) : Smooth (g ≫ x.G.π) := by
  let _ := x.G.smooth
  let _ := x.G.integral
  let _ := x.G.proper
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply top_unique
  intro y _
  apply Scheme.Hom.mem_smoothLocus.mpr
  let t := g ≫ x.G.π
  let e := R27Smooth62.baseIso ℚ (t y)
  have old : (x.G.π.stalkMap (g y)).hom.FormallySmooth := by
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr x.G.smooth]
    trivial
  have hs : e.hom.hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso e.hom)
  obtain ⟨u,hu⟩ := smooth_stalk c y ⟨_,hs.comp old⟩ (centre_or_away a (g y))
  have back : e.inv.hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
  have eq : u.comp e.inv.hom = (t.stalkMap y).hom := by
    rw [RingHom.ext_rat u (e.hom ≫ t.stalkMap y).hom]
    exact congrArg CommRingCat.Hom.hom (e.inv_hom_id_assoc (t.stalkMap y))
  rw [← eq]
  exact back.comp hu
end Successor63
end

/-! ## R27Colon63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Origin62 Blowup60
open scoped nonZeroDivisors
set_option maxHeartbeats 1500000
variable {A B : Type} [CommRing A] [CommRing B]
abbrev quotient (I E : Ideal A) := Submodule.colon I (E : Set A)

theorem mem_quotient {I E : Ideal A} {r : A} :
    r ∈ quotient I E ↔ Ideal.span {r} * E ≤ I :=
  Submodule.mem_colon.trans Ideal.span_singleton_mul_le_iff.symm

theorem clear [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (I : Ideal A) (a : A) (E : Ideal A) (fg : E.FG)
    (h : algebraMap A B a ∈ quotient (I.map (algebraMap A B)) (E.map (algebraMap A B))) :
    ∃ m ∈ M, m*a ∈ quotient I E := by
  induction E,fg using Submodule.fg_induction with
  | singleton x =>
    have hx : algebraMap A B (a*x) ∈ I.map (algebraMap A B) := by
      rw [map_mul]
      exact Submodule.mem_colon.mp h _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton x)))
    obtain ⟨m,hm,ha⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B I _).mp hx
    refine ⟨m,hm,mem_quotient.mpr ?_⟩
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem,mul_assoc]
    exact ha
  | sup J K _ _ hj hk =>
    rw [mem_quotient,Ideal.map_sup,Ideal.mul_sup,sup_le_iff] at h
    obtain ⟨m,hm,em⟩ := hj (mem_quotient.mpr h.1)
    obtain ⟨n,hn,en⟩ := hk (mem_quotient.mpr h.2)
    refine ⟨m*n,M.mul_mem hm hn,mem_quotient.mpr ?_⟩
    rw [Ideal.mul_sup,sup_le_iff,← mem_quotient,← mem_quotient]
    exact ⟨by rw [mul_comm m n,mul_assoc]; exact Ideal.mul_mem_left _ n em,
      by rw [mul_assoc]; exact Ideal.mul_mem_left _ m en⟩

theorem localize [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (I E : Ideal A) (fg : E.FG) :
    (quotient I E).map (algebraMap A B) =
      quotient (I.map (algebraMap A B)) (E.map (algebraMap A B)) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    have h := Ideal.map_mono (f := algebraMap A B) (mem_quotient.mp hr)
    rw [Ideal.map_mul,Ideal.map_span,Set.image_singleton] at h
    exact mem_quotient.mpr h
  intro r hr
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj M r
  have h : algebraMap A B a ∈ quotient (I.map (algebraMap A B)) (E.map (algebraMap A B)) :=
    hs ▸ Ideal.mul_mem_right _ _ hr
  obtain ⟨m,hm,hma⟩ := clear M I a E fg h
  apply (IsLocalization.mem_map_algebraMap_iff M B).mpr
  refine ⟨⟨⟨m*a,hma⟩,s*⟨m,hm⟩⟩,?_⟩
  change r * algebraMap A B (s.val*m) = algebraMap A B (m*a)
  rw [map_mul,← mul_assoc,hs,mul_comm,map_mul]

theorem quotient_cancel (e : A) (reg : e ∈ A⁰) (J : Ideal A) :
    quotient (Ideal.span {e} * J) (Ideal.span {e}) = J := by
  ext r
  rw [mem_quotient,mul_comm (Ideal.span {r}),Ideal.span_singleton_mul_le_span_singleton_mul]
  constructor
  · intro h
    obtain ⟨t,ht,eq⟩ := h r (Ideal.subset_span (Set.mem_singleton _))
    exact ((mul_cancel_left_mem_nonZeroDivisors reg).mp eq).symm ▸ ht
  intro h z hz
  exact ⟨z,(Ideal.span_singleton_le_iff_mem J).mpr h hz,rfl⟩

variable {X : Scheme.{0}} [IsLocallyNoetherian X]

def strip (I E : X.IdealSheafData) : X.IdealSheafData where
  ideal U := quotient (I.ideal U) (E.ideal U)
  map_ideal_basicOpen U f := by
    rw [← I.map_ideal_basicOpen U f,← E.map_ideal_basicOpen U f]
    have hu : IsAffineOpen U.val := U.property
    have loc := hu.isLocalization_basicOpen f
    have noeth := IsLocallyNoetherian.component_noetherian U
    exact localize (B := Γ(X,X.basicOpen f)) (Submonoid.powers f) _ _ (IsNoetherian.noetherian _)

theorem strip_stalk (I E : X.IdealSheafData) (x : X) :
    idealAt (strip I E) x = quotient (idealAt I x) (idealAt E x) := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U,hU⟩
  rw [idealAt_affine _ _ V hx,idealAt_affine I _ V hx,idealAt_affine E _ V hx]
  let _ := (X.presheaf.germ U x hx).hom.toAlgebra
  have loc := hU.isLocalization_stalk ⟨x,hx⟩
  have noeth := IsLocallyNoetherian.component_noetherian V
  exact localize (B := O x) (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl _ _ (IsNoetherian.noetherian _)
end Successor63
end

/-! ## R27Descent63 -/
/-! Regular multiples in the pointwise product of the local rings. -/
noncomputable section
namespace Descent63
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
variable {S X : Scheme.{0}}
open TopologicalSpace.Opens

abbrev res {U V : X.Opens} (e : U ≤ V) := (X.presheaf.map (homOfLE e).op).hom
abbrev val (U : X.Opens) (x : X) (h : x ∈ U) := (X.presheaf.germ U x h).hom

theorem val_res {U V : X.Opens} (e : U ≤ V) (x : X) (h : x ∈ U) (a : Γ(X,V)) :
    val U x h (res e a) = val V x (e h) a :=
  X.presheaf.germ_res_apply (homOfLE e) x h a

theorem ext {U : X.Opens} {s t : Γ(X,U)}
    (h : ∀ x (hx : x ∈ U), val U x hx s = val U x hx t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext (F := X.presheaf) X.sheaf.property (U := Opposite.op U)
  intro x hx
  obtain ⟨V,hV,i,j,e⟩ := X.presheaf.germ_eq x hx hx s t (h x hx)
  exact ⟨V,i.le,hV,by rwa [Subsingleton.elim j i] at e⟩

/-- A family of prescribed germs is a section as soon as it is locally a section. -/
theorem assemble {U : X.Opens} (f : ∀ x : ↥U, O x.val)
    (localRep : ∀ x : ↥U, ∃ (V : X.Opens) (_ : x.val ∈ V) (e : V ≤ U) (a : Γ(X,V)),
      ∀ y (hy : y ∈ V), val V y hy a = f ⟨y,e hy⟩) :
    ∃ a : Γ(X,U), ∀ y (hy : y ∈ U), val U y hy a = f ⟨y,hy⟩ := by
  choose V hv le s hs using localRep
  have cover : iSup V = U := le_antisymm (iSup_le le) (fun x hx => mem_iSup.mpr ⟨⟨x,hx⟩,hv _⟩)
  have good : X.presheaf.IsCompatible V s := by
    intro i j
    change res (inf_le_left : V i ⊓ V j ≤ V i) (s i) = res inf_le_right (s j)
    apply ext
    intro x hx
    rw [val_res,val_res,hs,hs]
  have aux (W : X.Opens) (e : ∀ i, V i ≤ W) (eq : iSup V = W) :
      ∃ r : Γ(X,W), ∀ i, res (e i) r = s i := by
    subst W
    exact (X.sheaf.existsUnique_gluing V s good).exists
  obtain ⟨r,hr⟩ := aux U le cover
  refine ⟨r,fun y hy => ?_⟩
  let i : ↥U := ⟨y,hy⟩
  exact (val_res (le i) y (hv i) r).symm.trans
    ((congrArg (val (V i) y (hv i)) (hr i)).trans (hs i y (hv i)))

theorem divideSection {U : X.Opens} (e a : Γ(X,U))
    (reg : ∀ x (hx : x ∈ U), val U x hx e ∈ (O x)⁰)
    (div : ∀ x (hx : x ∈ U), val U x hx e ∣ val U x hx a) :
    ∃ b : Γ(X,U), e * b = a := by
  choose r hr using div
  have h (x : ↥U) : ∃ (V : X.Opens) (_ : x.val ∈ V) (l : V ≤ U) (b : Γ(X,V)),
      ∀ y (hy : y ∈ V), val V y hy b = r y (l hy) := by
    obtain ⟨W,hw,c,hc⟩ := X.presheaf.exists_germ_eq (x := x.val) (r x.val x.property)
    let T := U ⊓ W
    let l : T ≤ U := inf_le_left
    let k : T ≤ W := inf_le_right
    have ht : x.val ∈ T := ⟨x.property,hw⟩
    have eq : val T x.val ht (res l e * res k c) = val U x.val x.property a := by
      rw [map_mul,val_res,val_res,hr]
      exact congrArg (_ * ·) hc
    obtain ⟨V,hv,i,j,he⟩ := X.presheaf.germ_eq x.val ht x.property (res l e * res k c) a eq
    refine ⟨V,hv,j.le,res (i.le.trans k) c,fun y hy => ?_⟩
    have hy' : val T y (i.le hy) (res l e * res k c) = val U y (j.le hy) a :=
      X.presheaf.germ_ext V hy i j he
    rw [map_mul,val_res,val_res,hr] at hy'
    rw [val_res]
    exact (mul_cancel_left_mem_nonZeroDivisors (reg y _)).mp hy'
  obtain ⟨b,hb⟩ := assemble (U := U) (fun y => r y.val y.property) h
  refine ⟨b,ext fun y hy => ?_⟩
  rw [map_mul,hb]
  exact (hr y hy).symm

variable {L : S.Modules}
structure Frame (L : S.Modules) where
  U : S.Opens
  s : Γ(L,U)
  gen : ∀ (V : S.Opens) (i : V ≤ U) (a : Γ(L,V)),
    ∃ r : Γ(S,V), a = r • L.presheaf.map (homOfLE i).op s

theorem frames (hl : IsLine L) (x : S) : ∃ F : Frame L, x ∈ F.U := by
  obtain ⟨U,hx,⟨e⟩⟩ := hl x
  let obj (V : S.Opens) (h : V ≤ U) := Opposite.op (Over.mk (homOfLE h))
  let t := e.inv.val
  let s : Γ(L,U) := t.app (obj U le_rfl) (1 : Γ(S,U))
  refine ⟨⟨U,s,?_⟩,hx⟩
  intro V i a
  let j := (Over.homMk (homOfLE i) (by apply Subsingleton.elim) :
    (obj V i).unop ⟶ (obj U le_rfl).unop)
  have sur : Function.Surjective (t.app (obj V i)) := by
    let w := (SheafOfModules.forget _).mapIso e.symm
    intro z
    refine ⟨w.inv.app (obj V i) z,?_⟩
    have eq := congrArg (fun f => PresheafOfModules.Hom.app f (obj V i)) w.inv_hom_id
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z
  obtain ⟨r,rfl⟩ := sur a
  have nat : L.presheaf.map (homOfLE i).op s =
      t.app (obj V i) (1 : Γ(S,V)) := by
    have n := t.naturality j.op
    have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom n) (1 : Γ(S,U))
    change t.app (obj V i) (res i 1) = L.presheaf.map (homOfLE i).op s at eq
    rw [map_one] at eq
    exact eq.symm
  refine ⟨r,?_⟩
  rw [nat]
  let u : Γ(S,V) →ₗ[Γ(S,V)] Γ(L,V) := (t.app (obj V i)).hom
  change u r = (show Γ(S,V) from r) • u 1
  rw [← map_smul,smul_eq_mul,mul_one]

theorem Frame.unit (F : Frame L) (x : S) (h : x ∈ F.U) (b : stalk L x ≃ₗ[O x] O x) :
    IsUnit (b (germ L F.s x h)) := by
  obtain ⟨V,hv,a,ha⟩ := L.presheaf.exists_germ_eq (x := x) (b.symm 1)
  let W := V ⊓ F.U
  have hw : x ∈ W := ⟨hv,h⟩
  let j := homOfLE (inf_le_left : W ≤ V)
  obtain ⟨r,hr⟩ := F.gen W inf_le_right (L.presheaf.map j.op a)
  have eq : b.symm 1 = val W x hw r • germ L F.s x h := by
    rw [← ha,← L.presheaf.germ_res_apply j x hw a,hr]
    refine (PresheafOfModules.germ_smul (presheaf L) x W hw r _).trans ?_
    exact congrArg (val W x hw r • ·) (L.presheaf.germ_res_apply _ x hw F.s)
  have e := congrArg b eq
  rw [LinearEquiv.apply_symm_apply,map_smul,smul_eq_mul,mul_comm] at e
  exact isUnit_iff_dvd_one.mpr ⟨_,e⟩
end Descent63
end

/-! ## R27Line63 -/
noncomputable section
namespace Descent63
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Origin62
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
variable {S X : Scheme.{0}} {L : S.Modules}

structure Data (L : S.Modules) (g : X ⟶ S) where
  old : IsLine L
  b : ∀ x : S, stalk L x ≃ₗ[O x] O x
  E : X.IdealSheafData
  eff : IsEffectiveCartier E
  k : ℕ

namespace Data
variable {g : X ⟶ S} (D : Data L g)
abbrev wt (F : Frame L) (x : X) (h : g x ∈ F.U) :=
  (g.stalkMap x).hom (D.b (g x) (germ L F.s (g x) h))
theorem unit (F : Frame L) (x : X) (h : g x ∈ F.U) : IsUnit (D.wt F x h) :=
  (F.unit _ h (D.b _)).map _

abbrev Family (U : X.Opens) := ∀ x : ↥U, O x.val
local instance action (U : X.Opens) : Module Γ(X,U) (Family U) :=
  Module.compHom (Family U) (RingHom.pi (fun x : ↥U => val U x.val x.property))

def pieces (U : X.Opens) : Submodule Γ(X,U) (Family U) where
  carrier := {t | (∀ x : ↥U, t x ∈ idealAt D.E x.val ^ D.k) ∧
    ∀ (F : Frame L) (W : X.Opens) (l : W ≤ U) (r : W ≤ g ⁻¹ᵁ F.U),
    ∃ a : Γ(X,W), ∀ x (h : x ∈ W), t ⟨x,l h⟩ = val W x h a * D.wt F x (r h)}
  zero_mem' := by
    refine ⟨fun _ => Ideal.zero_mem _,fun F W l r => ⟨0,fun x h => ?_⟩⟩
    rw [map_zero,zero_mul]; rfl
  add_mem' := by
    intro t u ht hu
    refine ⟨fun x => Ideal.add_mem _ (ht.1 x) (hu.1 x),?_⟩
    intro F W l r
    obtain ⟨a,ha⟩ := ht.2 F W l r
    obtain ⟨b,hb⟩ := hu.2 F W l r
    refine ⟨a+b,fun x h => ?_⟩
    rw [map_add,add_mul,← ha,← hb]; rfl
  smul_mem' := by
    intro a t ht
    refine ⟨fun x => Ideal.mul_mem_left _ (val U x.val x.property a) (ht.1 x),?_⟩
    intro F W l r
    obtain ⟨b,hb⟩ := ht.2 F W l r
    refine ⟨res l a * b,fun x h => ?_⟩
    rw [map_mul,val_res,mul_assoc,← hb]; rfl

abbrev M (U : X.Opens) := ↥(D.pieces U)

def restrict {U V : X.Opens} (e : U ≤ V) (t : D.M V) : D.M U :=
  ⟨fun x => t.val ⟨x.val,e x.property⟩,fun x => t.property.1 ⟨x.val,e x.property⟩,
    fun F W l r => t.property.2 F W (l.trans e) r⟩

def pre : PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) where
  obj U := ModuleCat.of Γ(X,U.unop) (D.M U.unop)
  map {U V} i :=
    letI := Module.compHom (D.M V.unop) (res i.unop.le)
    ModuleCat.ofHom (X := D.M U.unop) (Y := D.M V.unop) {
    toFun := D.restrict i.unop.le
    map_add' := by intros; rfl
    map_smul' := by
      intro a t
      apply Subtype.ext
      funext x
      exact congrArg (fun a => a * t.val ⟨x.val,i.unop.le x.property⟩)
        (val_res i.unop.le x.val x.property a).symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

open TopologicalSpace.Opens
theorem glue {ι : Type} (U : ι → X.Opens) (s : ∀ i, D.M (U i))
    (hs : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), (s i).val ⟨x,hi⟩ = (s j).val ⟨x,hj⟩) :
    ∃! t : D.M (iSup U), ∀ i, D.restrict (le_iSup U i) t = s i := by
  choose pick hp using (fun y : ↥(iSup U) => mem_iSup.mp y.property)
  let t : Family (iSup U) := fun y => (s (pick y)).val ⟨y.val,hp y⟩
  have agree (i : ι) (x : X) (hi : x ∈ U i) : t ⟨x,le_iSup U i hi⟩ = (s i).val ⟨x,hi⟩ :=
    hs _ _ _ _ _
  have ok : t ∈ D.pieces (iSup U) := by
    refine ⟨fun y => (s (pick y)).property.1 ⟨y.val,hp y⟩,?_⟩
    intro F W l r
    have h (y : ↥W) : ∃ a : O y.val, t ⟨y.val,l y.property⟩ = a * D.wt F y.val (r y.property) :=
      by
        obtain ⟨b,hb⟩ := (D.unit F y.val (r y.property)).dvd (a := t ⟨y.val,l y.property⟩)
        exact ⟨b,hb.trans (mul_comm _ _)⟩
    choose a ha using h
    have rep (y : ↥W) : ∃ (V : X.Opens) (_ : y.val ∈ V) (e : V ≤ W) (b : Γ(X,V)),
        ∀ z (hz : z ∈ V), val V z hz b = a ⟨z,e hz⟩ := by
      obtain ⟨i,hi⟩ := mem_iSup.mp (l y.property)
      let V := W ⊓ U i
      let e : V ≤ W := inf_le_left
      obtain ⟨b,hb⟩ := (s i).property.2 F V inf_le_right (e.trans r)
      refine ⟨V,⟨y.property,hi⟩,e,b,fun z hz => ?_⟩
      exact (D.unit F z (r (e hz))).mul_left_inj.mp
        ((hb z hz).symm.trans ((agree i z hz.2).symm.trans (ha ⟨z,e hz⟩)))
    obtain ⟨b,hb⟩ := assemble a rep
    refine ⟨b,fun z hz => ?_⟩
    rw [hb]
    exact ha ⟨z,hz⟩
  refine ⟨⟨t,ok⟩,fun i => Subtype.ext (funext fun y => agree i y.val y.property),?_⟩
  intro u hu
  apply Subtype.ext
  funext y
  exact congrArg (fun z : D.M (U (pick y)) => z.val ⟨y.val,hp y⟩) (hu (pick y))

def line : X.Modules := by
  refine ⟨D.pre,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := X.toTopCat) D.pre.presheaf).mpr
  intro ι U s hs
  apply D.glue U s
  intro i j x hi hj
  exact congrArg (fun z : D.M (U i ⊓ U j) => z.val ⟨x,hi,hj⟩) (hs i j)
end Data
end Descent63
end

/-! ## R27Divisor63 -/
noncomputable section
namespace Descent63
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Origin62
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
variable {S X : Scheme.{0}} {L : S.Modules}

namespace Data
variable {g : X ⟶ S} (D : Data L g)

theorem expand (F : Frame L) {V : S.Opens} (s : Γ(L,V))
    (W : X.Opens) (l : W ≤ g ⁻¹ᵁ V) (r : W ≤ g ⁻¹ᵁ F.U) :
    ∃ a : Γ(X,W), ∀ x (h : x ∈ W),
      (g.stalkMap x).hom (D.b _ (germ L s _ (l h))) = val W x h a * D.wt F x (r h) := by
  let T := V ⊓ F.U
  let i := homOfLE (inf_le_left : T ≤ V)
  let j := homOfLE (inf_le_right : T ≤ F.U)
  obtain ⟨c,hc⟩ := F.gen T inf_le_right (L.presheaf.map i.op s)
  have p : W ≤ g ⁻¹ᵁ T := fun x hx => ⟨l hx,r hx⟩
  refine ⟨res p ((g.app T).hom c),fun x h => ?_⟩
  have q : g x ∈ T := p h
  have eq : germ L s _ (l h) = val T (g x) q c • germ L F.s _ (r h) := by
    refine (L.presheaf.germ_res_apply i (g x) q s).symm.trans ?_
    rw [hc]
    refine (PresheafOfModules.germ_smul (presheaf L) (g x) T q c _).trans ?_
    exact congrArg (val T (g x) q c • ·) (L.presheaf.germ_res_apply j (g x) q F.s)
  rw [eq,map_smul,smul_eq_mul,map_mul,val_res]
  exact congrArg (· * D.wt F x (r h)) (g.germ_stalkMap_apply T x q c)

structure Patch where
  F : Frame L
  U : X.Opens
  sub : U ≤ g ⁻¹ᵁ F.U
  e : Γ(X,U)
  reg : ∀ x (hx : x ∈ U), val U x hx e ∈ (O x)⁰
  gen : ∀ x (hx : x ∈ U), idealAt D.E x = Ideal.span {val U x hx e}

theorem atlas (x : X) : ∃ P : D.Patch, x ∈ P.U := by
  obtain ⟨F,hF⟩ := frames D.old (g x)
  obtain ⟨U,hx,e,he,eq⟩ := D.eff x
  let W := U.val ⊓ g ⁻¹ᵁ F.U
  let l : W ≤ U.val := inf_le_left
  refine ⟨⟨F,W,inf_le_right,res l e,?_,?_⟩,⟨hx,hF⟩⟩
  · intro y hy
    rw [val_res]
    let t : U.val := ⟨y,l hy⟩
    have hu : IsAffineOpen U.val := U.property
    let alg := (val U.val y (l hy)).toAlgebra
    have loc : IsLocalization.AtPrime (O y) (hu.primeIdealOf t).asIdeal := hu.isLocalization_stalk t
    exact IsLocalization.nonZeroDivisors_le_comap (hu.primeIdealOf t).asIdeal.primeCompl (O y) he
  · intro y hy
    rw [idealAt_affine _ _ U (l hy),eq,Ideal.map_span,Set.image_singleton,val_res]

variable {D} (P : D.Patch)

def times {U : X.Opens} (l : U ≤ P.U) : Γ(X,U) →ₗ[Γ(X,U)] D.M U where
  toFun a := ⟨fun x => val U x.val x.property a * val P.U x.val (l x.property) P.e ^ D.k *
    D.wt P.F x.val (P.sub (l x.property)),by
      constructor
      · intro x
        rw [P.gen x.val (l x.property),Ideal.span_singleton_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
      intro F W i j
      obtain ⟨b,hb⟩ := D.expand F P.F.s W ((i.trans l).trans P.sub) j
      refine ⟨res i a * res (i.trans l) P.e ^ D.k * b,fun x hx => ?_⟩
      dsimp only
      rw [map_mul,map_mul,map_pow,val_res,val_res,mul_assoc _ (val W x hx b),← hb]⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    dsimp only
    rw [map_add,add_mul,add_mul]; rfl
  map_smul' a b := by
    apply Subtype.ext
    funext y
    let e := val P.U y.val (l y.property) P.e ^ D.k
    let w := D.wt P.F y.val (P.sub (l y.property))
    change val U y.val y.property (a*b) * e * w =
      val U y.val y.property a * (val U y.val y.property b * e * w)
    rw [map_mul]; ring

theorem bij {U : X.Opens} (l : U ≤ P.U) : Function.Bijective (times P l) := by
  constructor
  · intro a b h
    apply ext
    intro x hx
    apply (mul_cancel_right_mem_nonZeroDivisors (pow_mem (P.reg x (l hx)) D.k)).mp
    apply (D.unit P.F x (P.sub (l hx))).mul_left_inj.mp
    exact congrArg (fun z : D.M U => z.val ⟨x,hx⟩) h
  intro t
  obtain ⟨a,ha⟩ := t.property.2 P.F U le_rfl (l.trans P.sub)
  have div (x : X) (hx : x ∈ U) : val U x hx (res l P.e ^ D.k) ∣ val U x hx a := by
    have h := t.property.1 ⟨x,hx⟩
    change t.val ⟨x,hx⟩ ∈ idealAt D.E x ^ D.k at h
    rw [ha x hx,P.gen x (l hx),Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
    rw [map_pow,val_res]
    exact (D.unit P.F x (P.sub (l hx))).dvd_mul_right.mp h
  obtain ⟨b,hb⟩ := divideSection _ _ (fun x hx => by
    rw [map_pow,val_res]; exact pow_mem (P.reg _ _) _) div
  refine ⟨b,Subtype.ext (funext fun y => ?_)⟩
  rw [ha,← hb,map_mul,map_pow,val_res,mul_comm (_ ^ D.k)]
  rfl

theorem natural {U V : X.Opens} (l : V ≤ P.U) (e : U ≤ V) (a : Γ(X,V)) :
    times P (e.trans l) (res e a) = D.restrict e (times P l a) := by
  apply Subtype.ext
  funext x
  exact congrArg (fun z => z * val P.U x.val (l (e x.property)) P.e ^ D.k *
    D.wt P.F x.val (P.sub (l (e x.property)))) (val_res e x.val x.property a)

def trivialize : SheafOfModules.unit _ ≅ SheafOfModules.over D.line P.U := by
  apply (SheafOfModules.forget _).preimageIso
  refine PresheafOfModules.isoMk (fun U =>
    (LinearEquiv.ofBijective _ (bij P U.unop.hom.le)).toModuleIso) ?_
  intro U V i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact natural P U.unop.hom.le i.unop.left.le a

theorem invertible : IsLine D.line := by
  intro x
  obtain ⟨Q,hQ⟩ := D.atlas x
  exact ⟨Q.U,hQ,⟨(trivialize Q).symm⟩⟩
end Data
end Descent63
end

/-! ## R27Pair63 -/
noncomputable section
namespace Descent63
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Origin62 Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
variable {S X : Scheme.{0}} {L : S.Modules}
namespace Data
variable {g : X ⟶ S} {D : Data L g} (P : D.Patch)

abbrev atPt {U : X.Opens} (x : X) (hx : x ∈ U) (t : D.M U) : stalk D.line x :=
  germ D.line (U := U) t x hx

theorem at_res {U V : X.Opens} (e : U ≤ V) (x : X) (hx : x ∈ U) (t : D.M V) :
    atPt x hx (D.restrict e t) = atPt x (e hx) t :=
  D.line.presheaf.germ_res_apply (homOfLE e) x hx t

def toStalk (x : X) (hx : x ∈ P.U) : O x →ₗ[O x] stalk D.line x :=
  LinearMap.toSpanSingleton _ _ (atPt x hx (times P le_rfl 1))

theorem at_times {U : X.Opens} (l : U ≤ P.U) (x : X) (hx : x ∈ U) (a : Γ(X,U)) :
    atPt x hx (times P l a) = toStalk P x (l hx) (val U x hx a) := by
  have h : times P l a = a • D.restrict l (times P le_rfl 1) := by
    rw [← natural,map_one,← map_smul,smul_eq_mul,mul_one]
  rw [h]
  have sm : ∀ t : D.M U, atPt x hx (a • t) = val U x hx a • atPt x hx t :=
    fun t => D.pre.germ_smul (R := X.presheaf) x U hx a t
  rw [sm,at_res]
  rfl

theorem stalkBij (x : X) (hx : x ∈ P.U) : Function.Bijective (toStalk P x hx) := by
  constructor
  · intro a b eq
    obtain ⟨U,hu,r,rfl⟩ := X.presheaf.exists_germ_eq (x := x) a
    obtain ⟨V,hv,s,rfl⟩ := X.presheaf.exists_germ_eq (x := x) b
    let i : U ⊓ P.U ≤ U := inf_le_left
    let j : V ⊓ P.U ≤ V := inf_le_left
    have h : x ∈ U ⊓ P.U := ⟨hu,hx⟩
    have k : x ∈ V ⊓ P.U := ⟨hv,hx⟩
    have he : atPt x h (times P inf_le_right (res i r)) =
        atPt x k (times P inf_le_right (res j s)) := by
      rw [at_times,at_times,val_res,val_res]; exact eq
    obtain ⟨W,hw,l,m,hm⟩ := D.line.presheaf.germ_eq x h k _ _ he
    have q := congrArg (fun z : D.M W => z.val ⟨x,hw⟩) hm
    have ee : val (U ⊓ P.U) x h (res i r) = val (V ⊓ P.U) x k (res j s) :=
      (mul_cancel_right_mem_nonZeroDivisors (pow_mem (P.reg x hx) D.k)).mp
        ((D.unit P.F x (P.sub hx)).mul_left_inj.mp q)
    rw [val_res,val_res] at ee
    exact ee
  intro t
  obtain ⟨U,hu,r,rfl⟩ := D.line.presheaf.exists_germ_eq (x := x) t
  let e := (inf_le_left : U ⊓ P.U ≤ U)
  have h : x ∈ U ⊓ P.U := ⟨hu,hx⟩
  obtain ⟨a,ha⟩ := (bij P (inf_le_right : U ⊓ P.U ≤ P.U)).surjective (D.restrict e r)
  refine ⟨val _ x h a,?_⟩
  exact (at_times P inf_le_right x h a).symm.trans
    ((congrArg (atPt (D := D) x h) ha).trans (at_res e x h r))

def readAt (x : X) (hx : x ∈ P.U) : stalk D.line x ≃ₗ[O x] O x :=
  (LinearEquiv.ofBijective _ (stalkBij P x hx)).symm

theorem read (x : X) (hx : x ∈ P.U) (t : D.M ⊤) :
    t.val ⟨x,trivial⟩ = val P.U x hx P.e ^ D.k *
      (readAt P x hx (atPt x (U := ⊤) trivial t)) * D.wt P.F x (P.sub hx) := by
  obtain ⟨a,ha⟩ := (bij P le_rfl).surjective (D.restrict le_top t)
  have h : readAt P x hx (atPt x (U := ⊤) trivial t) = val P.U x hx a := by
    apply (readAt P x hx).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (at_res le_top x hx t).symm.trans
      ((congrArg (atPt (D := D) x hx) ha.symm).trans (at_times P le_rfl x hx a))
  rw [h,mul_comm (_ ^ D.k)]
  exact congrArg (fun z : D.M P.U => z.val ⟨x,hx⟩) ha.symm

variable (D)
def global (s : Γ(L,⊤)) (h : ∀ x, (g.stalkMap x).hom (D.b _ (germ L s _ trivial)) ∈
    idealAt D.E x ^ D.k) : D.M ⊤ :=
  ⟨fun x => (g.stalkMap x.val).hom (D.b _ (germ L s _ trivial)),fun x => h x.val,
    fun F W _ r => D.expand F s W (by simp) r⟩
end Data

variable {f : BinaryPolynomial} {x : State f} (a : Centre x) (g : X ⟶ x.G.X)

theorem divided [IsProper g] (c : Blows (vanishing {a.pt}) g) :
    ∃ (N : X.Modules) (_ : IsLine N) (s : Fin 2 → Γ(N,⊤)), ∀ z : X,
    ∃ (e : O z) (b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z)) (d : stalk N z ≃ₗ[O z] O z),
      e ∈ (O z)⁰ ∧ Division.exc a g z = Ideal.span {e} ∧
      (∀ i, Division.values g z b i = e^a.k * d (germ N (s i) _ trivial)) ∧
      Division.original (x := x) g z = Division.exc a g z ^ a.k *
        Ideal.span (Set.range (fun i => d (germ N (s i) _ trivial))) := by
  choose b _ using x.ideal
  let D : Data x.L g := ⟨x.line,b,_,c.cartier,a.k⟩
  have h (i : Fin 2) (z : X) : Division.values g z (b _) i ∈ Division.exc a g z ^ a.k := by
    apply Division.power a g z
    apply Ideal.mem_map_of_mem
    rw [Successor.allFrames x _ (b _)]
    exact Ideal.subset_span ⟨i,rfl⟩
  let s : Fin 2 → D.M ⊤ := fun i => D.global (x.s i) (h i)
  refine ⟨D.line,Data.invertible,s,fun z => ?_⟩
  obtain ⟨P,hp⟩ := D.atlas z
  let e := val P.U z hp P.e
  let d := Data.readAt P z hp
  let u := D.wt P.F z (P.sub hp)
  let w := (D.unit P.F z (P.sub hp)).unit
  let d' := d.trans (LinearEquiv.smulOfUnit (M := O z) w)
  have hd (i : Fin 2) : Division.values g z (b _) i =
      e^a.k * d' (germ D.line (s i) z trivial) := by
    change _ = e^a.k * (u * d _)
    rw [mul_comm u,← mul_assoc]
    exact Data.read P z hp (s i)
  exact ⟨e,b _,d',P.reg z hp,P.gen z hp,hd,Division.residual a g z e (P.gen z hp) (b _) _ hd⟩
end Descent63
end

/-! ## R27State63 -/
noncomputable section
namespace Successor63
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral
  IntegralPlane.project IntegralPlane.op Base.openPlane Centre.field Centre.alg Centre.fin FiniteRing.ring FiniteRing.alg FiniteRing.fin
set_option maxHeartbeats 2000000
variable {f : BinaryPolynomial} {x : State f} (a : Centre x)
variable {Y X : Scheme.{0}} {p : Y ⟶ x.G.Y} {g : X ⟶ x.G.X} {j : X ⟶ Y}
  {v : sp (OpenPlane x.G.B) ⟶ Y} {w : sp BinaryPolynomial ⟶ X}

def nextModel [IsIntegral X] [IsProper p] [IsProper g] [Smooth (g ≫ x.G.π)]
    [IsOpenImmersion v] (sq : IsPullback j g p x.G.j) : IntegralPlane :=
  ⟨X,g ≫ x.G.π,inferInstance,inferInstance,inferInstance,Y,p ≫ x.G.p,inferInstance,j,
    sq.paste_vert x.G.generic,x.G.B,x.G.pos,v,inferInstance⟩

theorem sameOpen [IsIntegral X] [IsProper p] [IsProper g] [Smooth (g ≫ x.G.π)]
    [IsOpenImmersion v] (sq : IsPullback j g p x.G.j)
    (eq : spMap (genericPlane x.G.pos) ≫ v = w ≫ j) :
    (nextModel (v := v) sq).base.ι = w := by
  let N := nextModel (v := v) sq
  apply N.generic.hom_ext
  · exact N.base.square.symm.trans eq
  · exact R27Smooth62.ratUnique _ _

theorem charge {y : State f} (m : Modification a y) (b : Presentation a m)
    (hn : 0 < f.totalDegree) (h : Successor.valid f hn x) :
    Successor.valid f hn y ∧ mass y + Module.finrank ℚ a.K * a.k^2 = mass x ∧
    Nonempty (x.base.A ≃ₐ[ℚ] (Successor.original a).A × (Successor.untouched a).A) ∧
    Nonempty (y.base.A ≃ₐ[ℚ] (Successor.residual a m).A × (Successor.untouched a).A) :=
  ⟨Successor.preserves a m hn h b,geometricDrop b,⟨Successor.before a⟩,⟨Successor.after a m⟩⟩
end Successor63
end

/-! ## R27Assembly63 -/
noncomputable section
namespace Successor63
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral
  IntegralPlane.project IntegralPlane.op Base.openPlane Centre.field Centre.alg Centre.fin
  FiniteRing.ring FiniteRing.alg FiniteRing.fin
set_option maxHeartbeats 2200000
variable {f : BinaryPolynomial} {x : State f} (a : Centre x)
variable {X : Scheme.{0}} (g : X ⟶ x.G.X)

abbrev planeVal (f : BinaryPolynomial) (y : sp BinaryPolynomial) :=
  ((sp BinaryPolynomial).presheaf.germ ⊤ y trivial).hom
    ((Scheme.ΓSpecIso (.of BinaryPolynomial)).inv.hom f)

def Reads {S : Scheme.{0}} (L : S.Modules) (s : Fin 2 → Γ(L,⊤))
    (j : sp BinaryPolynomial ⟶ S) (y : sp BinaryPolynomial) (d : stalk L (j y) ≃ₗ[O (j y)] O (j y))
    (f : BinaryPolynomial) : Prop :=
  let r := fun i => (j.stalkMap y).hom (d (germ L (s i) (j y) trivial))
  IsUnit (r 1) ∧ r 0 = planeVal f y * r 1

theorem old_read (j : sp BinaryPolynomial ⟶ x.G.X) (eq : j = x.G.base.ι)
    (y : sp BinaryPolynomial) (b : stalk x.L (j y) ≃ₗ[O (j y)] O (j y)) :
    Reads x.L x.s j y b f := by
  subst j
  obtain ⟨c,hc,he⟩ := x.ratio y
  obtain ⟨u,hu,eu⟩ := Division.frames c b
  let i := x.G.base.ι
  let k := (i.stalkMap y).hom
  let val := fun j => germ x.L (x.s j) (i y) trivial
  change k (c (val 0)) = planeVal f y * k (c (val 1)) at he
  change IsUnit (k (b (val 1))) ∧ k (b (val 0)) = planeVal f y * k (b (val 1))
  erw [eu,eu,map_mul k u (c (val 1)),map_mul k u (c (val 0)),he,mul_left_comm]
  exact ⟨(hu.map k).mul hc,rfl⟩

theorem ratio (w : sp BinaryPolynomial ⟶ X) (eq : w ≫ g = x.G.base.ι)
    (L : X.Modules) (s : Fin 2 → Γ(L,⊤)) (y : sp BinaryPolynomial)
    (e : O (w y)) (b : stalk x.L (g (w y)) ≃ₗ[O (g (w y))] O (g (w y)))
    (d : stalk L (w y) ≃ₗ[O (w y)] O (w y))
    (he : Division.exc a g (w y) = Ideal.span {e})
    (h : ∀ i, Division.values g (w y) b i = e^a.k * d (germ L (s i) _ trivial)) :
    Reads L s w y d f := by
  have out : g (w y) ≠ a.pt := by
    intro hp
    apply x.infinity a.pt a.mem
    exact ⟨y,by rw [← eq]; exact hp⟩
  have unit := Ideal.span_singleton_eq_top.mp (he.symm.trans (Division.away a g (w y) out))
  let k := (w.stalkMap y).hom
  let new := fun i => k (d (germ L (s i) _ trivial))
  let old := fun i => ((w ≫ g).stalkMap y).hom (b (germ x.L (x.s i) _ trivial))
  have read (i : Fin 2) : old i = k (e^a.k) * new i := by
    exact (congrArg (fun t => t.hom (b (germ x.L (x.s i) _ trivial)))
      (Scheme.Hom.stalkMap_comp w g y)).trans ((congrArg k (h i)).trans (map_mul k _ _))
  have hr : IsUnit (old 1) ∧ old 0 = planeVal f y * old 1 := old_read (x := x) _ eq y b
  rw [read,read,mul_left_comm (planeVal f y),((unit.pow a.k).map k).mul_right_inj] at hr
  exact ⟨isUnit_of_mul_isUnit_right hr.1,hr.2⟩

theorem not_base {S : Scheme.{0}} (Z : S.IdealSheafData) (j : sp BinaryPolynomial ⟶ S)
    (y : sp BinaryPolynomial) (L : S.Modules) (s : Fin 2 → Γ(L,⊤))
    (d : stalk L (j y) ≃ₗ[O (j y)] O (j y))
    (eq : idealAt Z (j y) = Ideal.span (Set.range (fun i => d (germ L (s i) _ trivial))))
    (r : Reads L s j y d f) : j y ∉ Z.support := by
  intro hz
  have h : idealAt Z (j y) ≤ IsLocalRing.maximalIdeal (O (j y)) := by
    refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
    intro a ha
    have t := (Scheme.IdealSheafData.mem_support_iff.mp hz) U
    have hn := (S.mem_zeroLocus_iff _ _).mp t a ha
    exact fun hu => hn ((S.mem_basicOpen a _ hU).mpr hu)
  rw [eq] at h
  exact (h (Ideal.subset_span ⟨1,rfl⟩)) (IsUnit.of_map (j.stalkMap y).hom _ r.1)

structure Next (a : Centre x) where
  G : IntegralPlane
  full : G.B = 1
  total : IsIntegral G.Y
  dim : topologicalKrullDim G.X = 2
  L : G.X.Modules
  line : IsLine L
  s : Fin 2 → Γ(L,⊤)
  Z : G.X.IdealSheafData
  ideal : ∀ z : G.X, ∃ d : stalk L z ≃ₗ[O z] O z,
    idealAt Z z = Ideal.span (Set.range (fun i => d (germ L (s i) _ trivial)))
  infinity : ∀ z ∈ Z.support, z ∉ Set.range G.base.ι
  ratio : ∀ y, ∃ d, Reads L s G.base.ι y d f
  p : G.Y ⟶ x.G.Y
  project : IsProper p
  overBase : p ≫ x.G.p = G.p
  blow : Blows (vanishing {x.G.j a.pt}) p
  g : G.X ⟶ x.G.X
  proper : IsProper g
  fibre : IsPullback G.j g p x.G.j
  ground : g ≫ x.G.π = G.π
  generic : Blows (vanishing {a.pt}) g
  plane : IsPullback (𝟙 _) G.base.ι x.G.base.ι g
  whole : ∃ v : sp (OpenPlane x.G.B) ⟶ G.Y, HEq G.u v ∧ IsPullback (𝟙 _) v x.G.u p
  ordered : ∀ z : G.X,
    ∃ (e : O z) (b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z)) (d : stalk L z ≃ₗ[O z] O z),
      e ∈ (O z)⁰ ∧ Division.exc a g z = Ideal.span {e} ∧
      (∀ i, Division.values g z b i = e^a.k * d (germ L (s i) _ trivial)) ∧
      idealAt Z z = Ideal.span (Set.range (fun i => d (germ L (s i) _ trivial))) ∧
      Division.original (x := x) g z = Division.exc a g z ^ a.k * idealAt Z z

  all_frames : ∀ z : G.X, ∀ t : O z, t ∈ (O z)⁰ → Division.exc a g z = Ideal.span {t} →
    ∀ b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z), ∃! d : Fin 2 → O z,
      (∀ i, Division.values g z b i = t^a.k * d i) ∧ idealAt Z z = Ideal.span (Set.range d)

theorem successor : Nonempty (Next a) := by
  obtain ⟨Y,X,p,g,j,v,w,iy,ix,dim,hp,b,hg,c,sq,hv,sv,hw,sw,eq,joint⟩ := Division.ordered a
  have smooth := composite a g c
  let N := nextModel (v := v) sq
  have ew : N.base.ι = w := sameOpen sq eq
  have noeth := LocallyOfFiniteType.isLocallyNoetherian (g ≫ x.G.π)
  let E := (vanishing {a.pt}).comap g
  let Z := strip (x.Z.comap g) (E ^ a.k)
  obtain ⟨L,hl,s,hs⟩ := Descent63.divided a g c
  choose e r d re he h total using hs
  have ez (z : X) : idealAt Z z = Ideal.span (Set.range (fun i => d z (germ L (s i) _ trivial))) := by
    have hpow : idealAt (E ^ a.k) z = Division.exc a g z ^ a.k := by
      obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : X.Opens) from trivial)
      erw [idealAt_affine _ _ ⟨U,hU⟩ hz,Scheme.IdealSheafData.ideal_pow,Ideal.map_pow]
      exact congrArg (· ^ a.k) (idealAt_affine E z ⟨U,hU⟩ hz).symm
    rw [show Z = _ from rfl,strip_stalk,hpow,pull_eq]
    have H := total z
    unfold Division.original at H
    rw [H,he,Ideal.span_singleton_pow]
    exact quotient_cancel _ (pow_mem (re z) a.k) _
  have plane : IsPullback (𝟙 _) N.base.ι x.G.base.ι g := ew.symm ▸ sw
  have along := plane.w.symm.trans (Category.id_comp _)
  have read (y : sp BinaryPolynomial) : Reads L s N.base.ι y (d _) f :=
    ratio a g N.base.ι along L s y _ _ _ (he _) (h _)
  refine ⟨⟨N,x.full,iy,dim,L,hl,s,Z,fun z => ⟨d z,ez z⟩,?_,fun y => ⟨_,read y⟩,
    p,hp,rfl,b,g,hg,sq,rfl,c,plane,⟨v,HEq.rfl,sv⟩,?_,?_⟩⟩
  · rintro _ hz ⟨y,rfl⟩
    exact not_base Z N.base.ι y L s (d _) (ez _) (read y) hz
  · intro z
    refine ⟨e z,r z,d z,re z,he z,h z,ez z,?_⟩
    erw [ez z]
    exact total z
  intro z
  obtain ⟨_,J,⟨_,spec⟩,_⟩ := joint z
  have je : J = idealAt Z z := by
    obtain ⟨q,⟨hq,hJ⟩,_⟩ := spec _ (re z) (he z) (r z)
    have eqd := (Division.divide a g z _ (re z) (he z) (r z)).unique hq (h z)
    erw [hJ,eqd,ez z]
  erw [← je]
  exact spec
end Successor63
end

/-! ## R27Finite63 -/
noncomputable section
namespace Successor63
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral
  IntegralPlane.project IntegralPlane.op Base.openPlane Centre.field Centre.alg Centre.fin
  FiniteRing.ring FiniteRing.alg FiniteRing.fin
set_option maxHeartbeats 1600000
variable {f : BinaryPolynomial} {x : State f} {a : Centre x}
namespace Next
variable (N : Next a)

def exceptional : Set N.G.X := {z | z ∈ N.Z.support ∧ N.g z = a.pt}

theorem off_single (t : x.G.X) (ht : t ≠ a.pt) : ∃! z : N.G.X, N.g z = t := by
  let U := Successor.away a
  have unit : (vanishing {a.pt}).comap U.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply bot_unique
    intro z hz
    have h : U.ι z ∈ ((vanishing {a.pt}).support : Set x.G.X) := hz
    rw [Successor.centreSupport] at h
    exact (z.property h).elim
  obtain ⟨v,_,pb⟩ := unchangedOpen N.generic U.ι unit
  let u : U.toScheme := ⟨t,ht⟩
  refine ⟨v u,?_,?_⟩
  · have e : v ≫ N.g = U.ι := pb.w.symm.trans (Category.id_comp _)
    exact (Scheme.Hom.comp_apply v N.g u).symm.trans (by rw [e]; rfl)
  intro z hz
  obtain ⟨p,hp,hv⟩ := Scheme.exists_preimage_of_isPullback pb u z hz.symm
  have hpu : p = u := hp
  exact hv.symm.trans (congrArg v hpu)

theorem support_finite (fin : N.exceptional.Finite) : (N.Z.support : Set N.G.X).Finite := by
  have old : (x.Z.support : Set x.G.X).Finite := by
    have := IsArtinianRing.of_finite ℚ x.base.A
    exact Set.finite_coe_iff.mp ((Successor.points x).finite_iff.mp inferInstance)
  let W := {z : N.G.X | z ∈ N.Z.support ∧ N.g z ≠ a.pt}
  have inj : Set.InjOn N.g W := fun _ _ _ h e => (N.off_single _ h.2).unique e rfl
  have maps : Set.MapsTo N.g W (x.Z.support : Set x.G.X) := by
    intro z hz
    by_contra hn
    have eq := (N.ordered z)
    obtain ⟨_,_,_,_,_,_,_,tot⟩ := eq
    rw [Division.original,offSupport _ _ hn,Ideal.map_top,Division.away _ _ z hz.2,
      Ideal.top_pow,Ideal.top_mul] at tot
    have h : idealAt N.Z z ≤ IsLocalRing.maximalIdeal (O z) := by
      refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
      intro r hr
      have p := (Scheme.IdealSheafData.mem_support_iff.mp hz.1) U
      have u := (N.G.X.mem_zeroLocus_iff _ _).mp p r hr
      exact fun hu => u ((N.G.X.mem_basicOpen r _ hU).mpr hu)
    rw [← tot] at h
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique h)
  refine (fin.union (Set.Finite.of_injOn maps inj old)).subset ?_
  intro z hz
  by_cases he : N.g z = a.pt
  · exact .inl ⟨hz,he⟩
  exact .inr ⟨hz,he⟩

abbrev structureMap := N.Z.subschemeι ≫ N.G.π
abbrev scalars := N.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom

theorem finite_model (fin : N.exceptional.Finite) :
    IsFinite N.structureMap ∧ IsAffine N.Z.subscheme ∧
    N.scalars.Finite ∧ ∀ z ∈ N.Z.support, IsClosed ({z} : Set N.G.X) := by
  have proper : IsProper N.structureMap := by unfold structureMap; infer_instance
  have qf : LocallyQuasiFinite N.structureMap := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    apply Set.Finite.of_injOn (f := N.Z.subschemeι) _ (N.Z.subschemeι.isClosedEmbedding.injective.injOn)
      (N.support_finite fin)
    intro z _
    rw [← N.Z.range_subschemeι]
    exact Set.mem_range_self _
  have finite := IsFinite.of_isProper_of_locallyQuasiFinite N.structureMap
  have af := isAffine_of_isAffineHom N.structureMap
  have fr : N.scalars.Finite :=
    (IsFinite.finite_app N.structureMap ⊤ (isAffineOpen_top _)).comp
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of ℚ)).inv).surjective)
  refine ⟨finite,af,fr,?_⟩
  let _ := N.scalars.toAlgebra
  have mf : Module.Finite ℚ Γ(N.Z.subscheme,⊤) := fr
  have art := IsArtinianRing.of_finite ℚ Γ(N.Z.subscheme,⊤)
  intro z hz
  obtain ⟨y,rfl⟩ := (show z ∈ Set.range N.Z.subschemeι by rw [N.Z.range_subschemeι]; exact hz)
  have cl : IsClosed ({y} : Set N.Z.subscheme) := by
    apply N.Z.subscheme.isoSpec.hom.homeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    rw [Set.image_singleton]
    exact isClosed_singleton
  simpa only [Set.image_singleton] using N.Z.subschemeι.isClosedMap _ cl

def state (snc : HasSimpleNormalCrossings (vanishing (Set.range N.G.base.ι)ᶜ))
    (fin : N.exceptional.Finite) : State f :=
  ⟨N.G,N.full,N.total,N.dim,snc,N.L,N.line,N.s,N.Z,N.ideal,(N.finite_model fin).2.2.2,
    N.infinity,(N.finite_model fin).2.1,⟨Γ(N.Z.subscheme,⊤),inferInstance,N.scalars.toAlgebra,
      (N.finite_model fin).2.2.1⟩,RingEquiv.refl _,N.ratio⟩

def modification (snc : HasSimpleNormalCrossings (vanishing (Set.range N.G.base.ι)ᶜ))
    (fin : N.exceptional.Finite) : Modification a (N.state snc fin) where
  p := N.p
  project := N.project
  overBase := N.overBase
  blow := N.blow
  g := N.g
  fibre := N.fibre
  ground := N.ground
  generic := N.generic
  plane := N.plane.w.symm.trans (Category.id_comp _)
  whole := by
    obtain ⟨v,h,pb⟩ := N.whole
    exact ⟨v,h,pb.w.symm.trans (Category.id_comp _)⟩
  dividePair := by
    intro z
    obtain ⟨e,b,c,_,he,hh,_⟩ := N.ordered z
    exact ⟨e,b,c,he,hh⟩
end Next
end Successor63
end

/-! ## R27Order63 -/
noncomputable section
namespace Successor63
open Polynomial IsLocalRing
set_option maxHeartbeats 1600000
variable {A : Type} [CommRing A] {u v : A} {M : Ideal A}

theorem separate (gen : M = Ideal.span {u,v}) (n : ℕ) :
    M^(n+1) ≤ Ideal.span {u} * M^n ⊔ Ideal.span {v^(n+1)} := by
  have hv : Ideal.span {v} ≤ M := by rw [gen]; exact Ideal.span_mono (by simp)
  induction n with
  | zero => rw [pow_one,pow_zero,mul_one,pow_one,← Ideal.span_insert,gen]
  | succ n ih =>
    rw [pow_succ M (n+1)]
    have expand : M^(n+1) * M = M^(n+1) * Ideal.span {u} ⊔ M^(n+1) * Ideal.span {v} := by
      rw [← Ideal.mul_sup,← Ideal.span_insert,gen]
    rw [expand,sup_le_iff,mul_comm _ (Ideal.span {u})]
    refine ⟨le_sup_left,(Ideal.mul_mono ih le_rfl).trans ?_⟩
    rw [Ideal.sup_mul,mul_assoc,Ideal.span_singleton_mul_span_singleton,← pow_succ]
    exact sup_le_sup (Ideal.mul_mono le_rfl ((Ideal.mul_mono le_rfl hv).trans (pow_succ M n).ge)) le_rfl

theorem cancel_order [IsDomain A] (gen : M = Ideal.span {u,v}) (ne : u ≠ 0)
    (reg : ∀ b, u ∣ v*b → u ∣ b) (k n : ℕ) {x : A}
    (h : u^n * x ∈ M^(k+n)) : x ∈ M^k := by
  have hv : v ∈ M := by rw [gen]; exact Ideal.subset_span (by simp)
  have cancel (m : ℕ) (b : A) (hb : u ∣ v^m * b) : u ∣ b := by
    induction m with
    | zero => simpa using hb
    | succ m ih => rw [pow_succ',mul_assoc] at hb; exact ih (reg _ hb)
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc] at h
    obtain ⟨s,hs,t,ht,e⟩ := Submodule.mem_sup.mp (separate gen _ h)
    obtain ⟨r,hr,rfl⟩ := Ideal.mem_span_singleton_mul.mp hs
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ht
    obtain ⟨w,rfl⟩ := cancel (k+n+1) b ⟨u^n*x-r,by linear_combination e⟩
    have m : r + v^(k+n+1) * w = u^n*x := by
      apply mul_left_cancel₀ ne
      linear_combination e
    apply ih
    rw [← m]
    exact Ideal.add_mem _ hr ((Ideal.pow_le_pow_right (Nat.le_succ _))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hv _)))

theorem inc_injective [IsDomain A] (hu : u ≠ 0) (v : A) : Function.Injective (incl u v) := by
  let i := algebraMap A (FractionRing A)
  have hi := IsFractionRing.injective A (FractionRing A)
  have eq : i u * (i v / i u) = i v := mul_div_cancel₀ _ ((map_ne_zero_iff _ hi).mpr hu)
  intro x y h
  apply hi
  exact (DFunLike.congr_fun (toChart_incl i _ eq) x).symm.trans
    ((congrArg (toChart i _ eq) h).trans (DFunLike.congr_fun (toChart_incl i _ eq) y))

theorem clear_chart (gen : M = Ideal.span {u,v}) (b : Chart u v) :
    ∃ (n : ℕ) (r : A), r ∈ M^n ∧ incl u v u ^ n * b = incl u v r := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  let q := Ideal.Quotient.mk (rel u v)
  let i := incl u v
  have hu : u ∈ M := by rw [gen]; exact Ideal.subset_span (by simp)
  have hv : v ∈ M := by rw [gen]; exact Ideal.subset_span (by simp)
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨m,a,ha,ea⟩ := hp
    obtain ⟨n,b,hb,eb⟩ := hr
    refine ⟨m+n,u^n*a + u^m*b,Ideal.add_mem _ ?_ ?_,?_⟩
    · rw [add_comm,pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) ha
    · rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) hb
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,← ea,← eb,pow_add]
    ring
  | monomial n a =>
    refine ⟨n,a*v^n,Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hv n),?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,mul_left_comm,← mul_pow,rel_zero]
    rfl

theorem transform [IsDomain A] (gen : M = Ideal.span {u,v}) (ne : u ≠ 0)
    (reg : ∀ b, u ∣ v*b → u ∣ b) {k : ℕ} {x : A} (h : x ∈ M^k) (sharp : x ∉ M^(k+1)) :
    ∃ b : Chart u v, incl u v x = incl u v u ^ k * b ∧ ¬ incl u v u ∣ b := by
  let i := incl u v
  have eq : Ideal.map i M = Ideal.span {i u} := by
    rw [gen,Ideal.span_insert,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,
      Set.image_singleton,sup_eq_left,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨_,(rel_zero u v).symm⟩
  have hm := Ideal.mem_map_of_mem i h
  rw [Ideal.map_pow,eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  obtain ⟨b,hb⟩ := hm
  refine ⟨b,hb,?_⟩
  rintro ⟨t,rfl⟩
  obtain ⟨n,r,hr,er⟩ := clear_chart gen t
  apply sharp
  apply cancel_order gen ne reg (k+1) n
  have e : u^n*x = u^(k+1)*r := by
    apply inc_injective ne v
    change i _ = i _
    rw [map_mul,map_pow,hb,map_mul,map_pow,← er,pow_succ]
    ring
  rw [e,pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (by rw [gen]; exact Ideal.subset_span (by simp)) _) hr
end Successor63
end

/-! ## R27Exceptional63 -/
noncomputable section
namespace Successor63
open IsLocalRing Polynomial
set_option maxHeartbeats 1600000
variable {A : Type} [CommRing A]

theorem lift_prime (J : Ideal A) (P : PrimeSpectrum A) (le : J ≤ P.asIdeal) :
    ∃ Q : PrimeSpectrum (A ⧸ J), PrimeSpectrum.comap (Ideal.Quotient.mk J) Q = P := by
  let q := Ideal.Quotient.mk J
  have pr : (P.asIdeal.map q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact le)
  exact ⟨⟨_,pr⟩,PrimeSpectrum.ext ((Ideal.comap_map_quotientMk J P.asIdeal).trans
    (sup_eq_right.mpr le))⟩

theorem poly_finite {K : Type} [Field K] (p : K[X]) (ne : p ≠ 0) :
    {P : PrimeSpectrum K[X] | p ∈ P.asIdeal}.Finite := by
  have mf : Module.Finite K (AdjoinRoot p) := Module.Finite.of_basis (AdjoinRoot.powerBasis ne).basis
  have art := IsArtinianRing.of_finite K (AdjoinRoot p)
  refine (Set.finite_range (PrimeSpectrum.comap (AdjoinRoot.mk p))).subset ?_
  intro P hp
  exact lift_prime (Ideal.span {p}) P ((Ideal.span_singleton_le_iff_mem _).mpr hp)

variable [IsLocalRing A] {u v : A}

theorem exceptional_poly (gen : maximalIdeal A = Ideal.span {u,v}) :
    ∃ f : (ResidueField A)[X] →+* (Chart u v ⧸ Ideal.span {incl u v u}),
      Function.Surjective f ∧ f.comp (mapRingHom (residue A)) =
        (Ideal.Quotient.mk (Ideal.span {incl u v u})).comp (Ideal.Quotient.mk (rel u v)) := by
  let q := Ideal.Quotient.mk (Ideal.span {incl u v u})
  let j := Ideal.Quotient.mk (rel u v)
  let h := q.comp (incl u v)
  have hu : h u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hv : h v = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_,(rel_zero u v).symm⟩)
  have le : maximalIdeal A ≤ RingHom.ker h := by
    rw [gen,Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    exact ⟨hu,hv⟩
  let s : ResidueField A →+* _ := Ideal.Quotient.lift (maximalIdeal A) h le
  let f := eval₂RingHom s (q (j X))
  have eq : f.comp (mapRingHom (residue A)) = q.comp j := by
    apply Polynomial.ringHom_ext
    · intro a
      change f (Polynomial.map (residue A) (C a)) = h a
      exact (congrArg f (map_C (f := residue A) (a := a))).trans
        ((show f (C (residue A a)) = s (residue A a) from eval₂_C ..).trans
          (Ideal.Quotient.lift_mk (maximalIdeal A) h le))
    · simp [f]
  refine ⟨f,?_,eq⟩
  intro z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨_,DFunLike.congr_fun eq p⟩

theorem bad_finite (gen : maximalIdeal A = Ideal.span {u,v}) (b : Chart u v)
    (ne : ¬ incl u v u ∣ b) :
    {P : PrimeSpectrum (Chart u v) | incl u v u ∈ P.asIdeal ∧ b ∈ P.asIdeal}.Finite := by
  let J := Ideal.span {incl u v u}
  let q := Ideal.Quotient.mk J
  obtain ⟨f,sur,_⟩ := exceptional_poly gen
  obtain ⟨p,hp⟩ := sur (q b)
  have np : p ≠ 0 := by
    intro h
    rw [h,map_zero] at hp
    exact ne (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp.symm))
  have fin : {Q : PrimeSpectrum (Chart u v ⧸ J) | q b ∈ Q.asIdeal}.Finite := by
    apply Set.Finite.of_injOn (f := PrimeSpectrum.comap f) _
      (PrimeSpectrum.comap_injective_of_surjective _ sur).injOn (poly_finite p np)
    intro Q hQ
    change f p ∈ Q.asIdeal
    rw [hp]; exact hQ
  refine (fin.image (PrimeSpectrum.comap q)).subset ?_
  intro P hP
  obtain ⟨Q,e⟩ := lift_prime J P ((Ideal.span_singleton_le_iff_mem _).mpr hP.1)
  exact ⟨Q,show b ∈ (PrimeSpectrum.comap q Q).asIdeal by rw [e]; exact hP.2,e⟩
end Successor63
end

/-! ## R27Bad63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62 IsLocalRing
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.proper IntegralPlane.integral
set_option maxHeartbeats 2000000
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B] {u v : A}

theorem detects (f : A →+* B) (t : B) (ht : f u * t = f v) {k : ℕ} {x : A}
    (b : Chart u v) (hb : incl u v x = incl u v u ^ k * b)
    (reg : f u ∈ B⁰) (J : Ideal B) (le : J ≤ maximalIdeal B)
    (hz : f x ∈ Ideal.span {f u} ^ k * J) :
    toChart f t ht b ∈ maximalIdeal B := by
  rw [Ideal.span_singleton_pow] at hz
  obtain ⟨r,hr,he⟩ := Ideal.mem_span_singleton_mul.mp hz
  have q (a : A) : toChart f t ht (incl u v a) = f a := DFunLike.congr_fun (toChart_incl f t ht) a
  have e := congrArg (toChart f t ht) hb
  rw [map_mul,map_pow,q,q,← he] at e
  exact ((mul_cancel_left_mem_nonZeroDivisors (pow_mem reg _)).mp e) ▸ le hr

variable {S Y : Scheme.{0}} {I : S.IdealSheafData} {g : Y ⟶ S} (c : Blows I g)
    (p : S) {u v : O p}

include c in
theorem candidates [IsDomain (O p)] [IsNoetherianRing (O p)]
    (cen : idealAt I p = maximalIdeal (O p))
    (dim : ringKrullDim (O p) = 2) (gen : maximalIdeal (O p) = Ideal.span {u,v})
    {k : ℕ} {x : O p} (ord : x ∈ maximalIdeal (O p) ^ k)
    (sharp : x ∉ maximalIdeal (O p) ^ (k+1)) :
    ∃ W : Set Y, W.Finite ∧ ∀ (y : Y) (f : O p →+* O y) [IsLocalHom f],
      spMap f ≫ S.fromSpecStalk p = Y.fromSpecStalk y ≫ g →
      f u ∣ f v → f u ∈ (O y)⁰ →
      f x ∈ Ideal.span {f u} ^ k * maximalIdeal (O y) → y ∈ W := by
  obtain ⟨ne,reg⟩ := regular_pair dim gen
  obtain ⟨b,hb,nb⟩ := transform gen ne reg ord sharp
  let i := incl u v
  let h := spMap i ≫ S.fromSpecStalk p
  have ci : IsEffectiveCartier (I.comap h) := by
    apply cartier_of_source _ _ (chart_regular ne reg)
    erw [show h = _ from rfl,Scheme.IdealSheafData.comap_comp,Cartier.pullSpec,source_at,cen,gen,
      Ideal.span_insert,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,
      Set.image_singleton,sup_eq_left,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨_,(rel_zero u v).symm⟩
  obtain ⟨l,hl,_⟩ := c.universal h (.inr ci)
  refine ⟨_,(bad_finite gen b nb).image (fun z => l z),?_⟩
  intro y f lf along div rf mem
  obtain ⟨t,ht⟩ := div
  let r := toChart f t ht.symm
  have same : spMap r ≫ l = Y.fromSpecStalk y := by
    have cr : IsEffectiveCartier (I.comap (Y.fromSpecStalk y ≫ g)) := by
      obtain ⟨e,re,ge⟩ := Division.generator _ c.cartier y
      apply cartier_of_source _ e re
      erw [Scheme.IdealSheafData.comap_comp,source_at,ge]
    apply (c.universal _ (.inr cr)).unique _ rfl
    rw [Category.assoc,hl,← along]
    have q : spMap r ≫ spMap i = spMap f := by
      rw [spMap,spMap,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (toChart_incl f t ht.symm))
    rw [show h = _ from rfl,← Category.assoc,q]
  refine ⟨PrimeSpectrum.comap r (closedPoint (O y)),⟨?_,?_⟩,?_⟩
  · change r (incl u v u) ∈ maximalIdeal (O y)
    rw [show r (incl u v u) = f u from DFunLike.congr_fun (toChart_incl f t ht.symm) u]
    exact (show u ∈ (maximalIdeal (O y)).comap f by
      rw [maximalIdeal_comap,gen]; exact Ideal.subset_span (by simp))
  · exact detects f t ht.symm b hb rf _ le_rfl mem
  · change (spMap r ≫ l) (closedPoint (O y)) = y
    erw [same,Scheme.fromSpecStalk_closedPoint]

variable {f : BinaryPolynomial} {x : State f} {a : Centre x}
namespace Next
variable (N : Next a)

theorem membership (z : N.G.X) (hz : z ∈ N.Z.support) : idealAt N.Z z ≤ maximalIdeal (O z) := by
  refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
  intro r hr
  have p := (Scheme.IdealSheafData.mem_support_iff.mp hz) U
  have u := (N.G.X.mem_zeroLocus_iff _ _).mp p r hr
  exact fun hu => u ((N.G.X.mem_basicOpen r _ hU).mpr hu)

theorem above (z : N.G.X) (hz : N.g z = a.pt) :
    ∃ r : O a.pt →+* O z, IsLocalHom r ∧
      spMap r ≫ x.G.X.fromSpecStalk a.pt = N.G.X.fromSpecStalk z ≫ N.g ∧
      (maximalIdeal (O a.pt)).map r = Division.exc a N.g z ∧
      Ideal.map r (idealAt x.Z a.pt) = Division.original (x := x) N.g z := by
  have ex (p : x.G.X) (h : N.g z = p) :
      ∃ r : O p →+* O z, IsLocalHom r ∧
        spMap r ≫ x.G.X.fromSpecStalk p = N.G.X.fromSpecStalk z ≫ N.g ∧
        (idealAt (vanishing {a.pt}) p).map r = Division.exc a N.g z ∧
        Ideal.map r (idealAt x.Z p) = Division.original (x := x) N.g z := by
    subst p
    exact ⟨(N.g.stalkMap z).hom,inferInstance,Scheme.SpecMap_stalkMap_fromSpecStalk N.g,
      (pull_eq _ _ _).symm,rfl⟩
  rw [← Division.atClosed _ (x.closed a.pt a.mem)]
  exact ex a.pt hz

theorem small : N.exceptional.Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨u,v,gen,_,_⟩ := parameters a
  obtain ⟨w,hw,sharp⟩ := Set.not_subset.mp a.sharp
  have cen := Division.atClosed _ (x.closed a.pt a.mem)
  have dim := Point.dimension a
  obtain ⟨U,fu,htu⟩ := candidates N.generic a.pt cen dim gen (a.order hw) sharp
  obtain ⟨V,fv,htv⟩ := candidates N.generic a.pt cen dim (gen.trans Ideal.span_pair_comm) (a.order hw) sharp
  refine (fu.union fv).subset ?_
  intro z hz
  obtain ⟨r,lr,along,exc,orig⟩ := N.above z hz.2
  obtain ⟨e,_,_,re,ge,_,_,tot⟩ := N.ordered z
  have h := exc.trans ge
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at h
  have mem : r w ∈ Division.exc a N.g z ^ a.k * maximalIdeal (O z) := by
    apply Ideal.mul_mono le_rfl (N.membership z hz.1)
    rw [← tot,← orig]
    exact Ideal.mem_map_of_mem _ hw
  have go {s t : O a.pt} (hh : Ideal.span {r s,r t} = Ideal.span {e}) (dv : r s ∣ r t) :
      r s ∈ (O z)⁰ ∧ r w ∈ Ideal.span {r s} ^ a.k * maximalIdeal (O z) := by
    rw [Ideal.span_insert,sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr dv))] at hh
    obtain ⟨a,ha,ea⟩ := Division.generators re hh.symm
    rw [ge,← hh] at mem
    exact ⟨ea ▸ mul_mem re ha.mem_nonZeroDivisors,mem⟩
  rcases choose_chart u v r re h with d|d
  · exact .inl (htu z r along d (go h d).1 (go h d).2)
  · have m := go (Ideal.span_pair_comm.trans h) d
    exact .inr (htv z r along d m.1 m.2)
end Next
end Successor63
end

/-! ## R27Transfer63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta IsLocalRing
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 400000
variable {S Y : Scheme.{0}} {I : S.IdealSheafData} {g : Y ⟶ S}

theorem chart_at {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [IsDomain A] [IsNoetherianRing A] (f : A →+* B)
    (lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : A →+* D) (r : D →+* B)
      [IsLocalHom r], r.comp i = f → (∃ d ∈ D⁰, (maximalIdeal A).map i = Ideal.span {d}) →
      ∃ j : B →+* D, r.comp j = RingHom.id _ ∧ j.comp f = i)
    (dim : ringKrullDim A = 2)
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v})
    (t : B) (ht : f u * t = f v) :
    let k := toChart f t ht
    let _ := k.toAlgebra
    IsLocalization ((maximalIdeal B).comap k).primeCompl B := by
  intro k alg
  let p := (maximalIdeal B).comap k
  have prime : p.IsPrime := Ideal.comap_isPrime _ _
  suffices ∀ (C : Type) [CommRing C] [IsLocalRing C] [Algebra (Chart u v) C]
      [IsLocalization.AtPrime C p], IsLocalization p.primeCompl B from this (Localization.AtPrime p)
  intro C _ _ _ _
  let l := algebraMap (Chart u v) C
  let i := l.comp (incl u v)
  have hu (z : p.primeCompl) : IsUnit (k z.val) := by
    by_contra h
    exact z.property h
  let r : C →+* B := IsLocalization.lift hu
  have eq (x : Chart u v) : r (l x) = k x := IsLocalization.lift_eq hu x
  have h : r.comp l = k := RingHom.ext eq
  have loc : IsLocalHom r := by
    apply ((local_hom_TFAE r).out 1 3).mpr
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p C,Ideal.map_map]
    change Ideal.map (r.comp l) p ≤ _
    rw [h,Ideal.map_le_iff_le_comap]
  have ov : r.comp i = f := by
    rw [show i = _ from rfl,← RingHom.comp_assoc,h]
    exact toChart_incl _ t ht
  obtain ⟨nu,reg⟩ := regular_pair dim gen
  have re : i u ∈ C⁰ := IsLocalization.nonZeroDivisors_le_comap p.primeCompl C (chart_regular nu reg)
  have im : Ideal.map i (maximalIdeal A) = Ideal.span {i u} := by
    rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      Ideal.span_pair_eq_span_left_iff_dvd]
    exact ⟨l (Ideal.Quotient.mk (rel u v) Polynomial.X),by
      change l (incl u v v) = l (incl u v u) * l _
      rw [← map_mul,rel_zero]⟩
  obtain ⟨j,hj,ji⟩ := lift i r ov ⟨_,re,im⟩
  have jk (b : Chart u v) : j (k b) = l b := by
    obtain ⟨n,a,_,ea⟩ := clear_chart gen b
    have K (z : A) : j (k (incl u v z)) = i z :=
      (congrArg j (DFunLike.congr_fun (toChart_incl _ t ht) z)).trans (DFunLike.congr_fun ji z)
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem re n)).mp
    have e := congrArg j (congrArg k ea)
    rw [map_mul,map_pow,map_mul,map_pow,K,K] at e
    rw [e]
    exact (congrArg l ea).symm.trans (by rw [map_mul,map_pow]; rfl)
  refine ⟨⟨hu,?_,?_⟩⟩
  · intro b
    obtain ⟨z,hz⟩ := IsLocalization.surj p.primeCompl (j b)
    have a := congrArg r hz
    change r (j b * l z.2) = r (l z.1) at a
    rw [map_mul,eq,eq,show r (j b) = b from DFunLike.congr_fun hj b] at a
    exact ⟨z,a⟩
  · intro x z hx
    apply IsLocalization.exists_of_eq (S := C)
    exact (jk x).symm.trans ((congrArg j hx).trans (jk z))
end Successor63
end

/-! ## R27Branches63 -/
noncomputable section
namespace Successor63
open Polynomial IsLocalRing
set_option maxHeartbeats 1200000
variable {A : Type} [CommRing A] [IsLocalRing A] {u v : A}

theorem fibre_map (gen : maximalIdeal A = Ideal.span {u,v}) :
    ∃ w : Chart u v →+* (ResidueField A)[X], Function.Surjective w ∧
      RingHom.ker w = Ideal.span {incl u v u} ∧ w (Ideal.Quotient.mk (rel u v) X) = X ∧
      ∀ a, w (incl u v a) = C (residue A a) := by
  have hu : residue A u = 0 := by rw [residue_eq_zero_iff,gen]; exact Ideal.subset_span (by simp)
  have hv : residue A v = 0 := by rw [residue_eq_zero_iff,gen]; exact Ideal.subset_span (by simp)
  let j := Ideal.Quotient.mk (rel u v)
  let h := mapRingHom (residue A)
  let w := Ideal.Quotient.lift (rel u v) h (by
    change rel u v ≤ RingHom.ker _
    rw [rel,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,relation]
    simp [h,hu,hv])
  have eq (p : A[X]) : w (j p) = h p := Ideal.Quotient.lift_mk _ _ _
  have sur : Function.Surjective w := by
    intro z
    obtain ⟨p,hp⟩ := Polynomial.map_surjective (residue A) residue_surjective z
    exact ⟨j p,(eq _).trans hp⟩
  refine ⟨w,sur,le_antisymm ?_ ?_,(eq X).trans (Polynomial.map_X _),
    fun a => (eq (C a)).trans (Polynomial.map_C ..)⟩
  · obtain ⟨s,_,e⟩ := exceptional_poly gen
    intro z hz
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hp : h p = 0 := (eq p).symm.trans hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (DFunLike.congr_fun e p).symm.trans ((congrArg s hp).trans (map_zero _))
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact (eq (C u)).trans (by simp [h,hu])

theorem prime_pair (gen : maximalIdeal A = Ideal.span {u,v})
    (P : Ideal (Chart u v)) [P.IsPrime] (hu : incl u v u ∈ P) :
    (Ideal.span {incl u v u}).IsPrime ∧
    Ideal.Quotient.mk (rel u v) X ∉ Ideal.span {incl u v u} ∧
    (∃ b, P = Ideal.span {incl u v u,b}) ∧
    (Ideal.Quotient.mk (rel u v) X ∈ P →
      P = Ideal.span {incl u v u,Ideal.Quotient.mk (rel u v) X}) := by
  obtain ⟨w,sur,ker,xt,_⟩ := fibre_map gen
  have le : RingHom.ker w ≤ P := by rw [ker,Ideal.span_singleton_le_iff_mem]; exact hu
  have lift (b : Chart u v) (eq : P.map w = Ideal.span {w b}) :
      P = Ideal.span {incl u v u,b} := by
    have a : P.map w = Ideal.map w (Ideal.span {b}) := by
      rw [Ideal.map_span,Set.image_singleton,eq]
    have h := congrArg (Ideal.comap w) a
    rw [Ideal.comap_map_of_surjective w sur,Ideal.comap_map_of_surjective w sur] at h
    change P ⊔ RingHom.ker w = Ideal.span {b} ⊔ RingHom.ker w at h
    rwa [sup_eq_left.mpr le,ker,sup_comm,← Ideal.span_insert] at h
  refine ⟨ker ▸ RingHom.ker_isPrime w,?_,?_,?_⟩
  · rw [← ker,RingHom.mem_ker,xt]; exact X_ne_zero
  · obtain ⟨r,hr⟩ := (Submodule.isPrincipal_iff _).mp (IsPrincipalIdealRing.principal (P.map w))
    obtain ⟨b,rfl⟩ := sur r
    exact ⟨b,lift b hr⟩
  intro h
  apply lift
  have proper : (P.map w).IsPrime := Ideal.map_isPrime_of_surjective sur le
  have mem := Ideal.mem_map_of_mem w h
  rw [xt] at mem ⊢
  have pr : (Ideal.span {(X : (ResidueField A)[X])}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr irreducible_X.prime
  exact ((pr.isMaximal (by rw [Ne,Ideal.span_singleton_eq_bot]; exact X_ne_zero)).eq_of_le
    proper.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr mem)).symm
end Successor63
end

/-! ## R27Crossing63 -/
noncomputable section
namespace Successor63
open IsLocalRing
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
set_option maxHeartbeats 1000000

open OAI.NumberTheory.Vojta

theorem pure {v : A} (gen : maximalIdeal A = Ideal.span {v}) {x : A} (hx : x ≠ 0) :
    ∃ (n : ℕ) (b : A), IsUnit b ∧ x = v^n*b := by
  classical
  have ex : ∃ n : ℕ, x ∉ maximalIdeal A ^ (n+1) := by
    by_contra! hn
    apply hx
    rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
      (maximalIdeal.isMaximal A).ne_top,Submodule.mem_iInf]
    rintro (_|n)
    · simp
    exact hn n
  let n := Nat.find ex
  have m : x ∈ maximalIdeal A ^ n := by
    cases e : n with
    | zero => simp
    | succ k => exact not_not.mp (Nat.find_min ex (show k < n by omega))
  rw [gen,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at m
  obtain ⟨b,hb⟩ := m
  have ub : IsUnit b := by
    by_contra bad
    have t : v^n ∈ maximalIdeal A ^ n := by
      rw [gen,Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _)
    apply Nat.find_spec ex
    change x ∈ maximalIdeal A ^ (n+1)
    rw [hb,pow_succ]
    exact Ideal.mul_mem_mul t bad
  exact ⟨n,b,ub,hb⟩

theorem branch_prime (dim : ringKrullDim A = 2) {u v : A}
    (gen : maximalIdeal A = Ideal.span {u,v}) : (Ideal.span {u}).IsPrime := by
  have ne := not_power dim gen
  let I := Ideal.span {u}
  have proper : I ≠ ⊤ := (lt_of_le_of_lt (show I ≤ maximalIdeal A by
    rw [gen]; exact Ideal.span_mono (by simp)) (maximalIdeal.isMaximal A).lt_top).ne
  let B := A ⧸ I
  let q := Ideal.Quotient.mk I
  have nt : Nontrivial B := (Ideal.Quotient.nontrivial_iff).mpr proper
  have loc := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have lh : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have mg : maximalIdeal B = Ideal.span {q v} := by
    rw [← Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective (maximalIdeal B),
      maximalIdeal_comap q,gen,Ideal.span_insert,Ideal.map_sup,
      show Ideal.map q (Ideal.span {u}) = ⊥ from Ideal.map_quotient_self I,bot_sup_eq,Ideal.map_span,Set.image_singleton]
  have nz (n : ℕ) : (q v)^n ≠ 0 := by
    rw [← map_pow]
    exact fun h => ne n (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  apply Ideal.isPrime_iff.mpr
  refine ⟨proper,?_⟩
  intro a b hab
  by_contra! bad
  obtain ⟨n,c,hc,ec⟩ := pure mg (show q a ≠ 0 from fun h => bad.1 (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨m,d,hd,ed⟩ := pure mg (show q b ≠ 0 from fun h => bad.2 (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have z : q a * q b = 0 := by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hab
  rw [ec,ed,mul_mul_mul_comm,← pow_add] at z
  exact nz (n+m) ((hc.mul hd).mul_left_eq_zero.mp z)

variable [IsDomain A] {e t : A}

theorem cross_one (ne : e ≠ 0) (gen : maximalIdeal A = Ideal.span {e}) :
    Crossing (Ideal.span {e}) := by
  have hi : (maximalIdeal A).height ≤ 1 := by
    apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {e})
    rw [← gen,Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have lt : ⊥ < maximalIdeal A := bot_lt_iff_ne_bot.mpr (by rw [gen,Ne,Ideal.span_singleton_eq_bot]; exact ne)
  have lo := Ideal.height_add_one_le_of_lt_of_isPrime lt
  rw [Ideal.height_bot,zero_add] at lo
  refine ⟨Fin 1,inferInstance,fun _ => e,Function.injective_of_subsingleton _,?_,?_,
    1,id,Function.injective_id,?_⟩
  · simp [gen]
  · rw [← maximalIdeal_height_eq_ringKrullDim,le_antisymm hi lo]; norm_num
  · rw [Fin.prod_univ_one]

theorem cross_two (ne : e ≠ 0) (pr : (Ideal.span {e}).IsPrime)
    (gen : maximalIdeal A = Ideal.span {e,t}) (out : t ∉ Ideal.span {e}) :
    Crossing (Ideal.span {e}) ∧ Crossing (Ideal.span {e*t}) ∧
      (Ideal.span {e*t}).radical = Ideal.span {e*t} := by
  have et : e ≠ t := fun h => out (h ▸ Ideal.subset_span (Set.mem_singleton _))
  have lt : ⊥ < Ideal.span {e} := bot_lt_iff_ne_bot.mpr (by rw [Ne,Ideal.span_singleton_eq_bot]; exact ne)
  have lt' : Ideal.span {e} < maximalIdeal A := by
    rw [gen]
    exact lt_of_le_of_ne (Ideal.span_mono (by simp)) (fun h => out (h.symm ▸ Ideal.subset_span (by simp)))
  have lo := Ideal.height_add_one_le_of_lt_of_isPrime lt
  rw [Ideal.height_bot,zero_add] at lo
  have up := Ideal.height_le_ncard_of_mem_minimalPrimes_span (s := {e,t}) (p := maximalIdeal A)
    (by simp) (by rw [← gen,Ideal.minimalPrimes_eq_subsingleton_self]; exact Set.mem_singleton _)
  rw [Set.ncard_pair et] at up
  have ht : (maximalIdeal A).height = 2 := le_antisymm (by simpa using up)
    (by simpa only [one_add_one_eq_two] using (add_le_add_left lo 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt'))
  have dim : ringKrullDim A = 2 := by rw [← maximalIdeal_height_eq_ringKrullDim,ht]; rfl
  let z : Fin 2 → A := ![e,t]
  have inj : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z,et,Ne.symm et]
  have g : maximalIdeal A = Ideal.span (Set.range z) := by
    rw [gen]
    congr 1
    ext x
    constructor
    · rintro (rfl|h)
      · exact ⟨0,rfl⟩
      exact ⟨1,h.symm⟩
    rintro ⟨i,rfl⟩
    fin_cases i <;> simp [z]
  have d : ringKrullDim A = (Nat.card (Fin 2) : WithBot ℕ∞) := by rw [dim]; norm_num
  refine ⟨⟨Fin 2,inferInstance,z,inj,g,d,1,fun _ => 0,Function.injective_of_subsingleton _,?_⟩,
    ⟨Fin 2,inferInstance,z,inj,g,d,2,id,Function.injective_id,?_⟩,?_⟩
  · rw [Fin.prod_univ_one]; rfl
  · rw [Fin.prod_univ_two]; rfl
  have pt := branch_prime dim (gen.trans Ideal.span_pair_comm)
  rw [← Ideal.span_singleton_mul_span_singleton,Ideal.radical_mul,pr.radical,pt.radical]
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro b hb
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hb.2
  have h : t*c ∈ Ideal.span {e} := hc ▸ hb.1
  rw [hc,mul_comm t]
  exact Ideal.mul_mem_mul ((pr.mem_or_mem h).resolve_left out) (Ideal.subset_span (Set.mem_singleton _))
end Successor63
end

/-! ## R27BranchLocal63 -/
noncomputable section
namespace Successor63
open OAI.NumberTheory.Vojta IsLocalRing Polynomial
set_option maxHeartbeats 1100000
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] [IsDomain B] {u v : A}

theorem local_branches (gen : maximalIdeal A = Ideal.span {u,v}) (f : A →+* B) [IsLocalHom f]
    (t : B) (ht : f u * t = f v) (ne : f u ≠ 0)
    (loc : let k := toChart f t ht
           let _ := k.toAlgebra
           IsLocalization ((maximalIdeal B).comap k).primeCompl B) :
    Crossing (Ideal.span {f u}) ∧ (Ideal.span {f u}).IsPrime ∧
      (¬ IsUnit t → Crossing (Ideal.span {f u * t}) ∧
      (Ideal.span {f u * t}).radical = Ideal.span {f u * t}) := by
  let k := toChart f t ht
  let _ := k.toAlgebra
  let P := (maximalIdeal B).comap k
  have pr : P.IsPrime := Ideal.comap_isPrime _ _
  have loc' : IsLocalization P.primeCompl B := loc
  let e := incl u v u
  let w := Ideal.Quotient.mk (rel u v) X
  have ke : k e = f u := DFunLike.congr_fun (toChart_incl f t ht) u
  have kw : k w = t := by simp [k,w,toChart]
  have mem : e ∈ P := by
    change k e ∈ maximalIdeal B
    rw [ke]
    change u ∈ (maximalIdeal B).comap f
    rw [maximalIdeal_comap,gen]; exact Ideal.subset_span (by simp)
  obtain ⟨pe,out,⟨b,hb⟩,ifw⟩ := prime_pair gen P mem
  have hd : Disjoint (P.primeCompl : Set (Chart u v)) (Ideal.span {e} : Set (Chart u v)) := by
    apply Set.disjoint_left.mpr
    exact fun _ hp he => hp ((Ideal.span_singleton_le_iff_mem P).mpr mem he)
  have eq : Ideal.map (algebraMap (Chart u v) B) (Ideal.span {e}) = Ideal.span {f u} := by
    change Ideal.map k _ = _
    rw [Ideal.map_span,Set.image_singleton,ke]
  have prime : (Ideal.span {f u}).IsPrime := eq ▸
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl B _ pe hd
  have mg (z : Chart u v) (hz : P = Ideal.span {e,z}) : maximalIdeal B = Ideal.span {f u,k z} := by
    have h : Ideal.map k P = maximalIdeal B := IsLocalization.map_under P.primeCompl B (maximalIdeal B)
    rw [← h,hz,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,ke]
  refine ⟨?_,prime,?_⟩
  · by_cases h : k b ∈ Ideal.span {f u}
    · exact cross_one ne ((mg b hb).trans (Ideal.span_pair_eq_span_left_iff_dvd.mpr (Ideal.mem_span_singleton.mp h)))
    exact (cross_two ne prime (mg b hb) h).1
  intro nt
  have mw : w ∈ P := by change k w ∈ maximalIdeal B; rw [kw]; exact nt
  have m := mg w (ifw mw)
  rw [kw] at m
  apply (cross_two ne prime m _).2
  intro bad
  apply out
  have h := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl B pe hd
  rw [eq] at h
  rw [← h]
  change k w ∈ Ideal.span {f u}
  rw [kw]; exact bad
end Successor63
end

/-! ## R27BoundaryLocal63 -/
noncomputable section
namespace Successor63
open OAI.NumberTheory.Vojta IsLocalRing
open scoped nonZeroDivisors
set_option maxHeartbeats 850000
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] [IsDomain B] [IsDomain A] [IsNoetherianRing A] {u v : A}

def Pattern (D : Ideal A) (u v : A) :=
  D = Ideal.span {u} ∨ D = Ideal.span {v} ∨ D = Ideal.span {u*v}

theorem on_patch (gen : maximalIdeal A = Ideal.span {u,v}) (f : A →+* B) [IsLocalHom f]
    (lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : A →+* D) (r : D →+* B)
      [IsLocalHom r], r.comp i = f → (∃ d ∈ D⁰, (maximalIdeal A).map i = Ideal.span {d}) →
      ∃ j : B →+* D, r.comp j = RingHom.id _ ∧ j.comp f = i)
    (dim : ringKrullDim A = 2) (div : f u ∣ f v)
    (reg : ∃ e ∈ B⁰, Ideal.map f (maximalIdeal A) = Ideal.span {e})
    {D : Ideal A} (bd : Pattern D u v) :
    Crossing (D.map f).radical := by
  obtain ⟨e,re,he⟩ := reg
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    Ideal.span_pair_eq_span_left_iff_dvd.mpr div] at he
  have ne : f u ≠ 0 := by
    intro hz
    rw [hz,Ideal.span_singleton_eq_bot.mpr rfl] at he
    exact nonZeroDivisors.ne_zero re (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨t,ht⟩ := div
  obtain ⟨one,pr,two⟩ := local_branches gen f t ht.symm ne (chart_at f lift dim gen t ht.symm)
  have c : Crossing (Ideal.span {f u*t}).radical := by
    by_cases h : IsUnit t
    · rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr h,
        Ideal.mul_top,pr.radical]
      exact one
    rw [(two h).2]; exact (two h).1
  rcases bd with h|h|h
  · rw [h,Ideal.map_span,Set.image_singleton,pr.radical]; exact one
  · rw [h,Ideal.map_span,Set.image_singleton,ht]; exact c
  rw [h,Ideal.map_span,Set.image_singleton,map_mul,ht,← mul_assoc,← pow_two,
    ← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow,
    Ideal.radical_mul,Ideal.radical_pow _ (by decide : 2 ≠ 0)]
  rw [← Ideal.radical_mul,Ideal.span_singleton_mul_span_singleton]
  exact c
end Successor63
end

/-! ## R27Transport63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62 IsLocalRing
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral Base.openPlane
set_option maxHeartbeats 340000
variable {S : Scheme.{0}} {f : BinaryPolynomial} {x : State f} {a : Centre x}

theorem radical_stalk (I : S.IdealSheafData) (z : S) :
    idealAt I.radical z = (idealAt I z).radical := by
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : S.Opens) from trivial)
  let V : S.affineOpens := ⟨U,hU⟩
  rw [idealAt_affine _ _ V hz,idealAt_affine I _ V hz,Scheme.IdealSheafData.radical_ideal]
  let _ := (S.presheaf.germ U z hz).hom.toAlgebra
  have loc := hU.isLocalization_stalk ⟨z,hz⟩
  exact IsLocalization.map_radical (hU.primeIdealOf ⟨z,hz⟩).asIdeal.primeCompl (O z) _

abbrev entry (G : IntegralPlane) : sp BinaryPolynomial ⟶ G.X := G.base.ι

local instance entryOpen (G : IntegralPlane) : IsOpenImmersion (entry G) := G.base.openPlane

theorem boundary_support (G : IntegralPlane) :
    ((vanishing (Set.range (entry G))ᶜ).support : Set G.X) = (Set.range (entry G))ᶜ := by
  rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure]
  exact (entry G).isOpenEmbedding.isOpen_range.isClosed_compl.closure_eq

theorem boundary_rad (G : IntegralPlane) (z : G.X) :
    (idealAt (vanishing (Set.range (entry G))ᶜ) z).radical =
    idealAt (vanishing (Set.range (entry G))ᶜ) z := by
  rw [← radical_stalk,← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 2

theorem boundary_pull (N : Next a) (z : N.G.X) :
    idealAt (vanishing (Set.range (entry N.G))ᶜ) z =
      (Ideal.map (N.g.stalkMap z).hom (idealAt (vanishing (Set.range (entry x.G))ᶜ) (N.g z))).radical := by
  rw [← pull_eq,← radical_stalk,← Scheme.IdealSheafData.vanishingIdeal_support]
  apply congrArg (fun W : TopologicalSpace.Closeds N.G.X => idealAt (Scheme.IdealSheafData.vanishingIdeal W) z)
  rw [Scheme.IdealSheafData.support_comap]
  apply SetLike.coe_injective
  change closure (Set.range (entry N.G))ᶜ =
    N.g ⁻¹' ((vanishing (Set.range (entry x.G))ᶜ).support : Set x.G.X)
  rw [boundary_support,(entry N.G).isOpenEmbedding.isOpen_range.isClosed_compl.closure_eq,
    Set.preimage_compl]
  apply congrArg (fun s : Set N.G.X => sᶜ)
  ext t
  constructor
  · rintro ⟨w,rfl⟩
    have h : entry N.G ≫ N.g = entry x.G := N.plane.w.symm.trans (Category.id_comp _)
    exact ⟨w,(congrArg (fun j : sp BinaryPolynomial ⟶ x.G.X => j w) h.symm).trans
      (Scheme.Hom.comp_apply _ _ _)⟩
  rintro ⟨w,h⟩
  obtain ⟨p,_,hp⟩ := Scheme.exists_preimage_of_isPullback N.plane w t h
  exact ⟨p,hp⟩

theorem transfer {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) (D : Ideal A) (rad : D.radical = D) (h : Crossing D) :
    Crossing (Ideal.map e.toRingHom D).radical := by
  have loc : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have ker := (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective
  rw [← Ideal.map_radical_of_surjective e.surjective (by rw [ker]; exact bot_le),rad]
  obtain ⟨ι,fin,z,inj,gen,dim,n,i,ii,d⟩ := h
  refine ⟨ι,fin,e ∘ z,e.injective.comp inj,?_,(ringKrullDim_eq_of_ringEquiv e).symm.trans dim,n,i,ii,?_⟩
  · rw [Set.range_comp,← Ideal.map_span e,← gen,← maximalIdeal_comap e.toRingHom]
    exact (Ideal.map_comap_eq_self_of_equiv e _).symm
  · rw [d,Ideal.map_span,Set.image_singleton,map_prod]; rfl

theorem adapted (a : Centre x) :
    ∃ u v : O a.pt, maximalIdeal (O a.pt) = Ideal.span {u,v} ∧
      Pattern (idealAt (vanishing (Set.range (entry x.G))ᶜ) a.pt) u v := by
  obtain ⟨z,_,gen,⟨n,i,ii,d⟩,_⟩ := Point.system a
  change idealAt (vanishing (Set.range (entry x.G))ᶜ) a.pt = Ideal.span {∏ j, z (i j)} at d
  refine ⟨z 0,z 1,gen.trans ?_,?_⟩
  · congr 1
    ext r
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    rintro (rfl|hr)
    · exact ⟨0,rfl⟩
    exact ⟨1,hr.symm⟩
  have bound := Fintype.card_le_of_injective i ii
  simp only [Fintype.card_fin] at bound
  interval_cases n
  · have mem : a.pt ∈ (vanishing (Set.range (entry x.G))ᶜ).support := by
      change a.pt ∈ ((vanishing (Set.range (entry x.G))ᶜ).support : Set x.G.X)
      rw [boundary_support]
      exact x.infinity _ a.mem
    have le : idealAt (vanishing (Set.range (entry x.G))ᶜ) a.pt ≤ maximalIdeal (O a.pt) := by
      refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
      intro r hr
      have q := (Scheme.IdealSheafData.mem_support_iff.mp mem) U
      have u := (x.G.X.mem_zeroLocus_iff _ _).mp q r hr
      exact fun hu => u ((x.G.X.mem_basicOpen r _ hU).mpr hu)
    rw [d,Fin.prod_univ_zero,Ideal.span_singleton_one] at le
    exact ((maximalIdeal.isMaximal _).ne_top (top_unique le)).elim
  · rw [Fin.prod_univ_one] at d
    have h : i 0 = 0 ∨ i 0 = 1 := by omega
    rcases h with h|h
    · exact .inl (by simpa [h] using d)
    exact .inr (.inl (by simpa [h] using d))
  · right; right
    rw [d]
    exact congrArg (fun b => Ideal.span {b}) (((Equiv.ofBijective i
      (Finite.injective_iff_bijective.mp ii)).prod_comp z).trans (Fin.prod_univ_two _))
end Successor63
end

/-! ## R27BoundaryDone63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62 IsLocalRing
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral Base.openPlane
set_option maxHeartbeats 350000
variable {f : BinaryPolynomial} {x : State f} {a : Centre x}

theorem both_patches {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsDomain A] [IsNoetherianRing B] [IsDomain B]
    (r : A →+* B) [IsLocalHom r] (dim : ringKrullDim A = 2)
    (lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : A →+* D) (s : D →+* B)
      [IsLocalHom s], s.comp i = r → (∃ d ∈ D⁰, (maximalIdeal A).map i = Ideal.span {d}) →
      ∃ j : B →+* D, s.comp j = RingHom.id _ ∧ j.comp r = i)
    (reg : ∃ e ∈ B⁰, Ideal.map r (maximalIdeal A) = Ideal.span {e})
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v}) {D : Ideal A} (bd : Pattern D u v) :
    Crossing (D.map r).radical := by
  have existsReg := reg
  obtain ⟨e,he,g⟩ := existsReg
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at g
  rcases choose_chart u v r he g with h|h
  · exact on_patch gen r lift dim h reg bd
  apply on_patch (gen.trans Ideal.span_pair_comm) r lift dim h reg
  unfold Pattern at bd ⊢
  rw [mul_comm v u]
  tauto

theorem Next.boundary (N : Next a) : HasSimpleNormalCrossings (vanishing (Set.range (entry N.G))ᶜ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  have := LocallyOfFiniteType.isLocallyNoetherian N.G.π
  intro z
  rw [boundary_pull]
  let r := (N.g.stalkMap z).hom
  let I := vanishing ({a.pt} : Set x.G.X)
  by_cases hz : N.g z = a.pt
  swap
  · have out : idealAt I (N.g z) = ⊤ := by
      apply offSupport
      change N.g z ∉ ((vanishing {a.pt}).support : Set x.G.X)
      rw [Successor.centreSupport a]
      exact hz
    obtain ⟨j,hj,ji⟩ := retract N.generic z (RingHom.id _) r (RingHom.comp_id _) (by
      refine ⟨1,one_mem _,?_⟩
      rw [out,Ideal.map_top,Ideal.span_singleton_one])
    let e : O (N.g z) ≃+* O z := RingEquiv.ofBijective r
      ⟨Function.LeftInverse.injective (g := j) (fun b => DFunLike.congr_fun ji b),
        fun b => ⟨j b,DFunLike.congr_fun hj b⟩⟩
    exact transfer e _ (boundary_rad x.G (N.g z)) (x.snc (N.g z))
  have cen : idealAt I (N.g z) = maximalIdeal (O (N.g z)) := by
    rw [hz]; exact Division.atClosed _ (x.closed _ a.mem)
  have dim : ringKrullDim (O (N.g z)) = 2 := by rw [hz]; exact Point.dimension a
  have ad : ∃ u v : O (N.g z), maximalIdeal (O (N.g z)) = Ideal.span {u,v} ∧
      Pattern (idealAt (vanishing (Set.range (entry x.G))ᶜ) (N.g z)) u v := by
    rw [hz]; exact adapted a
  obtain ⟨u,v,gen,bd⟩ := ad
  have reg : ∃ e ∈ (O z)⁰, Ideal.map r (maximalIdeal (O (N.g z))) = Ideal.span {e} := by
    unfold r
    rw [← cen,← pull_eq]; exact Division.generator _ N.generic.cartier z
  have lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : O (N.g z) →+* D) (s : D →+* O z)
      [IsLocalHom s], s.comp i = r → (∃ d ∈ D⁰, (maximalIdeal (O (N.g z))).map i = Ideal.span {d}) →
      ∃ j : O z →+* D, s.comp j = RingHom.id _ ∧ j.comp r = i := by
    intro D _ _ i s _ h h'
    exact retract N.generic z i s h (by rw [cen]; exact h')
  exact both_patches r dim lift reg gen bd
end Successor63
end

/-! ## R27Apply63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.proper IntegralPlane.integral
  FiniteRing.ring FiniteRing.alg FiniteRing.fin Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 1800000
variable {f : BinaryPolynomial} {x : State f} {a : Centre x}

def Next.model (N : Next a) := N.state N.boundary N.small

def Next.move (N : Next a) : Modification a N.model :=
  N.modification N.boundary N.small

open scoped nonZeroDivisors
open Origin62.Residue

theorem Next.precision (N : Next a) :
    ∃ L : ℕ, a.k ≤ L ∧ M a ^ L ≤ I a ∧
      ∀ z ∈ N.exceptional, ∀ e : O z, e ∈ (O z)⁰ → Division.exc a N.g z = Ideal.span {e} →
        Origin62.Jets.cut e (L-a.k) ≤ idealAt N.Z z ∧
        ∀ t : O z ⧸ Origin62.Jets.cut e (L+1), t ∈ Origin62.Jets.image e (L+1) (idealAt N.Z z) ↔
          Origin62.Jets.trunc e (L+1) e ^ a.k * t ∈ Origin62.Jets.image e (L+1) (Division.original (x := x) N.g z) := by
  obtain ⟨L,le,cut⟩ := actualCut a
  refine ⟨L,le,cut,?_⟩
  intro z hz e re ge
  obtain ⟨r,_,_,ex,ori⟩ := N.above z hz.2
  obtain ⟨_,_,_,_,_,_,_,tot⟩ := N.ordered z
  have h : (M a ^ L).map r ≤ (I a).map r := Ideal.map_mono cut
  rw [Ideal.map_pow,ex,ge,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,ori] at h
  rw [ge,Ideal.span_singleton_pow] at tot
  rw [tot] at h ⊢
  exact ⟨Origin62.Jets.lower re le h,Origin62.Jets.detect re le h⟩
end Successor63
end

/-! ## R27Truncation63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60
set_option maxHeartbeats 650000
variable {A R : Type} [CommRing A] [CommRing R] {u v : A} {d : ℕ} {a : R}

abbrev corner (u v : A) (d : ℕ) := Ideal.span {u,v} ^ d
abbrev pack (u v : A) (d : ℕ) := Ideal.Quotient.mk (corner u v d)
abbrev side (u : A) (d : ℕ) := Origin62.Jets.trunc u d
abbrev ind (u v : A) := Ideal.Quotient.mk (rel u v) X

theorem descend {B : Type} [CommRing B] (f : A →+* B) (t : B) (h : f u * t = f v) (d : ℕ) :
    ∃ j : (A ⧸ corner u v d) →+* (B ⧸ Origin62.Jets.cut (f u) d),
      j.comp (pack u v d) = (side (f u) d).comp f := by
  have le : corner u v d ≤ RingHom.ker ((side (f u) d).comp f) := by
    rw [← RingHom.comap_ker,side,Origin62.Jets.trunc,Ideal.mk_ker,← Ideal.map_le_iff_le_comap,
      corner,Ideal.map_pow,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      Ideal.span_pair_eq_span_left_iff_dvd.mpr (show f u ∣ f v from ⟨t,h.symm⟩),
      Ideal.span_singleton_pow]
  exact ⟨Ideal.Quotient.lift _ _ le,RingHom.ext fun _ => rfl⟩

theorem truncate {B : Type} [CommRing B] (f : A →+* B) (e : A) (zero : (f e)^d = 0) :
    ∃ j : (A ⧸ Origin62.Jets.cut e d) →+* B, j.comp (side e d) = f := by
  have le : Origin62.Jets.cut e d ≤ RingHom.ker f := by
    rw [Origin62.Jets.cut,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow,zero]
  exact ⟨Ideal.Quotient.lift _ _ le,RingHom.ext fun _ => rfl⟩

theorem side_zero (a : A) (d : ℕ) : (side a d a)^d = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem sides (r : (A ⧸ corner u v d) ≃+* (R[X] ⧸ corner (C a) X d))
    (ru : r (pack u v d u) = pack (C a) X d (C a))
    (rv : r (pack u v d v) = pack (C a) X d X) :
    ∃ s : (Chart u v ⧸ Origin62.Jets.cut (incl u v u) d) ≃+*
           (R[X] ⧸ Origin62.Jets.cut (C a) d),
      s (side (incl u v u) d (incl u v u)) = side (C a) d (C a) ∧
      ∃ j : (R[X] ⧸ corner (C a) X d) →+* (R[X] ⧸ Origin62.Jets.cut (C a) d),
        j.comp (pack (C a) X d) = (side (C a) d).comp (compRingHom (C a * X)) ∧
        j.comp (r.toRingHom.comp (pack u v d)) =
          s.toRingHom.comp ((side (incl u v u) d).comp (incl u v)) := by
  let e := incl u v u
  let T := side e d
  let S := side (C a) d
  let m := compRingHom (C a * X)
  have mc (b : R) : m (C b) = C b := C_comp
  have mx : m X = C a * X := X_comp
  have sj := descend (u := C a) (v := X) m X (by rw [mc,mx]) d
  rw [mc] at sj
  obtain ⟨j,hj⟩ := sj
  obtain ⟨i,hi⟩ := descend (incl u v) _ (rel_zero u v) d
  let f := j.comp (r.toRingHom.comp (pack u v d))
  have jf (p : R[X]) : j (pack (C a) X d p) = S (m p) := DFunLike.congr_fun hj p
  have uf : f u = S (C a) := by
    change j (r _) = _
    rw [ru,jf,mc]
  have vf : f v = S (C a) * S X := by
    change j (r _) = _
    rw [rv,jf,mx,map_mul]
  have eq : f u * S X = f v := by rw [uf,vf]
  let k := toChart f _ eq
  have kc (x : A) : k (incl u v x) = f x := DFunLike.congr_fun (toChart_incl f _ eq) x
  have kx : k (ind u v) = S X := by simp [k,ind,toChart]
  obtain ⟨F,hF⟩ := truncate (d := d) k e (by rw [show e = _ from rfl,kc,uf]; exact side_zero _ _)
  have Fv (b : Chart u v) : F (T b) = k b := DFunLike.congr_fun hF b
  let g := i.comp (r.symm.toRingHom.comp (pack (C a) X d))
  have ig (b : A) : i (pack u v d b) = T (incl u v b) :=
    DFunLike.congr_fun hi b
  have ug : g (C a) = T e := by
    change i (r.symm _) = _
    rw [← ru,r.symm_apply_apply]
    exact DFunLike.congr_fun hi u
  have vg : g X = T (incl u v v) := by
    change i (r.symm _) = _
    rw [← rv,r.symm_apply_apply]
    exact DFunLike.congr_fun hi v
  let l := eval₂RingHom (g.comp C) (T (ind u v))
  have lc (b : R) : l (C b) = g (C b) := eval₂_C ..
  have lx : l X = T (ind u v) := eval₂_X ..
  have lm : l.comp m = g := by
    apply Polynomial.ringHom_ext
    · intro b
      change l (m (C b)) = _
      rw [mc,lc]
    change l (m X) = _
    rw [mx,map_mul,lc,lx,ug,vg,← map_mul,show e * ind u v = _ from rel_zero u v]
  obtain ⟨G,hG⟩ := truncate (d := d) l (C a) (by rw [lc,ug]; exact side_zero _ _)
  have Gv (p : R[X]) : G (S p) = l p := DFunLike.congr_fun hG p
  have gj : G.comp j = i.comp r.symm.toRingHom := by
    apply RingHom.ext
    intro b
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
    change G (j (pack (C a) X d p)) = g p
    rw [jf,Gv]
    exact DFunLike.congr_fun lm p
  have left : Function.LeftInverse G F := by
    have same : G.comp (k.comp (Ideal.Quotient.mk (rel u v))) =
        T.comp (Ideal.Quotient.mk (rel u v)) := by
      apply Polynomial.ringHom_ext
      · intro b
        change G (k (incl u v b)) = T (incl u v b)
        rw [kc]
        change (G.comp j) (r (pack u v d b)) = _
        rw [gj]
        change i (r.symm (r _)) = _
        rw [r.symm_apply_apply]
        exact DFunLike.congr_fun hi b
      change G (k (ind u v)) = T (ind u v)
      rw [kx,Gv,lx]
    intro b
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective c
    exact (congrArg G (Fv _)).trans (DFunLike.congr_fun same p)
  have fi : F.comp i = j.comp r.toRingHom := by
    apply RingHom.ext
    intro b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    change F (i (pack u v d x)) = f x
    rw [ig x,Fv,kc]
  have right : Function.RightInverse G F := by
    have same : F.comp l = S := by
      apply Polynomial.ringHom_ext
      · intro b
        rw [RingHom.comp_apply,lc]
        change (F.comp i) (r.symm (pack (C a) X d (C b))) = _
        rw [fi]
        change j (r (r.symm _)) = _
        rw [r.apply_symm_apply,jf,mc]
      rw [RingHom.comp_apply,lx,Fv,kx]
    intro b
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (congrArg F (Gv _)).trans (DFunLike.congr_fun same p)
  refine ⟨RingEquiv.ofBijective F ⟨left.injective,right.surjective⟩,(Fv _).trans ((kc u).trans uf),
    j,hj,?_⟩
  exact RingHom.ext fun x => ((Fv _).trans (kc x)).symm
end Successor63
end

/-! ## R27Rectangle63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60
set_option maxHeartbeats 950000
variable {A R : Type} [CommRing A] [CommRing R] {u v : A} {k d : ℕ} {a : R}

theorem rectangles {M I : Ideal A} {H : Ideal R[X]}
    (gen : M = Ideal.span {u,v}) (ord : I ≤ M ^ k) (kd : k ≤ d)
    (r : (A ⧸ M ^ d) ≃+* (R[X] ⧸ Ideal.span {C a,(X : R[X])} ^ d))
    (ru : r (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (C a))
    (rv : r (Ideal.Quotient.mk _ v) = Ideal.Quotient.mk _ X)
    (pair : H.map (Ideal.Quotient.mk _) = Ideal.map r.toRingHom (I.map (Ideal.Quotient.mk _))) :
    (Ideal.span {C a,(X : R[X])}).map (Ideal.Quotient.mk _) = Ideal.map r.toRingHom (M.map (Ideal.Quotient.mk _)) ∧
    H ≤ Ideal.span {C a,(X : R[X])} ^ k ∧
    ∃ s : (Chart u v ⧸ Origin62.Jets.cut (incl u v u) d) ≃+*
           (R[X] ⧸ Origin62.Jets.cut (C a) d),
      s (side (incl u v u) d (incl u v u)) = side (C a) d (C a) ∧
      Origin62.Jets.image (C a) d (Ideal.map (compRingHom (C a * X)) H) =
      Ideal.map s.toRingHom (Origin62.Jets.image (incl u v u) d (Ideal.map (incl u v) I)) := by
  have m : (Ideal.span {C a,(X : R[X])}).map (Ideal.Quotient.mk _) =
      Ideal.map r.toRingHom (M.map (Ideal.Quotient.mk _)) := by
    have h : M.map (Ideal.Quotient.mk (M ^ d)) =
        Ideal.map (Ideal.Quotient.mk (M ^ d)) (Ideal.span {u,v}) := congrArg _ gen
    rw [h,Ideal.map_map,Ideal.map_span,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
      Set.image_singleton,Set.image_singleton,RingHom.comp_apply,RingHom.comp_apply]
    exact congrArg Ideal.span (by rw [← ru,← rv]; rfl)
  refine ⟨m,?_,?_⟩
  · have le : H.map (Ideal.Quotient.mk (Ideal.span {C a,(X : R[X])} ^ d)) ≤
        (Ideal.span {C a,(X : R[X])} ^ k).map (Ideal.Quotient.mk (Ideal.span {C a,(X : R[X])} ^ d)) := by
      rw [pair,Ideal.map_pow,m,← Ideal.map_pow,← Ideal.map_pow]
      exact Ideal.map_mono (Ideal.map_mono ord)
    rwa [Ideal.map_le_iff_le_comap,Ideal.comap_map_quotientMk,
      sup_eq_right.mpr (Ideal.pow_le_pow_right kd)] at le
  subst M
  obtain ⟨s,e,j,hj,hs⟩ := sides (u := u) (v := v) (a := a) (d := d) r ru rv
  refine ⟨s,e,?_⟩
  have h := congrArg (Ideal.map j) pair
  change Ideal.map j (Ideal.map (pack (C a) X d) H) =
    Ideal.map j (Ideal.map r.toRingHom (Ideal.map (pack u v d) I)) at h
  rw [Ideal.map_map,Ideal.map_map,Ideal.map_map,hj] at h
  unfold Origin62.Jets.image
  rw [Ideal.map_map,Ideal.map_map,Ideal.map_map]
  exact h.trans (congrArg (fun l => Ideal.map l I) hs)
end Successor63
end

/-! ## R27Comparison63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60 IsLocalRing Origin62
open scoped nonZeroDivisors
set_option maxHeartbeats 850000
section
variable {A : Type} [CommRing A] [IsLocalRing A] {u v : A} {k L : ℕ} {I : Ideal A}

abbrev residualIdeal (I : Ideal A) (u v : A) (k : ℕ) :=
  quotient (Ideal.map (incl u v) I) (Origin62.Jets.cut (incl u v u) k)

theorem chart_ideal (gen : maximalIdeal A = Ideal.span {u,v})
    (ord : I ≤ maximalIdeal A ^ k) (cut : maximalIdeal A ^ L ≤ I) :
    Ideal.map (incl u v) I = Origin62.Jets.undivided (incl u v u) k (residualIdeal I u v k) ∧
      incl u v u ^ L ∈ Origin62.Jets.undivided (incl u v u) k (residualIdeal I u v k) := by
  let i := incl u v
  have m : Ideal.map i (maximalIdeal A) = Ideal.span {i u} := by
    rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      Ideal.span_pair_eq_span_left_iff_dvd]
    exact ⟨_,(rel_zero u v).symm⟩
  have lo : Ideal.map i (maximalIdeal A ^ L) ≤ Ideal.map i I := Ideal.map_mono cut
  have hi : Ideal.map i I ≤ Ideal.map i (maximalIdeal A ^ k) := Ideal.map_mono ord
  rw [Ideal.map_pow,m,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem] at lo
  rw [Ideal.map_pow,m,Ideal.span_singleton_pow] at hi
  suffices h : Ideal.map i I = Ideal.span {i u ^ k} * residualIdeal I u v k from ⟨h,by rw [h] at lo; exact lo⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (hi hx)
    refine Ideal.mem_span_singleton_mul.mpr ⟨b,mem_quotient.mpr ?_,hb.symm⟩
    rw [Origin62.Jets.cut,Ideal.span_singleton_mul_span_singleton,mul_comm,Ideal.span_singleton_le_iff_mem]
    exact hb ▸ hx
  rw [Ideal.span_singleton_mul_le_iff]
  intro x hx
  rw [mul_comm]
  exact Submodule.mem_colon.mp hx _ (Ideal.subset_span (Set.mem_singleton _))

omit [IsLocalRing A] in
theorem jet_bound {B : Type} [CommRing B] (M : Ideal A) (P H : Ideal B)
    (cut : M ^ L ≤ I)
    (r : (A ⧸ M ^ (L+1)) ≃+* (B ⧸ P ^ (L+1)))
    (m : P.map (Ideal.Quotient.mk _) = Ideal.map r.toRingHom (M.map (Ideal.Quotient.mk _)))
    (pair : H.map (Ideal.Quotient.mk _) = Ideal.map r.toRingHom (I.map (Ideal.Quotient.mk _))) :
    P^L ≤ H ⊔ P^(L+1) := by
  have h : (P^L).map (Ideal.Quotient.mk (P^(L+1))) ≤ H.map (Ideal.Quotient.mk _) := by
    rw [Ideal.map_pow,m,pair,← Ideal.map_pow,← Ideal.map_pow]
    exact Ideal.map_mono (Ideal.map_mono cut)
  rw [Ideal.map_le_iff_le_comap,Ideal.comap_map_quotientMk,sup_comm] at h
  exact h

theorem mapped_pair {R : Type} [CommRing R] (e : R) {p z q w : R[X]}
    (a : chart e p = C (e^k) * q) (b : chart e z = C (e^k) * w) :
    Ideal.map (compRingHom (C e * X)) (Ideal.span {p,z}) =
      Origin62.Jets.undivided (C e) k (Ideal.span {q,w}) := by
  have x : compRingHom (C e * X) p = C (e^k) * q := a
  have y : compRingHom (C e * X) z = C (e^k) * w := b
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,x,y,map_pow,Origin62.Jets.undivided,
    Origin62.Jets.cut,Ideal.span_insert q,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,← Ideal.span_insert]

end
end Successor63
end

/-! ## R27JointAux63 -/
noncomputable section
namespace Successor63
open IsLocalRing Origin62
open scoped nonZeroDivisors
set_option maxHeartbeats 600000
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D] [IsLocalRing A]
  {u v : A} {I : Ideal A} {k L : ℕ} {J : Ideal (Chart u v)}

theorem compare_local (gen : maximalIdeal A = Ideal.span {u,v})
    (orig : I.map (incl u v) = Ideal.span {incl u v u ^ k} * J)
    (b : Chart u v →+* B) (reg : b (incl u v u) ∈ B⁰)
    (H : Ideal B) (h : I.map (b.comp (incl u v)) = (Ideal.map (b.comp (incl u v)) (maximalIdeal A)) ^ k * H) :
    Ideal.map b J = H := by
  have gen' : Ideal.map (incl u v) (maximalIdeal A) = Ideal.span {incl u v u} := by
    rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_pair_eq_span_left_iff_dvd]
    exact ⟨_,(rel_zero u v).symm⟩
  rw [← Ideal.map_map,orig,← Ideal.map_map,gen',Ideal.map_mul,Ideal.map_span,Set.image_singleton,
    Ideal.map_span,Set.image_singleton,map_pow,Ideal.span_singleton_pow] at h
  apply_fun (fun J => quotient J (Ideal.span {b (incl u v u)^k})) at h
  rwa [quotient_cancel _ (pow_mem reg k),quotient_cancel _ (pow_mem reg k)] at h

theorem maps_local [IsLocalRing B] (gen : maximalIdeal A = Ideal.span {u,v})
    (b : Chart u v →+* B) (mem : b (incl u v u) ∈ maximalIdeal B) :
    IsLocalHom (b.comp (incl u v)) := by
  apply ((local_hom_TFAE _).out 1 3).mpr
  rw [← Ideal.map_map,gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    Ideal.span_pair_eq_span_left_iff_dvd.mpr (show incl u v u ∣ incl u v v from
      ⟨_,(rel_zero u v).symm⟩),Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
  exact mem

theorem rigid (gen : maximalIdeal A = Ideal.span {u,v}) (b : Chart u v →+* B) (r : B →+* D)
    (d : Chart u v →+* D) (reg : d (incl u v u) ∈ D⁰)
    (h : r.comp (b.comp (incl u v)) = d.comp (incl u v)) : r.comp b = d := by
  apply RingHom.ext
  intro z
  obtain ⟨m,a,_,ha⟩ := clear_chart gen z
  have eq (x : A) : (r.comp b) (incl u v x) = d (incl u v x) := DFunLike.congr_fun h x
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem reg m)).mp
  have e := congrArg (r.comp b) ha
  rw [map_mul,map_pow,eq,eq] at e
  rw [e,← ha,map_mul,map_pow]
end Successor63
end

/-! ## R27Product63 -/
noncomputable section
namespace Successor63
open IsLocalRing
set_option maxHeartbeats 700000
variable {C B : Type} [CommRing C] [CommRing B]

theorem quotient_local (J : Ideal C) (H : Ideal B) (k : C →+* B) (p : PrimeSpectrum (C ⧸ J))
    (h : Ideal.map k J = H)
    (loc : let _ := k.toAlgebra
           IsLocalization (PrimeSpectrum.comap (Ideal.Quotient.mk J) p).asIdeal.primeCompl B) :
    Nonempty ((B ⧸ H) ≃+* Localization.AtPrime p.asIdeal) := by
  let _ := k.toAlgebra
  let q := Ideal.Quotient.mk J
  let P := PrimeSpectrum.comap q p
  have inst : IsLocalization P.asIdeal.primeCompl B := loc
  have sub : J ≤ Ideal.comap k H := Ideal.map_le_iff_le_comap.mp h.le
  let t := Ideal.quotientMap H k sub
  let _ := t.toAlgebra
  have e : Submonoid.map q P.asIdeal.primeCompl = p.asIdeal.primeCompl := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    intro hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y,hx,rfl⟩
  have loc' : IsLocalization p.asIdeal.primeCompl (B ⧸ H) := by
    rw [← e]
    apply IsLocalization.of_surjective P.asIdeal.primeCompl B q Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk H) Ideal.Quotient.mk_surjective (Ideal.quotientMap_comp_mk sub).symm
    rw [Ideal.mk_ker,Ideal.mk_ker,← h]
    exact le_rfl
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl _ _).toRingEquiv⟩

theorem all_factors (J : Ideal C) [IsArtinianRing (C ⧸ J)] {ι : Type}
    (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)]
    (H : ∀ i, Ideal (B i)) (k : ∀ i, C →+* B i)
    (pull : ∀ i, Ideal.map (k i) J = H i) (proper : ∀ i, H i ≤ maximalIdeal (B i))
    (loc : ∀ i, let _ := (k i).toAlgebra
                IsLocalization ((maximalIdeal (B i)).comap (k i)).primeCompl (B i))
    (inj : Function.Injective (fun i => PrimeSpectrum.comap (k i) (closedPoint (B i))))
    (sur : ∀ P : PrimeSpectrum C, J ≤ P.asIdeal →
       ∃ i, PrimeSpectrum.comap (k i) (closedPoint (B i)) = P) :
    Nonempty (((i : ι) → B i ⧸ H i) ≃+* (C ⧸ J)) := by
  let π := fun i => PrimeSpectrum.comap (k i) (closedPoint (B i))
  choose w hw using fun i => lift_prime J (π i)
    (Ideal.map_le_iff_le_comap.mp ((pull i).le.trans (proper i)))
  have bij : Function.Bijective w := by
    refine ⟨fun i j h => inj ((hw i).symm.trans ((congrArg _ h).trans (hw j))),?_⟩
    intro p
    let q := Ideal.Quotient.mk J
    obtain ⟨i,hi⟩ := sur (PrimeSpectrum.comap q p) (by
      intro b hb
      change q b ∈ p.asIdeal
      rw [show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      exact Ideal.zero_mem _)
    exact ⟨i,PrimeSpectrum.comap_injective_of_surjective q Ideal.Quotient.mk_surjective ((hw i).trans hi)⟩
  let e := fun i => Classical.choice (quotient_local J (H i) (k i) (w i) (pull i) (by
    rw [hw]; exact loc i))
  let t := RingEquiv.ofBijective (PrimeSpectrum.toPiLocalization (C ⧸ J))
    ⟨PrimeSpectrum.toPiLocalization_injective _,PrimeSpectrum.toPiLocalization_surjective_of_discreteTopology _⟩
  exact ⟨((RingEquiv.piCongrRight e).trans
    (RingEquiv.piCongrLeft (fun p : PrimeSpectrum (C ⧸ J) => Localization.AtPrime p.asIdeal)
      (Equiv.ofBijective w bij))).trans t.symm⟩
end Successor63
end

/-! ## R27Lift63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta IsLocalRing
open Origin62 Origin62.Cartier Blowup60
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 600000
variable {S Y : Scheme.{0}} {p : S} {y : Y} {g : Y ⟶ S} {I : S.IdealSheafData}
    {B : Type} [CommRing B] [IsLocalRing B]

theorem at_closed {k : Y ⟶ S} (x : Y) (r : O p →+* O x) [IsLocalHom r]
    (h : spMap r ≫ S.fromSpecStalk p = Y.fromSpecStalk x ≫ k) : k x = p := by
  have a : spMap r (closedPoint (O x)) = closedPoint (O p) := comap_closedPoint r
  have e := congrArg (fun m : sp (O x) ⟶ S => m (closedPoint (O x))) h
  change S.fromSpecStalk p (spMap r (closedPoint (O x))) = k (Y.fromSpecStalk x (closedPoint (O x))) at e
  erw [a,Scheme.fromSpecStalk_closedPoint,
    Scheme.fromSpecStalk_closedPoint] at e
  exact e.symm

theorem retract_at (c : Blows I g) (cen : idealAt I p = maximalIdeal (O p))
    (r : O p →+* O y) [IsLocalHom r]
    (h : spMap r ≫ S.fromSpecStalk p = Y.fromSpecStalk y ≫ g)
    {D : Type} [CommRing D] [IsLocalRing D] (i : O p →+* D) (s : D →+* O y)
    [IsLocalHom s] (eq : s.comp i = r)
    (gen : ∃ d ∈ D⁰, (maximalIdeal (O p)).map i = Ideal.span {d}) :
    ∃ j : O y →+* D, s.comp j = RingHom.id _ ∧ j.comp r = i := by
  have a := at_closed y r h
  subst p
  have b : spMap r = Spec.map (g.stalkMap y) :=
    (cancel_mono (S.fromSpecStalk (g y))).mp (h.trans (Scheme.SpecMap_stalkMap_fromSpecStalk g).symm)
  have e : r = (g.stalkMap y).hom := congrArg CommRingCat.Hom.hom (Spec.map_injective b)
  rw [e] at eq ⊢
  exact retract c y i s eq (by rw [cen]; exact gen)

theorem from_local (k : sp B ⟶ Y) (r : O p →+* B) [IsLocalHom r]
    (h : k ≫ g = spMap r ≫ S.fromSpecStalk p) :
    ∃ (y : Y) (s : O y →+* B), IsLocalHom s ∧ g y = p ∧ spMap s ≫ Y.fromSpecStalk y = k := by
  let y := k (closedPoint B)
  have a : spMap r (closedPoint B) = closedPoint (O p) := comap_closedPoint r
  have gy : g y = p := by
    change g (k _) = _
    erw [← Scheme.Hom.comp_apply,h,Scheme.Hom.comp_apply,a,Scheme.fromSpecStalk_closedPoint]
  exact ⟨y,(Scheme.stalkClosedPointTo k).hom,inferInstance,gy,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk k⟩

omit [IsLocalRing B] in
theorem over_map (r : O p →+* O y) (s : O y →+* B) (i : O p →+* B)
    (h : spMap r ≫ S.fromSpecStalk p = Y.fromSpecStalk y ≫ g)
    (hs : spMap s ≫ Y.fromSpecStalk y ≫ g = spMap i ≫ S.fromSpecStalk p) : s.comp r = i := by
  have e : spMap s ≫ spMap r = spMap i := by
    apply (cancel_mono (S.fromSpecStalk p)).mp
    rw [Category.assoc,h,hs]
  rw [spMap,spMap,spMap,← Spec.map_comp] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem patch_lift (c : Blows I g) (cen : idealAt I p = maximalIdeal (O p))
    {u v : O p} (gen : maximalIdeal (O p) = Ideal.span {u,v})
    (reg : incl u v u ∈ (Chart u v)⁰) :
    ∃ l : sp (Chart u v) ⟶ Y, l ≫ g = spMap (incl u v) ≫ S.fromSpecStalk p ∧
      ∀ (y : Y) (k : Chart u v →+* O y),
        spMap (k.comp (incl u v)) ≫ S.fromSpecStalk p = Y.fromSpecStalk y ≫ g →
        l (PrimeSpectrum.comap k (closedPoint (O y))) = y := by
  let i := incl u v
  let f := spMap i ≫ S.fromSpecStalk p
  have cf : IsEffectiveCartier (I.comap f) := by
    apply cartier_of_source _ _ reg
    erw [show f = _ from rfl,Scheme.IdealSheafData.comap_comp,pullSpec,source_at,cen,gen,
      Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_pair_eq_span_left_iff_dvd]
    exact ⟨_,(rel_zero u v).symm⟩
  obtain ⟨l,hl,_⟩ := c.universal f (.inr cf)
  refine ⟨l,hl,?_⟩
  intro y k hk
  have cr : IsEffectiveCartier (I.comap (Y.fromSpecStalk y ≫ g)) := by
    obtain ⟨e,re,ge⟩ := Division.generator _ c.cartier y
    apply cartier_of_source _ e re
    erw [Scheme.IdealSheafData.comap_comp,source_at,ge]
  have same : spMap k ≫ l = Y.fromSpecStalk y := by
    apply (c.universal _ (.inr cr)).unique _ rfl
    rw [Category.assoc,hl,show f = _ from rfl,← Category.assoc,← hk]
    have eq : spMap k ≫ spMap i = spMap (k.comp i) := by rw [spMap,spMap,← Spec.map_comp]; rfl
    rw [eq]
  change (spMap k ≫ l) (closedPoint (O y)) = y
  erw [same,Scheme.fromSpecStalk_closedPoint]
end Successor63
end

/-! ## R27Joint63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62 Origin62.Residue IsLocalRing
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.proper IntegralPlane.integral
  FiniteRing.ring FiniteRing.alg FiniteRing.fin Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 800000
variable {f : BinaryPolynomial} {x : State f} {a : Centre x}

namespace Next
variable (N : Next a) {u v : O a.pt}

def Covers (u v : O a.pt) := ∀ z ∈ N.exceptional, ∀ (r : O a.pt →+* O z) [IsLocalHom r],
    spMap r ≫ x.G.X.fromSpecStalk a.pt = N.G.X.fromSpecStalk z ≫ N.g → r u ∣ r v

abbrev ZPoint (w : Successor.Affected a N.move) : N.G.X := w.val.val

theorem patch_data (gen : M a = Ideal.span {u,v}) (cover : N.Covers u v)
    (w : Successor.Affected a N.move) :
    ∃ k : Chart u v →+* O (N.ZPoint w),
      (spMap (k.comp (incl u v)) ≫ x.G.X.fromSpecStalk a.pt =
        N.G.X.fromSpecStalk (N.ZPoint w) ≫ N.g) ∧
      Ideal.map k (residualIdeal (I a) u v a.k) = idealAt N.Z (N.ZPoint w) ∧
      let _ := k.toAlgebra
      IsLocalization ((maximalIdeal (O (N.ZPoint w))).comap k).primeCompl (O (N.ZPoint w)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  let z := N.ZPoint w
  have hz : z ∈ N.exceptional := ⟨w.val.property,w.property⟩
  obtain ⟨r,lr,along,ex,ori⟩ := N.above z hz.2
  obtain ⟨t,ht⟩ := cover z hz r along
  let k := toChart r t ht.symm
  have ki : k.comp (incl u v) = r := toChart_incl r t ht.symm
  have cen := Division.atClosed _ (x.closed a.pt a.mem)
  have loc := chart_at r (fun i s _ eq he => retract_at N.generic cen r along i s eq he)
      (Point.dimension a) gen t ht.symm
  refine ⟨k,by rw [ki]; exact along,?_,loc⟩
  obtain ⟨L,_,cut⟩ := actualCut a
  obtain ⟨e,_,_,re,ge,_,_,tot⟩ := N.ordered z
  have h : Ideal.span {r u} = Ideal.span {e} := by
    have m : (M a).map r = Ideal.span {e} := ex.trans ge
    rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      Ideal.span_pair_eq_span_left_iff_dvd.mpr ⟨t,ht⟩] at m
    exact m
  obtain ⟨b,hb,eb⟩ := Division.generators re h.symm
  have reg : k (incl u v u) ∈ (O z)⁰ := by
    rw [show k (incl u v u) = r u from DFunLike.congr_fun ki u,eb]
    exact mul_mem re hb.mem_nonZeroDivisors
  apply compare_local gen (chart_ideal gen a.order cut).1 k reg
  rw [ki,ex,ori,tot]

theorem hits {D : Type} [CommRing D] [IsLocalRing D]
    (gen : M a = Ideal.span {u,v}) (l : sp (Chart u v) ⟶ N.G.X)
    (hl : l ≫ N.g = spMap (incl u v) ≫ x.G.X.fromSpecStalk a.pt)
    (b : Chart u v →+* D) (reg : b (incl u v u) ∈ D⁰) (mem : b (incl u v u) ∈ maximalIdeal D)
    (j : Ideal.map b (residualIdeal (I a) u v a.k) ≤ maximalIdeal D)
    (k : ∀ w : Successor.Affected a N.move, Chart u v →+* O (N.ZPoint w))
    (along : ∀ w, spMap ((k w).comp (incl u v)) ≫ x.G.X.fromSpecStalk a.pt =
        N.G.X.fromSpecStalk (N.ZPoint w) ≫ N.g) :
    ∃ w, PrimeSpectrum.comap (k w) (closedPoint (O (N.ZPoint w))) =
        PrimeSpectrum.comap b (closedPoint D) := by
  have lc := maps_local gen b mem
  have h : (spMap b ≫ l) ≫ N.g = spMap (b.comp (incl u v)) ≫ x.G.X.fromSpecStalk a.pt := by
    rw [Category.assoc,hl,← Category.assoc]
    have e : spMap b ≫ spMap (incl u v) = spMap (b.comp (incl u v)) := by
      rw [spMap,spMap,← Spec.map_comp]; rfl
    rw [e]
  obtain ⟨y,s,ls,gy,hs⟩ := from_local _ _ h
  have tri : spMap s ≫ N.G.X.fromSpecStalk y ≫ N.g =
      spMap (b.comp (incl u v)) ≫ x.G.X.fromSpecStalk a.pt := by rw [← Category.assoc,hs,h]
  obtain ⟨r,_,ar,ex,ori⟩ := N.above y gy
  have eq := over_map r s _ ar tri
  obtain ⟨L,_,cut⟩ := actualCut a
  have pull : Ideal.map b (residualIdeal (I a) u v a.k) = Ideal.map s (idealAt N.Z y) := by
    apply compare_local gen (chart_ideal gen a.order cut).1 b reg
    obtain ⟨_,_,_,_,_,_,_,tot⟩ := N.ordered y
    rw [← eq,← Ideal.map_map,ori,tot,Ideal.map_mul,Ideal.map_pow,← ex,Ideal.map_map]
  have hy : y ∈ N.Z.support := by
    by_contra bad
    rw [pull,offSupport _ _ bad,Ideal.map_top] at j
    exact (maximalIdeal.isMaximal D).ne_top (top_unique j)
  let w : Successor.Affected a N.move := ⟨⟨y,hy⟩,gy⟩
  have e : s.comp (k w) = b := rigid gen _ _ _ reg (over_map _ s _ (along w) tri)
  refine ⟨w,?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (k w) (maximalIdeal (O y)) = Ideal.comap b (maximalIdeal D)
  rw [← maximalIdeal_comap s,Ideal.comap_comap,e]

theorem joint (gen : M a = Ideal.span {u,v}) (cover : N.Covers u v)
    [IsArtinianRing (Chart u v ⧸ residualIdeal (I a) u v a.k)] :
    Nonempty ((Successor.residual a N.move).A ≃+* (Chart u v ⧸ residualIdeal (I a) u v a.k)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨ne,h⟩ := regular_pair (Point.dimension a) gen
  have re := chart_regular ne h
  obtain ⟨l,hl,cl⟩ := patch_lift N.generic (Division.atClosed _ (x.closed _ a.mem)) gen re
  choose k along pull loc using N.patch_data gen cover
  let B := fun w : Successor.Affected a N.move => O (N.ZPoint w)
  let H := fun w : Successor.Affected a N.move => idealAt N.Z (N.ZPoint w)
  apply all_factors (residualIdeal (I a) u v a.k) B H k pull
    (fun w => N.membership _ w.val.property) loc
  · intro w t eq
    have m := (cl _ (k w) (along w)).symm.trans ((congrArg l eq).trans (cl _ (k t) (along t)))
    exact Subtype.ext (Subtype.ext m)
  intro P jp
  suffices ∀ (D : Type) [CommRing D] [IsLocalRing D] [Algebra (Chart u v) D]
      [IsLocalization.AtPrime D P.asIdeal],
      ∃ w, PrimeSpectrum.comap (k w) (closedPoint (O (N.ZPoint w))) = P from this (Localization.AtPrime P.asIdeal)
  intro D _ _ _ _
  let b := algebraMap (Chart u v) D
  have pr := IsLocalization.AtPrime.under_maximalIdeal D P.asIdeal
  have hd : Ideal.comap b (maximalIdeal D) = P.asIdeal := pr
  obtain ⟨L,le,cut⟩ := actualCut a
  have lo := Origin62.Jets.lower re le (chart_ideal gen a.order cut).2
  have mem : b (incl u v u) ∈ maximalIdeal D := by
    change incl u v u ∈ Ideal.comap b (maximalIdeal D)
    rw [hd]
    exact P.isPrime.mem_of_pow_mem _ (jp (lo (Ideal.subset_span (Set.mem_singleton _))))
  have j : Ideal.map b (residualIdeal (I a) u v a.k) ≤ maximalIdeal D :=
    Ideal.map_le_iff_le_comap.mpr (hd.symm ▸ jp)
  obtain ⟨w,hw⟩ := N.hits (D := D) gen l hl b
    (IsLocalization.nonZeroDivisors_le_comap P.asIdeal.primeCompl D re) mem j k along
  exact ⟨w,hw.trans (PrimeSpectrum.ext hd)⟩
end Next
end Successor63
end

/-! ## R27Cover63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60 IsLocalRing Origin62
open scoped nonZeroDivisors
set_option maxHeartbeats 850000
variable {A B : Type} [CommRing A] [CommRing B] {u v : A} {k d : ℕ} {I M : Ideal A}

theorem transverse {R : Type} [CommRing R] [IsDomain R] {a : R} (na : a ≠ 0)
    {p z : R[X]} (hp : p.Monic) (deg : p.natDegree = k) (op : p ∈ centre a ^ k)
    (cut : M^d ≤ I) (r : (A ⧸ M ^ d) ≃+* (R[X] ⧸ centre a ^ d))
    (ru : r (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (C a))
    (rv : r (Ideal.Quotient.mk _ v) = Ideal.Quotient.mk _ X)
    (pair : Ideal.map (Ideal.Quotient.mk _) (Ideal.span {p,z}) =
      Ideal.map r.toRingHom (I.map (Ideal.Quotient.mk _))) :
    v^k ∈ I ⊔ Ideal.span {u} := by
  let q := Ideal.Quotient.mk (M^d)
  let t := Ideal.Quotient.mk (centre a ^ d)
  let J := I ⊔ Ideal.span {u}
  have eq : Ideal.map r.toRingHom (J.map q) = (Ideal.span {p,z} ⊔ Ideal.span {C a}).map t := by
    rw [show J = _ from rfl,Ideal.map_sup,Ideal.map_sup,Ideal.map_sup,← pair,
      Ideal.map_span q,Ideal.map_span r.toRingHom,Ideal.map_span t (s := {C a}),
      Set.image_singleton,Set.image_singleton,Set.image_singleton]
    exact congrArg (fun b => _ ⊔ Ideal.span {b}) ru
  have mem : X^k ∈ Ideal.span {p,z} ⊔ Ideal.span {C a} := by
    have h : p-X^k ∈ Ideal.span {C a} := Ideal.mem_span_singleton.mpr
      (Origin62.Jets.modParam na hp deg op)
    exact Submodule.mem_sup.mpr ⟨p,Ideal.subset_span (by simp),-(p-X^k),(Ideal.span {C a}).neg_mem h,by ring⟩
  have sub : M^d ≤ J := cut.trans le_sup_left
  have h : r (q (v^k)) ∈ Ideal.map r.toRingHom (J.map q) := by
    rw [eq,map_pow,map_pow,rv,← map_pow]
    exact Ideal.mem_map_of_mem t mem
  change v^k ∈ Ideal.comap q (Ideal.comap r.toRingHom (Ideal.map r.toRingHom (J.map q))) at h
  rw [Ideal.comap_map_of_surjective r.toRingHom r.surjective,← RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot r.toRingHom).mp r.injective,sup_bot_eq,Ideal.comap_map_quotientMk,
    sup_eq_right.mpr sub] at h
  exact h

theorem covers_aux [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing B]
    (dim : ringKrullDim A = 2) (gen : maximalIdeal A = Ideal.span {u,v}) (pos : 0 < k)
    (ord : I ≤ maximalIdeal A ^ k) (trans : v^k ∈ I ⊔ Ideal.span {u}) (r : A →+* B)
    (reg : ∃ e ∈ B⁰, Ideal.map r (maximalIdeal A) = Ideal.span {e})
    (bound : Ideal.map r I ≤ (Ideal.map r (maximalIdeal A))^k * maximalIdeal B) :
    r u ∣ r v := by
  obtain ⟨e,re,he⟩ := reg
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at he
  rcases choose_chart u v r re he with h|h
  · exact h
  have ev : Ideal.span {r v} = Ideal.span {e} :=
    (Ideal.span_pair_eq_span_left_iff_dvd.mpr h).symm.trans (Ideal.span_pair_comm.trans he)
  obtain ⟨b,hb,eb⟩ := Division.generators re ev.symm
  have rn : r v ∈ B⁰ := eb ▸ mul_mem re hb.mem_nonZeroDivisors
  have mg : Ideal.map r (maximalIdeal A) = Ideal.span {r v} := by
    rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,he,ev]
  obtain ⟨t,ht⟩ := h
  suffices unit : IsUnit t by
    rw [ht]; exact mul_dvd_mul_left _ (unit.dvd : t ∣ 1) |>.trans (by simp)
  by_contra nt
  obtain ⟨a,ha,c,hc,eq⟩ := Submodule.mem_sup.mp trans
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hc
  obtain ⟨ne,rg⟩ := regular_pair dim gen
  have cap : u*z ∈ maximalIdeal A ^ k := by
    apply (Ideal.add_mem_iff_right _ (ord ha)).mp
    rw [eq]
    exact Ideal.pow_mem_pow (by rw [gen]; exact Ideal.subset_span (by simp)) _
  have hz : z ∈ maximalIdeal A ^ (k-1) := by
    apply cancel_order gen ne rg (k-1) 1
    rw [pow_one,Nat.sub_add_cancel pos]; exact cap
  have rz := Ideal.mem_map_of_mem r hz
  rw [Ideal.map_pow,mg,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at rz
  obtain ⟨w,hw⟩ := rz
  rw [mg,Ideal.span_singleton_pow] at bound
  obtain ⟨q,hq,qe⟩ := Ideal.mem_span_singleton_mul.mp (bound (Ideal.mem_map_of_mem r ha))
  have m : q+t*w = 1 := by
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem rn k)).mp
    have h := congrArg r eq
    rw [map_add,map_mul,map_pow,ht,hw,← qe] at h
    have hh : r v ^ (k-1) * r v = r v ^ k := by rw [← pow_succ,Nat.sub_add_cancel pos]
    linear_combination h - (t*w) * hh
  have bad : (1 : B) ∈ maximalIdeal B := m ▸ (maximalIdeal B).add_mem hq
    ((maximalIdeal B).mul_mem_right w nt)
  exact bad isUnit_one
end Successor63
end

/-! ## R27Proof63 -/
noncomputable section
namespace Successor63
open CategoryTheory Polynomial Blowup60 IsLocalRing Origin62
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open Origin62.Residue AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance] FiniteRing.ring FiniteRing.alg FiniteRing.fin Centre.field Centre.alg Centre.fin
variable {f : BinaryPolynomial} {x : State f} {a : Centre x}
set_option maxHeartbeats 1200000

/-- Sufficient finite comparison. No post-division equation, prepared quotient
equivalence or numerical mass equality occurs among the hypotheses. -/
theorem Next.compare (N : Next a) {L : ℕ} (le : a.k ≤ L) (cut : M a ^ L ≤ I a)
    {u v : O a.pt} (gen : M a = Ideal.span {u,v})
    {p z : (PowerSeries a.K)[X]} (hp : p.Monic) (deg : p.natDegree = a.k)
    (r : (O a.pt ⧸ M a ^ (L+1)) ≃+* ((PowerSeries a.K)[X] ⧸ centre PowerSeries.X ^ (L+1)))
    (ru : r (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (C PowerSeries.X))
    (rv : r (Ideal.Quotient.mk _ v) = Ideal.Quotient.mk _ X)
    (pair : Ideal.map (Ideal.Quotient.mk _) (Ideal.span {p,z}) =
      Ideal.map r.toRingHom ((I a).map (Ideal.Quotient.mk _)))
    :
    Nonempty (Presentation a N.move) := by
  have := x.G.proper
  have := x.G.integral
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨m,ord,s,e,h⟩ := rectangles (a := (PowerSeries.X : PowerSeries a.K))
    (d := L+1) gen a.order (le.trans (Nat.le_succ L)) r ru rv pair
  have op : p ∈ centre PowerSeries.X ^ a.k := ord (Ideal.subset_span (by simp))
  have oz : z ∈ centre PowerSeries.X ^ a.k := ord (Ideal.subset_span (by simp))
  have jet := jet_bound _ _ _ cut r m pair
  obtain ⟨q,hq⟩ := Blowup60.divide op
  obtain ⟨w,hw⟩ := Blowup60.divide oz
  have old : (Successor.original a).A ≃ₐ[ℚ] pairRing p z :=
    RingEquiv.toRatAlgEquiv (Origin62.Jets.before hp deg op jet cut r pair)
  obtain ⟨nu,reg⟩ := regular_pair (Point.dimension a) gen
  obtain ⟨im,mem⟩ := chart_ideal gen a.order cut
  rw [mapped_pair PowerSeries.X hq hw,im] at h
  let afterE := Origin62.Jets.after hp deg op jet hq hw (chart_regular nu reg) le mem s e h
  have mf : Module.Finite ℚ (Common p z) := Module.Finite.equiv
    (old.toLinearEquiv.trans (commonEquiv p z))
  have fin := (closedDrop (series a.K) hp deg hq hw mf).1
  have fq : Module.Finite ℚ (pairRing q w) := Module.Finite.equiv (commonEquiv q w).symm
  let C' := Chart u v ⧸ residualIdeal (I a) u v a.k
  let _ := (afterE.symm.toRingHom.comp (algebraMap ℚ (pairRing q w))).toAlgebra
  have fc : Module.Finite ℚ C' := Module.Finite.equiv afterE.symm.toRatAlgEquiv.toLinearEquiv
  have art := IsArtinianRing.of_finite ℚ C'
  have tr := transverse PowerSeries.X_ne_zero hp deg op ((Ideal.pow_le_pow_right
    (Nat.le_succ L)).trans cut) r ru rv pair
  have cover : N.Covers u v := by
    intro y hy b lb along
    obtain ⟨r',_,h',ex,ori⟩ := N.above y hy.2
    have be : b = r' := by
      have aeq : spMap b = spMap r' := (cancel_mono (x.G.X.fromSpecStalk a.pt)).mp (along.trans h'.symm)
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective aeq)
    rw [be]
    obtain ⟨e',_,_,re',ge',_,_,tot⟩ := N.ordered y
    refine covers_aux (Point.dimension a) gen a.pos a.order tr r'
      ⟨e',re',ex.trans ge'⟩ ?_
    rw [ori,ex,tot]
    exact Ideal.mul_mono le_rfl (N.membership y hy.1)
  obtain ⟨joint⟩ := N.joint gen cover
  have new : (Successor.residual a N.move).A ≃ₐ[ℚ] pairRing q w :=
    RingEquiv.toRatAlgEquiv (joint.trans afterE)
  exact ⟨⟨Successor.untouched a,p,z,q,w,hp,deg,hq,hw,
    (Successor.before a).trans (AlgEquiv.prodCongr old AlgEquiv.refl),
    (Successor.after a N.move).trans (AlgEquiv.prodCongr new AlgEquiv.refl)⟩⟩
end Successor63
end

/-! ## R27DirectionChoice63 -/
noncomputable section
namespace Successor63
open Polynomial IsLocalRing
set_option maxHeartbeats 700000
variable {A : Type} [CommRing A] [IsLocalRing A] {u v : A} {k : ℕ} {I : Ideal A}

theorem choose_slope [IsNoetherianRing A] [IsDomain A] [Infinite (ResidueField A)]
    (dim : ringKrullDim A = 2) (gen : maximalIdeal A = Ideal.span {u,v})
    (ord : I ≤ maximalIdeal A ^ k) (sharp : ¬ I ≤ maximalIdeal A ^ (k+1)) :
    ∃ w : A, maximalIdeal A = Ideal.span {w,u} ∧ u^k ∈ I ⊔ Ideal.span {w} := by
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp sharp
  obtain ⟨ne,reg⟩ := regular_pair dim gen
  obtain ⟨b,hb,nb⟩ := transform gen ne reg (ord hx) nx
  obtain ⟨φ,_,ker,xt,coeff⟩ := fibre_map gen
  have nz : φ b ≠ 0 := by
    rw [Ne,← RingHom.mem_ker,ker]; exact fun h => nb (Ideal.mem_span_singleton.mp h)
  obtain ⟨t,ht⟩ : ∃ t, (φ b).eval t ≠ 0 := by
    by_contra! h
    exact nz (Polynomial.funext (fun t => by rw [h,eval_zero]))
  obtain ⟨r,hr⟩ := residue_surjective (R := A) t
  let w := v-u*r
  have mw : maximalIdeal A = Ideal.span {w,u} := by
    rw [gen]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro a (rfl|h)
      · exact Ideal.subset_span (by simp)
      have he : a = v := h
      rw [he]
      exact Ideal.mem_span_pair.mpr ⟨1,r,by unfold w; ring⟩
    · apply Ideal.span_le.mpr
      rintro a (rfl|h)
      · exact Ideal.mem_span_pair.mpr ⟨-r,1,by unfold w; ring⟩
      exact Ideal.subset_span (by rw [show a = u from h]; simp)
  let J := Ideal.span {w}
  let q := Ideal.Quotient.mk J
  have hw : J ≤ maximalIdeal A := by rw [mw]; exact Ideal.span_mono (by simp)
  let π := Ideal.Quotient.factor hw
  have eq : q u * q r = q v := by
    rw [← map_mul,eq_comm,Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton w)
  let ψ := toChart q (q r) eq
  have test : π.comp (ψ.comp (Ideal.Quotient.mk (rel u v))) =
      (evalRingHom t).comp (φ.comp (Ideal.Quotient.mk (rel u v))) := by
    apply Polynomial.ringHom_ext
    · intro a
      change π (ψ (incl u v a)) = eval t (φ (incl u v a))
      rw [show ψ (incl u v a) = q a from DFunLike.congr_fun (toChart_incl _ _ eq) a,
        coeff,eval_C]
      rfl
    change π (ψ (ind u v)) = eval t (φ (ind u v))
    rw [show ψ (ind u v) = q r by simp [ψ,ind,toChart],show φ (ind u v) = X from xt,eval_X]
    exact hr
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (ψ b)
  have unit : IsUnit z := by
    by_contra hn
    apply ht
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (DFunLike.congr_fun test p).symm.trans
      ((congrArg π hz.symm).trans ((residue_eq_zero_iff z).mpr hn))
  have eu : q x = q (u^k*z) := by
    have h := congrArg ψ hb
    have m (x : A) : ψ (incl u v x) = q x := DFunLike.congr_fun (toChart_incl _ _ eq) x
    rw [m,map_mul,map_pow,m,← hz] at h
    rw [map_mul,map_pow]; exact h
  obtain ⟨c,hc⟩ := (unit.dvd : z ∣ 1)
  refine ⟨w,mw,Submodule.mem_sup.mpr ⟨c*x,Ideal.mul_mem_left _ _ hx,u^k-c*x,?_,by ring⟩⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (u^k-c*x) = 0
  rw [map_sub,map_mul,eu,map_mul,mul_comm (q c),mul_assoc,← map_mul q z c,← hc,map_one,mul_one,sub_self]
end Successor63
end

/-! ## R27FormalJet63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60 Origin62
set_option maxHeartbeats 900000
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] {d : ℕ}

theorem approximation (a : PowerSeries K) (d : ℕ) :
    PowerSeries.X ^ d ∣ a - (↑(PowerSeries.trunc d a) : PowerSeries K) := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  simp [hi]

theorem jet_eval (c : K →+* B) (u : B) (h : u ^ d = 0) :
    ∃ F : PowerSeries K →+* B, F PowerSeries.X = u ∧ ∀ a, F (PowerSeries.C a) = c a := by
  let i : K[X] →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
  let q := side (PowerSeries.X : PowerSeries K) d
  let π := q.comp i
  have sur : Function.Surjective π := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨PowerSeries.trunc d a,Eq.symm ?_⟩
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (approximation a d))
  have ker : RingHom.ker π = Origin62.Jets.cut (X : K[X]) d := by
    ext p
    change (q (i p) = 0) ↔ _
    rw [show q = Ideal.Quotient.mk _ from rfl,Ideal.Quotient.eq_zero_iff_mem,
      Origin62.Jets.cut,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff,
      Origin62.Jets.cut,Ideal.mem_span_singleton,X_pow_dvd_iff]
    exact forall_congr' fun j => forall_congr' fun _ => by rw [show i p = ↑p from rfl,Polynomial.coeff_coe]
  let e := (Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective sur)
  have mk (p : K[X]) : e (side X d p) = π p := by
    rw [show e = _ from rfl,RingEquiv.trans_apply,side,Origin62.Jets.trunc,Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  let g := eval₂RingHom c u
  obtain ⟨m,hm⟩ := truncate (d := d) g X (by simp [g,h])
  let F := m.comp (e.symm.toRingHom.comp q)
  have eq (p : K[X]) : F (i p) = g p := by
    change m (e.symm (π p)) = _
    rw [← mk,e.symm_apply_apply]
    exact DFunLike.congr_fun hm p
  refine ⟨F,?_,?_⟩
  · rw [← Polynomial.coe_X]; exact (eq X).trans (eval₂_X ..)
  intro a
  rw [← Polynomial.coe_C]
  exact (eq (C a)).trans (eval₂_C ..)

abbrev binary (a b : A) := ![a,b]

theorem two_span (a b : A) : Ideal.span (Set.range (binary a b)) = Ideal.span {a,b} := by
  congr 1
  ext r
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [binary]
  rintro (rfl|h)
  · exact ⟨0,rfl⟩
  exact ⟨1,h.symm⟩

abbrev formal (K : Type) [Field K] := (PowerSeries K)[X]
abbrev U (K : Type) [Field K] : formal K := C PowerSeries.X
abbrev V (K : Type) [Field K] : formal K := X
abbrev formalMap (K : Type) [Field K] :=
  MvPolynomial.eval₂Hom (C.comp (PowerSeries.C (R := K))) (binary (U K) (V K))

theorem dense (d : ℕ) : Function.Surjective
    ((Ideal.Quotient.mk (centre (PowerSeries.X : PowerSeries K) ^ d)).comp (formalMap K)) := by
  let t := formalMap K
  let q := Ideal.Quotient.mk (centre (PowerSeries.X : PowerSeries K) ^ d)
  have xu : t (MvPolynomial.X 0) = U K := MvPolynomial.eval₂Hom_X' ..
  have xv : t (MvPolynomial.X 1) = V K := MvPolynomial.eval₂Hom_X' ..
  have poly (p : K[X]) : ∃ a, t a = C (↑p : PowerSeries K) := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hr
      exact ⟨a+b,by rw [map_add,ha,hb,Polynomial.coe_add,map_add]⟩
    | monomial n c =>
      refine ⟨MvPolynomial.C c * MvPolynomial.X 0 ^ n,?_⟩
      rw [map_mul,map_pow,xu,← C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
        Polynomial.coe_X,Polynomial.coe_C,map_mul,map_pow]
      exact congrArg (· * (U K)^n) (MvPolynomial.eval₂Hom_C ..)
  have ps (a : PowerSeries K) : ∃ b, q (t b) = q (C a) := by
    obtain ⟨b,hb⟩ := poly (PowerSeries.trunc d a)
    refine ⟨b,?_⟩
    rw [hb,eq_comm,Ideal.Quotient.eq,← map_sub]
    obtain ⟨s,hs⟩ := approximation a d
    rw [hs,map_mul,map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  change ∃ a, q (t a) = q p
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,map_add]⟩
  | monomial n c =>
    obtain ⟨a,ha⟩ := ps c
    refine ⟨a*MvPolynomial.X 1 ^ n,?_⟩
    rw [map_mul,map_pow,xv,map_mul,ha,← C_mul_X_pow_eq_monomial,map_mul]
end Successor63
end

/-! ## R27Coordinate63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60 Origin62 Origin62.Residue
open AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 950000
variable {f : BinaryPolynomial} {x : State f} (a : Centre x)

theorem old_equiv {u v : O a.pt} (gen : M a = Ideal.span {u,v}) (d : ℕ) (hd : 0 < d) :
    ∃ r : (O a.pt ⧸ M a ^ d) ≃+* ((PowerSeries a.K)[X] ⧸ centre PowerSeries.X ^ d),
      r (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (C PowerSeries.X) ∧
      r (Ideal.Quotient.mk _ v) = Ideal.Quotient.mk _ X := by
  have := x.G.proper
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  let z := binary u v
  have hz : M a = Ideal.span (Set.range z) := gen.trans (two_span _ _).symm
  let w : Fin 2 → M a := fun i => ⟨z i,hz.ge (Ideal.subset_span ⟨i,rfl⟩)⟩
  have dim : ringKrullDim (O a.pt) = (Nat.card (Fin 2) : WithBot ℕ∞) := by
    rw [Point.dimension a]; norm_num
  let c := Residue.coeff a d hd
  let q := Ideal.Quotient.mk (M a ^ d)
  let π := MvPolynomial.eval₂Hom c (q ∘ z)
  have spec : Function.Surjective π ∧ RingHom.ker π = vars a.K (Fin 2) ^ d :=
    exactExpansion a w hz (tangent w hz dim) d hd (coeffSpec a d hd)
  let s := Ideal.Quotient.mk (centre (PowerSeries.X : PowerSeries a.K) ^ d)
  let j := formalMap a.K
  let t := s.comp j
  have hu : (q u)^d = 0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (by rw [gen]; exact Ideal.subset_span (by simp)) _
  obtain ⟨φ,φx,φc⟩ := jet_eval c (q u) hu
  let b := eval₂RingHom φ (q v)
  have bc (a : PowerSeries a.K) : b (C a) = φ a := eval₂_C ..
  have bx : b X = q v := eval₂_X ..
  have bj : b.comp j = π := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp only [RingHom.comp_apply,j,formalMap,MvPolynomial.eval₂Hom_C,bc,φc,π]
    intro i
    simp only [RingHom.comp_apply,j,formalMap,MvPolynomial.eval₂Hom_X',π]
    fin_cases i
    · exact (bc _).trans φx
    exact bx
  have zm : Ideal.map j (vars a.K (Fin 2)) = centre PowerSeries.X := by
    rw [vars,Ideal.map_span,← Set.range_comp]
    have h : j ∘ MvPolynomial.X = binary (U a.K) (V a.K) := funext (MvPolynomial.eval₂Hom_X' _ _)
    rw [h,two_span]; rfl
  have ker : RingHom.ker π = RingHom.ker t := by
    apply le_antisymm
    · rw [spec.2,show t = _ from rfl,← RingHom.comap_ker,Ideal.mk_ker,← Ideal.map_le_iff_le_comap,
        Ideal.map_pow,zm]
    have sub : centre (PowerSeries.X : PowerSeries a.K) ^ d ≤ RingHom.ker b := by
      rw [← zm,← Ideal.map_pow,Ideal.map_le_iff_le_comap,RingHom.comap_ker,bj,spec.2]
    rw [show t = _ from rfl,← RingHom.comap_ker,Ideal.mk_ker,← bj,← RingHom.comap_ker]
    exact Ideal.comap_mono sub
  let r := (RingHom.quotientKerEquivOfSurjective spec.1).symm.trans
    ((Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective (dense (K := a.K) d)))
  have eval (p : MvPolynomial (Fin 2) a.K) : r (π p) = t p := by
    let e := RingHom.quotientKerEquivOfSurjective spec.1
    have eπ : e.symm (π p) = Ideal.Quotient.mk _ p :=
      e.symm_apply_eq.mpr (RingHom.quotientKerEquivOfSurjective_apply_mk _ _).symm
    change ((Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective
      (dense (K := a.K) d))) (e.symm (π p)) = _
    rw [eπ,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
  have onX (i : Fin 2) : r (q (z i)) = s (binary (U a.K) (V a.K) i) := by
    have h := eval (MvPolynomial.X i)
    simp only [π,t,RingHom.comp_apply,j,formalMap,MvPolynomial.eval₂Hom_X',Function.comp_apply] at h
    exact h
  exact ⟨r,onX 0,onX 1⟩
end Successor63
end

/-! ## R27Monic63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60 IsLocalRing
set_option maxHeartbeats 800000
variable {A : Type} [CommRing A] {k d : ℕ}

theorem finite_preparation [Nontrivial A] (pos : 0 < k) (J : Ideal A[X])
    (a r : A[X]) (const : ∃ b, a = C b) (nil : a^d ∈ J) (start : X^k-a*r ∈ J) :
    ∃ p ∈ J, p.Monic ∧ p.natDegree = k := by
  obtain ⟨b,hb⟩ := const
  have nx : (X^k : A[X]) ≠ 1 := by
    intro h
    have e := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at e
    exact pos.ne' e
  have aux (n : ℕ) (g : A[X]) : ∃ w t : A[X], w.natDegree < k ∧
      g - (w+a^n*t) ∈ J := by
    induction n generalizing g with
    | zero => exact ⟨0,g,by simpa using pos,by simp⟩
    | succ n ih =>
      let l := g %ₘ (X^k)
      let h := g /ₘ (X^k)
      obtain ⟨w,t,hw,ht⟩ := ih (r*h)
      have hl : l.natDegree < k := by
        simpa only [natDegree_X_pow] using natDegree_modByMonic_lt g (monic_X_pow k) nx
      refine ⟨l+a*w,t,(natDegree_add_le _ _).trans_lt (max_lt hl ?_),?_⟩
      · rw [hb]; exact (natDegree_C_mul_le b _).trans_lt hw
      have m := J.add_mem (J.mul_mem_right h start) (J.mul_mem_left a ht)
      have gh : l+X^k*h = g := modByMonic_add_div _ _
      convert m using 1
      rw [pow_succ]
      linear_combination -gh
  obtain ⟨w,t,hw,ht⟩ := aux d (X^k)
  have h : X^k-w ∈ J := by
    have e := J.add_mem ht (J.mul_mem_right t nil)
    simpa only [← sub_sub,sub_add_cancel] using e
  have deg : w.natDegree < (X^k : A[X]).natDegree := by rw [natDegree_X_pow]; exact hw
  exact ⟨_,h,monic_X_pow_sub (by rw [← degree_X_pow (R := A) k]; exact degree_lt_degree deg),
    (natDegree_sub_eq_left_of_natDegree_lt deg).trans (natDegree_X_pow _)⟩

theorem replace_pair [IsLocalRing A] {I : Ideal A} {x y b : A}
    (g : I = Ideal.span {x,y}) (ord : I ≤ maximalIdeal A ^ k)
    (hb : b ∈ I) (ne : b ∉ maximalIdeal A ^ (k+1)) :
    ∃ z, I = Ideal.span {b,z} := by
  obtain ⟨c,d,eq⟩ := Ideal.mem_span_pair.mp (g ▸ hb)
  have hx : x ∈ I := by rw [g]; exact Ideal.subset_span (by simp)
  have hy : y ∈ I := by rw [g]; exact Ideal.subset_span (by simp)
  have go {x y c d : A} (s : I = Ideal.span {x,y}) (unit : IsUnit c) (e : c*x+d*y = b) :
      I = Ideal.span {b,y} := by
    rw [← e,Ideal.span_pair_add_mul_right,s,Ideal.span_insert x,Ideal.span_insert (c*x),
      ← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr unit,Ideal.top_mul]
  by_cases hc : IsUnit c
  · exact ⟨y,go g hc eq⟩
  by_cases hd : IsUnit d
  · exact ⟨x,go (g.trans Ideal.span_pair_comm) hd ((add_comm _ _).trans eq)⟩
  apply (ne _).elim
  rw [← eq,pow_succ']
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hc (ord hx)) (Ideal.mul_mem_mul hd (ord hy))
end Successor63
end

/-! ## R27Prepared63 -/
noncomputable section
namespace Successor63
open Polynomial Blowup60 IsLocalRing
set_option maxHeartbeats 850000
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra ℚ K]
  {k d : ℕ} {u v : A} {I : Ideal A}

theorem prepare (pos : 0 < k) (lt : k < d) (gen : maximalIdeal A = Ideal.span {u,v})
    (ord : I ≤ maximalIdeal A ^ k) (trans : v^k ∈ I ⊔ Ideal.span {u})
    (two : ∃ x y, I = Ideal.span {x,y})
    (r : (A ⧸ maximalIdeal A ^ d) ≃+* ((PowerSeries K)[X] ⧸ centre PowerSeries.X ^ d))
    (ru : r (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (C PowerSeries.X))
    (rv : r (Ideal.Quotient.mk _ v) = Ideal.Quotient.mk _ X) :
    ∃ p z : (PowerSeries K)[X], p.Monic ∧ p.natDegree = k ∧
      Ideal.map (Ideal.Quotient.mk _) (Ideal.span {p,z}) =
        Ideal.map r.toRingHom (I.map (Ideal.Quotient.mk _)) := by
  let a := (PowerSeries.X : PowerSeries K)
  let t := Ideal.Quotient.mk (centre a ^ d)
  let q := Ideal.Quotient.mk (maximalIdeal A ^ d)
  let f := r.toRingHom.comp q
  let J := Ideal.comap t (I.map f)
  have fu : f u = t (C a) := ru
  have fv : f v = t X := rv
  have start : ∃ h, X^k-C a*h ∈ J := by
    obtain ⟨x,hx,b,hb,e⟩ := Submodule.mem_sup.mp trans
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨h,hh⟩ := (show Function.Surjective t from Ideal.Quotient.mk_surjective) (f c)
    refine ⟨h,?_⟩
    change t _ ∈ I.map f
    rw [map_sub,map_pow,map_mul,hh,← fu,← fv,← map_pow,← map_mul,← map_sub,← e,add_sub_cancel_right]
    exact Ideal.mem_map_of_mem _ hx
  have nil : C a ^ d ∈ J := by
    change t _ ∈ I.map f
    have z : t (C a ^ d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) d)
    rw [z]; exact Ideal.zero_mem _
  obtain ⟨w,hw⟩ := start
  obtain ⟨p,mem,hp,deg⟩ := finite_preparation pos J (C a) w ⟨a,rfl⟩ nil hw
  have sur : Function.Surjective f := r.surjective.comp Ideal.Quotient.mk_surjective
  obtain ⟨b,hb,eq⟩ := (Ideal.mem_map_iff_of_surjective f sur).mp (show t p ∈ I.map f from mem)
  have ne : b ∉ maximalIdeal A ^ (k+1) := by
    intro extra
    have e : (maximalIdeal A).map f = (centre a).map t := by
      change (maximalIdeal A).map f = Ideal.map t (Ideal.span {C a,X})
      rw [gen,Ideal.map_span,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
        Set.image_singleton,Set.image_singleton,fu,fv]
    have h := Ideal.mem_map_of_mem f extra
    rw [eq,Ideal.map_pow,e,← Ideal.map_pow] at h
    change p ∈ Ideal.comap t ((centre a ^ (k+1)).map t) at h
    rw [Ideal.comap_map_quotientMk,sup_eq_right.mpr (Ideal.pow_le_pow_right lt)] at h
    exact exactOrder (series K) hp deg ((Ideal.pow_le_pow_right (Nat.le_succ k)) h) h
  obtain ⟨x,y,xy⟩ := two
  obtain ⟨c,hc⟩ := replace_pair xy ord hb ne
  obtain ⟨z,hz⟩ := (show Function.Surjective t from Ideal.Quotient.mk_surjective) (f c)
  refine ⟨p,z,hp,deg,?_⟩
  rw [Ideal.map_map]
  change Ideal.map t (Ideal.span {p,z}) = Ideal.map f I
  rw [hc,Ideal.map_span,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_singleton,Set.image_singleton,eq,hz]
end Successor63
end

/-! ## R27Close63 -/
noncomputable section
namespace Successor63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Seat58 Seat59 Blowup60 Origin62 Origin62.Residue IsLocalRing
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.proper IntegralPlane.integral
  FiniteRing.ring FiniteRing.alg FiniteRing.fin Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 1200000
variable {f : BinaryPolynomial} {x : State f} {a : Centre x}

/-- All centres, with no reachability hypothesis. The two generators in the
preparation are used for the ideal only. The global pair stays ordered. -/
theorem Next.presentation (N : Next a) : Nonempty (Presentation a N.move) := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  have ik : Infinite a.K := Infinite.of_injective (algebraMap ℚ a.K) (algebraMap ℚ a.K).injective
  have inf : Infinite (ResidueField (O a.pt)) := Infinite.of_injective a.residue a.residue.injective
  obtain ⟨s,t,st,_,_⟩ := parameters a
  obtain ⟨u,gen,tr⟩ := choose_slope (Point.dimension a) st a.order a.sharp
  obtain ⟨L,le,cut⟩ := actualCut a
  obtain ⟨r,ru,rv⟩ := old_equiv a gen (L+1) (Nat.succ_pos _)
  have two : ∃ b c, I a = Ideal.span {b,c} := by
    obtain ⟨g,hg⟩ := x.ideal a.pt
    let b := fun i => g (germ x.L (x.s i) a.pt trivial)
    have h : b = binary (b 0) (b 1) := by funext i; fin_cases i <;> rfl
    refine ⟨b 0,b 1,hg.trans ?_⟩
    exact (congrArg (fun z => Ideal.span (Set.range z)) h).trans (two_span _ _)
  obtain ⟨p,z,hp,deg,pair⟩ := prepare a.pos (Nat.lt_succ_of_le le) gen a.order tr two r ru rv
  exact N.compare le cut gen hp deg r ru rv pair

theorem complete (hn : 0 < f.totalDegree) (hx : Successor.valid f hn x) (a : Centre x) :
    ∃ N : Next a, Nonempty (Presentation a N.move) ∧ Successor.valid f hn N.model ∧
      mass N.model + Module.finrank ℚ a.K * a.k^2 = mass x ∧
      IsFinite N.structureMap ∧ IsAffine N.Z.subscheme ∧ N.scalars.Finite ∧
      Nonempty (x.base.A ≃ₐ[ℚ] (Successor.original a).A × (Successor.untouched a).A) ∧
      Nonempty (N.model.base.A ≃ₐ[ℚ] (Successor.residual a N.move).A × (Successor.untouched a).A) := by
  obtain ⟨N⟩ := successor a
  obtain ⟨b⟩ := N.presentation
  obtain ⟨hist,drop,before,updated⟩ := charge a N.move b hn hx
  obtain ⟨fin,af,sc,_⟩ := N.finite_model N.small
  exact ⟨N,⟨b⟩,hist,drop,fin,af,sc,before,updated⟩

theorem atCentre (hn : 0 < f.totalDegree) (x : State f) (hx : Successor.valid f hn x)
    (a : Centre x) : ∃ (y : State f) (m : Modification a y), Nonempty (Presentation a m) := by
  obtain ⟨N,h,_⟩ := complete hn hx a
  exact ⟨N.model,N.move,h⟩

theorem produce (hn : 0 < f.totalDegree) (x : State f) (hx : Successor.valid f hn x)
    (support : (x.Z.support : Set x.G.X).Nonempty) :
    ∃ (y : State f) (_ : Successor.valid f hn y) (a : Centre x) (m : Modification a y),
      Nonempty (Presentation a m) := by
  obtain ⟨P,hP⟩ := support
  obtain ⟨a,ea⟩ := choose61 x P hP
  obtain ⟨y,m,⟨b⟩⟩ := atCentre hn x hx a
  exact ⟨y,Successor.preserves a m hn hx b,a,m,⟨b⟩⟩
end Successor63
end
